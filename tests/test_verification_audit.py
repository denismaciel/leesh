"""End-to-end guards on unmarked verification and its two cross-checks."""

from __future__ import annotations

import json
import os
import shutil

import pytest
from conftest import Project, binary_path

from leesh.verify_diff import checked_main


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def test_audit_accounts_for_preconditions_and_blockers(project: Project, dafny: str) -> None:
    project.write(
        {
            "logic.py": """\
        from importlib import import_module as load

        def late(name: str) -> int:
            return load(name).number

        #@ requires n >= 0
        def step(n: int) -> int:
            assert n + 1 > 0
            return n + 1

        def bad(n: int) -> int:
            assert n > 0
            return n

        def plain(n: int) -> int:
            return n
    """
        }
    )
    report = project.root / "audit.json"
    result = project.run(
        "verify", "check", "--auto", "--report", str(report), "--dafny", dafny, "logic.py"
    )
    assert result.returncode == 1, result.stdout + result.stderr
    audit = json.loads(report.read_text())
    assert audit["assumptions"]
    targets = {row["target"]: row for row in audit["targets"]}
    assert targets["logic.py::late"]["status"] == "blocked"
    assert "dynamic import" in targets["logic.py::late"]["diagnostic"]
    assert targets["logic.py::plain"]["status"] == "empty"
    assert targets["logic.py::bad"]["status"] == "failed"
    step = targets["logic.py::step"]
    assert step["status"] == "passed"
    assert step["axioms"] == []
    assert step["preconditions"][0]["requires"] == ["n >= 0"]


def test_unicode_case_expansion_and_ascii_bounds(project: Project, dafny: str) -> None:
    project.write(
        {
            "logic.py": """\
        def safe(s: str) -> str:
            result = s.lower()
            if s.isascii():
                assert len(result) == len(s)
            return result

        def unsafe(s: str) -> str:
            result = s.casefold()
            assert len(result) == len(s)
            return result

        def invalid_ord(s: str) -> int:
            return ord(s)
    """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "logic.py")
    assert result.returncode == 1
    assert "PASS logic::safe" in result.stdout
    assert "FAIL logic::unsafe" in result.stderr
    assert "assertion might not hold" in result.stderr
    assert "FAIL logic::invalid_ord" in result.stderr
    assert "precondition" in result.stderr


def test_unicode_tables_are_isolated_per_model(project: Project, dafny: str) -> None:
    project.write(
        {
            "case.py": """\
        def cases(s: str) -> tuple[str, str, str]:
            return s.upper(), s.lower(), s.casefold()

        def classify(s: str) -> tuple[bool, bool, bool, bool, bool]:
            return s.isalnum(), s.isalpha(), s.isdecimal(), s.isdigit(), s.isnumeric()

        def codes(s: str) -> list[int]:
            return [ord(c) for c in s]
    """
        }
    )
    args = [str(project.root / "case.py"), "--dafny", dafny, "--samples", "40", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0


@pytest.mark.parametrize("strong", [True, False])
def test_mutate_imported_implementation_without_changing_test(
    project: Project, dafny: str, strong: bool
) -> None:
    assertion = "value == n + 1" if strong else "value == value"
    project.write(
        {
            "logic.py": "def next_id(n: int) -> int:\n    return n + 1\n",
            "test_logic.py": f"""\
            from logic import next_id

            def test_next(n: int) -> None:
                value = next_id(n)
                assert {assertion}
        """,
        }
    )
    result = project.run(
        "verify",
        "mutate",
        "--python-tests",
        "--function",
        "test_next",
        "--fail-on-survivor",
        "--dafny",
        dafny,
        "test_logic.py",
    )
    assert result.returncode == (0 if strong else 1), result.stdout + result.stderr
    assert ("next_id: 2/2 killed" if strong else "next_id: 0/2 killed") in result.stdout
    assert "test_next:" not in result.stdout


def test_diff_checks_real_compiled_models(project: Project, dafny: str) -> None:
    project.write(
        {
            "logic.py": """\
        from uuid import UUID

        def identity_fields(u: UUID, v: UUID) -> tuple[str, str, int, bool]:
            assert len(str(u)) == 36
            assert len(u.hex) == 32
            assert (u < v) == (u.int < v.int)
            return str(u), u.hex, u.int, u < v

        def clean(s: str) -> str:
            return " ".join(s.strip().replace("!", "x").split())

        def arithmetic(n: int) -> int:
            return n % -3

        def left(s: str) -> str:
            return s.lstrip()

        def parts(s: str) -> tuple[str, str, str]:
            return s.partition(" ")

        def words(s: str) -> list[str]:
            return s.split()

        def slice_seq(xs: list[int], i: int, j: int) -> list[int]:
            return xs[i:j]

        def sort(values: list[int]) -> list[int]:
            return sorted(values)
    """
        }
    )
    args = [str(project.root / "logic.py"), "--dafny", dafny, "--samples", "20"]
    with pytest.raises(SystemExit):
        checked_main(args, binary_path())
    assert checked_main([*args, "--allow-exec"], binary_path()) == 0


@pytest.mark.parametrize("correct", [True, False])
def test_python_sort_property(project: Project, dafny: str, correct: bool) -> None:
    expr = "sorted(xs)" if correct else "xs"
    project.write(
        {
            "test_order.py": f"""\
        from itertools import pairwise
        from hypothesis import given, strategies as st

        def sort(xs: list[int]) -> list[int]:
            return {expr}

        @given(st.lists(st.integers()))
        def test_sort(xs: list[int]) -> None:
            result = sort(xs)
            assert len(result) == len(xs)
            assert all(a <= b for a, b in pairwise(result))
    """
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, "test_order.py")
    assert result.returncode == (0 if correct else 1), result.stdout + result.stderr
    if not correct:
        assert "assertion might not hold" in result.stderr


def test_sum_precondition_is_proved_at_call(project: Project, dafny: str) -> None:
    project.write(
        {
            "logic.py": """\
        def guarded(xs: list[int]) -> int:
            if any(x < 1 for x in xs):
                return 0
            return sum(10 // x for x in xs if x < 20)

        def unsafe(xs: list[int]) -> int:
            return sum(10 // x for x in xs if x < 20)
    """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "logic.py")
    assert result.returncode == 1
    assert "PASS logic::guarded" in result.stdout
    assert "FAIL logic::unsafe" in result.stderr
    assert "precondition" in result.stderr


def test_nested_quantifiers_and_generator_join(project: Project, dafny: str) -> None:
    project.write(
        {
            "test_logic.py": """\
        def test_nested(xs: list[int]) -> None:
            assert all(x != y for x in xs for y in xs if x < y)

        def test_join(s: str) -> None:
            assert ",".join(x for x in [s]) == s
    """
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, "test_logic.py")
    assert result.returncode == 0, result.stdout + result.stderr


def test_contradictory_preconditions_cannot_pass(project: Project, dafny: str) -> None:
    project.write(
        {
            "logic.py": """\
        #@ requires n > 4
        #@ requires n <= 4
        def unreachable(n: int) -> int:
            assert n == 7
            return n
    """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "logic.py")
    assert result.returncode == 1
    assert "vacuous proof" in result.stderr


def test_checked_helper_domains_never_restrict_selected_root(project: Project, dafny: str) -> None:
    project.write(
        {
            "test_helpers.py": """\
        def half(n: int) -> int:
            assert n > 0
            return 40 // n

        def at(xs: list[int], i: int) -> int:
            return xs[i]

        def test_valid(n: int) -> None:
            assert half(n * n + 1) >= 0
            assert at([1, 2], -1) == 2

        def test_invalid(n: int) -> None:
            assert half(n) >= 0
    """
        }
    )
    args = ("verify", "check", "--dafny", dafny, "test_helpers.py")
    result = project.run(*args, "--python-tests")
    assert result.returncode == 1
    assert "PASS test_helpers::test_valid" in result.stdout
    assert "FAIL test_helpers::test_invalid" in result.stderr
    root = project.run(*args, "--auto", "--function", "half")
    assert root.returncode == 1
    assert "assertion might not hold" in root.stderr


def test_local_extend_and_flatten(project: Project, dafny: str) -> None:
    project.write(
        {
            "test_lists.py": """\
        def extend(xs: list[int]) -> list[int]:
            result: list[int] = [0]
            result.extend(x + 1 for x in xs)
            return result

        def test_extend(xs: list[int]) -> None:
            assert len(extend(xs)) == len(xs) + 1

        def flatten(xs: list[list[int]]) -> list[int]:
            return list(i for row in xs for i in row)

        def test_flat() -> None:
            assert flatten([[1, 2], [3]]) == [1, 2, 3]
    """
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, "test_lists.py")
    assert result.returncode == 0, result.stdout + result.stderr


def test_report_preserves_source(project: Project) -> None:
    project.write({"logic.py": "def identity(n: int) -> int: return n"})
    path = project.root / "logic.py"
    source = path.read_bytes()
    result = project.run("verify", "check", "--auto", "--report", str(path), "logic.py")
    assert result.returncode == 2
    assert "--report cannot overwrite" in result.stderr
    assert path.read_bytes() == source


def test_unicode_iteration(project: Project, dafny: str) -> None:
    project.write(
        {
            "test_chars.py": """\
        from itertools import pairwise

        def chars(s: str) -> list[str]:
            return [c for c in s]

        def test_chars(s: str) -> None:
            assert len(chars(s)) == len(s)
            assert all(len(c) == 1 for c in s)
            assert all(len(a + b) == 2 for a, b in pairwise(s))
            result = chars("a🙂")
            assert len(result) == 2
            assert result[0] == "a"
            assert result[1] == "🙂"
            assert chars("a🙂") == ["a", "🙂"]
        """
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, "test_chars.py")
    assert result.returncode == 0, result.stdout + result.stderr


def test_strict_zip_comprehension(project: Project, dafny: str) -> None:
    project.write(
        {
            "strict.py": """\
        def safe(a: list[int], b: list[int]) -> list[int]:
            if len(a) != len(b):
                return []
            return [x + y for x, y in zip(a, b, strict=True)]

        def unsafe(a: list[int], b: list[int]) -> list[int]:
            return [x + y for x, y in zip(a, b, strict=True)]
        """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "strict.py")
    assert result.returncode == 1
    assert "PASS strict::safe" in result.stdout
    assert "FAIL strict::unsafe" in result.stderr
    assert "assertion might not hold" in result.stderr


def test_python_proof_excludes_sidecar_but_keeps_inline_contracts(
    project: Project, dafny: str
) -> None:
    project.write(
        {
            "logic.py": """\
        def independent(x: int) -> int:
            assert x + 1 > x
            return x

        #@ ensures DeclaredOnlyInSidecar(result)
        def dependent(x: int) -> int:
            return x

        #@ ensures result == 0
        def wrong(x: int) -> int:
            return x
        """,
            "logic.verify.dfy": """\
        ghost predicate DeclaredOnlyInSidecar(x: int) { true }
        """,
        }
    )
    report = project.root / "audit.json"
    result = project.run(
        "verify", "check", "--auto", "--dafny", dafny, "--report", str(report), "logic.py"
    )
    assert result.returncode == 1
    audit = json.loads(report.read_text())
    assert audit["sidecars"] == "excluded"
    targets = {row["target"]: row for row in audit["targets"]}
    assert targets["logic.py::independent"]["status"] == "passed"
    assert targets["logic.py::dependent"]["status"] == "blocked"
    assert "DeclaredOnlyInSidecar" in targets["logic.py::dependent"]["diagnostic"]
    assert targets["logic.py::wrong"]["status"] == "failed"


def test_excluded_sidecar_still_gets_escape_lint(project: Project, dafny: str) -> None:
    project.write(
        {
            "logic.py": "def identity(n: int) -> int: return n",
            "logic.verify.dfy": "lemma {:axiom} Unsound() ensures false",
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "logic.py")
    assert result.returncode == 1
    assert "VER002" in result.stdout + result.stderr


def test_enum_field_exhaustiveness_and_guard_fallthrough(project: Project, dafny: str) -> None:
    project.write(
        {
            "logic.py": """\
        from dataclasses import dataclass
        from enum import StrEnum
        from typing import assert_never

        class Direction(StrEnum):
            INBOUND = "inbound"
            OUTBOUND = "outbound"

        @dataclass(frozen=True)
        class Message:
            direction: Direction
            flagged: bool

        def complete(msg: Message) -> bool:
            match msg.direction:
                case Direction.OUTBOUND:
                    return True
                case Direction.INBOUND:
                    return msg.flagged
                case _:
                    assert_never(msg.direction)

        def incomplete(msg: Message) -> bool:
            match msg.direction:
                case Direction.OUTBOUND if msg.flagged:
                    return True
                case Direction.INBOUND:
                    return msg.flagged
        """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "logic.py")
    assert result.returncode == 1
    assert "PASS logic::complete" in result.stdout
    assert "FAIL logic::incomplete" in result.stderr


def test_guarded_consumption_proves_termination_and_parameter_rebinding(
    project: Project, dafny: str
) -> None:
    project.write(
        {
            "logic.py": """\
        def consume(items: list[int], limit: int, step: int) -> int:
            index = 0
            while limit > 0:
                if index >= len(items):
                    return index
                index += 1
                limit -= step
            return index

        #@ ensures result == x + 1
        def rebound(x: int) -> int:
            if x > 0:
                x += 1
                return x
            return x + 1

        def stuck(items: list[int], keep: bool) -> int:
            index = 0
            while keep:
                if index >= len(items):
                    return index
                if items[index] > 0:
                    index += 1
            return index
        """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "logic.py")
    assert result.returncode == 1, result.stdout + result.stderr
    assert "PASS logic::consume" in result.stdout
    assert "PASS logic::rebound" in result.stdout
    assert "FAIL logic::stuck" in result.stderr
    assert "termination" in result.stderr or "decrease" in result.stderr


def test_helper_index_bounds_are_checked_at_calls(project: Project, dafny: str) -> None:
    project.write(
        {
            "words.py": """\
                def initials(words: list[str]) -> str:
                    return "".join(word[0] for word in words)

                def cleaned(words: list[str]) -> str:
                    return initials([word for word in words if word])

                def unsafe(words: list[str]) -> str:
                    return initials(words)

                def split_pair(value: str) -> str:
                    if "@" not in value:
                        return ""
                    first, last = value.split("@", 1)
                    return last
            """
        }
    )
    report = project.root / "audit.json"
    result = project.run(
        "verify", "check", "--auto", "--dafny", dafny, "--report", str(report), "words.py"
    )
    output = result.stdout + result.stderr
    targets = {t["target"].split("::")[-1]: t for t in json.loads(report.read_text())["targets"]}
    assert targets["initials"]["status"] == "failed", output
    assert not targets["initials"]["preconditions"]
    assert targets["unsafe"]["status"] == "failed", output
    assert targets["cleaned"]["status"] == "passed", output
    assert targets["split_pair"]["status"] == "passed", output
    conditions = targets["cleaned"]["preconditions"]
    assert [c["function"] for c in conditions] == ["initials"]
    assert "forall" in conditions[0]["requires"][0]
