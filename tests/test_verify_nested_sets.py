"""Nested set comprehensions must preserve scope and short-circuiting."""

from __future__ import annotations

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


def verify(project: Project, dafny: str, source: str) -> tuple[int, str]:
    project.write({"sets.py": source})
    result = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "sets.py"
    )
    return result.returncode, result.stdout + result.stderr


def test_nested_sets_match_python(project: Project, dafny: str) -> None:
    project.write(
        {
            "sets.py": """\
                def scoped() -> set[int]:
                    x = [[1, 2], [2, 3]]
                    values = {x for x in x for x in x if x > 1}
                    assert len(x) == 2
                    return values

                def products(xs: set[int], ys: set[int]) -> frozenset[int]:
                    return frozenset(a + b for a in xs for b in ys)

                def items() -> set[int]:
                    groups = {1: [[2], [3, 4]], 2: [[5]]}
                    return {
                        k + n for k, rows in groups.items() if k != 2 for row in rows for n in row
                    }

                def values() -> set[int]:
                    groups = {1: [[2], [3, 4]], 2: [[5]]}
                    return set(n for rows in groups.values() for row in rows for n in row)
            """
        }
    )
    args = [str(project.root / "sets.py"), "--dafny", dafny, "--samples", "12", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0


@pytest.mark.parametrize("guard", ["if row", ""])
def test_inner_iterable_is_checked_in_scope(project: Project, dafny: str, guard: str) -> None:
    code, output = verify(
        project,
        dafny,
        f"""\
        def first(rows: list[list[list[int]]]) -> set[int]:
            return {{n for row in rows {guard} for n in row[0]}}
        """,
    )
    if guard:
        assert code == 0 and "1 passed" in output, output
    else:
        assert code == 1 and "index out of range" in output, output


def test_element_errors_not_hidden_by_deduplication(project: Project, dafny: str) -> None:
    code, output = verify(
        project,
        dafny,
        """\
        def check(rows: list[list[int]]) -> set[int]:
            return {row[i] for row in rows for i in [0, 0]}
        """,
    )
    assert code == 1 and "index out of range" in output, output


@pytest.mark.parametrize(
    ("expr", "message"),
    [
        ("{[x] for row in rows for x in row}", "hashable"),
        ("{(x, row) for row in rows for x in row}", "hashable"),
        ("{x for row in rows for rows in rows for x in row}", "unbound comprehension target"),
        ("{x for row in rows for x in unknown(row)}", "unresolved callable"),
        ("{x for row in rows for x, y in row}", "tuple unpacking"),
        ("set(x for row in rows for x in row)", "shadowed builtin"),
    ],
)
def test_invalid_nested_sets_fail_closed(
    project: Project, dafny: str, expr: str, message: str
) -> None:
    code, output = verify(
        project,
        dafny,
        f"def check(rows: list[list[int]], set: int) -> bool:\n    return bool({expr})\n",
    )
    assert code == 1 and "BLOCKED" in output and message in output, output


def test_nonoptional_identity(project: Project, dafny: str) -> None:
    code, output = verify(
        project,
        dafny,
        """\
        def check(s: str, values: list[int], maybe: str | None) -> None:
            assert s is not None
            assert None is not values
            assert None is None
            assert (None is maybe) == (maybe is None)
            if values:
                assert values[0] is not None
        """,
    )
    assert code == 0 and "1 passed" in output, output


@pytest.mark.parametrize("test", ["values[0] is not None", "None is values[0]"])
def test_none_identity_still_checks_the_operand(project: Project, dafny: str, test: str) -> None:
    code, output = verify(
        project, dafny, f"def checked(values: list[int]) -> bool:\n    return {test}\n"
    )
    assert code == 1 and "index out of range" in output, output


def test_identity_cannot_hide_a_false_assertion(project: Project, dafny: str) -> None:
    code, output = verify(
        project,
        dafny,
        """\
        def wrong(s: str) -> None:
            assert s is None
        """,
    )
    assert code == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("threshold", [0, -1])
def test_nested_set_membership_assertion(project: Project, dafny: str, threshold: int) -> None:
    code, output = verify(
        project,
        dafny,
        f"""\
        def check(rows: list[list[int]]) -> None:
            values = {{n for row in rows for n in row if n > {threshold}}}
            assert 0 not in values
        """,
    )
    if threshold == 0:
        assert code == 0 and "1 passed" in output, output
    else:
        assert code == 1 and "assertion might not hold" in output, output
