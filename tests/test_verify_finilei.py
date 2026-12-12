"""Exercise the optional compiler adapter and the Python import boundary."""

from __future__ import annotations

import json
import os
import shutil
import subprocess
from pathlib import Path

import pytest
from conftest import Project, binary_path

from leesh.verify_diff import checked_main

LOADER = """
    import importlib

    def load_rules(package: str, name: str):
        return importlib.import_module(f"{package}.{name}")
"""

RULES = """
    from std.text import replace, text_length
    from std.option import bind_option, first_some

    pub enum Violation:
        TooShort
        Unused

    pub def check(raw: String) -> Result[String, Violation]:
        if text_length(raw) < 2:
            Err(TooShort)
        else:
            Ok(raw)

    pub def double(n: Int) -> Int:
        n * 2

    pub def strip_marks(raw: String) -> String:
        let marks: List[String] = ["!", "?"]
        fold(marks, raw, fn(s: String, mark: String) -> String: replace(s, mark, ""))

    pub def matches(item: Option[String], raw: String) -> Bool:
        match item:
            Some(existing) => existing == raw
            Nothing => False

    pub enum Lookup:
        Missing
        Inactive
        Found(owner: String)

    pub def belongs(lookup: Lookup, name: String) -> Bool:
        match lookup:
            Missing => False
            Inactive => False
            Found(owner) => owner == name

    pub def choose(flag: Bool) -> Option[Violation]:
        if flag:
            Some(TooShort)
        else:
            Nothing

    def fallback(enabled: Bool) -> Option[Violation]:
        if enabled:
            Some(Unused)
        else:
            Nothing

    pub def priority(flag: Bool, other: Option[Bool]) -> Option[Violation]:
        first_some([choose(flag), bind_option(other, fallback)])

"""

CLIENT = """
    from enum import StrEnum
    from finilei.interop import to_enum
    from loader import load_rules
    rules = load_rules("policies", "validation")

    class Reason(StrEnum):
        too_short = "short"

    def agrees(raw: str) -> bool:
        ans: object = rules.check(raw)
        if isinstance(ans, rules.Ok):
            return len(raw) >= 2 and ans.value == raw
        return to_enum(Reason, ans.error) == Reason.too_short and len(raw) < 2

    def test_check(raw: str) -> None:
        assert agrees(raw)

    def test_double(n: int) -> None:
        assert rules.double(n) == n + n
"""


@pytest.fixture
def adapter() -> Path:
    binary = os.getenv("LEESH_FINILEI_ADAPTER")
    if not binary:
        pytest.skip("Set LEESH_FINILEI_ADAPTER to the compiled Finilei adapter")
    return Path(binary)


def check(
    project: Project,
    source: str = CLIENT,
    loader: str = LOADER,
    *,
    env: dict[str, str] | None = None,
) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"loader.py": loader, "test_rules.py": source, "policies/validation.fini": RULES})
    result = subprocess.run(
        [
            str(binary_path()),
            "verify",
            "check",
            "--python-tests",
            "--report",
            str(project.root / "audit.json"),
            "--forbid-all-axioms",
            "--dafny",
            dafny,
            "test_rules.py",
            "--root",
            str(project.root),
        ],
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )
    return result.stdout + result.stderr


def test_no_implicit_compiler(project: Project) -> None:
    env = {k: v for k, v in os.environ.items() if k != "LEESH_FINILEI_ADAPTER"}
    output = check(project, env=env)
    assert "dynamic import" in output and "PASS " not in output, output


@pytest.mark.usefixtures("adapter")
def test_checked_result_and_scalar(project: Project) -> None:
    output = check(project)
    assert "2 passed" in output, output
    rows = json.loads((project.root / "audit.json").read_text())["targets"]
    for row in rows:
        assert row["finilei_modules"] == ["policies.validation"]
        assert "Finilei 0.6" in row["adapter_assumption"]
        assert row["axioms"] == []


@pytest.mark.usefixtures("adapter")
def test_wrong_assertion_and_missing_member(project: Project) -> None:
    output = check(
        project,
        CLIENT.replace("n + n", "n + n + 1").replace("too_short", "unknown"),
    )
    assert "2 failed" in output and "assertion might not hold" in output, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("change", ["wrapper", "rebound", "shadow", "ambiguous", "unsupported"])
def test_dynamic_and_ambiguous_names_stay_blocked(project: Project, change: str) -> None:
    loader = LOADER
    source = CLIENT
    if change == "wrapper":
        loader = LOADER.replace("{package}.{name}", "{package}.other")
    if change == "rebound":
        source += '\n    rules = load_rules("policies", "other")\n'
    if change == "shadow":
        source = CLIENT.replace("raw: str", "rules: int, raw: str").replace(
            "n: int", "rules: int, n: int"
        )
    if change == "ambiguous":
        project.write({"policies/validation.py": "raise AssertionError()"})
    if change == "unsupported":
        source = CLIENT.replace("rules.check(", "rules.unknown(").replace(
            "rules.double(", "rules.unknown("
        )
    output = check(project, source, loader)
    assert "2 blocked" in output and "PASS " not in output, output


def test_unsupported_instructions_and_malformed_source(adapter: Path) -> None:
    for source in ["pub def bad(n: Int) -> Int:\n    n // 0\n", "this is not Finilei"]:
        result = subprocess.run(
            [adapter], input=source, capture_output=True, text=True, check=False
        )
        assert result.returncode != 0 and not result.stdout


@pytest.mark.usefixtures("adapter")
def test_imported_rule_dependency_and_specific_refusal(project: Project) -> None:
    project.write(
        {
            "policies/numbers.fini": """
                from constants import two
                pub def double(n: Int) -> Int:
                    n * two()

                pub def quotient(n: Int) -> Int:
                    n // 2
            """,
            "policies/constants.fini": """
                pub def two() -> Int:
                    2
            """,
        }
    )
    output = check(
        project,
        """
        from loader import load_rules
        numbers = load_rules("policies", "numbers")

        def test_ok(n: int) -> None:
            assert numbers.double(n) == n + n

        def test_unsupported(n: int) -> None:
            assert numbers.quotient(n) == n
        """,
    )
    assert "PASS test_rules::test_ok" in output, output
    assert "unsupported Finilei export `quotient`: unsupported instruction DivInt" in output, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("wrong", [False, True])
def test_variants_and_options(project: Project, wrong: bool) -> None:
    source = """
        from loader import load_rules
        rules = load_rules("policies", "validation")

        def agrees(flag: bool) -> bool:
            result = rules.choose(flag)
            if isinstance(result, rules.Some):
                return flag and result.value == rules.TooShort()
            else:
                return not flag

        def test_variant(flag: bool) -> None:
            assert agrees(flag)

        def test_option(raw: str) -> None:
            assert rules.matches(rules.Some(raw), raw)
            assert not rules.matches(rules.Nothing(), raw)
    """
    if wrong:
        source = source.replace("TooShort", "Unused").replace("assert not rules", "assert rules")
    output = check(project, source)
    assert ("2 failed" if wrong else "2 passed") in output, output


@pytest.mark.usefixtures("adapter")
def test_synthetic_enum_details_are_private(project: Project) -> None:
    output = check(
        project,
        """
        from loader import load_rules
        rules = load_rules("policies", "validation")

        def test_variant() -> None:
            assert rules.TooShort() is rules.TooShort()

        def test_value() -> None:
            assert rules.TooShort().value == "TooShort"

        def test_unknown() -> None:
            assert rules.Ok(1).value == 1
        """,
    )
    assert "3 blocked" in output, output
    assert "unsupported wrapper constructor" in output, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("change", ["valid", "wrong", "unknown", "shadow"])
def test_from_enum_requires_public_variants(project: Project, change: str) -> None:
    source = """
        from enum import Enum
        from finilei.interop import from_enum, to_enum
        from loader import load_rules
        rules = load_rules("policies", "validation")

        class Reason(Enum):
            too_short = "short"
            unused = "other"

        def test_roundtrip(reason: Reason) -> None:
            assert to_enum(Reason, from_enum(rules, reason)) == reason
    """
    if change == "unknown":
        source = source.replace("unused", "missing")
    if change == "wrong":
        source = source.replace("== reason", "!= reason")
    if change == "shadow":
        source = source.replace("reason: Reason", "rules: int, reason: Reason")
    output = check(project, source)
    expected = {"valid": "1 passed", "wrong": "1 failed"}.get(change, "1 blocked")
    assert expected in output, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("wrong", [False, True])
def test_payload_match(project: Project, wrong: bool) -> None:
    source = """
        from loader import load_rules
        rules = load_rules("policies", "validation")

        def lookup(name: str) -> object:
            if name == "":
                return rules.Missing()
            return rules.Found(name)

        def test_lookup(a: str, b: str) -> None:
            assert rules.belongs(lookup(a), b) == (a != "" and a == b)
            assert not rules.belongs(rules.Missing(), b)
            assert not rules.belongs(rules.Inactive(), a)
            assert rules.belongs(rules.Found(a), b) == (a == b)
    """
    output = check(project, source.replace("a == b", "a != b") if wrong else source)
    assert ("1 failed" if wrong else "1 passed") in output, output


@pytest.mark.usefixtures("adapter")
def test_runtime_agrees_with_dafny(project: Project) -> None:
    pytest.importorskip("finilei")
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "finilei_test_loader.py": LOADER,
            "proof_rules/__init__.py": "",
            "proof_rules/validation.fini": RULES,
            "finilei_test_client.py": """
                from finilei_test_loader import load_rules
                rules = load_rules("proof_rules", "validation")

                def belongs(a: str, b: str, present: bool) -> bool:
                    item = rules.Found(a) if present else rules.Missing()
                    return rules.belongs(item, b)

                def choose(flag: bool) -> bool:
                    result = rules.choose(flag)
                    if isinstance(result, rules.Some):
                        return result.value == rules.TooShort()
                    return False

                def priority(a: bool, b: bool) -> bool:
                    result = rules.priority(a, rules.Some(b))
                    if isinstance(result, rules.Some):
                        return result.value == rules.TooShort()
                    return False

                def strip_marks(raw: str) -> str:
                    return rules.strip_marks("!" + raw + "?")

                def accepted(raw: str) -> bool:
                    result = rules.check(raw)
                    return isinstance(result, rules.Ok)
            """,
        }
    )
    args = [
        str(project.root / "finilei_test_client.py"),
        "--dafny",
        dafny,
        "--samples",
        "32",
        "--allow-exec",
    ]
    assert checked_main(args, binary_path()) == 0


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("wrong", [False, True])
def test_closed_callback_on_fixed_list(project: Project, wrong: bool) -> None:
    source = """
        from loader import load_rules
        rules = load_rules("policies", "validation")

        def in_order(a: bool, b: bool) -> bool:
            result = rules.priority(a, rules.Some(b))
            if isinstance(result, rules.Some):
                return result.value == (rules.TooShort() if a else rules.Unused())
            return not a and not b

        def test_priority(a: bool, b: bool) -> None:
            assert in_order(a, b)
            result = rules.priority(a, rules.Some(b))
            assert isinstance(result, rules.Some) == (a or b)
    """
    output = check(project, source.replace("a or b", "a and b") if wrong else source)
    assert ("1 failed" if wrong else "1 passed") in output, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("wrong", [False, True])
def test_optional_helper_returns(project: Project, wrong: bool) -> None:
    source = """
        from loader import load_rules
        rules = load_rules("policies", "validation")

        def option(value: object) -> object:
            return rules.Nothing() if value is None else rules.Some(value)

        def label(flag: bool) -> object:
            if flag:
                result: object = rules.TooShort()
                return result
            return rules.Unused()

        def optional_label(flag: bool, missing: bool) -> object:
            if missing:
                return rules.Nothing()
            return rules.Some(label(flag))

        def present(flag: bool, missing: bool) -> bool:
            value = optional_label(flag, missing)
            if isinstance(value, rules.Some):
                return value.value == rules.TooShort()
            return False

        def test_option(a: str | None, b: str) -> None:
            assert rules.matches(option(a), b) == (a == b)

        def test_label(flag: bool, missing: bool) -> None:
            assert present(flag, missing) == (flag and not missing)
    """
    if wrong:
        source = source.replace("a == b", "a != b").replace("and not missing", "and missing")
    output = check(project, source)
    assert ("2 failed" if wrong else "2 passed") in output, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("reachable", [True, False])
def test_option_keeps_payload_exception_check(project: Project, reachable: bool) -> None:
    source = """
        from loader import load_rules
        rules = load_rules("policies", "validation")

        def label(flag: bool) -> object:
            if flag:
                raise ValueError("unavailable")
            return rules.Unused()

        def wrapped(flag: bool) -> object:
            if flag:
                return rules.Nothing()
            return rules.Some(label(flag))

        def test_wrapped(flag: bool) -> None:
            assert isinstance(wrapped(flag), rules.Nothing) == flag
    """
    output = check(project, source.replace("label(flag)", "label(True)") if reachable else source)
    assert ("1 failed" if reachable else "1 passed") in output, output
