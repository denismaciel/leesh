"""Checked string search in direct helper calls."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

HELPER = """\
def choose[T](raw: object, options: tuple[T, ...]) -> T:
    for option in options:
        if raw == option:
            return option
    raise ValueError(f"Expected {', '.join(map(str, options))}")

"""
STRINGS = HELPER.replace(
    "choose[T](raw: object, options: tuple[T, ...]) -> T",
    "choose(raw: str, options: tuple[str, ...]) -> str",
).replace("f\"Expected {', '.join(map(str, options))}\"", '"invalid"')


def verify(project: Project, source: str, target: str = "outer") -> tuple[str, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"core.py": source})
    out = project.root / "out"
    result = project.run(
        "verify",
        "check",
        "--auto",
        "--function",
        target,
        "--out",
        str(out),
        "--dafny",
        dafny,
        "core.py",
    )
    generated = next(out.rglob(f"{target}.dfy.gen"), None)
    return result.stdout + result.stderr, generated.read_text() if generated else ""


@pytest.mark.parametrize("helper", [HELPER, STRINGS])
def test_choice_proves_bound_value_once(project: Project, helper: str) -> None:
    output, code = verify(
        project,
        helper
        + """\
def outer(raw: str, options: tuple[str, ...]) -> str:
    if raw in options:
        result = choose(raw, options)
        assert result == raw
        return result
    return ""
""",
    )
    assert "PASS " in output, output
    assert code.count("var candidate'") == code.count("var choices'") == 1
    assert "assert candidate'" in code and " in choices'" in code


@pytest.mark.parametrize("raw", ['"a"', '"c"'])
def test_choice_in_record(project: Project, raw: str) -> None:
    output, code = verify(
        project,
        HELPER
        + f"""\
from dataclasses import dataclass
from typing import get_args, Literal
Options = Literal["a","b"]

@dataclass(frozen=True)
class Record:
    value: str

def outer() -> Record:
    return Record(value=choose({raw}, get_args(Options)))
""",
    )
    assert ("PASS " if raw == '"a"' else "FAIL ") in output, output
    assert " in choices'" in code


@pytest.mark.parametrize("value", ['"a"', '"b"', "True"])
def test_choice_requires_text_tag(project: Project, value: str) -> None:
    output, code = verify(
        project,
        HELPER
        + f"""\
def outer() -> str:
    raw: object = {value}
    return choose(raw, ("a", "a"))
""",
    )
    assert ("PASS " if value == '"a"' else "FAIL ") in output, output
    assert ".PyText?" in code and ".py_text in choices'" in code


def test_choice_checks_argument_even_when_discarded(project: Project) -> None:
    output, _ = verify(
        project,
        HELPER
        + """\
def outer(xs: list[str]) -> str:
    _ = choose(xs[0], ("a","b"))
    return ""
""",
    )
    assert "FAIL " in output, output


def test_choice_cannot_bypass_constructor_guard(project: Project) -> None:
    output, _ = verify(
        project,
        HELPER
        + """\
from dataclasses import dataclass

@dataclass(frozen=True)
class Record:
    value: str
    def __post_init__(self) -> None:
        if self.value == "bad":
            raise ValueError()

def outer() -> Record:
    return Record(choose("bad", ("bad","good")))
""",
    )
    assert "FAIL " in output, output


def test_choice_root_preserves_failure(project: Project) -> None:
    output, code = verify(project, STRINGS, "choose")
    assert "PASS " in output, output
    assert "return Err(" in code and "while " in code and "candidate'" not in code


@pytest.mark.parametrize(
    "helper",
    [
        STRINGS.replace("raw == option", "raw != option"),
        STRINGS.replace("option", "raw").replace("raws", "options"),
        STRINGS.replace('"invalid"', '(yield "invalid")'),
        STRINGS.replace("return option", 'return "other"'),
        "#@ requires false\n" + STRINGS,
        "@unknown\n" + STRINGS,
    ],
)
def test_choice_near_misses_keep_full_method(project: Project, helper: str) -> None:
    output, code = verify(
        project,
        helper
        + """\
def outer() -> str:
    return choose("a", ("a", "b"))
""",
    )
    assert "candidate'" not in code, output


def test_choice_does_not_remove_handler(project: Project) -> None:
    output, code = verify(
        project,
        STRINGS
        + """\
def outer() -> str:
    try:
        return choose("z", ("a","b"))
    except ValueError:
        return ""
""",
    )
    assert "BLOCKED " in output and "candidate'" not in code, output


def test_choice_cannot_ignore_later_local_binding(project: Project) -> None:
    output, _ = verify(
        project,
        STRINGS
        + """\
def outer() -> str:
    value = choose("a", ("a","b"))
    choose = "shadow"
    return value
""",
    )
    assert "BLOCKED " in output and "shadowed" in output, output
