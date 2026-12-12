"""Checked dataclass field parsing from fixed keyword comprehensions."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

HEADER = """\
from dataclasses import dataclass

def text_value(raw: str | None) -> str:
    if raw is None:
        raise ValueError()
    return raw

@dataclass(frozen=True, kw_only=True)
class Address:
    street: str
    city: str
"""

BUILD = 'Address(**{part: text_value(data.get(part)) for part in ("street", "city")})'


def verify(project: Project, source: str) -> tuple[str, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"core.py": HEADER + source})
    out = project.root / "out"
    result = project.run(
        "verify",
        "check",
        "--auto",
        "--function",
        "outer",
        "--out",
        str(out),
        "--dafny",
        dafny,
        "core.py",
    )
    code = next(out.rglob("outer.dfy.gen"), None)
    return result.stdout + result.stderr, code.read_text() if code else ""


@pytest.mark.parametrize("keys", ['("street", "city")', '["city", "street"]'])
def test_expanded_keywords_keep_binding_and_checks(project: Project, keys: str) -> None:
    build = BUILD.replace('("street", "city")', keys)
    output, code = verify(
        project,
        f"""\

def outer(data: dict[str, str]) -> Address:
    if "street" not in data or "city" not in data:
        return Address(street="", city="")
    value = {build}
    assert value.street == data["street"]
    assert value.city == data["city"]
    return value
""",
    )
    assert "PASS " in output, output
    assert code.count(".Ok?") >= 2


def test_classmethod_keeps_second_parser_failure(project: Project) -> None:
    output, code = verify(
        project,
        f"""\

    @classmethod
    def from_data(cls, data: dict[str, str]) -> Address:
        return {BUILD.replace("Address(", "cls(")}

def outer() -> Address:
    return Address.from_data({{"street":"X"}})
""",
    )
    assert "FAIL " in output and "assertion might not hold" in output, output
    assert code.count(".Ok?") >= 2


def test_missing_subscript_still_fails(project: Project) -> None:
    output, _ = verify(
        project,
        """\

def outer(data: dict[str, str]) -> Address:
    return Address(**{key:data[key] for key in ["street","city"]})
""",
    )
    assert "FAIL " in output, output


def test_expanded_arguments_do_not_bypass_post_init(project: Project) -> None:
    output, _ = verify(
        project,
        """\

    def __post_init__(self) -> None:
        if self.city == "city":
            raise ValueError()

def outer() -> Address:
    return Address(**{key:key for key in ["street","city"]})
""",
    )
    assert "FAIL " in output, output


@pytest.mark.parametrize(
    "build",
    [
        BUILD.replace('"street"', '"street","street"'),
        BUILD.replace('"city"', '"zip"'),
        BUILD.replace('"city"', "other"),
        BUILD.replace('"city"', "123"),
        BUILD.replace('"city")', '"city") if part'),
        BUILD.replace('"city")', '"city") for x in data'),
        BUILD.replace("part:", '"city":'),
        BUILD.replace("get(part)", "get(other)"),
        BUILD.replace("part:", "data:").replace("for part", "for data"),
        BUILD.replace("part", "text_value"),
        BUILD.replace("text_value(data.get(part))", '(lambda part: part)("street")'),
        BUILD.replace("Address(**", 'Address(street="fixed", **'),
    ],
)
def test_dynamic_duplicate_or_shadowed_fields_blocked(project: Project, build: str) -> None:
    output, _ = verify(
        project,
        f"""\

def outer(data: dict[str, str], other: str) -> Address:
    return {build}
""",
    )
    assert "BLOCKED " in output, output


def test_workspace_parser_cannot_be_replaced_by_builtin(project: Project) -> None:
    output, _ = verify(
        project,
        """\

def str(value: str) -> str:
    raise ValueError()

def outer() -> Address:
    return Address(**{key:str(key) for key in ["street","city"]})
""",
    )
    assert "BLOCKED " in output, output
