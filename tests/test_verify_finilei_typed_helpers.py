"""Only actual call-site types may narrow Finilei wrapper checks."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

RULES = """\
pub def echo(x: Option[String]) -> Option[String]:
    x

pub def number(x: Option[Int]) -> Option[Int]:
    x
"""

CLIENT = """\
from loader import load_rules
rules = load_rules("policies", "validation")

def digits(x: object) -> str | None:
    if isinstance(x, rules.Some):
        return str(x.value)
    return None

def present(x: object) -> bool:
    if isinstance(x, rules.Nothing):
        return False
    return True

"""


def verify(project: Project, body: str) -> str:
    if not os.getenv("LEESH_FINILEI_ADAPTER"):
        pytest.skip("Finilei adapter unavailable")
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "loader.py": """\
import importlib

def load_rules(package: str, name: str):
    return importlib.import_module(f"{package}.{name}")
""",
            "policies/validation.fini": RULES,
            "test_wrappers.py": CLIENT + body,
        }
    )
    p = project.run(
        "verify",
        "check",
        "--python-tests",
        "--forbid-all-axioms",
        "--dafny",
        dafny,
        "test_wrappers.py",
    )
    return p.stdout + p.stderr


@pytest.mark.parametrize("valid", [True, False])
def test_typed_helpers(project: Project, valid: bool) -> None:
    output = verify(
        project,
        f"""\
def test_empty() -> None:
    assert digits(rules.Nothing()) is {"None" if valid else "not None"}

def test_present(s: str) -> None:
    assert {"" if valid else "not "}present(rules.Some(s))

def test_selected(s: str, flag: bool) -> None:
    selected = rules.Some(s) if flag else rules.Nothing()
    assert digits(selected) == (s if {"flag" if valid else "not flag"} else None)
""",
    )
    assert ("3 passed" if valid else "3 failed") in output, output


def test_unknown_stays_open(project: Project) -> None:
    output = verify(
        project,
        """\
def test_open(x: object) -> None:
    assert digits(x) is None

def test_other(flag: bool, n: int, s: str) -> None:
    selected = rules.Some(s) if flag else rules.Some(n)
    assert present(selected)
""",
    )
    assert "2 blocked" in output, output


def test_known_false_test_still_checks_payload(project: Project) -> None:
    output = verify(
        project,
        """
def checked(s: str) -> str:
    assert s != ""
    return s

def test_checked() -> None:
    assert not isinstance(rules.Some(checked("")), rules.Nothing)
""",
    )
    assert "1 failed" in output and "assertion might not hold" in output, output
