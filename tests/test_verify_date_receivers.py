"""Checked date receivers must evaluate exactly on the selected Python path."""

from __future__ import annotations

import textwrap

import pytest
from conftest import Project
from test_verify_results import verify

HELPER = """\
from datetime import date

def checked(n: int, d: date) -> date:
    if n <= 0:
        raise ValueError("nonpositive")
    return d

"""


def source(body: str, result: str = "str") -> str:
    return HELPER + f"def outer(n: int, d: date) -> {result}:\n" + textwrap.indent(body, "    ")


@pytest.mark.parametrize(
    ("body", "result"),
    [
        ("return checked(n * n + 1, d).isoformat()", "str"),
        ("return checked(n, d).isoformat() if n > 0 else 'unknown'", "str"),
        ("return 'unknown' if n <= 0 else checked(n, d).isoformat()", "str"),
        ("return checked(n, d).weekday() if n > 0 else -1", "int"),
        ("stamp = checked(n, d).isoformat() if n > 0 else 'unknown'\nreturn stamp", "str"),
    ],
)
def test_checked_date_receiver(project: Project, body: str, result: str) -> None:
    status, output = verify(project, source(body, result))
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize(
    ("body", "result"),
    [
        ("return checked(n, d).isoformat()", "str"),
        ("stamp = checked(n, d).isoformat()\nreturn 'ignored'", "str"),
        ("return checked(n, d).isoformat() if n >= 0 else 'unknown'", "str"),
        ("return 'unknown' if n < 0 else checked(n, d).isoformat()", "str"),
        ("return checked(n, d).weekday()", "int"),
    ],
)
def test_reachable_failure(project: Project, body: str, result: str) -> None:
    status, output = verify(project, source(body, result))
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "body",
    [
        "return isinstance(checked(n, d).isoformat(), str)",
        "return n >= 0 and checked(n, d).isoformat() == d.isoformat()",
        "return True if checked(n, d).isoformat() else False",
    ],
)
def test_unbound_receiver_cannot_lose_error(project: Project, body: str) -> None:
    status, output = verify(project, source(body, "bool"))
    assert status == 1 and "BLOCKED" in output, output


def test_static_method_cannot_discard_raising_receiver(project: Project) -> None:
    status, output = verify(
        project,
        """\
from dataclasses import dataclass

@dataclass(frozen=True)
class Stamp:
    n: int

    @staticmethod
    def isoformat() -> str:
        return "constant"

def make(n: int) -> Stamp:
    if n <= 0:
        raise ValueError()
    return Stamp(n)

def outer(n: int) -> str:
    return make(n).isoformat()
""",
    )
    assert status == 1 and "BLOCKED" in output, output
