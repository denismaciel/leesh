"""Checked field reads on helpers that can raise."""

from __future__ import annotations

import textwrap

import pytest
from conftest import Project
from test_verify_results import verify

HELPERS = """\
from dataclasses import dataclass
from enum import Enum
from typing import ClassVar

class Flag(Enum):
    YES = True
    NO = False

def parse(n: int) -> Flag:
    if n < 0:
        raise ValueError("negative")
    return Flag(n > 0)

@dataclass(frozen=True)
class Record:
    tag: ClassVar[bool] = True
    enabled: bool

    @property
    def static(self) -> bool:
        return True

def read(n: int) -> Record:
    if n < 0:
        raise ValueError("negative")
    return Record(n > 0)

"""


def source(body: str, result: str = "bool") -> str:
    return HELPERS + f"def outer(n: int) -> {result}:\n" + textwrap.indent(body, "    ")


@pytest.mark.parametrize("expr", ["parse(n).value", "read(n).enabled"])
@pytest.mark.parametrize("valid", [True, False])
def test_field_checked_only_when_selected(project: Project, expr: str, valid: bool) -> None:
    output_expr = f"{expr} if n >= {0 if valid else -1} else False"
    status, output = verify(project, source(f"return {output_expr}"))
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_enum_field_in_constructor(project: Project, valid: bool) -> None:
    value = "n * n" if valid else "n"
    body = f"return Record(enabled=parse({value}).value)"
    status, output = verify(project, source(body, "Record"))
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("expr", ["parse(0).value", "read(0).enabled"])
def test_field_content_is_preserved(project: Project, expr: str) -> None:
    status, output = verify(project, source(f"flag = {expr}\nassert flag\nreturn flag"))
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "body",
    [
        "flag = read(n).enabled\nreturn True",
        "return parse(n).value",
    ],
)
def test_eager_binding_observes_failure(project: Project, body: str) -> None:
    status, output = verify(project, source(body))
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "body",
    [
        "return read(n).static",
        "return read(n).tag",
        "return isinstance(parse(n).value, bool)",
        "return True if read(n).enabled else False",
    ],
)
def test_non_field_or_unbound_reads_remain_blocked(project: Project, body: str) -> None:
    status, output = verify(project, source(body))
    assert status == 1 and "BLOCKED" in output, output
