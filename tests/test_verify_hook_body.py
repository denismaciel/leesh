"""Verify ordinary Python statements inside frozen dataclass construction."""

from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

MODEL = """\
from dataclasses import dataclass, replace

def adjusted(value: int) -> int:
    return value + 1

def validate(value: int) -> None:
    if value < 0:
        raise ValueError("negative")

@dataclass(frozen=True)
class Record:
    value: int
    normalize: bool

    def __post_init__(self) -> None:
        old = self.value
        if self.normalize:
            object.__setattr__(self, "value", adjusted(old))
        validate(self.value)
        assert self.value >= old

"""


@pytest.mark.parametrize("safe", [True, False])
@pytest.mark.parametrize("replace", [True, False])
def test_conditional_update_and_validator(project: Project, safe: bool, replace: bool) -> None:
    arg = "n*n - 1" if safe else "n"
    make = f"replace(Record(0, True), value={arg})" if replace else f"Record({arg}, True)"
    status, output = verify(
        project,
        MODEL
        + f"""
def outer(n: int) -> Record:
    record = {make}
    assert record.value == ({arg}) + 1
    return record
""",
    )
    assert (status == 0) == safe and "BLOCKED" not in output, output


@pytest.mark.parametrize("safe", [True, False])
def test_symbolic_branch_and_early_return(project: Project, safe: bool) -> None:
    status, output = verify(
        project,
        MODEL.replace("validate(self.value)", "return")
        + f"""
def outer(n: int, flag: bool) -> Record:
    record = Record(n, flag)
    assert record.value == {"(n + 1 if flag else n)" if safe else "n"}
    return record
""",
    )
    assert (status == 0) == safe and "BLOCKED" not in output, output


@pytest.mark.parametrize(
    "change",
    [
        "other = self",
        "self = Record(0, True)",
        'object.__setattr__(self, "missing", 0)',
        'object.__setattr__(self, "value", "wrong")',
        "Record(0, True)",
        "print(old)",
    ],
)
def test_unsupported_hook_fails_closed(project: Project, change: str) -> None:
    status, output = verify(
        project,
        MODEL.replace("validate(self.value)", change)
        + "def outer() -> Record:\n    return Record(0, True)\n",
    )
    assert status != 0 and "BLOCKED" in output, output


@pytest.mark.parametrize("safe", [True, False])
def test_validation_method(project: Project, safe: bool) -> None:
    status, output = verify(
        project,
        MODEL.replace("validate(self.value)", "self.check(0)")
        + f"""
    def check(self, limit: int) -> None:
        if self.value < limit:
            raise ValueError()

def outer(n: int) -> Record:
    return Record({"n*n" if safe else "n"}, False)
""",
    )
    assert (status == 0) == safe and "BLOCKED" not in output, output


@pytest.mark.parametrize("safe", [True, False])
def test_nested_record(project: Project, safe: bool) -> None:
    status, output = verify(
        project,
        MODEL
        + f"""
@dataclass(frozen=True)
class Envelope:
    data: Record

    def __post_init__(self) -> None:
        raw = self.data.value
        object.__setattr__(self, "data", Record(raw - 1, {"True" if safe else "False"}))

def outer(n: int) -> Envelope:
    return Envelope(Record(n*n, False))
""",
    )
    assert (status == 0) == safe and "BLOCKED" not in output, output


def test_later_local_binding_hides_global_validator(project: Project) -> None:
    status, output = verify(
        project,
        MODEL.replace("assert self.value >= old", "validate = 1")
        + "def outer() -> Record:\n    return Record(0, True)\n",
    )
    assert status != 0 and "BLOCKED" in output, output
