"""Checked paths through frozen dataclass validators."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

SNAPSHOT = """\
from collections.abc import Sequence
from dataclasses import dataclass

@dataclass(frozen=True)
class Snapshot:
    kind: str | None
    data: Sequence[int] | None

    def __post_init__(self) -> None:
        object.__setattr__(self, "data", tuple(self.data) if self.data is not None else None)
        if self.kind == "pair" and (not self.data or len(self.data) != 2):
            raise ValueError("two items required")
"""


def check(project: Project, source: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"test_snapshot.py": source})
    result = project.run(
        "verify",
        "check",
        "--python-tests",
        "--dafny",
        dafny,
        "--forbid-all-axioms",
        "test_snapshot.py",
    )
    output = result.stdout + result.stderr
    return result.returncode, output


@pytest.mark.parametrize("valid", [True, False])
def test_optional_snapshot(project: Project, valid: bool) -> None:
    status, output = check(
        project,
        SNAPSHOT
        + f"""
def test_pair() -> None:
    record = Snapshot("pair", [3, 5])
    assert record.data is not None
    assert record.data[0] == {3 if valid else 5}
""",
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "change",
    [
        ("[3, 5]", "[3]"),
        ("[3, 5]", "[]"),
        ("tuple(self.data)", "list(self.data)"),
        ("Sequence[int]", "list[int]"),
        ("tuple(self.data)", "tuple([])"),
        ("@dataclass", "tuple = list\n@dataclass"),
        ("assert True", "assert record.data == [3, 5]"),
    ],
)
def test_reject_invalid_or_ambiguous_snapshot(project: Project, change: tuple[str, str]) -> None:
    source = (
        SNAPSHOT
        + """
def test_pair() -> None:
    record = Snapshot("pair", [3, 5])
    assert True
"""
    )
    status, output = check(project, source.replace(*change))
    assert status == 1 and "BLOCKED" in output, output
