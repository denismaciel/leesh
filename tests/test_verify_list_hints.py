"""Empty list inference preserves constructor guards and element checks."""

from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

MODEL = """\
from dataclasses import dataclass

@dataclass(frozen=True)
class Count:
    n: int

    def __post_init__(self) -> None:
        if self.n < 0:
            raise ValueError()

@dataclass(frozen=True)
class Other:
    n: int

def outer(rows: list[list[int]]) -> tuple[Count, ...]:
    result = []
    for row in rows:
        for n in row:
            if n >= 0:
                result.append(Count(n))
    return tuple(result)
"""


def test_known_constructor_in_nested_loop(project: Project) -> None:
    status, output = verify(project, MODEL)
    assert status == 0 and "PASS" in output, output
    code = next(project.root.rglob("outer.dfy.gen")).read_text()
    assert "seq<Count>" in code
    # Both loops carry the accumulator's record invariant; the ensures stays.
    invariants = [
        line
        for line in code.splitlines()
        if line.strip().startswith("invariant") and ".n >= 0" in line
    ]
    assert len(invariants) == 2, code
    ensures = [line for line in code.splitlines() if line.strip().startswith("ensures")]
    assert any(".n >= 0" in line for line in ensures), code


def test_constructor_guard_still_required(project: Project) -> None:
    status, output = verify(project, MODEL.replace("if n >= 0:", "if n < 0:"))
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "change",
    [
        ("result = []", "result: list[int] = []"),
        ("result = []", "result = []\n    alias = result"),
        ("Count(n)", "Count('invalid')"),
        ("return tuple(result)", "result.append(0)\n    return tuple(result)"),
        ("return tuple(result)", "result.append(Other(0))\n    return tuple(result)"),
    ],
)
def test_incompatible_append_remains_blocked(project: Project, change: tuple[str, str]) -> None:
    status, output = verify(project, MODEL.replace(*change))
    assert status == 1 and "BLOCKED" in output, output
