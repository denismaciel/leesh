"""Empty set type inference leaves writes, ownership and proof obligations intact."""

from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

MODEL = """\
from dataclasses import dataclass
from enum import StrEnum

class Kind(StrEnum):
    LEFT = "left"
    RIGHT = "right"

@dataclass(frozen=True)
class Claim:
    kind: Kind
    score: int

@dataclass(frozen=True)
class Row:
    claims: tuple[Claim, ...]

def outer(groups: dict[int, list[Row]], key: int) -> int:
    kinds = set()
    if key in groups:
        for row in groups[key]:
            for claim in row.claims:
                if claim.score > 0:
                    kinds.add(claim.kind)
                    assert claim.kind in kinds
    return len(kinds)
"""


@pytest.mark.parametrize("valid", [True, False])
def test_nested_loop_infers_enum_without_inventing_entries(project: Project, valid: bool) -> None:
    source = (
        MODEL if valid else MODEL.replace("return len", "assert Kind.LEFT in kinds\n    return len")
    )
    status, output = verify(project, source)
    if valid:
        assert status == 0 and "PASS" in output, output
        code = next(project.root.rglob("outer.dfy.gen")).read_text()
        assert "kinds: set<Kind>" in code
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "change",
    [
        ("assert claim.kind in kinds", "kinds.add(claim.score)"),
        ("assert claim.kind in kinds", "kinds.add(42)"),
        ("kinds = set()", "kinds: set[int] = set()"),
        ("kinds = set()", "kinds = set()\n    alias = kinds"),
        ("kind: Kind", "kind: list[Kind]"),
        ("def outer", "def set() -> set[Kind]:\n    return set()\n\ndef outer"),
    ],
)
def test_incompatible_or_unsafe_writes_remain_blocked(
    project: Project, change: tuple[str, str]
) -> None:
    status, output = verify(project, MODEL.replace(*change))
    assert status == 1 and "BLOCKED" in output, output
