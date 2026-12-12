"""Fresh set updates from side-effect-free sequence projections."""

from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

RECORDS = """\
from dataclasses import dataclass, field

@dataclass(frozen=True, slots=True)
class Evidence:
    code: str
    excerpt: str | None = None

@dataclass(frozen=True, slots=True)
class Row:
    evidence: Evidence
"""

BODY = """
def outer(first: Row, rows: list[Row]) -> int:
    evidence: set[Evidence] = set()
    evidence.add(first.evidence)
    evidence.update(row.evidence for row in rows)
    assert first.evidence in evidence
    if len(rows) > 0:
        assert rows[0].evidence in evidence
    return len(evidence)
"""


@pytest.mark.parametrize("valid", [True, False])
def test_projection_preserves_existing_and_new_elements(project: Project, valid: bool) -> None:
    body = BODY if valid else BODY.replace("rows[0].evidence in", "rows[0].evidence not in")
    status, output = verify(project, RECORDS + body)
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


def test_identity_projection(project: Project) -> None:
    status, output = verify(
        project,
        """\
def outer(values: tuple[int, ...]) -> int:
    items: set[int] = set()
    items.update(x for x in values)
    if len(values) > 0:
        assert values[0] in items
    return len(items)
""",
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize(
    "change",
    [
        ("excerpt: str | None = None", "excerpt: list[str]"),
        ("excerpt: str | None = None", "excerpt: str | None = field(default=None, compare=False)"),
        ("excerpt: str | None = None", "def __hash__(self): return 42"),
        (
            "row.evidence for row in rows",
            "row.evidence for row in rows if row.evidence not in evidence",
        ),
        ("row.evidence for row in rows", "row.evidence for row in rows if row.evidence.code"),
        ("row.evidence for row in rows", "rows[99].evidence for row in rows"),
        ("row.evidence for row in rows", "x for x in evidence"),
        ("row.evidence for row in rows", "(row.evidence for row in rows), []"),
        ("evidence.update(", "alias = evidence\n    evidence.update("),
        ("rows: list[Row]", "rows: set[Row]"),
        ("evidence: Evidence", "def evidence(self): return Evidence('x')"),
    ],
)
def test_unsupported_update_stays_blocked(project: Project, change: tuple[str, str]) -> None:
    status, output = verify(project, (RECORDS + BODY).replace(*change))
    assert status == 1 and "BLOCKED" in output, output


def test_borrowed_set_does_not_become_owned(project: Project) -> None:
    status, output = verify(
        project,
        """\
def outer(values: list[int], items: set[int]) -> int:
    items.update(x for x in values)
    return len(items)
""",
    )
    assert status == 1 and "BLOCKED" in output, output
