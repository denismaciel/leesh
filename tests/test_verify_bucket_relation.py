"""Checked domain relation between an index and conditional grouping."""

from __future__ import annotations

import pytest
from conftest import Project
from test_verify_results import verify

MODEL = """\
from dataclasses import dataclass

@dataclass(frozen=True)
class Event:
    name: str
    group: int

def outer(events: list[Event], extra: Event) -> int:
    index: dict[str, list[Event]] = {}
    groups: dict[int, list[Event]] = {}
    for event in events:
        index.setdefault(event.name, []).append(event)
        if event.group > 0:
            groups.setdefault(event.group, []).append(event)
    count = 0
    if extra.group in groups:
        for item in groups[extra.group]:
            count += len(index[item.name])
    return count
"""


def test_index_covers_all_grouped_items(project: Project) -> None:
    status, output = verify(project, MODEL)
    assert status == 0 and "PASS" in output, output
    code = next(project.root.rglob("outer.dfy.gen")).read_text()
    assert "invariant forall bucket'key, bucket'i" in code
    assert "groups[bucket'key][bucket'i].name in index" in code


def test_preexisting_group_requires_coverage_at_loop_entry(project: Project) -> None:
    source = MODEL.replace(
        "for event in events:",
        "groups.setdefault(extra.group, []).append(extra)\n    for event in events:",
    )
    status, output = verify(project, source)
    assert status == 1 and "invariant could not be proved on entry" in output, output


@pytest.mark.parametrize(
    "change",
    [
        ("event.name, []", "extra.name, []"),
        ("event.group, []).append(event)", "event.group, []).append(extra)"),
        ("index[item.name]", "index[extra.name]"),
        ("index.setdefault", "if event.group < 0:\n            index.setdefault"),
    ],
)
def test_incomplete_or_unrelated_index_remains_unproven(
    project: Project, change: tuple[str, str]
) -> None:
    status, output = verify(project, MODEL.replace(*change))
    assert status == 1 and "element might not be in domain" in output, output
