"""Eager, read-only local traversals finish before a subsequent mutation."""

from __future__ import annotations

import textwrap

import pytest
from conftest import Project
from test_verify_results import verify


def check(project: Project, body: str) -> tuple[int, str]:
    return verify(
        project,
        "def outer() -> int:\n"
        "    items = [1, 2]\n"
        + textwrap.indent(body, "    ")
        + "\n    items.append(3)\n    return len(items)",
    )


@pytest.mark.parametrize(
    "read",
    [
        "first = next((x for x in items if x == 1), 0)\nassert first == 1",
        "total = 0\nfor x in items:\n    total += x",
        "i = items.index(2)\nassert i == 1",
        "n = items.count(1)\nassert n == 1",
        "snapshot = sorted(items)\nassert len(snapshot) == 2",
    ],
)
def test_read_then_mutate(project: Project, read: str) -> None:
    status, output = check(project, read)
    assert status == 0 and "PASS" in output, output


def test_joined_snapshot_survives_write(project: Project) -> None:
    status, output = verify(
        project,
        """\
def outer() -> str:
    items = ["a"]
    before = "".join(items)
    items.append("b")
    assert before == "a"
    return "".join(items)
""",
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize(
    "escape",
    [
        "for item in items:\n    items.append(item)",
        "for item in items:\n    alias = items",
        "for item in items:\n    items = []",
        "for items in items:\n    pass",
        "later = (x for x in items)",
        "later = lambda: items.count(1)",
        "first = next((items for x in items), 0)",
        "first = next((x for x in items), items)",
        "first = next((x for x in items if items.append(x)), 0)",
        "next = tuple\nfirst = next((x for x in items), 0)",
        "sorted = tuple\nsnapshot = sorted(items)",
        "i = items.index(items)",
        "alias = items.count",
    ],
)
def test_iteration_or_escape_stays_blocked(project: Project, escape: str) -> None:
    status, output = check(project, escape)
    assert status == 1 and "possible alias" in output, output


def test_read_obligations_are_preserved(project: Project) -> None:
    status, output = check(project, "i = items.index(3)")
    assert status == 1 and "precondition" in output, output
