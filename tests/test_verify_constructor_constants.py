"""Optional sequence snapshots retain the origin of immutable constants."""

from __future__ import annotations

import pytest
from conftest import Project
from test_verify_constructor_literals import SNAPSHOT, check

PAIR = "CHOICES: tuple[int, ...] = (4, 8)\n"
BODY = """
def test_pair() -> None:
    record = Snapshot("pair", CHOICES)
    assert record.data is not None
    assert record.data[1] == 8
"""


@pytest.mark.parametrize("imported", [True, False])
def test_constant_snapshot(project: Project, imported: bool) -> None:
    project.write({"catalog.py": PAIR})
    binding = "from catalog import CHOICES\n" if imported else PAIR
    status, output = check(project, binding + SNAPSHOT + BODY)
    assert status == 0 and "PASS" in output, output


def test_false_snapshot_claim_fails(project: Project) -> None:
    status, output = check(project, PAIR + SNAPSHOT + BODY.replace("== 8", "== 4"))
    assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "binding",
    [
        "CHOICES: tuple[int, ...] = (4,)\n",
        PAIR + "CHOICES = (1, 2)\n",
        PAIR + "CHOICES: tuple[int, ...] = (1, 2)\n",
        PAIR + "def reset():\n    global CHOICES\n    CHOICES = (4,)\n",
        "CHOICES: tuple[int, ...] = (4, 4 + 4)\n",
    ],
)
def test_ambiguous_or_invalid_snapshot_blocked(project: Project, binding: str) -> None:
    project.write({"catalog.py": binding})
    status, output = check(project, "from catalog import CHOICES\n" + SNAPSHOT + BODY)
    assert status == 1 and "BLOCKED" in output, output


def test_parameter_is_not_previously_registered_constant(project: Project) -> None:
    source = (
        PAIR
        + SNAPSHOT
        + """
first = Snapshot("pair", CHOICES)

def test_parameter(CHOICES: tuple[int, ...]) -> None:
    assert first.data is not None
    record = Snapshot("pair", CHOICES)
    assert record.data is not None
"""
    )
    status, output = check(project, source)
    assert status == 1 and "BLOCKED" in output, output


@pytest.mark.parametrize("mutation", ["", "alias = CHOICES\nalias.clear()\n"])
def test_mutable_import_refused(project: Project, mutation: str) -> None:
    project.write({"catalog.py": "CHOICES: list[int] = [4, 8]\n" + mutation})
    status, output = check(project, "from catalog import CHOICES\n" + SNAPSHOT + BODY)
    assert status == 1 and "mutable module list `CHOICES`" in output, output
