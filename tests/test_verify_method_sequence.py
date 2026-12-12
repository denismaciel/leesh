from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project


def verify(
    project: Project, body: str, *, rows: str = "((1,), (2, 3))", params: str = "flag: bool"
) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    source = (
        f"ROWS: tuple[tuple[int, ...], ...] = {rows}\n"
        f"def check({params}) -> int:\n" + textwrap.indent(body + "\nreturn 1", "    ")
    )
    project.write({"core.py": source})
    result = project.run(
        "verify", "check", "--auto", "--function", "check", "--dafny", dafny, "core.py"
    )
    return result.stdout + result.stderr


@pytest.mark.parametrize(
    ("expr", "expected"),
    [
        ("suffix == (0, *part)", "PASS"),
        ("suffix == [0, *part]", "BLOCKED"),
        ("part == tuple(part)", "PASS"),
        ("part == list(part)", "BLOCKED"),
    ],
)
def test_loop_over_literal_tuples_preserves_container_class(
    project: Project, expr: str, expected: str
) -> None:
    output = verify(
        project,
        f"""for part in ROWS:
    suffix = (0, *part)
    assert {expr}""",
    )
    assert expected + " " in output, output


@pytest.mark.parametrize(
    "body",
    [
        "items = [1]\nitems = tuple(items)\nassert items == [1]",
        "items = [1]\nif flag:\n    items = tuple(items)\nassert items == [1]",
        "items = [1]\nfor n in [1,2]:\n    assert items == [1]\n    items = tuple(items)",
        "items = [1]\nitems = items if flag else tuple(items)\nassert items == [1]",
        "items = [1]\nitems, n = ((1,), 2)\nassert items == [1]",
    ],
)
def test_method_rebindings_invalidate_previous_class(project: Project, body: str) -> None:
    output = verify(project, "for unused in [1]:\n    pass\n" + body)
    assert "BLOCKED " in output, output


def test_method_keeps_fresh_and_slice_classes(project: Project) -> None:
    output = verify(
        project,
        """for unused in [1]:
    items: list[int] = [1]
    items = items[:]
    assert items == [1]
    items = tuple(items)
    assert items == (1,)""",
    )
    assert "PASS " in output, output


def test_shadowing_named_constant_is_not_evidence(project: Project) -> None:
    output = verify(
        project, "for row in ROWS:\n    assert row == tuple(row)", params="ROWS: list[list[int]]"
    )
    assert "BLOCKED " in output, output
