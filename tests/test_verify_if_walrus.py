"""Leading assignment expressions in Python if statements."""

from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project


def verify(project: Project, body: str) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    source = (
        "LIMIT = 5\n"
        "def first(xs: list[int]) -> int | None:\n"
        "    for item in xs:\n"
        "        return item\n"
        "    return None\n"
        "def outer(xs: list[int], opt: int | None) -> int:\n" + textwrap.indent(body, "    ")
    )
    project.write({"core.py": source})
    result = project.run(
        "verify",
        "check",
        "--auto",
        "--function",
        "outer",
        "--out",
        str(project.root / "out"),
        "--dafny",
        dafny,
        "core.py",
    )
    return result.stdout + result.stderr


@pytest.mark.parametrize(
    "body",
    [
        """\
if (value := first(xs)) is not None:
    return value + 1
return 0""",
        """\
if xs:
    if (item := xs[0]):
        return item
return 0""",
        """\
if (x := opt) is None:
    return 0
return x + 1""",
        """\
if not (size := len(xs)):
    assert size == 0
    return size
return xs[size - 1]""",
        """\
if (x := len(xs)) and xs[0] > 0:
    return x
return x""",
        """\
for item in xs:
    if (x := item) > 0:
        assert x == item
        return x
return 0""",
        """\
for item in xs:
    assert item == item
if (x := opt) is not None:
    return x + 1
assert x is None
return 0""",
    ],
)
def test_leading_walrus(project: Project, body: str) -> None:
    output = verify(project, body)
    assert "PASS " in output, output


@pytest.mark.parametrize(
    "body",
    [
        """\
names = {1: 1}
if (name := names.get(2)) is None:
    return names[2]
return name""",
        "if (size := len(xs)):\n    return size\nassert size > 0\nreturn 0",
        "if (value := xs[0]):\n    return value\nreturn 0",
        "for item in xs:\n    if (x := item) > 0:\n        assert x < 0\nreturn 0",
    ],
)
def test_walrus_checks_value_and_both_paths(project: Project, body: str) -> None:
    output = verify(project, body)
    assert "FAIL " in output, output


@pytest.mark.parametrize(
    "body",
    [
        "if xs and (x := xs[0]):\n    return x\nreturn 0",
        "if 1 < (x := len(xs)):\n    return x\nreturn 0",
        "if (opt := 1):\n    return opt\nreturn 0",
        "if (LIMIT := LIMIT):\n    return LIMIT\nreturn 0",
        "count = len(xs)\nif (len := count):\n    return len\nreturn 0",
        "if (x := x + 1):\n    return x\nreturn 0",
    ],
)
def test_conditional_and_shadowed_writes_stay_blocked(project: Project, body: str) -> None:
    output = verify(project, body)
    assert "BLOCKED " in output, output
