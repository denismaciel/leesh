"""A local annotation never supplies a value for an uninitialized read."""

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
    source = "LIMIT = 7\ndef choose(n: int) -> int:\n" + textwrap.indent(body, "    ")
    project.write({"core.py": source})
    p = project.run(
        "verify",
        "check",
        "--auto",
        "--function",
        "choose",
        "--forbid-all-axioms",
        "--dafny",
        dafny,
        "core.py",
    )
    return p.stdout + p.stderr


@pytest.mark.parametrize("valid", [True, False])
def test_initialized_branches(project: Project, valid: bool) -> None:
    output = verify(
        project,
        f"""\
value: int
if n < 0:
    value = -n
elif n > 0:
    other = n
    value = other
else:
    return 0
assert value > {0 if valid else 1}
return value
""",
    )
    assert ("PASS " if valid else "assertion might not hold") in output, output


@pytest.mark.parametrize(
    "body",
    [
        "value: int\nvalue = n\nassert value == n\nreturn value",
        """\
value: int
match n:
    case 0:
        value = 0
    case _ as remaining:
        value = remaining
assert value == n
return value""",
    ],
)
def test_total_assignment(project: Project, body: str) -> None:
    output = verify(project, body)
    assert "PASS " in output, output


@pytest.mark.parametrize(
    "body",
    [
        "value: int\nif n:\n    value = 1\nreturn value",
        "value: int\nif n:\n    value = 1\nelse:\n    pass\nreturn value",
        "value: int\nif value:\n    value = 1\nelse:\n    value = 2\nreturn value",
        "value: int\nvalue = value + n\nreturn value",
        "value: int\nif n:\n    value = 1\nelse:\n    assert value\n    value = 2\nreturn value",
        "value: int\nif n:\n    value = 1\nelse:\n    return value\nreturn value",
        "LIMIT: int\nLIMIT = 3\nreturn LIMIT",
        "size = len([1])\nlen: int\nlen = 1\nreturn len",
        "n: int\nn = 5\nreturn n",
        "value: int\nvalue = 'bad'\nreturn 1",
        "value: int\nmatch n:\n    case 1:\n        value = 1\nreturn value",
        "value: int\nmatch n:\n    case value:\n        value = 1\nreturn value",
        "value: int\nmatch n:\n    case _ if n:\n        value = 1\nreturn value",
        "value: int\nvalue = 1\ndel value\nreturn value",
    ],
)
def test_block_uninitialized_or_shadowed(project: Project, body: str) -> None:
    output = verify(project, body)
    assert "BLOCKED " in output, output
