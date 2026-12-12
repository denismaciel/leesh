from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
HELPERS = """\
def copy_values(xs: list[int]) -> list[int]:
    result: list[int] = []
    for x in xs:
        result.append(x)
    return result

def size(xs: list[int]) -> int:
    return len(xs)

def scrub(text: str) -> str:
    for marker in ["x", "y"]:
        text = text.replace(marker, " ")
    return text

def checked(xs: list[int]) -> list[int]:
    result = copy_values(xs)
    assert len(result) > 0
    return result

"""


def verify(project: Project, body: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            CORE: HELPERS
            + "def outer(xs: list[int]) -> int:\n"
            + textwrap.indent(textwrap.dedent(body), "    ")
        }
    )
    result = project.run("verify", "check", "--auto", "--function", "outer", "--dafny", dafny, CORE)
    return result.returncode, result.stdout + result.stderr


@pytest.mark.parametrize(
    "body",
    [
        "return size(copy_values(xs))",
        "return len([x for x in copy_values(xs)])",
        """return len(f"{scrub('a')} and {scrub('b')}")""",
        "return len(copy_values(copy_values(xs)))",
        "return len(copy_values(xs)) + len(xs)",
        "return size(xs=copy_values(xs))",
        "if copy_values(xs):\n    return 1\nreturn 0",
        "assert len(copy_values(xs)) >= 0\nreturn 0",
        "out: list[int] = []\nout.extend(copy_values(xs))\nreturn len(out)",
        "out: list[int] = []\nfor x in xs:\n    out.append(size(copy_values(xs)))\nreturn len(out)",
    ],
)
def test_eager_helper(project: Project, body: str) -> None:
    status, output = verify(project, body)
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize(
    "body",
    [
        "return copy_values(xs)[0]",
        "return len(checked(xs))",
        "return len(copy_values([xs[0]]))",
        "assert len(copy_values(xs)) < 0\nreturn 1",
    ],
)
def test_unsafe_argument_or_use(project: Project, body: str) -> None:
    status, output = verify(project, body)
    assert status == 1 and "FAIL" in output, output


@pytest.mark.parametrize(
    "body",
    [
        "return len(copy_values(xs)) if xs else 0",
        "if xs and copy_values(xs):\n    return 1\nreturn 0",
        "return xs[0] + len(copy_values(xs))",
        "while copy_values(xs):\n    return 1\nreturn 0",
        "return len([copy_values(xs) for x in xs])",
        """return len(f"{scrub('a')!r}")""",
        """return len(f"{scrub('a')} {scrub('b')!r}")""",
    ],
)
def test_do_not_move_conditional_deferred_or_later_calls(project: Project, body: str) -> None:
    status, output = verify(project, body)
    assert status == 1 and "BLOCKED" in output, output
