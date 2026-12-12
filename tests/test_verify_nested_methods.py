from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

HELPERS = """\
def render(x: int) -> str:
    text = ""
    for i in [x]:
        text = str(i)
    return text

def checked(x: int) -> str:
    value = render(x)
    assert x > 0
    return value

def threatening(x: int) -> str:
    value = render(x)
    if x == 0:
        raise ValueError()
    return value

"""


def verify(project: Project, body: str) -> str:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    source = (
        HELPERS
        + "def outer(xs: list[int], opt: int | None) -> str:\n"
        + textwrap.indent(body, "    ")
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
        'return f"{str(1)}-{render(2)}"',
        'return render(xs[0]) if xs else ""',
        'return "empty" if not xs else render(xs[0])',
        'return render(opt) if opt is not None else ""',
        "return render(xs[0]) if xs else render(0)",
        'value = render(opt) if opt is not None else None\nreturn value or ""',
        'value = render(xs[0]) if xs else "x"\nif not xs:\n    assert value == "x"\nreturn value',
        'return ",".join(render(x) for x in xs)',
        'items = [render(x) for x in xs]\nassert len(items) == len(xs)\nreturn ",".join(items)',
        'return ",".join(render(xs[0]) for _ in xs)',
    ],
)
def test_conditional_and_per_element_calls(project: Project, body: str) -> None:
    output = verify(project, body)
    assert "PASS " in output, output


@pytest.mark.parametrize(
    "body",
    [
        'return f"{str(xs[0])}-{render(2)}"',
        'return render(xs[0]) if not xs else ""',
        "return render(0) if xs else render(xs[0])",
        'return checked(0) if xs else ""',
        'return ",".join(render(xs[1]) for x in xs)',
        'items = [render(x) for x in xs]\nassert len(items) > 0\nreturn ""',
        'items = [render(xs[1]) for x in xs]\nreturn ""',
    ],
)
def test_selected_branch_and_iteration_still_need_proofs(project: Project, body: str) -> None:
    output = verify(project, body)
    assert "FAIL " in output, output


@pytest.mark.parametrize(
    "body",
    [
        'return ",".join(render(1) for render in xs)',
        'return threatening(0) if xs else ""',
        'return ",".join(threatening(x) for x in xs)',
        'return ",".join(render(x) for x in xs if x > 0)',
        'return ",".join(render(y) for x in xs for y in xs)',
    ],
)
def test_unsupported_paths_stay_blocked(project: Project, body: str) -> None:
    output = verify(project, body)
    assert "BLOCKED " in output, output


@pytest.mark.parametrize(
    "body",
    [
        "return render(len(\n    threatening(0)\n))",
        'if threatening(0):\n    return "yes"\nreturn "no"',
        'unused = len(threatening(0))\nreturn ""',
    ],
)
def test_eager_result_is_checked_before_projection(project: Project, body: str) -> None:
    output = verify(project, body)
    assert "FAIL " in output and "assertion might not hold" in output, output
    code = next((project.root / "out").rglob("outer.dfy.gen")).read_text()
    line = HELPERS.count("\n") + 2 + body[: body.index("threatening(")].count("\n")
    assert f"core.py:{line}" in output, output
    call = code.index(":= threatening(0)")
    check = code.index(".Ok?", call)
    value = code.index(".value", check)
    assert call < check < value
    assert code.count(":= threatening(0)") == 1
    assert "assert " in code[call:check]
    assert "assume " not in code


def test_nested_result_stays_inside_guarded_statement(project: Project) -> None:
    output = verify(
        project,
        'if len(xs) < 0:\n    return render(len(threatening(0)))\nreturn ""',
    )
    assert "PASS " in output, output
