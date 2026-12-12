"""Check supported match projections against Python's regex engine."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project, binary_path

from leesh.verify_diff import checked_main


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def test_match_results_against_python(project: Project, dafny: str) -> None:
    project.write(
        {
            "regex_values.py": r"""
                import re
                from re import compile as make

                HOST = make(r"@([a-z0-9.-]+)>?\s*$", re.I)
                SPACE = make(r"\s")

                def host(s: str) -> str:
                    m = HOST.search(s + " <x@İ.Example> ")
                    return m.group(1) if m else "missing"

                def groups(s: str) -> str:
                    m = re.fullmatch(r"(.+)(a+)", s + "aaa")
                    if m is None:
                        return ""
                    return m.group(1) + "/" + m.group(2) + "/" + m.group()

                def spans(s: str) -> list[int]:
                    text = " a 𐀀\tb c " + s
                    return [m.start() for m in SPACE.finditer(text, 1, len(text)-1)]

                def first(s: str, i: int, j: int) -> int:
                    m = SPACE.search("x\t " + s, i, j)
                    return -1 if m is None else m.end()

                def emails(s: str) -> list[str]:
                    return re.findall(r"<([^>]+)>", s + "<a><b>")

                def headings(s: str) -> list[str]:
                    title = "## a\n## bb\n# c\n" + s
                    return [m[1] for m in re.finditer(r"^## (.+?)$", title, re.MULTILINE)]

                def escaped(s: str) -> str:
                    return re.escape(s + " #$&()*+-.?[\\]^{|}~\n\t\f!é")

                def anchors(s: str) -> bool:
                    return bool(re.search(r"^x\b", "\nX " + s, re.M | re.I))

                def tags(s: str) -> list[str]:
                    return [m.group(1) for m in re.finditer(r"\[(\w+)\]", s + "[ok][ß]")]
            """
        }
    )
    args = [
        str(project.root / "regex_values.py"),
        "--dafny",
        dafny,
        "--samples",
        "20",
        "--allow-exec",
    ]
    assert checked_main(args, binary_path()) == 0


def test_match_preconditions(project: Project, dafny: str) -> None:
    project.write(
        {
            "regex_values.py": r"""
                import re

                def missing(s: str) -> str:
                    m = re.search("x", s)
                    return m.group()

                def truth(s: str) -> bool:
                    hits = list(re.finditer("a", s))
                    return bool(hits[0])

                def index(s: str) -> str:
                    m = re.search("(a)", s)
                    return m.group(2) if m else ""
            """
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "regex_values.py"
    )
    output = result.stdout + result.stderr
    assert "FAIL regex_values::truth" in output, output
    assert "FAIL regex_values::missing" in output and "FAIL regex_values::index" in output, output


@pytest.mark.parametrize(
    "expr",
    [
        're.findall("a(b)?", s)',
        're.findall("(a)|(b)", s)',
        're.findall("((a))", s)',
        're.findall("(a)+", s)',
        'list(re.finditer("a*", s))',
        're.search("a", s) == re.search("a", s)',
    ],
)
def test_unsupported_match_usage(project: Project, dafny: str, expr: str) -> None:
    project.write(
        {"regex_values.py": f"import re\n\ndef f(s: str) -> bool:\n    return bool({expr})\n"}
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "regex_values.py")
    output = result.stdout + result.stderr
    assert "BLOCKED regex_values.py::f" in output, output
