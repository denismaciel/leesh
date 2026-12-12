"""Compare the ordered pattern matcher with CPython's re implementation."""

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


def test_ordered_matches(project: Project, dafny: str) -> None:
    project.write(
        {
            "patterns.py": r"""
                import re
                from re import compile as make, DOTALL as dot

                LETTERS = make("[a-z]+", re.I)
                GREETING = re.compile(r"\bhi\b.*?$", re.IGNORECASE | dot)

                def replace(s: str) -> str:
                    text = "ab aab abb \n\r\n\v" + s
                    return re.sub(r"(?:ab|a)b|[ \t]+\n|\r\n|[\r\v\f]", "!", text)

                def peek(s: str) -> str:
                    return re.sub(r"a(?=[xy])|b(?![xy])", "!", s + "ax ay by bb")

                def pieces(s: str) -> list[str]:
                    return re.split(r"[\s,]+|:;?", ",tea:: coffee," + s + ",")

                def flags(s: str) -> list[str]:
                    return LETTERS.findall(s + "İıſKẞ k")

                def backtrack(s: str) -> list[str]:
                    return re.findall(r"a+ab|x.+?y|z{2,4}z", "aaab x1y2y zzzzz" + s)

                def tests(s: str) -> tuple[bool, bool, bool]:
                    return (bool(GREETING.search(s + " Hİ\nmore")),
                            bool(re.fullmatch(r"[+-]?[0-9]+(?:\.[0-9]+)?", s)),
                            bool(re.match(r"^a.b$", s + "\n")))
            """
        }
    )
    args = [str(project.root / "patterns.py"), "--dafny", dafny, "--samples", "12", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0


@pytest.mark.parametrize(
    "expr",
    [
        're.split("a*|x", s)',
        're.split("(a)", s)',
        're.sub("(?:a)?", "x", s)',
        're.findall("a++b", s)',
        're.findall("(?=ab)a", s)',
        're.compile("é", re.I).findall(s)',
        're.compile("x", re.ASCII).findall(s)',
    ],
)
def test_unsupported_patterns_stay_blocked(project: Project, dafny: str, expr: str) -> None:
    project.write({"logic.py": f"import re\n\ndef f(s: str) -> bool:\n    return bool({expr})\n"})
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "logic.py")
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "BLOCKED" in output, output
