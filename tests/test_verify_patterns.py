"""Exercise the closed regular expression and string models against Python."""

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


def test_text_models_match_python(project: Project, dafny: str) -> None:
    project.write(
        {
            "text.py": r"""
                import re
                import html
                from html import escape as encode
                from re import sub as replace

                CODE = re.compile(r"^x[0-9a-f]{1,6}z$")

                def predicates(s: str) -> tuple[bool, bool, bool, bool]:
                    return (bool(CODE.fullmatch(s)), re.search(r"\d+", s) is not None,
                            re.match("[a-z]", s) is None, bool(CODE.fullmatch("x123z")))

                def words(s: str) -> list[str]:
                    return re.findall(r"[^\W_]+", s + " __ é１２ß ٢")

                def clean(s: str) -> str:
                    return replace(r"[\s_-]+", ".", "--" + s + "\t_ a  b-").strip("._")

                def lines(s: str) -> list[str]:
                    text = s + "\r\n\n\r\v\f\x1c\x1d\x1e\x85\u2028\u2029"
                    return text.splitlines(keepends=True)

                def no_ends(s: str) -> list[str]:
                    return s.splitlines()

                def escaped(s: str) -> tuple[str, str]:
                    text = s + "<'&\">"
                    return html.escape(text), encode(text, quote=False)
            """
        }
    )
    args = [str(project.root / "text.py"), "--dafny", dafny, "--samples", "40", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0


def test_fullmatch_assertions(project: Project, dafny: str) -> None:
    project.write(
        {
            "pattern.py": """\
                import re

                def valid(s: str) -> None:
                    if re.fullmatch("[A-Z]{2}", s):
                        assert len(s) == 2

                def invalid(s: str) -> None:
                    if re.fullmatch("[A-Z]{2}", s):
                        assert len(s) == 3
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "pattern.py")
    output = result.stdout + result.stderr
    assert "PASS pattern::valid" in output, output
    assert "FAIL pattern::invalid" in output and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    "expr",
    [
        'bool(re.search("a", s, re.ASCII))',
        'bool(re.compile("a", re.VERBOSE).match(s))',
        "bool(re.search(s, s))",
        're.search("a", s)',
        're.findall("(a)(b)", s)',
        're.findall("a*", s)',
        're.findall("a++b", s)',
        r're.findall(r"[a-\d]", s)',
        're.sub("a", r"\\1", s)',
        're.sub("[a-z]", s, s)',
        's.splitlines(keepends="no")',
    ],
)
def test_unsupported_text_calls_block(project: Project, dafny: str, expr: str) -> None:
    project.write({"logic.py": f"import re\n\ndef f(s: str) -> bool:\n    return {expr}\n"})
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "logic.py")
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "BLOCKED" in output, output


def test_quantified_slice_has_a_solver_trigger(project: Project, dafny: str) -> None:
    project.write(
        {
            "pairs.py": """\
                def compatible(a: str, b: str) -> bool:
                    return a.lower() == b.lower()

                def consistent(names: list[str]) -> bool:
                    return all(
                        compatible(a, b)
                        for i, a in enumerate(names)
                        for b in names[i + 1:]
                    )
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "pairs.py")
    output = result.stdout + result.stderr
    assert result.returncode == 0 and "PASS pairs::consistent" in output, output


def test_unicode_normalization(project: Project, dafny: str) -> None:
    project.write(
        {
            "norm.py": r"""
                import unicodedata as u
                from unicodedata import normalize as norm

                def normalize(s: str) -> tuple[str, str, str, str, int]:
                    # Reordering, equal-class blocking, exclusions, Hangul, ligatures.
                    t = s + "A\u030a\u0301!각한글①ﬁa\u0301\u0327a\u0305\u0301ௌÅ𝅗𝅥각"
                    return (norm("NFD", t), u.normalize("NFC", t),
                            norm("NFKC", t), norm("NFKD", t), u.combining("\u0301"))

                def fold(s: str) -> str:
                    chars = norm("NFD", s)
                    stripped = "".join(c for c in chars if not u.combining(c))
                    return norm("NFC", stripped).casefold()
            """
        }
    )
    args = [str(project.root / "norm.py"), "--dafny", dafny, "--samples", "40", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "norm.py")
    output = result.stdout + result.stderr
    assert "PASS norm::fold" in output and "PASS norm::normalize" in output, output


def test_unicode_requires_checked_inputs(project: Project, dafny: str) -> None:
    project.write(
        {
            "norm.py": """
                import unicodedata as u

                def unchecked(s: str) -> int:
                    return u.combining(s)

                def dynamic(s: str) -> str:
                    return u.normalize(s, s)

                def invalid(s: str) -> str:
                    return u.normalize("nfc", s)

                def shadow(u: str) -> str:
                    return u.normalize("NFD", u)
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "norm.py")
    output = result.stdout + result.stderr
    assert "FAIL norm::unchecked" in output, output
    for name in ("dynamic", "invalid", "shadow"):
        assert f"BLOCKED norm.py::{name}" in output, output


def test_normalized_name_has_tokens(project: Project, dafny: str) -> None:
    project.write(
        {
            "tokens.py": """
                def safe(raw: str) -> float:
                    name = " ".join(raw.split())
                    if not name:
                        return 0.0
                    return 1 / len(set(name.split()))

                def unsafe(raw: str) -> float:
                    if not raw:
                        return 0.0
                    return 1 / len(set(raw.split()))
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "tokens.py")
    output = result.stdout + result.stderr
    assert "PASS tokens::safe" in output, output
    assert "FAIL tokens::unsafe" in output and "division by zero" in output, output
