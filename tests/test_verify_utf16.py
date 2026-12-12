"""UTF-16 byte lengths and browser offsets on Unicode scalar strings."""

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


def test_utf16_matches_python(project: Project, dafny: str) -> None:
    vectors = ["", "a", "é日", "e\u0301", "\uffff", "\U00010000", "\U0010ffff", "a😀👩\u200d💻"]
    project.write(
        {
            "offsets.py": f"""\
                def vectors() -> list[int]:
                    return [len(text.encode("UTF-16-LE")) for text in {vectors!r}]

                def offsets() -> list[int]:
                    return [len("a😀日"[:i].encode("utf_16_le")) // 2 for i in [-6,-2,-1,0,1,2,3,7]]

                def offset(text: str, index: int) -> int:
                    return len(text[:index].encode('utf-16-le')) // 2

                def lengths(text: str) -> list[int]:
                    return [
                        len(text.encode(encoding="UTF-16BE", errors="strict")),
                        len(text.encode("utf-16", "strict")),
                        len(text.encode("utf_16_be")),
                        len(text.encode("utf16")),
                    ]
            """
        }
    )
    args = [str(project.root / "offsets.py"), "--dafny", dafny, "--samples", "12", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0


def test_utf16_bounds_and_false_claim(project: Project, dafny: str) -> None:
    project.write(
        {
            "lengths.py": """\
                def bounds(text: str) -> None:
                    size = len(text.encode('utf-16-le'))
                    assert 2 * len(text) <= size <= 4 * len(text)
                    assert size % 2 == 0
                    assert size == len(text.encode('utf-16-be'))
                    assert size + 2 == len(text.encode('utf-16'))

                def wrong() -> None:
                    assert len('😀'.encode('utf-16-le')) == 2
            """
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "lengths.py"
    )
    output = result.stdout + result.stderr
    assert "PASS lengths::bounds" in output, output
    assert "FAIL lengths::wrong" in output and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    ("params", "expr"),
    [
        ("s: str", "len(s.encode())"),
        ("s: str", "len(s.encode('utf-8'))"),
        ("s: str", "len(s.encode('utf16le'))"),
        ("s: str", "len(s.encode('utf-16-le', errors='ignore'))"),
        ("s: str", "len(s.encode('utf-16-le', encoding='utf-16'))"),
        ("s: str", "len(s.encode('utf-16-le', unknown=True))"),
        ("s: str, codec: str", "len(s.encode(codec))"),
        ("s: bytes", "len(s.encode('utf-16-le'))"),
        ("s: str, len: int", "len(s.encode('utf-16-le'))"),
        ("s: str", "s.encode('utf-16-le')[0]"),
    ],
)
def test_unsupported_encodings_block(project: Project, dafny: str, params: str, expr: str) -> None:
    project.write({"sizes.py": f"def size({params}) -> int:\n    return {expr}\n"})
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "sizes.py")
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "BLOCKED" in output, output


def test_later_local_binding_shadows_len(project: Project, dafny: str) -> None:
    project.write(
        {
            "sizes.py": """\
                def size(text: str) -> int:
                    size = len(text.encode("utf-16-le"))
                    len = 42
                    return size
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "sizes.py")
    output = result.stdout + result.stderr
    assert "BLOCKED" in output and "shadowed" in output, output
