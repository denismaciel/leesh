"""Check the UTF-8 SHA-256 model against CPython and symbolic obligations."""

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


def test_sha256_matches_python(project: Project, dafny: str) -> None:
    # Block padding spills into a second block at 56 UTF-8 bytes.
    vectors = ["", "abc", "é日😀", *("a" * n for n in (55, 56, 63, 64, 65, 128))]
    project.write(
        {
            "digests.py": f"""\
                import hashlib as h
                from hashlib import sha256 as sha

                def vectors() -> list[str]:
                    return [sha(text.encode("UTF-8")).hexdigest() for text in {vectors!r}]

                def prefix(text: str) -> str:
                    return h.sha256(text.encode()).hexdigest()[:16]
            """
        }
    )
    args = [str(project.root / "digests.py"), "--dafny", dafny, "--samples", "12", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0


def test_sha256_has_checked_length(project: Project, dafny: str) -> None:
    project.write(
        {
            "digest.py": """\
                import hashlib

                def correct(text: str) -> None:
                    digest = hashlib.sha256(text.encode()).hexdigest()
                    assert len(digest) == 64
                    assert all(48 <= ord(c) <= 57 or 97 <= ord(c) <= 102 for c in digest)

                def wrong(text: str) -> None:
                    assert len(hashlib.sha256(text.encode()).hexdigest()) == 32
            """
        }
    )
    result = project.run(
        "verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, "digest.py"
    )
    output = result.stdout + result.stderr
    assert "PASS digest::correct" in output, output
    assert "FAIL digest::wrong" in output and "assertion might not hold" in output, output


@pytest.mark.parametrize(
    ("params", "expr"),
    [
        ("s: str", "hashlib.sha256(s.encode('utf-16')).hexdigest()"),
        ("s: str", "hashlib.sha256(s.encode(errors='replace')).hexdigest()"),
        ("s: str", "hashlib.sha256(s.encode()).hexdigest(4)"),
        ("s: str", "hashlib.sha256(s.encode()).digest()"),
        ("s: bytes", "hashlib.sha256(s).hexdigest()"),
        ("s: int", "hashlib.sha256(s.encode()).hexdigest()"),
        ("s: str, hashlib: int", "hashlib.sha256(s.encode()).hexdigest()"),
    ],
)
def test_sha256_unsupported_chains(project: Project, dafny: str, params: str, expr: str) -> None:
    project.write({"digest.py": f"import hashlib\n\ndef f({params}) -> str:\n    return {expr}\n"})
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "digest.py")
    output = result.stdout + result.stderr
    assert result.returncode == 1 and "BLOCKED" in output, output
