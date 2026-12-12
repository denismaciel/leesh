"""Call-site type information must never constrain an unmarked root."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def test_independent_specializations(project: Project, dafny: str) -> None:
    project.write(
        {
            "helpers.py": """\
        def as_text(value: object) -> str:
            if isinstance(value, str):
                return value.strip()
            elif isinstance(value, bool):
                return "bool"
            return ""

        def choose(value: object) -> str:
            return value if isinstance(value, str) else "other"
        """,
            "test_call.py": """\
        import helpers
        from helpers import as_text

        def test_valid(s: str, i: int, b: bool) -> None:
            assert as_text(s) == s.strip()
            assert as_text(value=i) == ""
            assert helpers.as_text(b) == "bool"
            assert helpers.choose(s) == s
            assert helpers.choose(i) == "other"

        def test_invalid(s: str) -> None:
            assert as_text(s) == ""
        """,
        }
    )
    base = ("verify", "check", "--dafny", dafny)
    result = project.run(*base, "--python-tests", "test_call.py")
    assert result.returncode == 1, result.stdout + result.stderr
    assert "PASS test_call::test_valid" in result.stdout
    assert "FAIL test_call::test_invalid" in result.stderr
    root = project.run(*base, "--auto", "helpers.py", "--function", "as_text")
    assert root.returncode == 0, root.stdout + root.stderr
    assert "PASS helpers::as_text" in root.stdout


@pytest.mark.parametrize(
    "call", ["is_text(s, s)", "is_text(value=s)", "is_text(s, label=s, **opts)"]
)
def test_invalid_calls_are_blocked(project: Project, dafny: str, call: str) -> None:
    project.write(
        {
            "test_call.py": f"""\
        def is_text(value: object, /, *, label: str = "") -> bool:
            return isinstance(value, str)

        def test_invalid(s: str) -> None:
            assert {call}
        """
        }
    )
    result = project.run("verify", "check", "--dafny", dafny, "--python-tests", "test_call.py")
    assert result.returncode == 1
    assert "BLOCKED" in result.stderr


def test_shadowed_predicate_cannot_discard_a_branch(project: Project, dafny: str) -> None:
    project.write(
        {
            "test_call.py": """\
        def isinstance(value: object, kind: object) -> bool:
            return False

        def is_text(value: object) -> bool:
            if isinstance(value, str):
                return True
            return False

        def test_shadow(s: str) -> None:
            assert is_text(s)
        """
        }
    )
    result = project.run("verify", "check", "--dafny", dafny, "--python-tests", "test_call.py")
    assert result.returncode == 1
    assert "shadowed builtin isinstance" in result.stderr
