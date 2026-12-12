"""Finite text recursion, Unicode indexing and checked split branches."""

from __future__ import annotations

import os
import re
import shutil
import subprocess
from pathlib import Path

import pytest
from conftest import Project

RULES = """\
from std.text import chars, split, split_once, starts_with, substring

pub struct Collected:
    size: Int
    reversed: String

def step(state: Collected, char: String) -> Collected:
    Collected(size=state.size + 1, reversed=char + state.reversed)

pub def collect(raw: String) -> Collected:
    fold(chars(raw), Collected(size=0, reversed="!"), step)

pub def captured(raw: String, target: String) -> Int:
    fold(chars(raw), 0, fn(n: Int, c: String) -> Int: n + text_size(target))

def text_size(text: String) -> Int:
    if starts_with(text, "x"):
        1
    else:
        0

pub def part(raw: String, start: Int, end: Int) -> String:
    substring(raw, start, end)

pub def pair(raw: String, sep: String) -> String:
    match split(raw, sep):
        [first, second] => second + first
        [.._] => ""

pub def before(raw: String, sep: String) -> String:
    match split_once(raw, sep):
        Some(parts) => parts.before
        Nothing => raw
"""

LOADER = """\
    import importlib

    def load_rules(package: str, name: str):
        return importlib.import_module(f"{package}.{name}")
"""


@pytest.fixture
def adapter() -> Path:
    binary = os.getenv("LEESH_FINILEI_ADAPTER")
    if not binary:
        pytest.skip("Set LEESH_FINILEI_ADAPTER to the compiled Finilei adapter")
    return Path(binary)


def verify(project: Project, body: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "loader.py": LOADER,
            "test_rules.py": (
                "from loader import load_rules\n"
                'rules = load_rules("policies", "catalog")\n\n' + body
            ),
            "policies/catalog.fini": RULES,
        }
    )
    result = project.run(
        "verify",
        "check",
        "--python-tests",
        "--forbid-all-axioms",
        "--dafny",
        dafny,
        "test_rules.py",
    )
    return result.returncode, result.stdout + result.stderr


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("valid", [True, False])
def test_character_fold(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        f"""\
def test_char() -> None:
    assert rules.collect("").reversed == "!"
    assert rules.collect("界").reversed == '{"界!" if valid else "!界"}'
""",
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("valid", [True, False])
def test_text_operations(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        f"""\
def test_parts(text: str) -> None:
    assert rules.part(text, -5, -1) == ""
    assert rules.part(text, 0, len(text)) == text
    assert rules.pair(text, "") == ""
    assert rules.before(text, "") {"==" if valid else "!="} text
""",
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


def test_private_fold_and_captured_step_stay_blocked(project: Project, adapter: Path) -> None:
    source = subprocess.run([adapter], input=RULES, text=True, capture_output=True, check=True)
    assert "captured: unsupported native Fold" in source.stderr
    match = re.search(r"def (FiniFold[0-9]+)\(", source.stdout)
    assert match
    status, output = verify(
        project,
        f"""\
def test_private() -> None:
    result = rules.{match[1]}("x", rules.Collected(0, ""))
    assert result.size == 1
""",
    )
    assert status == 1 and "unsupported Finilei export" in output, output
