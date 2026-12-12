"""Checked Result matching in the Finilei adapter."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project, binary_path

from leesh.verify_diff import checked_main

RULES = """\
pub struct Entry:
    score: Int

pub def classify(n: Int) -> Result[Entry, Int]:
    if n < 0:
        Err(7)
    else:
        if n == 0:
            Err(9)
        else:
            Ok(Entry(score=n))

pub def points(outcome: Result[Entry, Int]) -> Int:
    match outcome:
        Err(reason) => -reason
        Ok(item) => item.score

pub def adjust(n: Int) -> Int:
    if n == 5:
        10
    else:
        match classify(n):
            Ok(item) => item.score + 1
            Err(reason) => reason
"""

CLIENT = """\
from results_loader import load_rules
rules = load_rules("result_rules", "scoring")

def score(n: int) -> int:
    return rules.points(rules.classify(n))

def adjust(n: int) -> int:
    return rules.adjust(n)

"""


@pytest.fixture
def dafny() -> str:
    if not os.getenv("LEESH_FINILEI_ADAPTER"):
        pytest.skip("Finilei adapter unavailable")
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def write(project: Project, body: str) -> None:
    project.write(
        {
            "results_loader.py": """\
import importlib

def load_rules(package: str, name: str):
    return importlib.import_module(f"{package}.{name}")
""",
            "result_rules/__init__.py": "",
            "result_rules/scoring.fini": RULES,
            "test_results.py": CLIENT + body,
        }
    )


@pytest.mark.parametrize("valid", [True, False])
def test_result_match(project: Project, dafny: str, valid: bool) -> None:
    write(
        project,
        f"""\
def test_points(n: int) -> None:
    assert score(n) == (-7 if n < 0 else -9 if n == 0 else n)
    assert adjust(n) == (10 if n == 5 else 7 if n < 0 else {9 if valid else 8} if n == 0 else n + 1)
""",
    )
    p = project.run(
        "verify",
        "check",
        "--python-tests",
        "--forbid-all-axioms",
        "--dafny",
        dafny,
        "test_results.py",
    )
    output = p.stdout + p.stderr
    if valid:
        assert p.returncode == 0 and "PASS" in output, output
    else:
        assert p.returncode == 1 and "assertion might not hold" in output, output


def test_vm_agreement(project: Project, dafny: str) -> None:
    pytest.importorskip("finilei")
    write(project, "")
    path = project.root / "test_results.py"
    args = [str(path), "--dafny", dafny, "--samples", "40", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0


def test_wrong_result_payload(project: Project, dafny: str) -> None:
    write(
        project,
        """
def test_wrong() -> None:
    assert rules.points(3) == 3
""",
    )
    p = project.run(
        "verify",
        "check",
        "--python-tests",
        "--forbid-all-axioms",
        "--dafny",
        dafny,
        "test_results.py",
    )
    output = p.stdout + p.stderr
    assert p.returncode == 1 and "BLOCKED" in output, output
