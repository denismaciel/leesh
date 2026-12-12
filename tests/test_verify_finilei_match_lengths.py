"""List match exhaustiveness depends on all possible lengths for one subject."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest
from conftest import Project, binary_path

from leesh.verify_diff import checked_main

RULES = """\
from std.list import all
from std.option import unwrap_or

pub def at(xs: List[Int], index: Int, fallback: Int) -> Int:
    unwrap_or(get(xs, index), fallback)

def dot(xs: List[Int], factors: List[Int], i: Int) -> Int:
    match get(factors, i):
        Some(factor) => factor * at(xs, i, 0) + dot(xs, factors, i + 1)
        Nothing => 0

pub def weighted(xs: List[Int]) -> Int:
    dot(xs, [3, 5, 7], 0)

pub def below_zero() -> Int:
    match get([7, 8], -1):
        Some(v) => v
        Nothing => 9


pub def identical(xs: List[Int]) -> Bool:
    match xs:
        [] => True
        [first, ..rest] => all(rest, fn(n: Int) -> Bool: n == first)

pub def classify(xs: List[Int]) -> Int:
    match xs:
        [] => 0
        [first, second, ..rest] => 2
        [only] => 1

pub def choose(xs: List[Int], ys: List[Int]) -> Int:
    match xs:
        [] => 0
        [x, .._] =>
            match ys:
                [y, .._] => y
                [] => x
"""

LOADER = """\
    import importlib

    def load_rules(package: str, name: str):
        return importlib.import_module(f"{package}.{name}")
"""

IMPORT = (
    'from lengths_loader import load_rules\nrules = load_rules("length_policies", "patterns")\n\n'
)


@pytest.fixture
def dafny() -> str:
    if not os.getenv("LEESH_FINILEI_ADAPTER"):
        pytest.skip("Set LEESH_FINILEI_ADAPTER to the compiled Finilei adapter")
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def write(project: Project, source: str) -> Path:
    project.write(
        {
            "lengths_loader.py": LOADER,
            "length_policies/__init__.py": "",
            "length_policies/patterns.fini": RULES,
            "length_checks.py": IMPORT + source,
        }
    )
    return project.root / "length_checks.py"


@pytest.mark.parametrize("valid", [True, False])
def test_exhaustive_lengths(project: Project, dafny: str, valid: bool) -> None:
    path = write(
        project,
        f"""\
def test_classification(xs: list[int]) -> None:
    assert rules.identical([3, 3])
    assert rules.identical([])
    assert rules.classify(xs) == (0 if len(xs) == 0 else 2 if len(xs) >= 2 else {1 if valid else 0})
    assert rules.choose([9], []) == 9
    assert rules.below_zero() == 9
    assert rules.at(xs, -1, 23) == 23
    assert rules.at(xs, len(xs), 17) == 17
    assert rules.at([8, 9], 1, 23) == 9
    assert rules.weighted([1, 2, 3]) == 34
""",
    )
    p = project.run(
        "verify", "check", "--python-tests", "--forbid-all-axioms", "--dafny", dafny, str(path)
    )
    output = p.stdout + p.stderr
    if valid:
        assert p.returncode == 0 and "PASS" in output, output
    else:
        assert p.returncode == 1 and "assertion might not hold" in output, output


def test_vm_agreement(project: Project, dafny: str) -> None:
    pytest.importorskip("finilei")
    path = write(
        project,
        """\
def compare(xs: list[int], ys: list[int]) -> tuple[bool, int, int]:
    return (rules.identical(xs), rules.classify(xs), rules.choose(xs, ys))

def numbers(xs: list[int], i: int, fallback: int) -> tuple[int, int, int]:
    return (rules.at(xs, i, fallback), rules.weighted(xs), rules.below_zero())

def boundaries() -> tuple[int, ...]:
    return (rules.at([8, 9], -1, 4), rules.at([8, 9], 2, 4), rules.weighted([1, 2, 3]),
            rules.weighted([]), rules.weighted([1, 2, 3, 4]), rules.weighted([1]))
""",
    )
    args = [str(path), "--dafny", dafny, "--samples", "40", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0


@pytest.mark.parametrize(
    ("declarations", "reason"),
    [
        (
            """
from std.option import unwrap_or

pub def bad(xs: List[Int], n: Int) -> Int:
    unwrap_or(get(xs, 0), 9 // n)
""",
            "DivInt",
        ),
        (
            """
from std.option import unwrap_or

pub def bad(n: Int) -> Int:
    unwrap_or(get([9 // n], -1), 0)
""",
            "DivInt",
        ),
        (
            """
def unwrap_or(o: Option[Int], fallback: Int) -> Int:
    fallback

pub def bad(xs: List[Int]) -> Int:
    unwrap_or(get(xs, 0), 17)
""",
            "unsupported consumer",
        ),
        (
            """
pub def bad(xs: List[Int]) -> Int:
    match get(xs, 0):
        Some(n) => n
        Nothing => 0
""",
            "unsupported dynamic list match",
        ),
        (
            """
def repeat(xs: List[Int], i: Int) -> Int:
    match get(xs, i):
        Some(n) => n + repeat(xs, i)
        Nothing => 0

pub def bad() -> Int:
    repeat([1], 0)
""",
            "unsupported depth",
        ),
    ],
)
def test_unsupported_lookups_stay_blocked(declarations: str, reason: str) -> None:
    adapter = os.getenv("LEESH_FINILEI_ADAPTER")
    if not adapter:
        pytest.skip("Set LEESH_FINILEI_ADAPTER to the compiled Finilei adapter")
    source = declarations + "\npub def ok() -> Int:\n    1\n"
    p = subprocess.run([adapter], input=source, text=True, capture_output=True, check=True)
    assert "bad:" in p.stderr and reason in p.stderr, p.stderr
    assert "def bad(" not in p.stdout
