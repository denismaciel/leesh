"""Powers of two follows the pinned VM's early size check."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project, binary_path

from leesh.verify_diff import checked_main

RULES = """\
from std.int import pow

pub def factor(n: Int) -> Option[Int]:
    pow(2, n)

pub def unsupported(base: Int, n: Int) -> Option[Int]:
    pow(base, n)
"""

CLIENT = """\
from pow_loader import load_rules
rules = load_rules("pow_rules", "scaling")

def read(n: int) -> int:
    result = rules.factor(n)
    if isinstance(result, rules.Some):
        return result.value
    return -1

def boundaries() -> tuple[int, ...]:
    return (read(-1), read(0), read(1), read(6806), read(6807), read(4294967296))
"""


@pytest.fixture
def dafny() -> str:
    if not os.getenv("LEESH_FINILEI_ADAPTER"):
        pytest.skip("Finilei adapter unavailable")
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


def write(project: Project, source: str) -> None:
    project.write(
        {
            "pow_loader.py": """\
import importlib

def load_rules(package: str, name: str):
    return importlib.import_module(f"{package}.{name}")
""",
            "pow_rules/__init__.py": "",
            "pow_rules/scaling.fini": RULES,
            "test_factors.py": CLIENT + source,
        }
    )


@pytest.mark.parametrize("valid", [True, False])
def test_pow_limit(project: Project, dafny: str, valid: bool) -> None:
    write(
        project,
        f"""
def test_pow(n: int) -> None:
    assert read(n) == (-1 if n < 0 or n > {6806 if valid else 6807} else 2 ** n)
""",
    )
    p = project.run(
        "verify",
        "check",
        "--python-tests",
        "--forbid-all-axioms",
        "--dafny",
        dafny,
        "test_factors.py",
    )
    output = p.stdout + p.stderr
    if valid:
        assert p.returncode == 0 and "PASS" in output, output
    else:
        assert p.returncode == 1 and "assertion might not hold" in output, output


def test_dynamic_base_stays_blocked(project: Project, dafny: str) -> None:
    write(
        project,
        """
def test_base(n: int) -> None:
    assert isinstance(rules.unsupported(n, 1), rules.Some)
""",
    )
    p = project.run(
        "verify",
        "check",
        "--python-tests",
        "--forbid-all-axioms",
        "--dafny",
        dafny,
        "test_factors.py",
    )
    output = p.stdout + p.stderr
    assert p.returncode == 1 and "unsupported native IntPow" in output, output


def test_vm_agreement(project: Project, dafny: str) -> None:
    pytest.importorskip("finilei")
    write(project, "")
    path = project.root / "test_factors.py"
    args = [str(path), "--dafny", dafny, "--samples", "20", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0
