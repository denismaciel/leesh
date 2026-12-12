"""Checked Finilei decimal input, without Python int() coercions."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest
from conftest import Project, binary_path

from leesh.verify_diff import checked_main

RULES = """\
from std.text import parse_int

pub def number(raw: String) -> Option[Int]:
    parse_int(raw)

pub def residue(raw: String) -> Int:
    match parse_int(raw):
        Some(value) => value % 10
        Nothing => -1

pub def dynamic(value: Int, modulus: Int) -> Int:
    value % modulus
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


def check(project: Project, body: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "loader.py": LOADER,
            "policies/parsing.fini": RULES,
            "test_parsing.py": "from loader import load_rules\n"
            'rules = load_rules("policies", "parsing")\n\n' + body,
        }
    )
    p = project.run(
        "verify",
        "check",
        "--python-tests",
        "--forbid-all-axioms",
        "--dafny",
        dafny,
        "test_parsing.py",
    )
    return p.returncode, p.stdout + p.stderr


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("valid", [True, False])
def test_ascii_integer_grammar(project: Project, valid: bool) -> None:
    code, output = check(
        project,
        f"""\
def test_parsing() -> None:
    assert rules.number("") == rules.Nothing()
    assert rules.number("-") == rules.Nothing()
    assert rules.number("+") == rules.Nothing()
    assert rules.number("٣") == rules.Nothing()
    assert rules.number(" ") == rules.Nothing()
    assert rules.number("0") == rules.Some(0)
    assert rules.number("-1") == rules.Some(-1)
    assert rules.residue("-1") == {9 if valid else 1}
""",
    )
    if valid:
        assert code == 0 and "PASS" in output, output
    else:
        assert code == 1 and "assertion might not hold" in output, output


def test_private_fold_and_dynamic_divisor_blocked(adapter: Path, project: Project) -> None:
    source = subprocess.run([adapter], input=RULES, text=True, capture_output=True, check=True)
    assert "dynamic: unsupported non-positive or dynamic modulus" in source.stderr
    status, output = check(
        project,
        """\
def test_hidden() -> None:
    assert rules.FiniFoldDigits("3") == 3
""",
    )
    assert status == 1 and "unsupported Finilei export" in output, output


@pytest.mark.usefixtures("adapter")
def test_finilei_runtime_matches_checked_parser(project: Project) -> None:
    pytest.importorskip("finilei")
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write(
        {
            "parse_int_loader.py": LOADER,
            "numeric_rules/__init__.py": "",
            "numeric_rules/parsing.fini": RULES,
            "parse_int_client.py": """\
                from parse_int_loader import load_rules
                rules = load_rules("numeric_rules", "parsing")

                def read(text: str) -> int | None:
                    parsed = rules.number(text)
                    if isinstance(parsed, rules.Some):
                        return parsed.value
                    return None

                def boundaries() -> tuple[int | None, ...]:
                    return (read("-00001"), read("-0"), read("+1"), read(" 1"), read("1_2"),
                            read("--1"), read("٣"), read("123456789987654321123456789"))
            """,
        }
    )
    args = [
        str(project.root / "parse_int_client.py"),
        "--dafny",
        dafny,
        "--samples",
        "40",
        "--allow-exec",
    ]
    assert checked_main(args, binary_path()) == 0
