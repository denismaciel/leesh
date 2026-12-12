"""Public Finilei struct construction, identity and immutable update semantics."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest
from conftest import Project

RULES = """\
pub struct Entry:
    label: String
    size: Int

pub struct Other:
    label: String
    size: Int

pub def grow(entry: Entry, n: Int) -> Entry:
    Entry(..entry, size=entry.size + n)

pub def create(label: String, n: Int) -> Entry:
    Entry(size=n, label=label)

pub def weight(entry: Entry) -> Int:
    entry.size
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


def verify(project: Project, body: str, rules: str = RULES) -> tuple[int, str]:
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
            "policies/catalog.fini": rules,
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
def test_named_fields_and_update(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        f"""\
def test_update(label: str, n: int, delta: int) -> None:
    original = rules.Entry(size=n, label=label)
    changed = rules.grow(original, delta)
    assert changed.label == label
    assert original.size == n
    assert rules.create(label, n) == original
    assert rules.weight(changed) == n + delta + {0 if valid else 1}
""",
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize(
    "bad", ['rules.Other("x", 1)', 'rules.Entry("x", size="one")', 'rules.Entry("x", 1, size=1)']
)
def test_bad_constructor_or_wrong_record(project: Project, bad: str) -> None:
    status, output = verify(
        project,
        f"def test_wrong() -> None:\n    assert rules.weight({bad}) == 1\n",
    )
    assert status == 1 and "BLOCKED" in output, output


@pytest.mark.usefixtures("adapter")
def test_nested_record_in_variant(project: Project) -> None:
    status, output = verify(
        project,
        """\
def test_payload(n: int) -> None:
    folder = rules.Folder(rules.Entry("test", n))
    assert rules.total(rules.Found(folder)) == n
    assert rules.total(rules.Missing()) == 0
""",
        RULES
        + """
pub struct Folder:
    entry: Entry

pub enum Lookup:
    Found(folder: Folder)
    Missing

pub def total(item: Lookup) -> Int:
    match item:
        Found(folder) => folder.entry.size
        Missing => 0
""",
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.usefixtures("adapter")
def test_same_shape_from_different_programs(project: Project) -> None:
    project.write({"policies/other.fini": RULES})
    status, output = verify(
        project,
        """\
other = load_rules("policies", "other")

def test_identity(n: int) -> None:
    assert rules.weight(other.Entry("test", n)) == n
""",
    )
    assert status == 1 and "BLOCKED" in output, output


def translate(adapter: Path, source: str) -> tuple[str, str]:
    result = subprocess.run([adapter], input=source, text=True, capture_output=True, check=True)
    return result.stdout, result.stderr


@pytest.mark.parametrize(
    "decl",
    [
        "pub opaque struct Secret:\n    size: Int",
        "pub struct Secret[T]:\n    size: T",
        "pub struct Secret:\n    size: Map[String, Int]",
        "pub struct Secret:\n    class: Int",
    ],
)
def test_unsupported_record_is_not_exported(adapter: Path, decl: str) -> None:
    source, errors = translate(adapter, RULES + "\n" + decl + "\n")
    assert "def Entry(" in source and "def Secret(" not in source
    assert "Secret: unsupported named type constructor" in errors


@pytest.mark.parametrize(
    ("parameter", "available"),
    [
        ("value: Option[Entry]", True),
        ("value: Option[Entry], extra: Map[String, Int]", False),
    ],
)
def test_complete_option_input_for_unsupported_body(
    adapter: Path, parameter: str, available: bool
) -> None:
    source, errors = translate(
        adapter,
        RULES + f"\npub def unsupported({parameter}, divisor: Int) -> Int:\n    5 % divisor\n",
    )
    assert "unsupported:" in errors and "def unsupported(" not in source
    assert ("class FiniSomeFiniRecord" in source) == available
    assert ("class FiniNothing" in source) == available


@pytest.mark.usefixtures("adapter")
def test_checked_option_payload(project: Project) -> None:
    status, output = verify(
        project,
        """\
def test_optional(n: int) -> None:
    item = rules.Entry("test", n)
    assert rules.estimate(rules.choose(item, True)) == n
    assert rules.estimate(rules.choose(item, False)) == 0
""",
        RULES
        + """
pub def choose(entry: Entry, flag: Bool) -> Option[Entry]:
    if flag:
        Some(entry)
    else:
        Nothing

pub def estimate(item: Option[Entry]) -> Int:
    match item:
        Some(entry) => entry.size
        Nothing => 0
""",
    )
    assert status == 0 and "PASS" in output, output
