"""Checked immutable list operations at the Finilei/Python boundary."""

from __future__ import annotations

import os
import shutil
import subprocess
from pathlib import Path

import pytest
from conftest import Project

RULES = """\
from std.list import any, all
from std.text import chars, is_ascii_digits, join

pub struct Bag:
    values: List[Int]

pub def push(xs: List[Int], n: Int) -> List[Int]:
    append(xs, n)

pub def combine(xs: List[Int], ys: List[Int]) -> List[Int]:
    concat(xs, ys)

pub def keep(xs: List[Int], cutoff: Int) -> List[Int]:
    filter(xs, fn(x: Int) -> Bool: x >= cutoff)

pub def bump(bag: Bag, by: Int) -> Bag:
    Bag(..bag, values=map(bag.values, fn(x: Int) -> Int: x + by))

pub def digits(text: String) -> String:
    join(filter(chars(text), is_ascii_digits), "")

pub def one() -> List[Int]:
    [1]

pub def bag(xs: List[Int]) -> Bag:
    Bag(values=xs)

pub def hit(xs: List[Int], target: Int) -> Bool:
    any(xs, fn(x: Int) -> Bool: x == target)

pub def above(xs: List[Int], threshold: Int) -> Bool:
    all(xs, fn(x: Int) -> Bool: x > threshold)

pub def present(xs: List[Int], wanted: Int) -> Bool:
    fold(xs, False, fn(found: Bool, x: Int) -> Bool: found or x == wanted)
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
@pytest.mark.parametrize("other", ["(1,)", "[1]"])
def test_tuple_result(project: Project, other: str) -> None:
    status, output = verify(
        project,
        f"def test_result() -> None:\n    assert rules.one() == {other}\n",
    )
    if other == "(1,)":
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("valid", [True, False])
def test_composition(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        f"""\
def test_ops(n: int) -> None:
    pushed = rules.push([n], n + 1)
    assert pushed == (n, n + 1)
    joined = rules.combine(pushed, (n + 2,))
    assert joined == (n, n + 1, n + 2)
    kept = rules.keep(joined, n + 1)
    assert n {"not in" if valid else "in"} kept
""",
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize("valid", [True, False])
def test_dynamic_quantifiers(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        f"""\
def test_search(xs: tuple[int, ...], target: int) -> None:
    assert rules.present(xs, target) == (target in xs)
    assert rules.above(xs, target) == all(x > target for x in xs)
    assert rules.hit(xs, target) == (target {"in" if valid else "not in"} xs)
""",
    )
    if valid:
        assert status == 0 and "PASS" in output, output
    else:
        assert status == 1 and "assertion might not hold" in output, output


@pytest.mark.usefixtures("adapter")
def test_mapped_list_field(project: Project) -> None:
    status, output = verify(
        project,
        """\
def test_bag(n: int) -> None:
    current = rules.bag((n, 0))
    updated = rules.bump(current, n)
    assert len(updated.values) == 2
    assert updated.values[0] == n + n
    assert updated.values[1] == n
    assert current.values[0] == n
    assert current.values[1] == 0
""",
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.usefixtures("adapter")
@pytest.mark.parametrize(
    "bad",
    [
        "rules.Bag([1])",
        'rules.push(["x"], 1)',
        "rules.push([True], 2)",
        "rules.push({1}, 2)",
        'rules.push("s", 1)',
        "rules.push([1], True)",
        "rules.push({1: 2}, 1)",
    ],
)
def test_reject_unsafe_boundaries(project: Project, bad: str) -> None:
    status, output = verify(
        project, f"def test_bad() -> None:\n    result = {bad}\n    assert True\n"
    )
    assert status == 1 and "BLOCKED" in output, output


def test_dynamic_fold_must_not_depend_on_accumulator(adapter: Path) -> None:
    result = subprocess.run(
        [adapter],
        input=RULES
        + """
pub def unsafe(xs: List[Bool]) -> Bool:
    fold(xs, False, fn(acc: Bool, item: Bool) -> Bool: acc or (acc == item))
""",
        capture_output=True,
        text=True,
        check=True,
    )
    assert "def unsafe(" not in result.stdout
    assert "unsupported accumulator-dependent Fold" in result.stderr
