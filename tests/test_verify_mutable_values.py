from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
TEST = "tests/test_mutation.py"


@pytest.fixture
def dafny() -> str:
    path = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not path:
        pytest.skip("Dafny unavailable")
    return path


@pytest.mark.parametrize(
    "body",
    [
        "xs.append(1)",
        "xs.extend([1])",
        "xs += [1]",
        "xs.append(1)\nxs = [2]\nxs.extend([3])",
        "ys = xs\nys.append(1)",
        "ys = xs\nys += [1]",
        "ys = [1]\nif xs:\n    ys = xs\nys.extend([2])",
        "ys = [1]\nalias = ys\nys.append(2)\nassert alias == [1]",
        "ys = [1]\nalias = ys or []\nys.append(2)",
        "ys = [1]\nalias = xs and ys\nys.append(2)",
        "ys = [1]\nif ys and (alias := ys):\n    ys.append(2)",
        "ys = [1]\nlater = (not ys for x in xs)\nys.append(2)",
        "ys = [1]\nlater = (x for x in ys)\nys.append(2)",
        "ys = [1]\nfound = any(ys.append(x) for x in ys)\nys.append(2)",
        "ys = [1]\nfound = all(x for x in ys if ys)\nys.append(2)",
        "ys = [1]\nlist = tuple\nalias = list(ys)\nys.append(2)",
        "ys = [1]\nany = tuple\nlater = any(x for x in ys)\nys.append(2)",
        "ys = [1]\nwrapper = (ys,)\nys.extend([2])",
        "ys = [1]\nfor x in ys:\n    ys.append(x)",
        "ys = [1]\nfor x in xs:\n    ys.append(x)\n    alias = ys",
        "ys = [1]\nzs = [ys]\nys += [2]",
        "ys = [1]\nzs = ys\nys.extend(x for x in zs)",
    ],
)
def test_block_borrowed_or_observable_writes(project: Project, dafny: str, body: str) -> None:
    project.write(
        {
            CORE: "def change(xs: list[int]) -> int:\n"
            + textwrap.indent(body, "    ")
            + "\n    return 0"
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 1, result.stdout + result.stderr
    assert "BLOCKED" in result.stderr
    assert "borrowed list" in result.stderr or "possible alias" in result.stderr


def test_block_input_mutation_in_callee(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
                def change(xs: list[int]) -> int:
                    xs.append(1)
                    return len(xs)
            """,
            TEST: """\
                from example.domains.orders.core import change

                def test_change(xs: list[int]):
                    n = change(xs)
                    assert n == len(xs) + 1
            """,
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, TEST)
    assert result.returncode == 1, result.stdout + result.stderr
    assert "borrowed list" in result.stderr


def test_local_accumulators_and_read_only_aliases(project: Project, dafny: str) -> None:
    project.write(
        {
            TEST: """\
                def extend(xs: list[int]) -> list[int]:
                    result: list[int] = [0]
                    result.extend(x + 1 for x in xs)
                    return result

                def test_extend(xs: list[int]):
                    assert len(extend(xs)) == len(xs) + 1

                def append(xs: list[int]) -> list[int]:
                    result: list[int] = []
                    if len(xs) > 0:
                        result.append(len(result))
                    return result

                def test_append():
                    assert append([2]) == [0]

                def test_read_only(xs: list[int]):
                    alias = xs
                    assert len(alias) == len(xs)
            """
        }
    )
    result = project.run("verify", "check", "--python-tests", "--dafny", dafny, TEST)
    assert result.returncode == 0, result.stdout + result.stderr


def test_checked_loop_with_local_list_and_numeric_counter(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
                def copy_values(xs: list[int]) -> list[int]:
                    result: list[int] = []
                    count = 0
                    for x in xs:
                        result.append(x)
                        count += 1
                    assert len(result) == count
                    return result
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 0, result.stdout + result.stderr


def test_per_iteration_accumulator(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
                def collect(xs: list[int]) -> list[list[int]]:
                    out: list[list[int]] = []
                    for x in xs:
                        row: list[int] = []
                        row.append(x)
                        out.append(row)
                    assert len(out) == len(xs)
                    return out
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 0, result.stdout + result.stderr


def test_snapshot_and_predicate_reads_before_mutation(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
                def collect(n: int) -> list[int]:
                    items: list[int] = [n]
                    before = list(items)
                    frozen = tuple(items)
                    was_empty = not items
                    if items and items[-1] == n:
                        items.append(2)
                    assert not was_empty
                    assert len(before) == 1
                    assert len(frozen) == 1
                    assert len(items) == 2
                    return items
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 0, result.stdout + result.stderr


def test_immediate_quantifier_before_write(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
                def insert(n: int) -> list[int]:
                    items: list[int] = [0]
                    if not any(n == x for x in items):
                        items.append(n)
                    assert n in items
                    return items
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 0, result.stdout + result.stderr


def test_snapshot_does_not_observe_later_append(project: Project, dafny: str) -> None:
    project.write(
        {
            CORE: """\
                def collect(n: int) -> list[int]:
                    items: list[int] = [n]
                    snapshot = list(items)
                    if items:
                        items.append(n)
                    assert len(snapshot) == len(items)
                    return items
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    assert result.returncode == 1, result.stdout + result.stderr
    assert "assertion might not hold" in result.stderr, result.stderr
