"""Verification must cover the iteration order of every possible input."""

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


def test_iteration_is_a_permutation(project: Project, dafny: str) -> None:
    project.write(
        {
            "orders.py": """\
                def walk(values: dict[str, int]) -> None:
                    for key, value in values.items():
                        assert values[key] == value

                def bounds(values: dict[str, int]) -> None:
                    seq = list(values)
                    assert len(seq) == len(values)
                    if seq:
                        assert seq[0] in values
                    if len(seq) > 1:
                        assert seq[0] != seq[1]

                def one(xs: set[int]) -> None:
                    if len(xs) == 1:
                        value = next(iter(xs))
                        assert value in xs

                def invalid(a: dict[str, int], b: dict[str, int]) -> None:
                    if a == b and len(a) == 2:
                        x = list(a)
                        y = list(b)
                        assert x == y
            """
        }
    )
    out = project.root / "gen"
    result = project.run(
        "verify", "check", "--auto", "--out", str(out), "--dafny", dafny, "orders.py"
    )
    output = result.stdout + result.stderr
    for name in ("walk", "bounds", "one"):
        assert f"PASS orders::{name}" in output, output
        assert "{:axiom}" not in next(out.rglob(f"{name}.dfy.gen")).read_text()
    assert "FAIL orders::invalid" in output and "assertion might not hold" in output, output


def test_order_independent_results_match_python(project: Project, dafny: str) -> None:
    project.write(
        {
            "values.py": """\
                def count(d: dict[str, int]) -> int:
                    result = list(d)
                    return len(result)

                def member(xs: set[int]) -> bool:
                    values = list(xs)
                    return not values or values[0] in xs
            """
        }
    )
    args = [str(project.root / "values.py"), "--dafny", dafny, "--samples", "40", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0


def test_visited_keys_must_come_from_the_input(project: Project, dafny: str) -> None:
    project.write(
        {
            "graph.py": """\
                def walk(arcs: dict[int, int], current: int) -> dict[int, bool]:
                    seen: dict[int, bool] = {}
                    while current not in seen:
                        next_key = arcs.get(current)
                        if next_key is None:
                            break
                        seen[current] = True
                        current = next_key
                    return seen

                def escapes(arcs: dict[int, int], current: int) -> dict[int, bool]:
                    seen: dict[int, bool] = {}
                    while current not in seen:
                        next_key = arcs.get(current)
                        seen[current] = True
                        current = current + 1
                    return seen
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "graph.py")
    output = result.stdout + result.stderr
    assert "PASS graph::walk" in output, output
    assert "FAIL graph::escapes" in output and "assertion might not hold" in output, output
