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


def test_stable_sort_matches_python(project: Project, dafny: str) -> None:
    project.write(
        {
            "sorting.py": """\
                def last(s: str) -> str:
                    return s[-1] if s else ""

                def score(s: str) -> tuple[int, str]:
                    return (len(s), s.lower())

                def by_length(xs: list[str], desc: bool) -> list[str]:
                    return sorted(xs + ["aa", "b", "a", "dd"], key=len, reverse=desc)

                def by_key(xs: list[str], desc: bool) -> list[str]:
                    return sorted(xs + ["a", "A", "B", "b"], key=score, reverse=desc)

                def folded(xs: list[str]) -> list[str]:
                    return sorted(xs + ["SS", "ß", "Ss"], key=str.casefold)

                def captured(xs: list[int], n: int, desc: bool) -> list[int]:
                    return sorted(xs, key=lambda x: (abs(x - n), x), reverse=desc)

                def keys(d: dict[str, int]) -> list[str]:
                    return sorted(d)

                def lengths(a: str, b: str) -> tuple[str, str]:
                    short, long = sorted((a, b), key=len)
                    return short, long
            """
        }
    )
    args = [str(project.root / "sorting.py"), "--dafny", dafny, "--samples", "40", "--allow-exec"]
    assert checked_main(args, binary_path()) == 0


def test_sort_preserves_keys_and_checks_unpacking(project: Project, dafny: str) -> None:
    project.write(
        {
            "sorting.py": """\
                def ordered(d: dict[str, int]) -> list[int]:
                    return [d[k] for k in sorted(d)]

                def invalid(xs: list[str]) -> str:
                    a, b = sorted(xs)
                    return a + b

                def incomplete(xs: list[str]) -> list[str]:
                    return sorted(xs, key=lambda s: (len(s), s[0]))
            """
        }
    )
    result = project.run("verify", "check", "--auto", "--dafny", dafny, "sorting.py")
    output = result.stdout + result.stderr
    assert "PASS sorting::ordered" in output, output
    assert "FAIL sorting::invalid" in output and "assertion might not hold" in output, output
    assert "FAIL sorting::incomplete" in output and "precondition" in output, output
