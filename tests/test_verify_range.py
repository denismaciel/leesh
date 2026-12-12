from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"


def verify(project: Project, source: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({CORE: source})
    result = project.run("verify", "check", "--auto", "--forbid-all-axioms", "--dafny", dafny, CORE)
    return result.returncode, result.stdout + result.stderr


def test_range_collection_and_generator(project: Project) -> None:
    code, output = verify(
        project,
        """\
        def check(n: int) -> None:
            values = list(range(n))
            assert len(values) == (n if n > 0 else 0)
            assert all(i >= 0 and i < n for i in range(n))
            assert len(tuple(range(2, 6))) == 4
            assert list(range(5, -2, -3)) == [5, 2, -1]
            assert [i for i in range(-2, 8, 4)] == [-2, 2, 6]
            assert len(list(range(3, 5, -2))) == 0
            assert list(range(2, 6, 2)) == [2, 4]
            assert 4 in set(range(2, 6, 2))
        """,
    )
    assert code == 0, output
    assert "1 passed" in output


def test_step_must_be_proved_nonzero(project: Project) -> None:
    code, output = verify(
        project,
        """\
        def check(step: int) -> list[int]:
            return list(range(0, 4, step))
        """,
    )
    assert code == 1, output
    assert "precondition" in output


def test_range_excludes_stop(project: Project) -> None:
    code, output = verify(
        project,
        """\
        def check() -> None:
            assert len(list(range(8, 2, -2))) == 4
        """,
    )
    assert code == 1, output
    assert "assertion might not hold" in output


@pytest.mark.parametrize(
    ("expr", "reason"),
    [
        ("range(2) == [0, 1]", "unresolved callable"),
        ("list(range(0.5))", "integer arguments"),
        ("list(range(stop=5))", "positional integers"),
    ],
)
def test_invalid_or_non_iterable_context(project: Project, expr: str, reason: str) -> None:
    code, output = verify(project, f"def check() -> bool:\n    return bool({expr})\n")
    assert code != 0, output
    assert reason in output


def test_shadowed_range(project: Project) -> None:
    code, output = verify(
        project,
        """\
        def check(range: int) -> list[int]:
            return list(range(2))
        """,
    )
    assert code != 0, output
    assert "shadowed builtin range" in output


def test_guarded_step_and_loop(project: Project) -> None:
    code, output = verify(
        project,
        """\
        def check(step: int) -> list[int]:
            for i in range(-1, 10, 3):
                assert i >= -1
            if step == 0:
                return []
            return list(range(8, 2, step))
        """,
    )
    assert code == 0, output
    assert "1 passed" in output


def test_enumerate_string_and_range(project: Project) -> None:
    code, output = verify(
        project,
        """\
        def check(text: str) -> None:
            for i, char in enumerate(text, start=1):
                assert len(char) == 1
                assert char == text[i - 1]
            for i, number in enumerate(range(8, -3, -2), 1):
                assert number == 8 - (i - 1) * 2
        """,
    )
    assert code == 0, output
    assert "1 passed" in output


@pytest.mark.parametrize("offset", [0, 1])
def test_row_length_invariants_are_checked(project: Project, offset: int) -> None:
    code, output = verify(
        project,
        f"""\
        def check(rows: str, cols: str) -> int:
            prior = list(range(len(cols) + 1))
            for i, row in enumerate(rows):
                current = [i]
                for j, col in enumerate(cols, start=1):
                    current.append(prior[j + {offset}] + current[j - 1])
                prior = current
            return prior[-1]
        """,
    )
    assert code == offset, output
    assert ("index out of range" if offset else "1 passed") in output


def test_boolean_edit_costs(project: Project) -> None:
    code, output = verify(
        project,
        """\
        def check(cost: int, a: str, b: str) -> None:
            changed = a != b
            assert cost + changed == (cost + 1 if changed else cost)
            assert changed - cost == (1 if changed else 0) - cost
            assert changed * cost == (cost if changed else 0)
            assert changed + changed == (2 if changed else 0)
        """,
    )
    assert code == 0, output
