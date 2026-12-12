from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"


def emit(project: Project, source: str) -> str:
    project.manifest("[verify]\nforbid_auto_axioms = true\n")
    project.write({CORE: source})
    out = project.root / "verify-out"
    result = project.run("verify", "gen", "--out", str(out), CORE)
    assert result.returncode == 0, result.stdout + result.stderr
    return (out / "example/domains/orders/core.dfy.gen").read_text()


def verify(project: Project) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    result = project.run("verify", "check", "--dafny", dafny, CORE)
    return result.returncode, result.stdout + result.stderr


def test_checked_bounds_for_zero_based_counters(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        #@ ensures result == |xs|
        def walk(xs: list[int]) -> int:
            i = 0
            while i < len(xs):
                item = xs[i]
                i += 1
            return i

        #@ verify
        #@ requires n <= |xs|
        def prefix(xs: list[int], n: int) -> int:
            total = 0
            for i in range(0, n):
                total += xs[i]
            return total
        """,
    )
    status, output = verify(project)
    assert status == 0, output
    assert "invariant 0 <= i <= |xs|" in generated
    assert "invariant 0 <= i <= (if n < 0 then 0 else n)" in generated


def test_larger_stride_does_not_inherit_unit_stride_bounds(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        #@ ensures result == |xs|
        def overshoots(xs: list[int]) -> int:
            i = 0
            while i < len(xs):
                i += 2
            return i
        """,
    )
    assert "invariant" not in generated
    status, output = verify(project)
    assert status == 1, output
    assert "postcondition" in output, output


def test_nonzero_and_empty_ranges(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        #@ ensures result == (if stop < start then 0 else stop - start)
        def width(start: int, stop: int) -> int:
            count = 0
            for i in range(start, stop):
                count += 1
            return count

        #@ verify
        #@ requires |xs| >= 1
        #@ ensures result == |xs|
        def skip_first(xs: list[int]) -> int:
            i = 1
            while i < len(xs):
                item = xs[i]
                i += 1
            return i
        """,
    )
    status, output = verify(project)
    assert status == 0, output
    assert "invariant start <= i <= (if stop < start then start else stop)" in generated
    assert "invariant count == i - (start)" in generated


def test_reverse_walk_and_filtered_count(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        #@ ensures 0 <= result <= |xs|
        def positives(xs: list[int]) -> int:
            i = len(xs)
            count = 0
            while i > 0:
                i -= 1
                if xs[i] > 0:
                    count += 1
            return count

        #@ verify
        #@ ensures result == -1
        def reverse(xs: list[int]) -> int:
            i = len(xs) - 1
            while i >= 0:
                item = xs[i]
                i -= 1
            return i
        """,
    )
    status, output = verify(project)
    assert status == 0, output
    assert "invariant 0 <= i <= |xs|" in generated
    assert "invariant 0 <= count <= |xs| - i" in generated


def test_append_length_and_conditional_bounds(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        #@ ensures |result| == |xs|
        def copy_all(xs: list[int]) -> list[int]:
            result: list[int] = []
            for x in xs:
                result.append(x)
            return result

        #@ verify
        #@ ensures |result| <= |xs|
        def copy_positive(xs: list[int]) -> list[int]:
            selected: list[int] = []
            for x in xs:
                if x > 0:
                    selected.append(x)
            return selected
        """,
    )
    status, output = verify(project)
    assert status == 0, output
    assert "invariant |result_| == i" in generated
    assert "invariant 0 <= |selected| <= i" in generated


def test_filtered_count_is_not_assumed_exact(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        #@ ensures result == |xs|
        def positives(xs: list[int]) -> int:
            count = 0
            for x in xs:
                if x > 0:
                    count += 1
            return count
        """,
    )
    assert "invariant 0 <= count <= i" in generated
    assert "invariant count == i" not in generated
    status, output = verify(project)
    assert status == 1, output
    assert "postcondition" in output


def test_descending_range_with_empty_and_nonempty_inputs(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        #@ ensures |result| == |xs|
        def reverse(xs: list[int]) -> list[int]:
            items: list[int] = []
            for i in range(len(xs) - 1, -1, -1):
                items.append(xs[i])
            return items

        #@ verify
        #@ ensures result == (if a > b then a - b else 0)
        def width(a: int, b: int) -> int:
            count = 0
            for i in range(a, b, -1):
                count += 1
            return count
        """,
    )
    status, output = verify(project)
    assert status == 0, output
    assert "decreases i_1 - range_stop" in generated


def test_failing_countdown_off_by_one(project: Project) -> None:
    emit(
        project,
        """\
        #@ verify
        #@ ensures result == 0
        def walk(xs: list[int]) -> int:
            i = len(xs)
            while i >= 0:
                i -= 1
            return i
        """,
    )
    status, output = verify(project)
    assert status == 1, output
    assert "postcondition" in output


def test_multiple_writes_do_not_infer_exact_progress(project: Project) -> None:
    generated = emit(
        project,
        """\
        #@ verify
        #@ ensures result == |xs|
        def count(xs: list[int]) -> int:
            n = 0
            for x in xs:
                n += 1
                n += 1
            return n
        """,
    )
    assert "invariant n ==" not in generated
    status, output = verify(project)
    assert status == 1, output
    assert "postcondition" in output


def test_descending_range_does_not_read_back_user_writes(project: Project) -> None:
    emit(
        project,
        """\
        #@ verify
        #@ ensures result == 4
        def count() -> int:
            n = 0
            stop = 0
            for i in range(4, stop, -1):
                i = 0
                stop = 10
                n += 1
            return n
        """,
    )
    status, output = verify(project)
    assert status == 0, output
