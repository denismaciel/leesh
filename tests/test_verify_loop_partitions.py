"""Checked loop invariants for exhaustive partitioning into counts or buckets."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project


def verify(project: Project, source: str) -> tuple[str, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"parts.py": source})
    out = project.root / "generated"
    result = project.run(
        "verify",
        "check",
        "--auto",
        "--forbid-all-axioms",
        "--out",
        str(out),
        "--dafny",
        dafny,
        "parts.py",
    )
    output = result.stdout + result.stderr
    assert "BLOCKED" not in output, output
    return output, next(out.rglob("partition.dfy.gen")).read_text()


def test_exhaustive_bucket_partition(project: Project) -> None:
    output, generated = verify(
        project,
        """\
        def partition(xs: list[int]) -> None:
            low: list[int] = []
            high: list[int] = []
            for x in xs:
                if x < 0:
                    low.append(x)
                else:
                    high.append(x)
            assert len(low) + len(high) == len(xs)
        """,
    )
    assert "PASS " in output, output
    assert "invariant |low| + |high| == i" in generated


def test_three_way_partition_with_counter_and_reverse_walk(project: Project) -> None:
    output, generated = verify(
        project,
        """\
        def partition(xs: list[int]) -> None:
            low = 0
            high = 0
            zeroes: list[int] = []
            i = len(xs)
            while i > 0:
                i -= 1
                if xs[i] < 0:
                    low += 1
                elif xs[i] > 0:
                    high += 1
                else:
                    zeroes.append(i)
            assert low + high + len(zeroes) == len(xs)
        """,
    )
    assert "PASS " in output, output
    assert "invariant low + high + |zeroes| == |xs| - i" in generated


@pytest.mark.parametrize(
    "branch",
    [
        "elif x > 0:\n            high += 1",
        "else:\n            high += 1\n            high += 1",
        "else:\n            if x > 1:\n                high += 1",
        "if x <= 1:\n            high += 1",
    ],
)
def test_non_exhaustive_or_overlapping_counts(project: Project, branch: str) -> None:
    output, generated = verify(
        project,
        f"""\
def partition(xs: list[int]) -> None:
    low = 0
    high = 0
    for x in xs:
        if x < 0:
            low += 1
        {branch}
    assert low + high == len(xs)
""",
    )
    assert "FAIL " in output and "assertion might not hold" in output, output
    assert "invariant low + high" not in generated


def test_partition_invariant_does_not_prove_individual_counts(project: Project) -> None:
    output, generated = verify(
        project,
        """\
        def partition(n: int) -> None:
            low = 0
            high = 0
            for i in range(1, n):
                if i < 10:
                    low += 1
                else:
                    high += 1
            assert low == high
        """,
    )
    assert "FAIL " in output and "assertion might not hold" in output, output
    assert "invariant low + high ==" in generated
