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
