"""Structural recursion through a checked sequence callback."""

from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

TREE = """\
from __future__ import annotations
from dataclasses import dataclass
from collections.abc import Callable

def collect[T](raw: object, f: Callable[[object], T]) -> tuple[T, ...]:
    if not isinstance(raw, (list, tuple, set, frozenset)):
        raise ValueError()
    return tuple(f(x) for x in raw)

@dataclass(frozen=True)
class Tree:
    children: tuple[Tree, ...]

    @classmethod
    def parse(cls, raw: object) -> Tree:
        if isinstance(raw, list):
            return cls(collect(raw, cls.parse))
        return cls(())

def outer(raw: object) -> Tree:
    return Tree.parse(raw)
"""


def check(project: Project, source: str) -> tuple[int, str]:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({"tree.py": source})
    p = project.run(
        "verify",
        "check",
        "--auto",
        "--forbid-all-axioms",
        "--function",
        "outer",
        "--dafny",
        dafny,
        "tree.py",
    )
    return p.returncode, p.stdout + p.stderr


@pytest.mark.parametrize("receiver", ["cls", "Tree"])
def test_recursive_child_is_smaller(project: Project, receiver: str) -> None:
    status, output = check(project, TREE.replace("cls.parse", f"{receiver}.parse"))
    assert status == 0 and "1 passed" in output, output


def test_repeated_input_must_not_verify(project: Project) -> None:
    status, output = check(project, TREE.replace("return cls(())", "return cls.parse(raw)"))
    assert status == 1 and "decreases" in output, output


@pytest.mark.parametrize("guard", [True, False])
def test_classmethod_only_checked_for_present_values(project: Project, guard: bool) -> None:
    status, output = check(
        project,
        f"""\
from collections.abc import Callable
from dataclasses import dataclass

def optional[T](raw: object, f: Callable[[object], T]) -> T | None:
    return None if raw is None else f(raw)

@dataclass(frozen=True)
class Positive:
    n: int

    @classmethod
    def parse(cls, n: int) -> Positive:
        if n <= 0:
            raise ValueError()
        return cls(n)

def outer(n: int | None) -> Positive | None:
    if n is not None and n <= 0 and {guard}:
        return None
    return optional(n, Positive.parse)
""",
    )
    assert status == int(not guard) and ("1 passed" if guard else "FAIL") in output, output


@pytest.mark.parametrize("kind", ["list", "tuple"])
def test_mapping_preserves_python_tuple_type(project: Project, kind: str) -> None:
    result = "list[int]" if kind == "list" else "tuple[int, ...]"
    status, output = check(
        project,
        TREE.split("@dataclass")[0]
        + f"""
def outer(xs: list[int]) -> {result}:
    values = collect(xs, lambda x: x + 1)
    assert len(values) == len(xs)
    return values
""",
    )
    if kind == "list":
        assert status == 1 and "changes Python sequence class" in output, output
    else:
        assert status == 0 and "1 passed" in output, output


@pytest.mark.parametrize("missing", [True, False])
def test_collect_empty_default(project: Project, missing: bool) -> None:
    data = "{}" if missing else '{"k": None}'
    status, output = check(
        project,
        TREE.split("@dataclass")[0]
        + f"""
def outer() -> tuple[int, ...]:
    data: dict[str, object] = {data}
    values = collect(data.get("k", ()), lambda x: 7)
    assert len(values) == 0
    return values
""",
    )
    assert (status == 0) == missing, output
