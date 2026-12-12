from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
JSON = """\
type Node = list[Node] | dict[str, Node] | str | bool | int | float | None

"""


def verify(project: Project, source: str, *, valid: bool, blocked: str = "") -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({CORE: source})
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0 and "PASS" in output, output
    elif blocked:
        assert result.returncode != 0 and blocked in output, output
    else:
        assert result.returncode == 1 and "assertion might not hold" in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_recursive_nullable_union_preserves_child_tags(project: Project, valid: bool) -> None:
    verify(
        project,
        JSON
        + textwrap.dedent(f"""\
        def inspect(value: Node) -> int:
            if isinstance(value, list) and value:
                first = value[0]
                if isinstance(first, dict):
                    assert len(first) {">=" if valid else ">"} 0
                    return len(first)
            return 0
        """),
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_null_child_is_reachable(project: Project, valid: bool) -> None:
    verify(
        project,
        JSON
        + textwrap.dedent(f"""\
        def inspect(value: Node) -> int:
            if isinstance(value, list) and value:
                if value[0] is None:
                    assert {"len(value) > 0" if valid else "False"}
            return 0
        """),
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_dict_and_list_runtime_union(project: Project, valid: bool) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        def inspect(value: list[int] | dict[str, int] | str) -> int:
            if isinstance(value, dict | list):
                assert {"not " if valid else ""}isinstance(value, str)
                return 1
            return len(value)
        """),
        valid=valid,
    )


@pytest.mark.parametrize("annotation", ["tuple[int, ...]", "Sequence[int]", "Mapping[str, int]"])
def test_erased_container_classes_are_blocked(project: Project, annotation: str) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        from collections.abc import Mapping, Sequence

        def inspect(value: {annotation} | str) -> int:
            assert isinstance(value, (list, dict))
            return 0
        """),
        valid=False,
        blocked="runtime list/dict test",
    )


def test_erased_container_alias_cannot_inherit_list_tag(project: Project) -> None:
    verify(
        project,
        textwrap.dedent("""\
        type A = list[int] | str
        type B = tuple[int, ...] | str

        def inspect(first: A, second: B) -> int:
            assert isinstance(second, list)
            return 0
        """),
        valid=False,
        blocked="ambiguous runtime classes",
    )


def test_opaque_member_is_not_assumed_disjoint(project: Project) -> None:
    verify(
        project,
        textwrap.dedent("""\
        def inspect(value: object | int) -> int:
            assert not isinstance(value, str)
            return 0
        """),
        valid=False,
        blocked="opaque union member",
    )


@pytest.mark.parametrize("valid", [True, False])
def test_json_length_requires_a_sized_value(project: Project, valid: bool) -> None:
    verify(
        project,
        JSON
        + textwrap.dedent(f"""\
        def inspect(value: Node) -> bool:
            if isinstance(value, {"(list, dict)" if valid else "(int, list)"}):
                return len(value) == 0
            return False
        """),
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_union_truthiness_tracks_empty_containers(project: Project, valid: bool) -> None:
    verify(
        project,
        JSON
        + textwrap.dedent(f"""\
        def inspect(value: Node) -> int:
            if isinstance(value, dict | list) and value:
                assert len(value) {">" if valid else "=="} 0
            return 0
        """),
        valid=valid,
    )


def test_shadowed_container_does_not_match_builtin(project: Project) -> None:
    verify(
        project,
        JSON
        + textwrap.dedent("""\
        def inspect(value: Node, list: int) -> bool:
            return isinstance(value, list)
        """),
        valid=False,
        blocked="shadowed runtime container class",
    )


def test_structural_json_equality_cannot_assume_true_differs_from_one(project: Project) -> None:
    verify(
        project,
        JSON
        + textwrap.dedent("""\
        def inspect(value: Node, other: Node) -> bool:
            return value == other
        """),
        valid=False,
        blocked="equality across tagged numeric variants",
    )
