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


@pytest.mark.parametrize("valid", [True, False])
def test_dynamic_scalar_projection_preserves_payload(project: Project, valid: bool) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        def inspect(value: object) -> str:
            if isinstance(value, str):
                clean = value.strip()
                assert len(clean) {"<=" if valid else "<"} len(value)
                return clean
            if isinstance(value, bool):
                assert isinstance(value, bool)
            return ""
        """),
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_opaque_residual_is_open(project: Project, valid: bool) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        def inspect(value: object) -> bool:
            if value is None:
                assert not isinstance(value, (str, bool))
                return False
            if not isinstance(value, (str, bool)):
                assert {"value is not None" if valid else "False"}
            return True
        """),
        valid=valid,
    )


@pytest.mark.parametrize(
    ("expr", "blocked"),
    [
        ("value == value", "cannot compare an opaque value"),
        ("value == None", "cannot compare an opaque value"),
        ("str(value) == ''", "cannot stringify an opaque value"),
        ("bool(value)", "PyTruthy"),
        ("isinstance(value, float)", "runtime class of an opaque value"),
    ],
)
def test_raw_operations_still_blocked(project: Project, expr: str, blocked: str) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        def inspect(value: object) -> bool:
            if isinstance(value, str):
                return True
            return {expr}
        """),
        valid=False,
        blocked=blocked,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_dynamic_mapping_and_list_narrowing(project: Project, valid: bool) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        def inspect(row: dict[str, object]) -> str:
            items = row.get("items")
            if not isinstance(items, list) or not items:
                return ""
            first = items[0]
            if isinstance(first, str):
                assert len(items) {">" if valid else "=="} 0
                return first
            return ""
        """),
        valid=valid,
    )


@pytest.mark.parametrize(
    ("expr", "blocked"),
    [
        ("value == value", "cannot compare an opaque value"),
        ("value is value", "cannot compare an opaque value"),
        ("[value] == [value]", "cannot compare an opaque value"),
        ("len(set(value)) > 0", "cannot hash an opaque value"),
        ('str(value) == ""', "cannot stringify an opaque value"),
    ],
)
def test_dynamic_lists_do_not_gain_equality_or_identity(
    project: Project, expr: str, blocked: str
) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        def inspect(value: object) -> bool:
            if isinstance(value, list):
                return {expr}
            return False
        """),
        valid=False,
        blocked=blocked,
    )


def test_dynamic_list_alias_mutation_is_blocked(project: Project) -> None:
    verify(
        project,
        textwrap.dedent("""\
        def inspect(value: object) -> bool:
            if isinstance(value, list) and len(value) > 1:
                alias = value
                alias[0] = alias[1]
                return True
            return False
        """),
        valid=False,
        blocked="mutation of possibly borrowed list or dict",
    )


def test_present_mapping_entry_can_still_be_none(project: Project) -> None:
    verify(
        project,
        textwrap.dedent("""\
        def inspect(row: dict[str, object]) -> bool:
            if "a" in row:
                assert row.get("a") is not None
            return True
        """),
        valid=False,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_boxed_scalars_keep_tags_and_nullable_payloads(project: Project, valid: bool) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        def row(n: int | None, text: str, ok: bool) -> dict[str, object]:
            return {{"a": n, "b": text, "c": ok, "d": None}}

        def check(n: int | None, text: str, ok: bool) -> None:
            data = row(n, text, ok)
            assert (data["a"] is None) == (n is None)
            assert isinstance(data["b"], str)
            assert isinstance(data["c"], bool)
            assert data["d"] is None
            if n is not None:
                assert {"not " if valid else ""}isinstance(data["a"], bool)
        """),
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_dynamic_integer_includes_bools(project: Project, valid: bool) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        def inspect(value: object) -> bool:
            if isinstance(value, bool):
                assert {"not " if not valid else ""}isinstance(value, int)
            return isinstance(value, int)
        """),
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_dynamic_mapping_lookup(project: Project, valid: bool) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        from collections.abc import Mapping as Table

        def inspect(value: object) -> int:
            if isinstance(value, Table):
                label = value.get("label")
                if isinstance(label, str):
                    assert len(label) {">=" if valid else ">"} 0
                    return len(label)
            return 0
        """),
        valid=valid,
    )


def test_dynamic_mapping_refuses_unknown_key(project: Project) -> None:
    verify(
        project,
        textwrap.dedent("""\
        from typing import Mapping

        def inspect(value: object, key: object) -> bool:
            if isinstance(value, Mapping):
                return value.get(key) is None
            return False
        """),
        valid=False,
        blocked="opaque mapping lookup requires a string key",
    )


@pytest.mark.parametrize("valid", [True, False])
def test_dynamic_dict_is_a_mapping(project: Project, valid: bool) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        from collections.abc import Mapping

        def inspect(value: object) -> bool:
            mapping = isinstance(value, Mapping)
            concrete = isinstance(value, dict)
            if {"concrete" if valid else "mapping"}:
                assert {"mapping" if valid else "concrete"}
            return concrete
        """),
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_dynamic_dict_optional_lookup(project: Project, valid: bool) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        def inspect(data: dict[str, object]) -> int:
            value = data.get("config")
            if isinstance(value, dict):
                assert len(value) {">=" if valid else ">"} 0
                return len(value)
            return 0
        """),
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_checked_integer_comparison_preserves_bool(project: Project, valid: bool) -> None:
    verify(
        project,
        textwrap.dedent(f"""\
        def inspect(value: object) -> bool:
            if isinstance(value, int):
                if value == 1:
                    assert 0 < value
                if isinstance(value, bool):
                    assert 0 <= value <= {1 if valid else 0}
            return isinstance(value, int) and value > 0
        """),
        valid=valid,
    )


def test_unguarded_object_ordering_is_not_total(project: Project) -> None:
    verify(
        project,
        "def inspect(value: object) -> bool:\n    return value > 0\n",
        valid=False,
        blocked="destructor",
    )
