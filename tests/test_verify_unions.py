from __future__ import annotations

import os
import shutil
import textwrap

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"
RECORDS = """\
from dataclasses import dataclass

@dataclass(frozen=True)
class Create:
    value: int
    revision: int

@dataclass(frozen=True)
class Keep:
    value: int

type Decision = Create | Keep

@dataclass(frozen=True)
class Plan:
    decision: Decision

"""


def prove(project: Project, source: str, *, valid: bool) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("Dafny unavailable")
    project.write({CORE: RECORDS + textwrap.dedent(source)})
    result = project.run("verify", "check", "--auto", "--dafny", dafny, CORE)
    output = result.stdout + result.stderr
    if valid:
        assert result.returncode == 0, output
        assert "PASS" in output, output
    else:
        assert result.returncode == 1, output
        assert (
            "assertion might not hold" in output or "precondition could not be proved" in output
        ), output


@pytest.mark.parametrize("valid", [True, False])
def test_local_variant_is_not_wrapped_twice(project: Project, valid: bool) -> None:
    prove(
        project,
        f"""\
        def plan(x: int) -> Plan:
            decision = Create(x, 2)
            result = Plan(decision)
            match result.decision:
                case Create(value=value):
                    assert value == {"x" if valid else "x + 1"}
                case Keep():
                    assert False
            return result
        """,
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_shared_field_destructor_and_accessor_do_not_collide(project: Project, valid: bool) -> None:
    prove(
        project,
        f"""\
        def read(plan: Plan) -> int:
            match plan.decision:
                case Create(value=value) | Keep(value=value):
                    assert plan.decision.value == {"value" if valid else "0"}
                    return value
        """,
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_guarded_match_proves_it_cannot_fall_through(project: Project, valid: bool) -> None:
    prove(
        project,
        f"""\
        def read(decision: Decision) -> int:
            match decision:
                case Keep():
                    return 0
                case Create(revision=n) if n < 0:
                    return -1
                case Create(revision=n) if n {">=" if valid else ">"} 0:
                    return n
        """,
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_isinstance_union_tests_each_variant(project: Project, valid: bool) -> None:
    prove(
        project,
        f"""\
        def check(d: Decision) -> None:
            assert {"" if valid else "not "}isinstance(d, Create | Keep)
        """,
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_sequence_widening_and_union_equality(project: Project, valid: bool) -> None:
    prove(
        project,
        f"""\
        def check(items: tuple[Keep, ...]) -> None:
            decisions: tuple[Decision, ...] = items
            assert len(decisions) == len(items)
            if len(items) > 0:
                assert items[0] {"==" if valid else "!="} decisions[0]
        """,
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_partial_union_fields_need_a_proven_variant(project: Project, valid: bool) -> None:
    prove(
        project,
        f"""\
        @dataclass(frozen=True)
        class Absent:
            code: int

        def read(item: Create | Keep | Absent) -> int:
            if isinstance(item, {"Absent" if valid else "Create"}):
                return 0
            return item.value
        """,
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_replace_dispatches_and_rechecks_selected_constructor(
    project: Project, valid: bool
) -> None:
    prove(
        project,
        f"""\
        from dataclasses import replace

        @dataclass(frozen=True)
        class Strict:
            value: int

            def __post_init__(self) -> None:
                assert self.value > 0

        def update(item: Keep | Strict) -> Keep | Strict:
            updated = replace(item, value={1 if valid else 0})
            assert isinstance(updated, Strict) == isinstance(item, Strict)
            return updated
        """,
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_module_qualified_constructors_and_same_named_records(
    project: Project, valid: bool
) -> None:
    record = """\
        from dataclasses import dataclass

        @dataclass(frozen=True)
        class Message:
            value: int
    """
    project.write(
        {
            "src/example/domains/orders/left.py": record,
            "src/example/domains/orders/right.py": record,
        }
    )
    prove(
        project,
        f"""\
        import example.domains.orders.left as left
        from example.domains.orders import right
        from example.domains.orders.right import Message as Alternative

        @dataclass(frozen=True)
        class Envelope:
            message: left.Message | right.Message

        def check(x: int) -> None:
            envelope = Envelope(right.Message(x))
            match envelope.message:
                case left.Message():
                    assert False
                case Alternative(value=n):
                    assert n == {"x" if valid else "x + 1"}
        """,
        valid=valid,
    )


@pytest.mark.parametrize("valid", [True, False])
def test_partial_union_property_has_an_obligation(project: Project, valid: bool) -> None:
    prove(
        project,
        f"""\
        @dataclass(frozen=True)
        class First:
            @property
            def revision(self) -> int:
                return 1

        @dataclass(frozen=True)
        class Second:
            @property
            def revision(self) -> int:
                return 2

        def check(item: First | Second | Keep) -> int:
            if isinstance(item, {"Keep" if valid else "Second"}):
                return 0
            return item.revision
        """,
        valid=valid,
    )
