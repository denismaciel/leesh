"""Contract checks shared by ordinary Python and generated Dafny."""

from __future__ import annotations

from dataclasses import FrozenInstanceError, replace
from pathlib import Path

import pytest
from conftest import Project
from leesh_core import (
    ContractError,
    Err,
    FrozenMap,
    NonEmptyString,
    Ok,
    PositiveInt,
    Result,
    SortedTuple,
    UniqueTuple,
    ensures,
    invariant,
    record,
    requires,
    transition,
)
from test_verify_results import verify

from leesh.verify_state import Model


@record
class Count:
    value: int

    @invariant
    def valid(self) -> bool:
        return self.value >= 0


def test_record_validation() -> None:
    assert Count(0).value == 0
    with pytest.raises(ContractError):
        replace(Count(1), value=-1)
    with pytest.raises(FrozenInstanceError):
        Count(1).__setattr__("value", 0)
    with pytest.raises(ContractError):
        NonEmptyString("")
    with pytest.raises(ContractError):
        PositiveInt(0)
    with pytest.raises(TypeError):
        PositiveInt(True)
    assert PositiveInt(1).value == 1
    assert NonEmptyString(" ").value == " "


def test_collection_validation() -> None:
    source = {"x": 1}
    snapshot = FrozenMap(source)
    source["x"] = 2
    assert snapshot == {"x": 1}
    assert SortedTuple([1, 1]) == (1, 1)
    assert UniqueTuple([2, 1]) == (2, 1)
    with pytest.raises(ValueError):
        SortedTuple([2, 1])
    with pytest.raises(ValueError):
        UniqueTuple([1, 2, 1])


def test_executable_contracts() -> None:
    @requires(lambda n: n > 0)
    @ensures(lambda result: result < 10)
    def inc(n: int = 1) -> int:
        return n + 1

    assert inc() == 2
    with pytest.raises(ContractError, match="precondition"):
        inc(n=-1)
    with pytest.raises(ContractError, match="postcondition"):
        inc(10)

    @transition(lambda old, new: new >= old)
    def apply(state: int, delta: int) -> int:
        return state + delta

    assert apply(2, 3) == 5
    with pytest.raises(ContractError, match="transition"):
        apply(2, -3)


def test_typed_outcome() -> None:
    def parse(n: int) -> Result[PositiveInt, str]:
        return Ok(PositiveInt(n)) if n > 0 else Err("not positive")

    assert parse(0) == Err("not positive")
    assert parse(1) == Ok(PositiveInt(1))


def test_state_discovers_decorated_step(tmp_path: Path) -> None:
    path = tmp_path / "model.py"
    path.write_text("""\
from leesh_core import transition

INITIAL = 0
ACTORS = {"worker": (1, -2)}

@transition(lambda old, new: new >= old)
def deliver(state: int, actor: str, event: int) -> int:
    return state + event
""")
    model = Model.load(path)
    assert model.apply(0, (0, 0)) == 1
    with pytest.raises(ContractError):
        model.apply(1, (0, 1))


IMPORTS = """\
from leesh_core import PositiveInt, NonEmptyString, requires, ensures, transition
from leesh_core import record, invariant, SortedTuple, UniqueTuple, FrozenMap, Ok, Err, Result

@record
class Count:
    value: int

    @invariant
    def valid(self) -> bool:
        return self.value >= 0
"""


@pytest.mark.parametrize(
    ("expression", "valid"),
    [
        ("PositiveInt(n*n + 1).value", True),
        ("PositiveInt(n).value", False),
        ("Count(n*n).value", True),
        ("Count(n).value", False),
        ("SortedTuple((n, n+1))[0]", True),
        ("SortedTuple((n, n-1))[0]", False),
        ("UniqueTuple((n, n+1))[0]", True),
        ("UniqueTuple((n, n))[0]", False),
        ('FrozenMap({"key": n})["key"]', True),
        ('FrozenMap({"key": n})["missing"]', False),
    ],
)
def test_constructed_values(project: Project, expression: str, valid: bool) -> None:
    status, output = verify(
        project, IMPORTS + f"\ndef outer(n: int) -> int:\n    return {expression}\n"
    )
    assert (status == 0) == valid and "BLOCKED" not in output, output


def test_propagation(project: Project) -> None:
    status, output = verify(
        project,
        IMPORTS
        + """
def outer(n: PositiveInt, text: NonEmptyString, count: Count, xs: SortedTuple[int]) -> int:
    assert n.value > 0
    assert len(text.value) > 0
    assert count.value >= 0
    if len(xs) >= 2:
        assert xs[0] <= xs[1]
    return n.value
""",
    )
    assert status == 0 and "PASS" in output, output


@pytest.mark.parametrize("valid", [True, False])
def test_contract_and_transition(project: Project, valid: bool) -> None:
    status, output = verify(
        project,
        IMPORTS
        + f"""
@requires(lambda x: x >= 0)
@ensures(lambda result: result > 0)
@transition(lambda old, new: new == old + 1)
def outer(n: int) -> int:
    return n + {1 if valid else 2}
""",
    )
    assert (status == 0) == valid and "BLOCKED" not in output, output


def test_requires_checked_by_caller(project: Project) -> None:
    status, output = verify(
        project,
        IMPORTS
        + """
@requires(lambda x: x > 0)
def inc(n: int) -> int:
    return n + 1

def outer(n: int) -> int:
    return inc(n)
""",
    )
    assert status == 1 and "precondition" in output, output


def test_boundary_parsers() -> None:
    from leesh_core import nonempty_string, positive_int

    assert positive_int(2) == Ok(PositiveInt(2))
    assert nonempty_string("x") == Ok(NonEmptyString("x"))
    for value in (0, True, False, "3", -1, None):
        assert isinstance(positive_int(value), Err)
    for value in (2, "", None):
        assert isinstance(nonempty_string(value), Err)


@pytest.mark.parametrize(
    ("parser", "check"),
    [
        ("positive_int", "value.value > 0"),
        ("nonempty_string", "len(value.value) > 0"),
    ],
)
def test_verify_parser_implementation(project: Project, parser: str, check: str) -> None:
    status, output = verify(
        project,
        f"""\
from leesh_core import {parser}, Ok, Err

def outer(raw: object) -> bool:
    match {parser}(raw):
        case Ok(value=value):
            assert {check}
            return True
        case Err(error=error):
            assert len(error) > 0
            return False
""",
    )
    assert status == 0 and "PASS" in output, output


def test_dynamic_int_requires_excluding_bool(project: Project) -> None:
    status, output = verify(
        project,
        IMPORTS
        + """
def outer(value: object) -> PositiveInt:
    if isinstance(value, int) and value > 0:
        return PositiveInt(value)
    return PositiveInt(1)
""",
    )
    assert status == 1 and "FAIL" in output, output


@pytest.mark.parametrize(
    "extra",
    [
        "@requires(lambda a, b: a > b)",
        "@requires(lambda n: external(n))",
        "@ensures(lambda result: result + 1)",
        "@transition(lambda new: new > 0)",
    ],
)
def test_invalid_predicates_are_blocked(project: Project, extra: str) -> None:
    status, output = verify(
        project, IMPORTS + f"\n{extra}\ndef outer(n: int) -> int:\n    return n\n"
    )
    assert status == 1 and "BLOCKED" in output, output


def test_local_runtime_shadow(project: Project) -> None:
    project.write({"src/leesh_core.py": "def requires(x): return lambda f: f\n"})
    status, output = verify(
        project,
        IMPORTS
        + "\n@requires(lambda n: n > 0)\ndef outer(n: int) -> int:\n"
        + "    assert n > 0\n    return n\n",
    )
    assert status == 1 and "shadows" in output, output


def test_stacked_contract_guards(project: Project) -> None:
    status, output = verify(
        project,
        IMPORTS
        + """
@requires(lambda n: n != 0)
@requires(lambda n: 10 // n > 0)
@ensures(lambda result: 10 // result > 0)
@ensures(lambda result: result != 0)
def outer(n: int) -> int:
    return n
""",
    )
    assert status == 0 and "PASS" in output, output


def test_shadowed_predicate_builtin(project: Project) -> None:
    status, output = verify(
        project,
        IMPORTS
        + """
def len(s: str) -> int:
    return 1

@requires(lambda s: len(s) > 0)
def outer(s: str) -> str:
    return s[0]
""",
    )
    assert status == 1 and "shadowed builtin len" in output, output
