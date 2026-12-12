"""Static inspection, finite closure, inductive strengthening and scheduled dispatch."""

from __future__ import annotations

import json
import os
import shutil
from pathlib import Path

import pytest
from conftest import REPOSITORY, binary_path

from leesh.verify_state import main

EXAMPLE = REPOSITORY / "docs/examples/placement_machine.py"
D = pytest.mark.skipif(
    not (os.getenv("LEESH_DAFNY") or os.getenv("DAFNY_BIN") or shutil.which("dafny")),
    reason="Dafny unavailable",
)
COUNTER = """\
from dataclasses import dataclass

@dataclass(frozen=True)
class Counter:
    value: int

INITIAL = Counter(0)

def set_count(s: Counter, n: int) -> Counter:
    return Counter(n)

def invariant(s: Counter) -> bool:
    return s.value >= 0
"""


def write(tmp_path: Path, source: str) -> str:
    path = tmp_path / "example.py"
    path.write_text(source)
    return str(path)


def test_infer_never_executes(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    path = write(tmp_path, EXAMPLE.read_text() + "\nraise RuntimeError('executed')")
    assert main([path, "--infer"]) == 0
    quote, bind = json.loads(capsys.readouterr().out)["candidates"]
    assert quote["name"] == "quote"
    assert bind["outcomes"][1]["updates"] == [["status", "Status.BOUND"]]
    assert bind["outcomes"][1]["unchanged"] == ["selection"]
    assert bind["outcomes"][1]["when"] == [
        "not (state.status != Status.QUOTED or state.selection is None)"
    ]
    assert main([path, "--explore"]) == 2


def test_closed_graph(capsys: pytest.CaptureFixture[str]) -> None:
    assert main([str(EXAMPLE), "--explore", "--allow-exec"]) == 0
    result = json.loads(capsys.readouterr().out)
    assert len(result["states"]) == 3 and len(result["edges"]) == 6
    assert (
        "state.status != Status.BOUND or state.selection is not None" in result["reachable_facts"]
    )


def test_shortest_violation(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    path = write(
        tmp_path,
        EXAMPLE.read_text().replace("status=Status.BOUND)", "status=Status.BOUND, selection=None)"),
    )
    assert main([path, "--explore", "--allow-exec"]) == 1
    assert [s["event"] for s in json.loads(capsys.readouterr().out)["trace"]] == [
        "('quote',)",
        "('bind',)",
    ]


def test_initial_violation(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    path = write(tmp_path, COUNTER + "\nACTIONS = (('set_count', 1),)\nINITIAL = Counter(-1)")
    assert main([path, "--explore", "--allow-exec"]) == 1
    assert json.loads(capsys.readouterr().out)["trace"] == []


@pytest.mark.parametrize(
    "extra",
    [
        "",
        "ACTIONS = (('set_count',),)",
        "ACTIONS = (('unknown', 0),)",
        "ACTIONS = (('set_count', True),)",
        "ACTIONS = (('set_count', 0),)\ndef reset(s: Counter) -> Counter: return s",
    ],
)
def test_bad_action_domains(tmp_path: Path, extra: str) -> None:
    assert main([write(tmp_path, COUNTER + extra), "--explore", "--allow-exec"]) == 2


def test_refuse_incomplete_closure(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    source = COUNTER.replace("Counter(n)", "Counter(s.value + n)") + "ACTIONS = (('set_count', 1),)"
    assert main([write(tmp_path, source), "--explore", "--allow-exec", "--max-states", "4"]) == 2
    assert "closure incomplete" in capsys.readouterr().err


def test_typed_rejection_and_boolean_domain(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    source = (
        COUNTER
        + """
ACTIONS = (("set_count", 1), ("reset", False), ("reset", True))
def reset(state: Counter, allowed: bool) -> Counter | None:
    if allowed:
        return Counter(0)
    return None
"""
    )
    assert main([write(tmp_path, source), "--explore", "--allow-exec"]) == 0
    edges = json.loads(capsys.readouterr().out)["edges"]
    assert [1, "('reset', False)", 1, True] in edges


def test_dispatched_schedule(tmp_path: Path) -> None:
    source = EXAMPLE.read_text() + '\nACTORS = {"a": (("quote",),), "b": (("bind",),)}'
    args = [write(tmp_path, source), "--discover", "--allow-exec", "--out", str(tmp_path)]
    assert main([*args, "--emit-only"]) == 0
    assert len(json.loads((tmp_path / "states.json").read_text())["states"]) == 3


@D
def test_induct_strengthens_with_reachable_facts(capsys: pytest.CaptureFixture[str]) -> None:
    assert main([str(EXAMPLE), "--explore", "--allow-exec", "--induct"], binary_path()) == 0
    assert "PASS Dafny checked INITIAL and 2 transition" in capsys.readouterr().out


@D
def test_induction_is_not_restricted_to_sampled_actions(tmp_path: Path) -> None:
    path = write(tmp_path, COUNTER + "ACTIONS = (('set_count', 1),)")
    assert main([path, "--explore", "--allow-exec"]) == 0
    assert main([path, "--induct"], binary_path()) == 1


@D
def test_induction_requires_base_case(tmp_path: Path) -> None:
    source = COUNTER.replace("Counter(0)", "Counter(-1)").replace("return Counter(n)", "return s")
    assert main([write(tmp_path, source), "--induct"], binary_path()) == 1


def test_follow_record_import_without_execution(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    (tmp_path / "model.py").write_text(
        "class State:\n    label: str\n    n: int\nraise RuntimeError('imported')\n"
    )
    source = """\
from model import State as Account
from dataclasses import replace as change

def add(s: Account, *, x: int) -> Account:
    n = s.n + x
    return change(s, n=n)
"""
    assert main([write(tmp_path, source), "--infer"]) == 0
    (candidate,) = json.loads(capsys.readouterr().out)["candidates"]
    assert candidate["preserves"] == ["label"]
    assert candidate["outcomes"][0]["bindings"] == [["n", "s.n + x"]]


def test_no_frame_claim_when_branch_incomplete(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    source = EXAMPLE.read_text().replace(
        "    return replace(state, status=Status.BOUND)", "    raise ValueError()"
    )
    assert main([write(tmp_path, source), "--infer"]) == 0
    bind = json.loads(capsys.readouterr().out)["candidates"][1]
    assert bind["incomplete"] and bind["preserves"] == []


@D
def test_induct_keyword_only_argument(tmp_path: Path) -> None:
    source = COUNTER.replace(", n: int", ", *, n: int").replace("Counter(n)", "Counter(n * n)")
    assert main([write(tmp_path, source), "--induct"], binary_path()) == 0


@D
def test_discovery_strengthens_a_noninductive_business_rule(tmp_path: Path) -> None:
    # Binding assumes the earlier quote operation selected a quote. The business
    # rule alone admits a QUOTED input with no selection, so induction fails.
    source = EXAMPLE.read_text().replace(" or state.selection is None", "")
    path = write(tmp_path, source)
    assert main([path, "--induct"], binary_path()) == 1
    assert main([path, "--explore", "--allow-exec", "--induct"], binary_path()) == 0


def test_discover_multiple_decorated_transitions(tmp_path: Path) -> None:
    source = """\
from leesh_core import record, invariant, transition

@record
class Light:
    on: bool

    @invariant
    def valid(self) -> bool:
        return True

INITIAL = Light(False)

@transition(lambda old, new: new.on)
def enable(state: Light) -> Light:
    return Light(True)

@transition(lambda old, new: not new.on)
def disable(state: Light) -> Light:
    return Light(False)
"""
    assert main([write(tmp_path, source), "--explore", "--allow-exec"]) == 0
    source += 'ACTORS = {"a": (("enable",),), "b": (("disable",),)}'
    args = [write(tmp_path, source), "--discover", "--allow-exec", "--out", str(tmp_path)]
    assert main([*args, "--emit-only"]) == 0


REQUEST = """\
from dataclasses import dataclass
from enum import Enum
from uuid import UUID

class Phase(Enum):
    READY = "ready"
    RUNNING = "running"

@dataclass(frozen=True)
class Job:
    phase: Phase
    run_id: UUID | None

INITIAL = Job(Phase.READY, None)
ACTIONS = (("request", UUID(int=1)), ("request", UUID(int=2)))

def request(state: Job, *, run_id: UUID) -> Job | None:
    if state.phase != Phase.READY:
        return None
    return Job(Phase.RUNNING, run_id)

def is_valid_state(state: Job) -> bool:
    return state.phase != Phase.RUNNING or state.run_id is not None
"""


@D
def test_uuid_keyword_explore_and_induct(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    path = write(tmp_path, REQUEST)
    assert main([path, "--explore", "--allow-exec", "--induct"], binary_path()) == 0
    output = capsys.readouterr().out
    result, _ = json.JSONDecoder().raw_decode(output)
    assert len(result["states"]) == 3 and sum(edge[3] for edge in result["edges"]) == 4
    assert "PASS Dafny checked INITIAL and 1 transition" in output


@D
def test_uuid_optional_induction_checks_success(tmp_path: Path) -> None:
    source = REQUEST.replace("Job(Phase.RUNNING, run_id)", "Job(Phase.RUNNING, None)")
    assert main([write(tmp_path, source), "--induct"], binary_path()) == 1


def test_uuid_keyword_schedule(tmp_path: Path) -> None:
    model = REQUEST + '\nACTORS = {"one": (ACTIONS[0],), "two": (ACTIONS[1],)}\n'
    path = write(tmp_path, model)
    args = [path, "--discover", "--allow-exec", "--out", str(tmp_path), "--emit-only"]
    assert main(args) == 0
    table = json.loads((tmp_path / "states.json").read_text())
    assert len(table["states"]) == 3
    assert "UUID(" in table["events"][0][0]


@pytest.mark.parametrize(
    "change",
    [
        ("UUID(int=1)", "42"),
        ("UUID(int=1)", "UUID(int=1), False"),
        ('("request", UUID(int=1))', '("request",)'),
        ("return Job(Phase.RUNNING, run_id)", "return False"),
    ],
)
def test_keyword_event_rejects_bad_inputs_and_returns(
    tmp_path: Path, change: tuple[str, str]
) -> None:
    path = write(tmp_path, REQUEST.replace(*change))
    assert main([path, "--explore", "--allow-exec"]) == 2


def test_positional_and_inferred_keyword_only_defaults(tmp_path: Path) -> None:
    source = COUNTER.replace(", n: int", ", /, n: int, *, enabled: bool = True").replace(
        "return Counter(n)", "return Counter(n) if enabled else s"
    )
    source += "ACTIONS = (('set_count', 1), ('set_count', -1, False))\n"
    assert main([write(tmp_path, source), "--explore", "--allow-exec"]) == 0
    inferred = COUNTER.replace(", n: int", ", *, reset: bool").replace(
        "return Counter(n)", "return Counter(0) if reset else s"
    )
    assert main([write(tmp_path, inferred), "--explore", "--allow-exec"]) == 0


@D
def test_induct_rejects_undeclared_optional_outcome(tmp_path: Path) -> None:
    path = write(tmp_path, REQUEST.replace("return None", "return False"))
    assert main([path, "--induct"], binary_path()) != 0


@D
def test_uuid_matching_completion(tmp_path: Path) -> None:
    source = (
        REQUEST
        + """
def complete(state: Job, run_id: UUID) -> Job | None:
    if state.run_id != run_id:
        return None
    return Job(Phase.READY, None)
"""
    )
    assert main([write(tmp_path, source), "--induct"], binary_path()) == 0


def test_induct_rejects_shadowed_uuid(tmp_path: Path) -> None:
    (tmp_path / "uuid.py").write_text("raise RuntimeError('executed')")
    assert main([write(tmp_path, REQUEST), "--induct"], binary_path()) == 2


def test_ambiguous_state_predicates(tmp_path: Path) -> None:
    model = REQUEST + "\ndef invariant(state: Job) -> bool:\n    return True\n"
    path = write(tmp_path, model)
    assert main([path, "--explore", "--allow-exec"]) == 2
    assert main([path, "--induct"], binary_path()) == 2


def test_exploration_checks_named_state_predicate(tmp_path: Path) -> None:
    model = REQUEST.replace("Job(Phase.RUNNING, run_id)", "Job(Phase.RUNNING, None)")
    assert main([write(tmp_path, model), "--explore", "--allow-exec"]) == 1
