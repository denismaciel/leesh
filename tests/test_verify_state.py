"""Finite models checked by real TLC when available."""

from __future__ import annotations

import json
import os
import shutil
import textwrap
from pathlib import Path

import pytest

from leesh.verify_state import main

TLC = pytest.mark.skipif(
    not (shutil.which("tlc") or os.getenv("LEESH_TLC_JAR")),
    reason="install tlc or set LEESH_TLC_JAR",
)

ORDERS = """\
from dataclasses import dataclass

@dataclass(frozen=True)
class State:
    seen: frozenset[str] = frozenset()

INITIAL = State()
ACTORS = {"producer": ("create", "publish"), "indexer": ("index",)}
ORDER = ((("producer", 1), ("indexer", 0)),)

def enabled(state, actor, event):
    return actor != "indexer" or "publish" in state.seen

def transition(state, actor, event):
    return State(state.seen | {event})

def invariant(state):
    return "publish" not in state.seen or "create" in state.seen
"""


def model(folder: Path, source: str) -> list[str]:
    path = folder / "model.py"
    path.write_text(textwrap.dedent(source), encoding="utf-8")
    return [str(path), "--allow-exec", "--out", str(folder / "output")]


def test_requires_opt_in_even_for_generation(tmp_path: Path) -> None:
    marker = tmp_path / "executed"
    args = model(tmp_path, f"open({str(marker)!r}, 'w').close()")
    assert main([args[0], "--emit-only"]) == 2
    assert not marker.exists()


def test_emits_numeric_transition_table_without_embedded_python(tmp_path: Path) -> None:
    args = model(tmp_path, ORDERS)
    assert main([*args, "--emit-only", "--check-idempotency"]) == 0
    out = tmp_path / "output"
    text = (out / "LeeshState.tla").read_text()
    assert "retry => state' = state" in text
    assert "Delivered(2) > 0 => Delivered(1) > 1" in text
    assert "producer" not in text
    assert "INVARIANT Safe Ordered Idempotent" in (out / "LeeshState.cfg").read_text()
    assert json.loads((out / "states.json").read_text())["actors"] == ["producer", "indexer"]


def test_reject_incomplete_graph(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    args = model(tmp_path, ORDERS)
    assert main([*args, "--emit-only", "--max-states", "2"]) == 2
    assert "model incomplete" in capsys.readouterr().err
    assert not (tmp_path / "output").exists()


@pytest.mark.parametrize(
    "change",
    [
        "INITIAL = []",
        "ORDER = ((('missing', 0), ('producer', 1)),)",
        "def transition(state, actor, event): return {}",
        "def invariant(state): return 1",
        "def enabled(state, actor, event): return None",
    ],
)
def test_reject_invalid_models(tmp_path: Path, change: str) -> None:
    assert main([*model(tmp_path, ORDERS + change), "--emit-only"]) == 2


@TLC
def test_tlc_checks_ordered_idempotent_delivery(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    args = model(tmp_path, ORDERS)
    assert main([*args, "--check-idempotency", "--retries", "2"]) == 0
    assert "PASS TLC" in capsys.readouterr().out


@TLC
def test_delayed_redelivery_counterexample_and_replay(tmp_path: Path) -> None:
    args = model(
        tmp_path,
        """\
        INITIAL = ""
        ACTORS = {"left": ("a",), "right": ("b",)}
        def transition(state, actor, event):
            return event
        """,
    )
    assert main([*args, "--check-idempotency"]) == 1
    trace = tmp_path / "output/counterexample.json"
    failure = json.loads(trace.read_text())
    assert failure["failure"] == "Idempotent"
    first, other, retry = failure["steps"][1:]
    assert first["actor"] == retry["actor"] != other["actor"]
    assert retry["retry"] == 1
    assert main([*args, "--replay", str(trace)]) == 1
    failure["steps"][-1]["state"] = "changed"
    trace.write_text(json.dumps(failure))
    assert main([*args, "--replay", str(trace)]) == 2


@TLC
@pytest.mark.parametrize(
    ("change", "violation"),
    [
        ("def enabled(*args): return True", "Ordered"),
        ("def enabled(*args): return False", "Deadlock"),
        ("def invariant(state): return False", "Safe"),
        ("def invariant(state): return len(state.seen) < 3", "Safe"),
    ],
)
def test_tlc_failure_kinds(tmp_path: Path, change: str, violation: str) -> None:
    args = model(tmp_path, ORDERS + change)
    assert main(args) == 1
    trace = json.loads((tmp_path / "output/counterexample.json").read_text())
    assert trace["failure"] == violation


@TLC
def test_distinguish_bool_and_int_states(tmp_path: Path) -> None:
    args = model(
        tmp_path,
        """\
        INITIAL = 1
        ACTORS = {"worker": ("start",)}
        def transition(state, actor, event): return True
        def invariant(state): return type(state) is int
        """,
    )
    assert main(args) == 1
