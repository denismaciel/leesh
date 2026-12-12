"""Finite actor schedules inferred from a single-register async service."""

from __future__ import annotations

import os
import runpy
import shutil
from pathlib import Path

import pytest

from leesh.verify_model import Cursor, Model
from leesh.verify_services import service_model
from leesh.verify_state import _compile, _explain, main

SOURCE = """\
INITIAL = 0
ACTORS = {"a": ((1,),), "b": ((2,),)}

def add(previous, delta):
    return previous + delta

async def increment(repository, amount):
    state = await repository.get()
    updated = add(state, amount)
    await repository.save(updated)
"""


def load(tmp_path: Path, source: str = SOURCE, *, atomic: bool = False) -> Model:
    path = tmp_path / "model.py"
    path.write_text(source)
    return service_model(path, "increment", runpy.run_path(str(path)), atomic=atomic)


@pytest.mark.parametrize("nested", [False, True])
def test_lost_update_and_atomic_storage(tmp_path: Path, nested: bool) -> None:
    source = SOURCE
    if nested:
        source = source.replace("    updated = add(state, amount)\n", "").replace(
            "save(updated)", "save(add(state, amount))"
        )
    split = load(tmp_path, source)
    table = _compile(split, 1, 100)
    assert len(table.unsafe) == 2
    trace = _explain(split, [(0, 0), (1, 0), (1, 1), (2, 1), (2, 2)], 1, False)
    assert trace.failure == "Safe"
    state = trace.steps[-1]["state"]
    assert isinstance(state, str) and "value=2" in state and "stale=True" in state

    atomic = load(tmp_path, source, atomic=True)
    table = _compile(atomic, 1, 100)
    assert table.unsafe == set()
    assert table.states == [0, 1, 2, 3]


@pytest.mark.parametrize("atomic", [False, True])
def test_invariant_observes_committed_register(tmp_path: Path, atomic: bool) -> None:
    source = SOURCE.replace('{"a": ((1,),), "b": ((2,),)}', '{"a": ((1,), (2,))}')
    model = load(tmp_path, source, atomic=atomic)
    assert not _compile(model, 1, 100).unsafe
    model = load(tmp_path, source + "\ndef invariant(value): return value < 3", atomic=atomic)
    assert len(_compile(model, 1, 100).unsafe) == 1


def test_stale_after_value_restored(tmp_path: Path) -> None:
    model = load(tmp_path, SOURCE.replace("((2,),)", "((2,), (-2,))"))
    path: list[Cursor] = [(0, 0), (1, 0), (1, 1), (1, 2), (1, 3), (1, 4), (2, 4)]
    assert _explain(model, path, 1, False).failure == "Safe"


@pytest.mark.parametrize(
    ("before", "after"),
    [
        ("async def increment", "def increment"),
        ("def add", "async def add"),
        ("repository.get()", "repository.get(1)"),
        ("repository.save", "another.save"),
        ("await repository.save", "repository.save"),
        ("save(updated)", "save(state)"),
        ("save(updated)", "save(updated, amount)"),
        ("add(state, amount)", "add(amount, state)"),
        ("add(state, amount)", "add(state, -amount)"),
        ("add(state, amount)", "other.add(state, amount)"),
        ("updated =", "add ="),
        ("updated = add", "updated = repository"),
        ("async def increment", "@staticmethod\nasync def increment"),
        ("state = await", "amount = await"),
        ("    updated =", "    print(state)\n    updated ="),
        ("    updated =", "    if amount:\n        updated ="),
        ("((1,),)", "(1,)"),
        ("((1,),)", "((1, 2),)"),
        ("((1,),)", "(([],),)"),
        ("INITIAL = 0", "INITIAL = []"),
    ],
)
def test_block_unsupported(tmp_path: Path, before: str, after: str) -> None:
    source = SOURCE.replace(before, after)
    if after == "def increment":
        source = source.replace("await ", "")
    with pytest.raises(ValueError):
        load(tmp_path, source)


@pytest.mark.parametrize(
    "extra",
    [
        "ORDER = ()",
        "def enabled(*args): return True",
        "def transition(*args): return 1",
        "async def invariant(state): return True",
        "async def increment(repository, amount): pass",
        "increment = add",
    ],
)
def test_block_ambiguous_models(tmp_path: Path, extra: str) -> None:
    with pytest.raises(ValueError):
        load(tmp_path, SOURCE + "\n" + extra, atomic=True)


def test_no_drop_of_nonboolean_invariant(tmp_path: Path) -> None:
    model = load(tmp_path, SOURCE + "\ndef invariant(state): return 1")
    with pytest.raises(ValueError, match="must return bool"):
        _compile(model, 1, 100)


def test_cli_requires_explicit_storage_and_no_stage_retries(tmp_path: Path) -> None:
    path = tmp_path / "model.py"
    path.write_text(SOURCE)
    args = [
        str(path),
        "--allow-exec",
        "--service",
        "increment",
        "--emit-only",
        "--out",
        str(tmp_path),
    ]
    assert main(args) == 2
    assert main([*args, "--storage", "register", "--retries", "1"]) == 2
    assert not (tmp_path / "LeeshState.tla").exists()


@pytest.mark.skipif(
    not (shutil.which("tlc") or os.getenv("LEESH_TLC_JAR")),
    reason="install tlc or set LEESH_TLC_JAR",
)
def test_tlc_lost_update_and_replay(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    path = tmp_path / "model.py"
    path.write_text(SOURCE)
    args = [str(path), "--allow-exec", "--service", "increment", "--storage"]
    assert main([*args, "register", "--out", str(tmp_path)]) == 1
    assert "stale=True" in capsys.readouterr().out
    trace = tmp_path / "counterexample.json"
    assert main([*args, "register", "--replay", str(trace)]) == 1
    assert "FAIL Safe" in capsys.readouterr().out
    assert main([*args, "atomic"]) == 0
    assert "PASS TLC" in capsys.readouterr().out
