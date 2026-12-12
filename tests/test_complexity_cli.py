"""`leesh complexity --prove`: advice, input validation and the real native pipeline."""

from __future__ import annotations

import json
import os
import shutil
from pathlib import Path

import pytest
from conftest import binary_path

from leesh import _native
from leesh.complexity_cli import Decision, main, render_json, render_text

BINARY = binary_path()
native = pytest.mark.skipif(not BINARY.is_file(), reason="build the native executable first")
dafny = pytest.mark.skipif(
    not (os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")),
    reason="Dafny unavailable",
)


def row(status: str, remove: str | None) -> dict[str, object]:
    return {"line": 3, "function": "pick", "status": status, "reason": "", "remove": remove}


@pytest.mark.parametrize(
    ("status", "remove", "advice"),
    [
        ("unreachable", "then", "delete the condition and then arm, keep any else body"),
        ("implied", "else", "delete the condition and else arm, keep the then body"),
        ("implied", None, "delete only the condition, run the then body unconditionally"),
        ("equivalent", "then", "delete the condition and then arm"),
        ("equivalent", None, "delete only the condition"),
        ("significant", None, "keep: concrete inputs show removing either arm"),
        ("unknown", None, "review manually"),
    ],
)
def test_advice_names_the_rewrite(status: str, remove: str | None, advice: str) -> None:
    assert Decision.parse(row(status, remove)).action.startswith(advice)


@pytest.mark.parametrize(
    "bad",
    [
        row("maybe", None),
        row("unreachable", None),
        row("unreachable", "else"),
        row("implied", "then"),
        row("significant", "then"),
        row("equivalent", "both"),
        {**row("unknown", None), "line": "3"},
        {**row("unknown", None), "function": None},
        ["not", "a", "row"],
    ],
)
def test_invalid_proof_rows_are_rejected(bad: object) -> None:
    with pytest.raises(ValueError):
        Decision.parse(bad)


@pytest.mark.parametrize(("status", "remove"), [("implied", None), ("significant", None)])
def test_reports_mark_removals_as_apply_one_then_recheck(status: str, remove: str | None) -> None:
    metrics: dict[str, object] = {"functions": [], "totals": {}}
    decisions = [Decision.parse(row(status, remove))]
    removable = status == "implied"
    report = json.loads(render_json(Path("m.py"), metrics, decisions))
    assert report["apply_one_then_recheck"] is removable
    text = render_text(Path("m.py"), metrics, decisions)
    assert ("Warning: apply one removal, then rerun --prove" in text) is removable


def test_bad_inputs_exit_2(tmp_path: Path, capsys: pytest.CaptureFixture[str]) -> None:
    source = tmp_path / "mod.py"
    source.write_text("def f(x):\n    return x\n")
    assert main([str(tmp_path / "nope.py"), "--prove"], BINARY) == 2
    assert main([str(source), "--prove", "--timeout", "0"], BINARY) == 2
    assert main([str(source), "--prove"], tmp_path / "missing-binary") == 2
    err = capsys.readouterr().err
    assert "no such file" in err and "--timeout" in err and "executable missing" in err


def test_launcher_routes_prove_to_python(tmp_path: Path, capsys) -> None:
    assert _native.main(["complexity", str(tmp_path / "nope.py"), "--prove"]) == 2
    assert "leesh complexity: no such file" in capsys.readouterr().err


@native
@dafny
def test_prove_report_keeps_native_metrics(tmp_path: Path, capsys) -> None:
    source = tmp_path / "mod.py"
    source.write_text(
        "def pick(x: int) -> int:\n"
        "    if x > 0:\n"
        "        if x > -1:\n"
        "            return 1\n"
        "        return 2\n"
        "    return 3\n"
    )
    code = main([str(source), "--prove", "--format", "json", "--timeout", "120"], BINARY)
    report = json.loads(capsys.readouterr().out)
    assert [f["name"] for f in report["functions"]] == ["pick"]
    assert report["totals"]["functions"] == 1
    inner = next(d for d in report["decisions"] if d["line"] == 3)
    assert (inner["status"], inner["remove"]) == ("implied", None)
    assert inner["action"].startswith("delete only the condition")
    assert report["apply_one_then_recheck"] is True
    assert code == 1


@native
def test_text_report_for_unsupported_source(tmp_path: Path, capsys) -> None:
    source = tmp_path / "mod.py"
    source.write_text("def pick(x: str) -> str:\n    if x:\n        return x\n    return ''\n")
    assert main([str(source), "--prove"], BINARY) == 0
    out = capsys.readouterr().out
    assert "pick (line 1): complexity" in out
    assert "line 2 in pick: unknown (unsupported:" in out
    assert "-> review manually" in out and "0 removable of 1 decisions" in out


@native
def test_python_parse_failure_exits_2(tmp_path: Path, capsys) -> None:
    source = tmp_path / "mod.py"
    source.write_text("# -*- coding: no-such-codec -*-\ndef f(x: int) -> int:\n    return x\n")
    assert main([str(source), "--prove"], BINARY) == 2
    assert "cannot parse" in capsys.readouterr().err
