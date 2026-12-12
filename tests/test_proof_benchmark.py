from __future__ import annotations

import json
import os
import shutil
from pathlib import Path

import pytest
from conftest import Project, binary_path

from benchmarks.python_proofs import blocker_category, main


def report(path: Path, **statuses: str) -> Path:
    rows = []
    for name, status in statuses.items():
        row: dict[str, object] = {
            "target": f"src/example.py::{name}",
            "status": status,
            "diagnostic": "private source snippet",
        }
        if status != "blocked":
            row["verified"] = {"passed": 2, "failed": 1}.get(status, 0)
        rows.append(row)
    path.write_text(json.dumps({"schema": 1, "mode": "auto", "targets": rows}))
    return path


def test_baseline_tracks_individual_targets_not_just_totals(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    raw = report(tmp_path / "run", proof="passed", other="empty", bad="failed", unknown="blocked")
    baseline = tmp_path / "local/baseline.json"
    args = ["--openlexi-report", str(raw)]
    assert main([*args, "--write-baseline", str(baseline)]) == 0
    assert "private source snippet" not in baseline.read_text()
    checked = [*args, "--baseline", str(baseline)]
    assert main(checked) == 0
    assert main([*checked, "--fail-on-failure"]) == 1
    assert main(args) == 1
    capsys.readouterr()
    report(raw, proof="empty", other="passed", bad="failed", unknown="blocked")
    assert main(checked) == 1
    output = capsys.readouterr().out
    assert "1/4 verified (25.00%)" in output
    assert "1 no obligations, 1 failed, 1 blocked" in output
    assert "on passing targets: 2, on failing targets: 1" in output
    assert "REGRESSION openlexi src/example.py::proof: passed -> empty" in output
    assert "CHANGE openlexi src/example.py::other: empty -> passed" in output
    assert "1 gained, 1 lost, 0 previously blocked now failing" in output


def test_new_failure_is_separate_from_a_lost_proof(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    raw = report(tmp_path / "run", first="blocked", second="passed", third="empty")
    baseline = tmp_path / "base"
    args = ["--coverwatch-report", str(raw)]
    assert main([*args, "--write-baseline", str(baseline)]) == 0
    report(raw, first="failed", second="passed", third="empty")
    assert main([*args, "--baseline", str(baseline)]) == 1
    assert main([*args, "--min-verified-percent", "80"]) == 1
    output = capsys.readouterr().out
    assert "0 gained, 0 lost, 1 previously blocked now failing" in output
    assert "2 more verified targets needed" in output


def test_missing_and_new_failed_targets_are_regressions(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    raw = report(tmp_path / "run", dropped="blocked", kept="passed")
    baseline = tmp_path / "base"
    args = ["--coverwatch-report", str(raw)]
    assert main([*args, "--write-baseline", str(baseline)]) == 0
    report(raw, new="failed", kept="passed")
    assert main([*args, "--baseline", str(baseline)]) == 1
    output = capsys.readouterr().out
    assert "blocked -> removed" in output
    assert "new -> failed" in output
    assert main(["--openlexi-report", str(raw), "--baseline", str(baseline)]) == 2


def test_gate_is_per_project_and_counts_all_targets(tmp_path: Path) -> None:
    a = report(tmp_path / "a", a="passed", b="passed", c="passed", d="passed", e="blocked")
    b = report(tmp_path / "b", a="passed", b="passed", c="passed", d="empty")
    args = ["--openlexi-report", str(a), "--min-verified-percent", "80"]
    assert main(args) == 0
    report(a, a="passed", b="passed", c="passed", d="passed", e="passed")
    assert main([*args, "--coverwatch-report", str(b)]) == 1


def test_zero_obligations_never_counts_as_proved(tmp_path: Path) -> None:
    raw = report(tmp_path / "report", f="passed")
    data = json.loads(raw.read_text())
    data["targets"][0]["verified"] = 0
    raw.write_text(json.dumps(data))
    assert main(["--openlexi-report", str(raw), "--min-verified-percent", "1"]) == 1


@pytest.mark.parametrize(
    "rows",
    [
        [],
        [{"target": "one", "status": "unrecognized"}],
        [{"target": "one", "status": "passed", "verified": True}],
        [{"target": "one", "status": "passed", "verified": 1, "axioms": ["unsafe"]}],
        [{"target": "dup", "status": "blocked"}] * 2,
    ],
)
def test_invalid_report_does_not_replace_baseline(tmp_path: Path, rows: list[object]) -> None:
    raw = tmp_path / "raw"
    raw.write_text(json.dumps({"schema": 1, "mode": "auto", "targets": rows}))
    base = tmp_path / "base"
    base.write_text("before")
    assert main(["--coverwatch-report", str(raw), "--write-baseline", str(base)]) == 2
    assert base.read_text() == "before"


def test_real_auto_discovery_and_explicit_scope(project: Project, tmp_path: Path) -> None:
    if not (os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")):
        pytest.skip("Dafny unavailable")
    core = "src/openlexi/domains/order/core.py"
    policy = "src/openlexi/domains/order/nested/policy.py"
    model = "src/openlexi/domains/order/model.py"
    project.write(
        {
            "pyproject.toml": '[project]\nname = "openlexi"\n',
            core: "def square(n: int) -> int:\n    assert n * n >= 0\n    return n * n\n",
            policy: "def identity(n: int) -> int:\n    return n\n",
            model: "def bad(n: int) -> int:\n    assert n > 0\n    return n\n",
        }
    )
    base = tmp_path / "base.json"
    before = {p for p in project.root.rglob("*") if p.is_file()}
    args = [
        "--binary",
        str(binary_path()),
        "--openlexi",
        str(project.root),
        "--coverwatch",
        str(project.root),
        "--jobs",
        "1",
    ]
    assert main([*args, "--write-baseline", str(base)]) == 0
    data = json.loads(base.read_text())["consumers"]
    assert data["openlexi"] == {f"{core}::square": "passed", f"{policy}::identity": "empty"}
    assert data["coverwatch"] == {**data["openlexi"], f"{model}::bad": "failed"}
    assert {p for p in project.root.rglob("*") if p.is_file()} == before | {base}


def test_blocker_summary_counts_each_target_once_without_source(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    raw = report(tmp_path / "run", a="blocked", b="blocked", c="blocked", d="failed", e="blocked")
    data = json.loads(raw.read_text())
    for i, diagnostic in enumerate(
        ["dynamic import in helper", "dynamic import in loader", "type mismatch", "type mismatch"]
    ):
        data["targets"][i]["diagnostic"] = diagnostic + " private source snippet"
    raw.write_text(json.dumps(data))
    args = ["--coverwatch-report", str(raw), "--min-verified-percent", "80"]
    assert main([*args, "--top-blockers", "2"]) == 1
    output = capsys.readouterr().out
    assert "2  dynamic imports" in output
    assert "1  type mismatch" in output
    assert "unclassified" not in output
    assert "private source snippet" not in output
    assert "BELOW TARGET" in output


def test_unknown_callback_diagnostics_share_a_category(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    raw = report(tmp_path / "run", a="blocked", b="blocked", c="blocked")
    data = json.loads(raw.read_text())
    for row, diagnostic in zip(
        data["targets"],
        [
            "callback has no statically verified implementation",
            "expected a workspace callback function",
            "Python object identity is not represented by value equality",
        ],
        strict=True,
    ):
        row["diagnostic"] = diagnostic + " private source snippet"
    raw.write_text(json.dumps(data))
    args = ["--openlexi-report", str(raw), "--min-verified-percent", "80"]
    assert main([*args, "--top-blockers", "2"]) == 1
    output = capsys.readouterr().out
    assert "2  unknown callbacks" in output
    assert "1  object identity" in output
    assert "private source snippet" not in output


@pytest.mark.parametrize(
    ("reason", "category"),
    [
        ("unsupported scalar Option(Str)", "Finilei options"),
        ("unsupported scalar Named(12, [])", "Finilei named types"),
        ("unsupported named type constructor", "Finilei constructors"),
        ("unsupported struct model", "Finilei records"),
        ("unsupported instruction CallValue(1)", "Finilei callbacks"),
        ("unresolved Finilei wrapper type", "Finilei wrappers"),
        ("unsupported instruction MakeRecord { fields: 2 }", "Finilei records"),
        ("not an exported function", "Finilei exports"),
    ],
)
def test_finilei_reasons_precede_generic_export(reason: str, category: str) -> None:
    assert blocker_category(f"unsupported Finilei export `private`: {reason}") == category


def test_shared_blocker_locations_exclude_failures_and_source(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    raw = report(tmp_path / "run", a="blocked", b="blocked", c="failed", d="blocked")
    data = json.loads(raw.read_text())
    for row, line in zip(data["targets"], [12, 12, 12, 20], strict=True):
        row["diagnostic"] = f"lib/helper.py:{line}: private source snippet"
    raw.write_text(json.dumps(data))
    args = ["--coverwatch-report", str(raw), "--min-verified-percent", "80"]
    assert main([*args, "--top-blockers", "2"]) == 1
    output = capsys.readouterr().out
    assert "2  shared location lib/helper.py:12" in output
    assert "lib/helper.py:20" not in output
    assert "private source snippet" not in output
