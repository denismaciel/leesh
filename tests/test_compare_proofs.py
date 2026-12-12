"""Public CI must fail on individual regressions without printing private identifiers."""

from __future__ import annotations

import json
from pathlib import Path

import pytest

from benchmarks.compare_proofs import main


def write_report(path: Path, statuses: tuple[str, ...]) -> None:
    targets = [
        {
            "target": f"private.py::function_{i}",
            "status": status,
            "verified": int(status == "passed"),
            "diagnostic": "private source snippet",
        }
        for i, status in enumerate(statuses)
    ]
    path.write_text(json.dumps({"schema": 1, "mode": "auto", "targets": targets}))


@pytest.mark.parametrize(
    ("statuses", "expected"),
    [
        (("passed", "blocked", "empty"), 0),
        (("passed", "passed", "empty"), 0),
        (("empty", "blocked", "passed"), 1),
        (("passed", "failed", "empty"), 1),
        (("passed", "blocked"), 1),
        (("passed", "blocked", "empty", "blocked"), 1),
        (("passed", "private-unknown-status", "empty"), 2),
    ],
)
def test_supplied_reports(
    tmp_path: Path,
    capsys: pytest.CaptureFixture[str],
    statuses: tuple[str, ...],
    expected: int,
) -> None:
    baseline = tmp_path / "private-baseline.json"
    candidate = tmp_path / "private-candidate.json"
    write_report(baseline, ("passed", "blocked", "empty"))
    write_report(candidate, statuses)
    assert main([str(baseline), str(candidate)]) == expected
    out, err = capsys.readouterr()
    assert "private" not in out + err
    if expected == 2:
        assert "Invalid or unreadable candidate" in err
    else:
        assert "1/3 verified" in out
        assert f"Regressions: {expected}" in out


def test_missing_baseline_does_not_log_path(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    assert main([str(tmp_path / "private.json"), "candidate.json"]) == 2
    out, err = capsys.readouterr()
    assert "private" not in out + err
    assert "Invalid or unreadable baseline" in err
