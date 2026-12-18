from __future__ import annotations

import os
import shutil

import pytest
from conftest import Project

CORE = "src/example/domains/orders/core.py"


def test_verify_inspect_reports_ready_and_blocked(project: Project) -> None:
    project.write(
        {
            CORE: (
                "def clamp_positive(value: int) -> int:\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return value\n\n"
                "def unsupported_eval(code: str) -> int:\n"
                "    return eval(code)\n"
            )
        }
    )

    result = project.run("verify", "inspect", CORE)
    assert result.returncode == 0
    assert "READY" in result.stdout
    assert "clamp_positive" in result.stdout
    assert "BLOCKED" in result.stdout
    assert "unsupported_eval" in result.stdout


def test_verify_gen_writes_dfy_gen_file(project: Project) -> None:
    project.write(
        {
            CORE: (
                "#@ verify\n"
                "#@ ensures result >= 0\n"
                "def clamp_positive(value: int) -> int:\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return value\n"
            )
        }
    )

    out_dir = project.root / "verify-out"
    result = project.run("verify", "gen", "--out", str(out_dir), CORE)
    assert result.returncode == 0
    generated = out_dir / "example/domains/orders/core.dfy.gen"
    assert generated.is_file()
    text = generated.read_text()
    assert "function clamp_positive" in text
    assert "ensures result >= 0" in text


def test_verify_check_empty_workspace_auto_discovery(project: Project) -> None:
    project.write({CORE: "VALUE = 1\n"})

    result = project.run("verify", "check")
    assert result.returncode == 0
    assert "No files with #@ verify" in result.stdout


def test_verify_config_section_is_validated_by_check(project: Project) -> None:
    project.manifest(
        "[verify]\n"
        'out_dir = "verify"\n'
        "jobs = 2\n"
        "timeout_seconds = 15\n"
        "forbid_auto_axioms = true\n"
        "auto_setup = false\n"
        "counterexamples = true\n"
    )
    project.write({CORE: "VALUE = 1\n"})

    assert project.run("check").returncode == 0

    project.manifest("[verify]\nunknown_option = true\n")
    bad = project.run("check")
    assert bad.returncode == 2
    assert "LIT003" in bad.stderr


def test_verify_ruff_spaced_pythonic_dsl_sidecar_and_summary(project: Project) -> None:
    project.write(
        {
            CORE: (
                "# @ verify\n"
                "# @ ensures result >= 0 and IsBounded(result, limit)\n"
                "# @ ensures fallback is not None and value < 0 => result >= 0\n"
                "def clamp_to_limit(value: int, limit: int, fallback: int | None) -> int:\n"
                "    if limit <= 0:\n"
                "        return 0\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return limit if value > limit else value\n"
            ),
            "src/example/domains/orders/core.verify.dfy": (
                "predicate IsBounded(v: int, limit: int) {\n  limit <= 0 ==> v == 0\n}\n"
            ),
        }
    )

    summary = project.run("verify", "summary")
    assert summary.returncode == 0, summary.stdout + summary.stderr
    assert "Trust summary:" in summary.stdout
    assert "1 verified" in summary.stdout
    assert "+sidecar" in summary.stdout

    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        return

    checked = project.run("verify", "check", "--dafny", dafny, "--summary", "--proof-stats")
    assert checked.returncode == 0, checked.stdout + checked.stderr
    assert "PASS" in checked.stdout
    assert "Trust summary:" in checked.stdout
    stats = project.root / ".leesh-cache/verify/example/domains/orders/core.dfy.csv"
    header, *rows = stats.read_text(encoding="utf-8").splitlines()
    assert "TestResult.Duration" in header and "TestResult.ResourceCount" in header
    assert any("clamp_to_limit" in row for row in rows)


def test_verify_check_emits_pythonic_counterexample_on_failure(project: Project) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("dafny not installed in test environment")

    project.write(
        {
            CORE: (
                "# @ verify\n"
                "# @ requires limit > 0\n"
                "# @ ensures result => price <= limit\n"
                "def within_limit(price: int, limit: int) -> bool:\n"
                "    return price >= 0\n"
            )
        }
    )

    failed = project.run("verify", "check", "--dafny", dafny)
    assert failed.returncode == 1
    assert "FAIL" in failed.stderr
    assert "Counterexample (best-effort):" in failed.stderr
    assert "price" in failed.stderr and "limit" in failed.stderr


def test_verify_check_runs_dafny_when_available(project: Project) -> None:
    dafny = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN") or shutil.which("dafny")
    if not dafny:
        pytest.skip("dafny not installed in test environment")

    project.write(
        {
            CORE: (
                "#@ verify\n"
                "#@ ensures result >= 0\n"
                "#@ ensures value >= 0 ==> result == value\n"
                "def clamp_positive(value: int) -> int:\n"
                "    if value < 0:\n"
                "        return 0\n"
                "    return value\n"
            )
        }
    )

    result = project.run("verify", "check", "--dafny", dafny)
    assert result.returncode == 0, result.stdout + result.stderr
    assert "PASS" in result.stdout


@pytest.mark.skipif(os.name == "nt", reason="Uses an executable shell fixture")
@pytest.mark.parametrize(
    ("errors", "retry", "expect_model"),
    [
        (0, "model", False),
        (1, "model", True),
        (1, "failed", False),
        (1, "different", False),
    ],
)
def test_verify_retries_only_proof_errors_and_preserves_original_diagnostics(
    project: Project, errors: int, retry: str, expect_model: bool
) -> None:
    source = "# @ verify\n# @ ensures result == x\ndef identity(x: int) -> int:\n    return x\n"
    project.write({CORE: source})
    log = project.root / "invocations"
    dafny = project.root / "dafny"
    dafny.write_text(
        f"""#!/bin/sh
cat >/dev/null
echo "$@" >> "{log}"
case "$*" in
  *--extract-counterexample*)
    if [ "{retry}" = failed ]; then exit 2; fi
    echo '<stdin>(7,2): Error: retry-only failure'
    if [ "{retry}" = model ]; then
      echo '<stdin>(9,1): Error: assertion might not hold'
      echo ' Related counterexample:'
      echo ' <stdin>(9,1): initial state:'
      echo ' assume 42 == x;'
    fi
    echo 'Dafny program verifier finished with 1 verified, 2 errors'
    ;;
  *)
    echo '<stdin>(3,2): Error: Verification of Foo timed out after 30 seconds.'
    if [ {errors} = 1 ]; then
      echo '<stdin>(9,1): Error: assertion might not hold'
      echo '<stdin>(5,2): Related location: original context'
    fi
    echo 'Dafny program verifier finished with 3 verified, {errors} errors, 1 time out'
    ;;
esac
exit 1
""",
        encoding="utf-8",
    )
    dafny.chmod(0o755)
    result = project.run(
        "verify", "check", "--dafny", str(dafny), "--proof-stats", "--timeout", "30"
    )
    assert result.returncode == 1
    calls = log.read_text().splitlines()
    assert len(calls) == 1 + errors
    assert "--verification-time-limit 30" in calls[0]
    assert "--log-format csv;LogFileName=" in calls[0]
    if errors:
        assert "--verification-time-limit 15" in calls[1]
        assert "--log-format" not in calls[1]
        assert "original context" in result.stderr
        assert "assertion might not hold" in result.stderr
    assert "timed out after 30 seconds" in result.stderr
    assert "retry-only failure" not in result.stderr
    assert f"3 verified, {errors} errors, 1 time out" in result.stderr
    assert ("inputs: x = 42" in result.stderr) == expect_model
