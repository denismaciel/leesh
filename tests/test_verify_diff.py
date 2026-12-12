"""Unit and end-to-end tests for the differential execution fuzzer (`leesh.verify_diff`)."""

from __future__ import annotations

import json
import os
import shutil
import sys
from dataclasses import dataclass
from datetime import date, datetime, timedelta
from decimal import Decimal
from enum import StrEnum
from pathlib import Path

import pytest

from leesh.verify_diff import (
    DafnyType,
    _load_python_module,
    diff_module,
    generate_boundary_values,
    main,
    parse_dafny_module,
    parse_dafny_type,
    preprocess_dafny_for_py,
)


def _find_dafny() -> str | None:
    env_bin = os.environ.get("LEESH_DAFNY") or os.environ.get("DAFNY_BIN")
    if env_bin and Path(env_bin).is_file():
        return env_bin
    on_path = shutil.which("dafny")
    if on_path:
        return on_path
    cached = Path.home() / ".cache" / "leesh" / "dafny" / "4.11.0" / "dafny" / "dafny"
    if cached.is_file():
        return str(cached)
    return None


class _SampleColor(StrEnum):
    RED = "red"
    GREEN = "green"
    BLUE = "blue"


@dataclass(frozen=True)
class _SampleOrder:
    item: str
    qty: int
    color: _SampleColor
    discount: Decimal | None = None


# ---------------------------------------------------------------------------
# Fast unit tests (no Dafny binary required)
# ---------------------------------------------------------------------------


def test_parse_dafny_type_primitives_and_nested() -> None:
    assert parse_dafny_type("int") == DafnyType("int")
    assert parse_dafny_type("Option<string>") == DafnyType("Option", (DafnyType("string"),))
    assert parse_dafny_type("Result<Unit, BindingValidationError>") == DafnyType(
        "Result", (DafnyType("Unit"), DafnyType("BindingValidationError"))
    )
    assert parse_dafny_type("map<string, Option<seq<int>>>") == DafnyType(
        "map",
        (
            DafnyType("string"),
            DafnyType("Option", (DafnyType("seq", (DafnyType("int"),)),)),
        ),
    )
    assert parse_dafny_type("(int, string, bool)") == DafnyType(
        "tuple", (DafnyType("int"), DafnyType("string"), DafnyType("bool"))
    )


def test_parse_dafny_module_and_preprocess() -> None:
    sample_dfy = """\
// AUTO-GENERATED
module Demo_Orders {
  datatype Option<T> = None | Some(value: T)
  type UUID(==, !new, 0)
  type Bytes(==, !new)
  const UUID_NAMESPACE_URL: UUID
  type DateTime = int

  function DateOf(dt: DateTime): int {
    dt / 86400000000
  }

  function {:axiom} StripCasefold(s: string): string
    ensures s == "" ==> StripCasefold(s) == ""

  function {:axiom} py_custom_check(x: int): bool
    ensures py_custom_check(x) == true

  datatype Status =
    | OPEN
    | CLOSED

  datatype Order = Order(
    id: UUID,
    amount: int,
    status: Status := Status.OPEN
  )

  function is_open(o: Order): bool
    requires o.amount >= 0
  {
    o.status == Status.OPEN
  }
}
"""
    schema = parse_dafny_module(sample_dfy)
    assert schema.module_name == "Demo_Orders"
    assert schema.time_unit_us is True
    assert "UUID" in schema.abstract_types
    assert "Bytes" in schema.abstract_types
    assert "StripCasefold" in schema.prelude_axioms
    assert "py_custom_check" in schema.user_axioms
    assert "Status" in schema.datatypes
    assert "Order" in schema.datatypes
    assert schema.datatypes["Order"].is_single_record
    assert len(schema.datatypes["Order"].variants[0].fields) == 3
    assert "is_open" in schema.functions
    assert schema.functions["is_open"].return_type == DafnyType("bool")
    assert schema.functions["is_open"].requires == ("o.amount >= 0",)

    processed = preprocess_dafny_for_py(sample_dfy)
    assert "type UUID = string" in processed
    assert "type Bytes = seq<int>" in processed
    assert 'const UUID_NAMESPACE_URL: UUID := "6ba7b811-9dad-11d1-80b4-00c04fd430c8"' in processed
    assert 'function {:axiom} {:extern "leesh_prelude", "StripCasefold"} StripCasefold' in processed
    assert (
        'function {:axiom} {:extern "leesh_user_axiom", "py_custom_check"} py_custom_check'
        in processed
    )


def test_generate_boundary_values_covers_adversarial_seeds() -> None:
    ints = generate_boundary_values(int)
    assert {0, 1, -1, 2, -2, 100, -100, 2**53 + 3}.issubset(set(ints))

    floats = generate_boundary_values(float)
    assert any(isinstance(v, float) and v != v for v in floats)  # NaN
    assert float("inf") in floats
    assert 0.0 in floats and 1e-9 in floats

    decs = generate_boundary_values(Decimal)
    assert Decimal("0") in decs
    assert Decimal("0." + "9" * 29) in decs
    assert Decimal("Infinity") in decs

    assert generate_boundary_values(bool) == [True, False]

    strs = generate_boundary_values(str)
    for expected in ("", " ", "a", "abc", "ABC", "ß", "É", "a@b.com", "../etc/passwd"):
        assert expected in strs

    dates = generate_boundary_values(date)
    for expected_d in (date(1970, 1, 1), date(2025, 1, 1), date(2025, 6, 15), date.min, date.max):
        assert expected_d in dates

    dts = generate_boundary_values(datetime)
    assert any(dt.tzinfo is not None for dt in dts)
    assert any(dt.tzinfo is None for dt in dts)

    tds = generate_boundary_values(timedelta)
    for expected_td in (
        timedelta(0),
        timedelta(seconds=1),
        timedelta(days=1),
        timedelta(microseconds=1),
        timedelta(days=-1),
    ):
        assert expected_td in tds

    assert generate_boundary_values(_SampleColor) == list(_SampleColor)

    opt_ints = generate_boundary_values(int | None)
    assert None in opt_ints and 0 in opt_ints

    lists = generate_boundary_values(list[int])
    assert [] in lists
    assert any(len(xs) == 1 for xs in lists)
    assert any(len(xs) == 2 and xs[0] == xs[1] for xs in lists)
    assert any(len(xs) >= 2 and xs[0] != xs[1] for xs in lists)

    sets = generate_boundary_values(set[int])
    assert set() in sets and any(len(s) >= 2 for s in sets)

    fsets = generate_boundary_values(frozenset[int])
    assert frozenset() in fsets and any(len(s) >= 2 for s in fsets)

    dicts = generate_boundary_values(dict[str, int])
    assert {} in dicts and any(len(d) >= 1 for d in dicts)

    orders = generate_boundary_values(_SampleOrder)
    assert orders and all(isinstance(o, _SampleOrder) for o in orders)


def test_cli_missing_module_exits_2(capsys: pytest.CaptureFixture[str], tmp_path: Path) -> None:
    missing = tmp_path / "does_not_exist.py"
    code = main([str(missing), "--json"])
    assert code == 2
    payload = json.loads(capsys.readouterr().out)
    assert payload["errors"]
    assert payload["total_divergences"] == 0


# ---------------------------------------------------------------------------
# End-to-end tests against real Dafny 4.11 (`dafny translate py`)
# ---------------------------------------------------------------------------


def _write_mini_project(tmp_path: Path, rel_path: str, source: str) -> Path:
    (tmp_path / "leesh.toml").write_text('[workspace]\nkind = "library"\nlayout = "flat"\n')
    target = tmp_path / rel_path
    target.parent.mkdir(parents=True, exist_ok=True)
    # Create __init__.py along package chain under src/
    src_root = tmp_path / "src"
    if src_root in target.parents:
        cur = target.parent
        while cur != src_root:
            init_file = cur / "__init__.py"
            if not init_file.exists():
                init_file.write_text("")
            cur = cur.parent
    target.write_text(source, encoding="utf-8")
    return target


def test_e2e_clean_agreement_dataclasses_enums_collections_and_dates(tmp_path: Path) -> None:
    dafny = _find_dafny()
    if dafny is None:
        pytest.skip("dafny not installed in test environment")

    mod_path = _write_mini_project(
        tmp_path,
        "src/demo_clean/pricing.py",
        """\
from dataclasses import dataclass
from datetime import date
from enum import StrEnum


class Tier(StrEnum):
    FREE = "free"
    PRO = "pro"
    ENTERPRISE = "enterprise"


@dataclass(frozen=True)
class Account:
    name: str
    tier: Tier
    credits: int
    promo: str | None = None


# @ verify
# @ requires limit > 0
# @ ensures 0 <= result <= limit
def clamp_credits(value: int, limit: int) -> int:
    if value < 0:
        return 0
    if value > limit:
        return limit
    return value


# @ verify
def score_account(account: Account) -> int:
    base = 100 if account.tier == Tier.ENTERPRISE else (50 if account.tier == Tier.PRO else 10)
    bonus = 25 if account.promo is not None and account.promo != "" else 0
    return base + bonus + (account.credits if account.credits > 0 else 0)


# @ verify
def sum_positive(values: list[int]) -> int:
    total = 0
    for v in values:
        if v > 0:
            total = total + v
    return total


# @ verify
def count_matching_keys(items: dict[str, int], allowed: set[str]) -> int:
    count = 0
    for k in items:
        if k in allowed:
            count = count + 1
    return count


# @ verify
def is_expired(valid_until: date | None, today: date) -> bool:
    if valid_until is None:
        return False
    return valid_until < today
""",
    )

    report = diff_module(mod_path, root=tmp_path, dafny_bin=dafny, samples=40, seed=42)
    assert not report.errors, report.format_human()
    assert report.total_divergences == 0, report.format_human()
    by_name = {fn.name: fn for fn in report.functions}
    assert set(by_name) == {
        "clamp_credits",
        "score_account",
        "sum_positive",
        "count_matching_keys",
        "is_expired",
    }
    for fn in report.functions:
        assert fn.status == "passed", f"{fn.name}: {fn}"
        assert fn.tested_inputs >= 20
    # Verify `#@ requires limit > 0` filtered out non-positive limits
    assert by_name["clamp_credits"].precondition_filtered > 0


def test_e2e_modeled_exceptions_result_ok_and_err(tmp_path: Path) -> None:
    dafny = _find_dafny()
    if dafny is None:
        pytest.skip("dafny not installed in test environment")

    mod_path = _write_mini_project(
        tmp_path,
        "src/demo_exc/validator.py",
        """\
class ValidationError(Exception):
    pass


# @ verify
# @ ensures amount > 0 => result.Ok?
# @ ensures amount <= 0 => result.Err?
def require_positive(amount: int) -> int:
    if amount <= 0:
        raise ValidationError("amount must be positive")
    return amount
""",
    )

    report = diff_module(mod_path, root=tmp_path, dafny_bin=dafny, samples=40, seed=7)
    assert not report.errors, report.format_human()
    assert report.total_divergences == 0, report.format_human()
    assert len(report.functions) == 1
    assert report.functions[0].status == "passed"
    assert report.functions[0].tested_inputs == 40


def test_e2e_detects_value_mismatch_and_minimizes_witness(tmp_path: Path) -> None:
    dafny = _find_dafny()
    if dafny is None:
        pytest.skip("dafny not installed in test environment")

    mod_path = _write_mini_project(
        tmp_path,
        "src/demo_mismatch/calc.py",
        """\
def bump(x: int) -> int:
    if x >= 10:
        return x + 2
    return x + 1
""",
    )
    # Pre-generated Dafny model intentionally disagrees with Python for x >= 10
    dfy_gen = tmp_path / "calc.dfy.gen"
    dfy_gen.write_text(
        """\
module DemoMismatch_Calc {
  function bump(x: int): int {
    x + 1
  }
}
""",
        encoding="utf-8",
    )

    report = diff_module(
        mod_path,
        root=tmp_path,
        dafny_bin=dafny,
        dfy_gen_path=dfy_gen,
        samples=40,
        seed=42,
    )
    assert not report.errors, report.format_human()
    assert report.total_divergences == 1
    fn = report.functions[0]
    assert fn.status == "diverged"
    div = fn.divergences[0]
    assert div.kind == "VALUE_MISMATCH"
    # Witness should shrink down from e.g. 100 or 2**53+3 toward 10
    assert int(div.inputs_repr["x"]) >= 10
    assert int(div.inputs_repr["x"]) <= 12


def test_e2e_detects_unicode_lower_divergence_from_real_verify_gen(tmp_path: Path) -> None:
    dafny = _find_dafny()
    if dafny is None:
        pytest.skip("dafny not installed in test environment")

    mod_path = _write_mini_project(
        tmp_path,
        "src/demo_unicode/norm.py",
        """\
# @ verify
def normalize_ascii(text: str) -> str:
    return text.lower()
""",
    )

    report = diff_module(mod_path, root=tmp_path, dafny_bin=dafny, samples=30, seed=42)
    assert not report.errors, report.format_human()
    assert report.total_divergences == 1, report.format_human()
    div = report.functions[0].divergences[0]
    assert div.kind == "VALUE_MISMATCH"
    # Adversarial Unicode seed "É" exposes Dafny's ASCII-only Lower vs Python str.lower()
    assert div.inputs_repr["text"] == "'É'"


def test_e2e_detects_unmodeled_exception_and_minimizes(tmp_path: Path) -> None:
    dafny = _find_dafny()
    if dafny is None:
        pytest.skip("dafny not installed in test environment")

    mod_path = _write_mini_project(
        tmp_path,
        "src/demo_unmodeled/boom.py",
        """\
def risky(x: int) -> int:
    if x > 5:
        raise ValueError("too large")
    return x
""",
    )
    dfy_gen = tmp_path / "boom.dfy.gen"
    dfy_gen.write_text(
        """\
module DemoUnmodeled_Boom {
  function risky(x: int): int {
    x
  }
}
""",
        encoding="utf-8",
    )

    report = diff_module(
        mod_path,
        root=tmp_path,
        dafny_bin=dafny,
        dfy_gen_path=dfy_gen,
        samples=40,
        seed=42,
    )
    assert not report.errors, report.format_human()
    assert report.total_divergences == 1
    div = report.functions[0].divergences[0]
    assert div.kind == "UNMODELED_EXCEPTION"
    assert "ValueError" in div.python_outcome
    assert int(div.inputs_repr["x"]) >= 6


def test_e2e_detects_non_finite_float_unmodeled_exception(tmp_path: Path) -> None:
    dafny = _find_dafny()
    if dafny is None:
        pytest.skip("dafny not installed in test environment")

    mod_path = _write_mini_project(
        tmp_path,
        "src/demo_nan/truncate.py",
        """\
# @ verify
def truncate_float(x: float) -> int:
    return int(x)
""",
    )

    report = diff_module(mod_path, root=tmp_path, dafny_bin=dafny, samples=30, seed=42)
    assert not report.errors, report.format_human()
    assert report.total_divergences >= 1
    kinds = {d.kind for d in report.functions[0].divergences}
    assert "UNMODELED_EXCEPTION" in kinds


def test_e2e_detects_model_exception(tmp_path: Path) -> None:
    dafny = _find_dafny()
    if dafny is None:
        pytest.skip("dafny not installed in test environment")

    mod_path = _write_mini_project(
        tmp_path,
        "src/demo_model_exc/safe_div.py",
        """\
def safe_div(a: int, b: int) -> int:
    if b <= 0:
        return 0
    return a // b
""",
    )
    # Dafny model forgets the b == 0 guard and divides directly, raising ZeroDivisionError
    dfy_gen = tmp_path / "safe_div.dfy.gen"
    dfy_gen.write_text(
        """\
module DemoModelExc_SafeDiv {
  function safe_div(a: int, b: int): int {
    if b < 0 then 0 else a / b
  }
}
""",
        encoding="utf-8",
    )

    report = diff_module(
        mod_path,
        root=tmp_path,
        dafny_bin=dafny,
        dfy_gen_path=dfy_gen,
        samples=40,
        seed=42,
    )
    assert not report.errors, report.format_human()
    assert report.total_divergences == 1
    div = report.functions[0].divergences[0]
    assert div.kind == "MODEL_EXCEPTION"
    assert div.inputs_repr["b"] == "0"


def test_e2e_handles_user_axiom_stubs_cleanly(tmp_path: Path) -> None:
    dafny = _find_dafny()
    if dafny is None:
        pytest.skip("dafny not installed in test environment")

    mod_path = _write_mini_project(
        tmp_path,
        "src/demo_axiom/check.py",
        """\
# @ assume_pure
# @ ensures result >= 0
def _external_weight(x: int) -> int:
    return x if x >= 0 else -x


# @ verify
# @ ensures result >= 0
def weighted_score(x: int) -> int:
    return _external_weight(x) + 1
""",
    )

    report = diff_module(mod_path, root=tmp_path, dafny_bin=dafny, samples=30, seed=42)
    assert not report.errors, report.format_human()
    assert report.total_divergences == 0, report.format_human()
    assert "py_external_weight" in report.axiom_functions
    by_name = {fn.name: fn for fn in report.functions}
    assert by_name["py_external_weight"].status == "skipped_axiom"
    assert by_name["weighted_score"].status == "passed"
    assert by_name["weighted_score"].tested_inputs == 30


def test_e2e_cli_human_and_json_exit_codes(
    tmp_path: Path, capsys: pytest.CaptureFixture[str]
) -> None:
    dafny = _find_dafny()
    if dafny is None:
        pytest.skip("dafny not installed in test environment")

    clean_mod = _write_mini_project(
        tmp_path,
        "src/demo_cli/clean.py",
        """\
# @ verify
def double(x: int) -> int:
    return x + x
""",
    )
    rc_ok = main([str(clean_mod), "--root", str(tmp_path), "--dafny", dafny, "--samples", "20"])
    out_ok = capsys.readouterr().out
    assert rc_ok == 0
    assert "[PASSED] double" in out_ok
    assert "0 divergence(s)" in out_ok

    rc_json = main(
        [str(clean_mod), "--root", str(tmp_path), "--dafny", dafny, "--samples", "20", "--json"]
    )
    payload_ok = json.loads(capsys.readouterr().out)
    assert rc_json == 0
    assert payload_ok["total_divergences"] == 0
    assert payload_ok["functions"][0]["name"] == "double"

    bad_dfy = tmp_path / "bad.dfy.gen"
    bad_dfy.write_text("module DemoCli_Clean {\n  function double(x: int): int { x + 1 }\n}\n")
    rc_fail = main(
        [
            str(clean_mod),
            "--root",
            str(tmp_path),
            "--dafny",
            dafny,
            "--dfy-gen",
            str(bad_dfy),
            "--samples",
            "20",
            "--json",
        ]
    )
    payload_fail = json.loads(capsys.readouterr().out)
    assert rc_fail == 1
    assert payload_fail["total_divergences"] == 1
    assert payload_fail["functions"][0]["divergences"][0]["kind"] == "VALUE_MISMATCH"


def test_same_module_name_in_distinct_projects(tmp_path: Path) -> None:
    dafny = _find_dafny()
    if dafny is None:
        pytest.skip("dafny not installed in test environment")

    for offset in (1, 2):
        root = tmp_path / str(offset)
        root.mkdir()
        target = root / "diff_probe.py"
        target.write_text(f"def bump(x: int) -> int:\n    return x + {offset}\n")
        model = root / "probe.dfy.gen"
        model.write_text(f"module Probe {{\n  function bump(x: int): int {{ x + {offset} }}\n}}\n")
        report = diff_module(target, root=root, dafny_bin=dafny, dfy_gen_path=model, samples=3)
        assert not report.errors, report.format_human()
        assert [f.status for f in report.functions] == ["passed"], report.format_human()


def test_package_imports_shadow_then_restore_caller(tmp_path: Path) -> None:
    def write_package(root: Path, number: int) -> Path:
        src = root / "src"
        pkg = src / "diff_package"
        pkg.mkdir(parents=True)
        (pkg / "__init__.py").write_text("from .helper import value\n")
        (pkg / "helper.py").write_text(f"value = {number}\n")
        (src / "diff_sibling.py").write_text(f"value = {number + 1}\n")
        target = pkg / "probe.py"
        target.write_text(
            "from . import value\n"
            "def compute():\n"
            "    import diff_sibling\n"
            "    return value + diff_sibling.value\n"
        )
        return target

    left, right = tmp_path / "left", tmp_path / "right"
    with _load_python_module(write_package(left, 1), left) as caller:
        assert caller.compute() == 3
        path = sys.path.copy()
        saved = {
            key: sys.modules[key]
            for key in ("diff_package", "diff_package.helper", "diff_package.probe", "diff_sibling")
        }
        with _load_python_module(write_package(right, 7), right) as probe:
            assert probe.compute() == 15
            assert sys.modules["diff_package"].probe is probe
        assert sys.path == path
        assert caller.compute() == 3
        for key, module in saved.items():
            assert sys.modules[key] is module


@pytest.mark.parametrize("nested", [False, True])
def test_failed_project_import_restores_state(tmp_path: Path, nested: bool) -> None:
    base = tmp_path / "loose" if nested else tmp_path
    base.mkdir(exist_ok=True)
    target = base / "diff_broken.py"
    target.write_text("import diff_partial\nraise RuntimeError('broken')\n")
    (base / "diff_partial.py").write_text("value = 1\n")
    path = sys.path.copy()
    with pytest.raises(RuntimeError, match="broken"), _load_python_module(target, tmp_path):
        pytest.fail("import succeeded")
    assert sys.path == path
    assert "diff_partial" not in sys.modules
    assert "diff_broken" not in sys.modules
    assert f"_leesh_diff_target_{abs(hash(str(target.resolve())))}" not in sys.modules
