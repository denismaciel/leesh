from __future__ import annotations

import asyncio
import importlib.util
import os
import subprocess
import sys
import threading
import types
from datetime import UTC, datetime, timedelta
from decimal import Decimal
from pathlib import Path

import pytest

from leesh import pytest_verify as pv
from leesh.pytest_verify import (
    CallableContracts,
    ContractClause,
    ContractViolationError,
    RuntimeStats,
    extract_module_contracts,
    translate_contract_to_python,
    wrap_callable_contracts,
    wrap_module_contracts,
)


def _load_temp_module(tmp_path: Path, name: str, source: str) -> types.ModuleType:
    path = tmp_path / f"{name}.py"
    path.write_text(source, encoding="utf-8")
    spec = importlib.util.spec_from_file_location(name, path)
    assert spec is not None and spec.loader is not None
    module = importlib.util.module_from_spec(spec)
    sys.modules[name] = module
    try:
        spec.loader.exec_module(module)
    except Exception:
        sys.modules.pop(name, None)
        raise
    return module


def test_import_has_zero_pytest_dependency() -> None:
    script = (
        "import sys\n"
        "sys.modules['pytest'] = None\n"
        "import leesh.pytest_verify as pv\n"
        "assert pv.translate_contract_to_python('x > 0 => result >= 0') is not None\n"
    )
    proc = subprocess.run(
        [sys.executable, "-c", script],
        capture_output=True,
        text=True,
        check=False,
    )
    assert proc.returncode == 0, proc.stdout + proc.stderr


def test_extract_module_contracts_placements_continuations_and_filtering() -> None:
    source = """\
# @dataclass
# @pytest.mark.skip
# @ spec predicate Positive(x: int) {
# @   x > 0
# @ }

# @ // header comment
# @ verify
# @ requires x > 0
# @   and y > 0
# @ ensures result >= x
def add_pos(x: int, y: int) -> int:
    return x + y


def unverified_helper(x: int) -> int:
    # @ ensures result == x
    return x


class Bucket:
    # @ verify
    # @ requires cap > 0
    @classmethod
    def create(cls, cap: int) -> "Bucket":
        return cls()

    @property
    # @ verify
    # @ ensures result >= 0
    def available(self) -> int:
        return 0

    def refill(self, delta: int) -> int:
        \"\"\"Top-of-body directives after docstring.\"\"\"
        #@ verify
        #@ requires delta >= 0
        #@ ensures result >= delta
        return delta
"""
    contracts = extract_module_contracts(source, "sample.py")
    assert set(contracts.keys()) == {
        "add_pos",
        "Bucket.create",
        "Bucket.available",
        "Bucket.refill",
    }
    assert "unverified_helper" not in contracts

    add_pos = contracts["add_pos"]
    assert add_pos.verify is True
    assert len(add_pos.requires) == 1
    assert add_pos.requires[0].raw == "x > 0\n  and y > 0"
    assert add_pos.requires[0].python_expr == "x > 0 and y > 0"
    assert add_pos.ensures[0].raw == "result >= x"

    refill = contracts["Bucket.refill"]
    assert refill.verify is True
    assert refill.requires[0].raw == "delta >= 0"
    assert refill.ensures[0].raw == "result >= delta"


def test_extract_module_contracts_without_verify_markers_selects_top_level() -> None:
    source = """\
#@ requires x >= 0
#@ ensures result >= 0
def identity(x: int) -> int:
    return x

class Box:
    #@ ensures result >= 0
    def size(self) -> int:
        return 0
"""
    contracts = extract_module_contracts(source, "no_verify.py")
    assert set(contracts.keys()) == {"identity"}


@pytest.mark.parametrize(
    ("clause", "expected"),
    [
        ("this.x > 0 && y > 0", "self.x > 0 and y > 0"),
        ("a || b", "a or b"),
        ("x !in xs", "x not in xs"),
        ("!flag && !index", "not flag and not index"),
        ("flag == true && other == false", "flag == True and other == False"),
        ("a <==> b", "_leesh_iff(a, b)"),
        ("a <=> b", "_leesh_iff(a, b)"),
        ("a and b => c or d", "((not (a and b)) or (c or d))"),
        ("a ==> b ==> c", "((not (a)) or (((not (b)) or (c))))"),
        ("implies(x == 0, result == 0)", "((not (x == 0)) or (result == 0))"),
        ("|xs| == |self.items|", "len(xs) == len(self.items)"),
        ("|xs| > 0 || |ys| > 0", "len(xs) > 0 or len(ys) > 0"),
        ("x.None?", "((x) is None)"),
        ("x.Some?", "((x) is not None)"),
        ("result.Ok?", "_leesh_is_ok(result)"),
        ("result.Err?", "_leesh_is_err(result)"),
        ("result.Permit?", "_leesh_is_variant(result, 'Permit', _leesh_globals)"),
        ("result.CloseRejection?", "_leesh_is_variant(result, 'CloseRejection', _leesh_globals)"),
        ("x.value", "_leesh_opt_value(x)"),
        ("current.value(r.field)", "current.value(r.field)"),
        ("maybe.value.value(k)", "_leesh_opt_value(maybe).value(k)"),
        ("m.Keys", "_leesh_keys(m)"),
        ("|m.Keys| == 2", "len(_leesh_keys(m)) == 2"),
        ("forall k :: k in m.Keys ==> m[k] > 0", "all((m[k] > 0) for k in (_leesh_keys(m)))"),
        ("result.0 == 1 && result.1 == 2", "(result)[0] == 1 and (result)[1] == 2"),
        ("result.0.1 == 0.5", "((result)[0])[1] == 0.5"),
        ("(x as real) + 0.5", "_leesh_as_real(x) + 0.5"),
        ("(x as int) == 3", "int(x) == 3"),
        (
            "forall i :: 0 <= i < |xs| ==> xs[i] >= 0",
            "all((xs[i] >= 0) for i in range(0, len(xs)))",
        ),
        (
            "forall i: int :: 0 <= i <= n => xs[i] > 0",
            "all((xs[i] > 0) for i in range(0, (n) + 1))",
        ),
        (
            "exists i :: 0 <= i < |xs| && xs[i] == target",
            "any((xs[i] == target) for i in range(0, len(xs)))",
        ),
        (
            "forall x :: x in items ==> x > 0",
            "all((x > 0) for x in (items))",
        ),
        (
            "exists x :: x in items && x == 5",
            "any((x == 5) for x in (items))",
        ),
        ("x is not None => x.foo > 0", "((not (x is not None)) or (x.foo > 0))"),
        ("x is None => result == 0", "((not (x is None)) or (result == 0))"),
    ],
)
def test_translate_contract_to_python_supported_forms(clause: str, expected: str) -> None:
    assert translate_contract_to_python(clause) == expected


@pytest.mark.parametrize(
    "clause",
    [
        "match result { case Ok(v) => v > 0 case Err(_) => true }",
        "var y := x + 1; y > x",
        "seq(n, i => i * 2) == result",
        "map[k := v] == result",
        "set x | x in xs && x > 0 == result",
        "x > 0 by { assert x >= 1; }",
        "fresh(result)",
        "forall x :: x > 0",
        "forall i, j :: 0 <= i < j < n ==> xs[i] <= xs[j]",
    ],
)
def test_translate_contract_to_python_dafny_only_returns_none(clause: str) -> None:
    assert translate_contract_to_python(clause) is None


def test_implication_short_circuits_on_none(tmp_path: Path) -> None:
    source = """\
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class Payload:
    foo: int

# @ verify
# @ ensures payload is not None => payload.foo >= 0 and result == payload.foo
# @ ensures payload.Some? => payload.value.foo == result
# @ ensures payload.None? => result == 0
def extract_foo(payload: Payload | None) -> int:
    if payload is None:
        return 0
    return payload.foo
"""
    mod = _load_temp_module(tmp_path, "mod_short_circuit", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 1
        assert mod.extract_foo(None) == 0
        assert mod.extract_foo(mod.Payload(foo=7)) == 7
        assert stats.calls_checked == 2
        assert stats.ensures_checked == 6
        assert stats.violations == 0
    finally:
        sys.modules.pop("mod_short_circuit", None)


def test_wrap_module_catches_requires_and_ensures_violations(tmp_path: Path) -> None:
    source = """\
called = []

# @ verify
# @ requires x > 0
# @ ensures result >= x
def good_double(x: int) -> int:
    called.append(x)
    return x * 2

# @ verify
# @ requires x >= 0
# @ ensures result >= x
def buggy_halve(x: int) -> int:
    return x // 2
"""
    mod = _load_temp_module(tmp_path, "mod_violations", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 2
        # Wrapping a second time is idempotent.
        assert wrap_module_contracts(mod, stats=stats) == 0
        assert stats.functions_wrapped == 2

        assert mod.good_double(5) == 10
        assert mod.called == [5]

        with pytest.raises(ContractViolationError) as req_exc:
            mod.good_double(-3)
        assert req_exc.value.kind == "requires"
        assert req_exc.value.callable_name == "good_double"
        assert req_exc.value.clause == "x > 0"
        assert "x=-3" in req_exc.value.details
        # Function body must NOT run when requires fails.
        assert mod.called == [5]

        with pytest.raises(ContractViolationError) as ens_exc:
            mod.buggy_halve(10)
        assert ens_exc.value.kind == "ensures"
        assert ens_exc.value.callable_name == "buggy_halve"
        assert ens_exc.value.clause == "result >= x"
        assert "result=5" in ens_exc.value.details
        assert stats.violations == 2
    finally:
        sys.modules.pop("mod_violations", None)


def test_result_ok_err_exception_contract(tmp_path: Path) -> None:
    source = """\
# @ verify
# @ ensures x <= 0 => result.Err?
# @ ensures x > 0 => result.Ok? and result.value == x * 2
def checked_double(x: int) -> int:
    if x <= 0:
        raise ValueError("x must be positive")
    return x * 2

# @ verify
# @ ensures x <= 0 => result.Err?
# @ ensures x > 0 => result.Ok? and result.value == x * 2
def forgot_to_raise(x: int) -> int:
    return x * 2
"""
    mod = _load_temp_module(tmp_path, "mod_result_box", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 2

        assert mod.checked_double(4) == 8

        with pytest.raises(ValueError, match="positive"):
            mod.checked_double(0)
        assert stats.violations == 0

        # Buggy function fails to raise ValueError on x <= 0 -> caught as ensures violation!
        with pytest.raises(ContractViolationError) as exc_info:
            mod.forgot_to_raise(0)
        assert exc_info.value.kind == "ensures"
        assert "result.Err?" in exc_info.value.clause
        assert stats.violations == 1
    finally:
        sys.modules.pop("mod_result_box", None)


def test_frozen_slotted_dataclass_methods_classmethod_staticmethod_property(tmp_path: Path) -> None:
    source = """\
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class Bucket:
    tokens: int
    capacity: int

    # @ verify
    # @ requires cap > 0
    # @ ensures result.capacity == cap and result.tokens == cap
    @classmethod
    def full(cls, cap: int) -> "Bucket":
        return cls(tokens=cap, capacity=cap)

    # @ verify
    # @ requires a >= 0 and b >= 0
    # @ ensures result == a + b
    @staticmethod
    def combine(a: int, b: int) -> int:
        return a + b

    # @ verify
    # @ ensures 0 <= result <= self.capacity
    @property
    def available(self) -> int:
        return self.tokens

    # @ verify
    # @ requires delta >= 0
    # @ ensures result.tokens <= this.capacity
    # @ ensures result.tokens >= this.tokens
    def refill(self, delta: int) -> "Bucket":
        return Bucket(tokens=min(self.capacity, self.tokens + delta), capacity=self.capacity)
"""
    mod = _load_temp_module(tmp_path, "mod_dataclass", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 4

        b = mod.Bucket.full(10)
        assert b.available == 10
        assert mod.Bucket.combine(2, 3) == 5

        b2 = mod.Bucket(tokens=4, capacity=10).refill(5)
        assert b2.tokens == 9
        assert b2.available == 9

        # Invalid classmethod call triggers requires
        with pytest.raises(ContractViolationError) as cm_exc:
            mod.Bucket.full(0)
        assert cm_exc.value.callable_name == "Bucket.full"

        # Invalid method call triggers requires
        with pytest.raises(ContractViolationError) as m_exc:
            b.refill(-1)
        assert m_exc.value.callable_name == "Bucket.refill"

        # Invalid property state triggers ensures
        bad_bucket = mod.Bucket(tokens=99, capacity=10)
        with pytest.raises(ContractViolationError) as p_exc:
            _ = bad_bucket.available
        assert p_exc.value.callable_name == "Bucket.available"
    finally:
        sys.modules.pop("mod_dataclass", None)


def test_ghost_predicates_and_dafny_only_clauses_skipped_gracefully(tmp_path: Path) -> None:
    source = """\
# @ verify
# @ requires ValidInput(x)
# @ requires x >= 0
# @ ensures match x { case 0 => result == 0 case _ => result > 0 }
# @ ensures ValidOutput(result)
# @ ensures result == x * 2
def scale(x: int) -> int:
    return x * 2
"""
    mod = _load_temp_module(tmp_path, "mod_ghost", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 1

        assert mod.scale(3) == 6
        assert stats.requires_checked == 1
        assert stats.ensures_checked == 1
        # ValidInput (NameError), match (untranslatable), ValidOutput (NameError)
        assert stats.static_only_skipped == 3
        assert stats.violations == 0

        # Sibling runtime clause `x >= 0` is still enforced!
        with pytest.raises(ContractViolationError) as exc_info:
            mod.scale(-1)
        assert exc_info.value.kind == "requires"
        assert exc_info.value.clause == "x >= 0"
    finally:
        sys.modules.pop("mod_ghost", None)


def test_variants_enum_value_unboxed_option_tuple_and_quantifiers(tmp_path: Path) -> None:
    source = """\
from dataclasses import dataclass
from enum import Enum

class Color(Enum):
    RED = "red"
    BLUE = "blue"

@dataclass(frozen=True, slots=True)
class Permit:
    remaining: int

@dataclass(frozen=True, slots=True)
class Deferred:
    wait_ms: int

# @ verify
# @ ensures tokens > 0 => result.Permit? and result.remaining == tokens - 1
# @ ensures tokens <= 0 => result.Deferred? and result.wait_ms > 0
def check_rate(tokens: int) -> Permit | Deferred:
    if tokens > 0:
        return Permit(remaining=tokens - 1)
    return Deferred(wait_ms=100)

# @ verify
# @ ensures result == color.value
def color_label(color: Color) -> str:
    return color.value

# @ verify
# @ ensures maybe is not None => result == maybe.value + 1
# @ ensures maybe is None => result == 0
def inc_optional(maybe: int | None) -> int:
    return 0 if maybe is None else maybe + 1

# @ verify
# @ requires |xs| > 0
# @ ensures result.0 <= result.1
# @ ensures forall i :: 0 <= i < |xs| ==> result.0 <= xs[i] <= result.1
# @ ensures exists x :: x in xs && x == result.0
def min_max(xs: list[int]) -> tuple[int, int]:
    return (min(xs), max(xs))
"""
    mod = _load_temp_module(tmp_path, "mod_rich", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 4

        assert isinstance(mod.check_rate(3), mod.Permit)
        assert isinstance(mod.check_rate(0), mod.Deferred)
        assert mod.color_label(mod.Color.RED) == "red"
        assert mod.inc_optional(None) == 0
        assert mod.inc_optional(41) == 42
        assert mod.min_max([5, 1, 9, 3]) == (1, 9)
        assert stats.violations == 0
    finally:
        sys.modules.pop("mod_rich", None)


def test_decimal_and_float_numeric_contracts(tmp_path: Path) -> None:
    source = """\
from dataclasses import dataclass
from decimal import Decimal

# @ verify
# @ requires count >= 0
# @ ensures result == price * (count as real)
# @ ensures result >= 0.0
def decimal_total(price: Decimal, count: int) -> Decimal:
    return price * count

# @ verify
# @ ensures result == amount + 0.3
def add_decimal_literal(amount: Decimal) -> Decimal:
    return amount + Decimal("0.3")

# @ verify
# @ requires count >= 0
# @ ensures result == rate * (count as real)
def float_total(rate: float, count: int) -> float:
    return rate * float(count)

@dataclass(frozen=True, slots=True)
class Ledger:
    balance: Decimal

    # @ verify
    # @ ensures result == (self.balance + 0.5 > 0)
    def positive_after_bonus(self) -> bool:
        return self.balance + Decimal("0.5") > Decimal("0")
"""
    mod = _load_temp_module(tmp_path, "mod_numeric", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 4

        assert mod.decimal_total(Decimal("10.50"), 3) == Decimal("31.50")
        assert mod.add_decimal_literal(Decimal("0.1")) == Decimal("0.4")
        assert mod.float_total(2.5, 4) == 10.0
        assert mod.Ledger(Decimal("0.0")).positive_after_bonus() is True
        assert stats.violations == 0
    finally:
        sys.modules.pop("mod_numeric", None)


def test_async_function_contracts(tmp_path: Path) -> None:
    source = """\
# @ verify
# @ requires x > 0
# @ ensures result == x + 1
async def async_inc(x: int) -> int:
    return x + 1
"""
    mod = _load_temp_module(tmp_path, "mod_async", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 1
        assert asyncio.run(mod.async_inc(4)) == 5
        with pytest.raises(ContractViolationError) as exc_info:
            asyncio.run(mod.async_inc(0))
        assert exc_info.value.kind == "requires"
    finally:
        sys.modules.pop("mod_async", None)


def _run_pytest_subprocess(cwd: Path, *args: str) -> subprocess.CompletedProcess[str]:
    env = dict(os.environ)
    existing_pythonpath = env.get("PYTHONPATH", "")
    env["PYTHONPATH"] = (
        f"{cwd}{os.pathsep}{existing_pythonpath}" if existing_pythonpath else str(cwd)
    )
    return subprocess.run(
        [sys.executable, "-m", "pytest", *args],
        cwd=cwd,
        env=env,
        capture_output=True,
        text=True,
        check=False,
    )


def test_pytest_plugin_e2e_opt_in_summary_and_marker(tmp_path: Path) -> None:
    (tmp_path / "app_core.py").write_text(
        """\
# @ verify
# @ requires x > 0
# @ ensures GhostPredicate(result)
# @ ensures result == x * 2
def double_pos(x: int) -> int:
    if x <= 0:
        raise ValueError("must be positive")
    return x * 2


# @ verify
# @ requires x > 0
# @ ensures x <= 0 => result.Err?
# @ ensures x > 0 => result.Ok? and result.value == x
def strict_or_err(x: int) -> int:
    if x <= 0:
        raise ValueError("non-positive")
    return x
""",
        encoding="utf-8",
    )
    (tmp_path / "test_app.py").write_text(
        """\
import pytest
import app_core


def test_happy_path() -> None:
    assert app_core.double_pos(5) == 10


def test_check_wrapped_flag(request: pytest.FixtureRequest) -> None:
    enabled = bool(request.config.getoption("--leesh-verify"))
    assert ("_leesh_verify_wrapped" in app_core.double_pos.__dict__) is enabled


@pytest.mark.leesh_allow_requires_violation
def test_allowed_requires_violation() -> None:
    with pytest.raises(ValueError):
        app_core.double_pos(-1)


def test_err_ensures_default_vs_strict() -> None:
    with pytest.raises(ValueError):
        app_core.strict_or_err(0)
""",
        encoding="utf-8",
    )

    # 1. Without --leesh-verify: zero wrapping, zero summary line.
    plain = _run_pytest_subprocess(tmp_path, "-q", "test_app.py")
    assert plain.returncode == 0, plain.stdout + plain.stderr
    assert "leesh runtime contracts:" not in plain.stdout

    # 2. With --leesh-verify: plugin wraps module, checks contracts, prints summary.
    verified = _run_pytest_subprocess(tmp_path, "--leesh-verify", "test_app.py")
    assert verified.returncode == 0, verified.stdout + verified.stderr
    assert "leesh runtime contracts:" in verified.stdout
    assert "call(s) checked across 2 function(s)" in verified.stdout
    assert "static-only clause(s) skipped" in verified.stdout
    assert "0 violation(s)" in verified.stdout

    # 3. With --leesh-verify-strict-requires: strict_or_err(0) fails requires!
    strict = _run_pytest_subprocess(
        tmp_path, "--leesh-verify", "--leesh-verify-strict-requires", "test_app.py"
    )
    assert strict.returncode == 1, strict.stdout + strict.stderr
    assert "ContractViolationError" in strict.stdout
    assert "1 violation(s)" in strict.stdout

    # 4. Unmarked test violating requires fails under --leesh-verify.
    (tmp_path / "test_bad_caller.py").write_text(
        """\
import pytest
import app_core


def test_unmarked_bad_caller() -> None:
    with pytest.raises(ValueError):
        app_core.double_pos(-5)
""",
        encoding="utf-8",
    )
    bad = _run_pytest_subprocess(tmp_path, "--leesh-verify", "test_bad_caller.py")
    assert bad.returncode == 1, bad.stdout + bad.stderr
    assert "ContractViolationError" in bad.stdout
    assert "leesh requires violation in double_pos" in bad.stdout
    assert "1 violation(s)" in bad.stdout


def test_pytest_plugin_verify_root_option(tmp_path: Path) -> None:
    pkg_a = tmp_path / "pkg_a"
    pkg_b = tmp_path / "pkg_b"
    pkg_a.mkdir()
    pkg_b.mkdir()
    (pkg_a / "mod_a.py").write_text(
        "# @ verify\n# @ requires x > 0\ndef fn_a(x: int) -> int:\n    return x\n",
        encoding="utf-8",
    )
    (pkg_b / "mod_b.py").write_text(
        "# @ verify\n# @ requires x > 0\ndef fn_b(x: int) -> int:\n    return x\n",
        encoding="utf-8",
    )
    (tmp_path / "test_roots.py").write_text(
        """\
from pkg_a import mod_a
from pkg_b import mod_b


def test_only_pkg_a_wrapped() -> None:
    assert "_leesh_verify_wrapped" in mod_a.fn_a.__dict__
    assert "_leesh_verify_wrapped" not in mod_b.fn_b.__dict__
    assert mod_a.fn_a(1) == 1
    assert mod_b.fn_b(-99) == -99
""",
        encoding="utf-8",
    )
    res = _run_pytest_subprocess(
        tmp_path,
        "--leesh-verify",
        f"--leesh-verify-root={pkg_a}",
        "test_roots.py",
    )
    assert res.returncode == 0, res.stdout + res.stderr
    assert "1 call(s) checked across 1 function(s)" in res.stdout


def test_pytest_plugin_wraps_already_imported_modules(tmp_path: Path) -> None:
    (tmp_path / "preloaded_mod.py").write_text(
        "# @ verify\n# @ ensures result >= 0\ndef broken() -> int:\n    return -1\n",
        encoding="utf-8",
    )
    (tmp_path / "conftest.py").write_text(
        "import preloaded_mod\n",
        encoding="utf-8",
    )
    (tmp_path / "test_preloaded.py").write_text(
        """\
import preloaded_mod


def test_preloaded_is_checked() -> None:
    preloaded_mod.broken()
""",
        encoding="utf-8",
    )
    res = _run_pytest_subprocess(tmp_path, "--leesh-verify", "test_preloaded.py")
    assert res.returncode == 1, res.stdout + res.stderr
    assert "leesh ensures violation in broken" in res.stdout
    assert "1 violation(s)" in res.stdout


def test_bridge_dict_and_mappingproxy_keys(tmp_path: Path) -> None:
    source = """\
from types import MappingProxyType

# @ verify
# @ requires "a" in mapping.Keys
# @ ensures |result.Keys| == |mapping.Keys|
# @ ensures result.Keys == mapping.Keys
# @ ensures forall k :: k in result.Keys ==> result[k] >= 0
def normalize_counts(mapping: MappingProxyType[str, int]) -> dict[str, int]:
    return {k: max(0, v) for k, v in mapping.items()}
"""
    mod = _load_temp_module(tmp_path, "mod_keys", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 1
        proxy = types.MappingProxyType({"a": -2, "b": 5})
        assert mod.normalize_counts(proxy) == {"a": 0, "b": 5}
        assert stats.violations == 0

        with pytest.raises(ContractViolationError) as exc_info:
            mod.normalize_counts(types.MappingProxyType({"b": 1}))
        assert exc_info.value.kind == "requires"
    finally:
        sys.modules.pop("mod_keys", None)


def test_bridge_property_call_and_kw_only_positional_binding(tmp_path: Path) -> None:
    source = """\
from dataclasses import dataclass

@dataclass(frozen=True, slots=True, kw_only=True)
class AutoscaleDecision:
    action: str
    target: int

@dataclass(frozen=True, slots=True)
class Question:
    answer: str | None
    tags: tuple[str, ...]

    @property
    def is_answered(self) -> bool:
        return self.answer is not None

    @property
    def tag_tuple(self) -> tuple[str, ...]:
        return self.tags

    # @ verify
    # @ ensures result == self.is_answered()
    # @ ensures |self.tag_tuple()| >= 0
    def check_answered(self) -> bool:
        return self.answer is not None

def has_reconcilable_quotes(*, a: int, b: int) -> bool:
    return a == b

def acquire(budgets: int, buckets: int, *, now: int) -> int:
    return budgets + buckets + now

# @ verify
# @ ensures result == AutoscaleDecision("scale_up", target)
# @ ensures has_reconcilable_quotes(target, result.target)
# @ ensures acquire(1, 2, target) == 3 + target
def plan_scale(target: int) -> AutoscaleDecision:
    return AutoscaleDecision(action="scale_up", target=target)
"""
    mod = _load_temp_module(tmp_path, "mod_call_bridge", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 2

        q = mod.Question(answer="yes", tags=("urgent",))
        assert q.check_answered() is True
        assert mod.plan_scale(4) == mod.AutoscaleDecision(action="scale_up", target=4)
        assert stats.violations == 0
    finally:
        sys.modules.pop("mod_call_bridge", None)


def test_bridge_zero_field_dataclass_nullary_constructor_equality(tmp_path: Path) -> None:
    source = """\
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class CleanupRawDraft:
    pass

@dataclass(frozen=True, slots=True)
class KeepDraft:
    reason: str

# @ verify
# @ ensures clean => result == CleanupRawDraft
# @ ensures not clean => result != CleanupRawDraft
def decide_draft(clean: bool) -> CleanupRawDraft | KeepDraft:
    if clean:
        return CleanupRawDraft()
    return KeepDraft(reason="active")
"""
    mod = _load_temp_module(tmp_path, "mod_nullary", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 1

        assert isinstance(mod.decide_draft(True), mod.CleanupRawDraft)
        assert isinstance(mod.decide_draft(False), mod.KeepDraft)
        assert stats.violations == 0
    finally:
        sys.modules.pop("mod_nullary", None)


def test_bridge_union_wrapper_field_unwrapping(tmp_path: Path) -> None:
    source = """\
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class ReturnSendOutcome:
    sent: bool

@dataclass(frozen=True, slots=True)
class DeferSend:
    delay: int

# @ verify
# @ ensures ok => result.ReturnSendOutcome? and result.return_send_outcome.sent
# @ ensures not ok => result.DeferSend? and result.defer_send.delay > 0
def send_step(ok: bool) -> ReturnSendOutcome | DeferSend:
    if ok:
        return ReturnSendOutcome(sent=True)
    return DeferSend(delay=30)
"""
    mod = _load_temp_module(tmp_path, "mod_union_unwrap", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 1

        assert isinstance(mod.send_step(True), mod.ReturnSendOutcome)
        assert isinstance(mod.send_step(False), mod.DeferSend)
        assert stats.violations == 0
    finally:
        sys.modules.pop("mod_union_unwrap", None)


def test_bridge_timedelta_and_datetime_int_comparisons_and_skip(tmp_path: Path) -> None:
    us_source = """\
from datetime import datetime, timedelta, timezone

# @ verify
# @ requires delta >= 0
# @ ensures result > 0
# @ ensures 0 <= delta <= result
def extend_window(delta: timedelta) -> timedelta:
    return delta + timedelta(seconds=5)

# @ verify
# @ ensures result == micros
def from_microseconds(micros: int) -> timedelta:
    return timedelta(microseconds=micros)

# @ verify
# @ ensures result == now - 86400
# @ ensures result < now
def yesterday(now: datetime) -> datetime:
    return now - timedelta(days=1)
"""
    sec_source = """\
from datetime import timedelta

# @ verify
# @ ensures result == seconds
def from_seconds(seconds: int) -> timedelta:
    return timedelta(seconds=seconds)
"""
    mod_us = _load_temp_module(tmp_path, "mod_datetime_bridge_us", us_source)
    mod_sec = _load_temp_module(tmp_path, "mod_datetime_bridge_sec", sec_source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod_us, stats=stats) == 3
        assert wrap_module_contracts(mod_sec, stats=stats) == 1

        assert mod_us.extend_window(timedelta(0)) == timedelta(seconds=5)
        with pytest.raises(ContractViolationError) as req_exc:
            mod_us.extend_window(timedelta(seconds=-1))
        assert req_exc.value.kind == "requires"

        assert mod_us.from_microseconds(0) == timedelta(0)
        assert mod_us.from_microseconds(250) == timedelta(microseconds=250)
        assert mod_sec.from_seconds(12) == timedelta(seconds=12)

        now = datetime(2026, 12, 8, 12, 0, tzinfo=UTC)
        assert mod_us.yesterday(now) == now - timedelta(days=1)
        # `result == now - 86400` skipped as eval-error (TypeError), while `result < now` still ran!
        assert stats.static_only_skipped == 0
        assert stats.eval_error_skipped == 1
        assert stats.violations == 1
    finally:
        sys.modules.pop("mod_datetime_bridge_us", None)
        sys.modules.pop("mod_datetime_bridge_sec", None)


def test_xdist_worker_and_empty_controller_terminal_summary() -> None:
    from leesh import pytest_verify as pv

    lines: list[str] = []

    class _FakeReporter:
        def write_sep(self, sep: str, title: str) -> None:
            lines.append(f"{sep} {title}")

        def write_line(self, text: str) -> None:
            lines.append(text)

    class _FakeConfig:
        def __init__(self, *, worker: bool = False, numprocesses: int | None = None) -> None:
            if worker:
                self.workerinput = {"workerid": "gw0"}
            self._numprocesses = numprocesses

        def getoption(self, name: str, default: object = None) -> object:
            if name == "--leesh-verify":
                return True
            if name == "numprocesses":
                return self._numprocesses
            return default

    old_stats = pv._SESSION.stats
    try:
        pv._SESSION.stats = RuntimeStats()
        # Worker suppresses summary output.
        pv.pytest_terminal_summary(_FakeReporter(), 0, _FakeConfig(worker=True))
        assert lines == []
        # xdist controller with 0 local calls suppresses misleading empty summary.
        pv.pytest_terminal_summary(_FakeReporter(), 0, _FakeConfig(numprocesses=4))
        assert lines == []
        # Non-xdist run still prints summary.
        pv.pytest_terminal_summary(_FakeReporter(), 0, _FakeConfig())
        assert len(lines) == 2
        assert "leesh runtime contracts:" in lines[1]
    finally:
        pv._SESSION.stats = old_stats


def test_dafny_empty_set_and_reserved_field_suffix() -> None:
    from dataclasses import dataclass

    import leesh.pytest_verify as pv

    @dataclass(frozen=True)
    class Outcome:
        result: str

    assert pv._leesh_eq(frozenset(), {}) is True
    assert pv._leesh_eq({}, frozenset()) is True
    assert pv._leesh_eq(frozenset({1}), {}) is False
    assert pv._leesh_getattr(Outcome(result="ok"), "result_") == "ok"


def test_bridge_value_method_call_not_clobbered_by_opt_value(tmp_path: Path) -> None:
    source = """\
from __future__ import annotations
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class FieldRequest:
    field: str

@dataclass(frozen=True, slots=True)
class ContactSnapshot:
    email: str
    phone: str

    def value(self, field: str) -> str:
        return self.email if field == "email" else self.phone

@dataclass(frozen=True, slots=True)
class Snap:
    data: dict[str, str]

    def value(self, k: str) -> str:
        return self.data[k]

@dataclass(frozen=True, slots=True)
class Box:
    value: int

    # @ verify
    # @ ensures result == self.value + 1
    def inc(self) -> int:
        return self.value + 1

# @ verify
# @ ensures result == current.value(r.field)
def read_contact_field(current: ContactSnapshot, r: FieldRequest) -> str:
    return current.value(r.field)

# @ verify
# @ ensures result == snap.value("x")
def h(snap: Snap) -> str:
    return snap.value("x")

# @ verify
# @ ensures snap is not None => result == snap.value.value("x")
# @ ensures snap is None => result == ""
def h_optional(snap: Snap | None) -> str:
    if snap is None:
        return ""
    return snap.value("x")

# @ verify
# @ ensures result == box.value
def unbox(box: Box) -> int:
    return box.value

# @ verify
# @ ensures box is not None => result == box.value.value
# @ ensures box is None => result == 0
def unbox_opt(box: Box | None) -> int:
    return 0 if box is None else box.value

# @ verify
# @ ensures result == snap.value("x")
def buggy_h(snap: Snap) -> str:
    return "wrong"
"""
    mod = _load_temp_module(tmp_path, "mod_value_method", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 7

        contact = mod.ContactSnapshot(email="a@example.com", phone="555")
        assert mod.read_contact_field(contact, mod.FieldRequest(field="email")) == "a@example.com"
        assert mod.read_contact_field(contact, mod.FieldRequest(field="phone")) == "555"

        snap = mod.Snap(data={"x": "ok"})
        assert mod.h(snap) == "ok"
        assert mod.h_optional(snap) == "ok"
        assert mod.h_optional(None) == ""

        box = mod.Box(value=41)
        assert box.inc() == 42
        assert mod.unbox(box) == 41
        assert mod.unbox_opt(box) == 41
        assert mod.unbox_opt(None) == 0
        assert stats.violations == 0

        with pytest.raises(ContractViolationError) as exc_info:
            mod.buggy_h(snap)
        assert exc_info.value.kind == "ensures"
        assert stats.violations == 1
    finally:
        sys.modules.pop("mod_value_method", None)


def test_bridge_option_strenum_and_enum_value_disambiguation(tmp_path: Path) -> None:
    source = """\
from __future__ import annotations
from dataclasses import dataclass
from enum import Enum, StrEnum

class MyStrEnum(StrEnum):
    A = "a"
    B = "b"

class MyEnum(Enum):
    A = "a"
    B = "b"

class ModelTriage(StrEnum):
    CLASSIFY = "classify"
    SKIP = "skip"

@dataclass(frozen=True, slots=True)
class StampTriage:
    stamp: str

TriageRequest = StampTriage | ModelTriage

@dataclass(frozen=True, slots=True)
class CarrierHolder:
    opt_enum: MyEnum | None
    req_enum: MyEnum
    opt_str_enum: MyStrEnum | None

# @ verify
# @ ensures classify => result is not None and result.value.ModelTriage?
# @ ensures not classify and stamp is not None => result is not None and result.value.StampTriage?
# @ ensures not classify and stamp is None => result is None
def reply_triage(classify: bool, stamp: str | None) -> TriageRequest | None:
    if classify:
        return ModelTriage.CLASSIFY
    if stamp is not None:
        return StampTriage(stamp=stamp)
    return None

# @ verify
# @ ensures result is not None => result.value.MyStrEnum?
# @ ensures result is not None => result.value == MyStrEnum.A
def f(present: bool) -> MyStrEnum | None:
    return MyStrEnum.A if present else None

# @ verify
# @ ensures result is not None => result.value.MyEnum?
# @ ensures result is not None => result.value == MyEnum.A
# @ ensures result is not None => result.value.value == "a"
def f_plain_enum(present: bool) -> MyEnum | None:
    return MyEnum.A if present else None

# @ verify
# @ ensures result == e.value
def g(e: MyStrEnum) -> str:
    return e.value

# @ verify
# @ ensures result == e.value
def g_plain_enum(e: MyEnum) -> str:
    return e.value

# @ verify
# @ ensures h.opt_enum is not None => h.opt_enum.value.MyEnum? and h.opt_enum.value == MyEnum.A
# @ ensures h.opt_enum is not None => h.opt_enum.value.value == "a"
# @ ensures h.opt_str_enum is not None => h.opt_str_enum.value.MyStrEnum?
# @ ensures result == h.req_enum.value
def read_holder(h: CarrierHolder) -> str:
    return h.req_enum.value

# @ verify
# @ ensures ok => result.Ok? and result.value is not None and result.value.value.ModelTriage?
# @ ensures not ok => result.Err?
def checked_triage(ok: bool) -> TriageRequest | None:
    if not ok:
        raise ValueError("fail")
    return ModelTriage.CLASSIFY

# @ verify
# @ ensures result is not None => result.value == MyStrEnum.A
def buggy_f() -> MyStrEnum | None:
    return MyStrEnum.B
"""
    mod = _load_temp_module(tmp_path, "mod_opt_enum", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 8

        assert mod.reply_triage(True, None) == mod.ModelTriage.CLASSIFY
        assert mod.reply_triage(False, "s1") == mod.StampTriage(stamp="s1")
        assert mod.reply_triage(False, None) is None

        assert mod.f(True) == mod.MyStrEnum.A
        assert mod.f(False) is None

        assert mod.f_plain_enum(True) == mod.MyEnum.A
        assert mod.f_plain_enum(False) is None

        assert mod.g(mod.MyStrEnum.A) == "a"
        assert mod.g(mod.MyStrEnum.B) == "b"
        assert mod.g_plain_enum(mod.MyEnum.A) == "a"

        holder = mod.CarrierHolder(
            opt_enum=mod.MyEnum.A,
            req_enum=mod.MyEnum.B,
            opt_str_enum=mod.MyStrEnum.A,
        )
        assert mod.read_holder(holder) == "b"

        assert mod.checked_triage(True) == mod.ModelTriage.CLASSIFY
        with pytest.raises(ValueError, match="fail"):
            mod.checked_triage(False)
        assert stats.violations == 0

        with pytest.raises(ContractViolationError) as exc_info:
            mod.buggy_f()
        assert exc_info.value.kind == "ensures"
        assert stats.violations == 1
    finally:
        sys.modules.pop("mod_opt_enum", None)


def test_bridge_seq_union_variant_discriminator_and_payload(tmp_path: Path) -> None:
    import leesh.pytest_verify as pv

    source = """\
from __future__ import annotations
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class EligibleAttachmentSource:
    name: str

@dataclass(frozen=True, slots=True)
class OtherAttachment:
    name: str

@dataclass(frozen=True, slots=True)
class AttachmentPreparationRejected:
    reason: str

# @ verify
# @ ensures not reject => result.Seq_EligibleAttachmentSource?
# @ ensures not reject => |result.seq_eligible_attachment_source| == count
# @ ensures not reject and count > 0 => result.seq_eligible_attachment_source[0].name == "a0"
# @ ensures reject => result.AttachmentPreparationRejected?
# @ ensures reject => not result.Seq_EligibleAttachmentSource?
def evaluate_candidate_artifacts(
    count: int, reject: bool
) -> tuple[EligibleAttachmentSource, ...] | AttachmentPreparationRejected:
    if reject:
        return AttachmentPreparationRejected(reason="unsupported")
    return tuple(EligibleAttachmentSource(name=f"a{i}") for i in range(count))

# @ verify
# @ ensures result.Seq_EligibleAttachmentSource?
def buggy_wrong_elem_type() -> tuple[OtherAttachment, ...]:
    return (OtherAttachment(name="wrong"),)
"""
    mod = _load_temp_module(tmp_path, "mod_seq_union", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 2

        # Empty tuple () matches Seq_EligibleAttachmentSource? and unwraps seq_* payload.
        assert mod.evaluate_candidate_artifacts(0, False) == ()
        # Non-empty tuple matches and exposes elements via seq_* payload accessor.
        res = mod.evaluate_candidate_artifacts(2, False)
        assert len(res) == 2
        # Rejected variant does NOT match Seq_EligibleAttachmentSource?.
        rejected = mod.evaluate_candidate_artifacts(0, True)
        assert isinstance(rejected, mod.AttachmentPreparationRejected)
        assert stats.violations == 0

        # Non-empty tuple with wrong element class fails Seq_EligibleAttachmentSource?.
        with pytest.raises(ContractViolationError) as exc_info:
            mod.buggy_wrong_elem_type()
        assert exc_info.value.kind == "ensures"
        assert stats.violations == 1

        # Direct helper checks for primitives, nested Seq_, and str/bytes exclusion.
        assert pv._leesh_is_variant(["a", "b"], "Seq_Str", {}) is True
        assert pv._leesh_is_variant((1, 2), "Seq_Int", {}) is True
        assert pv._leesh_is_variant((True,), "Seq_Int", {}) is False
        assert pv._leesh_is_variant("ab", "Seq_Str", {}) is False
        assert pv._leesh_is_variant(((1, 2), ()), "Seq_Seq_Int", {}) is True
        assert pv._leesh_getattr(("a",), "seq_str") == ("a",)
        with pytest.raises(AttributeError):
            pv._leesh_getattr("abc", "seq_str")
    finally:
        sys.modules.pop("mod_seq_union", None)


def test_bridge_tuple_list_equality_excludes_str_bytes(tmp_path: Path) -> None:
    import leesh.pytest_verify as pv

    source = """\
from __future__ import annotations
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class MessageContext:
    carrier: str | None

# @ verify
# @ ensures mc.carrier is not None => result == [mc.carrier.value]
# @ ensures mc.carrier is None => result == []
def carrier_tuple(mc: MessageContext) -> tuple[str, ...]:
    if mc.carrier is None:
        return ()
    return (mc.carrier,)

# @ verify
# @ ensures result == ["amwins"]
def buggy_carrier_tuple() -> tuple[str, ...]:
    return ("other",)
"""
    mod = _load_temp_module(tmp_path, "mod_tuple_list_eq", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 2

        assert mod.carrier_tuple(mod.MessageContext(carrier="amwins")) == ("amwins",)
        assert mod.carrier_tuple(mod.MessageContext(carrier=None)) == ()
        assert stats.violations == 0

        with pytest.raises(ContractViolationError) as exc_info:
            mod.buggy_carrier_tuple()
        assert exc_info.value.kind == "ensures"
        assert stats.violations == 1

        # Direct _leesh_eq checks: nested tuple/list and strict str/bytes exclusion.
        assert pv._leesh_eq((), []) is True
        assert pv._leesh_eq(("amwins",), ["amwins"]) is True
        assert pv._leesh_eq(["amwins"], ("amwins",)) is True
        assert pv._leesh_eq((("a",),), [["a"]]) is True
        assert pv._leesh_eq([("a",)], [["a"]]) is True
        assert pv._leesh_eq(("a", "b"), ["a"]) is False
        assert pv._leesh_eq("ab", ["a", "b"]) is False
        assert pv._leesh_eq("ab", ("a", "b")) is False
        assert pv._leesh_eq(b"ab", [97, 98]) is False
        assert pv._leesh_eq(b"ab", (97, 98)) is False
    finally:
        sys.modules.pop("mod_tuple_list_eq", None)


def test_staticmethod_and_classmethod_wrapping_dataclass_and_service(tmp_path: Path) -> None:
    import inspect

    source = """\
from __future__ import annotations
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class AgentDecisionPolicy:
    threshold: int = 10

    # @ verify
    # @ requires score >= 0
    # @ ensures result == (score >= 50)
    @staticmethod
    def should_escalate(score: int) -> bool:
        return score >= 50

    @staticmethod
    # @ verify
    # @ requires limit > 0
    # @ ensures result <= limit
    def clamp(val: int, limit: int) -> int:
        return min(val, limit)

    # @ verify
    # @ requires threshold > 0
    # @ ensures result.threshold == threshold
    @classmethod
    def with_threshold(cls, threshold: int) -> AgentDecisionPolicy:
        return cls(threshold=threshold)

class RenewalApplication:
    DEFAULT_GRACE_DAYS: int = 14

    @staticmethod
    def normalize_days(days: int) -> int:
        \"\"\"Top-of-body directives on a plain service staticmethod.\"\"\"
        # @ verify
        # @ requires days >= 0
        # @ ensures result >= days
        return days

    @classmethod
    # @ verify
    # @ requires extra >= 0
    # @ ensures result == cls.DEFAULT_GRACE_DAYS + extra
    def grace_window(cls, extra: int) -> int:
        return cls.DEFAULT_GRACE_DAYS + extra

    # @ verify
    # @ requires x > 0
    # @ ensures result == x * 2
    @staticmethod
    async def async_scale(x: int) -> int:
        return x * 2

    # @ verify
    # @ requires extra >= 0
    # @ ensures result == cls.DEFAULT_GRACE_DAYS + extra
    @classmethod
    async def async_grace(cls, extra: int) -> int:
        return cls.DEFAULT_GRACE_DAYS + extra

    # @ verify
    # @ ensures result > 0
    @staticmethod
    def buggy_static(x: int) -> int:
        return -1

    # @ verify
    # @ ensures result > 0
    @classmethod
    def buggy_classmethod(cls) -> int:
        return 0

class ExtendedRenewalApplication(RenewalApplication):
    DEFAULT_GRACE_DAYS: int = 30
"""
    mod = _load_temp_module(tmp_path, "mod_static_class_methods", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 9
        # Re-wrapping is idempotent.
        assert wrap_module_contracts(mod, stats=stats) == 0

        # Descriptor types and signatures remain intact.
        assert isinstance(mod.AgentDecisionPolicy.__dict__["should_escalate"], staticmethod)
        assert isinstance(mod.AgentDecisionPolicy.__dict__["with_threshold"], classmethod)
        assert isinstance(mod.RenewalApplication.__dict__["normalize_days"], staticmethod)
        assert isinstance(mod.RenewalApplication.__dict__["grace_window"], classmethod)

        assert list(inspect.signature(mod.AgentDecisionPolicy.should_escalate).parameters) == [
            "score"
        ]
        policy = mod.AgentDecisionPolicy.with_threshold(25)
        assert list(inspect.signature(policy.should_escalate).parameters) == ["score"]
        assert list(inspect.signature(mod.AgentDecisionPolicy.with_threshold).parameters) == [
            "threshold"
        ]
        assert list(inspect.signature(policy.with_threshold).parameters) == ["threshold"]
        assert mod.RenewalApplication.grace_window.__self__ is mod.RenewalApplication
        assert (
            mod.ExtendedRenewalApplication.grace_window.__self__ is mod.ExtendedRenewalApplication
        )

        # Dataclass @staticmethod & @classmethod via Class and instance.
        assert mod.AgentDecisionPolicy.should_escalate(75) is True
        assert policy.should_escalate(10) is False
        assert mod.AgentDecisionPolicy.clamp(20, 10) == 10
        assert policy.clamp(5, 10) == 5
        assert policy.with_threshold(40) == mod.AgentDecisionPolicy(threshold=40)

        # Plain service class @staticmethod, @classmethod, instance, subclass, and async.
        svc = mod.RenewalApplication()
        assert mod.RenewalApplication.normalize_days(7) == 7
        assert svc.normalize_days(0) == 0
        assert mod.RenewalApplication.grace_window(3) == 17
        assert svc.grace_window(3) == 17
        assert mod.ExtendedRenewalApplication.grace_window(5) == 35
        assert asyncio.run(mod.RenewalApplication.async_scale(4)) == 8
        assert asyncio.run(svc.async_scale(3)) == 6
        assert asyncio.run(mod.RenewalApplication.async_grace(2)) == 16
        assert asyncio.run(mod.ExtendedRenewalApplication.async_grace(2)) == 32
        assert stats.violations == 0

        # Requires violations on both Class and instance calls.
        with pytest.raises(ContractViolationError) as s_req:
            mod.AgentDecisionPolicy.should_escalate(-1)
        assert s_req.value.kind == "requires"
        assert s_req.value.callable_name == "AgentDecisionPolicy.should_escalate"

        with pytest.raises(ContractViolationError) as s_inst_req:
            svc.normalize_days(-5)
        assert s_inst_req.value.kind == "requires"
        assert s_inst_req.value.callable_name == "RenewalApplication.normalize_days"

        with pytest.raises(ContractViolationError) as c_req:
            mod.ExtendedRenewalApplication.grace_window(-1)
        assert c_req.value.kind == "requires"
        assert c_req.value.callable_name == "RenewalApplication.grace_window"

        # Ensures violations on @staticmethod and @classmethod.
        with pytest.raises(ContractViolationError) as s_ens:
            mod.RenewalApplication.buggy_static(1)
        assert s_ens.value.kind == "ensures"
        assert s_ens.value.callable_name == "RenewalApplication.buggy_static"

        with pytest.raises(ContractViolationError) as c_ens:
            svc.buggy_classmethod()
        assert c_ens.value.kind == "ensures"
        assert c_ens.value.callable_name == "RenewalApplication.buggy_classmethod"

        assert stats.violations == 5
    finally:
        sys.modules.pop("mod_static_class_methods", None)


def test_bridge_type_alias_variant_lookup_and_py_prefixed_private_members(tmp_path: Path) -> None:
    import leesh.pytest_verify as pv

    source = """\
from __future__ import annotations
from dataclasses import dataclass
from enum import StrEnum

class WakeIgnoreReason(StrEnum):
    DISABLED = "disabled"
    DUPLICATE = "duplicate"

@dataclass(frozen=True, slots=True)
class Wake:
    pass

@dataclass(frozen=True, slots=True)
class Ignore:
    reason: WakeIgnoreReason

@dataclass(frozen=True, slots=True)
class Defer:
    seconds: int

type SubDecision = Ignore | Defer
type WakeDecision = Wake | SubDecision

@dataclass(frozen=True, slots=True)
class WakeFacts:
    _enabled: bool

    def _ignore_reason(self, duplicate: bool) -> WakeIgnoreReason | None:
        if not self._enabled:
            return WakeIgnoreReason.DISABLED
        if duplicate:
            return WakeIgnoreReason.DUPLICATE
        return None

    # @ verify
    # @ ensures not self.py_enabled => result == WakeDecision.Ignore(WakeIgnoreReason.DISABLED)
    # @ ensures self.py_ignore_reason(duplicate) is None => result == WakeDecision.Wake
    # @ ensures self.py_ignore_reason(duplicate) is not None => result.Ignore?
    def decide(self, duplicate: bool) -> WakeDecision:
        reason = self._ignore_reason(duplicate)
        if reason is not None:
            return Ignore(reason=reason)
        return Wake()

    # @ verify
    # @ ensures result == WakeDecision.Ignore(WakeIgnoreReason.DISABLED)
    def buggy_decide(self) -> WakeDecision:
        return Wake()
"""
    mod = _load_temp_module(tmp_path, "mod_alias_and_private", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 2

        disabled = mod.WakeFacts(_enabled=False)
        assert disabled.decide(False) == mod.Ignore(reason=mod.WakeIgnoreReason.DISABLED)

        enabled = mod.WakeFacts(_enabled=True)
        assert enabled.decide(False) == mod.Wake()
        assert enabled.decide(True) == mod.Ignore(reason=mod.WakeIgnoreReason.DUPLICATE)
        assert stats.violations == 0

        with pytest.raises(ContractViolationError) as exc_info:
            disabled.buggy_decide()
        assert exc_info.value.kind == "ensures"
        assert stats.violations == 1

        # Direct helper checks: nested TypeAliasType lookup and missing attributes raise.
        assert pv._leesh_getattr(mod.WakeDecision, "Ignore") is mod.Ignore
        assert pv._leesh_getattr(mod.WakeDecision, "Defer") is mod.Defer
        assert pv._leesh_getattr(mod.WakeDecision, "Wake") is mod.Wake
        with pytest.raises(AttributeError):
            pv._leesh_getattr(mod.WakeDecision, "NoSuchVariant")
        with pytest.raises(AttributeError):
            pv._leesh_getattr(enabled, "py_nonexistent")
    finally:
        sys.modules.pop("mod_alias_and_private", None)


def test_dafny_renamed_parameter_bindings_and_after_create_repro(tmp_path: Path) -> None:
    source = """\
from __future__ import annotations
from dataclasses import dataclass

@dataclass(frozen=True, slots=True)
class StepResult:
    status: str
    value: int

# @ verify
# @ requires result_ >= 0
# @ ensures phase == "bump" => result == result_ + 1
# @ ensures phase != "bump" => result == result_
def after_create(phase: str, result: int) -> int:
    if phase == "bump":
        return result + 1
    return result

# @ verify
# @ ensures phase == "bump" => result == result_ + 1
# @ ensures phase != "bump" => result == result_
def buggy_after_create(phase: str, result: int) -> int:
    return result_wrong if (result_wrong := result + 99) else result

# @ verify
# @ ensures result == old_ + var_ + py_offset
def reserved_and_private_params(old: int, var: int, _offset: int) -> int:
    return old + var + _offset

# @ verify
# @ ensures result_ is not None => result.value == result_.value.value + 1
# @ ensures result_ is None => result.value == 0
def transform_optional_result_param(result: StepResult | None) -> StepResult:
    if result is None:
        return StepResult(status="empty", value=0)
    return StepResult(status=result.status, value=result.value + 1)
"""
    mod = _load_temp_module(tmp_path, "mod_dafny_param_renames", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 4

        assert mod.after_create("bump", 4) == 5
        assert mod.after_create("keep", 4) == 4
        assert stats.ensures_checked == 4
        assert stats.eval_error_skipped == 0
        assert stats.static_only_skipped == 0

        # Returning a wrong value in after_create(phase, result) must raise ContractViolationError!
        with pytest.raises(ContractViolationError) as exc_info:
            mod.buggy_after_create("bump", 4)
        assert exc_info.value.kind == "ensures"
        assert "result_" in exc_info.value.clause

        # Requires referencing `result_` checks pre-call input parameter.
        with pytest.raises(ContractViolationError) as req_exc:
            mod.after_create("bump", -1)
        assert req_exc.value.kind == "requires"

        # Other Dafny reserved words (`old_`, `var_`) and `_offset` -> `py_offset`.
        assert mod.reserved_and_private_params(10, 20, 5) == 35

        # Optional `result` parameter (`result_`) vs non-optional return (`result`).
        assert mod.transform_optional_result_param(None) == mod.StepResult(status="empty", value=0)
        assert mod.transform_optional_result_param(
            mod.StepResult(status="ok", value=7)
        ) == mod.StepResult(status="ok", value=8)
        assert stats.eval_error_skipped == 0
        assert stats.violations == 2
    finally:
        sys.modules.pop("mod_dafny_param_renames", None)


def test_floor_division_not_truncated_and_py_floor_div(tmp_path: Path) -> None:
    assert translate_contract_to_python("result == x // 2") == "result == x // 2"
    assert translate_contract_to_python("result == PyFloorDiv(x, 2)") == "result == ((x) // (2))"
    assert translate_contract_to_python("// pure comment") is None

    source = """\
# @ // pure comment above verified function
# @ verify
# @ ensures result == x // 2
# @ ensures result == PyFloorDiv(x, 2)
def halve(x: int) -> int:
    return x // 2

# @ verify
# @ ensures result == x // 2
def buggy_halve_returns_x(x: int) -> int:
    return x

# @ verify
# @ ensures result == PyFloorDiv(x, 2)
def buggy_py_floor_div(x: int) -> int:
    return int(x / 2)
"""
    mod = _load_temp_module(tmp_path, "mod_floor_div", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 3

        assert mod.halve(7) == 3
        assert mod.halve(-7) == -4
        assert mod.halve(0) == 0
        assert stats.violations == 0

        # Previously `// 2` was stripped as comment, turning `result == x // 2` into `result == x`!
        with pytest.raises(ContractViolationError) as exc1:
            mod.buggy_halve_returns_x(10)
        assert exc1.value.kind == "ensures"
        assert "x // 2" in exc1.value.clause

        # Truncating division toward zero disagrees with floor division on negative odd numbers.
        with pytest.raises(ContractViolationError) as exc2:
            mod.buggy_py_floor_div(-7)
        assert exc2.value.kind == "ensures"
        assert "PyFloorDiv(x, 2)" in exc2.value.clause
        assert stats.violations == 2
    finally:
        sys.modules.pop("mod_floor_div", None)


def test_module_consistent_timedelta_scale_and_decimal_conversion(tmp_path: Path) -> None:
    sec_source = """\
from datetime import timedelta

# @ verify
# @ ensures result == 1
def one_sec_ok() -> timedelta:
    return timedelta(seconds=1)

# @ verify
# @ ensures result == 1 and result == 1_000_000
def contradictory_sec() -> timedelta:
    return timedelta(seconds=1)
"""
    us_source = """\
from dataclasses import dataclass
from datetime import timedelta
from decimal import Decimal

# @ verify
# @ ensures result == 1_000_000
def one_sec_in_us() -> timedelta:
    return timedelta(seconds=1)

# @ verify
# @ ensures result == 1
def wrong_scale_in_us() -> timedelta:
    return timedelta(seconds=1)

# @ verify
# @ ensures result == 1 and result == 1_000_000
def contradictory_us() -> timedelta:
    return timedelta(seconds=1)

@dataclass(frozen=True, slots=True)
class RatePolicy:
    capacity: int
    window: timedelta

    # @ verify
    # @ requires self.window > 0
    # @ ensures result == Decimal(self.capacity) / Decimal(self.window)
    # @ ensures result == (self.capacity as real) / (self.window as real)
    def tokens_per_microsecond(self) -> Decimal:
        us = self.window // timedelta(microseconds=1)
        return Decimal(self.capacity) / Decimal(us)

    # @ verify
    # @ requires self.window > 0
    # @ ensures result == Decimal(self.capacity) / Decimal(self.window)
    def buggy_tokens_per_microsecond(self) -> Decimal:
        return Decimal("999")
"""
    mod_sec = _load_temp_module(tmp_path, "mod_td_sec", sec_source)
    mod_us = _load_temp_module(tmp_path, "mod_td_us", us_source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod_sec, stats=stats) == 2
        assert wrap_module_contracts(mod_us, stats=stats) == 5

        assert mod_sec.one_sec_ok() == timedelta(seconds=1)
        with pytest.raises(ContractViolationError):
            mod_sec.contradictory_sec()

        assert mod_us.one_sec_in_us() == timedelta(seconds=1)
        with pytest.raises(ContractViolationError):
            mod_us.wrong_scale_in_us()
        with pytest.raises(ContractViolationError):
            mod_us.contradictory_us()

        policy = mod_us.RatePolicy(capacity=500, window=timedelta(milliseconds=2))
        assert policy.tokens_per_microsecond() == Decimal("500") / Decimal("2000")
        assert stats.eval_error_skipped == 0

        with pytest.raises(ContractViolationError):
            policy.buggy_tokens_per_microsecond()
        assert stats.violations == 4
    finally:
        sys.modules.pop("mod_td_sec", None)
        sys.modules.pop("mod_td_us", None)


def test_pre_call_argument_snapshots_for_mutable_inputs(tmp_path: Path) -> None:
    source = """\
# @ verify
# @ ensures result == len(xs)
def buggy_append_len(xs: list[int]) -> int:
    xs.append(1)
    return len(xs)

# @ verify
# @ ensures result == len(xs) + 1
def good_append_len(xs: list[int]) -> int:
    xs.append(1)
    return len(xs)

# @ verify
# @ ensures result == len(d["items"])
def buggy_nested_dict_mutate(d: dict[str, list[int]]) -> int:
    d["items"].append(99)
    return len(d["items"])

# @ verify
# @ ensures result == len(s) and result == len(buf)
def buggy_set_and_bytearray(s: set[int], buf: bytearray) -> int:
    s.add(42)
    buf.extend(b"z")
    return len(s)

# @ verify
# @ ensures result == len(xs)
async def buggy_async_append(xs: list[int]) -> int:
    xs.append(1)
    return len(xs)

# @ verify
# @ ensures result == len(xs)
def handles_cyclic_and_lock(xs: list[object]) -> int:
    return len(xs)
"""
    mod = _load_temp_module(tmp_path, "mod_mutable_snap", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 6

        caller_list = [10, 20]
        with pytest.raises(ContractViolationError) as exc1:
            mod.buggy_append_len(caller_list)
        assert exc1.value.kind == "ensures"
        assert caller_list == [10, 20, 1]

        caller_list2 = [10, 20]
        assert mod.good_append_len(caller_list2) == 3
        assert caller_list2 == [10, 20, 1]

        nested: dict[str, list[int]] = {"items": [1, 2]}
        with pytest.raises(ContractViolationError):
            mod.buggy_nested_dict_mutate(nested)
        assert nested["items"] == [1, 2, 99]

        with pytest.raises(ContractViolationError):
            mod.buggy_set_and_bytearray({1}, bytearray(b"a"))

        with pytest.raises(ContractViolationError):
            asyncio.run(mod.buggy_async_append([1, 2]))

        # Self-referential cycle and uncopyable Lock inside list snapshot cleanly.
        cyclic: list[object] = [threading.Lock()]
        cyclic.append(cyclic)
        assert mod.handles_cyclic_and_lock(cyclic) == 2
        assert stats.violations == 4
    finally:
        sys.modules.pop("mod_mutable_snap", None)


def test_property_setter_wrapping_preserves_descriptor_and_catches_violation(
    tmp_path: Path,
) -> None:
    source = """\
class Counter:
    def __init__(self, initial: int = 0) -> None:
        self._x = initial

    @property
    def x(self) -> int:
        \"\"\"Current non-negative counter value.\"\"\"
        return self._x

    # @ verify
    # @ requires value >= 0
    @x.setter
    def x(self, value: int) -> None:
        self._x = value

    @x.deleter
    def x(self) -> None:
        self._x = 0


class BothChecked:
    def __init__(self, initial: int = 0) -> None:
        self._v = initial

    # @ verify
    # @ ensures result >= 0
    @property
    def v(self) -> int:
        \"\"\"Checked on both get and set.\"\"\"
        return self._v

    # @ verify
    # @ requires value >= 0
    @v.setter
    def v(self, value: int) -> None:
        self._v = value
"""
    mod = _load_temp_module(tmp_path, "mod_prop_setter", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 3
        # Idempotent re-wrap.
        assert wrap_module_contracts(mod, stats=stats) == 0

        prop_desc = mod.Counter.__dict__["x"]
        assert isinstance(prop_desc, property)
        assert prop_desc.__doc__ == "Current non-negative counter value."
        assert prop_desc.fget is not None
        assert not pv._is_wrapped(prop_desc.fget)
        assert prop_desc.fset is not None
        assert pv._is_wrapped(prop_desc.fset)
        assert prop_desc.fdel is not None

        c = mod.Counter(5)
        assert c.x == 5
        c.x = 12
        assert c.x == 12
        with pytest.raises(ContractViolationError) as exc_info:
            c.x = -1
        assert exc_info.value.kind == "requires"
        assert exc_info.value.callable_name == "Counter.x"
        assert c.x == 12
        del c.x
        assert c.x == 0

        # Both getter and setter wrapped on BothChecked.v.
        both_desc = mod.BothChecked.__dict__["v"]
        assert isinstance(both_desc, property)
        assert both_desc.__doc__ == "Checked on both get and set."
        assert pv._is_wrapped(both_desc.fget)
        assert pv._is_wrapped(both_desc.fset)

        b = mod.BothChecked(3)
        assert b.v == 3
        with pytest.raises(ContractViolationError) as set_exc:
            b.v = -5
        assert set_exc.value.kind == "requires"
        b._v = -9
        with pytest.raises(ContractViolationError) as get_exc:
            _ = b.v
        assert get_exc.value.kind == "ensures"
    finally:
        sys.modules.pop("mod_prop_setter", None)


def test_swallowed_contract_violation_fails_pytest_session(tmp_path: Path) -> None:
    (tmp_path / "swallow_app.py").write_text(
        """\
# @ verify
# @ ensures result > 0
def broken_inner() -> int:
    return -5


def outer_swallowing_exceptions() -> int:
    try:
        return broken_inner()
    except Exception:
        return 42
""",
        encoding="utf-8",
    )
    (tmp_path / "test_swallow.py").write_text(
        """\
import swallow_app


def test_passes_despite_swallowed_violation() -> None:
    assert swallow_app.outer_swallowing_exceptions() == 42
""",
        encoding="utf-8",
    )
    res = _run_pytest_subprocess(tmp_path, "--leesh-verify", "test_swallow.py")
    assert res.returncode == 1, res.stdout + res.stderr
    assert "1 violation(s)" in res.stdout
    assert "swallowed ContractViolationError" in res.stdout
    assert "leesh ensures violation in broken_inner" in res.stdout


def test_err_ensures_excludes_unexpected_python_bug_exceptions(tmp_path: Path) -> None:
    source = """\
# @ verify
# @ ensures x <= 0 => result.Err?
# @ ensures x > 0 => result.Ok? and result.value == x
def may_bug(x: int, mode: str) -> int:
    if mode == "attr":
        raise AttributeError("unexpected typo")
    if mode == "assert":
        raise AssertionError("internal invariant broken")
    if mode == "name":
        raise NameError("missing_symbol")
    if x <= 0:
        raise ValueError("domain error")
    return x

# @ verify
# @ ensures x <= 0 => result.Err? and isinstance(result.error, AttributeError)
# @ ensures x > 0 => result.Ok? and result.value == x
def explicit_attr_err(x: int) -> int:
    if x <= 0:
        raise AttributeError("explicitly modeled")
    return x
"""
    mod = _load_temp_module(tmp_path, "mod_err_boxing", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 2

        # Ordinary ValueError IS boxed as Result.Err and checked against ensures.
        with pytest.raises(ValueError, match="domain error"):
            mod.may_bug(0, "ok")
        assert stats.ensures_checked == 2

        # Unexpected AttributeError on x <= 0 is NOT boxed as Result.Err!
        ensures_before = stats.ensures_checked
        with pytest.raises(AttributeError, match="unexpected typo"):
            mod.may_bug(0, "attr")
        assert stats.ensures_checked == ensures_before

        # Unexpected AttributeError on x > 0 propagates untouched (not masked as violation).
        with pytest.raises(AttributeError, match="unexpected typo"):
            mod.may_bug(5, "attr")
        assert stats.violations == 0

        # AssertionError and NameError are also NOT boxed as Result.Err.
        with pytest.raises(AssertionError, match="internal invariant"):
            mod.may_bug(0, "assert")
        with pytest.raises(NameError, match="missing_symbol"):
            mod.may_bug(0, "name")
        assert stats.ensures_checked == ensures_before

        # Explicitly referenced AttributeError IS boxed and checked.
        with pytest.raises(AttributeError, match="explicitly modeled"):
            mod.explicit_attr_err(0)
        assert stats.ensures_checked == ensures_before + 2
    finally:
        sys.modules.pop("mod_err_boxing", None)


def test_assume_pure_flag_opt_in(tmp_path: Path) -> None:
    (tmp_path / "axioms.py").write_text(
        """\
# @ verify
# @ ensures result == x + 1
def verified_inc(x: int) -> int:
    return x + 1


# @ assume_pure
# @ ensures result >= 0
def buggy_axiom(x: int) -> int:
    return -abs(x) - 1


# @ assume_pure
def bare_assume_pure(x: int) -> int:
    return x
""",
        encoding="utf-8",
    )
    (tmp_path / "test_axioms.py").write_text(
        """\
import axioms


def test_calls() -> None:
    assert axioms.verified_inc(1) == 2
    assert axioms.buggy_axiom(3) == -4
    assert axioms.bare_assume_pure(5) == 5
""",
        encoding="utf-8",
    )
    # Default --leesh-verify skips #@ assume_pure functions for backwards compatibility.
    default_run = _run_pytest_subprocess(tmp_path, "--leesh-verify", "test_axioms.py")
    assert default_run.returncode == 0, default_run.stdout + default_run.stderr
    assert "across 1 function(s)" in default_run.stdout

    # Opt-in --leesh-verify-assume-pure wraps #@ assume_pure functions with #@ ensures!
    axiom_run = _run_pytest_subprocess(
        tmp_path, "--leesh-verify", "--leesh-verify-assume-pure", "test_axioms.py"
    )
    assert axiom_run.returncode == 1, axiom_run.stdout + axiom_run.stderr
    assert "leesh ensures violation in buggy_axiom" in axiom_run.stdout
    assert "across 2 function(s)" in axiom_run.stdout


def test_xdist_worker_aggregation_and_gates() -> None:
    lines: list[str] = []

    class _FakeReporter:
        def write_sep(self, sep: str, title: str) -> None:
            lines.append(f"{sep} {title}")

        def write_line(self, text: str) -> None:
            lines.append(text)

    class _FakeConfig:
        def __init__(
            self,
            *,
            worker: bool = False,
            numprocesses: int | None = None,
            report_skips: bool = False,
        ) -> None:
            if worker:
                self.workerinput: dict[str, object] = {"workerid": "gw0"}
                self.workeroutput: dict[str, object] = {}
            self._numprocesses = numprocesses
            self._report_skips = report_skips

        def getoption(self, name: str, default: object = None) -> object:
            if name == "--leesh-verify":
                return True
            if name == "numprocesses":
                return self._numprocesses
            if name == "--leesh-verify-report-skips":
                return self._report_skips
            return default

    class _FakeSession:
        def __init__(self, config: _FakeConfig, exitstatus: pytest.ExitCode) -> None:
            self.config = config
            self.exitstatus = exitstatus

    class _FakeNode:
        def __init__(self, workeroutput: dict[str, object]) -> None:
            self.workerinput: dict[str, object] = {}
            self.workeroutput = workeroutput

    old_stats = pv._SESSION.stats
    old_active = pv._SESSION.active
    old_merged = pv._SESSION.xdist_workers_merged
    old_min_cov = pv._SESSION.min_coverage
    old_min_cov_failed = pv._SESSION.min_coverage_failed
    old_swallowed = pv._SESSION.swallowed_violations
    old_report_skips = pv._SESSION.report_skips
    try:
        # Simulate worker 0 finishing and publishing stats to config.workeroutput.
        w0_cfg = _FakeConfig(worker=True)
        pv._SESSION.active = True
        pv._SESSION.stats = RuntimeStats(
            calls_checked=3,
            functions_wrapped=2,
            requires_checked=3,
            ensures_checked=4,
            static_only_skipped=1,
            eval_error_skipped=0,
            violations=0,
            skip_details={"[static-only] a.py:1 (f): Ghost(x) — sidecar helper 'Ghost'": 1},
            wrapped_function_keys={"a.py:f:1", "a.py:g:10"},
        )
        pv.pytest_sessionfinish(_FakeSession(w0_cfg, pytest.ExitCode.OK), pytest.ExitCode.OK)
        assert "leesh_verify_stats" in w0_cfg.workeroutput

        # Simulate worker 1 wrapping the SAME 2 functions plus 1 swallowed violation.
        w1_cfg = _FakeConfig(worker=True)
        pv._SESSION.stats = RuntimeStats(
            calls_checked=4,
            functions_wrapped=2,
            requires_checked=4,
            ensures_checked=5,
            static_only_skipped=1,
            eval_error_skipped=2,
            violations=1,
            violation_messages=["leesh ensures violation in g (a.py:10): result > 0"],
            skip_details={
                "[static-only] a.py:1 (f): Ghost(x) — sidecar helper 'Ghost'": 1,
                "[eval-error] a.py:10 (g): missing_var > 0 — NameError: missing_var": 2,
            },
            wrapped_function_keys={"a.py:f:1", "a.py:g:10"},
        )
        w1_session = _FakeSession(w1_cfg, pytest.ExitCode.OK)
        pv.pytest_sessionfinish(w1_session, pytest.ExitCode.OK)
        assert w1_session.exitstatus == pytest.ExitCode.TESTS_FAILED

        # Controller configures nodes, merges both worker outputs, and runs sessionfinish + summary.
        ctrl_cfg = _FakeConfig(numprocesses=2, report_skips=True)
        pv._SESSION.stats = RuntimeStats()
        pv._SESSION.xdist_workers_merged = 0
        pv._SESSION.min_coverage = 10
        pv._SESSION.min_coverage_failed = False
        pv._SESSION.swallowed_violations = False
        pv._SESSION.report_skips = True

        node0 = _FakeNode(w0_cfg.workeroutput)
        node1 = _FakeNode(w1_cfg.workeroutput)
        pv.pytest_configure_node(node0)
        assert node0.workerinput["leesh_verify_active"] is True
        pv.pytest_testnodedown(node0, None)
        pv.pytest_testnodedown(node1, None)

        agg = pv._SESSION.stats
        assert agg.calls_checked == 7
        # Deduplicated across both workers (not 2 + 2 = 4)!
        assert agg.functions_wrapped == 2
        assert agg.requires_checked == 7
        assert agg.ensures_checked == 9
        assert agg.static_only_skipped == 2
        assert agg.eval_error_skipped == 2
        assert agg.violations == 1

        ctrl_session = _FakeSession(ctrl_cfg, pytest.ExitCode.OK)
        pv.pytest_sessionfinish(ctrl_session, pytest.ExitCode.OK)
        assert ctrl_session.exitstatus == pytest.ExitCode.TESTS_FAILED
        assert pv._SESSION.swallowed_violations is True
        assert pv._SESSION.min_coverage_failed is True

        pv.pytest_terminal_summary(_FakeReporter(), ctrl_session.exitstatus, ctrl_cfg)
        output = "\n".join(lines)
        assert "7 call(s) checked across 2 function(s)" in output
        assert "2 static-only clause(s) skipped, 2 eval-error skipped" in output
        assert "leesh skipped clauses:" in output
        assert "(2x)" in output
        assert "swallowed ContractViolationError" in output
        assert "minimum coverage not met (7 call(s) checked < required 10)" in output
    finally:
        pv._SESSION.stats = old_stats
        pv._SESSION.active = old_active
        pv._SESSION.xdist_workers_merged = old_merged
        pv._SESSION.min_coverage = old_min_cov
        pv._SESSION.min_coverage_failed = old_min_cov_failed
        pv._SESSION.swallowed_violations = old_swallowed
        pv._SESSION.report_skips = old_report_skips


def test_eval_error_vs_static_only_skips_report_skips_and_min_coverage_e2e(tmp_path: Path) -> None:
    # Verify compile-error skip tracking directly.
    bad_clause = ContractClause(
        kind="ensures",
        line=1,
        raw="bad syntax",
        python_expr="1 +",
    )
    bad_contract = CallableContracts(
        qualname="f",
        file_path="inline.py",
        def_line=1,
        verify=True,
        requires=(),
        ensures=(bad_clause,),
    )
    compile_stats = RuntimeStats()
    wrapped = wrap_callable_contracts(lambda x: x, bad_contract, {}, stats=compile_stats)
    assert wrapped(1) == 1
    assert compile_stats.eval_error_skipped == 1
    assert compile_stats.static_only_skipped == 0
    assert any("compile error" in k for k in compile_stats.skip_details)

    # E2E pytest check for --leesh-verify-report-skips and --leesh-verify-min-coverage.
    (tmp_path / "skips_mod.py").write_text(
        """\
# @ spec predicate local_ghost(x: int) {
# @   x >= 0
# @ }

# @ verify
# @ requires forall i, j :: 0 <= i < j < 2 ==> i < j
# @ requires local_ghost(x)
# @ requires SidecarPred(x)
# @ ensures typo_var == x
# @ ensures result == x + 1
def compute(x: int) -> int:
    return x + 1
""",
        encoding="utf-8",
    )
    (tmp_path / "test_skips.py").write_text(
        """\
import skips_mod


def test_compute() -> None:
    assert skips_mod.compute(4) == 5
""",
        encoding="utf-8",
    )

    rep = _run_pytest_subprocess(
        tmp_path,
        "--leesh-verify",
        "--leesh-verify-report-skips",
        "--leesh-verify-min-coverage=1",
        "test_skips.py",
    )
    assert rep.returncode == 0, rep.stdout + rep.stderr
    assert "3 static-only clause(s) skipped, 1 eval-error skipped" in rep.stdout
    assert "leesh skipped clauses:" in rep.stdout
    assert "[static-only]" in rep.stdout
    assert "[eval-error]" in rep.stdout
    assert "typo_var" in rep.stdout

    # Min coverage gate fails when fewer than N calls were checked.
    low_cov = _run_pytest_subprocess(
        tmp_path,
        "--leesh-verify",
        "--leesh-verify-min-coverage=5",
        "test_skips.py",
    )
    assert low_cov.returncode == 1, low_cov.stdout + low_cov.stderr
    assert "minimum coverage not met (1 call(s) checked < required 5)" in low_cov.stdout
