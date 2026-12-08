from __future__ import annotations

import asyncio
import importlib.util
import os
import subprocess
import sys
import types
from datetime import UTC, datetime, timedelta
from decimal import Decimal
from pathlib import Path

import pytest

from leesh.pytest_verify import (
    ContractViolationError,
    RuntimeStats,
    extract_module_contracts,
    translate_contract_to_python,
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
    source = """\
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
# @ ensures result == seconds
def from_seconds(seconds: int) -> timedelta:
    return timedelta(seconds=seconds)

# @ verify
# @ ensures result == now - 86400
# @ ensures result < now
def yesterday(now: datetime) -> datetime:
    return now - timedelta(days=1)
"""
    mod = _load_temp_module(tmp_path, "mod_datetime_bridge", source)
    try:
        stats = RuntimeStats()
        assert wrap_module_contracts(mod, stats=stats) == 4

        assert mod.extend_window(timedelta(0)) == timedelta(seconds=5)
        with pytest.raises(ContractViolationError) as req_exc:
            mod.extend_window(timedelta(seconds=-1))
        assert req_exc.value.kind == "requires"

        assert mod.from_microseconds(0) == timedelta(0)
        assert mod.from_microseconds(250) == timedelta(microseconds=250)
        assert mod.from_seconds(12) == timedelta(seconds=12)

        now = datetime(2026, 12, 8, 12, 0, tzinfo=UTC)
        assert mod.yesterday(now) == now - timedelta(days=1)
        # `result == now - 86400` skipped as static-only, while `result < now` still ran!
        assert stats.static_only_skipped == 1
        assert stats.violations == 1
    finally:
        sys.modules.pop("mod_datetime_bridge", None)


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
