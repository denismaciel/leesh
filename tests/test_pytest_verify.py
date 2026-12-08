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
