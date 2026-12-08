"""Zero-dependency runtime contract checker bridging #@ specs into pytest."""

from __future__ import annotations

import ast
import copy
import functools
import inspect
import sys
import types
from collections.abc import Callable, Collection, Iterable, Mapping, Sequence
from contextvars import ContextVar, Token
from dataclasses import dataclass, field, fields, is_dataclass
from datetime import timedelta
from decimal import Decimal
from enum import Enum
from pathlib import Path
from typing import Annotated, Any, Literal, TypeAliasType, TypeVar, Union, get_args, get_origin

if sys.version_info >= (3, 14):
    import annotationlib as _annotationlib

__all__ = [
    "CallableContracts",
    "ContractClause",
    "ContractViolationError",
    "RuntimeStats",
    "extract_module_contracts",
    "get_runtime_stats",
    "reset_runtime_stats",
    "translate_contract_to_python",
    "wrap_callable_contracts",
    "wrap_module_contracts",
]

_DIRECTIVE_KEYWORDS = frozenset(
    {"verify", "requires", "ensures", "invariant", "decreases", "assert", "spec", "assume_pure"}
)
_FN_HEADER_DIRECTIVES = frozenset({"verify", "assume_pure", "requires", "ensures", "decreases"})
_DAFNY_ONLY_KEYWORDS = frozenset({"match", "case", "var", "iset", "multiset", "imap"})
_DAFNY_ONLY_CALLS = frozenset({"seq", "fresh", "old", "allocated"})
_DAFNY_RESERVED_WORDS = frozenset(
    {
        "abstract",
        "allocated",
        "as",
        "assert",
        "assume",
        "bool",
        "break",
        "by",
        "calc",
        "case",
        "char",
        "class",
        "codatatype",
        "const",
        "constructor",
        "continue",
        "datatype",
        "decreases",
        "else",
        "ensures",
        "exists",
        "expect",
        "export",
        "extends",
        "false",
        "for",
        "forall",
        "fresh",
        "function",
        "ghost",
        "if",
        "imap",
        "import",
        "in",
        "include",
        "inductive",
        "int",
        "invariant",
        "is",
        "iset",
        "iterator",
        "label",
        "least",
        "lemma",
        "map",
        "match",
        "method",
        "modifies",
        "modify",
        "module",
        "multiset",
        "nameonly",
        "nat",
        "new",
        "newtype",
        "null",
        "object",
        "old",
        "opaque",
        "opened",
        "ord",
        "predicate",
        "print",
        "provides",
        "reads",
        "real",
        "refines",
        "requires",
        "result",
        "return",
        "returns",
        "reveal",
        "reveals",
        "seq",
        "set",
        "static",
        "string",
        "then",
        "this",
        "trait",
        "true",
        "twostate",
        "type",
        "unchanged",
        "var",
        "while",
        "witness",
        "yield",
        "yields",
    }
)


class ContractViolationError(AssertionError):
    """Raised when a runtime #@ requires or #@ ensures contract fails."""

    def __init__(
        self,
        kind: Literal["requires", "ensures"],
        callable_name: str,
        file_path: str,
        line: int,
        clause: str,
        details: str = "",
    ) -> None:
        self.kind = kind
        self.callable_name = callable_name
        self.file_path = file_path
        self.line = line
        self.clause = clause
        self.details = details
        suffix = f" [{details}]" if details else ""
        super().__init__(
            f"leesh {kind} violation in {callable_name} ({file_path}:{line}): {clause}{suffix}"
        )


_UNBOXABLE_BUG_EXCEPTIONS: tuple[type[BaseException], ...] = (
    ContractViolationError,
    AssertionError,
    AttributeError,
    NameError,
    SyntaxError,
    RecursionError,
)


@dataclass
class RuntimeStats:
    """Aggregate runtime contract verification statistics."""

    calls_checked: int = 0
    functions_wrapped: int = 0
    requires_checked: int = 0
    ensures_checked: int = 0
    static_only_skipped: int = 0
    eval_error_skipped: int = 0
    violations: int = 0
    violation_messages: list[str] = field(default_factory=list)
    skip_details: dict[str, int] = field(default_factory=dict)
    wrapped_function_keys: set[str] = field(default_factory=set)


@dataclass(frozen=True, slots=True)
class ContractClause:
    """A single #@ requires or #@ ensures clause extracted from source."""

    kind: Literal["requires", "ensures"]
    line: int
    raw: str
    python_expr: str | None


@dataclass(frozen=True, slots=True)
class CallableContracts:
    """Contract clauses attached to a single Python function or method."""

    qualname: str
    file_path: str
    def_line: int
    verify: bool
    requires: tuple[ContractClause, ...]
    ensures: tuple[ContractClause, ...]
    assume_pure: bool = False
    time_unit_us: bool = False
    first_dec_line: int = 0
    property_role: Literal["none", "getter", "setter", "deleter"] = "none"
    spec_names: frozenset[str] = frozenset()

    @property
    def uses_result_box(self) -> bool:
        return any(".Ok?" in c.raw or ".Err?" in c.raw for c in self.ensures)

    @property
    def has_err_ensures(self) -> bool:
        return any(".Err?" in c.raw for c in self.ensures)


@dataclass(frozen=True, slots=True)
class _ResultBox:
    """Runtime wrapper for functions whose ensures clauses inspect .Ok? / .Err?."""

    is_ok: bool
    value: Any = None
    error: BaseException | None = None


@dataclass(frozen=True, slots=True)
class _CompiledClause:
    clause: ContractClause
    code: types.CodeType | None
    decimal_code: types.CodeType | None
    compile_error: str | None = None


@dataclass(slots=True)
class _RawDirective:
    start_line: int
    end_line: int
    indent: int
    kind: str
    text: str


@dataclass(slots=True)
class _SessionState:
    active: bool = False
    stats: RuntimeStats | None = None
    strict_requires: bool = False
    include_assume_pure: bool = False
    report_skips: bool = False
    min_coverage: int = 0
    swallowed_violations: bool = False
    min_coverage_failed: bool = False
    xdist_workers_merged: int = 0
    finder: Any = None
    test_tokens: dict[int, Token[bool]] = field(default_factory=dict)


_SESSION = _SessionState()
_ALLOW_REQUIRES_VIOLATION: ContextVar[bool] = ContextVar(
    "leesh_allow_requires_violation", default=False
)
_IN_CONTRACT_EVAL: ContextVar[bool] = ContextVar("leesh_in_contract_eval", default=False)


def get_runtime_stats() -> RuntimeStats:
    """Return the active runtime verification stats (creating a default if inactive)."""
    if _SESSION.stats is None:
        _SESSION.stats = RuntimeStats()
    return _SESSION.stats


def reset_runtime_stats() -> None:
    """Reset the module-level runtime verification statistics."""
    _SESSION.stats = RuntimeStats()


# ---------------------------------------------------------------------------
# Runtime helper primitives exposed inside evaluated contract expressions
# ---------------------------------------------------------------------------


def _leesh_iff(lhs: Any, rhs: Any) -> bool:
    return bool(lhs) == bool(rhs)


def _leesh_is_ok(val: Any) -> bool:
    if isinstance(val, _ResultBox):
        return val.is_ok
    return type(val).__name__ == "Ok"


def _leesh_is_err(val: Any) -> bool:
    if isinstance(val, _ResultBox):
        return not val.is_ok
    return type(val).__name__ == "Err"


_PRIMITIVE_UNION_MEMBER_TYPES = types.MappingProxyType(
    {
        "Str": str,
        "Bytes": bytes,
        "Bool": bool,
    }
)


def _matches_seq_elem(item: Any, elem_name: str, module_globals: dict[str, Any]) -> bool:
    if elem_name == "Int":
        return isinstance(item, int) and not isinstance(item, bool)
    if elem_name == "Real":
        return isinstance(item, (float, Decimal, int)) and not isinstance(item, bool)
    prim = _PRIMITIVE_UNION_MEMBER_TYPES.get(elem_name)
    if prim is not None:
        return isinstance(item, prim)
    if elem_name.startswith("Seq_") and len(elem_name) > 4:
        return _leesh_is_variant(item, elem_name, module_globals)
    resolved = module_globals.get(elem_name)
    if resolved is not None:
        if isinstance(resolved, TypeAliasType):
            resolved = resolved.__value__
        if isinstance(resolved, (type, types.UnionType)):
            try:
                return isinstance(item, resolved)
            except TypeError:
                pass
        elif get_origin(resolved) is Union:
            union_args = get_args(resolved)
            if all(isinstance(arg, type) for arg in union_args):
                return isinstance(item, union_args)
    return True


def _leesh_is_variant(val: Any, type_name: str, module_globals: dict[str, Any]) -> bool:
    if type_name.startswith("Seq_") and len(type_name) > 4:
        if not isinstance(val, (tuple, list)):
            return False
        if not val:
            return True
        elem_name = type_name[4:]
        return all(_matches_seq_elem(item, elem_name, module_globals) for item in val)
    cls = module_globals.get(type_name)
    if isinstance(cls, type) and isinstance(val, cls):
        return True
    if type(val).__name__ == type_name:
        return True
    return isinstance(val, Enum) and val.name == type_name


def _leesh_unwrap_option(val: Any) -> Any:
    if isinstance(val, _ResultBox):
        return val.value
    if type(val).__name__ in ("Ok", "Err"):
        try:
            return val.value
        except AttributeError:
            return val
    return val


def _leesh_attr_value(val: Any) -> Any:
    if isinstance(val, _ResultBox):
        return val.value
    try:
        return val.value
    except AttributeError:
        return val


def _leesh_opt_value(val: Any) -> Any:
    if isinstance(val, (Enum, _ResultBox)):
        return val.value
    if type(val).__name__ in ("Ok", "Err"):
        try:
            return val.value
        except AttributeError:
            return val
    return val


def _get_safe_annotations(obj: Any) -> dict[str, Any]:
    try:
        return inspect.get_annotations(obj)
    except (TypeError, ValueError, NameError, AttributeError):
        pass
    if sys.version_info >= (3, 14):
        try:
            return inspect.get_annotations(obj, format=_annotationlib.Format.STRING)
        except (TypeError, ValueError, NameError, AttributeError):
            pass
    try:
        obj_dict = vars(obj)
    except TypeError:
        return {}
    raw = obj_dict.get("__annotations__")
    return raw if isinstance(raw, dict) else {}


def _is_optional_ast_node(
    node: ast.AST, ns: dict[str, Any], seen_names: frozenset[str]
) -> bool | None:
    if isinstance(node, ast.Constant):
        return False
    if isinstance(node, ast.BinOp) and isinstance(node.op, ast.BitOr):
        if isinstance(node.left, ast.Constant) and node.left.value is None:
            return True
        if isinstance(node.right, ast.Constant) and node.right.value is None:
            return True
        left_res = _is_optional_ast_node(node.left, ns, seen_names)
        right_res = _is_optional_ast_node(node.right, ns, seen_names)
        if left_res is True or right_res is True:
            return True
        if left_res is None or right_res is None:
            return None
        return False
    if isinstance(node, ast.Subscript):
        base_name = (
            node.value.id
            if isinstance(node.value, ast.Name)
            else node.value.attr
            if isinstance(node.value, ast.Attribute)
            else None
        )
        if base_name == "Optional":
            return True
        if base_name == "Union":
            elts = node.slice.elts if isinstance(node.slice, ast.Tuple) else [node.slice]
            unknown = False
            for elt in elts:
                if isinstance(elt, ast.Constant) and elt.value is None:
                    return True
                res = _is_optional_ast_node(elt, ns, seen_names)
                if res is True:
                    return True
                if res is None:
                    unknown = True
            return None if unknown else False
        if base_name == "Annotated":
            first = (
                node.slice.elts[0]
                if isinstance(node.slice, ast.Tuple) and node.slice.elts
                else node.slice
            )
            return _is_optional_ast_node(first, ns, seen_names)
        return False
    if isinstance(node, ast.Name):
        if node.id in ("Any", "object"):
            return None
        if node.id in seen_names:
            return False
        if node.id in ns:
            return _is_optional_annotation(ns[node.id], ns, _seen_names=seen_names | {node.id})
        return False
    if isinstance(node, ast.Attribute):
        if node.attr == "Any":
            return None
        return False
    return False


def _is_optional_annotation(
    ann: Any,
    ns: dict[str, Any],
    *,
    _seen_ids: frozenset[int] = frozenset(),
    _seen_names: frozenset[str] = frozenset(),
) -> bool | None:
    if ann is inspect.Parameter.empty or ann is Any or ann is object or isinstance(ann, TypeVar):
        return None
    if ann is None or ann is type(None):
        return False
    if isinstance(ann, str):
        stripped = ann.strip()
        if not stripped:
            return None
        try:
            evaluated = eval(stripped, ns)
        except (TypeError, ValueError, NameError, AttributeError, KeyError, SyntaxError):
            try:
                tree = ast.parse(stripped, mode="eval")
            except SyntaxError:
                return None
            return _is_optional_ast_node(tree.body, ns, _seen_names)
        if isinstance(evaluated, str):
            return False
        return _is_optional_annotation(evaluated, ns, _seen_ids=_seen_ids, _seen_names=_seen_names)
    ann_id = id(ann)
    if ann_id in _seen_ids:
        return False
    next_seen = _seen_ids | {ann_id}
    if isinstance(ann, TypeAliasType):
        return _is_optional_annotation(
            ann.__value__, ns, _seen_ids=next_seen, _seen_names=_seen_names
        )
    origin = get_origin(ann)
    if origin is Annotated:
        args = get_args(ann)
        return (
            _is_optional_annotation(args[0], ns, _seen_ids=next_seen, _seen_names=_seen_names)
            if args
            else None
        )
    if origin is types.UnionType or origin is Union:
        unknown = False
        for arg in get_args(ann):
            if arg is type(None):
                return True
            res = _is_optional_annotation(arg, ns, _seen_ids=next_seen, _seen_names=_seen_names)
            if res is True:
                return True
            if res is None:
                unknown = True
        return None if unknown else False
    return False


def _is_container_elem_optional(ann: Any, ns: dict[str, Any]) -> bool | None:
    if ann is inspect.Parameter.empty or ann is None:
        return None
    if isinstance(ann, str):
        try:
            ann = eval(ann.strip(), ns)
        except (TypeError, ValueError, NameError, AttributeError, KeyError, SyntaxError):
            return None
    if isinstance(ann, TypeAliasType):
        ann = ann.__value__
    origin = get_origin(ann)
    if origin is Annotated:
        args = get_args(ann)
        return _is_container_elem_optional(args[0], ns) if args else None
    args = get_args(ann)
    if origin in (list, set, frozenset, Sequence, Collection, Iterable) and len(args) == 1:
        return _is_optional_annotation(args[0], ns)
    if origin is tuple and args:
        if len(args) == 2 and args[1] is Ellipsis:
            return _is_optional_annotation(args[0], ns)
        results = [_is_optional_annotation(a, ns) for a in args]
        if all(r is True for r in results):
            return True
        if all(r is False for r in results):
            return False
        return None
    if origin in (dict, types.MappingProxyType, Mapping) and len(args) == 2:
        return _is_optional_annotation(args[1], ns)
    return None


def _is_attr_optional(obj: Any, attr: str, module_globals: dict[str, Any]) -> bool | None:
    if isinstance(obj, types.ModuleType):
        return None
    if isinstance(obj, type):
        if issubclass(obj, Enum):
            return False
        return None
    cls = type(obj)
    candidate_names: list[str] = [attr]
    if attr.endswith("_") and len(attr) > 1:
        candidate_names.append(attr[:-1])
    if attr.startswith("py_") and len(attr) > 3:
        py_attr = f"_{attr[3:]}"
        candidate_names.append(py_attr)
        if py_attr.endswith("_") and len(py_attr) > 2:
            candidate_names.append(py_attr[:-1])
    names = tuple(candidate_names)
    for base in cls.__mro__:
        base_mod = sys.modules.get(base.__module__)
        if base_mod is None or base_mod.__dict__ is module_globals:
            ns = module_globals
        else:
            ns = {**module_globals, **base_mod.__dict__}
        anns = _get_safe_annotations(base)
        for cand in names:
            if cand in anns:
                return _is_optional_annotation(anns[cand], ns)
            raw_member = base.__dict__.get(cand)
            if isinstance(raw_member, property) and raw_member.fget is not None:
                fget_anns = _get_safe_annotations(raw_member.fget)
                if "return" in fget_anns:
                    return _is_optional_annotation(fget_anns["return"], ns)
    return None


def _leesh_opt_value_attr(obj: Any, attr: str, module_globals: dict[str, Any]) -> Any:
    val = _leesh_getattr(obj, attr)
    is_opt = _is_attr_optional(obj, attr, module_globals)
    if is_opt is True:
        return _leesh_unwrap_option(val)
    if is_opt is False:
        return _leesh_attr_value(val)
    return _leesh_opt_value(val)


def _is_wrapped(obj: Any) -> bool:
    try:
        return bool(obj._leesh_verify_wrapped)
    except AttributeError:
        return False


def _timedelta_to_scaled_decimal(td: timedelta, *, time_unit_us: bool) -> Decimal:
    if time_unit_us:
        return Decimal(td // timedelta(microseconds=1))
    if td.microseconds == 0:
        return Decimal(td.days * 86400 + td.seconds)
    return Decimal(td // timedelta(microseconds=1)) / Decimal(1_000_000)


def _leesh_as_real(val: Any) -> float:
    if isinstance(val, timedelta):
        return val.total_seconds()
    return float(val)


def _leesh_as_real_us(val: Any) -> float:
    if isinstance(val, timedelta):
        return float(val // timedelta(microseconds=1))
    return float(val)


def _leesh_as_real_decimal(val: Any) -> Decimal:
    if isinstance(val, timedelta):
        return _timedelta_to_scaled_decimal(val, time_unit_us=False)
    if isinstance(val, Decimal):
        return val
    if isinstance(val, float):
        return Decimal(repr(val))
    return Decimal(val)


def _leesh_as_real_decimal_us(val: Any) -> Decimal:
    if isinstance(val, timedelta):
        return _timedelta_to_scaled_decimal(val, time_unit_us=True)
    if isinstance(val, Decimal):
        return val
    if isinstance(val, float):
        return Decimal(repr(val))
    return Decimal(val)


def _leesh_decimal(*args: Any, **kwargs: Any) -> Decimal:
    if len(args) == 1 and not kwargs and isinstance(args[0], timedelta):
        return _timedelta_to_scaled_decimal(args[0], time_unit_us=False)
    return Decimal(*args, **kwargs)


def _leesh_decimal_us(*args: Any, **kwargs: Any) -> Decimal:
    if len(args) == 1 and not kwargs and isinstance(args[0], timedelta):
        return _timedelta_to_scaled_decimal(args[0], time_unit_us=True)
    return Decimal(*args, **kwargs)


def _leesh_int(*args: Any, **kwargs: Any) -> int:
    if len(args) == 1 and not kwargs and isinstance(args[0], timedelta):
        td = args[0]
        return td.days * 86400 + td.seconds
    return int(*args, **kwargs)


def _leesh_int_us(*args: Any, **kwargs: Any) -> int:
    if len(args) == 1 and not kwargs and isinstance(args[0], timedelta):
        return args[0] // timedelta(microseconds=1)
    return int(*args, **kwargs)


def _leesh_keys(val: Any) -> Any:
    if isinstance(val, (dict, types.MappingProxyType)):
        return frozenset(val.keys())
    try:
        keys_fn = val.keys
    except AttributeError:
        return val.Keys
    return frozenset(keys_fn())


def _camel_to_snake(name: str) -> str:
    out: list[str] = []
    n = len(name)
    for i, ch in enumerate(name):
        if ch.isupper() and i > 0:
            prev = name[i - 1]
            nxt = name[i + 1] if i + 1 < n else ""
            if prev.islower() or prev.isdigit() or (prev.isupper() and nxt.islower()):
                out.append("_")
        out.append(ch.lower())
    return "".join(out)


def _resolve_union_member_attr(target: Any, name: str, seen: frozenset[int] | None = None) -> Any:
    active_seen = seen if seen is not None else frozenset()
    target_id = id(target)
    if target_id in active_seen:
        return None
    next_seen = active_seen | {target_id}
    if isinstance(target, TypeAliasType):
        return _resolve_union_member_attr(target.__value__, name, next_seen)
    origin = get_origin(target)
    if origin is Annotated:
        args = get_args(target)
        return _resolve_union_member_attr(args[0], name, next_seen) if args else None
    if origin is types.UnionType or origin is Union:
        for arg in get_args(target):
            if isinstance(arg, type) and arg.__name__ == name:
                return arg
            nested = _resolve_union_member_attr(arg, name, next_seen)
            if nested is not None:
                return nested
        return None
    if isinstance(target, type) and target.__name__ == name:
        return target
    return None


def _leesh_getattr(obj: Any, name: str) -> Any:
    try:
        return getattr(obj, name)
    except AttributeError:
        if name.endswith("_") and len(name) > 1:
            try:
                return getattr(obj, name[:-1])
            except AttributeError:
                pass
        if name.startswith("py_") and len(name) > 3:
            py_target = f"_{name[3:]}"
            try:
                return getattr(obj, py_target)
            except AttributeError:
                if py_target.endswith("_") and len(py_target) > 2:
                    try:
                        return getattr(obj, py_target[:-1])
                    except AttributeError:
                        pass
        if isinstance(obj, (TypeAliasType, types.UnionType)) or get_origin(obj) is Union:
            member = _resolve_union_member_attr(obj, name)
            if member is not None:
                return member
        if isinstance(obj, (tuple, list)) and name.startswith("seq_") and len(name) > 4:
            return obj
        snake = _camel_to_snake(type(obj).__name__)
        if name in (snake, f"{snake}_"):
            return obj
        raise


def _leesh_call(target: Any, *args: Any, **kwargs: Any) -> Any:
    if not callable(target):
        if not args and not kwargs:
            return target
        raise TypeError(f"{type(target).__name__!r} object is not callable")
    try:
        return target(*args, **kwargs)
    except TypeError:
        if not args:
            raise
        try:
            sig = inspect.signature(target)
        except (TypeError, ValueError):
            raise
        params = list(sig.parameters.values())
        if any(p.kind is inspect.Parameter.VAR_POSITIONAL for p in params):
            raise
        kw_only = [p.name for p in params if p.kind is inspect.Parameter.KEYWORD_ONLY]
        if not kw_only:
            raise
        max_pos = sum(
            1
            for p in params
            if p.kind
            in (inspect.Parameter.POSITIONAL_ONLY, inspect.Parameter.POSITIONAL_OR_KEYWORD)
        )
        if len(args) <= max_pos:
            raise
        pos_args = args[:max_pos]
        extra_args = args[max_pos:]
        remaining_kw = [name for name in kw_only if name not in kwargs]
        if len(extra_args) > len(remaining_kw):
            raise
        merged_kwargs = dict(kwargs)
        for name, val in zip(remaining_kw, extra_args, strict=False):
            merged_kwargs[name] = val
        return target(*pos_args, **merged_kwargs)


def _is_zero_field_dataclass_type(obj: Any) -> bool:
    return isinstance(obj, type) and is_dataclass(obj) and len(fields(obj)) == 0


def _timedelta_equals_int(td: timedelta, n: int, *, time_unit_us: bool = False) -> bool:
    if time_unit_us:
        return (td // timedelta(microseconds=1)) == n
    return td.microseconds == 0 and (td.days * 86400 + td.seconds) == n


def _leesh_eq(lhs: Any, rhs: Any, *, time_unit_us: bool = False) -> bool:
    if _is_zero_field_dataclass_type(rhs) and isinstance(lhs, rhs):
        return True
    if _is_zero_field_dataclass_type(lhs) and isinstance(rhs, lhs):
        return True
    if isinstance(lhs, timedelta) and isinstance(rhs, int) and not isinstance(rhs, bool):
        return _timedelta_equals_int(lhs, rhs, time_unit_us=time_unit_us)
    if isinstance(rhs, timedelta) and isinstance(lhs, int) and not isinstance(lhs, bool):
        return _timedelta_equals_int(rhs, lhs, time_unit_us=time_unit_us)
    # In Dafny `{}` is the empty set, while Python parses `{}` as an empty dict.
    if isinstance(lhs, (set, frozenset)) and isinstance(rhs, dict) and not rhs:
        return len(lhs) == 0
    if isinstance(rhs, (set, frozenset)) and isinstance(lhs, dict) and not lhs:
        return len(rhs) == 0
    # In Dafny both Python `tuple[T, ...]` and `list[T]` lower to `seq<T>`.
    if isinstance(lhs, (tuple, list)) and isinstance(rhs, (tuple, list)):
        if len(lhs) != len(rhs):
            return False
        return all(
            _leesh_eq(a, b, time_unit_us=time_unit_us) for a, b in zip(lhs, rhs, strict=True)
        )
    return bool(lhs == rhs)


def _leesh_eq_us(lhs: Any, rhs: Any) -> bool:
    return _leesh_eq(lhs, rhs, time_unit_us=True)


def _leesh_cmp(op: str, lhs: Any, rhs: Any, *, time_unit_us: bool = False) -> bool:
    if isinstance(lhs, timedelta) and isinstance(rhs, int) and not isinstance(rhs, bool):
        lhs = lhs // timedelta(microseconds=1)
        rhs = rhs if time_unit_us else rhs * 1_000_000
    elif isinstance(rhs, timedelta) and isinstance(lhs, int) and not isinstance(lhs, bool):
        rhs = rhs // timedelta(microseconds=1)
        lhs = lhs if time_unit_us else lhs * 1_000_000
    if op == "<":
        return bool(lhs < rhs)
    if op == "<=":
        return bool(lhs <= rhs)
    if op == ">":
        return bool(lhs > rhs)
    return bool(lhs >= rhs)


def _leesh_cmp_us(op: str, lhs: Any, rhs: Any) -> bool:
    return _leesh_cmp(op, lhs, rhs, time_unit_us=True)


def _snapshot_value(val: Any, seen: dict[int, Any], in_progress: set[int]) -> Any:
    val_type = type(val)
    if val_type in (int, float, str, bytes, bool, type(None), Decimal, timedelta, range, frozenset):
        return val
    obj_id = id(val)
    if obj_id in seen:
        return seen[obj_id]
    if val_type is list:
        out_list: list[Any] = []
        seen[obj_id] = out_list
        for item in val:
            out_list.append(_snapshot_value(item, seen, in_progress))
        return out_list
    if val_type is dict:
        out_dict: dict[Any, Any] = {}
        seen[obj_id] = out_dict
        for k, v in val.items():
            out_dict[_snapshot_value(k, seen, in_progress)] = _snapshot_value(v, seen, in_progress)
        return out_dict
    if val_type is set:
        out_set: set[Any] = set()
        seen[obj_id] = out_set
        for item in val:
            out_set.add(_snapshot_value(item, seen, in_progress))
        return out_set
    if val_type is bytearray:
        out_ba = bytearray(val)
        seen[obj_id] = out_ba
        return out_ba
    if val_type is tuple:
        if obj_id in in_progress:
            return val
        in_progress.add(obj_id)
        try:
            copied_items = [_snapshot_value(item, seen, in_progress) for item in val]
        finally:
            in_progress.discard(obj_id)
        if all(new is old for new, old in zip(copied_items, val, strict=True)):
            return val
        out_tuple = tuple(copied_items)
        seen[obj_id] = out_tuple
        return out_tuple
    if isinstance(val, (list, dict, set, bytearray)):
        try:
            copied = copy.deepcopy(val)
        except (TypeError, copy.Error, AttributeError, RecursionError, ValueError):
            return val
        seen[obj_id] = copied
        return copied
    return val


def _snapshot_arguments(arguments: dict[str, Any]) -> dict[str, Any]:
    seen: dict[int, Any] = {}
    in_progress: set[int] = set()
    return {name: _snapshot_value(val, seen, in_progress) for name, val in arguments.items()}


# ---------------------------------------------------------------------------
# Directive parser (mirrors rust/src/verify/spec.rs)
# ---------------------------------------------------------------------------


def _brace_delta(text: str) -> int:
    delta = 0
    i = 0
    n = len(text)
    while i < n:
        ch = text[i]
        if ch == "/" and i + 1 < n and text[i + 1] == "/":
            break
        if ch == '"':
            i += 1
            while i < n:
                if text[i] == "\\" and i + 1 < n:
                    i += 2
                elif text[i] == '"':
                    i += 1
                    break
                else:
                    i += 1
            continue
        if ch == "{":
            delta += 1
        elif ch == "}":
            delta -= 1
        i += 1
    return delta


def _parse_directive_head(after_at: str, can_continue_prev: bool) -> tuple[str, str] | None:
    leading_spaces = len(after_at) - len(after_at.lstrip(" "))
    if leading_spaces > 1 and can_continue_prev:
        return None
    rest = after_at[leading_spaces:]
    kw_len = 0
    while kw_len < len(rest) and (rest[kw_len].isalnum() or rest[kw_len] == "_"):
        kw_len += 1
    kw = rest[:kw_len]
    tail = rest[kw_len:]
    if tail and not tail[0].isspace():
        return None
    if kw not in _DIRECTIVE_KEYWORDS:
        return None
    return kw, tail.lstrip(" ")


def _parse_raw_directives(source: str) -> list[_RawDirective]:
    directives: list[_RawDirective] = []
    open_braces = 0
    last_comment_line: int | None = None

    for idx, raw_line in enumerate(source.splitlines()):
        line_no = idx + 1
        trimmed = raw_line.lstrip()
        if trimmed.startswith("#@"):
            after_at = trimmed[2:]
            is_spaced_prefix = False
        elif trimmed.startswith("# @"):
            after_at = trimmed[3:]
            is_spaced_prefix = True
        else:
            continue

        indent = len(raw_line) - len(trimmed)
        force_brace_cont = (
            open_braces > 0
            and bool(directives)
            and directives[-1].end_line + 1 == line_no
            and directives[-1].indent == indent
            and directives[-1].kind in ("assert", "spec")
        )

        if not force_brace_cont and after_at.lstrip().startswith("//"):
            last_comment_line = line_no
            continue

        can_continue_prev = (
            bool(directives)
            and (
                directives[-1].end_line + 1 == line_no
                or (last_comment_line is not None and last_comment_line + 1 == line_no)
            )
            and directives[-1].indent == indent
            and directives[-1].kind not in ("verify", "assume_pure")
        )

        head = None if force_brace_cont else _parse_directive_head(after_at, can_continue_prev)
        if head is not None:
            kind, tail = head
            text = tail.rstrip()
            if kind in ("verify", "assume_pure") and text:
                continue
            open_braces = max(0, _brace_delta(text))
            last_comment_line = None
            directives.append(
                _RawDirective(
                    start_line=line_no,
                    end_line=line_no,
                    indent=indent,
                    kind=kind,
                    text=text,
                )
            )
        elif can_continue_prev and directives:
            cont = (after_at[1:] if after_at.startswith(" ") else after_at).rstrip()
            prev = directives[-1]
            if prev.text:
                prev.text += "\n"
            prev.text += cont
            prev.end_line = line_no
            last_comment_line = None
            open_braces = max(0, open_braces + _brace_delta(cont))
        elif is_spaced_prefix and after_at and not after_at[0].isspace():
            # Commented-out Python decorator like `# @dataclass` or `# @pytest.mark.skip`.
            continue

    return [d for d in directives if d.kind in ("verify", "assume_pure") or bool(d.text.strip())]


def _is_docstring_stmt(stmt: ast.stmt) -> bool:
    return (
        isinstance(stmt, ast.Expr)
        and isinstance(stmt.value, ast.Constant)
        and isinstance(stmt.value.value, str)
    )


def _collect_ast_functions(
    body: Sequence[ast.stmt], prefix: str = ""
) -> list[tuple[str, bool, ast.FunctionDef | ast.AsyncFunctionDef]]:
    found: list[tuple[str, bool, ast.FunctionDef | ast.AsyncFunctionDef]] = []
    for stmt in body:
        if isinstance(stmt, (ast.FunctionDef, ast.AsyncFunctionDef)):
            qualname = f"{prefix}.{stmt.name}" if prefix else stmt.name
            found.append((qualname, not prefix, stmt))
        elif isinstance(stmt, ast.ClassDef):
            cls_prefix = f"{prefix}.{stmt.name}" if prefix else stmt.name
            found.extend(_collect_ast_functions(stmt.body, cls_prefix))
    return found


def _is_non_integer_float_expr(node: ast.AST) -> bool:
    if isinstance(node, ast.UnaryOp) and isinstance(node.op, (ast.UAdd, ast.USub)):
        return _is_non_integer_float_expr(node.operand)
    return (
        isinstance(node, ast.Constant)
        and isinstance(node.value, float)
        and not node.value.is_integer()
    )


def _detect_module_time_unit_us(tree: ast.AST) -> bool:
    """Detect whether a module uses microsecond time scaling (mirroring Rust TIME_SCALE)."""
    for node in ast.walk(tree):
        if isinstance(node, ast.Attribute) and node.attr == "microseconds":
            return True
        if isinstance(node, ast.Call):
            callee = (
                node.func.id
                if isinstance(node.func, ast.Name)
                else node.func.attr
                if isinstance(node.func, ast.Attribute)
                else None
            )
            if callee == "timedelta":
                if len(node.args) >= 3:
                    return True
                for kw in node.keywords:
                    if kw.arg in ("microseconds", "milliseconds"):
                        return True
                    if _is_non_integer_float_expr(kw.value):
                        return True
                if any(_is_non_integer_float_expr(arg) for arg in node.args):
                    return True
            elif callee == "time":
                if len(node.args) >= 4:
                    return True
                if any(kw.arg == "microsecond" for kw in node.keywords):
                    return True
    return False


def _extract_spec_helper_names(directives: Sequence[_RawDirective]) -> frozenset[str]:
    """Collect helper names declared via #@ spec directives in the same module."""
    decl_keywords = ("predicate", "function", "lemma", "const")
    names: set[str] = set()
    for d in directives:
        if d.kind != "spec":
            continue
        for raw_line in d.text.splitlines():
            parts = raw_line.strip().split()
            idx = 0
            while idx < len(parts) and parts[idx] in ("ghost", "opaque", "static", "twostate"):
                idx += 1
            if idx + 1 < len(parts) and parts[idx] in decl_keywords:
                ident_part = parts[idx + 1]
                end = 0
                while end < len(ident_part) and (
                    ident_part[end].isalnum() or ident_part[end] == "_"
                ):
                    end += 1
                if end > 0:
                    names.add(ident_part[:end])
    return frozenset(names)


def _detect_property_role(
    fn_node: ast.FunctionDef | ast.AsyncFunctionDef,
) -> Literal["none", "getter", "setter", "deleter"]:
    for dec in fn_node.decorator_list:
        if isinstance(dec, ast.Name) and dec.id == "property":
            return "getter"
        if isinstance(dec, ast.Attribute):
            if dec.attr == "setter":
                return "setter"
            if dec.attr == "deleter":
                return "deleter"
            if dec.attr == "getter":
                return "getter"
    return "none"


def _extract_module_contract_list(
    source: str,
    filename: str = "<string>",
    *,
    include_assume_pure: bool = False,
) -> list[CallableContracts]:
    """Extract #@ requires / #@ ensures contracts preserving distinct getter/setter entries."""
    if "#@" not in source and "# @" not in source:
        return []
    try:
        tree = ast.parse(source, filename=filename)
    except SyntaxError:
        return []

    directives = _parse_raw_directives(source)
    if not directives:
        return []

    time_unit_us = _detect_module_time_unit_us(tree)
    spec_names = _extract_spec_helper_names(directives)
    lines = source.splitlines()
    consumed: set[int] = {idx for idx, d in enumerate(directives) if d.kind == "spec"}
    funcs = _collect_ast_functions(tree.body)
    by_end_line: dict[int, list[int]] = {}
    for idx, d in enumerate(directives):
        if idx not in consumed:
            by_end_line.setdefault(d.end_line, []).append(idx)

    extracted: list[tuple[bool, CallableContracts]] = []

    for qualname, is_top_level, fn_node in funcs:
        def_line = fn_node.lineno
        first_dec_line = fn_node.decorator_list[0].lineno if fn_node.decorator_list else def_line
        property_role = _detect_property_role(fn_node)
        verify = False
        assume_pure = False
        req_clauses: list[ContractClause] = []
        ens_clauses: list[ContractClause] = []

        # 1. Preceding contiguous #@ directives (above def and/or above/between decorators).
        preceding_indices: list[int] = []
        cursor = def_line - 1
        while cursor >= 1:
            trimmed = lines[cursor - 1].strip() if cursor - 1 < len(lines) else ""
            if not trimmed:
                break
            matched_idx: int | None = None
            for cand in by_end_line.get(cursor, ()):
                if cand not in consumed:
                    matched_idx = cand
                    break
            if matched_idx is not None:
                d = directives[matched_idx]
                if d.kind in _FN_HEADER_DIRECTIVES:
                    preceding_indices.append(matched_idx)
                    cursor = d.start_line - 1
                    continue
                break
            if trimmed.startswith("#") or cursor >= first_dec_line:
                cursor -= 1
                continue
            break

        preceding_indices.reverse()
        for idx in preceding_indices:
            d = directives[idx]
            consumed.add(idx)
            if d.kind == "verify":
                verify = True
            elif d.kind == "assume_pure":
                assume_pure = True
            elif d.kind == "requires":
                req_clauses.append(
                    ContractClause(
                        kind="requires",
                        line=d.start_line,
                        raw=d.text,
                        python_expr=translate_contract_to_python(d.text),
                    )
                )
            elif d.kind == "ensures":
                ens_clauses.append(
                    ContractClause(
                        kind="ensures",
                        line=d.start_line,
                        raw=d.text,
                        python_expr=translate_contract_to_python(d.text),
                    )
                )

        # 2. Top-of-body directives (after optional docstring, before first executable statement).
        first_exec = next((s for s in fn_node.body if not _is_docstring_stmt(s)), None)
        first_is_loop = isinstance(first_exec, (ast.For, ast.AsyncFor, ast.While))
        body_start_line = def_line + 1
        body_limit_line = (
            first_exec.lineno if first_exec is not None else (fn_node.end_lineno or def_line) + 1
        )
        for idx, d in enumerate(directives):
            if idx in consumed:
                continue
            if (
                d.start_line >= body_start_line
                and d.end_line < body_limit_line
                and d.kind in _FN_HEADER_DIRECTIVES
            ):
                if first_is_loop and d.kind == "decreases":
                    continue
                consumed.add(idx)
                if d.kind == "verify":
                    verify = True
                elif d.kind == "assume_pure":
                    assume_pure = True
                elif d.kind == "requires":
                    req_clauses.append(
                        ContractClause(
                            kind="requires",
                            line=d.start_line,
                            raw=d.text,
                            python_expr=translate_contract_to_python(d.text),
                        )
                    )
                elif d.kind == "ensures":
                    ens_clauses.append(
                        ContractClause(
                            kind="ensures",
                            line=d.start_line,
                            raw=d.text,
                            python_expr=translate_contract_to_python(d.text),
                        )
                    )

        if verify or assume_pure or req_clauses or ens_clauses:
            extracted.append(
                (
                    is_top_level,
                    CallableContracts(
                        qualname=qualname,
                        file_path=filename,
                        def_line=def_line,
                        verify=verify,
                        requires=tuple(req_clauses),
                        ensures=tuple(ens_clauses),
                        assume_pure=assume_pure,
                        time_unit_us=time_unit_us,
                        first_dec_line=first_dec_line,
                        property_role=property_role,
                        spec_names=spec_names,
                    ),
                )
            )

    has_any_verify = any(c.verify for _, c in extracted)
    selected: list[CallableContracts] = []
    for is_top_level, contract in extracted:
        if contract.verify:
            selected.append(contract)
        elif contract.assume_pure:
            if include_assume_pure and contract.ensures:
                selected.append(contract)
        elif not has_any_verify and is_top_level and (contract.requires or contract.ensures):
            selected.append(contract)
    return selected


def extract_module_contracts(
    source: str,
    filename: str = "<string>",
    *,
    include_assume_pure: bool = False,
) -> dict[str, CallableContracts]:
    """Extract #@ requires / #@ ensures contracts keyed by callable qualname."""
    contracts = _extract_module_contract_list(
        source,
        filename=filename,
        include_assume_pure=include_assume_pure,
    )
    return {contract.qualname: contract for contract in contracts}


# ---------------------------------------------------------------------------
# Contract DSL -> Python expression translator
# ---------------------------------------------------------------------------


@dataclass(frozen=True, slots=True)
class _Tok:
    kind: str
    text: str


_MULTI_OPS = (
    "<==>",
    "==>",
    "<=>",
    "=>",
    "!=",
    "==",
    "<=",
    ">=",
    "&&",
    "||",
    "::",
    ":=",
    "//",
    "**",
    "<<",
    ">>",
)
_SINGLE_DELIMS = types.MappingProxyType(
    {
        "(": "LPAREN",
        ")": "RPAREN",
        "[": "LBRACKET",
        "]": "RBRACKET",
        "{": "LBRACE",
        "}": "RBRACE",
        ",": "COMMA",
        ":": "COLON",
        ";": "SEMI",
        ".": "DOT",
        "|": "PIPE",
    }
)
_EXPR_END_KINDS = frozenset({"IDENT", "NUMBER", "STR", "RPAREN", "RBRACKET", "RBRACE"})


def _tokenize_contract(clause: str) -> list[_Tok] | None:
    tokens: list[_Tok] = []
    n = len(clause)
    i = 0

    while i < n:
        ch = clause[i]
        if ch.isspace():
            i += 1
            continue

        # String literal (optional single-char prefix r/b/u/f)
        if ch in ('"', "'") or (
            ch in ("r", "R", "b", "B", "u", "U") and i + 1 < n and clause[i + 1] in ('"', "'")
        ):
            start = i
            if ch not in ('"', "'"):
                i += 1
            quote = clause[i]
            triple = clause[i : i + 3] == quote * 3
            i += 3 if triple else 1
            closed = False
            while i < n:
                if triple and clause[i : i + 3] == quote * 3:
                    i += 3
                    closed = True
                    break
                if clause[i] == "\\" and i + 1 < n:
                    i += 2
                    continue
                if not triple and clause[i] == quote:
                    i += 1
                    closed = True
                    break
                i += 1
            if not closed:
                return None
            tokens.append(_Tok("STR", clause[start:i]))
            continue

        # Special `!in` operator (only when not followed by identifier char)
        if clause[i : i + 3] == "!in" and (
            i + 3 >= n or not (clause[i + 3].isalnum() or clause[i + 3] == "_")
        ):
            tokens.append(_Tok("OP", "!in"))
            i += 3
            continue

        # Multi-character operators
        matched_multi = False
        for op in _MULTI_OPS:
            if clause.startswith(op, i):
                tokens.append(_Tok("OP", op))
                i += len(op)
                matched_multi = True
                break
        if matched_multi:
            continue

        # Dotted integer tuple index vs leading-dot float literal
        prev_kind = tokens[-1].kind if tokens else None
        if ch == "." and i + 1 < n and clause[i + 1].isdigit():
            if prev_kind in _EXPR_END_KINDS:
                tokens.append(_Tok("DOT", "."))
                i += 1
                start = i
                while i < n and clause[i].isdigit():
                    i += 1
                tokens.append(_Tok("NUMBER", clause[start:i]))
                continue
            start = i
            i += 1
            while i < n and (clause[i].isdigit() or clause[i] == "_"):
                i += 1
            if i < n and clause[i] in ("e", "E"):
                i += 1
                if i < n and clause[i] in ("+", "-"):
                    i += 1
                while i < n and (clause[i].isdigit() or clause[i] == "_"):
                    i += 1
            tokens.append(_Tok("NUMBER", clause[start:i]))
            continue

        # Numbers
        if ch.isdigit():
            start = i
            while i < n and (clause[i].isdigit() or clause[i] == "_"):
                i += 1
            if i < n and clause[i] == "." and i + 1 < n and clause[i + 1].isdigit():
                i += 1
                while i < n and (clause[i].isdigit() or clause[i] == "_"):
                    i += 1
            if i < n and clause[i] in ("e", "E"):
                i += 1
                if i < n and clause[i] in ("+", "-"):
                    i += 1
                while i < n and (clause[i].isdigit() or clause[i] == "_"):
                    i += 1
            tokens.append(_Tok("NUMBER", clause[start:i]))
            continue

        # Identifiers (including optional trailing `?` for discriminators like `.Some?`, `.Permit?`)
        if ch.isalpha() or ch == "_":
            start = i
            i += 1
            while i < n and (clause[i].isalnum() or clause[i] == "_"):
                i += 1
            if i < n and clause[i] == "?":
                i += 1
            tokens.append(_Tok("IDENT", clause[start:i]))
            continue

        # Single-char delimiters
        delim_kind = _SINGLE_DELIMS.get(ch)
        if delim_kind is not None:
            tokens.append(_Tok(delim_kind, ch))
            i += 1
            continue

        # Single-char operators
        if ch in "+-*/%@<>=!&^~":
            tokens.append(_Tok("OP", ch))
            i += 1
            continue

        return None

    return tokens


def _has_dafny_only_constructs(tokens: Sequence[_Tok]) -> bool:
    n = len(tokens)
    for i, tok in enumerate(tokens):
        nxt = tokens[i + 1] if i + 1 < n else None
        if tok.kind == "SEMI":
            return True
        if tok.kind == "OP" and tok.text == ":=":
            return True
        if tok.kind == "IDENT":
            if tok.text in _DAFNY_ONLY_KEYWORDS:
                return True
            if tok.text in _DAFNY_ONLY_CALLS and nxt is not None and nxt.kind == "LPAREN":
                return True
            if tok.text == "map" and nxt is not None and nxt.kind == "LBRACKET":
                return True
            if tok.text == "by" and nxt is not None and nxt.kind == "LBRACE":
                return True
            # Dafny set comprehension `set x | ...` (not Python `set(...)`).
            if tok.text == "set" and nxt is not None and nxt.kind == "IDENT":
                return True
            # Generic type args like `seq<int>` / `map<K, V>`.
            if tok.text in ("seq", "map", "set") and nxt is not None and nxt.text == "<":
                return True
    return False


class _UnsupportedContractError(Exception):
    """Internal sentinel for clauses that cannot be translated to Python."""


class _ContractParser:
    """Recursive-descent translator from contract tokens to Python expression text."""

    def __init__(self, tokens: Sequence[_Tok]) -> None:
        self._tokens = tokens
        self._pos = 0
        self._len = len(tokens)
        self._cast_span: tuple[int, int] | None = None

    def _peek(self, offset: int = 0) -> _Tok | None:
        idx = self._pos + offset
        if 0 <= idx < self._len:
            return self._tokens[idx]
        return None

    def _advance(self) -> _Tok:
        if self._pos >= self._len:
            raise _UnsupportedContractError("unexpected end of expression")
        tok = self._tokens[self._pos]
        self._pos += 1
        return tok

    def _peek_is(self, kind: str, text: str | None = None, offset: int = 0) -> bool:
        tok = self._peek(offset)
        return tok is not None and tok.kind == kind and (text is None or tok.text == text)

    def _match(self, kind: str, text: str | None = None) -> _Tok | None:
        tok = self._peek()
        if tok is not None and tok.kind == kind and (text is None or tok.text == text):
            self._pos += 1
            return tok
        return None

    def parse_full(self) -> str:
        expr = self._parse_expr(stop_at_pipe=False)
        if self._pos != self._len:
            raise _UnsupportedContractError("trailing tokens")
        return expr

    def _parse_expr(self, *, stop_at_pipe: bool) -> str:
        tok = self._peek()
        if tok is not None and tok.kind == "IDENT":
            if tok.text in ("forall", "exists"):
                return self._parse_quantifier(stop_at_pipe=stop_at_pipe)
            if tok.text == "if":
                return self._parse_dafny_if(stop_at_pipe=stop_at_pipe)
        return self._parse_iff(stop_at_pipe=stop_at_pipe)

    def _parse_dafny_if(self, *, stop_at_pipe: bool) -> str:
        self._advance()  # consume 'if'
        cond = self._parse_expr(stop_at_pipe=stop_at_pipe)
        if not self._match("IDENT", "then"):
            raise _UnsupportedContractError("expected 'then'")
        then_expr = self._parse_expr(stop_at_pipe=stop_at_pipe)
        if not self._match("IDENT", "else"):
            raise _UnsupportedContractError("expected 'else'")
        else_expr = self._parse_expr(stop_at_pipe=stop_at_pipe)
        return f"(({then_expr}) if ({cond}) else ({else_expr}))"

    def _parse_quantifier(self, *, stop_at_pipe: bool) -> str:
        kind = self._advance().text  # 'forall' or 'exists'
        var_tok = self._match("IDENT")
        if var_tok is None:
            raise _UnsupportedContractError("expected quantifier variable")
        var = var_tok.text
        # Multiple bound vars (`forall i, j :: ...`) are left static-only.
        if self._peek_is("COMMA"):
            raise _UnsupportedContractError("multi-variable quantifier")
        # Optional Dafny type annotation `: int` / `: nat`.
        if self._match("COLON"):
            if self._match("IDENT") is None:
                raise _UnsupportedContractError("unsupported quantifier type")
            if self._peek_is("OP", "<"):
                raise _UnsupportedContractError("generic quantifier type")
        if not self._match("OP", "::"):
            raise _UnsupportedContractError("expected '::' in quantifier")

        domain = self._parse_quantifier_domain(var, stop_at_pipe=stop_at_pipe)
        if domain is None:
            raise _UnsupportedContractError("unbounded quantifier")

        if kind == "forall":
            if self._match("OP", "==>") or self._match("OP", "=>"):
                body = self._parse_expr(stop_at_pipe=stop_at_pipe)
                return f"all(({body}) for {var} in {domain})"
            if self._match("OP", "&&") or self._match("IDENT", "and"):
                # Compound guard like `0 <= i < |xs| && filter(i) ==> body(i)`.
                rest = self._parse_expr(stop_at_pipe=stop_at_pipe)
                return f"all(({rest}) for {var} in {domain})"
            raise _UnsupportedContractError("expected '==>' in forall")

        # kind == "exists"
        if self._match("OP", "&&") or self._match("IDENT", "and"):
            body = self._parse_expr(stop_at_pipe=stop_at_pipe)
            return f"any(({body}) for {var} in {domain})"
        raise _UnsupportedContractError("expected '&&' in exists")

    def _parse_quantifier_domain(self, var: str, *, stop_at_pipe: bool) -> str | None:
        saved = self._pos
        wrapped = self._match("LPAREN") is not None

        # Option A: `<var> in <iter>`
        if self._peek_is("IDENT", var) and self._peek_is("IDENT", "in", offset=1):
            self._pos += 2
            iter_expr = self._parse_bitor(stop_at_pipe=False if wrapped else stop_at_pipe)
            if wrapped and not self._match("RPAREN"):
                self._pos = saved
                return None
            return f"({iter_expr})"

        # Option B: `<lo> (<= | <) <var> (< | <=) <hi>`
        self._pos = saved
        wrapped = self._match("LPAREN") is not None
        inner_stop = False if wrapped else stop_at_pipe
        try:
            lo = self._parse_bitor(stop_at_pipe=inner_stop)
            op1 = self._peek()
            if op1 is None or op1.kind != "OP" or op1.text not in ("<=", "<"):
                self._pos = saved
                return None
            self._advance()
            vtok = self._match("IDENT", var)
            if vtok is None:
                self._pos = saved
                return None
            op2 = self._peek()
            if op2 is None or op2.kind != "OP" or op2.text not in ("<", "<="):
                self._pos = saved
                return None
            self._advance()
            hi = self._parse_bitor(stop_at_pipe=inner_stop)
            if wrapped and not self._match("RPAREN"):
                self._pos = saved
                return None
        except _UnsupportedContractError:
            self._pos = saved
            return None

        start_expr = lo if op1.text == "<=" else f"({lo}) + 1"
        stop_expr = hi if op2.text == "<" else f"({hi}) + 1"
        return f"range({start_expr}, {stop_expr})"

    def _parse_iff(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_implies(stop_at_pipe=stop_at_pipe)
        while self._match("OP", "<==>") or self._match("OP", "<=>"):
            rhs = self._parse_implies(stop_at_pipe=stop_at_pipe)
            lhs = f"_leesh_iff({lhs}, {rhs})"
        return lhs

    def _parse_implies(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_ternary(stop_at_pipe=stop_at_pipe)
        if self._match("OP", "==>") or self._match("OP", "=>"):
            rhs = self._parse_expr(stop_at_pipe=stop_at_pipe)
            return f"((not ({lhs})) or ({rhs}))"
        return lhs

    def _parse_ternary(self, *, stop_at_pipe: bool) -> str:
        expr = self._parse_or(stop_at_pipe=stop_at_pipe)
        if self._match("IDENT", "if"):
            cond = self._parse_or(stop_at_pipe=stop_at_pipe)
            if not self._match("IDENT", "else"):
                raise _UnsupportedContractError("expected 'else' in conditional expression")
            else_expr = self._parse_expr(stop_at_pipe=stop_at_pipe)
            return f"({expr} if {cond} else {else_expr})"
        return expr

    def _parse_or(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_and(stop_at_pipe=stop_at_pipe)
        while self._match("IDENT", "or") or self._match("OP", "||"):
            rhs = self._parse_and(stop_at_pipe=stop_at_pipe)
            lhs = f"{lhs} or {rhs}"
        return lhs

    def _parse_and(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_not(stop_at_pipe=stop_at_pipe)
        while self._match("IDENT", "and") or self._match("OP", "&&"):
            rhs = self._parse_not(stop_at_pipe=stop_at_pipe)
            lhs = f"{lhs} and {rhs}"
        return lhs

    def _parse_not(self, *, stop_at_pipe: bool) -> str:
        if self._match("IDENT", "not") or self._match("OP", "!"):
            inner = self._parse_not(stop_at_pipe=stop_at_pipe)
            return f"not {inner}"
        return self._parse_comparison(stop_at_pipe=stop_at_pipe)

    def _parse_comparison(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_bitor(stop_at_pipe=stop_at_pipe)
        parts = [lhs]
        while True:
            op = self._match_comparison_op()
            if op is None:
                break
            rhs = self._parse_bitor(stop_at_pipe=stop_at_pipe)
            parts.append(f"{op} {rhs}")
        return " ".join(parts)

    def _match_comparison_op(self) -> str | None:
        tok = self._peek()
        if tok is None:
            return None
        if tok.kind == "OP" and tok.text in ("==", "!=", "<", "<=", ">", ">="):
            self._pos += 1
            return tok.text
        if tok.kind == "OP" and tok.text == "!in":
            self._pos += 1
            return "not in"
        if tok.kind == "IDENT" and tok.text == "in":
            self._pos += 1
            return "in"
        if tok.kind == "IDENT" and tok.text == "not":
            nxt = self._peek(1)
            if nxt is not None and nxt.kind == "IDENT" and nxt.text == "in":
                self._pos += 2
                return "not in"
        if tok.kind == "IDENT" and tok.text == "is":
            nxt = self._peek(1)
            if nxt is not None and nxt.kind == "IDENT" and nxt.text == "not":
                self._pos += 2
                return "is not"
            self._pos += 1
            return "is"
        return None

    def _parse_bitor(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_bitxor(stop_at_pipe=stop_at_pipe)
        while not stop_at_pipe and self._match("PIPE"):
            rhs = self._parse_bitxor(stop_at_pipe=stop_at_pipe)
            lhs = f"{lhs} | {rhs}"
        return lhs

    def _parse_bitxor(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_bitand(stop_at_pipe=stop_at_pipe)
        while self._match("OP", "^"):
            rhs = self._parse_bitand(stop_at_pipe=stop_at_pipe)
            lhs = f"{lhs} ^ {rhs}"
        return lhs

    def _parse_bitand(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_shift(stop_at_pipe=stop_at_pipe)
        while self._match("OP", "&"):
            rhs = self._parse_shift(stop_at_pipe=stop_at_pipe)
            lhs = f"{lhs} & {rhs}"
        return lhs

    def _parse_shift(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_add(stop_at_pipe=stop_at_pipe)
        while True:
            op = self._match("OP", "<<") or self._match("OP", ">>")
            if op is None:
                break
            rhs = self._parse_add(stop_at_pipe=stop_at_pipe)
            lhs = f"{lhs} {op.text} {rhs}"
        return lhs

    def _parse_add(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_mul(stop_at_pipe=stop_at_pipe)
        while True:
            op = self._match("OP", "+") or self._match("OP", "-")
            if op is None:
                break
            rhs = self._parse_mul(stop_at_pipe=stop_at_pipe)
            lhs = f"{lhs} {op.text} {rhs}"
        return lhs

    def _parse_mul(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_unary(stop_at_pipe=stop_at_pipe)
        while True:
            tok = self._peek()
            if tok is not None and tok.kind == "OP" and tok.text in ("*", "/", "//", "%", "@"):
                self._pos += 1
                rhs = self._parse_unary(stop_at_pipe=stop_at_pipe)
                lhs = f"{lhs} {tok.text} {rhs}"
            else:
                break
        return lhs

    def _parse_unary(self, *, stop_at_pipe: bool) -> str:
        tok = self._peek()
        if tok is not None and tok.kind == "OP" and tok.text in ("+", "-", "~"):
            self._pos += 1
            inner = self._parse_unary(stop_at_pipe=stop_at_pipe)
            return f"{tok.text}{inner}"
        return self._parse_power(stop_at_pipe=stop_at_pipe)

    def _parse_power(self, *, stop_at_pipe: bool) -> str:
        lhs = self._parse_cast(stop_at_pipe=stop_at_pipe)
        if self._match("OP", "**"):
            rhs = self._parse_unary(stop_at_pipe=stop_at_pipe)
            return f"{lhs} ** {rhs}"
        return lhs

    def _parse_cast(self, *, stop_at_pipe: bool) -> str:
        start = self._pos
        expr = self._parse_postfix(stop_at_pipe=stop_at_pipe)
        while self._match("IDENT", "as"):
            target = self._match("IDENT")
            if target is None:
                raise _UnsupportedContractError("expected type after 'as'")
            if target.text == "real":
                expr = f"_leesh_as_real({expr})"
            elif target.text == "int":
                expr = f"int({expr})"
            else:
                raise _UnsupportedContractError(f"unsupported cast target: {target.text}")
            self._cast_span = (start, self._pos)
        return expr

    def _parse_postfix(self, *, stop_at_pipe: bool) -> str:
        expr = self._parse_primary()
        while True:
            if self._match("DOT"):
                tok = self._peek()
                if tok is None:
                    raise _UnsupportedContractError("expected attribute after '.'")
                if tok.kind == "NUMBER" and tok.text.isdigit():
                    self._pos += 1
                    expr = f"({expr})[{tok.text}]"
                    continue
                if tok.kind != "IDENT":
                    raise _UnsupportedContractError("expected identifier after '.'")
                self._pos += 1
                name = tok.text
                if name == "None?":
                    expr = f"(({expr}) is None)"
                elif name == "Some?":
                    expr = f"(({expr}) is not None)"
                elif name == "Ok?":
                    expr = f"_leesh_is_ok({expr})"
                elif name == "Err?":
                    expr = f"_leesh_is_err({expr})"
                elif name.endswith("?"):
                    type_name = name[:-1]
                    if not type_name or not type_name[0].isupper():
                        raise _UnsupportedContractError(f"unsupported discriminator: {name}")
                    expr = f"_leesh_is_variant({expr}, {type_name!r}, _leesh_globals)"
                elif name == "value":
                    if self._peek_is("LPAREN"):
                        expr = f"{expr}.value"
                    else:
                        expr = f"_leesh_opt_value({expr})"
                elif name == "Keys":
                    expr = f"_leesh_keys({expr})"
                else:
                    expr = f"{expr}.{name}"
                continue

            if self._match("LPAREN"):
                args, has_special, is_gen = self._parse_call_args()
                if expr == "implies" and not is_gen and not has_special and len(args) == 2:
                    expr = f"((not ({args[0]})) or ({args[1]}))"
                elif expr == "PyFloorDiv" and not is_gen and not has_special and len(args) == 2:
                    expr = f"(({args[0]}) // ({args[1]}))"
                else:
                    expr = f"{expr}({', '.join(args)})"
                continue

            if self._match("LBRACKET"):
                idx_expr = self._parse_subscript()
                if not self._match("RBRACKET"):
                    raise _UnsupportedContractError("expected ']'")
                expr = f"{expr}[{idx_expr}]"
                continue

            break
        return expr

    def _parse_call_args(self) -> tuple[list[str], bool, bool]:
        args: list[str] = []
        has_special = False
        if self._match("RPAREN"):
            return args, False, False
        while True:
            if self._match("OP", "**"):
                has_special = True
                val = self._parse_expr(stop_at_pipe=False)
                args.append(f"**{val}")
            elif self._match("OP", "*"):
                has_special = True
                val = self._parse_expr(stop_at_pipe=False)
                args.append(f"*{val}")
            else:
                tok = self._peek()
                nxt = self._peek(1)
                if (
                    tok is not None
                    and tok.kind == "IDENT"
                    and nxt is not None
                    and nxt.kind == "OP"
                    and nxt.text == "="
                ):
                    has_special = True
                    self._pos += 2
                    val = self._parse_expr(stop_at_pipe=False)
                    args.append(f"{tok.text}={val}")
                else:
                    first = self._parse_expr(stop_at_pipe=False)
                    if not args and self._peek_is("IDENT", "for"):
                        comp = self._parse_comp_clauses()
                        if not self._match("RPAREN"):
                            raise _UnsupportedContractError("expected ')' after generator")
                        return [f"{first} {comp}"], False, True
                    args.append(first)
            if self._match("COMMA"):
                if self._match("RPAREN"):
                    break
                continue
            if self._match("RPAREN"):
                break
            raise _UnsupportedContractError("expected ',' or ')' in call")
        return args, has_special, False

    def _parse_subscript(self) -> str:
        items: list[str] = []
        while True:
            items.append(self._parse_slice_or_expr())
            if not self._match("COMMA"):
                break
            if self._peek_is("RBRACKET"):
                break
        return ", ".join(items)

    def _parse_slice_or_expr(self) -> str:
        parts: list[str] = []
        if self._peek_is("COLON"):
            parts.append("")
        else:
            parts.append(self._parse_expr(stop_at_pipe=False))
        while self._match("COLON"):
            tok = self._peek()
            if tok is None or tok.kind in ("COLON", "COMMA", "RBRACKET"):
                parts.append("")
            else:
                parts.append(self._parse_expr(stop_at_pipe=False))
        return ":".join(parts)

    def _parse_comp_clauses(self) -> str:
        clauses: list[str] = []
        while self._match("IDENT", "for"):
            targets: list[str] = []
            while True:
                t = self._match("IDENT")
                if t is None:
                    raise _UnsupportedContractError("expected target in comprehension")
                targets.append(t.text)
                if not self._match("COMMA"):
                    break
            if not self._match("IDENT", "in"):
                raise _UnsupportedContractError("expected 'in' in comprehension")
            iter_expr = self._parse_or(stop_at_pipe=False)
            clause = f"for {', '.join(targets)} in {iter_expr}"
            while self._match("IDENT", "if"):
                cond = self._parse_or(stop_at_pipe=False)
                clause += f" if {cond}"
            clauses.append(clause)
        return " ".join(clauses)

    def _parse_primary(self) -> str:
        tok = self._peek()
        if tok is None:
            raise _UnsupportedContractError("unexpected end of expression")

        if tok.kind == "PIPE":
            self._pos += 1
            inner = self._parse_expr(stop_at_pipe=True)
            if not self._match("PIPE"):
                raise _UnsupportedContractError("unclosed '|...|' length expression")
            return f"len({inner})"

        if tok.kind == "LPAREN":
            self._pos += 1
            if self._match("RPAREN"):
                return "()"
            inner_start = self._pos
            first = self._parse_expr(stop_at_pipe=False)
            inner_end = self._pos
            if self._match("IDENT", "as"):
                target = self._match("IDENT")
                if target is None or not self._match("RPAREN"):
                    raise _UnsupportedContractError("invalid parenthesized cast")
                if target.text == "real":
                    return f"_leesh_as_real({first})"
                if target.text == "int":
                    return f"int({first})"
                raise _UnsupportedContractError(f"unsupported cast target: {target.text}")
            if self._peek_is("IDENT", "for"):
                comp = self._parse_comp_clauses()
                if not self._match("RPAREN"):
                    raise _UnsupportedContractError("expected ')'")
                return f"({first} {comp})"
            if self._match("COMMA"):
                elems = [first]
                if not self._match("RPAREN"):
                    while True:
                        elems.append(self._parse_expr(stop_at_pipe=False))
                        if self._match("COMMA"):
                            if self._match("RPAREN"):
                                break
                            continue
                        if self._match("RPAREN"):
                            break
                        raise _UnsupportedContractError("expected ')' in tuple")
                if len(elems) == 1:
                    return f"({elems[0]},)"
                return f"({', '.join(elems)})"
            if not self._match("RPAREN"):
                raise _UnsupportedContractError("expected ')'")
            if self._cast_span == (inner_start, inner_end):
                return first
            return f"({first})"

        if tok.kind == "LBRACKET":
            self._pos += 1
            if self._match("RBRACKET"):
                return "[]"
            first = self._parse_expr(stop_at_pipe=False)
            if self._peek_is("IDENT", "for"):
                comp = self._parse_comp_clauses()
                if not self._match("RBRACKET"):
                    raise _UnsupportedContractError("expected ']'")
                return f"[{first} {comp}]"
            elems = [first]
            while self._match("COMMA"):
                if self._peek_is("RBRACKET"):
                    break
                elems.append(self._parse_expr(stop_at_pipe=False))
            if not self._match("RBRACKET"):
                raise _UnsupportedContractError("expected ']'")
            return f"[{', '.join(elems)}]"

        if tok.kind == "LBRACE":
            self._pos += 1
            if self._match("RBRACE"):
                return "{}"
            first = self._parse_expr(stop_at_pipe=False)
            if self._match("COLON"):
                val = self._parse_expr(stop_at_pipe=False)
                if self._peek_is("IDENT", "for"):
                    comp = self._parse_comp_clauses()
                    if not self._match("RBRACE"):
                        raise _UnsupportedContractError("expected '}'")
                    return f"{{{first}: {val} {comp}}}"
                pairs = [f"{first}: {val}"]
                while self._match("COMMA"):
                    if self._peek_is("RBRACE"):
                        break
                    k = self._parse_expr(stop_at_pipe=False)
                    if not self._match("COLON"):
                        raise _UnsupportedContractError("expected ':' in dict")
                    v = self._parse_expr(stop_at_pipe=False)
                    pairs.append(f"{k}: {v}")
                if not self._match("RBRACE"):
                    raise _UnsupportedContractError("expected '}'")
                return "{" + ", ".join(pairs) + "}"
            if self._peek_is("IDENT", "for"):
                comp = self._parse_comp_clauses()
                if not self._match("RBRACE"):
                    raise _UnsupportedContractError("expected '}'")
                return f"{{{first} {comp}}}"
            elems = [first]
            while self._match("COMMA"):
                if self._peek_is("RBRACE"):
                    break
                elems.append(self._parse_expr(stop_at_pipe=False))
            if not self._match("RBRACE"):
                raise _UnsupportedContractError("expected '}'")
            return "{" + ", ".join(elems) + "}"

        if tok.kind == "IDENT":
            self._pos += 1
            if tok.text == "this":
                return "self"
            if tok.text == "true":
                return "True"
            if tok.text == "false":
                return "False"
            if tok.text == "null":
                return "None"
            if tok.text.endswith("?"):
                raise _UnsupportedContractError("bare discriminator")
            return tok.text

        if tok.kind in ("NUMBER", "STR"):
            self._pos += 1
            return tok.text

        raise _UnsupportedContractError(f"unexpected token: {tok.text}")


def translate_contract_to_python(clause: str) -> str | None:
    """Translate a #@ requires / #@ ensures clause to a valid Python expression, or None."""
    stripped = clause.strip()
    if not stripped:
        return None
    tokens = _tokenize_contract(stripped)
    if not tokens or _has_dafny_only_constructs(tokens):
        return None
    try:
        translated = _ContractParser(tokens).parse_full()
    except _UnsupportedContractError:
        return None
    try:
        ast.parse(translated, mode="eval")
    except SyntaxError:
        return None
    return translated


# ---------------------------------------------------------------------------
# Clause compilation and runtime evaluation
# ---------------------------------------------------------------------------


_DIRECT_CALL_NAMES = frozenset(
    {
        "_leesh_iff",
        "_leesh_is_ok",
        "_leesh_is_err",
        "_leesh_is_variant",
        "_leesh_opt_value",
        "_leesh_unwrap_option",
        "_leesh_attr_value",
        "_leesh_opt_value_attr",
        "_leesh_as_real",
        "_leesh_decimal",
        "_leesh_int",
        "_leesh_keys",
        "_leesh_getattr",
        "_leesh_eq",
        "_leesh_cmp",
        "_leesh_call",
        "all",
        "any",
        "len",
        "range",
        "int",
        "float",
        "bool",
        "str",
        "Decimal",
    }
)


@dataclass(frozen=True, slots=True)
class _OptContext:
    optional_names: frozenset[str] = frozenset()
    non_optional_names: frozenset[str] = frozenset()
    optional_elem_names: frozenset[str] = frozenset()
    non_optional_elem_names: frozenset[str] = frozenset()
    uses_result_box: bool = False
    return_is_optional: bool = False


def _dafny_param_aliases(param_name: str) -> tuple[str, ...]:
    aliases: list[str] = []
    if param_name.startswith("_"):
        aliases.append(f"py{param_name}")
    elif param_name in _DAFNY_RESERVED_WORDS:
        aliases.append(f"{param_name}_")
    return tuple(aliases)


def _extract_opt_context(
    fn: Callable[..., Any],
    sig: inspect.Signature | None,
    module_globals: dict[str, Any],
    *,
    uses_result_box: bool,
    method_kind: Literal["function", "method", "classmethod", "staticmethod"] = "function",
) -> _OptContext:
    anns = _get_safe_annotations(fn)
    optional_names: set[str] = set()
    non_optional_names: set[str] = set()
    optional_elem_names: set[str] = set()
    non_optional_elem_names: set[str] = set()

    for param_name, ann in anns.items():
        if param_name == "return":
            continue
        names_for_param = (param_name, *_dafny_param_aliases(param_name))
        opt = _is_optional_annotation(ann, module_globals)
        if opt is True:
            optional_names.update(names_for_param)
        elif opt is False:
            non_optional_names.update(names_for_param)
        elem_opt = _is_container_elem_optional(ann, module_globals)
        if elem_opt is True:
            optional_elem_names.update(names_for_param)
        elif elem_opt is False:
            non_optional_elem_names.update(names_for_param)

    if method_kind in ("method", "classmethod") and sig is not None:
        params = list(sig.parameters.keys())
        if params:
            first_name = params[0]
            if first_name not in optional_names and first_name not in non_optional_names:
                non_optional_names.add(first_name)

    return_is_optional = False
    if "return" in anns:
        ret_ann = anns["return"]
        ret_opt = _is_optional_annotation(ret_ann, module_globals)
        return_is_optional = ret_opt is True
        if not uses_result_box:
            optional_names.discard("result")
            non_optional_names.discard("result")
            optional_elem_names.discard("result")
            non_optional_elem_names.discard("result")
            if ret_opt is True:
                optional_names.add("result")
            elif ret_opt is False:
                non_optional_names.add("result")
            ret_elem_opt = _is_container_elem_optional(ret_ann, module_globals)
            if ret_elem_opt is True:
                optional_elem_names.add("result")
            elif ret_elem_opt is False:
                non_optional_elem_names.add("result")

    return _OptContext(
        optional_names=frozenset(optional_names),
        non_optional_names=frozenset(non_optional_names),
        optional_elem_names=frozenset(optional_elem_names),
        non_optional_elem_names=frozenset(non_optional_elem_names),
        uses_result_box=uses_result_box,
        return_is_optional=return_is_optional,
    )


def _collect_target_names(target: ast.AST) -> set[str]:
    if isinstance(target, ast.Name):
        return {target.id}
    if isinstance(target, (ast.Tuple, ast.List)):
        out: set[str] = set()
        for elt in target.elts:
            out.update(_collect_target_names(elt))
        return out
    if isinstance(target, ast.Starred):
        return _collect_target_names(target.value)
    return set()


def _build_single_compare(op: ast.cmpop, lhs: ast.expr, rhs: ast.expr) -> ast.expr:
    if isinstance(op, ast.Eq):
        return ast.Call(
            func=ast.Name(id="_leesh_eq", ctx=ast.Load()),
            args=[lhs, rhs],
            keywords=[],
        )
    if isinstance(op, ast.NotEq):
        return ast.UnaryOp(
            op=ast.Not(),
            operand=ast.Call(
                func=ast.Name(id="_leesh_eq", ctx=ast.Load()),
                args=[lhs, rhs],
                keywords=[],
            ),
        )
    op_str: str | None = None
    if isinstance(op, ast.Lt):
        op_str = "<"
    elif isinstance(op, ast.LtE):
        op_str = "<="
    elif isinstance(op, ast.Gt):
        op_str = ">"
    elif isinstance(op, ast.GtE):
        op_str = ">="
    if op_str is not None:
        return ast.Call(
            func=ast.Name(id="_leesh_cmp", ctx=ast.Load()),
            args=[ast.Constant(value=op_str), lhs, rhs],
            keywords=[],
        )
    return ast.Compare(left=lhs, ops=[op], comparators=[rhs])


def _is_opt_value_call(node: ast.AST) -> bool:
    return (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "_leesh_opt_value"
        and len(node.args) == 1
        and not node.keywords
    )


def _rewrite_runtime_expr(node: ast.expr, ctx: _OptContext) -> ast.expr:
    rewritten = _rewrite_runtime_node(node, ctx)
    assert isinstance(rewritten, ast.expr)
    return rewritten


def _rewrite_runtime_node(node: ast.AST, ctx: _OptContext | None = None) -> ast.AST:
    if ctx is None:
        ctx = _OptContext()
    if isinstance(node, (ast.GeneratorExp, ast.ListComp, ast.SetComp, ast.DictComp)):
        cur_ctx = ctx
        for gen in node.generators:
            orig_iter = gen.iter
            gen.iter = _rewrite_runtime_expr(gen.iter, cur_ctx)
            bound = _collect_target_names(gen.target)
            opt_names = set(cur_ctx.optional_names) - bound
            non_opt_names = set(cur_ctx.non_optional_names) - bound
            opt_elem_names = set(cur_ctx.optional_elem_names) - bound
            non_opt_elem_names = set(cur_ctx.non_optional_elem_names) - bound
            if isinstance(gen.target, ast.Name) and isinstance(orig_iter, ast.Name):
                if orig_iter.id in cur_ctx.optional_elem_names:
                    opt_names.add(gen.target.id)
                elif orig_iter.id in cur_ctx.non_optional_elem_names:
                    non_opt_names.add(gen.target.id)
            cur_ctx = _OptContext(
                optional_names=frozenset(opt_names),
                non_optional_names=frozenset(non_opt_names),
                optional_elem_names=frozenset(opt_elem_names),
                non_optional_elem_names=frozenset(non_opt_elem_names),
                uses_result_box=cur_ctx.uses_result_box,
                return_is_optional=cur_ctx.return_is_optional,
            )
            gen.ifs = [_rewrite_runtime_expr(cond, cur_ctx) for cond in gen.ifs]
        if isinstance(node, ast.DictComp):
            node.key = _rewrite_runtime_expr(node.key, cur_ctx)
            node.value = _rewrite_runtime_expr(node.value, cur_ctx)
        else:
            node.elt = _rewrite_runtime_expr(node.elt, cur_ctx)
        return node

    if (
        isinstance(node, ast.Call)
        and isinstance(node.func, ast.Name)
        and node.func.id == "_leesh_is_variant"
        and node.args
        and _is_opt_value_call(node.args[0])
    ):
        opt_call = node.args[0]
        assert isinstance(opt_call, ast.Call)
        rewritten_inner = _rewrite_runtime_expr(opt_call.args[0], ctx)
        node.args[0] = ast.Call(
            func=ast.Name(id="_leesh_unwrap_option", ctx=ast.Load()),
            args=[rewritten_inner],
            keywords=[],
        )
        for idx in range(1, len(node.args)):
            node.args[idx] = _rewrite_runtime_expr(node.args[idx], ctx)
        for kw in node.keywords:
            kw.value = _rewrite_runtime_expr(kw.value, ctx)
        return node

    if _is_opt_value_call(node):
        assert isinstance(node, ast.Call)
        arg = node.args[0]
        if isinstance(arg, ast.Name):
            if (ctx.uses_result_box and arg.id == "result") or arg.id in ctx.optional_names:
                helper = "_leesh_unwrap_option"
            elif arg.id in ctx.non_optional_names:
                helper = "_leesh_attr_value"
            else:
                helper = "_leesh_opt_value"
            return ast.Call(
                func=ast.Name(id=helper, ctx=ast.Load()),
                args=[arg],
                keywords=[],
            )
        if isinstance(arg, ast.Attribute) and isinstance(arg.ctx, ast.Load):
            rewritten_obj = _rewrite_runtime_expr(arg.value, ctx)
            return ast.Call(
                func=ast.Name(id="_leesh_opt_value_attr", ctx=ast.Load()),
                args=[
                    rewritten_obj,
                    ast.Constant(value=arg.attr),
                    ast.Name(id="_leesh_globals", ctx=ast.Load()),
                ],
                keywords=[],
            )
        if _is_opt_value_call(arg):
            assert isinstance(arg, ast.Call)
            inner = arg.args[0]
            rewritten_arg = _rewrite_runtime_expr(arg, ctx)
            if (
                ctx.uses_result_box
                and ctx.return_is_optional
                and isinstance(inner, ast.Name)
                and inner.id == "result"
            ):
                helper = "_leesh_unwrap_option"
            else:
                helper = "_leesh_attr_value"
            return ast.Call(
                func=ast.Name(id=helper, ctx=ast.Load()),
                args=[rewritten_arg],
                keywords=[],
            )
        if (
            isinstance(arg, ast.Subscript)
            and isinstance(arg.value, ast.Name)
            and not isinstance(arg.slice, ast.Slice)
        ):
            cname = arg.value.id
            rewritten_arg = _rewrite_runtime_expr(arg, ctx)
            if cname in ctx.optional_elem_names:
                helper = "_leesh_unwrap_option"
            elif cname in ctx.non_optional_elem_names:
                helper = "_leesh_attr_value"
            else:
                helper = "_leesh_opt_value"
            return ast.Call(
                func=ast.Name(id=helper, ctx=ast.Load()),
                args=[rewritten_arg],
                keywords=[],
            )
        rewritten_arg = _rewrite_runtime_expr(arg, ctx)
        return ast.Call(
            func=ast.Name(id="_leesh_opt_value", ctx=ast.Load()),
            args=[rewritten_arg],
            keywords=[],
        )

    for field_name, value in ast.iter_fields(node):
        if isinstance(value, ast.AST):
            setattr(node, field_name, _rewrite_runtime_node(value, ctx))
        elif isinstance(value, list):
            for idx, item in enumerate(value):
                if isinstance(item, ast.AST):
                    value[idx] = _rewrite_runtime_node(item, ctx)

    if isinstance(node, ast.Attribute) and isinstance(node.ctx, ast.Load):
        return ast.Call(
            func=ast.Name(id="_leesh_getattr", ctx=ast.Load()),
            args=[node.value, ast.Constant(value=node.attr)],
            keywords=[],
        )

    if isinstance(node, ast.Call):
        if isinstance(node.func, ast.Name):
            if node.func.id == "Decimal":
                return ast.Call(
                    func=ast.Name(id="_leesh_decimal", ctx=ast.Load()),
                    args=node.args,
                    keywords=node.keywords,
                )
            if node.func.id == "int":
                return ast.Call(
                    func=ast.Name(id="_leesh_int", ctx=ast.Load()),
                    args=node.args,
                    keywords=node.keywords,
                )
            if node.func.id in _DIRECT_CALL_NAMES:
                return node
        return ast.Call(
            func=ast.Name(id="_leesh_call", ctx=ast.Load()),
            args=[node.func, *node.args],
            keywords=node.keywords,
        )

    if isinstance(node, ast.Compare):
        if len(node.ops) == 1:
            return _build_single_compare(node.ops[0], node.left, node.comparators[0])
        pairs: list[ast.expr] = []
        cur = node.left
        for op, rhs in zip(node.ops, node.comparators, strict=True):
            pairs.append(_build_single_compare(op, copy.deepcopy(cur), rhs))
            cur = rhs
        return ast.BoolOp(op=ast.And(), values=pairs)

    return node


def _decimalize_ast(node: ast.AST) -> None:
    for field_name, value in ast.iter_fields(node):
        if isinstance(value, ast.Constant) and isinstance(value.value, float):
            setattr(
                node,
                field_name,
                ast.Call(
                    func=ast.Name(id="Decimal", ctx=ast.Load()),
                    args=[ast.Constant(value=repr(value.value))],
                    keywords=[],
                ),
            )
        elif isinstance(value, ast.AST):
            _decimalize_ast(value)
        elif isinstance(value, list):
            for idx, item in enumerate(value):
                if isinstance(item, ast.Constant) and isinstance(item.value, float):
                    value[idx] = ast.Call(
                        func=ast.Name(id="Decimal", ctx=ast.Load()),
                        args=[ast.Constant(value=repr(item.value))],
                        keywords=[],
                    )
                elif isinstance(item, ast.AST):
                    _decimalize_ast(item)


def _compile_clauses(
    clauses: Sequence[ContractClause],
    file_path: str,
    opt_ctx: _OptContext | None = None,
) -> tuple[_CompiledClause, ...]:
    active_ctx = opt_ctx if opt_ctx is not None else _OptContext()
    compiled: list[_CompiledClause] = []
    for clause in clauses:
        if clause.python_expr is None:
            compiled.append(_CompiledClause(clause=clause, code=None, decimal_code=None))
            continue
        try:
            tree = ast.parse(clause.python_expr, filename=file_path, mode="eval")
            _rewrite_runtime_node(tree, active_ctx)
            ast.fix_missing_locations(tree)
            code = compile(tree, f"{file_path}:{clause.line}", "eval")
            dec_tree = copy.deepcopy(tree)
            _decimalize_ast(dec_tree)
            ast.fix_missing_locations(dec_tree)
            decimal_code = compile(dec_tree, f"{file_path}:{clause.line}", "eval")
        except (SyntaxError, ValueError) as exc:
            compiled.append(
                _CompiledClause(
                    clause=clause,
                    code=None,
                    decimal_code=None,
                    compile_error=f"{type(exc).__name__}: {exc}",
                )
            )
            continue
        compiled.append(_CompiledClause(clause=clause, code=code, decimal_code=decimal_code))
    return tuple(compiled)


def _has_decimal_or_float(values: Sequence[Any]) -> tuple[bool, bool]:
    has_dec = False
    has_flt = False
    for val in values:
        unwrapped = val.value if isinstance(val, _ResultBox) and val.is_ok else val
        if isinstance(unwrapped, Decimal):
            has_dec = True
        elif isinstance(unwrapped, float):
            has_flt = True
    return has_dec, has_flt


def _format_details(
    arguments: dict[str, Any], result_value: Any = None, has_result: bool = False
) -> str:
    parts: list[str] = []
    for name, val in arguments.items():
        if name in ("self", "cls"):
            continue
        parts.append(f"{name}={val!r}")
    if has_result:
        if isinstance(result_value, _ResultBox):
            if result_value.is_ok:
                parts.append(f"result=Ok({result_value.value!r})")
            else:
                parts.append(f"result=Err({result_value.error!r})")
        else:
            parts.append(f"result={result_value!r}")
    return ", ".join(parts)


def _bind_dafny_param_aliases(env: dict[str, Any], arguments: dict[str, Any]) -> None:
    """Bind Dafny-renamed parameter names (e.g. result_, old_, py_foo) to pre-call values."""
    for name, val in arguments.items():
        env[name] = val
        for alias in _dafny_param_aliases(name):
            if alias not in arguments:
                env[alias] = val


def _is_called_in_expr(name: str, text: str) -> bool:
    name_len = len(name)
    text_len = len(text)
    start = 0
    while True:
        idx = text.find(name, start)
        if idx < 0:
            return False
        before_ok = idx == 0 or not (text[idx - 1].isalnum() or text[idx - 1] == "_")
        after = idx + name_len
        after_ident_ok = after >= text_len or not (text[after].isalnum() or text[after] == "_")
        if before_ok and after_ident_ok:
            cursor = after
            while cursor < text_len and text[cursor].isspace():
                cursor += 1
            if cursor < text_len and text[cursor] == "(":
                return True
        start = idx + 1


def _is_sidecar_helper_name(
    missing_name: str | None,
    clause_raw: str,
    spec_names: frozenset[str],
) -> bool:
    if not missing_name:
        return False
    if missing_name in spec_names:
        return True
    return missing_name[0].isupper() and _is_called_in_expr(missing_name, clause_raw)


def _record_skip(
    stats: RuntimeStats,
    *,
    category: Literal["static-only", "eval-error"],
    contract: CallableContracts,
    clause: ContractClause,
    reason: str,
) -> None:
    if category == "static-only":
        stats.static_only_skipped += 1
    else:
        stats.eval_error_skipped += 1
    compact_raw = " ".join(clause.raw.split())
    key = (
        f"[{category}] {contract.file_path}:{clause.line} "
        f"({contract.qualname}): {compact_raw} — {reason}"
    )
    stats.skip_details[key] = stats.skip_details.get(key, 0) + 1


def _record_name_error_skip(
    stats: RuntimeStats,
    *,
    exc: NameError,
    contract: CallableContracts,
    clause: ContractClause,
) -> None:
    missing_name = exc.name
    if _is_sidecar_helper_name(missing_name, clause.raw, contract.spec_names):
        _record_skip(
            stats,
            category="static-only",
            contract=contract,
            clause=clause,
            reason=f"sidecar helper {missing_name!r}",
        )
    else:
        _record_skip(
            stats,
            category="eval-error",
            contract=contract,
            clause=clause,
            reason=f"NameError: {exc}",
        )


def _eval_compiled_clause(
    item: _CompiledClause,
    *,
    contract: CallableContracts,
    module_globals: dict[str, Any],
    arguments: dict[str, Any],
    has_result: bool,
    result_value: Any,
    stats: RuntimeStats,
) -> bool | None:
    """Evaluate a compiled clause; return None if static-only / eval-error skipped."""
    if item.code is None or item.decimal_code is None:
        if item.compile_error is not None:
            _record_skip(
                stats,
                category="eval-error",
                contract=contract,
                clause=item.clause,
                reason=f"compile error: {item.compile_error}",
            )
        else:
            _record_skip(
                stats,
                category="static-only",
                contract=contract,
                clause=item.clause,
                reason="static-only Dafny construct",
            )
        return None

    check_vals = list(arguments.values())
    if has_result:
        check_vals.append(result_value)
    has_dec, has_flt = _has_decimal_or_float(check_vals)
    prefer_decimal = has_dec and not has_flt
    time_unit_us = contract.time_unit_us

    env: dict[str, Any] = {"Decimal": Decimal}
    env.update(module_globals)
    _bind_dafny_param_aliases(env, arguments)
    if has_result:
        env["result"] = result_value
    env["_leesh_globals"] = module_globals
    env["_leesh_iff"] = _leesh_iff
    env["_leesh_is_ok"] = _leesh_is_ok
    env["_leesh_is_err"] = _leesh_is_err
    env["_leesh_is_variant"] = _leesh_is_variant
    env["_leesh_opt_value"] = _leesh_opt_value
    env["_leesh_unwrap_option"] = _leesh_unwrap_option
    env["_leesh_attr_value"] = _leesh_attr_value
    env["_leesh_opt_value_attr"] = _leesh_opt_value_attr
    if prefer_decimal:
        env["_leesh_as_real"] = (
            _leesh_as_real_decimal_us if time_unit_us else _leesh_as_real_decimal
        )
    else:
        env["_leesh_as_real"] = _leesh_as_real_us if time_unit_us else _leesh_as_real
    env["_leesh_decimal"] = _leesh_decimal_us if time_unit_us else _leesh_decimal
    env["_leesh_int"] = _leesh_int_us if time_unit_us else _leesh_int
    env["_leesh_keys"] = _leesh_keys
    env["_leesh_getattr"] = _leesh_getattr
    env["_leesh_call"] = _leesh_call
    env["_leesh_eq"] = _leesh_eq_us if time_unit_us else _leesh_eq
    env["_leesh_cmp"] = _leesh_cmp_us if time_unit_us else _leesh_cmp

    code = item.decimal_code if prefer_decimal else item.code
    eval_token = _IN_CONTRACT_EVAL.set(True)
    try:
        try:
            outcome = eval(code, env)
        except NameError as exc:
            _record_name_error_skip(stats, exc=exc, contract=contract, clause=item.clause)
            return None
        except TypeError as exc:
            msg = str(exc)
            if not prefer_decimal and "Decimal" in msg and "float" in msg:
                env["_leesh_as_real"] = (
                    _leesh_as_real_decimal_us if time_unit_us else _leesh_as_real_decimal
                )
                try:
                    outcome = eval(item.decimal_code, env)
                except NameError as dec_name_exc:
                    _record_name_error_skip(
                        stats, exc=dec_name_exc, contract=contract, clause=item.clause
                    )
                    return None
                except TypeError as dec_exc:
                    dec_msg = str(dec_exc)
                    if "datetime." in dec_msg and ("'int'" in dec_msg or "'float'" in dec_msg):
                        _record_skip(
                            stats,
                            category="eval-error",
                            contract=contract,
                            clause=item.clause,
                            reason=f"TypeError: {dec_exc}",
                        )
                        return None
                    raise
            elif "datetime." in msg and ("'int'" in msg or "'float'" in msg):
                _record_skip(
                    stats,
                    category="eval-error",
                    contract=contract,
                    clause=item.clause,
                    reason=f"TypeError: {exc}",
                )
                return None
            else:
                raise
    finally:
        _IN_CONTRACT_EVAL.reset(eval_token)

    if item.clause.kind == "requires":
        stats.requires_checked += 1
    else:
        stats.ensures_checked += 1
    return bool(outcome)


# ---------------------------------------------------------------------------
# Callable and module wrapping
# ---------------------------------------------------------------------------


def _excluded_err_exception_types(contract: CallableContracts) -> tuple[type[BaseException], ...]:
    """Return exception types that must NOT be boxed as Result.Err for this callable."""
    contract_text = " ".join(c.raw for c in contract.ensures)
    return tuple(
        exc_type
        for exc_type in _UNBOXABLE_BUG_EXCEPTIONS
        if exc_type is ContractViolationError or exc_type.__name__ not in contract_text
    )


def _is_boxable_err_exception(
    exc: BaseException,
    excluded: tuple[type[BaseException], ...],
) -> bool:
    return isinstance(exc, Exception) and not isinstance(exc, excluded)


def _record_violation(stats: RuntimeStats, err: ContractViolationError) -> None:
    stats.violations += 1
    stats.violation_messages.append(str(err))


def _record_wrapped_function(stats: RuntimeStats, contract: CallableContracts) -> None:
    stats.functions_wrapped += 1
    stats.wrapped_function_keys.add(f"{contract.file_path}:{contract.qualname}:{contract.def_line}")


def _func_def_line(fn: Callable[..., Any] | None) -> int | None:
    if fn is None:
        return None
    unwrapped = inspect.unwrap(fn)
    try:
        code = unwrapped.__code__
    except AttributeError:
        return None
    return int(code.co_firstlineno)


def _matches_func_lines(fn: Callable[..., Any] | None, contract: CallableContracts) -> bool:
    lineno = _func_def_line(fn)
    if lineno is None:
        return False
    lo = contract.first_dec_line if contract.first_dec_line > 0 else contract.def_line
    return lo <= lineno <= contract.def_line


def wrap_callable_contracts(
    fn: Callable[..., Any],
    contract: CallableContracts,
    module_globals: dict[str, Any],
    *,
    stats: RuntimeStats | None = None,
    strict_requires: bool = False,
) -> Callable[..., Any]:
    """Wrap a single function with runtime #@ requires and #@ ensures checks."""
    return _wrap_callable_contracts(
        fn,
        contract,
        module_globals,
        stats=stats,
        strict_requires=strict_requires,
        method_kind="function",
    )


def _wrap_callable_contracts(
    fn: Callable[..., Any],
    contract: CallableContracts,
    module_globals: dict[str, Any],
    *,
    stats: RuntimeStats | None = None,
    strict_requires: bool = False,
    method_kind: Literal["function", "method", "classmethod", "staticmethod"] = "function",
) -> Callable[..., Any]:
    if _is_wrapped(fn):
        return fn

    active_stats = stats if stats is not None else get_runtime_stats()
    uses_result_box = contract.uses_result_box
    has_err_ensures = contract.has_err_ensures
    excluded_err_types = _excluded_err_exception_types(contract) if uses_result_box else ()

    try:
        sig = inspect.signature(fn)
    except (TypeError, ValueError):
        sig = None

    opt_ctx = _extract_opt_context(
        fn,
        sig,
        module_globals,
        uses_result_box=uses_result_box,
        method_kind=method_kind,
    )
    compiled_req = _compile_clauses(contract.requires, contract.file_path, opt_ctx)
    compiled_ens = _compile_clauses(contract.ensures, contract.file_path, opt_ctx)

    def _bind_args(args: tuple[Any, ...], kwargs: dict[str, Any]) -> dict[str, Any] | None:
        if sig is None:
            return None
        try:
            bound = sig.bind(*args, **kwargs)
            bound.apply_defaults()
        except TypeError:
            return None
        return dict(bound.arguments)

    def _check_requires(arguments: dict[str, Any]) -> bool:
        """Check requires clauses; return False when a violation is explicitly allowed."""
        for item in compiled_req:
            ok = _eval_compiled_clause(
                item,
                contract=contract,
                module_globals=module_globals,
                arguments=arguments,
                has_result=False,
                result_value=None,
                stats=active_stats,
            )
            if ok is False:
                if _ALLOW_REQUIRES_VIOLATION.get():
                    return False
                if not strict_requires and has_err_ensures:
                    return True
                err = ContractViolationError(
                    kind="requires",
                    callable_name=contract.qualname,
                    file_path=contract.file_path,
                    line=item.clause.line,
                    clause=item.clause.raw,
                    details=_format_details(arguments),
                )
                _record_violation(active_stats, err)
                raise err
        return True

    def _check_ensures(arguments: dict[str, Any], result_obj: Any) -> None:
        for item in compiled_ens:
            ok = _eval_compiled_clause(
                item,
                contract=contract,
                module_globals=module_globals,
                arguments=arguments,
                has_result=True,
                result_value=result_obj,
                stats=active_stats,
            )
            if ok is False:
                err = ContractViolationError(
                    kind="ensures",
                    callable_name=contract.qualname,
                    file_path=contract.file_path,
                    line=item.clause.line,
                    clause=item.clause.raw,
                    details=_format_details(arguments, result_obj, has_result=True),
                )
                _record_violation(active_stats, err)
                raise err

    if inspect.iscoroutinefunction(fn):

        @functools.wraps(fn)
        async def _async_wrapper(*args: Any, **kwargs: Any) -> Any:
            if _IN_CONTRACT_EVAL.get():
                return await fn(*args, **kwargs)
            arguments = _bind_args(args, kwargs)
            if arguments is None:
                return await fn(*args, **kwargs)
            active_stats.calls_checked += 1
            preconditions_ok = _check_requires(arguments)
            ensures_arguments = (
                _snapshot_arguments(arguments) if preconditions_ok and compiled_ens else arguments
            )
            try:
                raw_result = await fn(*args, **kwargs)
            except ContractViolationError:
                raise
            except BaseException as exc:
                if (
                    preconditions_ok
                    and uses_result_box
                    and _is_boxable_err_exception(exc, excluded_err_types)
                ):
                    _check_ensures(ensures_arguments, _ResultBox(is_ok=False, error=exc))
                raise
            if preconditions_ok and compiled_ens:
                result_obj = (
                    _ResultBox(is_ok=True, value=raw_result) if uses_result_box else raw_result
                )
                _check_ensures(ensures_arguments, result_obj)
            return raw_result

        wrapped: Callable[..., Any] = _async_wrapper
    else:

        @functools.wraps(fn)
        def _sync_wrapper(*args: Any, **kwargs: Any) -> Any:
            if _IN_CONTRACT_EVAL.get():
                return fn(*args, **kwargs)
            arguments = _bind_args(args, kwargs)
            if arguments is None:
                return fn(*args, **kwargs)
            active_stats.calls_checked += 1
            preconditions_ok = _check_requires(arguments)
            ensures_arguments = (
                _snapshot_arguments(arguments) if preconditions_ok and compiled_ens else arguments
            )
            try:
                raw_result = fn(*args, **kwargs)
            except ContractViolationError:
                raise
            except BaseException as exc:
                if (
                    preconditions_ok
                    and uses_result_box
                    and _is_boxable_err_exception(exc, excluded_err_types)
                ):
                    _check_ensures(ensures_arguments, _ResultBox(is_ok=False, error=exc))
                raise
            if preconditions_ok and compiled_ens:
                result_obj = (
                    _ResultBox(is_ok=True, value=raw_result) if uses_result_box else raw_result
                )
                _check_ensures(ensures_arguments, result_obj)
            return raw_result

        wrapped = _sync_wrapper

    wrapped.__dict__["_leesh_verify_wrapped"] = True
    wrapped.__dict__["_leesh_verify_original"] = fn
    return wrapped


def wrap_module_contracts(
    module: types.ModuleType,
    *,
    stats: RuntimeStats | None = None,
    strict_requires: bool = False,
    include_assume_pure: bool = False,
    source: str | None = None,
) -> int:
    """Wrap all verified callables in `module` with runtime contract checks.

    Returns the number of callables newly wrapped (idempotent on repeated calls).
    """
    filename = module.__dict__.get("__file__") or module.__dict__.get("__name__") or "<module>"
    if source is None:
        if not filename or not str(filename).endswith(".py"):
            return 0
        try:
            source = Path(filename).read_text(encoding="utf-8")
        except OSError:
            return 0

    contracts = _extract_module_contract_list(
        source,
        str(filename),
        include_assume_pure=include_assume_pure,
    )
    if not contracts:
        return 0

    active_stats = stats if stats is not None else get_runtime_stats()
    module_globals = module.__dict__
    newly_wrapped = 0

    for contract in contracts:
        qualname = contract.qualname
        if not contract.requires and not contract.ensures:
            continue
        if "." not in qualname:
            target = module_globals.get(qualname)
            if callable(target) and not isinstance(target, type):
                if _is_wrapped(target):
                    continue
                wrapped = wrap_callable_contracts(
                    target,
                    contract,
                    module_globals,
                    stats=active_stats,
                    strict_requires=strict_requires,
                )
                setattr(module, qualname, wrapped)
                _record_wrapped_function(active_stats, contract)
                newly_wrapped += 1
            continue

        parts = qualname.split(".")
        owner: Any = module
        for cls_name in parts[:-1]:
            owner = owner.__dict__.get(cls_name)
            if owner is None:
                break
        if owner is None or not isinstance(owner, type):
            continue

        attr_name = parts[-1]
        raw = owner.__dict__.get(attr_name)
        if raw is None:
            continue

        if isinstance(raw, classmethod):
            orig = raw.__func__
            if _is_wrapped(orig):
                continue
            wrapped = _wrap_callable_contracts(
                orig,
                contract,
                module_globals,
                stats=active_stats,
                strict_requires=strict_requires,
                method_kind="classmethod",
            )
            setattr(owner, attr_name, classmethod(wrapped))
            _record_wrapped_function(active_stats, contract)
            newly_wrapped += 1
        elif isinstance(raw, staticmethod):
            orig = raw.__func__
            if _is_wrapped(orig):
                continue
            wrapped = _wrap_callable_contracts(
                orig,
                contract,
                module_globals,
                stats=active_stats,
                strict_requires=strict_requires,
                method_kind="staticmethod",
            )
            setattr(owner, attr_name, staticmethod(wrapped))
            _record_wrapped_function(active_stats, contract)
            newly_wrapped += 1
        elif isinstance(raw, property):
            target_role: Literal["getter", "setter", "deleter"] | None = None
            if _matches_func_lines(raw.fset, contract) or (
                contract.property_role == "setter" and raw.fset is not None
            ):
                target_role = "setter"
            elif _matches_func_lines(raw.fdel, contract) or (
                contract.property_role == "deleter" and raw.fdel is not None
            ):
                target_role = "deleter"
            elif _matches_func_lines(raw.fget, contract) or (
                contract.property_role in ("getter", "none") and raw.fget is not None
            ):
                target_role = "getter"

            if target_role == "setter":
                fset = raw.fset
                if fset is None or _is_wrapped(fset):
                    continue
                wrapped = _wrap_callable_contracts(
                    fset,
                    contract,
                    module_globals,
                    stats=active_stats,
                    strict_requires=strict_requires,
                    method_kind="method",
                )
                setattr(owner, attr_name, property(raw.fget, wrapped, raw.fdel, raw.__doc__))
                _record_wrapped_function(active_stats, contract)
                newly_wrapped += 1
            elif target_role == "deleter":
                fdel = raw.fdel
                if fdel is None or _is_wrapped(fdel):
                    continue
                wrapped = _wrap_callable_contracts(
                    fdel,
                    contract,
                    module_globals,
                    stats=active_stats,
                    strict_requires=strict_requires,
                    method_kind="method",
                )
                setattr(owner, attr_name, property(raw.fget, raw.fset, wrapped, raw.__doc__))
                _record_wrapped_function(active_stats, contract)
                newly_wrapped += 1
            elif target_role == "getter":
                fget = raw.fget
                if fget is None or _is_wrapped(fget):
                    continue
                wrapped = _wrap_callable_contracts(
                    fget,
                    contract,
                    module_globals,
                    stats=active_stats,
                    strict_requires=strict_requires,
                    method_kind="method",
                )
                setattr(owner, attr_name, property(wrapped, raw.fset, raw.fdel, raw.__doc__))
                _record_wrapped_function(active_stats, contract)
                newly_wrapped += 1
        elif callable(raw):
            if _is_wrapped(raw):
                continue
            wrapped = _wrap_callable_contracts(
                raw,
                contract,
                module_globals,
                stats=active_stats,
                strict_requires=strict_requires,
                method_kind="method",
            )
            setattr(owner, attr_name, wrapped)
            _record_wrapped_function(active_stats, contract)
            newly_wrapped += 1

    return newly_wrapped


# ---------------------------------------------------------------------------
# Import hook for automatic module wrapping under --leesh-verify
# ---------------------------------------------------------------------------


def _is_within_root(path: Path, root: Path) -> bool:
    try:
        path.relative_to(root)
    except ValueError:
        return False
    return True


def _file_may_have_contracts(path: Path) -> bool:
    try:
        text = path.read_text(encoding="utf-8")
    except OSError:
        return False
    return "#@" in text or "# @" in text


class _VerifyWrappingLoader:
    """Duck-typed importlib loader wrapper that instruments modules post-exec."""

    def __init__(
        self,
        inner: Any,
        *,
        stats: RuntimeStats,
        strict_requires: bool,
        include_assume_pure: bool = False,
    ) -> None:
        self._inner = inner
        self._stats = stats
        self._strict_requires = strict_requires
        self._include_assume_pure = include_assume_pure

    def create_module(self, spec: Any) -> Any:
        try:
            create = self._inner.create_module
        except AttributeError:
            return None
        return create(spec)

    def exec_module(self, module: types.ModuleType) -> None:
        self._inner.exec_module(module)
        wrap_module_contracts(
            module,
            stats=self._stats,
            strict_requires=self._strict_requires,
            include_assume_pure=self._include_assume_pure,
        )

    def __getattr__(self, name: str) -> Any:
        return getattr(self._inner, name)


class _VerifyMetaPathFinder:
    """Duck-typed sys.meta_path finder wrapping #@ verify modules under root."""

    def __init__(
        self,
        root: Path,
        *,
        stats: RuntimeStats,
        strict_requires: bool,
        include_assume_pure: bool = False,
    ) -> None:
        self._root = root
        self._stats = stats
        self._strict_requires = strict_requires
        self._include_assume_pure = include_assume_pure
        self._in_find: set[str] = set()
        self._self_path = Path(__file__).resolve()

    def find_spec(
        self,
        fullname: str,
        path: Sequence[str] | None,
        target: types.ModuleType | None = None,
    ) -> Any:
        if fullname in self._in_find:
            return None
        self._in_find.add(fullname)
        spec: Any = None
        try:
            for finder in list(sys.meta_path):
                if finder is self:
                    continue
                try:
                    find_spec = finder.find_spec
                except AttributeError:
                    continue
                spec = find_spec(fullname, path, target)
                if spec is not None:
                    break
        finally:
            self._in_find.discard(fullname)

        if spec is None or spec.loader is None or not spec.origin:
            return None
        origin = str(spec.origin)
        if not origin.endswith(".py"):
            return None
        try:
            origin_path = Path(origin).resolve()
        except OSError:
            return None
        if origin_path == self._self_path or not _is_within_root(origin_path, self._root):
            return None
        if not _file_may_have_contracts(origin_path):
            return None
        if isinstance(spec.loader, _VerifyWrappingLoader):
            return spec
        loader: Any = _VerifyWrappingLoader(
            spec.loader,
            stats=self._stats,
            strict_requires=self._strict_requires,
            include_assume_pure=self._include_assume_pure,
        )
        spec.loader = loader
        return spec


# ---------------------------------------------------------------------------
# Pytest plugin hooks (zero runtime dependency on pytest)
# ---------------------------------------------------------------------------


def _optional_hook(fn: Callable[..., Any]) -> Callable[..., Any]:
    """Mark a pytest hook as optional without importing pytest/pluggy."""
    fn.__dict__["pytest_impl"] = {
        "wrapper": False,
        "hookwrapper": False,
        "optionalhook": True,
        "tryfirst": False,
        "trylast": False,
        "specname": None,
    }
    return fn


def _tests_failed_exitstatus(exitstatus: Any) -> Any:
    if isinstance(exitstatus, Enum):
        try:
            return type(exitstatus)(1)
        except ValueError:
            return 1
    return 1


def _serialize_stats(stats: RuntimeStats) -> dict[str, Any]:
    return {
        "calls_checked": stats.calls_checked,
        "functions_wrapped": stats.functions_wrapped,
        "requires_checked": stats.requires_checked,
        "ensures_checked": stats.ensures_checked,
        "static_only_skipped": stats.static_only_skipped,
        "eval_error_skipped": stats.eval_error_skipped,
        "violations": stats.violations,
        "violation_messages": list(stats.violation_messages),
        "skip_details": dict(stats.skip_details),
        "wrapped_function_keys": sorted(stats.wrapped_function_keys),
    }


def _merge_stats(target: RuntimeStats, payload: Mapping[str, Any]) -> None:
    target.calls_checked += int(payload.get("calls_checked", 0))
    target.requires_checked += int(payload.get("requires_checked", 0))
    target.ensures_checked += int(payload.get("ensures_checked", 0))
    target.static_only_skipped += int(payload.get("static_only_skipped", 0))
    target.eval_error_skipped += int(payload.get("eval_error_skipped", 0))
    target.violations += int(payload.get("violations", 0))
    msgs = payload.get("violation_messages")
    if isinstance(msgs, list):
        target.violation_messages.extend(str(m) for m in msgs)
    skips = payload.get("skip_details")
    if isinstance(skips, Mapping):
        for key, count in skips.items():
            key_str = str(key)
            target.skip_details[key_str] = target.skip_details.get(key_str, 0) + int(count)
    fn_keys = payload.get("wrapped_function_keys")
    if isinstance(fn_keys, list) and fn_keys:
        target.wrapped_function_keys.update(str(k) for k in fn_keys)
        target.functions_wrapped = max(target.functions_wrapped, len(target.wrapped_function_keys))
    else:
        target.functions_wrapped += int(payload.get("functions_wrapped", 0))


def pytest_addoption(parser: Any) -> None:
    """Register --leesh-verify CLI options."""
    group = parser.getgroup("leesh-verify", "leesh runtime contract verification")
    group.addoption(
        "--leesh-verify",
        action="store_true",
        default=False,
        help="Check #@ requires / #@ ensures contracts at runtime during tests.",
    )
    group.addoption(
        "--leesh-verify-root",
        action="store",
        default=None,
        help="Root directory to scan for #@ verify Python modules (defaults to pytest rootpath).",
    )
    group.addoption(
        "--leesh-verify-strict-requires",
        action="store_true",
        default=False,
        help="Fail on requires violations even for functions with result.Err? ensures clauses.",
    )
    group.addoption(
        "--leesh-verify-assume-pure",
        action="store_true",
        default=False,
        help="Also wrap #@ assume_pure functions that declare #@ ensures clauses.",
    )
    group.addoption(
        "--leesh-verify-report-skips",
        action="store_true",
        default=False,
        help="List skipped runtime contract clauses and reasons in the terminal summary.",
    )
    group.addoption(
        "--leesh-verify-min-coverage",
        action="store",
        type=int,
        default=0,
        help="Fail the pytest session if fewer than N runtime contract calls are checked.",
    )


def pytest_configure(config: Any) -> None:
    """Register marker and, when --leesh-verify is enabled, install contract wrappers."""
    config.addinivalue_line(
        "markers",
        "leesh_allow_requires_violation: allow #@ requires contract violations in this test",
    )
    if not config.getoption("--leesh-verify", default=False):
        _SESSION.active = False
        return

    opt_root = config.getoption("--leesh-verify-root", default=None)
    root = Path(opt_root).resolve() if opt_root else Path(str(config.rootpath)).resolve()
    strict_requires = bool(config.getoption("--leesh-verify-strict-requires", default=False))
    include_assume_pure = bool(config.getoption("--leesh-verify-assume-pure", default=False))
    report_skips = bool(config.getoption("--leesh-verify-report-skips", default=False))
    raw_min_cov = config.getoption("--leesh-verify-min-coverage", default=0)
    min_coverage = max(0, int(raw_min_cov)) if raw_min_cov else 0
    stats = RuntimeStats()

    _SESSION.active = True
    _SESSION.stats = stats
    _SESSION.strict_requires = strict_requires
    _SESSION.include_assume_pure = include_assume_pure
    _SESSION.report_skips = report_skips
    _SESSION.min_coverage = min_coverage
    _SESSION.swallowed_violations = False
    _SESSION.min_coverage_failed = False
    _SESSION.xdist_workers_merged = 0

    finder = _VerifyMetaPathFinder(
        root,
        stats=stats,
        strict_requires=strict_requires,
        include_assume_pure=include_assume_pure,
    )
    _SESSION.finder = finder
    sys.meta_path.insert(0, finder)

    self_path = Path(__file__).resolve()
    for module in list(sys.modules.values()):
        if not isinstance(module, types.ModuleType):
            continue
        mod_file = module.__dict__.get("__file__")
        if not mod_file or not str(mod_file).endswith(".py"):
            continue
        try:
            mod_path = Path(mod_file).resolve()
        except OSError:
            continue
        if mod_path == self_path or not _is_within_root(mod_path, root):
            continue
        if _file_may_have_contracts(mod_path):
            wrap_module_contracts(
                module,
                stats=stats,
                strict_requires=strict_requires,
                include_assume_pure=include_assume_pure,
            )


def pytest_unconfigure(config: Any) -> None:
    """Clean up sys.meta_path hook after pytest finishes."""
    del config
    finder = _SESSION.finder
    if finder is not None:
        while finder in sys.meta_path:
            sys.meta_path.remove(finder)
        _SESSION.finder = None
    _SESSION.test_tokens.clear()
    _SESSION.active = False
    _SESSION.include_assume_pure = False
    _SESSION.report_skips = False
    _SESSION.min_coverage = 0
    _SESSION.swallowed_violations = False
    _SESSION.min_coverage_failed = False
    _SESSION.xdist_workers_merged = 0


def pytest_runtest_setup(item: Any) -> None:
    """Track @pytest.mark.leesh_allow_requires_violation for the current test."""
    if not _SESSION.active:
        return
    allow = item.get_closest_marker("leesh_allow_requires_violation") is not None
    _SESSION.test_tokens[id(item)] = _ALLOW_REQUIRES_VIOLATION.set(allow)


def pytest_runtest_teardown(item: Any) -> None:
    """Restore per-test requires-violation flag after each test."""
    token = _SESSION.test_tokens.pop(id(item), None)
    if token is not None:
        _ALLOW_REQUIRES_VIOLATION.reset(token)


@_optional_hook
def pytest_configure_node(node: Any) -> None:
    """Propagate --leesh-verify active marker to pytest-xdist workers."""
    if not _SESSION.active:
        return
    try:
        workerinput = node.workerinput
    except AttributeError:
        return
    if isinstance(workerinput, dict):
        workerinput["leesh_verify_active"] = True


@_optional_hook
def pytest_testnodedown(node: Any, error: Any) -> None:
    """Aggregate runtime contract stats reported by each pytest-xdist worker."""
    del error
    if _SESSION.stats is None:
        return
    try:
        workeroutput = node.workeroutput
    except AttributeError:
        return
    if not isinstance(workeroutput, Mapping):
        return
    payload = workeroutput.get("leesh_verify_stats")
    if isinstance(payload, Mapping):
        _merge_stats(_SESSION.stats, payload)
        _SESSION.xdist_workers_merged += 1


def pytest_sessionfinish(session: Any, exitstatus: Any) -> None:
    """Publish worker stats and enforce swallowed-violation / min-coverage gates."""
    config = session.config
    if not config.getoption("--leesh-verify", default=False) or _SESSION.stats is None:
        return
    stats = _SESSION.stats
    is_worker = "workerinput" in config.__dict__ or "workeroutput" in config.__dict__
    if is_worker:
        workeroutput = config.__dict__.get("workeroutput")
        if isinstance(workeroutput, dict):
            workeroutput["leesh_verify_stats"] = _serialize_stats(stats)
        if stats.violations > 0 and int(exitstatus) == 0:
            session.exitstatus = _tests_failed_exitstatus(exitstatus)
        return

    if stats.violations > 0 and int(exitstatus) == 0:
        _SESSION.swallowed_violations = True
        session.exitstatus = _tests_failed_exitstatus(exitstatus)

    if _SESSION.min_coverage > 0 and stats.calls_checked < _SESSION.min_coverage:
        _SESSION.min_coverage_failed = True
        if int(session.exitstatus) == 0:
            session.exitstatus = _tests_failed_exitstatus(session.exitstatus)


def pytest_terminal_summary(terminalreporter: Any, exitstatus: Any, config: Any) -> None:
    """Print runtime contract checking summary when --leesh-verify is enabled."""
    del exitstatus
    if not config.getoption("--leesh-verify", default=False) or _SESSION.stats is None:
        return
    if "workerinput" in config.__dict__:
        return
    stats = _SESSION.stats
    try:
        numprocesses = config.getoption("numprocesses", default=None)
    except (ValueError, KeyError):
        numprocesses = None
    if (
        numprocesses
        and _SESSION.xdist_workers_merged == 0
        and not _SESSION.min_coverage_failed
        and not _SESSION.swallowed_violations
        and stats.calls_checked == 0
        and stats.functions_wrapped == 0
        and stats.violations == 0
    ):
        return
    terminalreporter.write_sep("=", "leesh runtime contracts")
    terminalreporter.write_line(
        f"leesh runtime contracts: {stats.calls_checked} call(s) checked across "
        f"{stats.functions_wrapped} function(s) "
        f"({stats.requires_checked} requires, {stats.ensures_checked} ensures; "
        f"{stats.static_only_skipped} static-only clause(s) skipped, "
        f"{stats.eval_error_skipped} eval-error skipped; "
        f"{stats.violations} violation(s))"
    )
    report_skips = _SESSION.report_skips or bool(
        config.getoption("--leesh-verify-report-skips", default=False)
    )
    if report_skips and stats.skip_details:
        terminalreporter.write_line("leesh skipped clauses:")
        for desc, count in sorted(stats.skip_details.items()):
            terminalreporter.write_line(f"  - {desc} ({count}x)")
    if _SESSION.swallowed_violations:
        terminalreporter.write_line(
            f"leesh runtime contracts: FAILURE — {stats.violations} contract violation(s) "
            "occurred despite passing test exit status (swallowed ContractViolationError):"
        )
        for msg in stats.violation_messages:
            terminalreporter.write_line(f"  - {msg}")
    if _SESSION.min_coverage_failed:
        terminalreporter.write_line(
            f"leesh runtime contracts: FAILURE — minimum coverage not met "
            f"({stats.calls_checked} call(s) checked < required {_SESSION.min_coverage})"
        )
