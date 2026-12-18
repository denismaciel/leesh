from __future__ import annotations

import json

import pytest
from conftest import ManifestError, Project

CORE = "src/example/domains/orders/core.py"
MODEL = "src/example/domains/orders/model.py"
PORTS = "src/example/domains/orders/ports.py"
SERVICE = "src/example/domains/orders/service.py"
ADAPTER = "src/example/domains/orders/persistence/repository.py"
ROUTER = "src/example/app/routers/orders.py"
MAIN = "src/example/app/main.py"
SCHEMA = "src/example/app/schemas.py"
UNIT_TEST = "tests/test_orders.py"


def _enable_dead_code(project: Project, extra: str = "") -> None:
    project.manifest(f"[workspace]\ndead_code = true\n{extra}")


def test_dead_code_is_opt_in_by_default(project: Project) -> None:
    project.write({CORE: "def unused(x: int) -> int:\n    return x\n"})
    assert project.codes(CORE) == []

    cli = project.run("check", "--dead-code", "--format", "json")
    assert cli.returncode == 1
    codes = [f["code"] for f in json.loads(cli.stdout)["findings"]]
    assert "LIT510" in codes


def test_cast_uses_quoted_types_but_not_ordinary_strings(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from typing import cast as narrow\n"
                "from typing_extensions import cast\n"
                "class User: pass\n"
                "class Config: pass\n"
                "class Unused: pass\n"
                "class Other: pass\n"
                "def convert(label, value): return value\n"
                "print(narrow('list[User]', []), cast('Config', 'Unused'), convert('Other', 1))\n"
            ),
        }
    )
    unused = {f.target for f in project.findings(MAIN) if f.code == "LIT511"}
    assert unused == {"Unused", "Other"}


def test_lit501_forbids_opaque_dispatch_outside_boundary_and_test(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.domains.orders.service import run\n"
                "def start() -> object:\n"
                "    return run(object(), 'x')\n"
                "start()\n"
            ),
            SERVICE: (
                "import importlib\n"
                "def run(obj: object, name: str) -> object:\n"
                "    _ = importlib.import_module(name)\n"
                "    _ = obj.__dict__\n"
                "    return getattr(obj, name)\n"
                "def __getattr__(name: str) -> object:\n"
                "    return name\n"
            ),
        }
    )
    codes = project.codes(SERVICE)
    assert codes.count("LIT501") == 4

    # Literal getattr is allowed, and boundary/test modules are exempt from LIT501.
    project.write(
        {
            MAIN: (
                "import importlib\n"
                "from example.domains.orders.service import run\n"
                "def boot(name: str) -> object:\n"
                "    return importlib.import_module(name)\n"
                "run(boot('math'))\n"
            ),
            SERVICE: "def run(obj: object) -> object:\n    return getattr(obj, 'pi')\n",
        }
    )
    assert "LIT501" not in project.codes(MAIN)
    assert "LIT501" not in project.codes(SERVICE)


def test_lit502_forbids_star_imports_and_dynamic_all(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.domains.orders.core import *\n__all__ = ['a']\n__all__ += ['b']\n"
            ),
            CORE: "__all__ = [x for x in ['a']]\n",
        }
    )
    assert project.codes(MAIN).count("LIT502") == 2
    assert "LIT502" in project.codes(CORE)

    # Static literal __all__ is clean.
    project.write(
        {
            MAIN: (
                "from example.domains.orders.core import helper\n__all__ = ['helper']\nhelper()\n"
            ),
            CORE: "__all__ = ('helper',)\ndef helper() -> int:\n    return 1\n",
        }
    )
    assert "LIT502" not in project.codes(MAIN)
    assert "LIT502" not in project.codes(CORE)


def test_lit503_flags_untyped_receiver_in_shell_adapter_router(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: ("from example.domains.orders.service import run\nrun(object(), 1)\n"),
            SERVICE: (
                "def run(repo, count) -> object:\n    _ = count + 1\n    return repo.save()\n"
            ),
        }
    )
    findings = [f for f in project.findings(SERVICE) if f.code == "LIT503"]
    assert len(findings) == 1
    assert "'repo'" in findings[0].message


def test_lit510_and_lit511_two_pass_prod_vs_test_and_dead_islands(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: ("from example.domains.orders.core import live_fn\nlive_fn(1)\n"),
            CORE: (
                "def live_fn(x: int) -> int:\n"
                "    return x + 1\n"
                "def island_a(x: int) -> int:\n"
                "    return island_b(x)\n"
                "def island_b(x: int) -> int:\n"
                "    return island_a(x)\n"
                "def test_only_fn(x: int) -> int:\n"
                "    return x * 2\n"
            ),
            "src/example/domains/orders/policy.py": (
                "def only_tested(x: int) -> int:\n    return x\n"
            ),
            "src/example/domains/orders/event.py": (
                "def totally_dead(x: int) -> int:\n    return x\n"
            ),
            "tests/helpers_unused.py": "def never_used() -> int:\n    return 1\n",
            UNIT_TEST: (
                "from example.domains.orders.core import test_only_fn\n"
                "from example.domains.orders.policy import only_tested\n"
                "def test_stuff() -> None:\n"
                "    assert test_only_fn(2) == 4\n"
                "    assert only_tested(3) == 3\n"
            ),
        }
    )
    findings = project.findings()
    by_file = {(f.filename, f.code): f.message for f in findings if f.code.startswith("LIT5")}

    assert "only imported by tests" in by_file[("src/example/domains/orders/policy.py", "LIT510")]
    assert (
        "unreachable from production entrypoints"
        in by_file[("src/example/domains/orders/event.py", "LIT510")]
    )
    assert "unreachable from any test" in by_file[("tests/helpers_unused.py", "LIT510")]

    core_msgs = [f.message for f in findings if f.filename == CORE and f.code == "LIT511"]
    assert any("'island_a'" in m for m in core_msgs)
    assert any("'island_b'" in m for m in core_msgs)
    assert any("'test_only_fn' (only referenced by tests)" in m for m in core_msgs)
    assert not any("'live_fn'" in m for m in core_msgs)


def test_lit511_server_reexport_vs_library_root_init(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: "from example.domains.orders import used_fn\nused_fn(1)\n",
            "src/example/domains/orders/__init__.py": (
                "from example.domains.orders.core import unused_fn, used_fn\n"
                "__all__ = ['used_fn', 'unused_fn']\n"
            ),
            CORE: (
                "def used_fn(x: int) -> int:\n    return x\n"
                "def unused_fn(x: int) -> int:\n    return x\n"
            ),
        }
    )
    init_msgs = [
        f.message
        for f in project.findings("src/example/domains/orders/__init__.py")
        if f.code == "LIT511"
    ]
    assert any("unused re-export 'unused_fn'" in m for m in init_msgs)
    core_msgs = [f.message for f in project.findings(CORE) if f.code == "LIT511"]
    assert any("unused function 'unused_fn'" in m for m in core_msgs)

    # In a library package, root __init__.py __all__ keeps exported symbols alive.
    project.manifest('[workspace]\nkind = "library"\ndead_code = true\n')
    project.write(
        {
            "src/example/__init__.py": (
                "from example.domains.orders.core import used_fn\n__all__ = ['used_fn']\n"
            ),
            CORE: "def used_fn(x: int) -> int:\n    return x\n",
        }
    )
    assert [f for f in project.findings(CORE) if f.code.startswith("LIT5")] == []


def test_lit511_registration_vs_transparent_decorators(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: "from example.app.routers import orders\n_ = orders.router\n",
            ROUTER: (
                "from functools import lru_cache\n"
                "class Router:\n"
                "    def get(self, path: str):\n"
                "        return lambda fn: fn\n"
                "router = Router()\n"
                "@router.get('/orders')\n"
                "def list_orders() -> list[int]:\n"
                "    return []\n"
                "@lru_cache(maxsize=8)\n"
                "def dead_cached(x: int) -> int:\n"
                "    return x\n"
            ),
        }
    )
    router_511 = [f.message for f in project.findings(ROUTER) if f.code == "LIT511"]
    assert any("'dead_cached'" in m for m in router_511)
    assert not any("'list_orders'" in m for m in router_511)


def test_lit512_structural_protocol_dispatch_without_subclassing(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.domains.orders.persistence.repository import PgOrderRepo\n"
                "from example.domains.orders.service import OrderService\n"
                "svc = OrderService(PgOrderRepo())\n"
                "svc.place('o1')\n"
            ),
            PORTS: (
                "from typing import Protocol\n"
                "class OrderRepo(Protocol):\n"
                "    def save(self, order_id: str) -> None: ...\n"
                "    def archive(self, order_id: str) -> None: ...\n"
            ),
            SERVICE: (
                "from example.domains.orders.ports import OrderRepo\n"
                "class OrderService:\n"
                "    def __init__(self, repo: OrderRepo) -> None:\n"
                "        self._repo = repo\n"
                "    def place(self, order_id: str) -> None:\n"
                "        self._repo.save(order_id)\n"
            ),
            # Note: PgOrderRepo does NOT subclass OrderRepo!
            ADAPTER: (
                "class PgOrderRepo:\n"
                "    def save(self, order_id: str) -> None:\n"
                "        _ = order_id\n"
                "    def archive(self, order_id: str) -> None:\n"
                "        _ = order_id\n"
                "    def stale_helper(self) -> int:\n"
                "        return 42\n"
            ),
        }
    )
    port_512 = [f.message for f in project.findings(PORTS) if f.code == "LIT512"]
    adapter_512 = [f.message for f in project.findings(ADAPTER) if f.code == "LIT512"]

    # `save` is called via OrderRepo -> live on OrderRepo and PgOrderRepo (no subclassing).
    assert not any("save" in m for m in port_512)
    assert not any("save" in m for m in adapter_512)
    # `archive` is never called -> dead on BOTH OrderRepo and PgOrderRepo!
    assert any("OrderRepo.archive" in m for m in port_512)
    assert any("PgOrderRepo.archive" in m for m in adapter_512)
    # Extra uncalled helper on adapter is dead!
    assert any("PgOrderRepo.stale_helper" in m for m in adapter_512)


def test_lit512_chained_async_context_manager_protocol_dispatch(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.domains.orders.service import run\n"
                "from example.domains.orders.persistence.repository import PgUow\n"
                "run(PgUow())\n"
            ),
            PORTS: (
                "from contextlib import AbstractAsyncContextManager\n"
                "from typing import Protocol\n"
                "class Store(Protocol):\n"
                "    async def fetch(self, key: str) -> str: ...\n"
                "class Tx(Protocol):\n"
                "    @property\n"
                "    def store(self) -> Store: ...\n"
                "class Uow(Protocol):\n"
                "    def transaction(self) -> AbstractAsyncContextManager[Tx]: ...\n"
            ),
            SERVICE: (
                "from example.domains.orders.ports import Uow\n"
                "async def run(uow: Uow) -> str:\n"
                "    async with uow.transaction() as tx:\n"
                "        return await tx.store.fetch('k')\n"
            ),
            ADAPTER: (
                "from contextlib import asynccontextmanager\n"
                "from collections.abc import AsyncIterator\n"
                "class PgStore:\n"
                "    async def fetch(self, key: str) -> str:\n"
                "        return key\n"
                "class PgTx:\n"
                "    @property\n"
                "    def store(self) -> PgStore:\n"
                "        return PgStore()\n"
                "class PgUow:\n"
                "    @asynccontextmanager\n"
                "    async def transaction(self) -> AsyncIterator[PgTx]:\n"
                "        yield PgTx()\n"
            ),
        }
    )
    assert [f for f in project.findings(PORTS) if f.code == "LIT512"] == []
    assert [f for f in project.findings(ADAPTER) if f.code == "LIT512"] == []


def test_lit512_pydantic_exempt_vs_pure_core_dataclass_fields(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.app.schemas import WirePayload\n"
                "from example.domains.orders.model import InternalOrder, ExportedOrder\n"
                "from example.domains.orders.core import summarize\n"
                "p = WirePayload(id='1', external_extra='ok')\n"
                "_ = p.id\n"
                "summarize(InternalOrder(id='1', unread_flag=2))\n"
                "def api_handler() -> ExportedOrder:\n"
                "    return ExportedOrder(id='1', serialized_only='yes')\n"
                "api_handler()\n"
            ),
            SCHEMA: (
                "from pydantic import BaseModel, field_validator\n"
                "class BaseSchema(BaseModel):\n"
                "    pass\n"
                "class WirePayload(BaseSchema):\n"
                "    id: str\n"
                "    external_extra: str\n"
                "    @field_validator('id')\n"
                "    @classmethod\n"
                "    def check_id(cls, v: str) -> str:\n"
                "        return v\n"
            ),
            MODEL: (
                "from dataclasses import dataclass\n"
                "@dataclass(frozen=True)\n"
                "class InternalOrder:\n"
                "    id: str\n"
                "    unread_flag: int\n"
                "@dataclass(frozen=True)\n"
                "class ExportedOrder:\n"
                "    id: str\n"
                "    serialized_only: str\n"
            ),
            CORE: (
                "from example.domains.orders.model import InternalOrder\n"
                "def summarize(order: InternalOrder) -> str:\n"
                "    return order.id\n"
            ),
        }
    )
    # Pydantic transitive subclass fields & validators are exempt!
    assert [f for f in project.findings(SCHEMA) if f.code == "LIT512"] == []
    # Pure internal core dataclass write-only field is caught; boundary-returned dataclass escapes!
    model_512 = [f.message for f in project.findings(MODEL) if f.code == "LIT512"]
    assert any("InternalOrder.unread_flag" in m for m in model_512)
    assert not any("InternalOrder.id" in m for m in model_512)
    assert not any("ExportedOrder.serialized_only" in m for m in model_512)


def test_lit513_unreachable_code_and_with_suppress_exemption(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.domains.orders.core import dead_after_return, safe_suppress\n"
                "dead_after_return(1)\n"
                "safe_suppress('1')\n"
            ),
            CORE: (
                "from contextlib import suppress\n"
                "def dead_after_return(x: int) -> int:\n"
                "    if False:\n"
                "        return 0\n"
                "    return x\n"
                "    return x + 1\n"
                "def safe_suppress(raw: str) -> int | None:\n"
                "    with suppress(ValueError):\n"
                "        return int(raw)\n"
                "    return None\n"
            ),
        }
    )
    msgs = [f.message for f in project.findings(CORE) if f.code == "LIT513"]
    assert len(msgs) == 2
    assert any("unsatisfiable 'if'" in m for m in msgs)
    assert any("after 'return'" in m for m in msgs)


def test_lit514_unused_parameter_strict_contract_exemptions(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.domains.orders.core import direct_fn, callback_fn, prefixed_fn\n"
                "direct_fn(1, 2)\n"
                "prefixed_fn(1, 2)\n"
                "cb = callback_fn\n"
                "cb(1, 2)\n"
            ),
            CORE: (
                "def direct_fn(used: int, forgotten: int) -> int:\n"
                "    return used + 1\n"
                "def prefixed_fn(used: int, _ignored: int) -> int:\n"
                "    return used + 1\n"
                "def callback_fn(used: int, required_by_caller: int) -> int:\n"
                "    return used + 1\n"
            ),
        }
    )
    msgs = [f.message for f in project.findings(CORE) if f.code == "LIT514"]
    assert msgs == ["unused parameter 'forgotten' in 'direct_fn'"]


def test_dead_code_entrypoints_keep_and_stale_manifest_checks(project: Project) -> None:
    project.write(
        {
            "pyproject.toml": (
                '[project]\nname = "example"\n'
                '[project.scripts]\nexample = "example.domains.orders.service:cli_entry"\n'
            ),
            SERVICE: (
                "def cli_entry() -> int:\n    return 1\ndef cron_hook() -> int:\n    return 2\n"
            ),
        }
    )
    _enable_dead_code(
        project,
        extra=(
            "\n[dead_code]\n"
            'entrypoints = ["example.domains.orders.service:missing_ep"]\n'
            "[[dead_code.keep]]\n"
            'symbols = ["example.domains.orders.service:cron_hook"]\n'
            'reason = "Invoked by systemd timer"\n'
            'review_by = "2020-01-01"\n'
        ),
    )
    findings = project.findings()
    # Both pyproject script `cli_entry` and kept `cron_hook` are live (no LIT511).
    assert [f for f in findings if f.code == "LIT511"] == []
    # Stale entrypoint + expired review_by produce LIT003.
    lit003 = [f.message for f in findings if f.code == "LIT003"]
    assert any("missing_ep" in m for m in lit003)
    assert any("expired" in m for m in lit003)

    # Invalid entrypoint spec is rejected at manifest load.
    _enable_dead_code(project, extra='\n[dead_code]\nentrypoints = ["bad spec!"]\n')
    with pytest.raises(ManifestError, match="invalid module spec"):
        project.load()


def test_dead_code_generator_stub_literal_enum_and_pep695_bounds(project: Project) -> None:
    _enable_dead_code(
        project,
        extra='\n[dead_code]\nentrypoints = ["example.domains.orders.service:_wire"]\n',
    )
    project.write(
        {
            SERVICE: (
                "from collections.abc import AsyncIterator\n"
                "from enum import Enum\n"
                "from typing import Literal\n"
                "from example.domains.orders.core import run_all\n"
                "def main() -> int:\n"
                "    return run_all()\n"
                "async def never_stream() -> AsyncIterator[str]:\n"
                "    raise AssertionError('not called')\n"
                "    yield ''\n"
                "class Mode(Enum):\n"
                "    FAST = 'fast'\n"
                "def takes_mode(mode: Literal[Mode.FAST]) -> str:\n"
                "    return mode.value\n"
                "def _wire() -> object:\n"
                "    return (main, never_stream, takes_mode)\n"
            ),
            CORE: (
                "from typing import Protocol\n"
                "class _Item(Protocol):\n"
                "    @property\n"
                "    def value(self) -> int: ...\n"
                "def pick[T: _Item](items: list[T]) -> int:\n"
                "    return sum(i.value for i in items)\n"
                "def run_all() -> int:\n"
                "    return pick([])\n"
            ),
        }
    )
    findings = project.findings()
    assert [f for f in findings if f.code == "LIT513"] == []
    unused_syms = {f.target for f in findings if f.code == "LIT511"}
    assert "Mode" not in unused_syms
    assert "_Item" not in unused_syms


def _lit512(project: Project, path: str) -> list[str]:
    return [f.message for f in project.findings(path) if f.code == "LIT512"]


def test_lit512_protocol_flow_into_other_protocol_and_concrete_subclass(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.domains.orders.persistence.repository import ConsoleNotifier\n"
                "from example.domains.orders.service import Wiring\n"
                "Wiring(ConsoleNotifier()).run()\n"
            ),
            PORTS: (
                "from typing import Protocol\n"
                "class Notifier(Protocol):\n"
                "    def send(self, text: str) -> None: ...\n"
                "    def close(self) -> None: ...\n"
                "class Sender(Protocol):\n"
                "    def send(self, text: str) -> None: ...\n"
                "class WideNotifier(Protocol):\n"
                "    def send(self, text: str) -> None: ...\n"
                "    def unused_wide(self) -> None: ...\n"
            ),
            SERVICE: (
                "from example.domains.orders.ports import Notifier, Sender, WideNotifier\n"
                "def deliver(sender: Sender) -> None:\n"
                "    sender.send('hi')\n"
                "def keep(wide: WideNotifier) -> WideNotifier:\n"
                "    return wide\n"
                "class Wiring:\n"
                "    def __init__(self, notifier: Notifier) -> None:\n"
                "        self._notifier = notifier\n"
                "    def run(self) -> None:\n"
                "        deliver(self._notifier)\n"
                "        keep(self._notifier)\n"
            ),
            # Explicit subclass of a Protocol is a concrete implementation, not a Protocol.
            ADAPTER: (
                "from example.domains.orders.ports import Notifier\n"
                "class ConsoleNotifier(Notifier):\n"
                "    def send(self, text: str) -> None:\n"
                "        _ = text\n"
                "    def close(self) -> None:\n"
                "        pass\n"
            ),
        }
    )
    ports = _lit512(project, PORTS)
    # `Notifier` values flow into `Sender`, so `Notifier.send` and its implementation are used.
    assert not any("'Notifier.send'" in m for m in ports)
    assert not any("'ConsoleNotifier.send'" in m for m in _lit512(project, ADAPTER))
    # Members no consumer reads stay dead, labelled by what the class is.
    assert "unused protocol method 'Notifier.close'" in ports
    assert "unused protocol method 'WideNotifier.unused_wide'" in ports
    assert "unused method 'ConsoleNotifier.close'" in _lit512(project, ADAPTER)


def test_lit512_receivers_typed_by_bounds_branches_narrowing_and_elements(
    project: Project,
) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.domains.orders import service\n"
                "service.by_bound(object())\n"
                "service.by_typevar(object())\n"
                "service.by_branch(True, object(), object())\n"
                "service.by_isinstance(object())\n"
                "service.by_elements(object())\n"
            ),
            PORTS: (
                "from typing import Protocol, runtime_checkable\n"
                "class Bounded(Protocol):\n"
                "    @property\n"
                "    def bound_attr(self) -> int: ...\n"
                "    @property\n"
                "    def bound_dead(self) -> int: ...\n"
                "class ByTypeVar(Protocol):\n"
                "    def typevar_call(self) -> None: ...\n"
                "class Extractor(Protocol):\n"
                "    def extract(self) -> str: ...\n"
                "@runtime_checkable\n"
                "class Preparable(Protocol):\n"
                "    def prepare(self) -> None: ...\n"
                "class Item(Protocol):\n"
                "    def item_call(self) -> None: ...\n"
                "class Pair(Protocol):\n"
                "    def pair_call(self) -> None: ...\n"
                "class Loader(Protocol):\n"
                "    def load(self) -> list[Item]: ...\n"
                "    def split(self) -> tuple[Item, Pair]: ...\n"
            ),
            SERVICE: (
                "from typing import TypeVar\n"
                "from example.domains.orders.ports import (\n"
                "    Bounded, ByTypeVar, Extractor, Loader, Preparable,\n"
                ")\n"
                "T = TypeVar('T', bound=ByTypeVar)\n"
                "def by_bound[B: Bounded](value: B) -> int:\n"
                "    return value.bound_attr\n"
                "def by_typevar(value: T) -> None:\n"
                "    value.typevar_call()\n"
                "def by_branch(flag: bool, first: Extractor, second: Extractor | None) -> str:\n"
                "    chosen = first if flag else second or first\n"
                "    return chosen.extract()\n"
                "def by_isinstance(runtime: object) -> None:\n"
                "    if isinstance(runtime, Preparable):\n"
                "        runtime.prepare()\n"
                "def by_elements(loader: Loader) -> None:\n"
                "    for item in loader.load():\n"
                "        item.item_call()\n"
                "    first, second = loader.split()\n"
                "    second.pair_call()\n"
            ),
        }
    )
    ports = _lit512(project, PORTS)
    for used in ("bound_attr", "typevar_call", "extract", "prepare", "item_call", "pair_call"):
        assert not any(f".{used}'" in m for m in ports), (used, ports)
    assert ports == ["unused property 'Bounded.bound_dead'"]


def test_lit512_unknown_receiver_matches_protocol_members_only_near_the_protocol(
    project: Project,
) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.domains.orders import core, service\n"
                "service.render([])\n"
                "core.touch([])\n"
            ),
            PORTS: (
                "from typing import Protocol\n"
                "class Row(Protocol):\n"
                "    @property\n"
                "    def label(self) -> str: ...\n"
                "class Other(Protocol):\n"
                "    @property\n"
                "    def caption(self) -> str: ...\n"
                "def rows(items: list[Row]) -> list[Row]:\n"
                "    return items\n"
                "def others(items: list[Other]) -> list[Other]:\n"
                "    return items\n"
            ),
            SERVICE: (
                "from example.domains.orders.ports import Row, rows\n"
                "def render(pairs: list[tuple[int, Row]]) -> list[str]:\n"
                "    _ = rows([])\n"
                "    return [row.label for _, row in pairs]\n"
            ),
            # `caption` is read on an unknown receiver in a module unrelated to `Other`.
            CORE: (
                "from example.domains.orders.ports import others\n"
                "def touch(items: list[object]) -> list[object]:\n"
                "    _ = others([])\n"
                "    return [getattr(i, 'caption') for i in items]\n"
            ),
        }
    )
    ports = _lit512(project, PORTS)
    assert not any("Row.label" in m for m in ports)
    assert "unused property 'Other.caption'" in ports


def test_generated_modules_are_roots_and_never_reported(project: Project) -> None:
    _enable_dead_code(
        project,
        extra='\n[dead_code]\ngenerated = ["src/example/domains/orders/event.py"]\n',
    )
    project.write(
        {
            MAIN: "from example.domains.orders import model, event\n",
            MODEL: (
                '"""Typed handles.\n\nGenerated by scripts/gen.py; do not edit manually.\n"""\n'
                "from example.domains.orders.core import helper\n"
                "class UnusedHandle:\n"
                "    def unused(self) -> int:\n"
                "        return helper()\n"
            ),
            "src/example/domains/orders/event.py": (
                "def configured_generated() -> int:\n    return 1\n"
            ),
            # A docstring that merely mentions generation is not a marker.
            SERVICE: '"""Reports generated by the pipeline."""\ndef dead() -> int:\n    return 1\n',
            CORE: "def helper() -> int:\n    return 1\ndef really_dead() -> int:\n    return 2\n",
        }
    )
    findings = [f for f in project.findings() if f.code.startswith("LIT51")]
    files = {f.filename for f in findings}
    assert MODEL not in files
    assert "src/example/domains/orders/event.py" not in files
    # What generated code uses stays live; the rest is still reported.
    assert {f.target for f in findings if f.filename == CORE} == {"really_dead"}
    assert SERVICE in files


def test_lit511_init_imports_used_by_the_package_itself_are_not_unused_reexports(
    project: Project,
) -> None:
    _enable_dead_code(project)
    init = "src/example/domains/orders/__init__.py"
    project.write(
        {
            MAIN: "from example.domains.orders import ALL\nprint(ALL)\n",
            init: (
                "from collections.abc import Sequence\n"
                "from . import core\n"
                "from example.domains.orders.model import Order, Unused\n"
                "def build(items: Sequence[Order]) -> list[Order]:\n"
                "    return list(items)\n"
                "ALL = (core.VALUE, build)\n"
            ),
            CORE: "VALUE = 1\n",
            MODEL: "class Order:\n    pass\nclass Unused:\n    pass\n",
        }
    )
    msgs = [f.message for f in project.findings(init) if f.code == "LIT511"]
    assert msgs == ["unused re-export 'Unused'"]


def test_lit511_module_reading_its_own_globals_keeps_every_binding(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: "from example.domains.orders import service, core\nprint(service.ALL, core.X)\n",
            SERVICE: (
                "from example.domains.orders.model import registered_field\n"
                "local_field = 'a'\n"
                "ALL = tuple(v for v in tuple(globals().values()) if isinstance(v, str))\n"
            ),
            MODEL: "registered_field = 'b'\nunused_elsewhere = 'c'\n",
            CORE: "X = 1\nunused = 2\n",
        }
    )
    targets = {(f.filename, f.target) for f in project.findings() if f.code == "LIT511"}
    assert targets == {(MODEL, "unused_elsewhere"), (CORE, "unused")}


def test_lit512_third_party_override_hooks_and_orm_schema_are_kept(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.domains.orders.persistence import repository\n"
                "print(repository.Settings, repository.Provider, repository.Base)\n"
            ),
            ADAPTER: (
                "from typing import override\n"
                "from fastmcp import BaseProvider\n"
                "from pydantic_settings import BaseSettings\n"
                "from sqlalchemy import Sequence\n"
                "from sqlalchemy.orm import DeclarativeBase\n"
                "class Settings(BaseSettings):\n"
                "    @classmethod\n"
                "    @override\n"
                "    def settings_customise_sources(cls) -> tuple[object, ...]:\n"
                "        return _sources()\n"
                "def _sources() -> tuple[object, ...]:\n"
                "    return ()\n"
                "class Provider(BaseProvider):\n"
                "    @override\n"
                "    async def _list_tools(self) -> list[str]:\n"
                "        return []\n"
                "    async def _private_helper(self) -> int:\n"
                "        return 1\n"
                "class Base(DeclarativeBase):\n"
                "    pass\n"
                "class AuditRow(Base):\n"
                "    __tablename__ = 'audit'\n"
                "versions = Sequence('versions', metadata=Base.metadata)\n"
                "unused_sequence = Sequence('other')\n"
            ),
        }
    )
    findings = [f for f in project.findings(ADAPTER) if f.code in {"LIT511", "LIT512"}]
    assert {f.target for f in findings} == {"Provider._private_helper", "unused_sequence"}


def test_dead_code_json_reports_test_only_flag_and_reason(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: "from example.domains.orders.core import live\nlive()\n",
            CORE: (
                "def live() -> int:\n    return 1\n"
                "def top_dead() -> int:\n    return leaf_dead()\n"
                "def leaf_dead() -> int:\n    return 2\n"
                "def tested() -> int:\n    return 3\n"
                "# @ verify\n"
                "# @ ensures result == 4\n"
                "def proved() -> int:\n    return 4\n"
            ),
            UNIT_TEST: (
                "from example.domains.orders.core import tested\n"
                "def test_it() -> None:\n    assert tested() == 3\n"
            ),
        }
    )
    cli = project.run("check", "--format", "json")
    by_target = {
        f["target"]: f for f in json.loads(cli.stdout)["findings"] if f["code"] == "LIT511"
    }
    assert by_target["tested"]["test_only"] is True
    assert "tests/test_orders.py" in by_target["tested"]["reason"]
    assert by_target["leaf_dead"]["test_only"] is False
    assert by_target["leaf_dead"]["reason"].startswith("only used by dead code: 'top_dead'")
    assert "reason" not in by_target["top_dead"]
    assert "verification contract" in by_target["proved"]["reason"]


def test_lit512_reflective_and_equality_reads_keep_core_dataclass_fields(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: (
                "from example.app.schemas import SizingOut, build_out, build_any\n"
                "from example.domains.orders.core import run\n"
                "print(build_out, build_any, SizingOut, run)\n"
            ),
            SCHEMA: (
                "from pydantic import BaseModel, ConfigDict\n"
                "from example.domains.orders.model import Sizing\n"
                "class TargetOut(BaseModel):\n"
                "    is_illustrative: bool\n"
                "class CarrierOut(BaseModel):\n"
                "    entered: bool\n"
                "class SizingOut(BaseModel):\n"
                "    target: TargetOut\n"
                "    carrier: CarrierOut\n"
                "class ConfiguredOut(BaseModel):\n"
                "    model_config = ConfigDict(from_attributes=True)\n"
                "    by_config: int\n"
                "def build_out(sizing: Sizing) -> SizingOut:\n"
                "    return SizingOut.model_validate(sizing, from_attributes=True)\n"
                "def build_any(value: object) -> ConfiguredOut:\n"
                "    return ConfiguredOut.model_validate(value)\n"
            ),
            MODEL: (
                "from dataclasses import InitVar, dataclass, field\n"
                "@dataclass(frozen=True)\n"
                "class Target:\n"
                "    is_illustrative: bool\n"
                "    unread: int\n"
                "class Carrier:\n"
                "    @property\n"
                "    def entered(self) -> bool:\n"
                "        return True\n"
                "    @property\n"
                "    def stale(self) -> bool:\n"
                "        return False\n"
                "@dataclass(frozen=True)\n"
                "class Sizing:\n"
                "    target: Target\n"
                "    carrier: Carrier\n"
                "@dataclass(frozen=True)\n"
                "class Other:\n"
                "    by_config: int\n"
                "    never: int\n"
                "@dataclass(frozen=True)\n"
                "class Key:\n"
                "    policy_numbers: tuple[str, ...]\n"
                "@dataclass\n"
                "class WithInit:\n"
                "    raw: InitVar[str]\n"
                "    value: str = field(init=False)\n"
                "    def __post_init__(self, raw: str) -> None:\n"
                "        self.value = raw\n"
            ),
            CORE: (
                "from example.domains.orders.model import (\n"
                "    Carrier, Key, Other, Sizing, Target, WithInit,\n"
                ")\n"
                "def run(rows: dict[Key, int]) -> object:\n"
                "    sizing = Sizing(Target(True, 1), Carrier())\n"
                "    return (sizing, Other(1, 2), rows, WithInit('x').value)\n"
            ),
        }
    )
    targets = {f.target for f in project.findings(MODEL) if f.code == "LIT512"}
    # `SizingOut` reads `target.is_illustrative` and `carrier.entered` from `Sizing` by name;
    # `Other.by_config` is read by name through a `from_attributes` config on an unknown value.
    assert targets == {"Target.unread", "Carrier.stale", "Other.never"}


def test_lit512_generic_alias_arguments_and_serialized_contracts(project: Project) -> None:
    _enable_dead_code(
        project,
        extra='\n[dead_code]\nserialized = ["example.domains.orders.model:Payload"]\n',
    )
    project.write(
        {
            MAIN: "from example.domains.orders.core import run\nprint(run)\n",
            MODEL: (
                "from dataclasses import dataclass\n"
                "class Unset:\n"
                "    pass\n"
                "type FieldUpdate[T] = T | Unset\n"
                "class Details:\n"
                "    def to_json(self) -> dict[str, str]:\n"
                "        return {}\n"
                "    def stale(self) -> int:\n"
                "        return 1\n"
                "@dataclass(frozen=True)\n"
                "class Payload:\n"
                "    kept_for_wire: str\n"
                "@dataclass(frozen=True)\n"
                "class Internal:\n"
                "    write_only: str\n"
            ),
            CORE: (
                "from example.domains.orders.model import Details, FieldUpdate, Internal, Payload,"
                " Unset\n"
                "def run(update: FieldUpdate[Details]) -> object:\n"
                "    if not isinstance(update, Unset):\n"
                "        return update.to_json()\n"
                "    return (Payload('x'), Internal('y'))\n"
            ),
        }
    )
    targets = {f.target for f in project.findings(MODEL) if f.code == "LIT512"}
    assert targets == {"Details.stale", "Internal.write_only"}


def test_text_references_keep_template_attributes_and_dotted_paths(project: Project) -> None:
    _enable_dead_code(
        project,
        extra=('\n[dead_code]\ntext_references = ["**/*.j2", "Makefile"]\n'),
    )
    project.write(
        {
            MAIN: "from example.domains.orders.core import Doc\nprint(Doc)\n",
            CORE: (
                "from dataclasses import dataclass\n"
                "@dataclass(frozen=True)\n"
                "class Doc:\n"
                "    title: str\n"
                "    unused: str\n"
            ),
            "src/example/app/templates/page.html.j2": "<h1>{{ doc.title }}</h1>\n",
            "src/example/domains/orders/reload.py": "class ReloadFilter:\n    pass\n",
            "Makefile": "FILTER := example.domains.orders.reload.ReloadFilter\n",
        }
    )
    findings = [f for f in project.findings() if f.code.startswith("LIT51")]
    assert {f.target for f in findings} == {"Doc.unused"}


def test_lit512_callable_protocols_generic_returns_and_any_cast_fakes(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: "from example.domains.orders.service import run\nprint(run)\n",
            PORTS: (
                "from typing import Protocol\n"
                "class Verifier(Protocol):\n"
                "    def is_valid(self) -> bool: ...\n"
                "class VerifierFactory(Protocol):\n"
                "    def __call__(self, secret: str) -> Verifier: ...\n"
                "class Runner(Protocol):\n"
                "    def run_turn(self) -> None: ...\n"
                "    def unused_run(self) -> None: ...\n"
            ),
            SERVICE: (
                "from example.domains.orders.ports import Runner, VerifierFactory\n"
                "def require[T](value: T | None, name: str) -> T:\n"
                "    if value is None:\n"
                "        raise LookupError(name)\n"
                "    return value\n"
                "def run(factory: VerifierFactory, runner: Runner | None) -> bool:\n"
                "    require(runner, 'runner').run_turn()\n"
                "    return factory('s').is_valid()\n"
            ),
            UNIT_TEST: (
                "from typing import Any, cast\n"
                "from example.domains.orders.service import run\n"
                "class FakeRunner:\n"
                "    def run_turn(self) -> None:\n"
                "        pass\n"
                "    def helper(self) -> None:\n"
                "        pass\n"
                "def test_run() -> None:\n"
                "    run(cast(Any, None), cast('Any', FakeRunner()))\n"
            ),
        }
    )
    assert _lit512(project, PORTS) == ["unused protocol method 'Runner.unused_run'"]
    assert _lit512(project, UNIT_TEST) == []


def test_pytest_module_globals_and_fixture_aliases_are_roots(project: Project) -> None:
    _enable_dead_code(project)
    project.write(
        {
            "tests/helpers.py": (
                "import pytest\n"
                "@pytest.fixture\n"
                "def database(): return 42\n"
                "def helper(): return 1\n"
            ),
            UNIT_TEST: (
                "import pytest\n"
                "from tests.helpers import database as shared_db, helper\n"
                "FLAG = True\n"
                "pytestmark = pytest.mark.skipif(FLAG, reason='offline')\n"
                "session = shared_db\n"
                "other: object = shared_db\n"
                "unused = helper\n"
                "also_unused = (shared_db, helper)\n"
                "def test_query(session): assert session == 42\n"
            ),
        }
    )
    unused = {f.target for f in project.findings(UNIT_TEST) if f.code == "LIT511"}
    assert unused == {"unused", "also_unused"}


@pytest.mark.parametrize("target", ["Store", "'Store'"])
def test_typed_cast_dispatches_to_partial_implementations(project: Project, target: str) -> None:
    _enable_dead_code(project)
    project.write(
        {
            PORTS: """
                from typing import Protocol
                class Reader(Protocol):
                    def read(self) -> str: ...
                    def reset(self) -> None: ...
                class Store:
                    reader: Reader
                    def flush(self) -> None: ...
                    def reset(self) -> None: ...
            """,
            SERVICE: """
                from example.domains.orders.ports import Store
                def run(store: Store) -> str:
                    store.flush()
                    return store.reader.read()
            """,
            MAIN: "from example.domains.orders.service import run\nprint(run)\n",
            UNIT_TEST: f"""
                from typing import cast as convert
                from example.domains.orders.ports import Store
                from example.domains.orders.service import run
                class FakeReader:
                    def read(self) -> str: return 'ok'
                    def spare(self) -> None: pass
                class FakeStore:
                    reader: FakeReader
                    def flush(self) -> None: pass
                    def extra(self) -> None: pass
                def test_run() -> None:
                    assert run(convert({target}, FakeStore())) == 'ok'
            """,
        }
    )
    assert set(_lit512(project, UNIT_TEST)) == {
        "unused method 'FakeStore.extra'",
        "unused method 'FakeReader.spare'",
    }


def test_cast_dispatch_requires_live_cast_and_field_even_for_recursive_types(
    project: Project,
) -> None:
    _enable_dead_code(project)
    project.write(
        {
            MAIN: "from example.domains.orders.core import run\nprint(run)\n",
            CORE: """
                from typing import cast
                class Item:
                    def read(self) -> str: ...
                class Store:
                    def active(self) -> Item: ...
                    spare: Item
                    parent: Store
                    def flush(self) -> None: ...
                class FakeItem:
                    def read(self) -> str: return 'active'
                class SpareItem:
                    def read(self) -> str: return 'spare'
                class FakeStore:
                    def active(self) -> FakeItem: return FakeItem()
                    spare: SpareItem
                    parent: FakeStore
                    def flush(self) -> None: pass
                class OtherStore:
                    def flush(self) -> None: pass
                def unused(store: OtherStore) -> Store:
                    return cast(Store, store)
                def consume(store: Store) -> str:
                    return store.parent.active().read()
                def run() -> str:
                    print(OtherStore, SpareItem)
                    store = cast(Store, FakeStore())
                    store.flush()
                    return consume(store)
            """,
        }
    )
    assert set(_lit512(project, CORE)) == {
        "unused method 'OtherStore.flush'",
        "unused method 'SpareItem.read'",
    }


def test_discarded_parameters_are_not_reads(project: Project) -> None:
    project.manifest('[rules]\nenable = ["LIT514"]\n')
    project.write(
        {
            MAIN: """
def drop(first, second, third, kept):
    del first
    _ = second, third
    return kept

def use(value):
    _ = value
    return _

def effects(store, key):
    del store[key]
    _ = store.clear()

def callback(required):
    del required

drop(1, 2, 3, 4)
use(1)
effects({}, 1)
handler = callback
"""
        }
    )
    assert [f.target for f in project.findings(MAIN)] == ["first", "second", "third"]


def test_unreachable_empty_collections_and_imported_checkpoints(project: Project) -> None:
    project.manifest('[rules]\nenable = ["LIT513"]\n')
    project.write(
        {
            CORE: """
def checkpoint():
    "No pending work."
    return ()
@wrap
def wrapped(): return ()
async def pending(): return ()
def replaced(): return ()
replaced = factory()
""",
            SERVICE: """
from example.domains.orders.core import checkpoint as read, wrapped, pending, replaced
def run(rows):
    if (): print("dead")
    if []: print("dead")
    if {}: print("dead")
    if (*rows,): print("possible")
    if {**rows}: print("possible")
    if read(): print("dead")
    saved = read()
    flag = False
    if saved: print("dead")
    saved = read()
    saved = rows
    if saved: print("possible")
    if wrapped(): print("possible")
    if pending(): print("possible")
    if replaced(): print("possible")
    result = ()
    if result: print("dead")

def shadowed(read):
    if read(): print("possible")
""",
        }
    )
    assert [f.line for f in project.findings(SERVICE)] == [4, 5, 6, 9, 12, 20]


def test_cast_cannot_make_impossible_calls_live(project: Project) -> None:
    project.manifest('[rules]\nenable = ["LIT512"]\n')
    project.write(
        {
            MAIN: """
from typing import cast
class Service:
    def exists(self, session, *, tenant): ...
    def save(self, data=None): ...
    def update(self, a, b): ...
    def count(self, *, when): ...
    def read(self, session, *, tenant): ...
    def lookup(self, session): ...
    def flexible(self, value): ...
    def keyword(self, value): ...
    def callback(self): ...
class Fake:
    def exists(self, session): pass
    def save(self, data): pass
    def update(self, a): pass
    def count(self, when, /): pass
    def read(self, session, *, tenant, page=1): pass
    def lookup(self, session, *, extra): pass
    def flexible(self, *args, **kwargs): pass
    def keyword(self, *, query): pass
    def callback(self, other): pass
def use(service: Service, args, kwargs):
    service.exists(1, tenant="demo")
    service.save()
    service.update(1, 2)
    service.count(when=3)
    service.read(1, tenant="demo")
    service.lookup(*args)
    service.flexible(1)
    service.keyword(**kwargs)
    return service.callback
use(cast(Service, Fake()), (), {})
"""
        }
    )
    assert {f.target for f in project.findings(MAIN)} == {
        "Fake.exists",
        "Fake.save",
        "Fake.update",
        "Fake.count",
    }
