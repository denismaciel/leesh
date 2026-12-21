"""Opt-in guarantees: exhaustive dispatch, short transactions and checked copies."""

from conftest import Finding, Project

MODEL = "src/example/domains/orders/model.py"
CORE = "src/example/domains/orders/core.py"
SERVICE = "src/example/domains/orders/service.py"
STATUS = """from enum import StrEnum

class Status(StrEnum):
    OPEN = "open"
    PAID = "paid"
    SETTLED = "paid"
    VOID = "void"
"""


def lint(project: Project, path: str, source: str) -> list[Finding]:
    return project.write({path: source}).findings(path)


def enable(project: Project, code: str) -> None:
    project.manifest(f'[rules]\nenable = ["{code}"]\n')


def test_catch_all_hides_enum_members(project: Project) -> None:
    enable(project, "LIT219")
    project.write({MODEL: STATUS})
    findings = lint(
        project,
        CORE,
        """from typing import assert_never
from example.domains.orders.model import Status

def label(status: Status) -> str:
    match status:
        case Status.OPEN:
            return "open"
        case _:
            return "done"

def chained(status: Status) -> str:
    if status is Status.OPEN:
        return "open"
    elif status in (Status.PAID,):
        return "paid"
    else:
        return "?"

def guarded(status: Status, late: int) -> str:
    match status:
        case Status.OPEN if late > 3:
            return "late"
        case Status.OPEN | Status.SETTLED:
            return "fine"
        case other:
            return other
""",
    )
    assert [(f.line, f.message.split(";")[0]) for f in findings] == [
        (5, "catch-all hides Status.PAID, VOID"),
        (12, "catch-all hides Status.VOID"),
        (20, "catch-all hides Status.VOID"),
    ]


def test_exhaustive_dispatch_and_member_questions_are_allowed(project: Project) -> None:
    enable(project, "LIT219")
    project.write({MODEL: STATUS})
    assert not lint(
        project,
        CORE,
        """from typing import assert_never
from example.domains.orders.model import Status

def label(status: Status) -> str:
    match status:
        case Status.OPEN:
            return "open"
        case Status.PAID | Status.VOID:
            return "done"
        case unreachable:
            assert_never(unreachable)

def everything(status: Status | None) -> str:
    match status:
        case Status.OPEN | Status.SETTLED | Status.VOID:
            return "known"
        case _:
            return "none"

def question(status: Status) -> str:
    if status is Status.OPEN:
        return "open"
    else:
        return "other"

def filtered(status: Status) -> str:
    if status is Status.OPEN:
        return "open"
    elif status is Status.PAID:
        return "paid"
    return "other"

def mixed(status: Status, count: int) -> str:
    if status is Status.OPEN:
        return "open"
    elif count > 3:
        return "many"
    else:
        return "other"
""",
    )


def test_unrelated_awaits_in_a_transaction(project: Project) -> None:
    enable(project, "LIT317")
    findings = lint(
        project,
        SERVICE,
        """import asyncio

class Users:
    async def rename(self, user_id: str, email: str) -> None:
        async with self._uow.transaction() as repos:
            profiles = repos.profile
            profile = await profiles.get(user_id)
            await self._auth.update_email(user_id, email)
            await self._announce(profile)
            await self._save(repos, profile)
            await self._save(repos, profile)
        await self._auth.sync(user_id)

    async def _save(self, store, profile) -> None:
        await store.profile.save(profile)
        await self._storage.upload(profile.id)

async def nightly(session) -> None:
    async with session.begin():
        await session.execute("select 1")
        await asyncio.sleep(1)
""",
    )
    assert [(f.line, f.target) for f in findings] == [
        (8, "self._auth.update_email"),
        (9, "self._announce"),
        (16, "self._storage.upload"),
        (21, "asyncio.sleep"),
    ]


def test_transaction_work_savepoints_and_callbacks_are_allowed(project: Project) -> None:
    enable(project, "LIT317")
    assert not lint(
        project,
        SERVICE,
        """class Users:
    async def rename(self, user_id: str) -> None:
        async with self._uow.transaction() as repos:
            row = await repos.profile.get(user_id)
            await self._artifacts.attach(repos, row)

            async def later() -> None:
                await self._auth.sync(user_id)

            async with self._uow.transaction() as other:
                await other.audit.record(user_id)
                await repos.profile.touch(user_id)
        await later()

    async def retry(self, row_id: str) -> None:
        async with self._session.begin_nested():
            await self._require(row_id)

    async def fetch(self) -> None:
        async with self._client.stream() as response:
            await self._sink.write(1)
""",
    )


def test_unchecked_pydantic_copies(project: Project) -> None:
    enable(project, "LIT318")
    findings = lint(
        project,
        SERVICE,
        """import copy

def f(model, updates):
    a = model.model_copy(update={"count": 1})
    b = model.nested.model_copy(deep=True, update=updates)
    c = model.model_copy()
    d = copy.replace(model, count=1)
    return a, b, c, d
""",
    )
    assert [f.line for f in findings] == [4, 5]


def test_tests_are_exempt_and_rules_are_opt_in(project: Project) -> None:
    source = """async def test_it(uow, client, model) -> None:
    async with uow.transaction() as repos:
        await client.post("/")
    model.model_copy(update={"a": 1})
"""
    assert not lint(project, SERVICE, source.replace("test_it", "do_it"))
    project.manifest('[rules]\nenable = ["LIT219", "LIT317", "LIT318"]\n')
    assert not lint(project, "tests/test_it.py", source)
