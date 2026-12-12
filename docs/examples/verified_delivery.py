"""Track the latest delivered revision across two independent workers."""

from leesh_core import transition

INITIAL = 0
ACTORS = {"primary": (1, 3), "replica": (2,)}


@transition(lambda old, new: new >= old)
def deliver(state: int, actor: str, event: int) -> int:
    return max(state, event)
