"""Public, deterministic inputs for differential verification in CI."""


def select(values: list[int], index: int) -> int | None:
    if -len(values) <= index < len(values):
        return values[index]
    return None


def normalize(text: str) -> str:
    return text.strip().replace("-", "_")


def buckets(n: int, width: int) -> tuple[int, int]:
    if width <= 0:
        return (0, n)
    return (n // width, n % width)
