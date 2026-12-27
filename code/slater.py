"""Construct all the requested pairs using only the two printed tables."""
from __future__ import annotations

import argparse
from dataclasses import dataclass
from pathlib import Path
from typing import Iterator

HERE = Path(__file__).resolve().parent
ALPHABET = "0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz"
ROWS = ((1, 2), (3,), (4,), (5,), (6,), (7,), (8,), (9, 10), (11, 12))
COLS = ((1,), (9,), (4, 5), (11,), (10,), (12,), (3, 6), (2,), (7, 8))
EXCEPTIONS = (2, 3, 6)


def numbers(word: str) -> list[int]:
    return [ALPHABET.index(c) for c in word]


def table(name: str) -> dict[int, list[str]]:
    output = {}
    for line in (HERE / name).read_text(encoding="ascii").splitlines():
        key, *fields = line.split()
        if int(key) in output:
            raise ValueError(f"Duplicate entry for {key}")
        output[int(key)] = fields
    return output


@dataclass(frozen=True)
class Axis:
    """Value at index j is start + slope*k + step*j."""

    start: int
    slope: int
    step: int

    def at(self, k: int, j: int) -> int:
        return self.start + self.slope * k + self.step * j


@dataclass(frozen=True)
class Run:
    row: Axis
    column: Axis
    size: int
    growth: int

    def cells(self, k: int) -> Iterator[tuple[int, int]]:
        for j in range(self.size + self.growth * k):
            yield self.row.at(k, j), self.column.at(k, j)


def project(f: int, q: int, blocks: tuple, cuts: str, bits: str,
            reverse: tuple[int, ...]) -> tuple[dict[int, Axis], dict[int, Axis]]:
    c = numbers(cuts)
    if len(c) != len(blocks) or sorted(c) != c or c[-1] > q:
        raise ValueError(f"Bad cuts {cuts}")
    if len(bits) != 3 or set(bits) - set("01"):
        raise ValueError(f"Bad bits {bits}")
    starts = {}
    flips = iter(numbers(bits))
    before = 0
    for cut, block in zip(c, blocks):
        width = len(block)
        flip = next(flips) if width == 2 else 0
        for pos, index in enumerate(block):
            offset = pos ^ flip
            base = cut + 1 + before*f + offset
            if index in reverse:
                starts[index] = Axis(base + width*(f-1), 3*(before+width), -width)
            else:
                starts[index] = Axis(base, 3*before, width)
        before += width
    singles = {}
    for j in range(1, q+1):
        shift = sum(len(b) for cut, b in zip(c, blocks) if cut < j)
        singles[j] = Axis(j + shift*f, 3*shift, 0)
    return starts, singles


def family(m: int, fields: list[str]) -> list[Run]:
    if not 60 <= m < 96:
        raise ValueError(m)
    xcut, xbits, ycut, ybits, word = fields
    f = m//12 - 2
    q = m - 12*f
    pi = numbers(word)
    if sorted(pi) != list(range(1, q+1)):
        raise ValueError(f"Bad permutation at {m}")
    x, xs = project(f, q, ROWS, xcut, xbits, ())
    y, ys = project(f, q, COLS, ycut, ybits, (1, 4, 5))
    runs = [Run(x[t], y[t], f, 3) for t in range(1, 13)]
    return runs + [Run(xs[j], ys[r], 1, 0) for j, r in enumerate(pi, 1)]


def pairs(n: int) -> Iterator[tuple[int, int]]:
    """Stream (i, a(i)) in construction order. The second entry includes n."""
    if type(n) is not int or n < 1 or n in EXCEPTIONS:
        raise ValueError("Use a positive order other than 2, 3 or 6")
    if n < 60:
        word, = table("short.txt")[n]
        for i, y in enumerate(numbers(word), 1):
            yield i, n+y
        return
    k, offset = divmod(n - 60, 36)
    m = 60 + offset
    for run in family(m, table("templates.txt")[m]):
        for i, y in run.cells(k):
            yield i, n+y


def partner(n: int, i: int) -> int:
    """Return a(i) with a bounded number of integer operations, for any size."""
    if type(n) is not int or n < 1 or n in EXCEPTIONS:
        raise ValueError("Use a positive order other than 2, 3 or 6")
    if type(i) is not int or not 1 <= i <= n:
        raise ValueError("The first coordinate must lie in [1,n]")
    if n < 60:
        word, = table("short.txt")[n]
        return n + numbers(word)[i-1]
    k, offset = divmod(n-60, 36)
    m = 60 + offset
    for run in family(m, table("templates.txt")[m]):
        delta = i - run.row.at(k, 0)
        if run.row.step:
            j, rem = divmod(delta, run.row.step)
            if rem == 0 and 0 <= j < run.size + k*run.growth:
                return n + run.column.at(k, j)
        elif delta == 0:
            return n + run.column.at(k, 0)
    raise ArithmeticError(f"Missing row {i} at order {n}")


def construct(n: int) -> list[int]:
    """Return a(1), ..., a(n), in that order."""
    if type(n) is not int or n < 1 or n in EXCEPTIONS:
        raise ValueError("Use a positive order other than 2, 3 or 6")
    a = [0]*n
    for i, v in pairs(n):
        if not 1 <= i <= n or a[i-1]:
            raise ValueError(f"Invalid row {i}")
        a[i-1] = v
    return a


def valid(a: list[int]) -> bool:
    n = len(a)
    if n == 0 or any(type(v) is not int for v in a):
        return False
    if len(set(a)) != n or min(a) != n+1 or max(a) != 2*n:
        return False
    return len({v+s*i for i, v in enumerate(a, 1) for s in (-1, 1)}) == 2*n


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description="Print i, a(i), a(i)-i and a(i)+i.")
    parser.add_argument("n", type=int)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--stream", action="store_true", help="Use construction order.")
    mode.add_argument("--row", type=int, help="Return a single row, even on a very large board.")
    options = parser.parse_args()
    if options.n < 1 or options.n in EXCEPTIONS:
        parser.error("Use a positive order other than 2, 3 or 6.")
    if options.row is not None:
        if not 1 <= options.row <= options.n:
            parser.error("Use a row from 1 through n.")
        entries = [(options.row, partner(options.n, options.row))]
    else:
        entries = pairs(options.n) if options.stream else enumerate(construct(options.n), 1)
    for i, v in entries:
        print(i, v, v-i, v+i)
