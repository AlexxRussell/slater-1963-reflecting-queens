"""Finite proof check. Never iterates up to an unknown existence threshold."""
from __future__ import annotations

from dataclasses import dataclass
from itertools import combinations, permutations
from slater import Axis, EXCEPTIONS, construct, family, table, valid


def require(test: bool, msg: object) -> None:
    if not test:
        raise ValueError(msg)


@dataclass(frozen=True)
class Band:
    lo: int
    rate: int
    hi: int
    growth: int
    step: int

    def precedes(self, other: Band) -> bool:
        return self.hi < other.lo and self.growth <= other.rate

    def disjoint_mod(self, other: Band, h: int) -> bool:
        return (self.step % h == other.step % h == 0 and
                (self.rate-other.rate) % h == 0 and (self.lo-other.lo) % h != 0)


def normalize(a: Axis, size: int, growth: int) -> Band:
    down, up = min(0, a.step), max(0, a.step)
    return Band(a.start + down*(size-1), a.slope + down*growth,
                a.start + up*(size-1), a.slope + up*growth, abs(a.step))


def analyze(m: int, fields: list[str]) -> tuple[tuple[int, int], ...]:
    runs = family(m, fields)
    require(sum(r.size for r in runs) == m and sum(r.growth for r in runs) == 36, m)
    rows, columns, joint = [], [], []
    for r in runs:
        require(r.size > 0 and r.growth >= 0, r)
        x, y = r.row, r.column
        # The original labels include the offset n = m + 36*k.
        d = Axis(m+y.start-x.start, 36+y.slope-x.slope, y.step-x.step)
        s = Axis(m+y.start+x.start, 36+y.slope+x.slope, y.step+x.step)
        for a, bucket in ((x, rows), (y, columns), (s, joint), (d, joint)):
            require(a.step != 0 or (r.size, r.growth) == (1, 0), (m, r))
            b = normalize(a, r.size, r.growth)
            if bucket is not joint:
                require(1 <= b.lo <= b.hi <= m and 0 <= b.rate <= b.growth <= 36, (m, b))
            bucket.append(b)
    counts = []
    for bands, mod in ((rows, 2), (columns, 2), (joint, 3)):
        gap = residue = 0
        for a, b in combinations(bands, 2):
            if a.precedes(b) or b.precedes(a):
                gap += 1
            else:
                require(a.disjoint_mod(b, mod), ("unresolved intersection", m, mod, a, b))
                residue += 1
        counts.append((gap, residue))
    return tuple(counts)


def verify() -> None:
    data = table("templates.txt")
    require(set(data) == set(range(60, 96)), "Missing or extra template")
    totals = [[0, 0] for _ in range(3)]
    for m, fields in data.items():
        for j, (g, r) in enumerate(analyze(m, fields)):
            totals[j][0] += g
            totals[j][1] += r
    for name, (g, r) in zip(("rows", "columns", "both signs"), totals):
        print(f"{name:12} {g:6} gaps + {r:4} residue tests = {g+r:6}")
    require(totals == [[30360,108], [30360,108], [121947,1419]], totals)
    print("All 36 infinite families pass.")
    small = table("short.txt")
    require(set(small) == set(range(1, 60))-set(EXCEPTIONS), "Small orders")
    for n in small:
        a = construct(n)
        require(len(a) == n and valid(a), (n, a))
    print("All 56 small witnesses pass.")
    for n in range(1, 9):
        seen = good = 0
        for a in permutations(range(n+1, 2*n+1)):
            seen += 1
            good += valid(a)
        print(f"n = {n}   {good:2} admissible out of {seen}")
        require((good == 0) == (n in EXCEPTIONS), n)


if __name__ == "__main__":
    verify()
