"""The adjoining-gap proof. Only two short expansions of each row are needed."""
from collections import Counter
from itertools import groupby
from pathlib import Path
from replay import build, rows_from_file, read

BASE = Path(__file__).resolve().parent


def endpoints(n, fields):
    # Segments come out as q separate singletons, then runs 1 to 12.
    q = len(fields[-1])
    p = (n-q)//12
    pairs = iter(build(n, fields))
    out = {}
    for r, size in enumerate([1]*q + [p]*12):
        group = [next(pairs) for _ in range(size)]
        for sign in (-1, 1):
            terms = [v+sign*i for i, v in group]
            if size > 1:
                d = terms[1] - terms[0]
                if abs(d) not in (1, 3) or terms != [terms[0]+j*d for j in range(size)]:
                    raise ValueError(("bad progression", n, r, sign))
            for c in range(3):
                part = [t for t in terms if t%3 == c]
                if part:
                    out[r, sign, c] = min(part), max(part)
    if next(pairs, None) is not None:
        raise ValueError("Extra terms")
    return out


def check(m, fields):
    x, a, y, b, pi = fields
    f = m//12 - 2
    q = m-12*f
    if sorted(read(pi)) != list(range(1, q+1)):
        raise ValueError(("permutation", m))
    for cuts, bits in ((x, a), (y, b)):
        digits = read(cuts)
        if (len(cuts) != 9 or sorted(digits) != digits or digits[-1] > q or
                len(bits) != 3 or set(bits)-set("01")):
            raise ValueError(("cuts or switches", m))
    base, next_order = endpoints(m, fields), endpoints(m+36, fields)
    if base.keys() != next_order.keys() or len(base) != 48+2*q:
        raise ValueError(("unexpected parts", m))
    counts = Counter()
    for c in range(3):
        order = sorted((t for t in base if t[2] == c), key=base.get)
        for left, right in zip(order, order[1:]):
            d = base[right][0]-base[left][1]
            e = next_order[right][0]-next_order[left][1]
            if e < d or d <= 0:
                raise ValueError(("bad gap", m, left, right, d, e))
            counts[d, e-d] += 1
    return counts


def verify():
    cases = list(rows_from_file("templates.txt"))
    if sorted(m for m, _ in cases) != list(range(60, 96)):
        raise ValueError("Template range")
    total = Counter()
    for first, rows in groupby(cases, key=lambda t: t[0]//12):
        block = Counter()
        for m, fields in rows:
            block.update(check(m, fields))
        total.update(block)
        print(f"{first*12} to {first*12+11}: {sum(block.values())} comparisons,"
              f" min gap {min(d for d, e in block)}, min growth {min(e for d, e in block)},"
              f" {sum(n for (d,e), n in block.items() if e == 0)} constant")
    print(f"{sum(total.values())} gaps certified")
    print("Gap increments:", sorted(Counter(e for d, e in total.elements()).items()))


if __name__ == "__main__":
    verify()
