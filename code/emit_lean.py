"""Translate a printed table row into data. Lean verifies every supplied field."""
from __future__ import annotations

import argparse
from pathlib import Path
from slater import Axis, Run, family, numbers, table

ROOT = Path(__file__).resolve().parents[1] / "lean/src/Slater"


def projections(m: int, r: Run) -> tuple[Axis, ...]:
    x, y = r.row, r.column
    labels = [Axis(m+y.start+s*x.start, 36+y.slope+s*x.slope, y.step+s*x.step)
              for s in (1, -1)]
    return x, y, *labels


def line(a: Axis, r: Run) -> str:
    last = min(a.step, 0)
    start = a.start + last*(r.size-1)
    slope = a.slope + last*r.growth
    if min(start, slope) < 0:
        raise ValueError("Negative lower endpoint or rate")
    return f"⟨{start},{slope},{abs(a.step)},{str(a.step<0).lower()}⟩"


def runs(m: int) -> str:
    rows = []
    for r in family(m, table("templates.txt")[m]):
        coords = ",".join(line(a, r) for a in projections(m, r))
        rows.append(f"  ⟨{r.size},{r.growth},{coords}⟩")
    return ",\n".join(rows)


def block(m: int) -> str:
    return f"""def cert{m} : List Run := [
{runs(m)}]

theorem family{m} (k : Nat) : Solution ({m}+36*k) :=
  from_family (rs := cert{m}) (by decide +kernel) k
"""


def small(n: int) -> str:
    word, = table("short.txt")[n]
    points = ",".join(f"({i},{y})" for i, y in enumerate(numbers(word), 1))
    return f"""theorem board{n} : Solution {n} :=
  witnessed (ps := [{points}]) (by decide +kernel)
"""


def module(entries: list[str]) -> str:
    return ("import Slater.Certificate\n\nnamespace Slater\n\n"
            + "\n".join(entries) + "\nend Slater\n")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--test", action="store_true")
    args = parser.parse_args()
    if args.test:
        print(module([block(95), small(59)]))

    else:
        generated = {"Witnesses": module([small(n) for n in sorted(table("short.txt"))])}
        for first in range(60, 96, 6):
            generated[f"Families{first}"] = module([block(m) for m in range(first, first+6)])
        for name, content in generated.items():
            if (ROOT / f"{name}.lean").read_text(encoding="utf-8") != content:
                raise SystemExit(f"{name}.lean differs from the printed data")
        print("The 56 witnesses and 36 parameter families match the seven Lean data modules.")
