"""Independent replay of the second construction, starting at order 31.

Reads the proof in the separate review archive or a path given on the command
line. Treats the proof as data. The program in the document is never executed.
Requires Python 3.10 or later and the standard library only.
"""
import argparse
import ast
from collections import Counter
from hashlib import sha256
from itertools import permutations
from pathlib import Path
import re
from zipfile import ZipFile

from replay import admissible, build, read

ARCHIVE = Path(__file__).resolve().parents[1] / "review/orchestrator/checkpoint.zip"


def data(proof: str):
    code, = re.findall(r"^\x60{3}python\n(.*?)^\x60{3}", proof, re.S | re.M)
    checksum = sha256(code.encode("ascii")).hexdigest()
    if checksum != "2e45578e9d42537714a66e06d6414eb7b4da26de2371269557d25ce612f216ce":
        raise ValueError("Unexpected second certificate")
    result = {}
    for stmt in ast.parse(code).body:
        if not isinstance(stmt, ast.Assign) or len(stmt.targets) != 1:
            continue
        name = stmt.targets[0]
        if not isinstance(name, ast.Name) or name.id not in ("small", "families"):
            continue
        if name.id in result:
            raise ValueError(name)
        table = ast.literal_eval(stmt.value)
        result[name.id] = [(int(n), fields) for n, *fields in
                           map(str.split, table.strip().splitlines())]
    return result, checksum


def check(proof: str):
    tables, checksum = data(proof)
    covered, sizes = set(), Counter()
    for n, (word,) in tables["small"]:
        if n in covered or not admissible(n, enumerate((n+b for b in read(word)), 1)):
            raise ValueError(("small", n))
        covered.add(n)
    if covered != set(range(1, 31)) - {2, 3, 6}:
        raise ValueError("Wrong small orders")
    for n in (2, 3, 6):
        for word in permutations(range(n+1, 2*n+1)):
            if admissible(n, enumerate(word, 1)):
                raise ValueError(("exclusion", n))
    for m, fields in tables["families"]:
        if not 31 <= m <= 66:
            raise ValueError(m)
        q = len(fields[-1])
        sizes[(m-q)//12] += 1
        for k in range(102):
            n = m + 36*k
            if n in covered or not admissible(n, build(n, fields)):
                raise ValueError(("template", m, k))
            covered.add(n)
    if covered != set(range(1, 3703)) - {2, 3, 6}:
        raise ValueError("Gap in the alternate construction")
    print(f"Checked data in block {checksum}")
    print("Initial lengths and number of templates", sorted(sizes.items()))
    print(f"PASS. {len(covered)} positive orders and all exclusions through 3702.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("proof", type=Path, nargs="?")
    options = parser.parse_args()
    if options.proof:
        text = options.proof.read_text(encoding="utf-8")
    else:
        with ZipFile(ARCHIVE) as archive:
            text = archive.read("proof.md").decode("utf-8")
    check(text)

