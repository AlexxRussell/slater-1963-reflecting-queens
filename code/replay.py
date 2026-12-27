"""Second check using literal insertions, no affine code and no Lean data.

The stability argument in the accompanying README explains the cutoff k = 101.
Run with Python 3.9 or newer. No third-party packages are required.
"""
from itertools import permutations
from pathlib import Path
from string import digits, ascii_uppercase, ascii_lowercase

ROOT = Path(__file__).resolve().parent
KEY = dict(zip(digits + ascii_uppercase + ascii_lowercase, range(62)))


def read(s):
    return [KEY[ch] for ch in s]


def rows_from_file(filename):
    for line in (ROOT / filename).read_text(encoding="ascii").splitlines():
        n, *fields = line.split()
        yield int(n), fields


def insert(q, p, sizes, switches, cuts):
    """Initially q individual slots. Splice in each block from right to left."""
    positions = [(0, j) for j in range(1, q+1)]
    bits = iter(switches)
    groups = []
    for group in sizes:
        if len(group) == 2 and next(bits) == '1':
            group = group[::-1]
        groups.append([(t, 0) for t in group]*p)
    for i, group in reversed(list(zip(read(cuts), groups))):
        positions[i:i] = group
    parts = [[] for _ in range(13)]
    for i, (run, _) in enumerate(positions, 1):
        parts[run].append(i)
    return parts


def build(n, fields):
    u, left, v, right, beta = fields
    q = len(beta)
    p, rem = divmod(n-q, 12)
    if rem or p < 1:
        raise ValueError(n)
    x = insert(q, p, [[1,2],[3],[4],[5],[6],[7],[8],[9,10],[11,12]], left, u)
    y = insert(q, p, [[1],[9],[4,5],[11],[10],[12],[3,6],[2],[7,8]], right, v)
    for t in (1, 4, 5):
        y[t].reverse()
    y[0] = [y[0][j-1] for j in read(beta)]
    for t in range(13):
        for a, b in zip(x[t], y[t]):
            yield a, n+b


def admissible(n, pairs):
    a = [0]*(n+1)
    occupied = bytearray(2*n+1)
    used = bytearray(3*n+1)
    for i, j in pairs:
        if not (1 <= i <= n < j <= 2*n) or a[i] or occupied[j]:
            return False
        a[i] = j
        occupied[j] = 1
        if used[j-i] or used[j+i]:
            return False
        used[j-i] = used[j+i] = 1
    return all(a[1:])


def replay():
    covered = set()
    for m, fields in rows_from_file("templates.txt"):
        for k in range(102):
            n = m + 36*k
            if n in covered or not admissible(n, build(n, fields)):
                raise ValueError(("failed", n))
            covered.add(n)
    for n, (word,) in rows_from_file("short.txt"):
        pairs = enumerate((n+x for x in read(word)), 1)
        if n in covered or not admissible(n, pairs):
            raise ValueError(("failed", n))
        covered.add(n)
    for n in (2, 3, 6):
        if any(admissible(n, enumerate(a, 1)) for a in permutations(range(n+1, 2*n+1))):
            raise ValueError(("unexpected solution", n))
    if covered != set(range(1, 3732)) - {2, 3, 6}:
        raise ValueError("Unexpected coverage")
    print("Literal insertion and original pairs verified from 1 through 3731.")
    print(f"{len(covered)} positive orders and all three exclusions passed.")


if __name__ == "__main__":
    replay()
