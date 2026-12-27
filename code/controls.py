"""Independent controls, checks of table fidelity and examples with huge n."""

from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path
from check import analyze, require
from gaps import check as check_gaps
from replay import build, read, admissible
from slater import EXCEPTIONS, construct, pairs, partner, table, valid

HERE = Path(__file__).resolve().parent


def rejects(fn, *args):
    try:
        fn(*args)
    except ValueError:
        return
    raise ArithmeticError((fn.__name__, args))


def fidelity(cases):
    tex = (HERE.parent / "paper/slater.tex").read_text()
    rowdata = {}
    witnesses = {}
    for line in tex.splitlines():
        if line.startswith(r"\rowdata{"):
            m,*fields = re.findall(r"\{(\w+)\}", line)
            require(m not in rowdata, m)
            rowdata[m] = fields
        elif line.startswith(r"\smallrow{") and "$" not in line:
            x,u,y,v = re.findall(r"\{(\w+)\}", line)
            require(x != y and x not in witnesses and y not in witnesses, x)
            witnesses[x], witnesses[y] = u, v
    require(rowdata == {str(n):data for n,data in cases.items()}, "TeX Table A")
    require(witnesses == {str(n):w for n,(w,) in table("short.txt").items()}, "TeX Table B")
    cert = json.loads((HERE.parent / "review/certificate.json").read_text())
    require(cert == dict(A=rowdata, B=witnesses, E=list(EXCEPTIONS)), "review data")
    print("PASS. The two TeX tables agree with the constructors and the independent certificate.")


def negative(cases):
    # These columns give an ordinary placement. A reflected attack remains.
    bad = [6,8,10,7,9]
    diff = {x-i for i,x in enumerate(bad,1)}
    sums = {x+i for i,x in enumerate(bad,1)}
    require(len(diff)==len(sums)==5 and diff & sums == {7}, "mixed labels")
    require(not valid(bad) and not admissible(5,enumerate(bad,1)), "mixed attack missed")
    require(valid(construct(5)) and valid([6,8,5,7]), 'positive controls')
    # Missing and duplicate values, wrong halves, nonintegral data.
    for row in ([], [1], [2.0], [2,3], [5,6,7,7], [5,7,4,6]):
        require(not valid(row), row)
    for n in (-1,0,2,3,6,False):
        rejects(construct,n)
        rejects(partner,n,1)
    for i in (0, 61, True):
        rejects(partner,60,i)
    print("PASS. A mixed attack at label 7, invalid partners and all excluded inputs are rejected.")
    # Force a malformed cut, an out-of-range switch and a duplicate singleton.
    corrupted = 0
    for m,fields in sorted(cases.items()):
        x,l,y,r,w = fields
        for changed in (["z"+x[1:], l, y, r, w],
                        [x, "12"+l[2], y, r, w],
                        [x, l, y, r, w[1]+w[1:]]):
            rejects(analyze,m,changed)
            rejects(check_gaps,m,changed)
            corrupted += 1
    x,l,y,r,w = cases[60]
    swapped = [x,l,y,r,w[1]+w[0]+w[2:]]
    require(not admissible(60,build(60,swapped)), "expected a collision")
    rejects(analyze,60,swapped)
    rejects(check_gaps,60,swapped)
    print(f"PASS. Both proof checkers reject {corrupted} malformed templates and a colliding permutation.")


def random_access(cases):
    # A third construction of the two lists. For each block place the t-th
    # element after counting the inserted positions on its left explicitly.
    for n in range(1,60):
        if n not in EXCEPTIONS:
            require(construct(n) == [partner(n,i) for i in range(1,n+1)], n)
    count = 0
    for m,fields in cases.items():
        for f in (0,1,103):
            n = m+36*f
            placement = construct(n)
            require(valid(placement) and placement == [x for i,x in sorted(build(n,fields))],n)
        k = 10**30 + 1
        n = m + 36*k
        x,l,y,r,w = fields
        p = (n-len(w))//12
        def place(blocks, cuts, switches):
            cuts = read(cuts)
            before = 0
            flip = iter(switches)
            coords = {}
            for b,c in zip(blocks,cuts):
                if len(b)>1 and next(flip)=="1":
                    b = b[::-1]
                for t,name in enumerate(b):
                    for j in (0,p//2,p-1):
                        idx = p-1-j if blocks is cols and name in 'ADE' else j
                        coords[(name,j)] = before+c+t+1+len(b)*idx
                before += len(b)*p
            for j in range(1,len(w)+1):
                coords[("",j)] = j + p*sum(len(b) for b,d in zip(blocks,cuts) if d<j)
            return coords
        rows = ("AB","C","D","E","F","G","H","IJ","KL")
        cols = ("A","I","DE","K","J","L","CF","B","GH")
        u, v = place(rows,x,l), place(cols,y,r)
        for (name,j),i in u.items():
            q = j if name else read(w)[j-1]
            require(partner(n,i) == n+v[(name,q)], (m,name,j))
            count += 1
    print("PASS. The literal and arithmetic constructions agree on 108 orders.")
    print(f"PASS. {count} individual entries checked with k = 10^30 + 1.")


def large():
    for n in (1_000_000,1_000_001):
        occupied, labels = bytearray(2*n+1), bytearray(3*n+1)
        count = 0
        for i,a in pairs(n):
            require(1<=i<=n<a<=2*n,(n,i,a))
            require(not (occupied[i] or occupied[a] or labels[a+i] or labels[a-i]),(n,i,a))
            occupied[i] = occupied[a] = labels[a+i] = labels[a-i] = 1
            count += 1
        require(count==n and sum(occupied)==sum(labels)==2*n,n)
        print(f"PASS. n = {n}. Occupied label bitmap SHA256 {hashlib.sha256(labels).hexdigest()}")


if __name__ == "__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--large",action="store_true")
    opts=ap.parse_args()
    templates=table("templates.txt")
    fidelity(templates)
    negative(templates)
    random_access(templates)
    if opts.large:
        large()
