# Slater's conjecture on pairings and reflecting queens

Alexander J. D. Russell · [ORCID](https://orcid.org/0009-0005-1759-4460)

For which positive integers $n$ can we pair $1,\ldots,n$ bijectively with $n+1,\ldots,2n$ so that all $2n$ sums and positive differences are distinct? The exact exceptions are **2, 3 and 6**.

The theorem [`Slater.slater_conjecture`](Challenge.lean) gives the pairing formulation in [Section 1 of the paper](https://doi.org/10.5281/zenodo.25677888). The function $a$ is constrained only on the first block. Its range there makes every difference $a(i)-i$ positive. As well as ruling out duplicate sums and duplicate differences, the statement rules out $a(i)+i=a(j)-j$ for every ordered pair of indices.

## Proof

Below 60, [witnesses](ReflectingQueens/Slater/Witnesses.lean) give all admissible orders. [Exclusions](ReflectingQueens/Slater/Exclusions.lean) proves that any solution would be found by the finite search and checks that the search fails at 2, 3 and 6.

For $n\ge 60$, write $n=m+36k$ with $60\le m\le95$. Each of the 36 certificates represents a whole family of placements. [Line](ReflectingQueens/Slater/Line.lean) proves separation of progressions, [Run](ReflectingQueens/Slater/Run.lean) tracks their cells and labels, and [Certificate](ReflectingQueens/Slater/Certificate.lean) proves that a successful Boolean check gives a solution for every $k$. The first six families appear in [Families60](ReflectingQueens/Slater/Families60.lean). The [final proof](ReflectingQueens/Slater.lean) combines all six groups with the small orders.

Lean reduces the finite checks with `decide +kernel`. The proof needs neither an external solver nor a precomputed binary.

## Verification

This branch uses Lean 4.37.1. Only Lean core is required. With Elan and Git installed, start from a fresh checkout on Linux with bubblewrap available and run as an ordinary user.

```sh
lake build
lake comparator --config comparator.json
```

[Challenge.lean](Challenge.lean) states the theorem independently. The single deliberate placeholder is confined to that file. [Solution.lean](Solution.lean) imports the [proof library](ReflectingQueens.lean) and prints the axiom dependencies of each result. [Comparator](comparator.json) permits only `propext`, `Classical.choice` and `Quot.sound`. The [preflight workflow](.github/workflows/palomar.yml) runs the full Palomar mechanical check on pushes to this branch.

The [v1.0.0 release](https://github.com/AlexxRussell/slater-1963-reflecting-queens/tree/v1.0.0) preserves the paper and original Lean 4.33.1 sources. [formalization.yaml](formalization.yaml) records provenance, scope, automated assistance and review. The code in this branch uses the [MIT licence](LICENSE). The archived paper retains its original licence.
