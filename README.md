# Slater's Conjecture on Pairings and Reflecting Queens

**Alexander J. D. Russell** · [ORCID 0009-0005-1759-4460](https://orcid.org/0009-0005-1759-4460) · Version 1.0.0 · Zenodo DOI: [10.5281/zenodo.25677888](https://doi.org/10.5281/zenodo.25677888)

[Read the paper (PDF)](paper/slater.pdf) · [LaTeX source](paper/slater.tex) · [Lean 4.33.1 formalization](lean/) · [Citation metadata](ZENODO_METADATA.json)

## Main Theorem

In 1963 Noel B. Slater asked for which positive integers $n$ the set $\{1, \ldots, n\}$ can be paired with $\{n+1, \ldots, 2n\}$ so that all $2n$ sums and positive differences are mutually distinct. We prove that a valid pairing exists if and only if

$$n \notin \{2, 3, 6\}.$$

This completely settles Slater's 1963 conjecture and, equivalently, Klarner's reflecting queens problem for all board sizes.

## Proof Idea

For all $n \ge 60$, twelve interleaved arithmetic progressions of pairs together with at most 35 individual pairs partition the two blocks cleanly; separating labels modulo 3 reduces disjointness across all $n \ge 60$ to linear gap inequalities verified symbolically and formally, while all $n < 60$ are handled by explicit witnesses and exhaustive exclusion of $n \in \{2, 3, 6\}$.

## Formal Verification (Stock Lean 4.33.1)

The complete classification theorem is formally verified in unmodified stock Lean `4.33.1` across `lean/` (`Slater.lean` and its modular certificate files, using only `propext`, `Classical.choice`, and `Quot.sound`), with independent replay code in `code/`.

## Acknowledgements and Use of Automated Tools

The author directed the investigation, formalization, and verification and takes full responsibility for the mathematical content. Large language models and automated reasoning tools were used to assist with proof search, literature checks, drafting, and Lean 4 formalization. The unmodified Lean 4.33.1 kernel independently checked the classification theorem.

## License

Dual license: CC-BY-4.0 for the manuscript and explanatory prose; MIT (see [LICENSE-CODE.txt](LICENSE-CODE.txt)) for the Lean formalization and scripts.
