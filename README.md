# The square extremal diagonal-dimer count (OEIS A403080)

A square-only proof and Lean 4 formalization of the factorial count in [OEIS A403080](https://oeis.org/A403080). On a labelled, free-boundary 2n × 2n square (`n ≥ 1`), a dimer covers horizontal, vertical, or down-right diagonal neighbors. Of all perfect matchings, the maximum number of diagonal dimers is `2n(n−1)`. Exactly `(n!)²` matchings attain that bound for even `n`, and `(n−1)!(n+1)!` for odd `n`. The OEIS column counts half the number of diagonal dimers, so this is the last entry `T(n,n(n−1))` in row `n`.

Dawid Ryłko stated the factorial conjecture and proved the upper bound in his [public notebook](https://github.com/dawidrylko/lattice-dimers/blob/master/notes/triangular-lattice/04-rectangles-by-diagonal-pieces.md#claims). This repository presents an independent derivation of the factorial count with a machine-checked proof; it makes no priority claim and does not imply endorsement.

- [Mathematical proof](proof.md) and [three-chain block details](block-count.md).
- [Lean sources and reproduction commands](lean/README.md). The final declaration is [`SquareProof.proof : SquareTarget.Statement`](lean/SquareProof.lean), including an explicit bijection whose two maps are inverses on the extremizing physical matchings.
- [Independent finite checker](verify-square.js) matches the first eight positive square sizes. It is not used by the Lean proof.

Chaosen Yang maintains this repository. Mathematical exploration, proof development, formalization and prose were generated almost entirely with ChatGPT. The maintainer has not independently checked every step of the mathematical argument. Lean verifies the stated formal proposition; no claim of journal or OEIS acceptance is made.
