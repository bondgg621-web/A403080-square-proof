# Square extremal diagonal-dimer count (OEIS A403080)

This public working note concerns perfect matchings of a `2n × 2n` square when horizontal, vertical and down-right diagonal dimers are allowed. It explains a proposed count of the matchings with the maximum number of diagonal dimers:

- `(n!)²` for even `n`;
- `(n−1)!(n+1)!` for odd `n`.

The maximum diagonal count is `2n(n−1)`. Dawid Ryłko stated the factorial count as a conjecture in [OEIS A403080](https://oeis.org/A403080) and established the square upper bound in his [public notebook](https://github.com/dawidrylko/lattice-dimers/blob/master/notes/triangular-lattice/04-rectangles-by-diagonal-pieces.md#claims). This repository does not claim priority among proofs or endorsement by Dawid Ryłko.

## Files

- [proof.md](proof.md): proposed parity-cut and three-chain-block argument, including boundary cases.
- [block-count.md](block-count.md): details of the local block bijection.
- [verify-square.js](verify-square.js): finite, cell-level enumeration used to compare the formula for squares from `2 × 2` through `16 × 16`; run with `node verify-square.js`.

## Provenance and limits

Chaosen Yang maintains this repository. The mathematical exploration, proof development, code and prose were generated almost entirely with ChatGPT. Chaosen Yang has not independently verified every mathematical step. The finite checker tests examples; it does not prove the general statement. No Lean source is included in this release. Accordingly this repository does **not** claim to provide a formal verification, a new Lean compilation, or a submission-ready OEIS proof. Mathematical and formal review are still needed.

The release contains only the four files listed above. No reuse license is granted by this repository at present.
