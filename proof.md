# A candidate proof of the square extremal diagonal-dimer count

Working research note, 15 December 2026. Maintained by Chaosen Yang. The mathematical exploration and writing were generated almost entirely with ChatGPT. The maintainer has not independently checked every step. This is shared for inspection, not as a journal submission or a claim of priority.

## Attribution and statement

Dawid Ryłko's [A403080 entry](https://oeis.org/A403080) and [notebook](https://github.com/dawidrylko/lattice-dimers/blob/master/notes/triangular-lattice/04-rectangles-by-diagonal-pieces.md#claims) give the upper bound for diagonal tiles and state the factorial count as a conjecture. The argument below is a proposed derivation of that count. It does not claim that this is the first proof.

Tile the labelled cells of a `2n × 2n` square (`n ≥ 1`) using edges between horizontal or vertical neighbors, or between a cell and its down-right diagonal neighbor. The boundary is free; tilings are not identified under symmetry. Let `D` be the maximum number of diagonal tiles, and let `A` count all tilings attaining `D`. Then

```
D = 2n(n − 1),
A = (n!)²                  if n is even,
A = (n − 1)!(n + 1)!       if n is odd.
```

## Proof

**Forced cuts.** Group cells by `d = column − row`. Each group is a diagonal path, of lengths `1, 2, …, 2n, …, 2, 1`. A diagonal tile lies within one path; a straight tile crosses one cut between adjacent paths. Across any cut, the number of crossing tiles has the parity of the number of cells on one side, because all tiles wholly on that side cover two cells. This parity changes exactly when an odd-length path is passed. Pair successive odd-length paths. Each pair surrounds an even-length path and forces one crossing on each of its two sides. There are `n` such pairs, so at least `2n` of the `2n²` tiles are straight. Hence `D ≤ 2n(n − 1)`. Equality requires exactly one straight tile at each forced odd cut and none at the other cuts.

**Independent three-path blocks.** Under equality, each paired set of two odd paths and the even path between them is a separate block. A straight tile removes one cell from each odd path and two cells from the middle path. Index cells from zero along each path. An odd path with one removed cell can be completed by diagonal tiles exactly when that cell has an even index. A middle path of length `2j` with removed positions `a < b` can be completed exactly when `a` is even and `b` is odd: the three remaining segments then all have even length. Every such segment has one diagonal matching, obtained by pairing consecutive cells.

**Count one block.** For every position `t` on the middle path there is exactly one adjacent cell of even index on each neighboring odd path. On a rising ramp the candidates have indices `t−1,t` on the shorter side and `t,t+1` on the longer side, omitting out-of-range positions; the surviving endpoint candidate is even. Reflection exchanges the ramps, and at the central peak both neighboring paths use the shorter-side rule. Thus choose an eligible pair `a < b` on the middle path and decide which side receives `a`. The outer endpoints and all diagonal tiles are then forced. Conversely, the two straight tiles recover `a`, `b`, and the side used by `a`, so this construction is a bijection. If `a = 2i`, there are `j−i` choices for `b`. Therefore each block has `2(1 + 2 + ⋯ + j) = j(j+1)` tilings.

**Multiply the blocks.** If `n` is even, each ramp has blocks with `j = 1,3,…,n−1`. Their product is `n!` per ramp; the unused central even path has a unique diagonal matching. Thus `A = (n!)²`. If `n` is odd, each ramp has `j = 1,3,…,n−2`, giving `(n−1)!` per ramp, and the central block has `j = n`, giving `n(n+1)`. Thus `A = ((n−1)!)² n(n+1) = (n−1)!(n+1)!`. The construction also shows the upper bound is attained. Empty products have value `1`, covering `n = 1`.

In A403080, the row entry `T(n,k)` uses `2k` diagonal tiles, so the final entry of row `n` is `T(n,n(n−1)) = A`. The `n = 0` row is the single empty tiling and agrees with the even formula, since `0! = 1`.
