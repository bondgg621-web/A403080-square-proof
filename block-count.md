# Counting the three-chain blocks
Supplement to [proof.md](proof.md) for OEIS A403080. Generated with ChatGPT and not independently verified step by step by the repository maintainer.

## 1. Which indices can be used?
An odd path of length L with one removed vertex u leaves segments of lengths u and L − 1 − u. Both are even exactly when u is even. Removing a < b from the middle path of length 2j leaves lengths a, b − a − 1 and 2j − 1 − b. All three are even exactly when a is even and b is odd. Every remaining even path is matched uniquely by pairing consecutive vertices from its endpoint.

## 2. Why does every eligible pair give two tilings?
Index each chain from zero in the down-right direction. On a rising ramp the chains may be written as (t+q,t) for constant q. A straight edge from position t on the middle chain reaches indices t−1,t on the shorter side and t,t+1 on the longer side, discarding out-of-range values. The longer side retains both candidates; if the shorter side loses one, the surviving endpoint is even. Thus there is exactly one even neighbor on each side. Transposing the board exchanges the ramps. At the central peak each shorter side has candidates t−1,t, with the same endpoint rule.

## 3. The map and its inverse
**Construct:** Choose a < b with a even and b odd, and choose which side receives a. Use the unique even outer neighbor on each assigned side, then pair the remaining segments diagonally. **Recover:** Read the middle endpoints of the two straight tiles, sort them as a < b, and record the side used by a. The parity tests force eligibility; the neighbors and diagonal completions are forced. The operations are inverse.

For a=2i there are j−i choices for b. Multiplying the sum by the two side assignments gives j(j+1).
The square-product context is in [proof.md](proof.md).
