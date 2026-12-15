# Reproducing the A403080 square certificate

This directory contains the 33 Lean source modules in the closure of `SquareProof.proof : SquareTarget.Statement`. The target states both the bound on actual diagonal edges and an exact count of all extremizing physical matchings via a bijection with two inverse laws. The theorem quantifies over positive square half-widths only. Generic geometry/assembly lemmas are supporting infrastructure; the directory does not contain a rectangle-count theorem.

Use official Lean **4.19.0**, commit `6caaee842e94`, with Std only. No mathlib download or previous Lean build outputs are required. Run the clean-build script from this directory:

```sh
bash verify-lean.sh /path/to/lean
```

```powershell
./verify-lean.ps1 -LeanPath 'C:\path\to\lean.exe'
```

Both scripts copy source into a new temporary directory. A clean build passed on Windows and Linux. The final declaration should print only `propext`, `Classical.choice`, and `Quot.sound` under `#print axioms`. See `SquareEndpointAudit.diagonalCount_edges` for the link between endpoint counting and physical diagonal edges. For a separate finite enumeration, run `node ../verify-square.js` from this directory.

For scope, attribution and AI disclosure, see the [repository README](../README.md).
