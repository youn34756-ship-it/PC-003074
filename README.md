# PC-003074 — AKLT quotient stabilization

Formal proof development. **The registered theorem has been assembled in source, but the complete proof has not yet passed Lean or the official comparator.**

The proof uses exact two-site blocking and a finite product-reference kernel, rather than an approximation in the thermodynamic limit.

- `QuotientCore.lean`: finite-dimensional quotient coordinates and exact cyclic-pattern kernel.
- `TensorCore.lean`: virtual tensors, reconstruction, coordinate transformations, and trace separation.
- `OperatorCore.lean`, `PairingCore.lean`, `CoherentCore.lean`: registered operators, even-chain grouping, and coherent-state representation.
- `WindowCore.lean`, `BondCore.lean`, `PhysicalDefectCore.lean`: reduction of cyclic defects to a product-reference insertion.
- `OperatorStability.lean`: stable kernel of the original translation sum.
- `RingMPSCore.lean`, `LocalScalarCore.lean`, `GlobalScalarCore.lean`: actual periodic AKLT operator action and scalar-space stabilization.
- `FinalAssembly.lean`: exact registered statement assembled from the three stability theorems.

Confirmed intermediate results include the coherent-ket equivalence, the rational gauge, paired translation sums, the product-reference kernel, the canonical blocked defect kernel, and the original operator-density kernel stabilization. The later physical-coordinate and scalar-space bridges are still undergoing compilation and audit. See the GitHub Actions logs for the exact verified revision and axiom dependencies of each declaration.

The pinned Mathlib version matches the registered environment. The script `scripts/assemble_solution.py` creates a standalone candidate source, not a certificate of correctness. No gated task archive is published. No official checker pass is claimed.
