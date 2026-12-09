# PC-003074 — AKLT quotient stabilization

**The full registered theorem is Lean-verified.** The independent modules and the standalone proof both compile with Lean 4.35.0 and the pinned Mathlib revision. The final theorem depends only on `propext`, `Classical.choice`, and `Quot.sound`.

- Registered target: `pc003074_periodicAkltQuotientBasisStabilizes`.
- Standalone source: [submission/Solution.lean](submission/Solution.lean).
- Verified source revision: `3dd1e4c5ba84f5500f4d343aa05a21199ce6ca89`.
- [Successful build 96](https://github.com/youn34756-ship-it/PC-003074/actions/runs/48383695269).
- The proof constructs a valid cutoff `4 * (range + 2)` and uses the same stable density spaces on both even residue classes.

The exact blocked-tensor proof uses a finite product-reference kernel, not a thermodynamic-limit approximation.

- `QuotientCore.lean`: finite-dimensional quotient coordinates and exact cyclic-pattern kernel.
- `TensorCore.lean`: virtual tensors, reconstruction, coordinate transformations, and trace separation.
- `OperatorCore.lean`, `PairingCore.lean`, `CoherentCore.lean`: registered operators, even-chain grouping, and coherent-state representation.
- `WindowCore.lean`, `BondCore.lean`, `PhysicalDefectCore.lean`: reduction of cyclic defects to a product-reference insertion.
- `OperatorStability.lean`: stable kernel of the original translation sum.
- `RingMPSCore.lean`, `LocalScalarCore.lean`, `GlobalScalarCore.lean`: actual periodic AKLT operator action and scalar-space stabilization.
- `FinalAssembly.lean`: exact registered theorem, without additional hypotheses.

The standalone file is generated from the development modules using `scripts/assemble_solution.py`. The workflow also reconstructs the registered challenge with a fingerprint check against the original declarations and runs the pinned Lean comparator. The original gated task archive is not published. **Comparator acceptance has not yet been confirmed.** Build 99 passed standalone Lean compilation and the source fingerprint check, but the structural comparator rejected the constant `PhysicsCommons.PC003074.akltTensor`. The assembly order is being adjusted to reproduce the registered elaboration environment. No official checker verdict is claimed. The verified scope is the registered periodic AKLT stabilization theorem, not every open-boundary and multi-tower part of the broader PC question.
