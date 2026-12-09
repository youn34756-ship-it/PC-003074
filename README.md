# PC-003074 — AKLT quotient stabilization

Formal proof development, not a completed submission. The final registered target is the eventual fixed-range quotient basis for the periodic AKLT scar tower. The initial modules prove general finite-dimensional reduction lemmas and an explicit two-site tensor reconstruction.

- `QuotientCore.lean`: quotient coordinates, finite selection of constraints, and a conditional uniform stabilization reduction.
- `TensorCore.lean`: two-site reconstruction in the rational virtual gauge.
- The AKLT-specific cyclic null-insertion necessity and local scalar-space identification still have to be formalized. The registered theorem is not yet proved.

The pinned Mathlib version matches the public environment dependency. No gated task archive is published. No official checker pass is claimed.
