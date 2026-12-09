# PC-3074 work log

The registered target is the eventual stabilization of the translation-invariant Type-II quotient of the complete periodic AKLT tower. The broader problem also asks for dimensions, representatives and other boundary conditions; those are outside this proof's registered scope.

1. Reduced the problem to stability of three finite-dimensional density subspaces: scalar densities, locally scalar densities and the translation-sum kernel.
2. Proved the exact cyclic-pattern kernel stability by reducing to finite reference-state insertions; checked both local operator and blocked virtual-matrix formulations.
3. Proved the coherent-state representation of the actual matrix-power tower and exact rational-gauge equivalence, including all zero tower levels.
4. Proved two-site block injectivity, complementary trace separation, cyclic trace rotation, and equality of the actual periodic operator action with the blocked defect insertion.
5. Combined the three stable density subspaces into the exact registered conclusion. A valid cutoff is 4*(range+2), with the same stabilized spaces on both even residue classes.
6. Builds 95 and 96 compiled all modules and the standalone Solution.lean using Lean 4.35.0 and Mathlib 56a005855ea17e0b0958f73ec801ae140b0a1679. The registered theorem uses only propext, Classical.choice and Quot.sound.
7. Build 99 independently confirmed the normalized original-declaration SHA-256 fingerprint and compiled the standalone proof. The comparator rejected a structural mismatch of akltTensor; see check_output.txt. Reordering the standalone declarations to match the challenge's elaboration environment is under verification. No A/L4 verdict is claimed.

Reproduction: follow .github/workflows/lean.yml; run python3 scripts/assemble_solution.py Solution.lean, lake env lean Solution.lean, then the fingerprint-checked comparator preparation and lake comparator --config=comparator.json. The original gated archive is not redistributed.

Sources: the PC-3074 problem page and registered task package, arXiv:2209.03377 and arXiv:2611.00203 (physics context); the pinned Mathlib and Lean comparator source code (formal implementation). The proof was developed with ChatGPT GPT-6.2, using GitHub Actions for Lean compilation.

Verified builds: https://github.com/youn34756-ship-it/PC-003074/actions/runs/48383605125 and https://github.com/youn34756-ship-it/PC-003074/actions/runs/48383695269.
Comparator reproduction: https://github.com/youn34756-ship-it/PC-003074/actions/runs/48384024802.

A complete redacted chat trajectory has not been exported. The public commits and CI logs document the development and validation history, but are not a replacement for a full trajectory.

8. Build 102 (revision 2e85fcaa4e000efe82519ff206fa86417dc09026) passed the original declaration fingerprint, structural comparator and independent Lean kernel replay. The fix was to elaborate the registered declarations first in the standalone source, matching their original elaboration environment. The log states "Lean default kernel accepts the solution" and "Your solution is okay!" The exact accepted source is now published at submission/Solution.lean.
9. The supplied task's unmodified check.py was copied to scripts/check.py; its source SHA-256 is checked against the user's original archive before execution. The registered-check workflow reproduces the original scoring process in the GitHub runner with the pinned Lean/Mathlib, reconstructed fingerprint-verified challenge and runner-specific dependency paths. This is not an organiser-hosted rerun. At this point the scoring-script JSON is still pending.

Accepted comparator: https://github.com/youn34756-ship-it/PC-003074/actions/runs/48386852396
Scoring workflow: https://github.com/youn34756-ship-it/PC-003074/actions/runs/48388559383

10. The original scoring script returned the following JSON in the adapted GitHub runner: {"valid": true, "level": "A", "milestone": "L4", "score": 1, "message": "accepted 1/1: ['pc003074_periodicAkltQuotientBasisStabilizes']; time all:140s"}
https://github.com/youn34756-ship-it/PC-003074/actions/runs/48389063899
