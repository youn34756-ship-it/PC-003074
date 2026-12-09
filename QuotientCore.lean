import Mathlib

open scoped BigOperators
open Module
noncomputable section

namespace PC003074

/-- Fixed finite-dimensional quotient: a single lifted basis gives unique
    coordinates modulo the denominator subspace. -/
theorem quotientCoordinates {D : Type*} [AddCommGroup D] [Module ℝ D]
    [FiniteDimensional ℝ D] (K : Submodule ℝ D) :
    ∃ (d : ℕ) (b : Fin d → D), ∀ x : D,
      ∃! c : Fin d → ℝ, x - (∑ i, c i • b i) ∈ K := by
  classical
  let d := Module.finrank ℝ (D ⧸ K)
  let B : Basis (Fin d) ℝ (D ⧸ K) := Module.finBasis ℝ (D ⧸ K)
  let b : Fin d → D := fun i => Classical.choose (K.mkQ_surjective (B i))
  have hb (i : Fin d) : K.mkQ (b i) = B i :=
    Classical.choose_spec (K.mkQ_surjective (B i))
  have hs (a : Fin d → ℝ) :
      K.mkQ (∑ i, a i • b i) = B.equivFun.symm a := by
    rw [Basis.equivFun_symm_apply, map_sum]
    simp only [map_smul, hb]
  refine ⟨d, b, fun x => ?_⟩
  have hchar (a : Fin d → ℝ) :
      x - (∑ i, a i • b i) ∈ K ↔ a = B.equivFun (K.mkQ x) := by
    calc
      x - (∑ i, a i • b i) ∈ K ↔
          x - (∑ i, a i • b i) ∈ LinearMap.ker K.mkQ := by
            rw [Submodule.ker_mkQ]
      _ ↔ K.mkQ (x - (∑ i, a i • b i)) = 0 := Iff.rfl
      _ ↔ K.mkQ x = B.equivFun.symm a := by
        rw [map_sub, hs, sub_eq_zero]
      _ ↔ a = B.equivFun (K.mkQ x) := by
        constructor
        · intro h
          rw [h, LinearEquiv.apply_symm_apply]
        · intro h
          rw [h, LinearEquiv.symm_apply_apply]
  exact ⟨B.equivFun (K.mkQ x), (hchar _).2 rfl, fun a ha => (hchar a).1 ha⟩

/-- An arbitrary collection of linear constraints on a finite-dimensional
    vector space is equivalent to a finite subcollection. This removes the
    need to formalize a polynomial degree bound for parameter sampling. -/
theorem finiteConstraintFamily {D ι : Type*} [AddCommGroup D] [Module ℝ D]
    [FiniteDimensional ℝ D] (K : ι → Submodule ℝ D) :
    ∃ s : Finset ι, ∀ x : D, (∀ i ∈ s, x ∈ K i) ↔ ∀ i, x ∈ K i := by
  classical
  have aux : ∀ n : ℕ, ∀ P : Submodule ℝ D, Module.finrank ℝ P = n →
      ∃ s : Finset ι, ∀ x ∈ P, (∀ i ∈ s, x ∈ K i) ↔ ∀ i, x ∈ K i := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro P hd
      by_cases hall : ∀ i, P ≤ K i
      · refine ⟨∅, fun x hx => ⟨fun _ i => hall i hx, ?_⟩⟩
        intro _ i hi
        simp at hi
      · push_neg at hall
        obtain ⟨i, hi⟩ := hall
        have hlt : P ⊓ K i < P := lt_of_le_of_ne inf_le_left (by
          intro he
          apply hi
          calc
            P = P ⊓ K i := he.symm
            _ ≤ K i := inf_le_right)
        have hn : Module.finrank ℝ (P ⊓ K i : Submodule ℝ D) < n := by
          rw [← hd]
          exact Submodule.finrank_lt_finrank_of_lt hlt
        obtain ⟨s, hs⟩ := ih _ hn _ rfl
        refine ⟨insert i s, ?_⟩
        intro x hx
        constructor
        · intro h
          have hx' : x ∈ P ⊓ K i := ⟨hx, h i (Finset.mem_insert_self i s)⟩
          exact (hs x hx').1 (fun j hj => h j (Finset.mem_insert_of_mem hj))
        · exact fun h j _ => h j
  obtain ⟨s, hs⟩ := aux _ ⊤ rfl
  exact ⟨s, fun x => hs x (Submodule.mem_top)⟩

/-- Pointwise eventual upper inclusion plus a common lower inclusion
    implies a single eventual equality of density spaces. -/
theorem uniformConstraintStabilization {D ι : Type*} [AddCommGroup D]
    [Module ℝ D] [FiniteDimensional ℝ D]
    (K : ι → Submodule ℝ D) (W : ℕ → Submodule ℝ D) (good : ℕ → Prop)
    (upper : ∀ i, ∃ N : ℕ, ∀ L, N ≤ L → good L → W L ≤ K i)
    (lower : ∀ L, good L → ∀ x : D, (∀ i, x ∈ K i) → x ∈ W L) :
    ∃ N : ℕ, ∀ L, N ≤ L → good L → ∀ x : D,
      x ∈ W L ↔ ∀ i, x ∈ K i := by
  classical
  obtain ⟨s, hs⟩ := finiteConstraintFamily K
  choose cut hcut using upper
  refine ⟨s.sup cut, ?_⟩
  intro L hL hg x
  constructor
  · intro hx
    apply (hs x).1
    intro i hi
    exact hcut i L (le_trans (Finset.le_sup (f := cut) hi) hL) hg hx
  · exact lower L hg x

end PC003074

#print axioms PC003074.quotientCoordinates
#print axioms PC003074.finiteConstraintFamily
#print axioms PC003074.uniformConstraintStabilization
