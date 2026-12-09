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


namespace PC003074

/-- Abstract final assembly: stable preimages under the translation-sum maps
give a single lifted quotient basis, including uniqueness of the coordinates.
No claim is made here that the AKLT-specific preimages are already stable. -/
theorem basis_of_stable_preimages
    {D : Type*} [AddCommGroup D] [Module ℝ D] [FiniteDimensional ℝ D]
    {E : ℕ → Type*} [∀ L, AddCommGroup (E L)] [∀ L, Module ℝ (E L)]
    (T : ∀ L, D →ₗ[ℝ] E L)
    (V I : ∀ L, Submodule ℝ (E L)) (W K : Submodule ℝ D)
    (good : ℕ → Prop) (N : ℕ)
    (hW : ∀ L, N ≤ L → good L → W = (V L).comap (T L))
    (hK : ∀ L, N ≤ L → good L → K = (I L).comap (T L))
    (hcover : ∀ L, N ≤ L → good L → V L ≤ LinearMap.range (T L)) :
    ∃ (d : ℕ) (b : Fin d → D), (∀ i, b i ∈ W) ∧
      ∀ L, N ≤ L → good L →
        (∀ i, T L (b i) ∈ V L) ∧
        ∀ H ∈ V L, ∃! c : Fin d → ℝ,
          H - ∑ i, c i • T L (b i) ∈ I L := by
  classical
  let K' : Submodule ℝ W := K.comap W.subtype
  obtain ⟨d, b, hb⟩ := quotientCoordinates K'
  refine ⟨d, fun i => (b i : D), fun i => (b i).property, ?_⟩
  intro L hL hg
  have hw := hW L hL hg
  have hk := hK L hL hg
  constructor
  · intro i
    have hm : W ≤ (V L).comap (T L) := hw.le
    exact hm (b i).property
  · intro H hH
    obtain ⟨x, hx⟩ := hcover L hL hg hH
    have hxW : x ∈ W := by
      rw [hw]
      change T L x ∈ V L
      rw [hx]
      exact hH
    let xW : W := ⟨x, hxW⟩
    let F : W →ₗ[ℝ] E L := (T L).comp W.subtype
    have hf (y : W) : F y ∈ I L ↔ y ∈ K' := by
      change T L (y : D) ∈ I L ↔ (y : D) ∈ K
      rw [hk]
      rfl
    have hFx : F xW = H := hx
    have hFb (i : Fin d) : F (b i) = T L (b i : D) := rfl
    have heq (c : Fin d → ℝ) :
        H - ∑ i, c i • T L (b i : D) ∈ I L ↔
          xW - ∑ i, c i • b i ∈ K' := by
      rw [← hf]
      rw [map_sub, map_sum, hFx]
      simp only [map_smul, hFb]
    obtain ⟨c, hc, hu⟩ := hb xW
    exact ⟨c, (heq c).2 hc, fun c' hc' => hu c' ((heq c').1 hc')⟩

end PC003074

#print axioms PC003074.basis_of_stable_preimages
