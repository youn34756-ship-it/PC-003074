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


namespace PC003074

/-- A finite family of equal-or-disjoint nonzero orbit vectors has a kernel
described by the coefficient sums over its orbit classes. This criterion
is independent of the ambient chain length whenever the orbit relation is. -/
theorem orbit_sum_kernel {A B : Type*} [Fintype A]
    (R : A → A → Prop) [DecidableRel R] (f : A → B → ℂ)
    (same : ∀ a a', R a a' → f a = f a')
    (disjoint : ∀ a a' b, f a b ≠ 0 → ¬R a a' → f a' b = 0)
    (nonzero : ∀ a, ∃ b, f a b ≠ 0) (c : A → ℂ) :
    (∀ b, ∑ a, c a * f a b = 0) ↔
      ∀ a, ∑ x ∈ Finset.univ.filter (R a), c x = 0 := by
  classical
  have hs (a : A) (b : B) (hn : f a b ≠ 0) :
      (∑ x, c x * f x b) =
        (∑ x ∈ Finset.univ.filter (R a), c x) * f a b := by
    rw [Finset.sum_mul, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro x _
    by_cases hx : R a x
    · simp [hx, ← same a x hx]
    · simp [hx, disjoint a x b hn hx]
  constructor
  · intro h a
    obtain ⟨b, hb⟩ := nonzero a
    have hz : (∑ x ∈ Finset.univ.filter (R a), c x) * f a b = 0 := by
      rw [← hs a b hb, h b]
    exact (mul_eq_zero.mp hz).resolve_right hb
  · intro h b
    by_cases hn : ∃ a, f a b ≠ 0
    · obtain ⟨a, ha⟩ := hn
      rw [hs a b ha, h a, zero_mul]
    · push_neg at hn
      simp [hn]

/-- A multiple of the modulus with absolute value less than it is zero. -/
theorem short_modEq {a b n : ℤ} (h : a ≡ b [ZMOD n])
    (hlo : -n < a-b) (hhi : a-b < n) : a = b := by
  have h0 : a-b ≡ 0 [ZMOD n] := by
    simpa using h.sub (Int.ModEq.refl b)
  have hd : n ∣ a-b := Int.modEq_zero_iff_dvd.mp h0
  by_cases hp : 0 ≤ a-b
  · have hz := Int.emod_eq_zero_of_dvd hd
    rw [Int.emod_eq_of_lt hp hhi] at hz
    omega
  · have hd' : n ∣ -(a-b) := dvd_neg.mpr hd
    have hz := Int.emod_eq_zero_of_dvd hd'
    rw [Int.emod_eq_of_lt (by omega : 0 ≤ -(a-b)) (by omega : -(a-b) < n)] at hz
    omega

/-- For support contained in a window of width r, a circular translation
matching non-base symbols lifts to one integer translation once L≥2r.
No assumption about the number of non-base symbols is needed. -/
theorem bounded_pattern_shift {A : Type*} (base : A)
    (f g : ℤ → A) (r L t : ℤ) (hL : 2*r ≤ L)
    (hf : ∀ i, f i ≠ base → 0 ≤ i ∧ i < r)
    (hg : ∀ j, g j ≠ base → 0 ≤ j ∧ j < r)
    (forward : ∀ i, f i ≠ base → ∃ j, g j = f i ∧ j-i ≡ t [ZMOD L])
    (backward : ∀ j, g j ≠ base → ∃ i, f i = g j ∧ j-i ≡ t [ZMOD L]) :
    ∃ s : ℤ, ∀ i, f i = g (i+s) := by
  classical
  by_cases hz : ∃ i, f i ≠ base
  · obtain ⟨i, hi⟩ := hz
    obtain ⟨j, hj, ht⟩ := forward i hi
    have hj' : g j ≠ base := by rwa [hj]
    have hif := hf i hi
    have hjg := hg j hj'
    let s := j-i
    have common (u v : ℤ) (hu : 0 ≤ u ∧ u < r) (hv : 0 ≤ v ∧ v < r)
        (hm : v-u ≡ t [ZMOD L]) : v-u = s := by
      apply short_modEq (hm.trans ht.symm)
      · omega
      · omega
    refine ⟨s, ?_⟩
    intro u
    by_cases hu : f u = base
    · by_contra hneq
      have hv : g (u+s) ≠ base := by rw [hu] at hneq; exact Ne.symm hneq
      obtain ⟨v, he, hm⟩ := backward (u+s) hv
      have hfv : f v ≠ base := by rwa [he]
      have hh := common v (u+s) (hf v hfv) (hg (u+s) hv) hm
      have hvu : v = u := by omega
      exact hneq (by simpa [hvu] using he)
    · obtain ⟨v, he, hm⟩ := forward u hu
      have hgv : g v ≠ base := by rwa [he]
      have hh := common u v (hf u hu) (hg v hgv) hm
      have hv : v = u+s := by omega
      simpa [hv] using he.symm
  · push_neg at hz
    refine ⟨0, ?_⟩
    intro i
    rw [add_zero, hz i]
    by_contra hneq
    obtain ⟨j, hj, _⟩ := backward i (Ne.symm hneq)
    exact hneq (by simpa [hz j] using hj)

end PC003074

#print axioms PC003074.orbit_sum_kernel
#print axioms PC003074.short_modEq
#print axioms PC003074.bounded_pattern_shift


namespace PC003074

theorem intCast_zmod_val {L : ℕ} [NeZero L] (x : ZMod L) :
    ((x.val : ℤ) : ZMod L) = x := by
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]

theorem zmod_val_in_interval {L : ℕ} [NeZero L] (i : ℤ)
    (h0 : 0 ≤ i) (hL : i < L) : (((i : ZMod L).val : ℕ) : ℤ) = i := by
  rw [ZMod.val_intCast, Int.emod_eq_of_lt h0 hL]

/-- Two supported words have the same circular translation orbit exactly
when their zero-extensions are integer translates. The relation is
therefore independent of the circumference once it exceeds twice the range. -/
theorem padded_shift_iff {A : Type*} (base : A) (f g : ℤ → A)
    (r : ℤ) (L : ℕ) [NeZero L] (hL : 2*r ≤ (L : ℤ))
    (hf : ∀ i, f i ≠ base → 0 ≤ i ∧ i < r)
    (hg : ∀ j, g j ≠ base → 0 ≤ j ∧ j < r) :
    (∃ t : ZMod L, ∀ x : ZMod L,
      f (x.val : ℤ) = g ((x+t).val : ℤ)) ↔
    ∃ s : ℤ, ∀ i, f i = g (i+s) := by
  constructor
  · rintro ⟨t, ht⟩
    apply bounded_pattern_shift base f g r (L : ℤ) (t.val : ℤ) hL hf hg
    · intro i hi
      have hi' := hf i hi
      let x : ZMod L := i
      have hx : (x.val : ℤ) = i := zmod_val_in_interval i hi'.1 (by omega)
      let j : ℤ := ((x+t).val : ℤ)
      refine ⟨j, ?_, ?_⟩
      · calc
          g j = f (x.val : ℤ) := (ht x).symm
          _ = f i := by rw [hx]
      · apply (ZMod.intCast_eq_intCast_iff (j-i) (t.val : ℤ) L).1
        push_cast
        have hj : (j : ZMod L) = x+t := intCast_zmod_val (x+t)
        rw [hj, ZMod.natCast_zmod_val]
        change x+t-x = t
        abel
    · intro j hj
      have hj' := hg j hj
      let x : ZMod L := (j : ZMod L)-t
      have hxt : x+t = (j : ZMod L) := by dsimp [x]; abel
      have hxj : ((x+t).val : ℤ) = j := by
        rw [hxt]
        exact zmod_val_in_interval j hj'.1 (by omega)
      let i : ℤ := (x.val : ℤ)
      refine ⟨i, ?_, ?_⟩
      · calc
          f i = g ((x+t).val : ℤ) := ht x
          _ = g j := by rw [hxj]
      · apply (ZMod.intCast_eq_intCast_iff (j-i) (t.val : ℤ) L).1
        push_cast
        have hi : (i : ZMod L) = x := intCast_zmod_val x
        rw [hi, ZMod.natCast_zmod_val]
        dsimp [x]
        abel
  · rintro ⟨s, hs⟩
    refine ⟨(s : ZMod L), ?_⟩
    intro x
    let i : ℤ := (x.val : ℤ)
    let j : ℤ := ((x+(s : ZMod L)).val : ℤ)
    change f i = g j
    have hi : (i : ZMod L) = x := intCast_zmod_val x
    have hj : (j : ZMod L) = x+(s : ZMod L) := intCast_zmod_val _
    by_cases hn : f i = base
    · by_contra hneq
      have hgj : g j ≠ base := by rw [hn] at hneq; exact Ne.symm hneq
      have hfg : f (j-s) = g j := by
        simpa using hs (j-s)
      have hfs : f (j-s) ≠ base := by rwa [hfg]
      have hb := hf (j-s) hfs
      have hcast : ((j-s : ℤ) : ZMod L) = x := by
        push_cast
        rw [hj]
        abel
      have hv : (x.val : ℤ) = j-s := by
        rw [← hcast]
        exact zmod_val_in_interval (j-s) hb.1 (by omega)
      have he : i = j-s := hv
      exact hneq (by rw [he, hfg])
    · have hgi : g (i+s) ≠ base := by rwa [← hs i]
      have hb := hg (i+s) hgi
      have hcast : ((i+s : ℤ) : ZMod L) = x+(s : ZMod L) := by
        push_cast
        rw [hi]
      have hv : j = i+s := by
        dsimp [j]
        rw [← hcast]
        exact zmod_val_in_interval (i+s) hb.1 (by omega)
      rw [hv]
      exact hs i

end PC003074

#print axioms PC003074.padded_shift_iff


namespace PC003074

def cycleShift {G A : Type*} [Add G] (t : G) (w : G → A) : G → A :=
  fun x => w (x+t)

noncomputable def orbitCount {G A : Type*} [Add G] [Fintype G]
    (w v : G → A) : ℕ := by
  classical
  exact ∑ t : G, if cycleShift t w = v then 1 else 0

def orbitVector {G A : Type*} [Add G] [Fintype G] (w v : G → A) : ℂ :=
  (orbitCount w v : ℂ)

theorem orbitVector_nonzero_iff {G A : Type*} [Add G] [Fintype G]
    (w v : G → A) :
    orbitVector w v ≠ 0 ↔ ∃ t : G, cycleShift t w = v := by
  classical
  have h : orbitVector w v ≠ 0 ↔ orbitCount w v ≠ 0 := by
    simp [orbitVector]
  rw [h]
  constructor
  · intro hn
    by_contra he
    push_neg at he
    apply hn
    simp [orbitCount, he]
  · rintro ⟨t, ht⟩
    have hle : (if cycleShift t w = v then (1:ℕ) else 0) ≤
        ∑ u : G, if cycleShift u w = v then 1 else 0 :=
      Finset.single_le_sum (f := fun u : G => if cycleShift u w = v then 1 else 0)
        (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)
    rw [if_pos ht] at hle
    intro hz
    change (∑ u : G, if cycleShift u w = v then (1:ℕ) else 0) = 0 at hz
    omega

theorem orbitVector_shift {G A : Type*} [AddGroup G] [Fintype G]
    (t : G) (w v : G → A) :
    orbitVector (cycleShift t w) v = orbitVector w v := by
  classical
  unfold orbitVector orbitCount
  congr 1
  refine Fintype.sum_equiv (Equiv.addRight t) _ _ ?_
  intro u
  have he : cycleShift u (cycleShift t w) = cycleShift (u+t) w := by
    funext x
    simp [cycleShift, add_assoc]
  rw [he]
  rfl

open scoped Classical in
/-- Cyclic sums of padded local product-basis patterns have the same
linear kernel for all circumferences at least twice the support range. -/
theorem productPatternKernel
    {A S : Type*} [Fintype A] (base : S) (w : A → ℤ → S)
    (r : ℤ) (support : ∀ a i, w a i ≠ base → 0 ≤ i ∧ i < r)
    (L : ℕ) [NeZero L] (hL : 2*r ≤ (L:ℤ)) (c : A → ℂ) :
    (∀ v : ZMod L → S, ∑ a, c a * orbitVector (fun x => w a (x.val : ℤ)) v = 0)
      ↔
    ∀ a, (∑ b ∈ Finset.univ.filter
      (fun b => ∃ s : ℤ, ∀ i, w a i = w b (i+s)), c b) = 0 := by
  classical
  let R : A → A → Prop := fun a b => ∃ s : ℤ, ∀ i, w a i = w b (i+s)
  let pad : A → ZMod L → S := fun a x => w a (x.val : ℤ)
  change (∀ v, ∑ a, c a * orbitVector (pad a) v = 0) ↔
    ∀ a, (∑ b ∈ Finset.univ.filter (R a), c b) = 0
  apply orbit_sum_kernel R (fun a v => orbitVector (pad a) v) ?_ ?_ ?_ c
  · intro a b hab
    obtain ⟨t, ht⟩ := (padded_shift_iff base (w a) (w b) r L hL
      (support a) (support b)).2 hab
    have he : pad a = cycleShift t (pad b) := funext ht
    funext v
    rw [he, orbitVector_shift]
  · intro a b v ha hn
    by_contra hb
    obtain ⟨t, ht⟩ := (orbitVector_nonzero_iff (pad a) v).1 ha
    obtain ⟨u, hu⟩ := (orbitVector_nonzero_iff (pad b) v).1 hb
    apply hn
    apply (padded_shift_iff base (w a) (w b) r L hL (support a) (support b)).1
    refine ⟨u-t, ?_⟩
    intro x
    have hh := congrFun (ht.trans hu.symm) (x-t)
    change pad a (x-t+t) = pad b (x-t+u) at hh
    rw [sub_add_cancel] at hh
    change pad a x = pad b (x+(u-t))
    rw [hh]
    congr 1
    abel
  · intro a
    refine ⟨pad a, (orbitVector_nonzero_iff _ _).2 ⟨0, ?_⟩⟩
    funext x
    simp [cycleShift]

end PC003074

#print axioms PC003074.orbitVector_nonzero_iff
#print axioms PC003074.orbitVector_shift
#print axioms PC003074.productPatternKernel


namespace PC003074

/-- Zero-extension of a local word to the integer line. -/
def extendWord {S : Type*} {r : ℕ} (base : S) (a : Fin r → S) (i : ℤ) : S :=
  if h : 0 ≤ i ∧ i < (r : ℤ) then a ⟨i.toNat, by omega⟩ else base

theorem extendWord_support {S : Type*} {r : ℕ} (base : S) (a : Fin r → S)
    (i : ℤ) (h : extendWord base a i ≠ base) : 0 ≤ i ∧ i < (r : ℤ) := by
  by_contra hh
  exact h (dif_neg hh)

def ringPad {S : Type*} {r L : ℕ} (base : S) (a : Fin r → S) : ZMod L → S :=
  fun x => extendWord base a (x.val : ℤ)

def ringWindow {r L : ℕ} (t : ZMod L) (i : Fin r) : ZMod L :=
  t + (i.val : ZMod L)

theorem ringWindow_injective {r L : ℕ} [NeZero L] (hr : r ≤ L) (t : ZMod L) :
    Function.Injective (ringWindow (r := r) t) := by
  intro i j hij
  have h : (i.val : ZMod L) = (j.val : ZMod L) := add_left_cancel hij
  have he := congrArg ZMod.val h
  rw [ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hr),
    ZMod.val_natCast_of_lt (lt_of_lt_of_le j.isLt hr)] at he
  exact Fin.ext he

def ringPattern {S : Type*} {r L : ℕ} (base : S) (a : Fin r → S) (t : ZMod L) :
    ZMod L → S := cycleShift (-t) (ringPad base a)

theorem ringPattern_on {S : Type*} {r L : ℕ} [NeZero L] (hr : r ≤ L)
    (base : S) (a : Fin r → S) (t : ZMod L) (i : Fin r) :
    ringPattern base a t (ringWindow t i) = a i := by
  have h : ringWindow t i + -t = (i.val : ZMod L) := by
    unfold ringWindow
    abel
  simp only [ringPattern, cycleShift, ringPad, h,
    ZMod.val_natCast_of_lt (lt_of_lt_of_le i.isLt hr)]
  unfold extendWord
  rw [dif_pos ⟨by positivity, by exact_mod_cast i.isLt⟩]
  congr

theorem ringPattern_off {S : Type*} {r L : ℕ} [NeZero L] (base : S)
    (a : Fin r → S) (t x : ZMod L) (hx : ¬ ∃ i : Fin r, ringWindow t i = x) :
    ringPattern base a t x = base := by
  by_contra hn
  have h := extendWord_support base a ((x + -t).val : ℤ) hn
  have hlt : (x + -t).val < r := by exact_mod_cast h.2
  apply hx
  refine ⟨⟨(x + -t).val,hlt⟩, ?_⟩
  simp only [ringWindow, ZMod.natCast_zmod_val]
  abel

open scoped Classical in
/-- The sum of one-hot padded words over all positions is the orbit vector. -/
theorem ringPattern_count {S : Type*} {r L : ℕ} [NeZero L]
    (base : S) (a : Fin r → S) (w : ZMod L → S) :
    (∑ t : ZMod L, if w = ringPattern base a t then (1 : ℂ) else 0) =
      orbitVector (ringPad base a) w := by
  classical
  unfold orbitVector orbitCount
  rw [Nat.cast_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro t
  change (if w = cycleShift (-t) (ringPad base a) then (1:ℂ) else 0) =
    ((if cycleShift (-t) (ringPad base a) = w then (1:ℕ) else 0) : ℂ)
  by_cases h : w = cycleShift (-t) (ringPad base a)
  · rw [if_pos h, if_pos h.symm]
    norm_num
  · rw [if_neg h, if_neg (Ne.symm h)]
    norm_num

open scoped Classical in
/-- Exact stable kernel criterion for a cyclic sum of arbitrary local
coefficient vectors in a one-hot product basis. -/
theorem ringPattern_sum_kernel {S : Type*} [Fintype S] {r L : ℕ} [NeZero L]
    (base : S) (hL : 2*r ≤ L) (c : (Fin r → S) → ℂ) :
    (∀ w : ZMod L → S,
      ∑ t : ZMod L, ∑ a : Fin r → S,
        c a * (if w = ringPattern base a t then (1 : ℂ) else 0) = 0) ↔
      ∀ a : Fin r → S,
        (∑ b ∈ Finset.univ.filter (fun b =>
          ∃ s : ℤ, ∀ i, extendWord base a i = extendWord base b (i+s)), c b) = 0 := by
  classical
  have he (w : ZMod L → S) :
      (∑ t : ZMod L, ∑ a : Fin r → S,
        c a * (if w = ringPattern base a t then (1 : ℂ) else 0)) =
      ∑ a : Fin r → S, c a * orbitVector (ringPad base a) w := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro a _
    rw [← Finset.mul_sum, ringPattern_count]
  simp only [he]
  exact productPatternKernel base (extendWord base) (r : ℤ)
    (fun a i => extendWord_support base a i) L (by exact_mod_cast hL) c

end PC003074

#print axioms PC003074.ringWindow_injective
#print axioms PC003074.ringPattern_on
#print axioms PC003074.ringPattern_off
#print axioms PC003074.ringPattern_sum_kernel
