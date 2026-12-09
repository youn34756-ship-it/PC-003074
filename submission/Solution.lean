import Mathlib


/- Development module: QuotientCore -/
section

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
theorem ringPattern_count {S : Type*} [DecidableEq S] {r L : ℕ} [NeZero L]
    (base : S) (a : Fin r → S) (w : ZMod L → S) :
    (∑ t : ZMod L, if w = ringPattern base a t then (1 : ℂ) else 0) =
      orbitVector (ringPad base a) w := by
  classical
  unfold orbitVector orbitCount
  rw [Nat.cast_sum]
  refine Fintype.sum_equiv (Equiv.neg _) _ _ ?_
  intro t
  simp only [ringPattern, Equiv.neg_apply]
  by_cases h : w = cycleShift (-t) (ringPad base a)
  · simp [h]
  · have h' : cycleShift (-t) (ringPad base a) ≠ w := Ne.symm h
    simp [h,h']

open scoped Classical in
/-- Exact stable kernel criterion for a cyclic sum of arbitrary local
coefficient vectors in a one-hot product basis. -/
theorem ringPattern_sum_kernel {S : Type*} [Fintype S] [DecidableEq S] {r L : ℕ} [NeZero L]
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

end

end


/- Development module: TensorCore -/
section

open scoped Matrix BigOperators
noncomputable section

namespace PC003074

abbrev VirtualMat := Matrix (Fin 2) (Fin 2) ℂ

/-- Rational gauge of the spin-1 AKLT tensors, with the staggered
    coherent raising parameter absorbed into the plus tensor. -/
def aPlus (z : ℂ) : VirtualMat := !![0, 2; -z, 0]
def aZero : VirtualMat := !![-1, 0; 0, 1]
def aMinus : VirtualMat := !![0, 0; -1, 0]

/-- Explicit reconstruction from four consecutive two-site products.
    The second site has parameter -z. No spectral or injectivity
    assumption is used. -/
theorem twoSiteReconstruction (z : ℂ) (X : VirtualMat) :
    X = X 1 1 • (aZero * aZero) +
      (z * (-X 0 1 / 2) - X 1 0) • (aZero * aMinus) +
      (-X 0 1 / 2) • (aZero * aPlus (-z)) +
      ((X 1 1 - X 0 0) / 2) • (aPlus z * aMinus) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aPlus, aZero, aMinus, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

end PC003074

#print axioms PC003074.twoSiteReconstruction


namespace PC003074

/-- Left transfer map in the rational AKLT gauge, for real raising parameter. -/
def leftTransfer (z : ℝ) (X : VirtualMat) : VirtualMat :=
  (aPlus (z : ℂ)).conjTranspose * X * aPlus (z : ℂ) +
  aZero.conjTranspose * X * aZero +
  aMinus.conjTranspose * X * aMinus

/-- Entrywise form: diagonal and off-diagonal sectors do not mix. -/
theorem leftTransfer_entries (z : ℝ) (X : VirtualMat) :
    leftTransfer z X =
      !![X 0 0 + (1 + (z : ℂ)^2) * X 1 1,
        -X 0 1 - 2 * (z : ℂ) * X 1 0;
        -X 1 0 - 2 * (z : ℂ) * X 0 1, X 1 1 + 4 * X 0 0] := by
  have htwo : (starRingEnd ℂ) 2 = 2 := by
    calc
      (starRingEnd ℂ) 2 = (starRingEnd ℂ) (1+1) := by norm_num
      _ = 2 := by rw [map_add, map_one]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftTransfer, aPlus, aZero, aMinus, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, htwo] <;> ring

def blockTransfer (z : ℝ) (X : VirtualMat) : VirtualMat :=
  leftTransfer (-z) (leftTransfer z X)

theorem blockTransfer_entries (z : ℝ) (X : VirtualMat) :
    blockTransfer z X =
      !![(1 + 4 * (1 + (z : ℂ)^2)) * X 0 0 +
          2 * (1 + (z : ℂ)^2) * X 1 1,
        (1 - 4 * (z : ℂ)^2) * X 0 1;
        (1 - 4 * (z : ℂ)^2) * X 1 0,
        8 * X 0 0 + (1 + 4 * (1 + (z : ℂ)^2)) * X 1 1] := by
  rw [blockTransfer, leftTransfer_entries, leftTransfer_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Two diagonal eigenspaces and the off-diagonal eigenspace.
The positive diagonal eigenmatrix gives a canonical left metric. -/
def metricPlus (z : ℝ) : VirtualMat :=
  !![(Real.sqrt (1+z^2) : ℂ), 0; 0, 2]
def metricMinus (z : ℝ) : VirtualMat :=
  !![(Real.sqrt (1+z^2) : ℂ), 0; 0, -2]
def offDiagonal (X : VirtualMat) : VirtualMat :=
  !![0, X 0 1; X 1 0, 0]

theorem metricPlus_eigen (z : ℝ) :
    leftTransfer z (metricPlus z) =
      ((1 + 2 * Real.sqrt (1+z^2) : ℝ) : ℂ) • metricPlus z := by
  have hz : 0 ≤ 1 + z^2 := by positivity
  have h : ((Real.sqrt (1+z^2) : ℝ) : ℂ)^2 = 1 + (z : ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt hz
  rw [leftTransfer_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricPlus] <;>
    push_cast <;> ring_nf <;> rw [h] <;> ring

theorem metricMinus_eigen (z : ℝ) :
    leftTransfer z (metricMinus z) =
      ((1 - 2 * Real.sqrt (1+z^2) : ℝ) : ℂ) • metricMinus z := by
  have hz : 0 ≤ 1 + z^2 := by positivity
  have h : ((Real.sqrt (1+z^2) : ℝ) : ℂ)^2 = 1 + (z : ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt hz
  rw [leftTransfer_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricMinus] <;>
    push_cast <;> ring_nf <;> rw [h] <;> ring

theorem offDiagonal_block_eigen (z : ℝ) (X : VirtualMat) :
    blockTransfer z (offDiagonal X) =
      (1 - 4 * (z : ℂ)^2) • offDiagonal X := by
  rw [blockTransfer_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [offDiagonal]

/-- The two nonleading eigenvalues of the two-site transfer are
strictly inside the circle of the leading eigenvalue. -/
theorem transfer_spectral_gap (z : ℝ) :
    let s := Real.sqrt (1+z^2)
    0 < 1 + 2*s ∧
    |1 - 2*s| < 1 + 2*s ∧
    |1 - 4*z^2| < (1 + 2*s)^2 := by
  dsimp only
  have hz : 0 ≤ 1 + z^2 := by positivity
  have hs := Real.sq_sqrt hz
  have hspos : 0 < Real.sqrt (1+z^2) := Real.sqrt_pos.2 (by positivity)
  refine ⟨by linarith, abs_lt.2 ⟨by linarith, by linarith⟩, ?_⟩
  apply abs_lt.2
  constructor <;> nlinarith [sq_nonneg z]

end PC003074

#print axioms PC003074.leftTransfer_entries
#print axioms PC003074.blockTransfer_entries
#print axioms PC003074.metricPlus_eigen
#print axioms PC003074.metricMinus_eigen
#print axioms PC003074.offDiagonal_block_eigen
#print axioms PC003074.transfer_spectral_gap


namespace PC003074

/-- Virtual intertwiners of adjacent AKLT tensors are common scalars.
This proves the final two-by-two step of the telescope-kernel calculation
without a spectral theorem. -/
theorem virtualIntertwinerScalar (z : ℂ) (C D : VirtualMat)
    (hzero : C * aZero = aZero * D)
    (hminus : C * aMinus = aMinus * D)
    (hplus : C * aPlus z = aPlus z * D) :
    ∃ c : ℂ, C = c • (1 : VirtualMat) ∧ D = c • (1 : VirtualMat) := by
  have hz (i j : Fin 2) := congrArg (fun M : VirtualMat => M i j) hzero
  have hm (i j : Fin 2) := congrArg (fun M : VirtualMat => M i j) hminus
  have hp (i j : Fin 2) := congrArg (fun M : VirtualMat => M i j) hplus
  have h00 : -C 0 0 = -D 0 0 := by
    simpa [aZero, Matrix.mul_apply, Fin.sum_univ_two] using hz 0 0
  have h01 : C 0 1 = -D 0 1 := by
    simpa [aZero, Matrix.mul_apply, Fin.sum_univ_two] using hz 0 1
  have h10 : -C 1 0 = D 1 0 := by
    simpa [aZero, Matrix.mul_apply, Fin.sum_univ_two] using hz 1 0
  have h11 : C 1 1 = D 1 1 := by
    simpa [aZero, Matrix.mul_apply, Fin.sum_univ_two] using hz 1 1
  have hm00 : -C 0 1 = 0 := by
    simpa [aMinus, Matrix.mul_apply, Fin.sum_univ_two] using hm 0 0
  have hm10 : -C 1 1 = -D 0 0 := by
    simpa [aMinus, Matrix.mul_apply, Fin.sum_univ_two] using hm 1 0
  have hp11 : 2 * C 1 0 = -z * D 0 1 := by
    simpa [aPlus, Matrix.mul_apply, Fin.sum_univ_two, mul_comm] using hp 1 1
  have hd00 : D 0 0 = C 0 0 := by linear_combination h00
  have hc01 : C 0 1 = 0 := by linear_combination -hm00
  have hd01 : D 0 1 = 0 := by linear_combination h01 - hc01
  have hc11 : C 1 1 = C 0 0 := by linear_combination -hm10 + hd00
  have hc10 : C 1 0 = 0 := by
    rw [hd01, mul_zero] at hp11
    linear_combination hp11 / 2
  have hd10 : D 1 0 = 0 := by linear_combination -h10 - hc10
  have hd11 : D 1 1 = C 0 0 := by linear_combination -h11 + hc11
  refine ⟨C 0 0, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.one_apply, hc01, hc10, hc11]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.one_apply, hd00, hd01, hd10, hd11]

/-- General list product with alternating site parity. -/
def alternatingProduct {α M : Type*} [Monoid M]
    (A : Bool → α → M) : Bool → List α → M
  | _, [] => 1
  | p, a :: w => A p a * alternatingProduct A (!p) w

def advanceParity {α : Type*} : Bool → List α → Bool
  | p, [] => p
  | p, _ :: w => advanceParity (!p) w

/-- Peeling a fixed-length virtual tensor with an invertible zero tensor.
The hypothesis is the last-zero part of the homogeneous telescope equation. -/
theorem telescope_peel {α M : Type*} [Monoid M]
    (A : Bool → α → M) (zero : α) (Z : M) (hZ : Z * Z = 1)
    (N : ℕ) (B : Bool → List α → M)
    (hB : ∀ p a w, w.length + 1 = N →
      B p (a :: w) * Z = A p a * B (!p) (w ++ [zero])) :
    ∀ u v p, u.length + v.length = N →
      B p (u ++ v) = alternatingProduct A p u *
        B (advanceParity p u) (v ++ List.replicate u.length zero) * Z^u.length := by
  intro u
  induction u with
  | nil =>
    intro v p _
    simp [alternatingProduct, advanceParity]
  | cons a u ih =>
    intro v p hv
    have hl : (u ++ v).length + 1 = N := by
      simp only [List.length_append, List.length_cons] at hv ⊢
      omega
    have hstep : B p (a :: (u ++ v)) =
        A p a * B (!p) ((u ++ v) ++ [zero]) * Z := by
      calc
        _ = (B p (a :: (u ++ v)) * Z) * Z := by rw [mul_assoc, hZ, mul_one]
        _ = _ := by rw [hB p a (u ++ v) hl]
    have hl' : u.length + (v ++ [zero]).length = N := by
      simp only [List.length_append, List.length_cons, List.length_nil] at hv ⊢
      omega
    have hi := ih (v ++ [zero]) (!p) hl'
    change B p (a :: (u ++ v)) =
        (A p a * alternatingProduct A (!p) u) *
          B (advanceParity (!p) u) (v ++ List.replicate (u.length + 1) zero) *
            Z^(u.length + 1)
    rw [hstep, List.append_assoc, hi, pow_succ, List.replicate_succ]
    simp only [List.append_assoc, List.singleton_append, mul_assoc]

end PC003074

#print axioms PC003074.virtualIntertwinerScalar
#print axioms PC003074.telescope_peel


namespace PC003074

/-- The four matrix units reached by an invertible change of the blocked
physical alphabet. The remaining five physical labels can be assigned zero. -/
def matrixUnitTensor (a : Fin 2 × Fin 2) : VirtualMat :=
  fun i j => if i = a.1 ∧ j = a.2 then 1 else 0

/-- The exact blocked transfer has rank one after the physical basis change.
This replaces the asymptotic spectral argument by an algebraic identity. -/
theorem matrixUnitTransfer (X : VirtualMat) :
    (∑ a : Fin 2 × Fin 2,
      (matrixUnitTensor a).conjTranspose * X * matrixUnitTensor a) =
      X.trace • (1 : VirtualMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixUnitTensor, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.trace, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

def exactTransfer (X : VirtualMat) : VirtualMat :=
  (1/2 : ℂ) • (∑ a : Fin 2 × Fin 2,
      (matrixUnitTensor a).conjTranspose * X * matrixUnitTensor a)

theorem exactTransfer_formula (X : VirtualMat) :
    exactTransfer X = (X.trace / 2) • (1 : VirtualMat) := by
  rw [exactTransfer, matrixUnitTransfer, smul_smul]
  congr 1
  ring

theorem exactTransfer_idempotent (X : VirtualMat) :
    exactTransfer (exactTransfer X) = exactTransfer X := by
  rw [exactTransfer_formula, exactTransfer_formula]
  simp [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]

/-- Iterated endomorphisms, with no topology or spectral assumptions. -/
def iterLinear {U : Type*} [AddCommGroup U] [Module ℂ U]
    (K : U →ₗ[ℂ] U) (f : U) : ℕ → U
  | 0 => f
  | n+1 => K (iterLinear K f n)

def gaugeSum {U : Type*} [AddCommGroup U] [Module ℂ U]
    (K : U →ₗ[ℂ] U) (f : U) : ℕ → U
  | 0 => 0
  | n+1 => f + K (gaugeSum K f n)

theorem gaugeSum_telescope {U : Type*} [AddCommGroup U] [Module ℂ U]
    (K : U →ₗ[ℂ] U) (f : U) (n : ℕ) :
    gaugeSum K f n - K (gaugeSum K f n) = f - iterLinear K f n := by
  induction n with
  | zero => simp [gaugeSum, iterLinear]
  | succ n ih =>
    simp only [gaugeSum, iterLinear]
    calc
      f + K (gaugeSum K f n) - K (f + K (gaugeSum K f n)) =
          f + K (gaugeSum K f n - K (gaugeSum K f n)) - K f := by
            rw [map_add, map_sub]
            abel
      _ = _ := by rw [ih, map_sub]; abel

/-- A finite left-gauge decomposition. If iterating the contraction reaches
the normal tensor, the telescope potential is an explicit finite sum. -/
theorem finiteGaugeDecomposition
    {D U : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup U] [Module ℂ U]
    (F : D →ₗ[ℂ] U) (δ : U →ₗ[ℂ] D) (K : U →ₗ[ℂ] U)
    (ref : D) (m : U) (hFref : F ref = m)
    (hFδ : ∀ b, F (δ b) = K b - b)
    (x : D) (n : ℕ) (hiter : ∃ a : ℂ, iterLinear K (F x) n = a • m) :
    ∃ (a : ℂ) (b : U) (c : D),
      x = a • ref + δ b + c ∧ F c = 0 := by
  obtain ⟨a, ha⟩ := hiter
  let b := -gaugeSum K (F x) n
  have hb : K b - b = F x - a • m := by
    dsimp [b]
    rw [map_neg]
    calc
      -K (gaugeSum K (F x) n) - -gaugeSum K (F x) n =
          gaugeSum K (F x) n - K (gaugeSum K (F x) n) := by abel
      _ = _ := by rw [gaugeSum_telescope, ha]
  refine ⟨a, b, x - a • ref - δ b, ?_, ?_⟩
  · abel
  · rw [map_sub, map_sub, map_smul, hFref, hFδ, hb]
    abel

end PC003074

#print axioms PC003074.matrixUnitTransfer
#print axioms PC003074.exactTransfer_formula
#print axioms PC003074.exactTransfer_idempotent
#print axioms PC003074.gaugeSum_telescope
#print axioms PC003074.finiteGaugeDecomposition


namespace PC003074

/-- Explicit splitting of a linear map having a linear right inverse. -/
def splitSurjection {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (s : W →ₗ[ℂ] V) (hs : ∀ y, f (s y) = y) :
    V ≃ₗ[ℂ] (LinearMap.ker f × W) where
  toFun x := (⟨x-s (f x), by simp [LinearMap.mem_ker, hs]⟩, f x)
  invFun p := (p.1 : V) + s p.2
  left_inv x := by
    change x-s (f x)+s (f x) = x
    abel
  right_inv p := by
    rcases p with ⟨u,y⟩
    have hu : f (u : V) = 0 := u.property
    apply Prod.ext
    · apply Subtype.ext
      change (u : V) + s y - s (f ((u : V)+s y)) = (u : V)
      rw [map_add, hu, hs, zero_add]
      abel
    · change f ((u : V)+s y) = y
      rw [map_add, hu, hs, zero_add]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change (x+y)-s (f (x+y)) = x-s (f x)+(y-s (f y))
      rw [map_add, map_add]
      abel
    · exact map_add f x y
  map_smul' a x := by
    apply Prod.ext
    · apply Subtype.ext
      change a • x-s (f (a • x)) = a • (x-s (f x))
      rw [map_smul, map_smul, smul_sub]
    · exact map_smul f a x

/-- Surjective maps with the same finite-dimensional domain and codomain
differ by a linear change of coordinates in the domain. -/
theorem surjectiveMapsEquivalent
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f g : V →ₗ[ℂ] W) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ x, f (e x) = g x := by
  classical
  obtain ⟨sf, hsf⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  obtain ⟨sg, hsg⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  have hf' (y : W) : f (sf y) = y := DFunLike.congr_fun hsf y
  have hg' (y : W) : g (sg y) = y := DFunLike.congr_fun hsg y
  have hdimf := LinearMap.finrank_range_add_finrank_ker f
  have hdimg := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 hf, finrank_top] at hdimf
  rw [LinearMap.range_eq_top.2 hg, finrank_top] at hdimg
  have heq : Module.finrank ℂ (LinearMap.ker g) =
      Module.finrank ℂ (LinearMap.ker f) := by omega
  let ek : LinearMap.ker g ≃ₗ[ℂ] LinearMap.ker f :=
    LinearEquiv.ofFinrankEq _ _ heq
  let e := (splitSurjection g sg hg').trans
    ((ek.prodCongr (LinearEquiv.refl ℂ W)).trans (splitSurjection f sf hf').symm)
  refine ⟨e, fun x => ?_⟩
  change f ((ek ⟨x-sg (g x), by simp [LinearMap.mem_ker, hg']⟩ : LinearMap.ker f) +
      sf (g x)) = g x
  rw [map_add]
  have hz : f (ek ⟨x-sg (g x), by simp [LinearMap.mem_ker, hg']⟩ : LinearMap.ker f) = 0 :=
    (ek ⟨x-sg (g x), by simp [LinearMap.mem_ker, hg']⟩).property
  rw [hz, hf', zero_add]

/-- Linear map associated to a finite tensor family. -/
def tensorFamilyMap {A W : Type*} [Fintype A] [AddCommGroup W] [Module ℂ W]
    (F : A → W) : (A → ℂ) →ₗ[ℂ] W where
  toFun c := ∑ a, c a • F a
  map_add' c d := by
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' k c := by
    simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem tensorFamilyMap_single {A W : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup W] [Module ℂ W] (F : A → W) (a : A) :
    tensorFamilyMap F (Pi.single a 1) = F a := by
  change (∑ i, (Pi.single a 1 : A → ℂ) i • F i) = F a
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

abbrev BlockAlphabet := Fin 3 × Fin 3

def physicalA (z : ℂ) (a : Fin 3) : VirtualMat :=
  ![aPlus z, aZero, aMinus] a

def physicalBlock (z : ℂ) (a : BlockAlphabet) : VirtualMat :=
  physicalA z a.1 * physicalA (-z) a.2

theorem physicalBlock_surjective (z : ℂ) :
    Function.Surjective (tensorFamilyMap (physicalBlock z)) := by
  intro X
  classical
  refine ⟨X 1 1 • Pi.single ((1,1) : BlockAlphabet) 1 +
    (z * (-X 0 1 / 2) - X 1 0) • Pi.single ((1,2) : BlockAlphabet) 1 +
    (-X 0 1 / 2) • Pi.single ((1,0) : BlockAlphabet) 1 +
    ((X 1 1 - X 0 0)/2) • Pi.single ((0,2) : BlockAlphabet) 1, ?_⟩
  simp only [map_add, map_smul, tensorFamilyMap_single, physicalBlock, physicalA,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact (twoSiteReconstruction z X).symm

/-- Four active matrix-unit labels and five zero labels. -/
def canonicalBlock (a : BlockAlphabet) : VirtualMat :=
  fun i j => if a.1.val = i.val ∧ a.2.val = j.val then 1 else 0

theorem canonicalBlock_surjective :
    Function.Surjective (tensorFamilyMap canonicalBlock) := by
  intro X
  classical
  refine ⟨X 0 0 • Pi.single ((0,0) : BlockAlphabet) 1 +
    X 0 1 • Pi.single ((0,1) : BlockAlphabet) 1 +
    X 1 0 • Pi.single ((1,0) : BlockAlphabet) 1 +
    X 1 1 • Pi.single ((1,1) : BlockAlphabet) 1, ?_⟩
  simp only [map_add, map_smul, tensorFamilyMap_single]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [canonicalBlock]

/-- Every coherent AKLT blocked tensor admits the matrix-unit form by an
invertible local coordinate change, not just for generic parameters. -/
theorem physicalBlock_canonicalize (z : ℂ) :
    ∃ e : (BlockAlphabet → ℂ) ≃ₗ[ℂ] (BlockAlphabet → ℂ),
      ∀ a : BlockAlphabet,
        (∑ b, e (Pi.single a 1) b • physicalBlock z b) = canonicalBlock a := by
  obtain ⟨e, he⟩ := surjectiveMapsEquivalent
    (tensorFamilyMap (physicalBlock z)) (tensorFamilyMap canonicalBlock)
    (physicalBlock_surjective z) canonicalBlock_surjective
  refine ⟨e, fun a => ?_⟩
  have h := he (Pi.single a 1)
  rw [tensorFamilyMap_single] at h
  exact h

end PC003074

#print axioms PC003074.surjectiveMapsEquivalent
#print axioms PC003074.physicalBlock_surjective
#print axioms PC003074.canonicalBlock_surjective
#print axioms PC003074.physicalBlock_canonicalize


namespace PC003074

/-- The active virtual vector corresponding to a physical leg. -/
def leg (a : Fin 3) (i : Fin 2) : ℂ :=
  if a.val = i.val then 1 else 0

def outer (u v : Fin 2 → ℂ) : VirtualMat := fun i j => u i * v j

def bond (b a : Fin 3) : ℂ := ∑ i : Fin 2, leg b i * leg a i

theorem canonicalBlock_outer (a : BlockAlphabet) :
    canonicalBlock a = outer (leg a.1) (leg a.2) := by
  ext i j
  by_cases hi : a.1.val = i.val <;> by_cases hj : a.2.val = j.val <;>
    simp [canonicalBlock, outer, leg, hi, hj]

theorem outer_mul_scaled (u v x y : Fin 2 → ℂ) (c : ℂ) :
    outer u v * (c • outer x y) =
      (c * ∑ i : Fin 2, v i * x i) • outer u y := by
  ext i j
  simp [outer, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The internal clean bonds of a list of blocked sites. -/
def pathWeight (b : Fin 3) : List BlockAlphabet → ℂ
  | [] => 1
  | a :: rest => bond b a.1 * pathWeight a.2 rest

def lastLeg (b : Fin 3) : List BlockAlphabet → Fin 3
  | [] => b
  | a :: rest => lastLeg a.2 rest

/-- Product of a nonempty string of canonical blocks is an outer product
of its two boundary legs times the product of all internal bond factors. -/
theorem canonicalBlock_product (p : BlockAlphabet) (w : List BlockAlphabet) :
    ((p :: w).map canonicalBlock).prod =
      pathWeight p.2 w • outer (leg p.1) (leg (lastLeg p.2 w)) := by
  induction w generalizing p with
  | nil =>
    simp [pathWeight, lastLeg, canonicalBlock_outer]
  | cons a rest ih =>
    change canonicalBlock p * ((a::rest).map canonicalBlock).prod =
      (bond p.2 a.1 * pathWeight a.2 rest) •
        outer (leg p.1) (leg (lastLeg a.2 rest))
    rw [ih a, canonicalBlock_outer, outer_mul_scaled]
    simp [bond, mul_comm]

def boundaryAmplitude (D : VirtualMat) (b a : Fin 3) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, leg b i * D i j * leg a j

theorem trace_defect_outer (D : VirtualMat) (a b : Fin 3) (c : ℂ) :
    (D * (c • outer (leg a) (leg b))).trace =
      c * boundaryAmplitude D b a := by
  simp [Matrix.trace, Matrix.mul_apply, outer, boundaryAmplitude, Fin.sum_univ_two]
  ring

/-- Exact local-defect amplitude, with all sites outside the defect
reduced to a product of clean bonds. -/
theorem canonical_defect_trace (D : VirtualMat)
    (p : BlockAlphabet) (w : List BlockAlphabet) :
    (D * ((p::w).map canonicalBlock).prod).trace =
      pathWeight p.2 w * boundaryAmplitude D (lastLeg p.2 w) p.1 := by
  rw [canonicalBlock_product, trace_defect_outer]

theorem boundaryAmplitude_one (b a : Fin 3) :
    boundaryAmplitude (1 : VirtualMat) b a = bond b a := by
  simp [boundaryAmplitude, bond, Fin.sum_univ_two, Matrix.one_apply]

end PC003074

#print axioms PC003074.canonicalBlock_outer
#print axioms PC003074.canonicalBlock_product
#print axioms PC003074.canonical_defect_trace
#print axioms PC003074.boundaryAmplitude_one


namespace PC003074

/-- A vector polynomial over the complex numbers vanishes identically
if and only if every coefficient vanishes. -/
theorem vectorPolynomial_zero_iff {I : Type*} (N : ℕ) (v : ℕ → I → ℂ) :
    (∀ z : ℂ, ∀ i : I, (∑ n ∈ Finset.range N, v n i * z^n) = 0) ↔
    ∀ n < N, ∀ i : I, v n i = 0 := by
  classical
  constructor
  · intro h n hn i
    let P : Polynomial ℂ := ∑ j ∈ Finset.range N, Polynomial.monomial j (v j i)
    have hP : P = 0 := by
      apply Polynomial.funext
      intro z
      simpa [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using h z i
    have hc : P.coeff n = v n i := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hj
        simp [hj, Ne.symm hj]
      · intro hnot
        exact (hnot (Finset.mem_range.2 hn)).elim
    rw [← hc, hP, Polynomial.coeff_zero]
  · intro h z i
    apply Finset.sum_eq_zero
    intro n hn
    rw [h n (Finset.mem_range.1 hn) i, zero_mul]

abbrev Ket (L : ℕ) := (Fin L → Fin 3) → ℂ

/-- Site raising, directly in the computational basis. The only nonzero
transition is from spin -1 to spin +1. -/
def siteRaise {L : ℕ} (j : Fin L) : Module.End ℂ (Ket L) where
  toFun ψ w := if w j = 0 then ψ (Function.update w j 2) else 0
  map_add' ψ φ := by
    funext w
    by_cases h : w j = 0 <;> simp [h]
  map_smul' c ψ := by
    funext w
    by_cases h : w j = 0 <;> simp [h]

theorem siteRaise_square {L : ℕ} (j : Fin L) :
    (siteRaise j)^2 = 0 := by
  apply LinearMap.ext
  intro ψ
  funext w
  change siteRaise j (siteRaise j ψ) w = 0
  by_cases h : w j = 0 <;> simp [siteRaise, h]

theorem siteRaise_commute {L : ℕ} (j k : Fin L) :
    Commute (siteRaise j) (siteRaise k) := by
  by_cases h : j = k
  · subst k
    exact Commute.refl _
  show siteRaise j * siteRaise k = siteRaise k * siteRaise j
  apply LinearMap.ext
  intro ψ
  funext w
  change siteRaise j (siteRaise k ψ) w = siteRaise k (siteRaise j ψ) w
  by_cases hj : w j = 0 <;> by_cases hk : w k = 0 <;>
    simp [siteRaise, hj, hk, Function.update_of_ne h, Function.update_of_ne (Ne.symm h),
      Function.update_comm h]

/-- Finite-dimensional polynomial span of a nilpotent tower. -/
def coherentPolynomial {I : Type*}
    (Q : Module.End ℂ (I → ℂ)) (g : I → ℂ) (N : ℕ) (z : ℂ) : I → ℂ :=
  ∑ n ∈ Finset.range N, (z^n * (n.factorial : ℂ)⁻¹) • ((Q^n) g)

theorem tower_coherent_scalar_iff {I : Type*}
    (Q H : Module.End ℂ (I → ℂ)) (g : I → ℂ) (N : ℕ)
    (hN : Q^N = 0) (energy : ℂ) :
    (∀ z : ℂ, H (coherentPolynomial Q g N z) =
        energy • coherentPolynomial Q g N z) ↔
    ∀ n : ℕ, H ((Q^n) g) = energy • ((Q^n) g) := by
  classical
  let B : Module.End ℂ (I → ℂ) := H - energy • LinearMap.id
  let v : ℕ → I → ℂ := fun n => (n.factorial : ℂ)⁻¹ • B ((Q^n) g)
  have hEval (z : ℂ) (i : I) :
      B (coherentPolynomial Q g N z) i =
        ∑ n ∈ Finset.range N, v n i * z^n := by
    simp only [coherentPolynomial, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, v]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hB (x : I → ℂ) : H x = energy • x ↔ B x = 0 := by
    change H x = energy • x ↔ H x - energy • x = 0
    exact sub_eq_zero.symm
  constructor
  · intro h n
    have hzero : ∀ z : ℂ, ∀ i : I, (∑ k ∈ Finset.range N, v k i * z^k) = 0 := by
      intro z i
      rw [← hEval]
      rw [(hB _).1 (h z)]
      rfl
    by_cases hn : n < N
    · apply (hB _).2
      funext i
      have hz := (vectorPolynomial_zero_iff N v).1 hzero n hn i
      change (n.factorial : ℂ)⁻¹ * B ((Q^n) g) i = 0 at hz
      have hnz : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hnz)
    · have hpow : Q^n = 0 := pow_eq_zero_of_le (by omega) hN
      simp [hpow]
  · intro h z
    apply (hB _).2
    funext i
    rw [hEval]
    apply Finset.sum_eq_zero
    intro n _
    simp [v, (hB _).1 (h n)]

end PC003074

#print axioms PC003074.vectorPolynomial_zero_iff
#print axioms PC003074.siteRaise_square
#print axioms PC003074.siteRaise_commute
#print axioms PC003074.tower_coherent_scalar_iff


namespace PC003074

/-- Product of the same coordinate map at every site. -/
def tensorLift {I A : Type*} [Fintype I] (K : Matrix A A ℂ) :
    Matrix (I → A) (I → A) ℂ :=
  fun w v => ∏ i : I, K (w i) (v i)

theorem tensorLift_mul {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (K J : Matrix A A ℂ) :
    tensorLift (I := I) K * tensorLift (I := I) J = tensorLift (I := I) (K*J) := by
  classical
  ext w v
  simp only [Matrix.mul_apply, tensorLift]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]

theorem tensorLift_one {I A : Type*} [Fintype I] [DecidableEq A] :
    tensorLift (I := I) (1 : Matrix A A ℂ) = 1 := by
  classical
  ext w v
  by_cases h : w = v
  · subst v
    simp [tensorLift, Matrix.one_apply]
  · have he : ∃ i, w i ≠ v i := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := he
    have hz : (∏ j : I, (1 : Matrix A A ℂ) (w j) (v j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Matrix.one_apply, hi]
    simpa [tensorLift, Matrix.one_apply, h] using hz

theorem tensorLift_preserves_zero {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    [DecidableEq A] (K J : Matrix A A ℂ) (h : J*K = 1)
    (ψ : (I → A) → ℂ) :
    (tensorLift (I := I) K).mulVec ψ = 0 ↔ ψ = 0 := by
  classical
  have hj : tensorLift (I := I) J * tensorLift (I := I) K = 1 := by
    rw [tensorLift_mul, h, tensorLift_one]
  constructor
  · intro hψ
    have h' := congrArg (fun v => (tensorLift (I := I) J).mulVec v) hψ
    simpa [Matrix.mulVec_mulVec, hj] using h'
  · intro hψ
    simp [hψ]

/-- A single bond vector has just two equal nonzero coordinates. One
elementary row operation sends it to the distinguished product basis state. -/
def bondNormalize : (BlockAlphabet → ℂ) ≃ₗ[ℂ] (BlockAlphabet → ℂ) where
  toFun v p := if p = (1,1) then v p - v (0,0) else v p
  invFun v p := if p = (1,1) then v p + v (0,0) else v p
  left_inv v := by
    funext p
    by_cases hp : p = (1,1) <;> simp [hp]
  right_inv v := by
    funext p
    by_cases hp : p = (1,1) <;> simp [hp]
  map_add' x y := by
    funext p
    by_cases hp : p = (1,1) <;> simp [hp] <;> ring
  map_smul' c x := by
    funext p
    by_cases hp : p = (1,1) <;> simp [hp, mul_sub]

theorem bondNormalize_reference :
    bondNormalize (fun p : BlockAlphabet => bond p.1 p.2) =
      (Pi.single ((0,0) : BlockAlphabet) 1 : BlockAlphabet → ℂ) := by
  funext p
  rcases p with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [bondNormalize, bond, leg, Fin.sum_univ_two, Pi.single_apply]

end PC003074

#print axioms PC003074.tensorLift_mul
#print axioms PC003074.tensorLift_one
#print axioms PC003074.tensorLift_preserves_zero
#print axioms PC003074.bondNormalize_reference


namespace PC003074

/-- Coordinate changes on a product vector factor into single-site actions. -/
theorem tensorLift_product_action {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (K : Matrix A A ℂ) (v : I → A → ℂ) (w : I → A) :
    (tensorLift (I := I) K).mulVec (fun x => ∏ i : I, v i (x i)) w =
      ∏ i : I, (K.mulVec (v i)) (w i) := by
  classical
  simp only [Matrix.mulVec, dotProduct, tensorLift]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]

/-- A product of one-hot vectors is the one-hot vector of the full word. -/
theorem wordDelta_factor {I A : Type*} [Fintype I] [DecidableEq A]
    (w v : I → A) :
    (∏ i : I, if w i = v i then (1 : ℂ) else 0) =
      if w = v then 1 else 0 := by
  classical
  by_cases h : w = v
  · subst v
    simp
  · have hex : ∃ i, w i ≠ v i := by
      by_contra hh
      push_neg at hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := hex
    have hz : (∏ j : I, if w j = v j then (1 : ℂ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    simp [h,hz]

/-- Invertible single-site coordinates send every product of inverse
basis vectors to the associated full-word basis vector. -/
theorem tensorLift_inverse_columns {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (K J : Matrix A A ℂ) (h : K*J = 1)
    (v w : I → A) :
    (tensorLift (I := I) K).mulVec (fun x => ∏ i : I, J (x i) (v i)) w =
      if w = v then 1 else 0 := by
  calc
    _ = ∏ i : I, (K.mulVec (fun a => J a (v i))) (w i) :=
      tensorLift_product_action K (fun i a => J a (v i)) w
    _ = _ := ?_
  have he (i : I) : K.mulVec (fun a => J a (v i)) (w i) =
      if w i = v i then 1 else 0 := by
    change (K*J) (w i) (v i) = _
    rw [h, Matrix.one_apply]
  simp only [he]
  exact wordDelta_factor w v

end PC003074

#print axioms PC003074.tensorLift_product_action
#print axioms PC003074.wordDelta_factor
#print axioms PC003074.tensorLift_inverse_columns


namespace PC003074

/-- Expansion of an ordered product of locally transformed matrices.
This uses genuine multilinearity and does not commute the virtual matrices. -/
theorem weightedMatrixProduct {S : Type*} [Fintype S] (n : ℕ)
    (A : Fin n → S → VirtualMat) (c : Fin n → S → ℂ) :
    (∑ w : Fin n → S, (∏ i : Fin n, c i (w i)) •
      (List.ofFn (fun i : Fin n => A i (w i))).prod) =
    (List.ofFn (fun i : Fin n => ∑ a : S, c i a • A i a)).prod := by
  classical
  let F := MultilinearMap.mkPiAlgebraFin ℂ n VirtualMat
  change (∑ w : Fin n → S, (∏ i : Fin n, c i (w i)) •
    F (fun i => A i (w i))) = F (fun i => ∑ a : S, c i a • A i a)
  rw [F.map_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact (F.map_smul_univ (fun i => c i (w i)) (fun i => A i (w i))).symm

theorem alternatingProduct_append {S M : Type*} [Monoid M]
    (A : Bool → S → M) (p : Bool) (u v : List S) :
    alternatingProduct A p (u++v) =
      alternatingProduct A p u * alternatingProduct A (advanceParity p u) v := by
  induction u generalizing p with
  | nil => simp [alternatingProduct, advanceParity]
  | cons a u ih => simp [alternatingProduct, advanceParity, ih, mul_assoc]

theorem aZero_square : aZero * aZero = (1 : VirtualMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aZero, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem tracePairing_nondegenerate (D : VirtualMat)
    (h : ∀ X : VirtualMat, (D * X).trace = 0) : D = 0 := by
  ext i j
  have hz := h (matrixUnitTensor (j,i))
  fin_cases i <;> fin_cases j <;>
    simpa [matrixUnitTensor, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using hz

/-- The two-site trace tests separate every virtual defect matrix. -/
theorem twoSite_trace_separating (z : ℂ) (D : VirtualMat)
    (h : ∀ a : BlockAlphabet, (D * physicalBlock z a).trace = 0) :
    D = 0 := by
  apply tracePairing_nondegenerate D
  intro X
  obtain ⟨c,hc⟩ := physicalBlock_surjective z X
  rw [← hc]
  change (D * ∑ a : BlockAlphabet, c a • physicalBlock z a).trace = 0
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp [Matrix.mul_smul, Matrix.trace_smul, h]

def staggeredTensor (z : ℂ) (p : Bool) (a : Fin 3) : VirtualMat :=
  physicalA (if p then -z else z) a

theorem zeroWord_product (z : ℂ) (p : Bool) (n : ℕ) :
    alternatingProduct (staggeredTensor z) p (List.replicate n (1 : Fin 3)) =
      aZero^n := by
  induction n generalizing p with
  | zero => simp [alternatingProduct]
  | succ n ih =>
    simp [List.replicate_succ, alternatingProduct, staggeredTensor, physicalA,
      ih, pow_succ']

theorem aZero_pow_involution (n : ℕ) : aZero^n * aZero^n = 1 := by
  rw [← pow_add]
  have he : n+n = 2*n := by omega
  rw [he, pow_mul, pow_two, aZero_square, one_pow]

/-- Every complement of at least two sites separates all virtual matrix
coefficients, for every coherent parameter and both starting parities. -/
theorem longComplement_trace_separating (z : ℂ) (p : Bool) (n : ℕ)
    (D : VirtualMat)
    (h : ∀ w : List (Fin 3), w.length = n+2 →
      (D * alternatingProduct (staggeredTensor z) p w).trace = 0) :
    D = 0 := by
  let Z := aZero^n
  have hz : Z*Z = 1 := aZero_pow_involution n
  have ht : ∀ a : BlockAlphabet,
      (Z*D * physicalBlock (if p then -z else z) a).trace = 0 := by
    intro a
    have hh := h (a.1 :: a.2 :: List.replicate n (1 : Fin 3)) (by simp)
    have he : alternatingProduct (staggeredTensor z) p
        (a.1 :: a.2 :: List.replicate n (1 : Fin 3)) =
        physicalBlock (if p then -z else z) a * Z := by
      cases p <;>
        simp [alternatingProduct, staggeredTensor, physicalBlock, zeroWord_product, Z, mul_assoc]
    rw [he, ← mul_assoc, Matrix.trace_mul_comm (D * physicalBlock (if p then -z else z) a) Z] at hh
    simpa [mul_assoc] using hh
  have hzero := twoSite_trace_separating (if p then -z else z) (Z*D) ht
  calc
    D = Z * (Z*D) := by rw [← mul_assoc, hz, one_mul]
    _ = 0 := by rw [hzero,mul_zero]

end PC003074

#print axioms PC003074.weightedMatrixProduct
#print axioms PC003074.alternatingProduct_append
#print axioms PC003074.twoSite_trace_separating
#print axioms PC003074.longComplement_trace_separating

end

end


/- Development module: OperatorCore -/
section

open scoped BigOperators Matrix

namespace PhysicsCommons.PC003074

noncomputable section

-- The public mathematical definitions used by the registered theorem.
abbrev Word (length : ℕ) := Fin length → Fin 3
abbrev SpinOperator (length : ℕ) := Matrix (Word length) (Word length) ℂ

def blockSite {length range : ℕ} (start : Fin length) (offset : Fin range) :
    Fin length :=
  ⟨(start.val + offset.val) % length, Nat.mod_lt _ (Nat.zero_lt_of_lt start.isLt)⟩

def embed {length range : ℕ} (density : SpinOperator range) (start : Fin length) :
    SpinOperator length := by
  classical
  exact fun row column =>
    if ∀ site : Fin length, (∀ offset : Fin range, blockSite start offset ≠ site) →
        row site = column site then
      density (fun offset => row (blockSite start offset))
        (fun offset => column (blockSite start offset))
    else 0

def translateSum (length : ℕ) {range : ℕ} (density : SpinOperator range) :
    SpinOperator length :=
  ∑ start : Fin length, embed density start

def akltTensor (spin : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, ↑(Real.sqrt 2); 0, 0], !![-1, 0; 0, 1], !![0, 0; -↑(Real.sqrt 2), 0]] spin

def groundKet (length : ℕ) (word : Word length) : ℂ :=
  (List.ofFn (fun site : Fin length => akltTensor (word site))).prod.trace

def raiseOne : SpinOperator 1 :=
  fun row column => if row 0 = 0 ∧ column 0 = 2 then 1 else 0

def staggeredRaise (length : ℕ) : SpinOperator length :=
  ∑ site : Fin length, ((-1 : ℂ) ^ site.val) • embed raiseOne site

def towerKet (length n : ℕ) : Word length → ℂ :=
  ((staggeredRaise length) ^ n).mulVec (groundKet length)

def actsByCommonScalar {length : ℕ} (hamiltonian : SpinOperator length) : Prop :=
  ∃ energy : ℝ, ∀ n : ℕ,
    hamiltonian.mulVec (towerKet length n) = (energy : ℂ) • towerKet length n

def inScalarSpace (range : ℕ) {length : ℕ} (hamiltonian : SpinOperator length) : Prop :=
  actsByCommonScalar hamiltonian ∧
    ∃ density : SpinOperator range, density.IsHermitian ∧
      translateSum length density = hamiltonian

def inTypeI (range : ℕ) {length : ℕ} (hamiltonian : SpinOperator length) : Prop :=
  ∃ density : SpinOperator range, density.IsHermitian ∧
    translateSum length density = hamiltonian ∧
    ∀ start : Fin length, actsByCommonScalar (embed density start)

/-- Hermitian local densities form a real linear subspace. -/
def hermitianSpace (r : ℕ) : Submodule ℝ (SpinOperator r) where
  carrier := {h | h.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' := by
    intro a b ha hb
    exact Matrix.IsHermitian.add ha hb
  smul_mem' := by
    intro c a ha
    exact Matrix.IsHermitian.smul ha (by simp [IsSelfAdjoint])

/-- Real-linearity of the registered local embedding. -/
def embedLinear (L r : ℕ) (j : Fin L) : SpinOperator r →ₗ[ℝ] SpinOperator L where
  toFun h := embed h j
  map_add' a b := by
    classical
    ext u v
    simp only [embed, Matrix.add_apply]
    split <;> simp_all
  map_smul' c a := by
    classical
    ext u v
    simp only [embed, Matrix.smul_apply]
    split <;> simp_all

def translateLinear (L r : ℕ) : SpinOperator r →ₗ[ℝ] SpinOperator L :=
  ∑ j : Fin L, embedLinear L r j

@[simp] theorem embedLinear_apply (L r : ℕ) (j : Fin L) (h : SpinOperator r) :
    embedLinear L r j h = embed h j := rfl

@[simp] theorem translateLinear_apply (L r : ℕ) (h : SpinOperator r) :
    translateLinear L r h = translateSum L h := by
  simp [translateLinear, translateSum, LinearMap.sum_apply]

/-- Real subspace of operators with one common real scalar on the full tower. -/
def commonScalarSubspace (L : ℕ) : Submodule ℝ (SpinOperator L) where
  carrier := {H | actsByCommonScalar H}
  zero_mem' := by
    refine ⟨0, fun n => ?_⟩
    simp
  add_mem' := by
    rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, fun n => ?_⟩
    rw [Matrix.add_mulVec, ha, hb, Complex.ofReal_add, add_smul]
  smul_mem' := by
    rintro a H ⟨b, hb⟩
    refine ⟨a*b, fun n => ?_⟩
    rw [Matrix.smul_mulVec, hb]
    ext i
    simp [Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_assoc]

abbrev HermitianDensity (r : ℕ) := ↥(hermitianSpace r)

def sumDensityLinear (L r : ℕ) : HermitianDensity r →ₗ[ℝ] SpinOperator L :=
  (translateLinear L r).comp (hermitianSpace r).subtype

@[simp] theorem sumDensityLinear_apply (L r : ℕ) (h : HermitianDensity r) :
    sumDensityLinear L r h = translateSum L (h : SpinOperator r) := by
  simp [sumDensityLinear]

def scalarSpace (L r : ℕ) : Submodule ℝ (SpinOperator L) :=
  commonScalarSubspace L ⊓ LinearMap.range (sumDensityLinear L r)

def locallyScalarDensities (L r : ℕ) : Submodule ℝ (HermitianDensity r) :=
  ⨅ j : Fin L,
    (commonScalarSubspace L).comap ((embedLinear L r j).comp (hermitianSpace r).subtype)

def typeISpace (L r : ℕ) : Submodule ℝ (SpinOperator L) :=
  (locallyScalarDensities L r).map (sumDensityLinear L r)

@[simp] theorem locallyScalarDensities_iff (L r : ℕ) (h : HermitianDensity r) :
    h ∈ locallyScalarDensities L r ↔
      ∀ j : Fin L, actsByCommonScalar (embed (h : SpinOperator r) j) := by
  simp only [locallyScalarDensities, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.comp_apply, Submodule.subtype_apply, embedLinear_apply]
  rfl

theorem scalarSpace_iff (L r : ℕ) (H : SpinOperator L) :
    H ∈ scalarSpace L r ↔ inScalarSpace r H := by
  constructor
  · rintro ⟨ha, h, hh⟩
    exact ⟨ha, (h : SpinOperator r), h.property, by simpa using hh⟩
  · rintro ⟨ha, h, hh, he⟩
    refine ⟨ha, ⟨⟨h,hh⟩, ?_⟩⟩
    simpa using he

theorem typeISpace_iff (L r : ℕ) (H : SpinOperator L) :
    H ∈ typeISpace L r ↔ inTypeI r H := by
  constructor
  · rintro ⟨h, hh, he⟩
    exact ⟨(h : SpinOperator r), h.property, by simpa using he,
      (locallyScalarDensities_iff L r h).1 hh⟩
  · rintro ⟨h, hh, he, hloc⟩
    refine ⟨⟨h,hh⟩, (locallyScalarDensities_iff L r ⟨h,hh⟩).2 hloc, ?_⟩
    simpa using he

theorem typeI_preimage (L r : ℕ) :
    (typeISpace L r).comap (sumDensityLinear L r) =
      locallyScalarDensities L r ⊔ LinearMap.ker (sumDensityLinear L r) := by
  exact Submodule.comap_map_eq _ _

/-- The single-site embedding agrees with computational-basis raising. -/
theorem blockSite_one {L : ℕ} (j : Fin L) (o : Fin 1) :
    blockSite j o = j := by
  have ho : o.val = 0 := by omega
  apply Fin.ext
  simp [blockSite, ho, Nat.mod_eq_of_lt j.isLt]

theorem raiseOne_embed_entry {L : ℕ} (j : Fin L) (w v : Word L) :
    embed raiseOne j w v =
      if w j = 0 ∧ v = Function.update w j 2 then 1 else 0 := by
  classical
  have hout :
      (∀ site : Fin L, (∀ offset : Fin 1, blockSite j offset ≠ site) →
        w site = v site) ↔ ∀ i : Fin L, i ≠ j → w i = v i := by
    simp only [blockSite_one]
    constructor
    · intro h i hi
      exact h i (fun _ => Ne.symm hi)
    · intro h i hi
      exact h i (Ne.symm (hi 0))
  have heq : (∀ i : Fin L, i ≠ j → w i = v i) ∧ v j = 2 ↔
      v = Function.update w j 2 := by
    constructor
    · rintro ⟨h,hj⟩
      funext i
      by_cases hi : i = j
      · subst i
        simpa using hj
      · rw [Function.update_of_ne hi]
        exact (h i hi).symm
    · rintro rfl
      exact ⟨fun i hi => (Function.update_of_ne hi _ _).symm, by simp⟩
  unfold embed
  by_cases ho : ∀ i : Fin L, i ≠ j → w i = v i
  · rw [if_pos (hout.mpr ho)]
    simp only [raiseOne, blockSite_one]
    by_cases hv : v j = 2
    · have he := heq.mp ⟨ho, hv⟩
      simp [hv, he]
    · have he : v ≠ Function.update w j 2 := fun he => hv (heq.mpr he).2
      simp [hv, he]
  · rw [if_neg (fun h => ho (hout.mp h))]
    have he : v ≠ Function.update w j 2 := fun he => ho (heq.mpr he).1
    simp [he]

theorem raiseOne_embed_action {L : ℕ} (j : Fin L) (ψ : Word L → ℂ)
    (w : Word L) :
    (embed raiseOne j).mulVec ψ w =
      if w j = 0 then ψ (Function.update w j 2) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, raiseOne_embed_entry]
  by_cases h : w j = 0
  · simp only [h, true_and, if_true]
    rw [Finset.sum_eq_single (Function.update w j 2)]
    · simp
    · intro v _ hv
      simp [hv]
    · simp
  · simp [h]

/-- The scalar-space preimage imposes just the common-scalar condition:
representability is automatic on the local-density domain. -/
theorem scalarSpace_preimage_iff (L r : ℕ) (h : HermitianDensity r) :
    h ∈ (scalarSpace L r).comap (sumDensityLinear L r) ↔
    actsByCommonScalar (translateSum L (h : SpinOperator r)) := by
  change sumDensityLinear L r h ∈ scalarSpace L r ↔ _
  rw [scalarSpace_iff]
  constructor
  · exact fun x => by simpa using x.1
  · intro x
    refine ⟨?_, (h : SpinOperator r), h.property, ?_⟩
    · simpa using x
    · simp

/-- Every operator in the scalar space has a Hermitian density preimage. -/
theorem scalarSpace_range (L r : ℕ) :
    scalarSpace L r ≤ LinearMap.range (sumDensityLinear L r) := by
  intro H hH
  exact hH.2

/-- Embedding the local identity gives the full identity, including
the case of a wrapped block. -/
theorem embed_one {L r : ℕ} (j : Fin L) :
    embed (1 : SpinOperator r) j = (1 : SpinOperator L) := by
  classical
  ext w v
  simp only [embed, Matrix.one_apply]
  by_cases he : w = v
  · subst v
    simp
  · have hh : ¬(∀ i : Fin L, w i = v i) := fun h => he (funext h)
    by_cases ho : ∀ site : Fin L,
        (∀ offset : Fin r, blockSite j offset ≠ site) → w site = v site
    · have hn : (fun offset : Fin r => w (blockSite j offset)) ≠
          (fun offset : Fin r => v (blockSite j offset)) := by
        intro hi
        apply hh
        intro site
        by_cases hs : ∃ offset : Fin r, blockSite j offset = site
        · obtain ⟨o,ho'⟩ := hs
          simpa only [ho'] using congrFun hi o
        · exact ho site (fun o h => hs ⟨o,h⟩)
      simp [ho, hn, he]
    · simp [ho, he]

theorem translateSum_one (L r : ℕ) :
    translateSum L (1 : SpinOperator r) =
      (L : ℝ) • (1 : SpinOperator L) := by
  classical
  simp only [translateSum, embed_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- Separate the scalar contribution from a density's tower action.
The real coefficient of the identity is the energy per site. -/
theorem commonScalar_iff_shift_annihilator {L r : ℕ} (hL : 0 < L)
    (h : SpinOperator r) :
    actsByCommonScalar (translateSum L h) ↔
    ∃ e : ℝ, ∀ n : ℕ,
      (translateSum L (h - e • (1 : SpinOperator r))).mulVec
        (towerKet L n) = 0 := by
  have hsum (e : ℝ) :
      translateSum L (h - e • (1 : SpinOperator r)) =
        translateSum L h - (e * (L : ℝ)) • (1 : SpinOperator L) := by
    rw [← translateLinear_apply, map_sub, map_smul,
      translateLinear_apply, translateLinear_apply, translateSum_one, smul_smul]
  have hentry (e : ℝ) (n : ℕ) :
      (translateSum L (h - e • (1 : SpinOperator r))).mulVec (towerKet L n) =
        (translateSum L h).mulVec (towerKet L n) -
          ((e * (L : ℝ) : ℝ) : ℂ) • towerKet L n := by
    rw [hsum, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e / (L : ℝ), fun n => ?_⟩
    rw [hentry, he n, div_mul_cancel₀ _ (by positivity : (L : ℝ) ≠ 0), sub_self]
  · rintro ⟨e,he⟩
    exact ⟨e * (L : ℝ), fun n => sub_eq_zero.mp (by simpa only [hentry] using he n)⟩

/-- A consecutive modular window is injective when its range is no larger
than the chain. -/
theorem blockSite_injective {L r : ℕ} (hr : r ≤ L) (j : Fin L) :
    Function.Injective (blockSite (range := r) j) := by
  intro a b hab
  have hmod := congrArg Fin.val hab
  change (j.val+a.val)%L = (j.val+b.val)%L at hmod
  have h := (ZMod.natCast_eq_natCast_iff' (j.val+a.val) (j.val+b.val) L).2 hmod
  push_cast at h
  have hc : (a.val : ZMod L) = (b.val : ZMod L) := add_left_cancel h
  have he := (ZMod.natCast_eq_natCast_iff' a.val b.val L).1 hc
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hr),
    Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt hr)] at he
  exact Fin.ext he

/-- The inner interval does not wrap inside the padded density. -/
theorem blockSite_comp {L m r : ℕ} (j : Fin L) (o : Fin m)
    (ho : o.val+r ≤ m) (i : Fin r) :
    blockSite j (blockSite o i) = blockSite (blockSite j o) i := by
  apply Fin.ext
  change (j.val+(o.val+i.val)%m)%L = ((j.val+o.val)%L+i.val)%L
  rw [Nat.mod_eq_of_lt (by omega : o.val + i.val < m)]
  rw [Nat.mod_add_mod]
  congr 1 <;> omega

/-- Padding a local operator by identities and subsequently placing the
padded density on the ring is the original local placement. -/
theorem embed_embed {L m r : ℕ} (hm : m ≤ L) (j : Fin L) (o : Fin m)
    (ho : o.val+r ≤ m) (h : SpinOperator r) :
    embed (embed h o) j = embed h (blockSite j o) := by
  classical
  ext u v
  let O : Prop := ∀ x : Fin L, (∀ k : Fin m, blockSite j k ≠ x) → u x = v x
  let I : Prop := ∀ k : Fin m, (∀ i : Fin r, blockSite o i ≠ k) →
    u (blockSite j k) = v (blockSite j k)
  let F : Prop := ∀ x : Fin L, (∀ i : Fin r, blockSite (blockSite j o) i ≠ x) →
    u x = v x
  have he : O ∧ I ↔ F := by
    constructor
    · rintro ⟨hO,hI⟩ x hx
      by_cases hxO : ∃ k : Fin m, blockSite j k = x
      · obtain ⟨k,rfl⟩ := hxO
        apply hI k
        intro i hi
        apply hx i
        rw [← blockSite_comp j o ho i,hi]
      · exact hO x (fun k hk => hxO ⟨k,hk⟩)
    · intro hF
      constructor
      · intro x hx
        apply hF x
        intro i hi
        apply hx (blockSite o i)
        rw [blockSite_comp j o ho i]
        exact hi
      · intro k hk
        apply hF (blockSite j k)
        intro i hi
        apply hk i
        apply blockSite_injective hm j
        rw [blockSite_comp j o ho i]
        exact hi
  have hrow : (fun i : Fin r => u (blockSite j (blockSite o i))) =
      fun i : Fin r => u (blockSite (blockSite j o) i) := by
    funext i
    rw [blockSite_comp j o ho]
  have hcol : (fun i : Fin r => v (blockSite j (blockSite o i))) =
      fun i : Fin r => v (blockSite (blockSite j o) i) := by
    funext i
    rw [blockSite_comp j o ho]
  change (if O then (if I then
      h (fun i : Fin r => u (blockSite j (blockSite o i)))
        (fun i : Fin r => v (blockSite j (blockSite o i))) else 0) else 0) =
      if F then h (fun i => u (blockSite (blockSite j o) i))
        (fun i => v (blockSite (blockSite j o) i)) else 0
  rw [hrow,hcol]
  by_cases hO : O <;> by_cases hI : I
  · have hF : F := he.mp ⟨hO,hI⟩
    simp [hO,hI,hF]
  · have hF : ¬F := fun hF => hI (he.mpr hF).2
    simp [hO,hI,hF]
  · have hF : ¬F := fun hF => hO (he.mpr hF).1
    simp [hO,hI,hF]
  · have hF : ¬F := fun hF => hO (he.mpr hF).1
    simp [hO,hI,hF]

end

end PhysicsCommons.PC003074

#print axioms PhysicsCommons.PC003074.embedLinear
#print axioms PhysicsCommons.PC003074.commonScalarSubspace
#print axioms PhysicsCommons.PC003074.scalarSpace_iff
#print axioms PhysicsCommons.PC003074.typeISpace_iff
#print axioms PhysicsCommons.PC003074.typeI_preimage

#print axioms PhysicsCommons.PC003074.raiseOne_embed_action

#print axioms PhysicsCommons.PC003074.scalarSpace_preimage_iff
#print axioms PhysicsCommons.PC003074.scalarSpace_range

#print axioms PhysicsCommons.PC003074.embed_one
#print axioms PhysicsCommons.PC003074.translateSum_one
#print axioms PhysicsCommons.PC003074.commonScalar_iff_shift_annihilator

#print axioms PhysicsCommons.PC003074.blockSite_injective
#print axioms PhysicsCommons.PC003074.embed_embed

end


/- Development module: PairingCore -/
section

open scoped BigOperators Matrix
noncomputable section

namespace PC003074
open PhysicsCommons.PC003074

/-- Pairing consecutive sites in an even chain. -/
def pairSite {m : ℕ} (i : Fin m) (a : Fin 2) : Fin (2*m) :=
  ⟨2*i.val+a.val, by omega⟩

def pairSiteEquiv (m : ℕ) : Fin m × Fin 2 ≃ Fin (2*m) :=
  Equiv.ofBijective (fun p => pairSite p.1 p.2) (by
    constructor
    · rintro ⟨i,a⟩ ⟨j,b⟩ h
      have hv := congrArg Fin.val h
      change 2*i.val+a.val = 2*j.val+b.val at hv
      have hi : i=j := Fin.ext (by omega)
      have ha : a=b := Fin.ext (by omega)
      simp [hi,ha]
    · intro j
      refine ⟨(⟨j.val/2, by omega⟩, ⟨j.val%2, by omega⟩), ?_⟩
      apply Fin.ext
      change 2*(j.val/2)+j.val%2=j.val
      omega)

def pairWordEquiv (m : ℕ) : Word (2*m) ≃ (Fin m → BlockAlphabet) where
  toFun w i := (w (pairSite i 0), w (pairSite i 1))
  invFun w j :=
    let p := (pairSiteEquiv m).symm j
    if p.2 = 0 then (w p.1).1 else (w p.1).2
  left_inv w := by
    funext j
    obtain ⟨⟨i,a⟩,rfl⟩ := (pairSiteEquiv m).surjective j
    change (if ((pairSiteEquiv m).symm (pairSiteEquiv m (i,a))).2 = 0 then _ else _) = _
    rw [Equiv.symm_apply_apply]
    fin_cases a <;> simp [pairSiteEquiv] <;> rfl
  right_inv w := by
    funext i
    apply Prod.ext
    · have h : (pairSiteEquiv m).symm (pairSite i 0) = (i,0) := (pairSiteEquiv m).symm_apply_apply (i,0)
      change (if ((pairSiteEquiv m).symm (pairSite i 0)).2 = 0 then _ else _) = _
      rw [h]
      simp
    · have h : (pairSiteEquiv m).symm (pairSite i 1) = (i,1) := (pairSiteEquiv m).symm_apply_apply (i,1)
      change (if ((pairSiteEquiv m).symm (pairSite i 1)).2 = 0 then _ else _) = _
      rw [h]
      simp

def pairedDensity {r k : ℕ} (hk : 0 < k) (h : SpinOperator r) :
    SpinOperator (2*k) :=
  embed h (⟨0,by omega⟩ : Fin (2*k)) +
    embed h (⟨1,by omega⟩ : Fin (2*k))

/-- Every original translation occurs exactly once in the sum of the
two padded translations placed at even sites. -/
theorem translateSum_pairs {m k r : ℕ} (hk : 0 < k)
    (hr : r+1 ≤ 2*k) (hm : k ≤ m) (h : SpinOperator r) :
    translateSum (2*m) h =
      ∑ j : Fin m, embed (pairedDensity hk h) (pairSite j 0) := by
  classical
  unfold translateSum
  calc
    (∑ j : Fin (2*m), embed h j) =
        ∑ p : Fin m × Fin 2, embed h (pairSite p.1 p.2) := by
      exact (Fintype.sum_equiv (pairSiteEquiv m)
        (fun p => embed h (pairSite p.1 p.2)) (fun j => embed h j)
        (fun _ => rfl)).symm
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro j _
      rw [Fin.sum_univ_two]
      unfold pairedDensity
      have he : embed (embed h (⟨0,by omega⟩ : Fin (2*k)) +
          embed h (⟨1,by omega⟩ : Fin (2*k))) (pairSite j 0) =
          embed (embed h (⟨0,by omega⟩ : Fin (2*k))) (pairSite j 0) +
          embed (embed h (⟨1,by omega⟩ : Fin (2*k))) (pairSite j 0) :=
        (embedLinear (2*m) (2*k) (pairSite j 0)).map_add _ _
      rw [he, embed_embed (by omega) _ _ (by simp; omega),
        embed_embed (by omega) _ _ (by simp; omega)]
      congr 1 <;> congr 1 <;> apply Fin.ext <;>
        simp [blockSite,pairSite,Nat.mod_eq_of_lt (show 2*j.val < 2*m by omega),
          Nat.mod_eq_of_lt (show 2*j.val+1 < 2*m by omega)]

/-- Staggered signs are unchanged by wrapping around any even chain. -/
theorem sign_mod_even (m a : ℕ) :
    (-1 : ℂ)^(a%(2*m)) = (-1 : ℂ)^a := by
  have he := Nat.mod_add_div a (2*m)
  have hpow : (-1 : ℂ)^(2*m) = 1 := by
    rw [pow_mul]
    norm_num
  calc
    (-1 : ℂ)^(a%(2*m)) =
        (-1 : ℂ)^(a%(2*m)) * (-1 : ℂ)^((2*m)*(a/(2*m))) := by
      rw [pow_mul,hpow,one_pow,mul_one]
    _ = (-1 : ℂ)^a := by rw [← pow_add,he]

/-- An ordered sequence of an even number of factors groups into pairs
without any commutativity assumption. -/
theorem listProd_pairs {M : Type*} [Monoid M]
    (m : ℕ) (X : ℕ → M) (s : ℕ) :
    (List.ofFn (fun i : Fin (2*m) => X (s+i.val))).prod =
      (List.ofFn (fun i : Fin m => X (s+2*i.val) * X (s+2*i.val+1))).prod := by
  induction m generalizing s with
  | zero => simp
  | succ m ih =>
    have hlen : 2*(m+1) = 2*m+1+1 := by omega
    rw [List.ofFn_congr hlen, List.ofFn_succ, List.prod_cons,
      List.ofFn_succ, List.prod_cons, List.ofFn_succ, List.prod_cons]
    simp only [Fin.val_zero,Fin.val_succ,Fin.val_cast,add_zero,mul_zero]
    have hh := ih (s+2)
    have hleft : (fun i : Fin (2*m) => X (s+(i.val+1+1))) =
        fun i : Fin (2*m) => X (s+2+i.val) := by
      funext i; congr 1; omega
    have hright : (fun i : Fin m => X (s+2*(i.val+1)) * X (s+2*(i.val+1)+1)) =
        fun i : Fin m => X (s+2+2*i.val) * X (s+2+2*i.val+1) := by
      funext i
      congr 1 <;> congr 1 <;> omega
    rw [hleft,hright,hh]
    simp [mul_assoc]

end PC003074

#print axioms PC003074.translateSum_pairs
#print axioms PC003074.sign_mod_even
#print axioms PC003074.listProd_pairs

end

end


/- Development module: CoherentCore -/
section

open scoped BigOperators Matrix
noncomputable section

namespace PC003074
open PhysicsCommons.PC003074

def tensorKet {L : ℕ} (A : Fin L → Fin 3 → VirtualMat) : Ket L :=
  fun w => (List.ofFn (fun i : Fin L => A i (w i))).prod.trace

def perturbSite {L : ℕ} (A : Fin L → Fin 3 → VirtualMat) (c : ℂ) (j : Fin L) :
    Fin L → Fin 3 → VirtualMat :=
  Function.update A j (fun a => A j a + if a = 0 then c • A j 2 else 0)

/-- On-site spin raising acts directly on the corresponding matrix in
the periodic matrix-product ket. -/
theorem tensorKet_perturb {L : ℕ} (A : Fin L → Fin 3 → VirtualMat)
    (c : ℂ) (j : Fin L) :
    tensorKet (perturbSite A c j) = (1 + c • siteRaise j) (tensorKet A) := by
  classical
  funext w
  let B : Fin L → VirtualMat := fun i => A i (w i)
  let F := MultilinearMap.mkPiAlgebraFin ℂ L VirtualMat
  have hF (v : Fin L → VirtualMat) : F v = (List.ofFn v).prod := rfl
  change (List.ofFn (fun i : Fin L => perturbSite A c j i (w i))).prod.trace =
    tensorKet A w + c * siteRaise j (tensorKet A) w
  by_cases hw : w j = 0
  · have h1 : (fun i : Fin L => perturbSite A c j i (w i)) =
        Function.update B j (B j + c • A j 2) := by
      funext i
      by_cases hi : i = j
      · subst i; simp [perturbSite, B, hw]
      · simp [perturbSite, B, hi]
    have h2 : (fun i : Fin L => A i (Function.update w j 2 i)) =
        Function.update B j (A j 2) := by
      funext i
      by_cases hi : i = j
      · subst i; simp
      · simp [B,hi]
    have h3 : Function.update B j (B j) = B := by
      funext i
      by_cases hi : i = j
      · subst i; simp
      · simp [hi]
    rw [h1, ← hF, F.map_update_add, F.map_update_smul, h3,
      Matrix.trace_add, Matrix.trace_smul]
    simp only [hF, tensorKet, siteRaise, LinearMap.coe_mk, AddHom.coe_mk,
      hw, if_pos, h2, smul_eq_mul]
    rfl
  · have h1 : (fun i : Fin L => perturbSite A c j i (w i)) = B := by
      funext i
      by_cases hi : i = j
      · subst i; simp [perturbSite, B, hw]
      · simp [perturbSite, B, hi]
    rw [h1]
    simp [tensorKet, siteRaise, hw, B]

def modifiedTensors {L : ℕ} (A : Fin L → Fin 3 → VirtualMat)
    (c : Fin L → ℂ) (s : Finset (Fin L)) : Fin L → Fin 3 → VirtualMat :=
  fun i a => if i ∈ s then A i a + if a = 0 then c i • A i 2 else 0 else A i a

theorem modifiedTensors_insert {L : ℕ} (A : Fin L → Fin 3 → VirtualMat)
    (c : Fin L → ℂ) (s : Finset (Fin L)) (j : Fin L) (hj : j ∉ s) :
    modifiedTensors A c (insert j s) = perturbSite (modifiedTensors A c s) (c j) j := by
  funext i a
  by_cases hi : i = j
  · subst i
    simp [modifiedTensors, perturbSite, hj]
  · simp [modifiedTensors, perturbSite, hi]

theorem scaledRaise_square {L : ℕ} (c : ℂ) (j : Fin L) :
    (c • siteRaise j)^2 = 0 := by
  rw [smul_pow, siteRaise_square, smul_zero]

theorem scaledRaise_commute {L : ℕ} (c d : ℂ) (j k : Fin L) :
    Commute (c • siteRaise j) (d • siteRaise k) :=
  ((siteRaise_commute j k).smul_left c).smul_right d

theorem raiseSum_nilpotent {L : ℕ} (c : Fin L → ℂ) (s : Finset (Fin L)) :
    IsNilpotent (∑ j ∈ s, c j • siteRaise j) := by
  apply Commute.isNilpotent_sum
  · intro j _
    exact ⟨2, scaledRaise_square (c j) j⟩
  · intro j k _ _
    exact scaledRaise_commute (c j) (c k) j k

theorem exp_scaledRaise {L : ℕ} (c : ℂ) (j : Fin L) :
    IsNilpotent.exp (c • siteRaise j) = 1 + c • siteRaise j := by
  rw [IsNilpotent.exp_eq_sum (scaledRaise_square c j)]
  simp [Finset.sum_range_succ]

/-- The nilpotent exponential of the sum of local raises equals the
sitewise coherent matrix-product ket, at every length and parameter. -/
theorem exp_raiseSum_tensorKet {L : ℕ} (A : Fin L → Fin 3 → VirtualMat)
    (c : Fin L → ℂ) (s : Finset (Fin L)) :
    (IsNilpotent.exp (∑ j ∈ s, c j • siteRaise j)) (tensorKet A) =
      tensorKet (modifiedTensors A c s) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have he : modifiedTensors A c ∅ = A := by
      funext i a
      simp [modifiedTensors]
    rw [he]
    simp
  | @insert j s hj ih =>
    rw [Finset.sum_insert hj, IsNilpotent.exp_add_of_commute
      (Commute.sum_right _ _ _ (fun i _ => scaledRaise_commute (c j) (c i) j i))
      ⟨2,scaledRaise_square (c j) j⟩ (raiseSum_nilpotent c s)]
    change (IsNilpotent.exp (c j • siteRaise j))
      ((IsNilpotent.exp (∑ i ∈ s, c i • siteRaise i)) (tensorKet A)) = _
    rw [ih, exp_scaledRaise, modifiedTensors_insert A c s j hj, tensorKet_perturb]

theorem exp_smul_coherentPolynomial {I : Type*}
    (Q : Module.End ℂ (I → ℂ)) (g : I → ℂ) (N : ℕ) (hN : Q^N = 0) (z : ℂ) :
    (IsNilpotent.exp (z • Q)) g = coherentPolynomial Q g N z := by
  have hz : (z • Q)^N = 0 := by rw [smul_pow,hN,smul_zero]
  rw [IsNilpotent.exp_eq_sum hz]
  funext i
  simp only [coherentPolynomial, Finset.sum_apply, LinearMap.sum_apply]
  apply Finset.sum_congr rfl
  intro n _
  simp [smul_pow, LinearMap.smul_apply, Pi.smul_apply, Rat.smul_def, smul_eq_mul]
  ring

def raisingEnd (L : ℕ) : Module.End ℂ (Ket L) :=
  Matrix.toLinAlgEquiv' (staggeredRaise L)

theorem raisingEnd_eq (L : ℕ) :
    raisingEnd L = ∑ j : Fin L, ((-1 : ℂ)^j.val) • siteRaise j := by
  unfold raisingEnd staggeredRaise
  rw [map_sum]
  simp only [map_smul]
  apply Finset.sum_congr rfl
  intro j _
  congr 1
  apply LinearMap.ext
  intro ψ
  funext w
  rw [Matrix.toLinAlgEquiv'_apply, raiseOne_embed_action]
  rfl

theorem raisingEnd_nilpotent (L : ℕ) : IsNilpotent (raisingEnd L) := by
  rw [raisingEnd_eq]
  exact raiseSum_nilpotent _ _

theorem towerKet_eq (L n : ℕ) :
    towerKet L n = (raisingEnd L ^ n) (groundKet L) := by
  unfold towerKet raisingEnd
  rw [← map_pow, Matrix.toLinAlgEquiv'_apply]

def coherentKet (L : ℕ) (z : ℂ) : Ket L :=
  tensorKet (modifiedTensors (fun _ : Fin L => akltTensor)
    (fun j => z * (-1:ℂ)^j.val) Finset.univ)

theorem coherentKet_exp (L : ℕ) (z : ℂ) :
    coherentKet L z = (IsNilpotent.exp (z • raisingEnd L)) (groundKet L) := by
  rw [raisingEnd_eq, Finset.smul_sum]
  simp only [smul_smul]
  exact (exp_raiseSum_tensorKet (fun _ : Fin L => akltTensor)
    (fun j => z * (-1:ℂ)^j.val) Finset.univ).symm

/-- Equivalence with the actual matrix-power tower, including all zero
levels. This is not an assumption about the coherent ket. -/
theorem coherentKet_scalar_iff {L : ℕ} (H : SpinOperator L) (e : ℂ) :
    (∀ z : ℂ, H.mulVec (coherentKet L z) = e • coherentKet L z) ↔
    ∀ n : ℕ, H.mulVec (towerKet L n) = e • towerKet L n := by
  obtain ⟨N,hN⟩ := raisingEnd_nilpotent L
  let F : Module.End ℂ (Ket L) := Matrix.toLinAlgEquiv' H
  have hc (z : ℂ) : coherentKet L z = coherentPolynomial (raisingEnd L) (groundKet L) N z := by
    rw [coherentKet_exp, exp_smul_coherentPolynomial _ _ _ hN]
  simp only [hc,towerKet_eq]
  exact tower_coherent_scalar_iff (raisingEnd L) F (groundKet L) N hN e

end PC003074

#print axioms PC003074.tensorKet_perturb
#print axioms PC003074.exp_raiseSum_tensorKet
#print axioms PC003074.exp_smul_coherentPolynomial
#print axioms PC003074.raisingEnd_eq
#print axioms PC003074.coherentKet_exp
#print axioms PC003074.coherentKet_scalar_iff


namespace PC003074
open PhysicsCommons.PC003074

def gaugeMatrix : VirtualMat := !![(Real.sqrt 2 : ℂ), 0; 0, 1]
def gaugeInverse : VirtualMat := !![((Real.sqrt 2 : ℂ))⁻¹, 0; 0, 1]

theorem sqrtTwo_complex_square : ((Real.sqrt 2 : ℂ))^2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)

theorem sqrtTwo_complex_nonzero : (Real.sqrt 2 : ℂ) ≠ 0 := by
  exact_mod_cast (Real.sqrt_ne_zero'.2 (by norm_num : (0:ℝ) < 2))

theorem gauge_mul_inv : gaugeMatrix * gaugeInverse = (1 : VirtualMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeMatrix,gaugeInverse,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply,sqrtTwo_complex_nonzero]

theorem gauge_inv_mul : gaugeInverse * gaugeMatrix = (1 : VirtualMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gaugeMatrix,gaugeInverse,Matrix.mul_apply,Fin.sum_univ_two,
      Matrix.one_apply,sqrtTwo_complex_nonzero]

def rationalGauge (M : VirtualMat) : VirtualMat := gaugeMatrix * M * gaugeInverse

theorem rationalGauge_mul (M N : VirtualMat) :
    rationalGauge (M*N) = rationalGauge M * rationalGauge N := by
  unfold rationalGauge
  calc
    gaugeMatrix * (M*N) * gaugeInverse =
        gaugeMatrix * M * (gaugeInverse*gaugeMatrix) * N * gaugeInverse := by
      rw [gauge_inv_mul,mul_one,mul_assoc gaugeMatrix M N]
    _ = _ := by simp only [mul_assoc]

theorem rationalGauge_trace (M : VirtualMat) :
    (rationalGauge M).trace = M.trace := by
  unfold rationalGauge
  rw [Matrix.trace_mul_comm, ← mul_assoc,gauge_inv_mul,one_mul]

theorem rationalGauge_list (l : List VirtualMat) :
    (l.map rationalGauge).prod = rationalGauge l.prod := by
  induction l with
  | nil => simp [rationalGauge,gauge_mul_inv]
  | cons M l ih => simp [List.prod_cons,ih,rationalGauge_mul]

theorem rationalGauge_tensor (c : ℂ) (a : Fin 3) :
    rationalGauge (akltTensor a + if a = 0 then c • akltTensor 2 else 0) =
      physicalA c a := by
  have hsq := sqrtTwo_complex_square
  have hn := sqrtTwo_complex_nonzero
  ext i j
  fin_cases a <;> fin_cases i <;> fin_cases j <;>
    simp [rationalGauge,gaugeMatrix,gaugeInverse,akltTensor,physicalA,
      aPlus,aZero,aMinus,Matrix.mul_apply,Fin.sum_univ_two] <;>
    try field_simp [hn] <;> try ring <;> try linear_combination hsq

def rationalKet (L : ℕ) (z : ℂ) : Ket L :=
  tensorKet (fun j => physicalA (z * (-1:ℂ)^j.val))

/-- The rational virtual gauge used in the algebraic proof agrees
exactly with the official orthonormal-basis AKLT ket. -/
theorem rationalKet_eq_coherentKet (L : ℕ) (z : ℂ) :
    rationalKet L z = coherentKet L z := by
  funext w
  let T : Fin L → VirtualMat := fun j =>
    modifiedTensors (fun _ : Fin L => akltTensor) (fun j => z * (-1:ℂ)^j.val)
      Finset.univ j (w j)
  have he : (List.ofFn (fun j : Fin L => physicalA (z * (-1:ℂ)^j.val) (w j))) =
      (List.ofFn T).map rationalGauge := by
    rw [List.map_ofFn]
    congr 1
    funext j
    simp only [Function.comp_apply,T,modifiedTensors,Finset.mem_univ,ite_true,rationalGauge_tensor]
  change (List.ofFn (fun j : Fin L => physicalA (z * (-1:ℂ)^j.val) (w j))).prod.trace =
    (List.ofFn T).prod.trace
  rw [he,rationalGauge_list,rationalGauge_trace]

end PC003074

#print axioms PC003074.rationalGauge_tensor
#print axioms PC003074.rationalKet_eq_coherentKet

end

end


/- Development module: WindowCore -/
section

open scoped BigOperators Matrix
noncomputable section

namespace PC003074

/-- A local vector inserted into a cyclic product reference state. -/
def ringInsert {S : Type*} {r L : ℕ} [NeZero L]
    (ref : S → ℂ) (h : (Fin r → S) → ℂ) (t : ZMod L)
    (w : ZMod L → S) : ℂ := by
  classical
  exact h (fun i => w (ringWindow t i)) *
    ∏ x : ZMod L, if ∃ i : Fin r, ringWindow t i = x then 1 else ref (w x)

def ringTranslate {S : Type*} {r L : ℕ} [NeZero L]
    (ref : S → ℂ) (h : (Fin r → S) → ℂ) (w : ZMod L → S) : ℂ :=
  ∑ t : ZMod L, ringInsert ref h t w

/-- A local product column, padded by the reference column, is exactly
the corresponding global product column. -/
theorem ringInsert_basis {S : Type*} {r L : ℕ} [NeZero L]
    (hr : r ≤ L) (J : Matrix S S ℂ) (base : S) (a : Fin r → S)
    (t : ZMod L) (w : ZMod L → S) :
    ringInsert (fun x => J x base) (fun v => ∏ i, J (v i) (a i)) t w =
      ∏ x : ZMod L, J (w x) (ringPattern base a t x) := by
  classical
  let P : ZMod L → Prop := fun x => ∃ i : Fin r, ringWindow t i = x
  let F : ZMod L → ℂ := fun x => J (w x) (ringPattern base a t x)
  have hset : Finset.univ.filter P =
      Finset.univ.image (ringWindow (r := r) t) := by
    ext x
    simp [P]
  have hin :
      (∏ i : Fin r, J (w (ringWindow t i)) (a i)) =
      ∏ x ∈ Finset.univ.filter P, F x := by
    rw [hset, Finset.prod_image (ringWindow_injective hr t).injOn]
    apply Finset.prod_congr rfl
    intro i _
    simp [F, ringPattern_on hr]
  have hout :
      (∏ x : ZMod L, if P x then (1 : ℂ) else J (w x) base) =
      ∏ x ∈ Finset.univ.filter (fun x => ¬ P x), F x := by
    rw [Finset.prod_filter]
    apply Finset.prod_congr rfl
    intro x _
    by_cases hx : P x
    · simp [hx]
    · simp [hx, F, ringPattern_off base a t x hx]
  change (∏ i : Fin r, J (w (ringWindow t i)) (a i)) *
    (∏ x : ZMod L, if P x then (1 : ℂ) else J (w x) base) = _
  rw [hin, hout, Finset.prod_filter_mul_prod_filter_not]

/-- Expanding the local vector in a product basis commutes exactly with
insertion, including wrapped windows. -/
theorem ringInsert_expansion {S : Type*} [Fintype S]
    {r L : ℕ} [NeZero L] (hr : r ≤ L)
    (J : Matrix S S ℂ) (base : S) (c : (Fin r → S) → ℂ)
    (t : ZMod L) (w : ZMod L → S) :
    ringInsert (fun x => J x base) ((tensorLift (I := Fin r) J).mulVec c) t w =
      ∑ a : Fin r → S, c a * ∏ x : ZMod L, J (w x) (ringPattern base a t x) := by
  classical
  unfold ringInsert
  simp only [Matrix.mulVec, dotProduct, tensorLift, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro a _
  rw [mul_comm (∏ i : Fin r, J (w (ringWindow t i)) (a i)), mul_assoc]
  congr 1
  exact ringInsert_basis hr J base a t w

/-- Transform the complete translated vector to the one-hot reference basis. -/
theorem ringTranslate_transform {S : Type*} [Fintype S] [DecidableEq S]
    {r L : ℕ} [NeZero L] (hr : r ≤ L)
    (K J : Matrix S S ℂ) (hKJ : K*J = 1)
    (base : S) (c : (Fin r → S) → ℂ) (w : ZMod L → S) :
    (tensorLift (I := ZMod L) K).mulVec
      (ringTranslate (L := L) (fun x => J x base)
        ((tensorLift (I := Fin r) J).mulVec c)) w =
      ∑ t : ZMod L, ∑ a : Fin r → S,
        c a * (if w = ringPattern base a t then 1 else 0) := by
  classical
  have he : ringTranslate (L := L) (fun x => J x base)
      ((tensorLift (I := Fin r) J).mulVec c) =
        ∑ t : ZMod L, ∑ a : Fin r → S, c a •
          (fun x : ZMod L → S => ∏ i : ZMod L, J (x i) (ringPattern base a t i)) := by
    funext v
    simp only [ringTranslate, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      ringInsert_expansion hr]
  rw [he]
  change ((tensorLift (I := ZMod L) K).mulVecLin
    (∑ t : ZMod L, ∑ a : Fin r → S, c a •
      (fun x : ZMod L → S => ∏ i : ZMod L, J (x i) (ringPattern base a t i)))) w = _
  simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVecLin_apply]
  apply Finset.sum_congr rfl
  intro t _
  apply Finset.sum_congr rfl
  intro a _
  rw [tensorLift_inverse_columns K J hKJ (ringPattern base a t) w]

open scoped Classical in
/-- The kernel of the cyclic translation-sum map over a product reference
is exactly independent of the circumference past twice the local range.
This includes all local vectors, not merely individual basis patterns. -/
theorem ringTranslate_kernel {S : Type*} [Fintype S] [DecidableEq S]
    {r L : ℕ} [NeZero L] (hr : 2*r ≤ L)
    (K J : Matrix S S ℂ) (hKJ : K*J = 1) (hJK : J*K = 1)
    (base : S) (h : (Fin r → S) → ℂ) :
    (∀ w : ZMod L → S, ringTranslate (fun x => J x base) h w = 0) ↔
      ∀ a : Fin r → S,
        (∑ b ∈ Finset.univ.filter (fun b =>
          ∃ s : ℤ, ∀ i, extendWord base a i = extendWord base b (i+s)),
          (tensorLift (I := Fin r) K).mulVec h b) = 0 := by
  classical
  let c := (tensorLift (I := Fin r) K).mulVec h
  have hc : (tensorLift (I := Fin r) J).mulVec c = h := by
    dsimp [c]
    rw [Matrix.mulVec_mulVec, tensorLift_mul, hJK, tensorLift_one, Matrix.one_mulVec]
  have htrans (w : ZMod L → S) :
      (tensorLift (I := ZMod L) K).mulVec
        (ringTranslate (L := L) (fun x => J x base) h) w =
        ∑ t : ZMod L, ∑ a : Fin r → S,
          c a * (if w = ringPattern base a t then 1 else 0) := by
    rw [← hc]
    exact ringTranslate_transform (by omega) K J hKJ base c w
  have hz : (∀ w : ZMod L → S, ringTranslate (fun x => J x base) h w = 0) ↔
      (∀ w : ZMod L → S,
        ∑ t : ZMod L, ∑ a : Fin r → S,
          c a * (if w = ringPattern base a t then 1 else 0) = 0) := by
    constructor
    · intro hh w
      rw [← htrans]
      have he : ringTranslate (L := L) (fun x => J x base) h = 0 := funext hh
      rw [he, Matrix.mulVec_zero]
      rfl
    · intro hh
      have he : (tensorLift (I := ZMod L) K).mulVec
          (ringTranslate (L := L) (fun x => J x base) h) = 0 := by
        funext w
        rw [htrans, hh w]
        rfl
      have hh' := (tensorLift_preserves_zero K J hJK
        (ringTranslate (L := L) (fun x => J x base) h)).1 he
      intro w
      exact congrFun hh' w
  exact hz.trans (ringPattern_sum_kernel base hr c)

end PC003074

#print axioms PC003074.ringInsert_basis
#print axioms PC003074.ringInsert_expansion
#print axioms PC003074.ringTranslate_transform
#print axioms PC003074.ringTranslate_kernel


namespace PC003074

/-- Change any nonzero reference with one normalized coordinate to the
one-hot reference. The correction has square zero. -/
def referenceShift {S : Type*} [DecidableEq S] (ref : S → ℂ) (base : S) :
    Matrix S S ℂ :=
  fun x y => if y = base ∧ x ≠ base then ref x else 0

def referenceJ {S : Type*} [DecidableEq S] (ref : S → ℂ) (base : S) :
    Matrix S S ℂ := 1 + referenceShift ref base

def referenceK {S : Type*} [DecidableEq S] (ref : S → ℂ) (base : S) :
    Matrix S S ℂ := 1 - referenceShift ref base

theorem referenceShift_square {S : Type*} [Fintype S] [DecidableEq S]
    (ref : S → ℂ) (base : S) :
    referenceShift ref base * referenceShift ref base = 0 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z = base
  · subst z
    simp [referenceShift]
  · simp [referenceShift,hz]

theorem referenceKJ {S : Type*} [Fintype S] [DecidableEq S]
    (ref : S → ℂ) (base : S) :
    referenceK ref base * referenceJ ref base = 1 := by
  unfold referenceK referenceJ
  rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one,
    referenceShift_square, add_zero]
  abel

theorem referenceJK {S : Type*} [Fintype S] [DecidableEq S]
    (ref : S → ℂ) (base : S) :
    referenceJ ref base * referenceK ref base = 1 := by
  unfold referenceK referenceJ
  rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one,
    referenceShift_square, sub_zero]
  abel

theorem referenceJ_column {S : Type*} [DecidableEq S]
    (ref : S → ℂ) (base : S) (h : ref base = 1) :
    (fun x => referenceJ ref base x base) = ref := by
  funext x
  by_cases hx : x = base
  · subst x
    simp [referenceJ, referenceShift, h, Matrix.one_apply]
  · simp [referenceJ, referenceShift, hx, Matrix.one_apply]

open scoped Classical in
theorem ringTranslate_normalized_kernel {S : Type*} [Fintype S] [DecidableEq S]
    {L r : ℕ} [NeZero L] (hL : 2*r ≤ L)
    (ref : S → ℂ) (base : S) (href : ref base = 1)
    (h : (Fin r → S) → ℂ) :
    (∀ w : ZMod L → S, ringTranslate ref h w = 0) ↔
      ∀ a : Fin r → S,
        (∑ b ∈ Finset.univ.filter (fun b =>
          ∃ s : ℤ, ∀ i, extendWord base a i = extendWord base b (i+s)),
          (tensorLift (I := Fin r) (referenceK ref base)).mulVec h b) = 0 := by
  simpa only [referenceJ_column ref base href] using
    ringTranslate_kernel hL (referenceK ref base) (referenceJ ref base)
      (referenceKJ ref base) (referenceJK ref base) base h

theorem ringTranslate_normalized_stable {S : Type*} [Fintype S] [DecidableEq S]
    {L M r : ℕ} [NeZero L] [NeZero M] (hL : 2*r ≤ L) (hM : 2*r ≤ M)
    (ref : S → ℂ) (base : S) (href : ref base = 1)
    (h : (Fin r → S) → ℂ) :
    (∀ w : ZMod L → S, ringTranslate ref h w = 0) ↔
    (∀ w : ZMod M → S, ringTranslate ref h w = 0) :=
  (ringTranslate_normalized_kernel hL ref base href h).trans
    (ringTranslate_normalized_kernel hM ref base href h).symm

end PC003074

#print axioms PC003074.referenceKJ
#print axioms PC003074.referenceJK
#print axioms PC003074.ringTranslate_normalized_stable

end

end


/- Development module: BondCore -/
section

open scoped BigOperators Matrix
noncomputable section

namespace PC003074

/-- Each blocked physical word is equivalently a cyclic word of bonds:
bond x stores the right leg of block x-1 and the left leg of block x. -/
def blockAtBond {L : ℕ} (b : ZMod L → BlockAlphabet) (t : ZMod L) :
    BlockAlphabet :=
  ((b t).2, (b (t+1)).1)

def bondAtBlock {L : ℕ} (w : ZMod L → BlockAlphabet) (t : ZMod L) :
    BlockAlphabet :=
  ((w (t-1)).2, (w t).1)

theorem bond_block_inverse {L : ℕ} (b : ZMod L → BlockAlphabet) :
    bondAtBlock (blockAtBond b) = b := by
  funext t
  simp [bondAtBlock, blockAtBond]

theorem block_bond_inverse {L : ℕ} (w : ZMod L → BlockAlphabet) :
    blockAtBond (bondAtBlock w) = w := by
  funext t
  simp [bondAtBlock, blockAtBond]

def cleanBlockProduct {L : ℕ} (b : ZMod L → BlockAlphabet) :
    ZMod L → ℕ → VirtualMat
  | _, 0 => 1
  | t, n+1 => canonicalBlock (blockAtBond b t) * cleanBlockProduct b (t+1) n

def bondRef (a : BlockAlphabet) : ℂ := bond a.1 a.2

/-- Exact clean-segment contraction in bond coordinates. Only the first
and last virtual legs remain open. -/
theorem cleanBlockProduct_formula {L : ℕ} (b : ZMod L → BlockAlphabet)
    (t : ZMod L) (n : ℕ) :
    cleanBlockProduct b t (n+1) =
      (∏ i : Fin n, bondRef (b (t + ((i.val+1 : ℕ) : ZMod L)))) •
      outer (leg (b t).2) (leg (b (t + ((n+1 : ℕ) : ZMod L))).1) := by
  induction n generalizing t with
  | zero =>
    simp [cleanBlockProduct, canonicalBlock_outer, blockAtBond]
  | succ n ih =>
    rw [cleanBlockProduct, ih, canonicalBlock_outer, outer_mul_scaled]
    simp only [blockAtBond, bondRef, Fin.prod_univ_succ, Fin.val_zero,
      zero_add, Nat.cast_one, Fin.val_succ, Nat.cast_add]
    have hlast : t + 1 + ((n : ZMod L) + 1) = t + ((n : ZMod L) + 1 + 1) := by abel
    rw [hlast]
    congr 1
    rw [mul_comm]
    congr 1
    · simp [bond]
    · apply Finset.prod_congr rfl
      intro i _
      have hh : t + 1 + ((i.val : ZMod L)+1) = t+((i.val:ZMod L)+1+1) := by abel
      rw [hh]

/-- The trace of an arbitrary insertion followed by a clean segment. -/
theorem defect_trace_bonds {L : ℕ} (b : ZMod L → BlockAlphabet)
    (D : VirtualMat) (t : ZMod L) (n : ℕ) :
    (D * cleanBlockProduct b t (n+1)).trace =
      (∏ i : Fin n, bondRef (b (t + ((i.val+1 : ℕ) : ZMod L)))) *
      boundaryAmplitude D (b (t + ((n+1 : ℕ) : ZMod L))).1 (b t).2 := by
  rw [cleanBlockProduct_formula, trace_defect_outer]

/-- A k-site defect becomes a (k+1)-bond local coefficient. -/
def defectLocal {k : ℕ} (D : (Fin k → BlockAlphabet) → VirtualMat)
    (u : Fin (k+1) → BlockAlphabet) : ℂ :=
  boundaryAmplitude (D (fun i => ((u i.castSucc).2, (u i.succ).1)))
    (u 0).1 (u (Fin.last k)).2

theorem defectLocal_window {L k : ℕ} (D : (Fin k → BlockAlphabet) → VirtualMat)
    (b : ZMod L → BlockAlphabet) (t : ZMod L) :
    defectLocal D (fun i => b (ringWindow t i)) =
      boundaryAmplitude
        (D (fun i : Fin k => blockAtBond b (ringWindow t i)))
        (b t).1 (b (t + (k : ZMod L))).2 := by
  have he : (fun i : Fin k =>
      ((b (ringWindow t i.castSucc)).2, (b (ringWindow t i.succ)).1)) =
      fun i : Fin k => blockAtBond b (ringWindow t i) := by
    funext i
    simp [blockAtBond, ringWindow, Nat.cast_add, add_assoc]
  unfold defectLocal
  rw [he]
  simp [ringWindow]

/-- Complement of a nonwrapping window in coordinates relative to its start. -/
theorem complement_window {L k q : ℕ} [NeZero L] (hL : L = k+1+q)
    (t x : ZMod L) :
    (¬ ∃ i : Fin (k+1), ringWindow t i = x) ↔
      ∃ j : Fin q, t + (((k+1+j.val : ℕ)) : ZMod L) = x := by
  constructor
  · intro hn
    let d := (x-t).val
    have hdL : d < L := ZMod.val_lt (x-t)
    have hdk : k+1 ≤ d := by
      by_contra hh
      have hlt : d < k+1 := by omega
      apply hn
      refine ⟨⟨d,hlt⟩, ?_⟩
      unfold ringWindow
      change t + ((x-t).val : ZMod L) = x
      rw [ZMod.natCast_zmod_val]
      abel
    refine ⟨⟨d-(k+1), by omega⟩, ?_⟩
    have hd : k+1+(d-(k+1)) = d := by omega
    rw [hd]
    change t + ((x-t).val : ZMod L) = x
    rw [ZMod.natCast_zmod_val]
    abel
  · rintro ⟨j,hj⟩ ⟨i,hi⟩
    rw [← hj] at hi
    have hcast : (i.val : ZMod L) = ((k+1+j.val : ℕ) : ZMod L) :=
      add_left_cancel hi
    have hv := congrArg ZMod.val hcast
    have hiL : i.val < L := by omega
    have hjL : k+1+j.val < L := by omega
    rw [ZMod.val_natCast_of_lt hiL, ZMod.val_natCast_of_lt hjL] at hv
    omega

theorem complement_product {L k q : ℕ} [NeZero L] (hL : L = k+1+q)
    (t : ZMod L) (f : ZMod L → ℂ) :
    (∏ x : ZMod L,
      if ∃ i : Fin (k+1), ringWindow t i = x then 1 else f x) =
      ∏ j : Fin q, f (t + (((k+1+j.val : ℕ)) : ZMod L)) := by
  classical
  let g : Fin q → ZMod L := fun j => t + (((k+1+j.val : ℕ)) : ZMod L)
  have hinj : Function.Injective g := by
    intro i j hij
    have hc : ((k+1+i.val : ℕ) : ZMod L) = ((k+1+j.val : ℕ) : ZMod L) :=
      add_left_cancel hij
    have hv := congrArg ZMod.val hc
    rw [ZMod.val_natCast_of_lt (by omega : k+1+i.val < L),
      ZMod.val_natCast_of_lt (by omega : k+1+j.val < L)] at hv
    exact Fin.ext (by omega)
  have he : Finset.univ.filter (fun x : ZMod L =>
      ¬ ∃ i : Fin (k+1), ringWindow t i = x) = Finset.univ.image g := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    exact complement_window hL t x
  calc
    _ = ∏ x ∈ Finset.univ.filter (fun x : ZMod L =>
        ¬ ∃ i : Fin (k+1), ringWindow t i = x), f x := by
          rw [Finset.prod_filter]
          apply Finset.prod_congr rfl
          intro x _
          by_cases hx : ∃ i : Fin (k+1), ringWindow t i = x <;> simp [hx]
    _ = _ := by rw [he, Finset.prod_image hinj.injOn]

/-- An arbitrary blocked defect insertion evaluated in bond coordinates.
The complement contains q+1 clean blocks, where L=k+q+1. -/
def blockedDefectTrace {L k : ℕ} (q : ℕ)
    (D : (Fin k → BlockAlphabet) → VirtualMat)
    (t : ZMod L) (b : ZMod L → BlockAlphabet) : ℂ :=
  (D (fun i : Fin k => blockAtBond b (ringWindow t i)) *
    cleanBlockProduct b (t + (k : ZMod L)) (q+1)).trace

/-- The exact reduction of a periodic blocked MPS insertion to an
ordinary product-reference insertion. There is no thermodynamic limit. -/
theorem blockedDefectTrace_eq_insert {L k q : ℕ} [NeZero L]
    (hL : L = k+1+q) (D : (Fin k → BlockAlphabet) → VirtualMat)
    (t : ZMod L) (b : ZMod L → BlockAlphabet) :
    blockedDefectTrace q D t b =
      ringInsert bondRef (defectLocal D) t b := by
  unfold blockedDefectTrace
  rw [defect_trace_bonds]
  have hend : t + (k : ZMod L) + ((q+1 : ℕ) : ZMod L) = t := by
    have he : ((k+1+q : ℕ) : ZMod L) = 0 := by rw [← hL, ZMod.natCast_self]
    push_cast at he ⊢
    calc
      t + (k : ZMod L) + ((q : ZMod L) + 1) =
          t + ((k : ZMod L) + 1 + (q : ZMod L)) := by abel
      _ = t := by rw [he,add_zero]
  rw [hend]
  unfold ringInsert
  rw [defectLocal_window, complement_product hL]
  rw [mul_comm]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  congr 2
  push_cast
  abel

end PC003074

#print axioms PC003074.cleanBlockProduct_formula
#print axioms PC003074.defectLocal_window
#print axioms PC003074.complement_window
#print axioms PC003074.complement_product
#print axioms PC003074.blockedDefectTrace_eq_insert


namespace PC003074

theorem bondRef_base : bondRef ((0,0) : BlockAlphabet) = 1 := by
  simp [bondRef, bond, leg, Fin.sum_univ_two]

/-- For any fixed blocked insertion, its exact cyclic null condition is
independent of circumference once both circumferences exceed twice the
affected bond window. No gauge condition on D is required. -/
theorem blockedDefect_kernel_stable {L M k q q' : ℕ}
    [NeZero L] [NeZero M]
    (hL : L = k+1+q) (hM : M = k+1+q')
    (hlargeL : 2*(k+1) ≤ L) (hlargeM : 2*(k+1) ≤ M)
    (D : (Fin k → BlockAlphabet) → VirtualMat) :
    (∀ b : ZMod L → BlockAlphabet, ∑ t : ZMod L,
      blockedDefectTrace q D t b = 0) ↔
    (∀ b : ZMod M → BlockAlphabet, ∑ t : ZMod M,
      blockedDefectTrace q' D t b = 0) := by
  simp only [blockedDefectTrace_eq_insert hL, blockedDefectTrace_eq_insert hM]
  exact ringTranslate_normalized_stable hlargeL hlargeM bondRef
    ((0,0) : BlockAlphabet) bondRef_base (defectLocal D)

end PC003074

#print axioms PC003074.blockedDefect_kernel_stable

end

end


/- Development module: PhysicalDefectCore -/
section

open scoped BigOperators Matrix
noncomputable section

namespace PC003074

/-- The local interval and its clean complement partition the circle. -/
def splitRingIndex {L k n : ℕ} [NeZero L] (hL : L = k+n) (t : ZMod L) :
    Fin k ⊕ Fin n ≃ ZMod L :=
  Equiv.ofBijective
    (fun x => t + (Sum.elim (fun i : Fin k => i.val)
      (fun j : Fin n => k+j.val) x : ℕ)) (by
    constructor
    · intro x y h
      have hh := add_left_cancel h
      have hval (x : Fin k ⊕ Fin n) :
          Sum.elim (fun i : Fin k => i.val) (fun j : Fin n => k+j.val) x < L := by
        cases x with
        | inl i => simp; omega
        | inr j => simp; omega
      have he := congrArg ZMod.val hh
      rw [ZMod.val_natCast_of_lt (hval x), ZMod.val_natCast_of_lt (hval y)] at he
      cases x with
      | inl i =>
        cases y with
        | inl j => exact congrArg Sum.inl (Fin.ext he)
        | inr j => simp at he; omega
      | inr i =>
        cases y with
        | inl j => simp at he; omega
        | inr j =>
          simp at he
          exact congrArg Sum.inr (Fin.ext (by omega))
    · intro x
      let d := (x-t).val
      have hd : d < L := ZMod.val_lt (x-t)
      have hcast : t + (d : ZMod L) = x := by
        dsimp [d]
        rw [ZMod.natCast_zmod_val]
        abel
      by_cases hk : d < k
      · exact ⟨Sum.inl ⟨d,hk⟩,hcast⟩
      · refine ⟨Sum.inr ⟨d-k,by omega⟩, ?_⟩
        change t + ((k+(d-k) : ℕ) : ZMod L) = x
        rw [show k+(d-k)=d by omega]
        exact hcast)

@[simp] theorem splitRingIndex_left {L k n : ℕ} [NeZero L] (hL : L = k+n)
    (t : ZMod L) (i : Fin k) :
    splitRingIndex hL t (Sum.inl i) = ringWindow t i := rfl

@[simp] theorem splitRingIndex_right {L k n : ℕ} [NeZero L] (hL : L = k+n)
    (t : ZMod L) (i : Fin n) :
    splitRingIndex hL t (Sum.inr i) = t + ((k+i.val : ℕ) : ZMod L) := rfl

def splitRingWord {S : Type*} {L k n : ℕ} [NeZero L]
    (hL : L = k+n) (t : ZMod L) :
    (ZMod L → S) ≃ ((Fin k → S) × (Fin n → S)) where
  toFun w := (fun i => w (ringWindow t i), fun j => w (t+((k+j.val : ℕ) : ZMod L)))
  invFun uv x := Sum.elim uv.1 uv.2 ((splitRingIndex hL t).symm x)
  left_inv w := by
    funext x
    obtain ⟨i,rfl⟩ := (splitRingIndex hL t).surjective x
    change Sum.elim (fun j => w (ringWindow t j))
      (fun j => w (t+((k+j.val:ℕ):ZMod L)))
      ((splitRingIndex hL t).symm (splitRingIndex hL t i)) = _
    rw [Equiv.symm_apply_apply]
    cases i <;> rfl
  right_inv uv := by
    apply Prod.ext <;> funext i
    · change Sum.elim uv.1 uv.2 ((splitRingIndex hL t).symm (ringWindow t i)) = uv.1 i
      rw [← splitRingIndex_left hL t i, Equiv.symm_apply_apply]
      rfl
    · change Sum.elim uv.1 uv.2 ((splitRingIndex hL t).symm (t+((k+i.val : ℕ) : ZMod L))) = uv.2 i
      rw [← splitRingIndex_right hL t i, Equiv.symm_apply_apply]
      rfl

theorem splitRingProduct {L k n : ℕ} [NeZero L] (hL : L=k+n)
    (t : ZMod L) (f : ZMod L → ℂ) :
    (∏ i : ZMod L, f i) =
      (∏ i : Fin k, f (ringWindow t i)) *
      ∏ j : Fin n, f (t+((k+j.val : ℕ) : ZMod L)) := by
  classical
  rw [← Fintype.prod_equiv (splitRingIndex hL t) (fun x => f (splitRingIndex hL t x)) f (fun _ => rfl)]
  rw [Fintype.prod_sum_type]
  simp

/-- A periodic defect, expressed with the clean complement beginning
immediately after the local window. -/
def physicalDefectTrace {S : Type*} {L k : ℕ} (n : ℕ)
    (A : S → VirtualMat) (D : (Fin k → S) → VirtualMat)
    (t : ZMod L) (w : ZMod L → S) : ℂ :=
  (D (fun i => w (ringWindow t i)) *
    (List.ofFn (fun j : Fin n => A (w (t+((k+j.val : ℕ) : ZMod L))))).prod).trace

def changedLocalTensor {S : Type*} [Fintype S] {k : ℕ}
    (K : Matrix S S ℂ) (D : (Fin k → S) → VirtualMat) (u : Fin k → S) :
    VirtualMat :=
  ∑ v : Fin k → S, (∏ i, K (u i) (v i)) • D v

def changedSiteTensor {S : Type*} [Fintype S] (K : Matrix S S ℂ)
    (A : S → VirtualMat) (u : S) : VirtualMat :=
  ∑ v : S, K u v • A v

/-- A global tensor-product coordinate transformation acts independently
on the local defect and on each of the clean tensors. -/
theorem physicalDefect_transform {S : Type*} [Fintype S]
    {L k n : ℕ} [NeZero L] (hL : L=k+n)
    (K : Matrix S S ℂ) (A : S → VirtualMat) (D : (Fin k → S) → VirtualMat)
    (t : ZMod L) (w : ZMod L → S) :
    (tensorLift (I := ZMod L) K).mulVec (physicalDefectTrace n A D t) w =
      physicalDefectTrace n (changedSiteTensor K A) (changedLocalTensor K D) t w := by
  classical
  let u : Fin k → S := fun i => w (ringWindow t i)
  let v : Fin n → S := fun j => w (t+((k+j.val : ℕ) : ZMod L))
  let U : (Fin k → S) → ℂ := fun a => ∏ i : Fin k, K (u i) (a i)
  let V : (Fin n → S) → ℂ := fun b => ∏ j : Fin n, K (v j) (b j)
  let B : (Fin n → S) → VirtualMat := fun b => (List.ofFn (fun i => A (b i))).prod
  have he :
      (tensorLift (I := ZMod L) K).mulVec (physicalDefectTrace n A D t) w =
        ∑ a : Fin k → S, ∑ b : Fin n → S,
          (U a * V b) * (D a * B b).trace := by
    simp only [Matrix.mulVec, dotProduct, tensorLift]
    let F : (Fin k → S) × (Fin n → S) → ℂ := fun p =>
      (U p.1 * V p.2) * (D p.1 * B p.2).trace
    change _ = ∑ a : Fin k → S, ∑ b : Fin n → S, F (a,b)
    rw [← Fintype.sum_prod_type F]
    refine Fintype.sum_equiv (splitRingWord (S := S) hL t) _ _ ?_
    intro x
    rw [splitRingProduct hL t]
    rfl
  rw [he]
  have hclean : (List.ofFn (fun i : Fin n => changedSiteTensor K A (v i))).prod =
      ∑ b : Fin n → S, V b • B b := by
    exact (weightedMatrixProduct n (fun _ => A) (fun i => K (v i))).symm
  change _ =
    ((∑ a : Fin k → S, U a • D a) *
      (List.ofFn (fun i : Fin n => changedSiteTensor K A (v i))).prod).trace
  rw [hclean, Finset.sum_mul, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [Finset.mul_sum, Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro b _
  rw [smul_mul_assoc, mul_smul_comm, smul_smul, Matrix.trace_smul, smul_eq_mul]

theorem physicalDefect_sum_transform {S : Type*} [Fintype S]
    {L k n : ℕ} [NeZero L] (hL : L=k+n)
    (K : Matrix S S ℂ) (A : S → VirtualMat) (D : (Fin k → S) → VirtualMat) :
    (tensorLift (I := ZMod L) K).mulVec
      (∑ t : ZMod L, physicalDefectTrace n A D t) =
    ∑ t : ZMod L, physicalDefectTrace n
      (changedSiteTensor K A) (changedLocalTensor K D) t := by
  change (tensorLift (I := ZMod L) K).mulVecLin _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro t _
  funext w
  exact physicalDefect_transform hL K A D t w

theorem canonical_clean_product_eq {L : ℕ} (b : ZMod L → BlockAlphabet)
    (t : ZMod L) (n : ℕ) :
    (List.ofFn (fun i : Fin n => canonicalBlock
      (blockAtBond b (t+(i.val : ZMod L))))).prod = cleanBlockProduct b t n := by
  induction n generalizing t with
  | zero => simp [cleanBlockProduct]
  | succ n ih =>
    rw [List.ofFn_succ, List.prod_cons, cleanBlockProduct]
    simp only [Fin.val_zero, Nat.cast_zero, add_zero]
    congr 1
    rw [← ih (t+1)]
    congr 1
    apply congrArg List.ofFn
    funext i
    simp [Nat.cast_add, add_comm, add_left_comm, add_assoc]

theorem canonical_physicalDefect_eq {L k q : ℕ}
    (D : (Fin k → BlockAlphabet) → VirtualMat) (t : ZMod L)
    (b : ZMod L → BlockAlphabet) :
    physicalDefectTrace (q+1) canonicalBlock D t (blockAtBond b) =
      blockedDefectTrace q D t b := by
  unfold physicalDefectTrace blockedDefectTrace
  have he : (List.ofFn (fun j : Fin (q+1) => canonicalBlock
      (blockAtBond b (t+((k+j.val : ℕ) : ZMod L))))).prod =
      cleanBlockProduct b (t+(k : ZMod L)) (q+1) := by
    rw [← canonical_clean_product_eq]
    congr 1
    apply congrArg List.ofFn
    funext i
    simp [Nat.cast_add,add_assoc]
  rw [he]

/-- Exact stable kernel for any blocked tensor that can be changed to
the canonical matrix-unit tensor by an invertible physical coordinate map. -/
theorem physicalDefect_kernel_stable {L M k q q' : ℕ}
    [NeZero L] [NeZero M]
    (hL : L=k+1+q) (hM : M=k+1+q')
    (hlargeL : 2*(k+1) ≤ L) (hlargeM : 2*(k+1) ≤ M)
    (K J : Matrix BlockAlphabet BlockAlphabet ℂ) (hJK : J*K=1)
    (A : BlockAlphabet → VirtualMat) (hA : changedSiteTensor K A = canonicalBlock)
    (D : (Fin k → BlockAlphabet) → VirtualMat) :
    (∀ w : ZMod L → BlockAlphabet, ∑ t : ZMod L,
      physicalDefectTrace (q+1) A D t w = 0) ↔
    (∀ w : ZMod M → BlockAlphabet, ∑ t : ZMod M,
      physicalDefectTrace (q'+1) A D t w = 0) := by
  classical
  have reduction (C : ℕ) [NeZero C] (m : ℕ) (hc : C=k+1+m) :
      (∀ w : ZMod C → BlockAlphabet, ∑ t : ZMod C,
        physicalDefectTrace (m+1) A D t w = 0) ↔
      (∀ b : ZMod C → BlockAlphabet, ∑ t : ZMod C,
        blockedDefectTrace m (changedLocalTensor K D) t b = 0) := by
    let f : (ZMod C → BlockAlphabet) → ℂ :=
      ∑ t : ZMod C, physicalDefectTrace (m+1) A D t
    have hf : (tensorLift (I := ZMod C) K).mulVec f =
        ∑ t : ZMod C, physicalDefectTrace (m+1) canonicalBlock
          (changedLocalTensor K D) t := by
      rw [physicalDefect_sum_transform (by omega : C=k+(m+1)) K A D, hA]
    constructor
    · intro h b
      have hz : f = 0 := by funext w; simpa [f,Finset.sum_apply] using h w
      have hh := congrFun hf (blockAtBond b)
      rw [hz,Matrix.mulVec_zero] at hh
      simpa only [Pi.zero_apply, Finset.sum_apply, canonical_physicalDefect_eq] using hh.symm
    · intro h
      have hz : (tensorLift (I := ZMod C) K).mulVec f = 0 := by
        rw [hf]
        funext w
        have hw := h (bondAtBlock w)
        simpa only [← canonical_physicalDefect_eq, block_bond_inverse,
          Finset.sum_apply, Pi.zero_apply] using hw
      have hh := (tensorLift_preserves_zero K J hJK f).1 hz
      intro w
      simpa [f,Finset.sum_apply] using congrFun hh w
  exact (reduction L q hL).trans
    ((blockedDefect_kernel_stable hL hM hlargeL hlargeM (changedLocalTensor K D)).trans
      (reduction M q' hM).symm)

end PC003074

#print axioms PC003074.splitRingProduct
#print axioms PC003074.physicalDefect_transform
#print axioms PC003074.physicalDefect_kernel_stable

namespace PC003074

/-- Row-oriented matrix for an invertible coordinate change on the
physical alphabet. Its inverse is the matrix of the inverse change. -/
def changeRows {A : Type*} [DecidableEq A]
    (e : (A → ℂ) ≃ₗ[ℂ] (A → ℂ)) : Matrix A A ℂ :=
  fun a b => e (Pi.single a 1) b

theorem changeRows_mul_inverse {A : Type*} [Fintype A] [DecidableEq A]
    (e : (A → ℂ) ≃ₗ[ℂ] (A → ℂ)) :
    changeRows e.symm * changeRows e = 1 := by
  classical
  ext a b
  have hexpand (v : A → ℂ) : (∑ i : A, v i • Pi.single i 1) = v := by
    funext j
    simp [Finset.sum_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul]
  have h := congrFun (e.apply_symm_apply (Pi.single a (1 : ℂ))) b
  calc
    (changeRows e.symm * changeRows e) a b =
        (∑ i : A, e.symm (Pi.single a 1) i * e (Pi.single i 1) b) := rfl
    _ = e (∑ i : A, e.symm (Pi.single a 1) i • Pi.single i 1) b := by
      simp [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    _ = (1 : Matrix A A ℂ) a b := by
      rw [hexpand, e.apply_symm_apply]
      simp [Pi.single_apply, Matrix.one_apply, eq_comm]

/-- The exact blocked defect theorem applies to the physical AKLT tensor
for every complex coherent parameter, including degenerate parameters. -/
theorem akltBlock_defect_kernel_stable {L M k q q' : ℕ}
    [NeZero L] [NeZero M]
    (hL : L = k+1+q) (hM : M = k+1+q')
    (hlargeL : 2*(k+1) ≤ L) (hlargeM : 2*(k+1) ≤ M)
    (z : ℂ) (D : (Fin k → BlockAlphabet) → VirtualMat) :
    (∀ w : ZMod L → BlockAlphabet, ∑ t : ZMod L,
      physicalDefectTrace (q+1) (physicalBlock z) D t w = 0) ↔
    (∀ w : ZMod M → BlockAlphabet, ∑ t : ZMod M,
      physicalDefectTrace (q'+1) (physicalBlock z) D t w = 0) := by
  obtain ⟨e,he⟩ := physicalBlock_canonicalize z
  have hA : changedSiteTensor (changeRows e) (physicalBlock z) = canonicalBlock := by
    funext a
    exact he a
  exact physicalDefect_kernel_stable hL hM hlargeL hlargeM
    (changeRows e) (changeRows e.symm) (changeRows_mul_inverse e)
    (physicalBlock z) hA D

end PC003074

#print axioms PC003074.changeRows_mul_inverse
#print axioms PC003074.akltBlock_defect_kernel_stable

end

end


/- Development module: OperatorStability -/
section

open scoped BigOperators Matrix
noncomputable section

namespace PC003074
open PhysicsCommons.PC003074

/-- The local operator alphabet consists of one row and one column symbol. -/
abbrev OpAlphabet := Fin 3 × Fin 3

def vecOperator {L : ℕ} (h : SpinOperator L) (w : Fin L → OpAlphabet) : ℂ :=
  h (fun i => (w i).1) (fun i => (w i).2)

def siteEquiv (L : ℕ) [NeZero L] : Fin L ≃ ZMod L where
  toFun i := i.val
  invFun x := ⟨x.val, ZMod.val_lt x⟩
  left_inv i := Fin.ext (ZMod.val_natCast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

theorem siteEquiv_blockSite {L r : ℕ} [NeZero L] (j : Fin L) (i : Fin r) :
    siteEquiv L (blockSite j i) = ringWindow (siteEquiv L j) i := by
  change (( (j.val + i.val) % L : ℕ) : ZMod L) =
    (j.val : ZMod L) + (i.val : ZMod L)
  rw [← Nat.cast_add]
  apply (ZMod.natCast_eq_natCast_iff' _ _ _).2
  simp

def cyclicVec {L : ℕ} [NeZero L] (h : SpinOperator L) (w : ZMod L → OpAlphabet) : ℂ :=
  vecOperator h (fun i => w (siteEquiv L i))

theorem cyclicVec_zero_iff {L : ℕ} [NeZero L] (h : SpinOperator L) :
    (∀ w : ZMod L → OpAlphabet, cyclicVec h w = 0) ↔ h = 0 := by
  constructor
  · intro hz
    ext a b
    let w : ZMod L → OpAlphabet := fun x => (a ((siteEquiv L).symm x), b ((siteEquiv L).symm x))
    have h' := hz w
    simpa [cyclicVec, vecOperator, w] using h'
  · rintro rfl w
    rfl

def identityRef (s : OpAlphabet) : ℂ := if s.1 = s.2 then 1 else 0

/-- The zero condition outside the local window is exactly the product
of the diagonal one-site identity coefficients. -/
theorem cyclicVec_embed {L r : ℕ} [NeZero L] (h : SpinOperator r)
    (j : Fin L) (w : ZMod L → OpAlphabet) :
    cyclicVec (embed h j) w =
      ringInsert identityRef (vecOperator h) (siteEquiv L j) w := by
  classical
  let t := siteEquiv L j
  let P : ZMod L → Prop := fun x => ∃ i : Fin r, ringWindow t i = x
  let diag : ZMod L → Prop := fun x => (w x).1 = (w x).2
  have hp (k : Fin L) :
      P (siteEquiv L k) ↔ ∃ i : Fin r, blockSite j i = k := by
    constructor
    · rintro ⟨i,hi⟩
      exact ⟨i,(siteEquiv L).injective (by rw [siteEquiv_blockSite]; exact hi)⟩
    · rintro ⟨i,hi⟩
      exact ⟨i,by rw [← siteEquiv_blockSite,hi]⟩
  have ho :
      (∀ k : Fin L, (∀ i : Fin r, blockSite j i ≠ k) → diag (siteEquiv L k)) ↔
      ∀ x : ZMod L, ¬ P x → diag x := by
    constructor
    · intro h' x hx
      obtain ⟨k,rfl⟩ := (siteEquiv L).surjective x
      exact h' k (fun i hi => hx ((hp k).2 ⟨i,hi⟩))
    · intro h' k hk
      exact h' _ (fun hx => by
        obtain ⟨i,hi⟩ := (hp k).1 hx
        exact hk i hi)
  have hprod : (∏ x : ZMod L, if P x then (1 : ℂ) else identityRef (w x)) =
      if ∀ x : ZMod L, ¬ P x → diag x then 1 else 0 := by
    by_cases hh : ∀ x : ZMod L, ¬ P x → diag x
    · rw [if_pos hh]
      apply Finset.prod_eq_one
      intro x _
      by_cases hx : P x
      · simp [hx]
      · have hd := hh x hx
        simp [hx, identityRef, diag] at hd ⊢
        exact hd
    · rw [if_neg hh]
      push_neg at hh
      obtain ⟨x,hx,hd⟩ := hh
      apply Finset.prod_eq_zero (Finset.mem_univ x)
      simp [hx, identityRef, diag] at hd ⊢
      exact hd
  have hi : ∀ i : Fin r, siteEquiv L (blockSite j i) = ringWindow t i :=
    fun i => siteEquiv_blockSite j i
  change (if ∀ k : Fin L, (∀ i : Fin r, blockSite j i ≠ k) →
      diag (siteEquiv L k) then
      h (fun i => (w (siteEquiv L (blockSite j i))).1)
        (fun i => (w (siteEquiv L (blockSite j i))).2)
      else 0) =
    h (fun i => (w (ringWindow t i)).1) (fun i => (w (ringWindow t i)).2) *
      ∏ x : ZMod L, if P x then 1 else identityRef (w x)
  simp only [hi, hprod]
  by_cases hh : ∀ x : ZMod L, ¬ P x → diag x
  · rw [if_pos (ho.mpr hh), if_pos hh, mul_one]
  · rw [if_neg (fun h' => hh (ho.mp h')), if_neg hh, mul_zero]

theorem cyclicVec_translate {L r : ℕ} [NeZero L] (h : SpinOperator r)
    (w : ZMod L → OpAlphabet) :
    cyclicVec (translateSum L h) w =
      ringTranslate identityRef (vecOperator h) w := by
  classical
  unfold cyclicVec vecOperator translateSum ringTranslate
  rw [Matrix.sum_apply]
  refine Fintype.sum_equiv (siteEquiv L) _ _ ?_
  intro j
  exact cyclicVec_embed h j w

def opBase : OpAlphabet := (0,0)

def opShift : Matrix OpAlphabet OpAlphabet ℂ :=
  fun x y => if y = opBase ∧ x.1 = x.2 ∧ x ≠ opBase then 1 else 0

def opJ : Matrix OpAlphabet OpAlphabet ℂ := 1 + opShift
def opK : Matrix OpAlphabet OpAlphabet ℂ := 1 - opShift

theorem opShift_square : (opShift : Matrix OpAlphabet OpAlphabet ℂ) * opShift = 0 := by
  ext x y
  simp only [Matrix.mul_apply, Matrix.zero_apply]
  apply Finset.sum_eq_zero
  intro z _
  by_cases hz : z = opBase
  · subst z
    simp [opShift]
  · simp [opShift,hz]

theorem opKJ : opK * opJ = 1 := by
  unfold opK opJ
  rw [sub_mul, mul_add, mul_add, one_mul, one_mul, mul_one, opShift_square, add_zero]
  abel

theorem opJK : opJ * opK = 1 := by
  unfold opK opJ
  rw [add_mul, mul_sub, mul_sub, one_mul, one_mul, mul_one, opShift_square, sub_zero]
  abel

theorem opJ_reference (x : OpAlphabet) : opJ x opBase = identityRef x := by
  by_cases hx : x = opBase
  · subst x
    simp [opJ, opShift, identityRef, opBase, Matrix.one_apply]
  · simp [opJ, opShift, identityRef, hx, Matrix.one_apply]

open scoped Classical in
/-- The translation-sum kernel of a local operator is independent of all
chain lengths at least twice the local interaction range. -/
theorem translateSum_kernel_iff {L r : ℕ} [NeZero L] (hL : 2*r ≤ L)
    (h : SpinOperator r) :
    translateSum L h = 0 ↔
      ∀ a : Fin r → OpAlphabet,
        (∑ b ∈ Finset.univ.filter (fun b =>
          ∃ s : ℤ, ∀ i, extendWord opBase a i = extendWord opBase b (i+s)),
          (tensorLift (I := Fin r) opK).mulVec (vecOperator h) b) = 0 := by
  rw [← cyclicVec_zero_iff]
  simp only [cyclicVec_translate]
  have href : (fun x => opJ x opBase) = identityRef := funext opJ_reference
  simpa only [href] using ringTranslate_kernel hL opK opJ opKJ opJK opBase (vecOperator h)

theorem densityKernel_stable {L M r : ℕ} [NeZero L] [NeZero M]
    (hL : 2*r ≤ L) (hM : 2*r ≤ M) :
    LinearMap.ker (sumDensityLinear L r) = LinearMap.ker (sumDensityLinear M r) := by
  ext h
  simp only [LinearMap.mem_ker, sumDensityLinear_apply]
  exact (translateSum_kernel_iff hL (h : SpinOperator r)).trans
    (translateSum_kernel_iff hM (h : SpinOperator r)).symm

end PC003074

#print axioms PC003074.cyclicVec_embed
#print axioms PC003074.cyclicVec_translate
#print axioms PC003074.opKJ
#print axioms PC003074.opJK
#print axioms PC003074.translateSum_kernel_iff
#print axioms PC003074.densityKernel_stable

end

end


/- Development module: RingMPSCore -/
section

open scoped BigOperators Matrix
noncomputable section

namespace PC003074
open PhysicsCommons.PC003074

/-- Ordered product along an oriented cyclic interval. -/
def ringMatProd {L : ℕ} (X : ZMod L → VirtualMat) (t : ZMod L) (n : ℕ) : VirtualMat :=
  (List.ofFn (fun i : Fin n => X (t+(i.val : ZMod L)))).prod

theorem ringMatProd_succ {L : ℕ} (X : ZMod L → VirtualMat) (t : ZMod L) (n : ℕ) :
    ringMatProd X t (n+1) = X t * ringMatProd X (t+1) n := by
  unfold ringMatProd
  rw [List.ofFn_succ,List.prod_cons]
  simp only [Fin.val_zero,Nat.cast_zero,add_zero]
  congr 1
  congr 1
  apply congrArg List.ofFn
  funext i
  simp [Nat.cast_add,add_assoc,add_comm,add_left_comm]

theorem ringMatProd_succ_right {L : ℕ} (X : ZMod L → VirtualMat) (t : ZMod L) (n : ℕ) :
    ringMatProd X t (n+1) = ringMatProd X t n * X (t+(n : ZMod L)) := by
  unfold ringMatProd
  rw [List.ofFn_succ',List.concat_eq_append,List.prod_append]
  simp

theorem ringMatProd_add {L : ℕ} (X : ZMod L → VirtualMat) (t : ZMod L)
    (k n : ℕ) :
    ringMatProd X t (k+n) =
      ringMatProd X t k * ringMatProd X (t+(k : ZMod L)) n := by
  induction n with
  | zero => simp [ringMatProd]
  | succ n ih =>
    rw [Nat.add_succ,ringMatProd_succ_right,ih,ringMatProd_succ_right]
    simp [Nat.cast_add,mul_assoc,add_assoc]

/-- Trace of a full cyclic product is independent of the cut. -/
theorem ringTrace_cut {L : ℕ} [NeZero L] (X : ZMod L → VirtualMat) (t : ZMod L) :
    (ringMatProd X t L).trace = (ringMatProd X 0 L).trace := by
  have hs (s : ZMod L) :
      (ringMatProd X (s+1) L).trace = (ringMatProd X s L).trace := by
    have hL : L-1+1 = L := by have := NeZero.ne L; omega
    have hleft : ringMatProd X (s+1) L = ringMatProd X (s+1) (L-1+1) :=
      congrArg (fun n => ringMatProd X (s+1) n) hL.symm
    rw [hleft,ringMatProd_succ_right]
    have he : s+1+((L-1 : ℕ) : ZMod L) = s := by
      have hc : (((L-1+1 : ℕ)) : ZMod L) = 0 := by rw [hL,ZMod.natCast_self]
      push_cast at hc
      calc
        _ = s+(((L-1 : ℕ) : ZMod L)+1) := by abel
        _ = s := by rw [hc,add_zero]
    rw [he,Matrix.trace_mul_comm]
    have hright : ringMatProd X s L = ringMatProd X s (L-1+1) :=
      congrArg (fun n => ringMatProd X s n) hL.symm
    rw [hright,ringMatProd_succ]
  have h (n : ℕ) :
      (ringMatProd X (n : ZMod L) L).trace = (ringMatProd X 0 L).trace := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,hs,ih]
  simpa only [ZMod.natCast_zmod_val] using h t.val

def ringWordEquiv (L : ℕ) [NeZero L] : (ZMod L → Fin 3) ≃ Word L where
  toFun w i := w (siteEquiv L i)
  invFun w x := w ((siteEquiv L).symm x)
  left_inv w := by funext x; simp
  right_inv w := by funext i; simp

def ringTensorKet {L : ℕ} (A : ZMod L → Fin 3 → VirtualMat)
    (w : ZMod L → Fin 3) : ℂ :=
  (ringMatProd (fun x => A x (w x)) 0 L).trace

def rationalRingTensor {L : ℕ} (z : ℂ) (x : ZMod L) (s : Fin 3) : VirtualMat :=
  physicalA (z*(-1:ℂ)^x.val) s

theorem rationalKet_ring {L : ℕ} [NeZero L] (z : ℂ) (w : ZMod L → Fin 3) :
    rationalKet L z (ringWordEquiv L w) =
      ringTensorKet (rationalRingTensor z) w := by
  unfold rationalKet tensorKet ringTensorKet ringMatProd
  congr 2
  apply congrArg List.ofFn
  funext i
  have hi : (siteEquiv L i).val = i.val := ZMod.val_natCast_of_lt i.isLt
  simp [ringWordEquiv,siteEquiv,rationalRingTensor,hi,ZMod.val_natCast_of_lt i.isLt]

/-- A matrix-entry of a wrapped density depends only on the local word
pair, and on equality of the clean complement words. -/
theorem embed_entry_split {L r n : ℕ} [NeZero L] (hL : L=r+n)
    (h : SpinOperator r) (j : Fin L) (u v : ZMod L → Fin 3) :
    embed h j (ringWordEquiv L u) (ringWordEquiv L v) =
      if (splitRingWord hL (siteEquiv L j) u).2 =
          (splitRingWord hL (siteEquiv L j) v).2 then
        h (splitRingWord hL (siteEquiv L j) u).1
          (splitRingWord hL (siteEquiv L j) v).1
      else 0 := by
  classical
  let t := siteEquiv L j
  let e := splitRingIndex hL t
  have ho :
      (∀ i : Fin L, (∀ k : Fin r, blockSite j k ≠ i) →
        u (siteEquiv L i) = v (siteEquiv L i)) ↔
      (splitRingWord hL t u).2 = (splitRingWord hL t v).2 := by
    constructor
    · intro he
      funext a
      change u (e (Sum.inr a)) = v (e (Sum.inr a))
      obtain ⟨i,hi⟩ := (siteEquiv L).surjective (e (Sum.inr a))
      rw [← hi]
      apply he i
      intro k hk
      have hki : e (Sum.inl k) = e (Sum.inr a) := by
        rw [splitRingIndex_left, ← siteEquiv_blockSite j k, hk,hi]
      have hh := e.injective hki
      cases hh
    · intro he i hi
      obtain ⟨x,hx⟩ := e.surjective (siteEquiv L i)
      cases x with
      | inl k =>
        exfalso
        apply hi k
        apply (siteEquiv L).injective
        rw [siteEquiv_blockSite]
        exact hx
      | inr k =>
        rw [← hx]
        exact congrFun he k
  have hu : (fun k : Fin r => u (siteEquiv L (blockSite j k))) =
      (splitRingWord hL t u).1 := by funext k; exact congrArg u (siteEquiv_blockSite j k)
  have hv : (fun k : Fin r => v (siteEquiv L (blockSite j k))) =
      (splitRingWord hL t v).1 := by funext k; exact congrArg v (siteEquiv_blockSite j k)
  change (if ∀ i : Fin L, (∀ k : Fin r, blockSite j k ≠ i) →
      u (siteEquiv L i) = v (siteEquiv L i) then
      h (fun k => u (siteEquiv L (blockSite j k)))
        (fun k => v (siteEquiv L (blockSite j k)))
      else 0) = _
  rw [hu,hv]
  by_cases hc : (splitRingWord hL t u).2 = (splitRingWord hL t v).2
  · rw [if_pos (ho.mpr hc),if_pos hc]
  · rw [if_neg (fun he => hc (ho.mp he)),if_neg hc]

/-- Exact local insertion tensor for an arbitrary site-dependent MPS. -/
def localTensorInsertion {L r : ℕ} (A : ZMod L → Fin 3 → VirtualMat)
    (h : SpinOperator r) (t : ZMod L) (u : Word r) : VirtualMat :=
  ∑ v : Word r, h u v •
    (List.ofFn (fun i : Fin r => A (ringWindow t i) (v i))).prod

/-- The action of a local operator on the periodic MPS is exactly one
matrix insertion times the clean complement, including wraparound. -/
theorem embed_ringTensorKet {L r n : ℕ} [NeZero L] (hL : L=r+n)
    (A : ZMod L → Fin 3 → VirtualMat) (h : SpinOperator r)
    (j : Fin L) (w : ZMod L → Fin 3) :
    (embed h j).mulVec
      (fun v : Word L => ringTensorKet A ((ringWordEquiv L).symm v))
      (ringWordEquiv L w) =
      (localTensorInsertion A h (siteEquiv L j) (splitRingWord hL (siteEquiv L j) w).1 *
        ringMatProd (fun x => A x (w x)) (siteEquiv L j+(r : ZMod L)) n).trace := by
  classical
  let t := siteEquiv L j
  let e := splitRingWord (S := Fin 3) hL t
  let u := (e w).1
  let b := (e w).2
  let P : Word r → VirtualMat := fun v => (List.ofFn (fun i : Fin r => A (ringWindow t i) (v i))).prod
  let Q : (Fin n → Fin 3) → VirtualMat := fun v =>
    (List.ofFn (fun i : Fin n => A (t+((r+i.val : ℕ) : ZMod L)) (v i))).prod
  have hket (v : ZMod L → Fin 3) :
      ringTensorKet A v = (P (e v).1 * Q (e v).2).trace := by
    unfold ringTensorKet
    rw [← ringTrace_cut (fun x => A x (v x)) t]
    have he := congrArg (fun l => ringMatProd (fun x => A x (v x)) t l) hL
    rw [he,ringMatProd_add]
    congr 2
    unfold ringMatProd Q
    congr 1
    apply congrArg List.ofFn
    funext i
    simp [e,splitRingWord,Nat.cast_add,add_assoc]
  have hsum :
      (embed h j).mulVec
        (fun v : Word L => ringTensorKet A ((ringWordEquiv L).symm v))
        (ringWordEquiv L w) =
      ∑ v : Word r, ∑ c : Fin n → Fin 3,
        (if b = c then h u v else 0) * (P v * Q c).trace := by
    simp only [Matrix.mulVec,dotProduct]
    let F : Word r × (Fin n → Fin 3) → ℂ := fun p =>
      (if b = p.2 then h u p.1 else 0) * (P p.1 * Q p.2).trace
    change _ = ∑ v : Word r, ∑ c : Fin n → Fin 3, F (v,c)
    rw [← Fintype.sum_prod_type F]
    refine Fintype.sum_equiv ((ringWordEquiv L).symm.trans e) _ _ ?_
    intro x
    let v := (ringWordEquiv L).symm x
    have hv : ringWordEquiv L v = x := (ringWordEquiv L).apply_symm_apply x
    change (embed h j) (ringWordEquiv L w) x * ringTensorKet A v =
      (if b = (e v).2 then h u (e v).1 else 0) * (P (e v).1 * Q (e v).2).trace
    rw [← hv, embed_entry_split hL, hket]
  rw [hsum]
  have hinner (v : Word r) :
      (∑ c : Fin n → Fin 3, (if b = c then h u v else 0) * (P v * Q c).trace) =
        h u v * (P v * Q b).trace := by
    rw [Finset.sum_eq_single b]
    · simp
    · intro c _ hc
      simp [Ne.symm hc]
    · simp
  simp only [hinner]
  have he : Q b = ringMatProd (fun x => A x (w x)) (t+(r : ZMod L)) n := by
    unfold Q ringMatProd
    congr 1
    apply congrArg List.ofFn
    funext i
    simp [b,e,splitRingWord,Nat.cast_add,add_assoc]
  change _ = ((∑ v : Word r, h u v • P v) * _).trace
  rw [← he,Finset.sum_mul,Matrix.trace_sum]
  apply Finset.sum_congr rfl
  intro v _
  rw [smul_mul_assoc,Matrix.trace_smul,smul_eq_mul]

end PC003074

#print axioms PC003074.ringTrace_cut
#print axioms PC003074.rationalKet_ring
#print axioms PC003074.embed_entry_split
#print axioms PC003074.embed_ringTensorKet

end

end


/- Development module: LocalScalarCore -/
section

open scoped BigOperators Matrix
noncomputable section

namespace PC003074
open PhysicsCommons.PC003074

/-- A local staggered matrix product, with its parameter measured at
the first site rather than at an arbitrary global origin. -/
def localWordMatrix {r : ℕ} (z : ℂ) (w : Word r) : VirtualMat :=
  (List.ofFn (fun i : Fin r => physicalA (z*(-1:ℂ)^i.val) (w i))).prod

def localDensityTensor {r : ℕ} (h : SpinOperator r) (z : ℂ) (u : Word r) :
    VirtualMat :=
  ∑ v : Word r, h u v • localWordMatrix z v

theorem localWordMatrix_cons {r : ℕ} (z : ℂ) (a : Fin 3) (w : Word r) :
    localWordMatrix z (Fin.cons a w) =
      physicalA z a * localWordMatrix (-z) w := by
  unfold localWordMatrix
  rw [List.ofFn_succ,List.prod_cons]
  simp only [Fin.cons_zero,Fin.val_zero,pow_zero,mul_one,Fin.cons_succ,Fin.val_succ]
  congr 1
  congr 1
  apply congrArg List.ofFn
  funext i
  rw [pow_succ]
  congr 1
  ring

theorem localWordMatrix_zeros (r : ℕ) (z : ℂ) :
    localWordMatrix z (fun _ : Fin r => 1) = aZero^r := by
  simp [localWordMatrix,physicalA,List.ofFn_const]

/-- For any sufficiently long complement, the exact trace tests
distinguish all possible virtual matrices. -/
theorem localWordMatrix_separating {n : ℕ} (hn : 2 ≤ n) (z : ℂ)
    (D : VirtualMat) (h : ∀ w : Word n, (D*localWordMatrix z w).trace = 0) :
    D = 0 := by
  obtain ⟨q,hq⟩ : ∃ q : ℕ, n=q+2 := ⟨n-2,by omega⟩
  subst n
  let Z := aZero^q
  have hz : Z*Z = 1 := aZero_pow_involution q
  have ht : ∀ a : BlockAlphabet, (Z*D*physicalBlock z a).trace = 0 := by
    intro a
    have hh := h (Fin.cons a.1 (Fin.cons a.2 (fun _ : Fin q => 1)))
    rw [localWordMatrix_cons,localWordMatrix_cons,neg_neg,localWordMatrix_zeros] at hh
    have he : (Z*D*physicalBlock z a).trace =
        (D*(physicalA z a.1*(physicalA (-z) a.2*Z))).trace := by
      rw [mul_assoc Z D,Matrix.trace_mul_comm]
      simp [physicalBlock,mul_assoc]
    exact he.trans hh
  have hzero := twoSite_trace_separating z (Z*D) ht
  calc
    D = Z*(Z*D) := by rw [← mul_assoc,hz,one_mul]
    _ = 0 := by rw [hzero,mul_zero]

theorem rationalRingTensor_shift {m : ℕ} [NeZero (2*m)]
    (z : ℂ) (t : ZMod (2*m)) (i : ℕ) (a : Fin 3) :
    rationalRingTensor z (t+(i : ZMod (2*m))) a =
      physicalA ((z*(-1:ℂ)^t.val)*(-1:ℂ)^i) a := by
  have hv : (t+(i : ZMod (2*m))).val = (t.val+i)%(2*m) := by
    calc
      _ = (((t.val+i : ℕ) : ZMod (2*m))).val := by rw [Nat.cast_add,ZMod.natCast_zmod_val]
      _ = _ := ZMod.val_natCast _ _
  unfold rationalRingTensor
  rw [hv,sign_mod_even,pow_add,mul_assoc]

theorem ringMatProd_rational {m n : ℕ} [NeZero (2*m)]
    (z : ℂ) (t : ZMod (2*m)) (w : ZMod (2*m) → Fin 3) :
    ringMatProd (fun x => rationalRingTensor z x (w x)) t n =
      localWordMatrix (z*(-1:ℂ)^t.val) (fun i : Fin n => w (t+(i.val : ZMod (2*m)))) := by
  unfold ringMatProd localWordMatrix
  congr 1
  apply congrArg List.ofFn
  funext i
  exact rationalRingTensor_shift z t i.val (w _)

theorem localTensorInsertion_rational {m r : ℕ} [NeZero (2*m)]
    (z : ℂ) (h : SpinOperator r) (t : ZMod (2*m)) (u : Word r) :
    localTensorInsertion (rationalRingTensor z) h t u =
      localDensityTensor h (z*(-1:ℂ)^t.val) u := by
  unfold localTensorInsertion localDensityTensor
  apply Finset.sum_congr rfl
  intro v _
  congr 1
  unfold localWordMatrix
  congr 1
  apply congrArg List.ofFn
  funext i
  exact rationalRingTensor_shift z t i.val (v i)

/-- A local eigen-operator test is exactly a finite virtual tensor
test, independent of the length of any complement of at least two sites. -/
theorem localScalar_fixed {m r n : ℕ} [NeZero (2*m)]
    (hL : 2*m=r+n) (hn : 2 ≤ n)
    (h : SpinOperator r) (j : Fin (2*m)) (z e : ℂ) :
    (embed h j).mulVec (rationalKet (2*m) z) =
      e • rationalKet (2*m) z ↔
    ∀ u : Word r,
      localDensityTensor h (z*(-1:ℂ)^(siteEquiv (2*m) j).val) u =
      e • localWordMatrix (z*(-1:ℂ)^(siteEquiv (2*m) j).val) u := by
  classical
  let t := siteEquiv (2*m) j
  let p := z*(-1:ℂ)^t.val
  let q := z*(-1:ℂ)^(t+(r : ZMod (2*m))).val
  let E := splitRingWord (S := Fin 3) hL t
  have hk : rationalKet (2*m) z =
      fun v : Word (2*m) => ringTensorKet (rationalRingTensor z) ((ringWordEquiv (2*m)).symm v) := by
    funext v
    have hv := rationalKet_ring z ((ringWordEquiv (2*m)).symm v)
    simpa using hv
  have ha (w : ZMod (2*m) → Fin 3) :
      (embed h j).mulVec (rationalKet (2*m) z) (ringWordEquiv (2*m) w) =
        (localDensityTensor h p (E w).1 * localWordMatrix q (E w).2).trace := by
    rw [hk,embed_ringTensorKet hL,localTensorInsertion_rational,ringMatProd_rational]
    have hw : (fun i : Fin n => w (t+(r : ZMod (2*m))+(i.val : ZMod (2*m)))) = (E w).2 := by
      funext i
      simp [E,splitRingWord,Nat.cast_add,add_assoc]
    change (localDensityTensor h p (E w).1 * localWordMatrix q (fun i : Fin n => w (t+(r : ZMod (2*m))+(i.val : ZMod (2*m))))).trace = _
    rw [hw]
  have hb (w : ZMod (2*m) → Fin 3) :
      rationalKet (2*m) z (ringWordEquiv (2*m) w) =
        (localWordMatrix p (E w).1 * localWordMatrix q (E w).2).trace := by
    rw [rationalKet_ring]
    unfold ringTensorKet
    rw [← ringTrace_cut (fun x => rationalRingTensor z x (w x)) t]
    have he := congrArg (fun l => ringMatProd (fun x => rationalRingTensor z x (w x)) t l) hL
    rw [he,ringMatProd_add,ringMatProd_rational,ringMatProd_rational]
    have hw : (fun i : Fin n => w (t+(r : ZMod (2*m))+(i.val : ZMod (2*m)))) = (E w).2 := by
      funext i
      simp [E,splitRingWord,Nat.cast_add,add_assoc]
    change (localWordMatrix p (E w).1 * localWordMatrix q (fun i : Fin n => w (t+(r : ZMod (2*m))+(i.val : ZMod (2*m))))).trace = _
    rw [hw]
  constructor
  · intro he u
    apply sub_eq_zero.mp
    apply localWordMatrix_separating hn q
    intro v
    let w := E.symm (u,v)
    have h' := congrFun he (ringWordEquiv (2*m) w)
    rw [ha] at h'
    change _ = e * rationalKet (2*m) z (ringWordEquiv (2*m) w) at h'
    rw [hb] at h'
    have hw : E w = (u,v) := E.apply_symm_apply _
    rw [hw] at h'
    rw [sub_mul,Matrix.trace_sub,smul_mul_assoc,Matrix.trace_smul,smul_eq_mul,h',sub_self]
  · intro he
    funext v
    obtain ⟨w,rfl⟩ := (ringWordEquiv (2*m)).surjective v
    rw [ha,he (E w).1,smul_mul_assoc,Matrix.trace_smul]
    change _ = e • rationalKet (2*m) z (ringWordEquiv (2*m) w)
    rw [hb]

/-- The parameter shift by a staggered sign is invertible, so every
local placement has the same exact criterion on the complete tower. -/
theorem localScalar_tower {m r : ℕ} [NeZero (2*m)] (hr : r+2 ≤ 2*m)
    (h : SpinOperator r) (j : Fin (2*m)) :
    actsByCommonScalar (embed h j) ↔
      ∃ e : ℝ, ∀ z : ℂ, ∀ u : Word r,
        localDensityTensor h z u = (e:ℂ) • localWordMatrix z u := by
  unfold actsByCommonScalar
  refine exists_congr (fun e => ?_)
  rw [← coherentKet_scalar_iff]
  simp only [← rationalKet_eq_coherentKet]
  let s := (-1:ℂ)^(siteEquiv (2*m) j).val
  have hs : s ≠ 0 := pow_ne_zero _ (by norm_num)
  have hL : 2*m=r+(2*m-r) := by omega
  have hn : 2 ≤ 2*m-r := by omega
  constructor
  · intro he z u
    have h' := (localScalar_fixed hL hn h j (z/s) (e:ℂ)).1 (he (z/s)) u
    change localDensityTensor h (z/s*s) u = (e:ℂ) • localWordMatrix (z/s*s) u at h'
    rw [div_mul_cancel₀ _ hs] at h'
    exact h'
  · intro he z
    apply (localScalar_fixed hL hn h j z (e:ℂ)).2
    exact he (z*s)

/-- All Type-I local-density spaces stabilize once two clean sites
remain outside the local interval. -/
theorem locallyScalarDensities_stable {m n r : ℕ}
    [NeZero (2*m)] [NeZero (2*n)]
    (hm : r+2 ≤ 2*m) (hn : r+2 ≤ 2*n) :
    locallyScalarDensities (2*m) r = locallyScalarDensities (2*n) r := by
  ext h
  simp only [locallyScalarDensities_iff,localScalar_tower hm,localScalar_tower hn]
  constructor
  · intro h' _
    exact h' ⟨0,by omega⟩
  · intro h' _
    exact h' ⟨0,by omega⟩

end PC003074

#print axioms PC003074.localWordMatrix_separating
#print axioms PC003074.localScalar_fixed
#print axioms PC003074.locallyScalarDensities_stable

end

end


/- Development module: GlobalScalarCore -/
section

open scoped BigOperators Matrix
noncomputable section

namespace PC003074
open PhysicsCommons.PC003074

def pairRingSite {m : ℕ} (t : ZMod m) (a : Fin 2) : ZMod (2*m) :=
  ((2*t.val+a.val : ℕ) : ZMod (2*m))

theorem pairRingSite_at {m : ℕ} [NeZero m] [NeZero (2*m)]
    (j : Fin m) (a : Fin 2) :
    pairRingSite (siteEquiv m j) a = siteEquiv (2*m) (pairSite j a) := by
  unfold pairRingSite
  change ((2*((j.val : ZMod m).val)+a.val : ℕ) : ZMod (2*m)) = _
  rw [ZMod.val_natCast_of_lt j.isLt]
  rfl

/-- A wrapped block coordinate expands to the two consecutive spin
coordinates, even across the periodic seam. -/
theorem pairRingSite_shift {m : ℕ} [NeZero m]
    (t : ZMod m) (i : ℕ) (a : Fin 2) :
    pairRingSite (t+(i:ZMod m)) a =
      pairRingSite t 0 + ((2*i+a.val:ℕ):ZMod (2*m)) := by
  have hv : (t+(i:ZMod m)).val = (t.val+i)%m := by
    calc
      _ = (((t.val+i : ℕ) : ZMod m)).val := by rw [Nat.cast_add,ZMod.natCast_zmod_val]
      _ = _ := ZMod.val_natCast _ _
  unfold pairRingSite
  rw [hv]
  have hm := Nat.mod_add_div (t.val+i) m
  have he : 2*((t.val+i)%m)+a.val + (2*m)*((t.val+i)/m) =
      2*(t.val+i)+a.val := by nlinarith
  have hc := congrArg (fun n : ℕ => (n : ZMod (2*m))) he
  have hz : (2:ZMod (2*m))*(m:ZMod (2*m)) = 0 := by
    simpa only [Nat.cast_mul,Nat.cast_ofNat] using ZMod.natCast_self (2*m)
  push_cast at hc ⊢
  simp only [hz,zero_mul,add_zero] at hc
  change (2:ZMod (2*m))*(((t.val+i)%m : ℕ):ZMod (2*m))+(a.val:ZMod (2*m)) = _
  simpa only [Fin.val_zero,Nat.cast_zero,add_zero,mul_add,add_assoc] using hc

/-- Reindexing by the pairing bijection induces a bijection of all words. -/
def blockRingWord (m : ℕ) [NeZero m] [NeZero (2*m)] :
    (ZMod (2*m) → Fin 3) ≃ (ZMod m → BlockAlphabet) where
  toFun w t := (w (pairRingSite t 0),w (pairRingSite t 1))
  invFun w := (ringWordEquiv (2*m)).symm
    ((pairWordEquiv m).symm (fun i => w (siteEquiv m i)))
  left_inv w := by
    apply (ringWordEquiv (2*m)).injective
    rw [Equiv.apply_symm_apply]
    apply (pairWordEquiv m).injective
    rw [Equiv.apply_symm_apply]
    funext i
    change (w (pairRingSite (siteEquiv m i) 0),w (pairRingSite (siteEquiv m i) 1)) =
      (w (siteEquiv (2*m) (pairSite i 0)),w (siteEquiv (2*m) (pairSite i 1)))
    rw [pairRingSite_at,pairRingSite_at]
  right_inv w := by
    funext t
    obtain ⟨i,rfl⟩ := (siteEquiv m).surjective t
    change (((ringWordEquiv (2*m)).symm _) (pairRingSite (siteEquiv m i) 0),
      ((ringWordEquiv (2*m)).symm _) (pairRingSite (siteEquiv m i) 1)) = _
    rw [pairRingSite_at,pairRingSite_at]
    change (((pairWordEquiv m).symm (fun i => w (siteEquiv m i)))
        ((siteEquiv (2*m)).symm (siteEquiv (2*m) (pairSite i 0))),
      ((pairWordEquiv m).symm (fun i => w (siteEquiv m i)))
        ((siteEquiv (2*m)).symm (siteEquiv (2*m) (pairSite i 1)))) = _
    simp only [Equiv.symm_apply_apply]
    change (pairWordEquiv m ((pairWordEquiv m).symm (fun i => w (siteEquiv m i)))) i = _
    rw [Equiv.apply_symm_apply]

theorem pairRingSite_even_val {m : ℕ} [NeZero m] [NeZero (2*m)]
    (t : ZMod m) : (pairRingSite t 0).val = 2*t.val := by
  unfold pairRingSite
  rw [ZMod.val_natCast_of_lt (by have := ZMod.val_lt t; omega)]
  rfl

theorem minusOne_even (i : ℕ) : (-1:ℂ)^(2*i) = 1 := by
  rw [pow_mul]
  norm_num

theorem minusOne_odd (i : ℕ) : (-1:ℂ)^(2*i+1) = -1 := by
  rw [pow_succ,minusOne_even,one_mul]

/-- Pair all factors of a clean segment beginning at an even site. -/
theorem ringMatProd_paired {m n : ℕ} [NeZero m] [NeZero (2*m)]
    (z : ℂ) (t : ZMod m) (w : ZMod (2*m) → Fin 3) :
    ringMatProd (fun x => rationalRingTensor z x (w x))
      (pairRingSite t 0) (2*n) =
    (List.ofFn (fun i : Fin n => physicalBlock z
      (blockRingWord m w (t+(i.val:ZMod m))))).prod := by
  let X : ℕ → VirtualMat := fun i =>
    rationalRingTensor z (pairRingSite t 0+(i:ZMod (2*m))) (w (pairRingSite t 0+(i:ZMod (2*m))))
  have hpair := listProd_pairs n X 0
  simp only [zero_add] at hpair
  change (List.ofFn (fun i : Fin (2*n) => X i.val)).prod = _
  rw [hpair]
  congr 1
  apply congrArg List.ofFn
  funext i
  unfold X physicalBlock
  simp only [rationalRingTensor_shift,pairRingSite_even_val,
    minusOne_even,minusOne_odd,mul_one,mul_neg_one]
  change physicalA z (w (pairRingSite t 0+((2*i.val:ℕ):ZMod (2*m)))) *
      physicalA (-z) (w (pairRingSite t 0+((2*i.val+1:ℕ):ZMod (2*m)))) =
    physicalA z (w (pairRingSite (t+(i.val:ZMod m)) 0)) *
      physicalA (-z) (w (pairRingSite (t+(i.val:ZMod m)) 1))
  rw [pairRingSite_shift,pairRingSite_shift] <;> rfl

def pairedDefect {r k : ℕ} (hk : 0 < k) (h : SpinOperator r) (z : ℂ)
    (u : Fin k → BlockAlphabet) : VirtualMat :=
  localDensityTensor (pairedDensity hk h) z ((pairWordEquiv k).symm u)

/-- The translation sum on the registered physical ket becomes exactly
a uniform cyclic sum of blocked defects, with a local tensor independent
of the total chain length. -/
theorem translateAction_paired {m k n r : ℕ} [NeZero m] [NeZero (2*m)]
    (hL : m=k+n) (hk : 0 < k) (hr : r+1 ≤ 2*k)
    (h : SpinOperator r) (z : ℂ) (w : ZMod (2*m) → Fin 3) :
    (translateSum (2*m) h).mulVec (rationalKet (2*m) z)
      (ringWordEquiv (2*m) w) =
    ∑ t : ZMod m, physicalDefectTrace n (physicalBlock z)
      (pairedDefect hk h z) t (blockRingWord m w) := by
  classical
  have hLen : 2*m=2*k+2*n := by omega
  have hk' : rationalKet (2*m) z =
      fun v : Word (2*m) => ringTensorKet (rationalRingTensor z) ((ringWordEquiv (2*m)).symm v) := by
    funext v
    simpa using rationalKet_ring z ((ringWordEquiv (2*m)).symm v)
  rw [translateSum_pairs hk hr (by omega)]
  simp only [Matrix.sum_mulVec,Finset.sum_apply]
  refine Fintype.sum_equiv (siteEquiv m) _ _ ?_
  intro j
  let t := siteEquiv m j
  let T := pairRingSite t 0
  have ht : siteEquiv (2*m) (pairSite j 0) = T := (pairRingSite_at j 0).symm
  rw [hk',embed_ringTensorKet hLen,ht,localTensorInsertion_rational,
    pairRingSite_even_val,minusOne_even,mul_one]
  have hu : (splitRingWord hLen T w).1 =
      (pairWordEquiv k).symm (fun i => blockRingWord m w (ringWindow t i)) := by
    apply (pairWordEquiv k).injective
    rw [Equiv.apply_symm_apply]
    funext i
    apply Prod.ext
    · change w (T+((2*i.val+0:ℕ):ZMod (2*m))) =
        w (pairRingSite (t+(i.val:ZMod m)) 0)
      rw [pairRingSite_shift]
      rfl
    · change w (T+((2*i.val+1:ℕ):ZMod (2*m))) =
        w (pairRingSite (t+(i.val:ZMod m)) 1)
      rw [pairRingSite_shift]
      rfl
  rw [hu]
  have hstart : T+((2*k:ℕ):ZMod (2*m)) = pairRingSite (t+(k:ZMod m)) 0 := by
    rw [pairRingSite_shift]
    rfl
  rw [hstart,ringMatProd_paired]
  have hclean : (fun i : Fin n => physicalBlock z
      (blockRingWord m w (t+(k:ZMod m)+(i.val:ZMod m)))) =
      (fun i : Fin n => physicalBlock z (blockRingWord m w (t+((k+i.val:ℕ):ZMod m)))) := by
    funext i
    simp [Nat.cast_add,add_assoc]
  rw [hclean] <;> rfl

theorem translateAction_annihilator_iff {m k n r : ℕ} [NeZero m] [NeZero (2*m)]
    (hL : m=k+n) (hk : 0 < k) (hr : r+1 ≤ 2*k)
    (h : SpinOperator r) (z : ℂ) :
    (translateSum (2*m) h).mulVec (rationalKet (2*m) z) = 0 ↔
    ∀ w : ZMod m → BlockAlphabet, ∑ t : ZMod m,
      physicalDefectTrace n (physicalBlock z) (pairedDefect hk h z) t w = 0 := by
  constructor
  · intro h' w
    obtain ⟨v,rfl⟩ := (blockRingWord m).surjective w
    rw [← translateAction_paired hL hk hr,h']
    rfl
  · intro h'
    funext w
    obtain ⟨v,rfl⟩ := (ringWordEquiv (2*m)).surjective w
    rw [translateAction_paired hL hk hr]
    exact h' (blockRingWord m v)

/-- The global annihilator condition is exactly independent of the
even length once the blocked chain has sufficient clean complement. -/
theorem globalAnnihilator_stable {m n r : ℕ}
    [NeZero m] [NeZero n] [NeZero (2*m)] [NeZero (2*n)]
    (hm : 2*(r+2) ≤ m) (hn : 2*(r+2) ≤ n)
    (h : SpinOperator r) (z : ℂ) :
    (translateSum (2*m) h).mulVec (rationalKet (2*m) z) = 0 ↔
    (translateSum (2*n) h).mulVec (rationalKet (2*n) z) = 0 := by
  let k := r+1
  have hk : 0 < k := by omega
  have hr : r+1 ≤ 2*k := by omega
  let q := m-(k+1)
  let q' := n-(k+1)
  have hL : m=k+1+q := by omega
  have hM : n=k+1+q' := by omega
  have h1 : m=k+(q+1) := by omega
  have h2 : n=k+(q'+1) := by omega
  rw [translateAction_annihilator_iff h1 hk hr,translateAction_annihilator_iff h2 hk hr]
  exact akltBlock_defect_kernel_stable hL hM (by omega) (by omega)
    z (pairedDefect hk h z)

/-- The common-scalar density space stabilizes by shifting away the
energy per site and applying the annihilator criterion. -/
theorem scalarDensity_stable {m n r : ℕ}
    [NeZero m] [NeZero n] [NeZero (2*m)] [NeZero (2*n)]
    (hm : 2*(r+2) ≤ m) (hn : 2*(r+2) ≤ n) :
    (scalarSpace (2*m) r).comap (sumDensityLinear (2*m) r) =
    (scalarSpace (2*n) r).comap (sumDensityLinear (2*n) r) := by
  ext h
  rw [scalarSpace_preimage_iff,scalarSpace_preimage_iff,
    commonScalar_iff_shift_annihilator (by omega),commonScalar_iff_shift_annihilator (by omega)]
  refine exists_congr (fun e => ?_)
  have hann (L : ℕ) (H : SpinOperator L) :
      (∀ j : ℕ, H.mulVec (towerKet L j) = 0) ↔
      ∀ z : ℂ, H.mulVec (rationalKet L z) = 0 := by
    simpa only [zero_smul,← rationalKet_eq_coherentKet] using
      (coherentKet_scalar_iff H (0:ℂ)).symm
  rw [hann,hann]
  exact forall_congr' (fun z => globalAnnihilator_stable hm hn
    ((h:SpinOperator r)-e • 1) z)

end PC003074

#print axioms PC003074.pairRingSite_shift
#print axioms PC003074.ringMatProd_paired
#print axioms PC003074.translateAction_paired
#print axioms PC003074.globalAnnihilator_stable
#print axioms PC003074.scalarDensity_stable

end

end


/- Development module: FinalAssembly -/
section

open scoped BigOperators Matrix
open PhysicsCommons.PC003074

noncomputable section

namespace PC003074

/-- Assemble the registered quotient-basis conclusion from the three
remaining physical stabilization statements. The hypotheses are
explicitly retained here; this is not the registered challenge theorem. -/
theorem registeredConclusion_of_stableDensitySpaces
    (range : ℕ) (residue : Fin 2) (N : ℕ)
    (hN : max range 4 ≤ N)
    (W P K : Submodule ℝ (HermitianDensity range))
    (hW : ∀ L, N ≤ L → L % 4 = 2 * residue.val →
      W = (scalarSpace L range).comap (sumDensityLinear L range))
    (hP : ∀ L, N ≤ L → L % 4 = 2 * residue.val →
      P = locallyScalarDensities L range)
    (hK : ∀ L, N ≤ L → L % 4 = 2 * residue.val →
      K = LinearMap.ker (sumDensityLinear L range)) :
    ∃ (cutoff dimension : ℕ) (representatives : Fin dimension → SpinOperator range),
      max range 4 ≤ cutoff ∧
      (∀ i, (representatives i).IsHermitian) ∧
      ∀ (length : ℕ), cutoff ≤ length → length % 4 = 2 * residue.val →
        (∀ i, actsByCommonScalar (translateSum length (representatives i))) ∧
        (∀ hamiltonian : SpinOperator length, inScalarSpace range hamiltonian →
          ∃! coefficients : Fin dimension → ℝ,
            inTypeI range
              (hamiltonian -
                ∑ i, coefficients i • translateSum length (representatives i))) := by
  classical
  have hI : ∀ L, N ≤ L → L % 4 = 2 * residue.val →
      P ⊔ K = (typeISpace L range).comap (sumDensityLinear L range) := by
    intro L hL hres
    rw [hP L hL hres, hK L hL hres, typeI_preimage]
  obtain ⟨d, b, hb, hBasis⟩ :=
    basis_of_stable_preimages
      (fun L => sumDensityLinear L range)
      (fun L => scalarSpace L range) (fun L => typeISpace L range)
      W (P ⊔ K) (fun L => L % 4 = 2 * residue.val) N hW hI
      (fun L _ _ => scalarSpace_range L range)
  refine ⟨N, d, fun i => (b i : SpinOperator range), hN,
    fun i => (b i).property, ?_⟩
  intro L hL hres
  obtain ⟨hscalar, hcoords⟩ := hBasis L hL hres
  constructor
  · intro i
    have hi := (scalarSpace_iff L range _).1 (hscalar i)
    simpa using hi.1
  · intro H hH
    have hH' := (scalarSpace_iff L range H).2 hH
    simpa only [typeISpace_iff, sumDensityLinear_apply] using hcoords H hH'

end PC003074

#print axioms PC003074.registeredConclusion_of_stableDensitySpaces

/-- Registered challenge theorem. The exact blocked-product proof
establishes stabilization simultaneously on both even residue classes. -/
theorem pc003074_periodicAkltQuotientBasisStabilizes
    (range : ℕ) (positiveRange : 0 < range) (residue : Fin 2) :
    ∃ (cutoff dimension : ℕ) (representatives : Fin dimension → SpinOperator range),
      max range 4 ≤ cutoff ∧
      (∀ i, (representatives i).IsHermitian) ∧
      ∀ (length : ℕ), cutoff ≤ length → length % 4 = 2 * residue.val →
        (∀ i, actsByCommonScalar (translateSum length (representatives i))) ∧
        (∀ hamiltonian : SpinOperator length, inScalarSpace range hamiltonian →
          ∃! coefficients : Fin dimension → ℝ,
            inTypeI range
              (hamiltonian -
                ∑ i, coefficients i • translateSum length (representatives i))) := by
  classical
  let m := 2*(range+2)
  let N := 2*m
  have hm : 0 < m := by omega
  have hN : max range 4 ≤ N := by dsimp [N,m]; omega
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero (2*m) := ⟨by omega⟩
  have even_length (L : ℕ) (hL : N ≤ L)
      (hres : L % 4 = 2*residue.val) :
      ∃ n : ℕ, L = 2*n ∧ m ≤ n := by
    refine ⟨L/2, ?_, ?_⟩ <;> omega
  apply PC003074.registeredConclusion_of_stableDensitySpaces range residue N hN
    ((scalarSpace (2*m) range).comap (sumDensityLinear (2*m) range))
    (locallyScalarDensities (2*m) range)
    (LinearMap.ker (sumDensityLinear (2*m) range))
  · intro L hL hres
    obtain ⟨n,rfl,hn⟩ := even_length L hL hres
    letI : NeZero n := ⟨by omega⟩
    letI : NeZero (2*n) := ⟨by omega⟩
    exact PC003074.scalarDensity_stable (by dsimp [m]; omega) (by dsimp [m] at hn; omega)
  · intro L hL hres
    obtain ⟨n,rfl,hn⟩ := even_length L hL hres
    letI : NeZero (2*n) := ⟨by omega⟩
    exact PC003074.locallyScalarDensities_stable (by dsimp [m]; omega) (by dsimp [m] at hn; omega)
  · intro L hL hres
    obtain ⟨n,rfl,hn⟩ := even_length L hL hres
    letI : NeZero (2*n) := ⟨by omega⟩
    exact PC003074.densityKernel_stable (by dsimp [m]; omega) (by dsimp [m] at hn; omega)

#print axioms pc003074_periodicAkltQuotientBasisStabilizes

end

end
