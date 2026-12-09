import WindowCore
import OperatorCore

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
