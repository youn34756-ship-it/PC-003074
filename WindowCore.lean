import QuotientCore
import TensorCore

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
  apply hz.trans
  convert ringPattern_sum_kernel base hr c using 1 <;> congr 1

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
