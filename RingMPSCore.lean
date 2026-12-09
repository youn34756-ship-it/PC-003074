import CoherentCore
import OperatorStability
import PhysicalDefectCore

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
