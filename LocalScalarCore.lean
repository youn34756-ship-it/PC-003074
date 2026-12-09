import RingMPSCore
import PairingCore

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
