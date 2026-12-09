import BondCore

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
