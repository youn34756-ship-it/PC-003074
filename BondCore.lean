import WindowCore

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
