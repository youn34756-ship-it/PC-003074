import LocalScalarCore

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
