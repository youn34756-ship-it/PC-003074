import OperatorCore
import TensorCore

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
