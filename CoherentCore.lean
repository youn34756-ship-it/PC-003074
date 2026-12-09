import TensorCore
import OperatorCore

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
