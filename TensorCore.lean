import Mathlib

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
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftTransfer, aPlus, aZero, aMinus, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two] <;> ring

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
    push_cast <;> linear_combination -2 * h

theorem metricMinus_eigen (z : ℝ) :
    leftTransfer z (metricMinus z) =
      ((1 - 2 * Real.sqrt (1+z^2) : ℝ) : ℂ) • metricMinus z := by
  have hz : 0 ≤ 1 + z^2 := by positivity
  have h : ((Real.sqrt (1+z^2) : ℝ) : ℂ)^2 = 1 + (z : ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt hz
  rw [leftTransfer_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricMinus] <;>
    push_cast <;> linear_combination 2 * h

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
