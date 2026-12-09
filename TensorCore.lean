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
