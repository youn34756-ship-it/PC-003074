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
