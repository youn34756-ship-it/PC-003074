import GlobalScalarCore
import QuotientCore
import OperatorCore

open scoped BigOperators Matrix
open PhysicsCommons.PC003074

noncomputable section

namespace PC003074

/-- Assemble the registered quotient-basis conclusion from the three
remaining physical stabilization statements. The hypotheses are
explicitly retained here; this is not the registered challenge theorem. -/
theorem registeredConclusion_of_stableDensitySpaces
    (range : ℕ) (residue : Fin 2) (N : ℕ)
    (hN : max range 4 ≤ N)
    (W P K : Submodule ℝ (HermitianDensity range))
    (hW : ∀ L, N ≤ L → L % 4 = 2 * residue.val →
      W = (scalarSpace L range).comap (sumDensityLinear L range))
    (hP : ∀ L, N ≤ L → L % 4 = 2 * residue.val →
      P = locallyScalarDensities L range)
    (hK : ∀ L, N ≤ L → L % 4 = 2 * residue.val →
      K = LinearMap.ker (sumDensityLinear L range)) :
    ∃ (cutoff dimension : ℕ) (representatives : Fin dimension → SpinOperator range),
      max range 4 ≤ cutoff ∧
      (∀ i, (representatives i).IsHermitian) ∧
      ∀ (length : ℕ), cutoff ≤ length → length % 4 = 2 * residue.val →
        (∀ i, actsByCommonScalar (translateSum length (representatives i))) ∧
        (∀ hamiltonian : SpinOperator length, inScalarSpace range hamiltonian →
          ∃! coefficients : Fin dimension → ℝ,
            inTypeI range
              (hamiltonian -
                ∑ i, coefficients i • translateSum length (representatives i))) := by
  classical
  have hI : ∀ L, N ≤ L → L % 4 = 2 * residue.val →
      P ⊔ K = (typeISpace L range).comap (sumDensityLinear L range) := by
    intro L hL hres
    rw [hP L hL hres, hK L hL hres, typeI_preimage]
  obtain ⟨d, b, hb, hBasis⟩ :=
    basis_of_stable_preimages
      (fun L => sumDensityLinear L range)
      (fun L => scalarSpace L range) (fun L => typeISpace L range)
      W (P ⊔ K) (fun L => L % 4 = 2 * residue.val) N hW hI
      (fun L _ _ => scalarSpace_range L range)
  refine ⟨N, d, fun i => (b i : SpinOperator range), hN,
    fun i => (b i).property, ?_⟩
  intro L hL hres
  obtain ⟨hscalar, hcoords⟩ := hBasis L hL hres
  constructor
  · intro i
    have hi := (scalarSpace_iff L range _).1 (hscalar i)
    simpa using hi.1
  · intro H hH
    have hH' := (scalarSpace_iff L range H).2 hH
    simpa only [typeISpace_iff, sumDensityLinear_apply] using hcoords H hH'

end PC003074

#print axioms PC003074.registeredConclusion_of_stableDensitySpaces

/-- Registered challenge theorem. The exact blocked-product proof
establishes stabilization simultaneously on both even residue classes. -/
theorem pc003074_periodicAkltQuotientBasisStabilizes
    (range : ℕ) (positiveRange : 0 < range) (residue : Fin 2) :
    ∃ (cutoff dimension : ℕ) (representatives : Fin dimension → SpinOperator range),
      max range 4 ≤ cutoff ∧
      (∀ i, (representatives i).IsHermitian) ∧
      ∀ (length : ℕ), cutoff ≤ length → length % 4 = 2 * residue.val →
        (∀ i, actsByCommonScalar (translateSum length (representatives i))) ∧
        (∀ hamiltonian : SpinOperator length, inScalarSpace range hamiltonian →
          ∃! coefficients : Fin dimension → ℝ,
            inTypeI range
              (hamiltonian -
                ∑ i, coefficients i • translateSum length (representatives i))) := by
  classical
  let m := 2*(range+2)
  let N := 2*m
  have hm : 0 < m := by omega
  have hN : max range 4 ≤ N := by dsimp [N,m]; omega
  letI : NeZero m := ⟨by omega⟩
  letI : NeZero (2*m) := ⟨by omega⟩
  have even_length (L : ℕ) (hL : N ≤ L)
      (hres : L % 4 = 2*residue.val) :
      ∃ n : ℕ, L = 2*n ∧ m ≤ n := by
    refine ⟨L/2, ?_, ?_⟩ <;> omega
  apply PC003074.registeredConclusion_of_stableDensitySpaces range residue N hN
    ((scalarSpace (2*m) range).comap (sumDensityLinear (2*m) range))
    (locallyScalarDensities (2*m) range)
    (LinearMap.ker (sumDensityLinear (2*m) range))
  · intro L hL hres
    obtain ⟨n,rfl,hn⟩ := even_length L hL hres
    letI : NeZero n := ⟨by omega⟩
    letI : NeZero (2*n) := ⟨by omega⟩
    exact PC003074.scalarDensity_stable (by dsimp [m]; omega) (by dsimp [m] at hn; omega)
  · intro L hL hres
    obtain ⟨n,rfl,hn⟩ := even_length L hL hres
    letI : NeZero (2*n) := ⟨by omega⟩
    exact PC003074.locallyScalarDensities_stable (by dsimp [m]; omega) (by dsimp [m] at hn; omega)
  · intro L hL hres
    obtain ⟨n,rfl,hn⟩ := even_length L hL hres
    letI : NeZero (2*n) := ⟨by omega⟩
    exact PC003074.densityKernel_stable (by dsimp [m]; omega) (by dsimp [m] at hn; omega)

#print axioms pc003074_periodicAkltQuotientBasisStabilizes
