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
  have htwo : (starRingEnd ℂ) 2 = 2 := by
    calc
      (starRingEnd ℂ) 2 = (starRingEnd ℂ) (1+1) := by norm_num
      _ = 2 := by rw [map_add, map_one]; norm_num
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [leftTransfer, aPlus, aZero, aMinus, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Fin.sum_univ_two, htwo] <;> ring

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
    push_cast <;> ring_nf <;> rw [h] <;> ring

theorem metricMinus_eigen (z : ℝ) :
    leftTransfer z (metricMinus z) =
      ((1 - 2 * Real.sqrt (1+z^2) : ℝ) : ℂ) • metricMinus z := by
  have hz : 0 ≤ 1 + z^2 := by positivity
  have h : ((Real.sqrt (1+z^2) : ℝ) : ℂ)^2 = 1 + (z : ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt hz
  rw [leftTransfer_entries]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [metricMinus] <;>
    push_cast <;> ring_nf <;> rw [h] <;> ring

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


namespace PC003074

/-- The four matrix units reached by an invertible change of the blocked
physical alphabet. The remaining five physical labels can be assigned zero. -/
def matrixUnitTensor (a : Fin 2 × Fin 2) : VirtualMat :=
  fun i j => if i = a.1 ∧ j = a.2 then 1 else 0

/-- The exact blocked transfer has rank one after the physical basis change.
This replaces the asymptotic spectral argument by an algebraic identity. -/
theorem matrixUnitTransfer (X : VirtualMat) :
    (∑ a : Fin 2 × Fin 2,
      (matrixUnitTensor a).conjTranspose * X * matrixUnitTensor a) =
      X.trace • (1 : VirtualMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [matrixUnitTensor, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Matrix.trace, Matrix.one_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;> ring

def exactTransfer (X : VirtualMat) : VirtualMat :=
  (1/2 : ℂ) • (∑ a : Fin 2 × Fin 2,
      (matrixUnitTensor a).conjTranspose * X * matrixUnitTensor a)

theorem exactTransfer_formula (X : VirtualMat) :
    exactTransfer X = (X.trace / 2) • (1 : VirtualMat) := by
  rw [exactTransfer, matrixUnitTransfer, smul_smul]
  congr 1
  ring

theorem exactTransfer_idempotent (X : VirtualMat) :
    exactTransfer (exactTransfer X) = exactTransfer X := by
  rw [exactTransfer_formula, exactTransfer_formula]
  simp [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin]

/-- Iterated endomorphisms, with no topology or spectral assumptions. -/
def iterLinear {U : Type*} [AddCommGroup U] [Module ℂ U]
    (K : U →ₗ[ℂ] U) (f : U) : ℕ → U
  | 0 => f
  | n+1 => K (iterLinear K f n)

def gaugeSum {U : Type*} [AddCommGroup U] [Module ℂ U]
    (K : U →ₗ[ℂ] U) (f : U) : ℕ → U
  | 0 => 0
  | n+1 => f + K (gaugeSum K f n)

theorem gaugeSum_telescope {U : Type*} [AddCommGroup U] [Module ℂ U]
    (K : U →ₗ[ℂ] U) (f : U) (n : ℕ) :
    gaugeSum K f n - K (gaugeSum K f n) = f - iterLinear K f n := by
  induction n with
  | zero => simp [gaugeSum, iterLinear]
  | succ n ih =>
    simp only [gaugeSum, iterLinear]
    calc
      f + K (gaugeSum K f n) - K (f + K (gaugeSum K f n)) =
          f + K (gaugeSum K f n - K (gaugeSum K f n)) - K f := by
            rw [map_add, map_sub]
            abel
      _ = _ := by rw [ih, map_sub]; abel

/-- A finite left-gauge decomposition. If iterating the contraction reaches
the normal tensor, the telescope potential is an explicit finite sum. -/
theorem finiteGaugeDecomposition
    {D U : Type*} [AddCommGroup D] [Module ℂ D]
    [AddCommGroup U] [Module ℂ U]
    (F : D →ₗ[ℂ] U) (δ : U →ₗ[ℂ] D) (K : U →ₗ[ℂ] U)
    (ref : D) (m : U) (hFref : F ref = m)
    (hFδ : ∀ b, F (δ b) = K b - b)
    (x : D) (n : ℕ) (hiter : ∃ a : ℂ, iterLinear K (F x) n = a • m) :
    ∃ (a : ℂ) (b : U) (c : D),
      x = a • ref + δ b + c ∧ F c = 0 := by
  obtain ⟨a, ha⟩ := hiter
  let b := -gaugeSum K (F x) n
  have hb : K b - b = F x - a • m := by
    dsimp [b]
    rw [map_neg]
    calc
      -K (gaugeSum K (F x) n) - -gaugeSum K (F x) n =
          gaugeSum K (F x) n - K (gaugeSum K (F x) n) := by abel
      _ = _ := by rw [gaugeSum_telescope, ha]
  refine ⟨a, b, x - a • ref - δ b, ?_, ?_⟩
  · abel
  · rw [map_sub, map_sub, map_smul, hFref, hFδ, hb]
    abel

end PC003074

#print axioms PC003074.matrixUnitTransfer
#print axioms PC003074.exactTransfer_formula
#print axioms PC003074.exactTransfer_idempotent
#print axioms PC003074.gaugeSum_telescope
#print axioms PC003074.finiteGaugeDecomposition


namespace PC003074

/-- Explicit splitting of a linear map having a linear right inverse. -/
def splitSurjection {V W : Type*} [AddCommGroup V] [Module ℂ V]
    [AddCommGroup W] [Module ℂ W]
    (f : V →ₗ[ℂ] W) (s : W →ₗ[ℂ] V) (hs : ∀ y, f (s y) = y) :
    V ≃ₗ[ℂ] (LinearMap.ker f × W) where
  toFun x := (⟨x-s (f x), by simp [LinearMap.mem_ker, hs]⟩, f x)
  invFun p := (p.1 : V) + s p.2
  left_inv x := by
    change x-s (f x)+s (f x) = x
    abel
  right_inv p := by
    rcases p with ⟨u,y⟩
    have hu : f (u : V) = 0 := u.property
    apply Prod.ext
    · apply Subtype.ext
      change (u : V) + s y - s (f ((u : V)+s y)) = (u : V)
      rw [map_add, hu, hs, zero_add]
      abel
    · change f ((u : V)+s y) = y
      rw [map_add, hu, hs, zero_add]
  map_add' x y := by
    apply Prod.ext
    · apply Subtype.ext
      change (x+y)-s (f (x+y)) = x-s (f x)+(y-s (f y))
      rw [map_add, map_add]
      abel
    · exact map_add f x y
  map_smul' a x := by
    apply Prod.ext
    · apply Subtype.ext
      change a • x-s (f (a • x)) = a • (x-s (f x))
      rw [map_smul, map_smul, smul_sub]
    · exact map_smul f a x

/-- Surjective maps with the same finite-dimensional domain and codomain
differ by a linear change of coordinates in the domain. -/
theorem surjectiveMapsEquivalent
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
    (f g : V →ₗ[ℂ] W) (hf : Function.Surjective f) (hg : Function.Surjective g) :
    ∃ e : V ≃ₗ[ℂ] V, ∀ x, f (e x) = g x := by
  classical
  obtain ⟨sf, hsf⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hf)
  obtain ⟨sg, hsg⟩ := g.exists_rightInverse_of_surjective (LinearMap.range_eq_top.2 hg)
  have hf' (y : W) : f (sf y) = y := DFunLike.congr_fun hsf y
  have hg' (y : W) : g (sg y) = y := DFunLike.congr_fun hsg y
  have hdimf := LinearMap.finrank_range_add_finrank_ker f
  have hdimg := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 hf, finrank_top] at hdimf
  rw [LinearMap.range_eq_top.2 hg, finrank_top] at hdimg
  have heq : Module.finrank ℂ (LinearMap.ker g) =
      Module.finrank ℂ (LinearMap.ker f) := by omega
  let ek : LinearMap.ker g ≃ₗ[ℂ] LinearMap.ker f :=
    LinearEquiv.ofFinrankEq _ _ heq
  let e := (splitSurjection g sg hg').trans
    ((ek.prodCongr (LinearEquiv.refl ℂ W)).trans (splitSurjection f sf hf').symm)
  refine ⟨e, fun x => ?_⟩
  change f ((ek ⟨x-sg (g x), by simp [LinearMap.mem_ker, hg']⟩ : LinearMap.ker f) +
      sf (g x)) = g x
  rw [map_add]
  have hz : f (ek ⟨x-sg (g x), by simp [LinearMap.mem_ker, hg']⟩ : LinearMap.ker f) = 0 :=
    (ek ⟨x-sg (g x), by simp [LinearMap.mem_ker, hg']⟩).property
  rw [hz, hf', zero_add]

/-- Linear map associated to a finite tensor family. -/
def tensorFamilyMap {A W : Type*} [Fintype A] [AddCommGroup W] [Module ℂ W]
    (F : A → W) : (A → ℂ) →ₗ[ℂ] W where
  toFun c := ∑ a, c a • F a
  map_add' c d := by
    simp [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' k c := by
    simp [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum]

theorem tensorFamilyMap_single {A W : Type*} [Fintype A] [DecidableEq A]
    [AddCommGroup W] [Module ℂ W] (F : A → W) (a : A) :
    tensorFamilyMap F (Pi.single a 1) = F a := by
  change (∑ i, (Pi.single a 1 : A → ℂ) i • F i) = F a
  rw [Finset.sum_eq_single a]
  · simp
  · intro b _ hb
    simp [Pi.single_eq_of_ne hb]
  · simp

abbrev BlockAlphabet := Fin 3 × Fin 3

def physicalA (z : ℂ) (a : Fin 3) : VirtualMat :=
  ![aPlus z, aZero, aMinus] a

def physicalBlock (z : ℂ) (a : BlockAlphabet) : VirtualMat :=
  physicalA z a.1 * physicalA (-z) a.2

theorem physicalBlock_surjective (z : ℂ) :
    Function.Surjective (tensorFamilyMap (physicalBlock z)) := by
  intro X
  classical
  refine ⟨X 1 1 • Pi.single ((1,1) : BlockAlphabet) 1 +
    (z * (-X 0 1 / 2) - X 1 0) • Pi.single ((1,2) : BlockAlphabet) 1 +
    (-X 0 1 / 2) • Pi.single ((1,0) : BlockAlphabet) 1 +
    ((X 1 1 - X 0 0)/2) • Pi.single ((0,2) : BlockAlphabet) 1, ?_⟩
  simp only [map_add, map_smul, tensorFamilyMap_single, physicalBlock, physicalA,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
  exact (twoSiteReconstruction z X).symm

/-- Four active matrix-unit labels and five zero labels. -/
def canonicalBlock (a : BlockAlphabet) : VirtualMat :=
  fun i j => if a.1.val = i.val ∧ a.2.val = j.val then 1 else 0

theorem canonicalBlock_surjective :
    Function.Surjective (tensorFamilyMap canonicalBlock) := by
  intro X
  classical
  refine ⟨X 0 0 • Pi.single ((0,0) : BlockAlphabet) 1 +
    X 0 1 • Pi.single ((0,1) : BlockAlphabet) 1 +
    X 1 0 • Pi.single ((1,0) : BlockAlphabet) 1 +
    X 1 1 • Pi.single ((1,1) : BlockAlphabet) 1, ?_⟩
  simp only [map_add, map_smul, tensorFamilyMap_single]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [canonicalBlock]

/-- Every coherent AKLT blocked tensor admits the matrix-unit form by an
invertible local coordinate change, not just for generic parameters. -/
theorem physicalBlock_canonicalize (z : ℂ) :
    ∃ e : (BlockAlphabet → ℂ) ≃ₗ[ℂ] (BlockAlphabet → ℂ),
      ∀ a : BlockAlphabet,
        (∑ b, e (Pi.single a 1) b • physicalBlock z b) = canonicalBlock a := by
  obtain ⟨e, he⟩ := surjectiveMapsEquivalent
    (tensorFamilyMap (physicalBlock z)) (tensorFamilyMap canonicalBlock)
    (physicalBlock_surjective z) canonicalBlock_surjective
  refine ⟨e, fun a => ?_⟩
  have h := he (Pi.single a 1)
  rw [tensorFamilyMap_single] at h
  exact h

end PC003074

#print axioms PC003074.surjectiveMapsEquivalent
#print axioms PC003074.physicalBlock_surjective
#print axioms PC003074.canonicalBlock_surjective
#print axioms PC003074.physicalBlock_canonicalize


namespace PC003074

/-- The active virtual vector corresponding to a physical leg. -/
def leg (a : Fin 3) (i : Fin 2) : ℂ :=
  if a.val = i.val then 1 else 0

def outer (u v : Fin 2 → ℂ) : VirtualMat := fun i j => u i * v j

def bond (b a : Fin 3) : ℂ := ∑ i : Fin 2, leg b i * leg a i

theorem canonicalBlock_outer (a : BlockAlphabet) :
    canonicalBlock a = outer (leg a.1) (leg a.2) := by
  ext i j
  by_cases hi : a.1.val = i.val <;> by_cases hj : a.2.val = j.val <;>
    simp [canonicalBlock, outer, leg, hi, hj]

theorem outer_mul_scaled (u v x y : Fin 2 → ℂ) (c : ℂ) :
    outer u v * (c • outer x y) =
      (c * ∑ i : Fin 2, v i * x i) • outer u y := by
  ext i j
  simp [outer, Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- The internal clean bonds of a list of blocked sites. -/
def pathWeight (b : Fin 3) : List BlockAlphabet → ℂ
  | [] => 1
  | a :: rest => bond b a.1 * pathWeight a.2 rest

def lastLeg (b : Fin 3) : List BlockAlphabet → Fin 3
  | [] => b
  | a :: rest => lastLeg a.2 rest

/-- Product of a nonempty string of canonical blocks is an outer product
of its two boundary legs times the product of all internal bond factors. -/
theorem canonicalBlock_product (p : BlockAlphabet) (w : List BlockAlphabet) :
    ((p :: w).map canonicalBlock).prod =
      pathWeight p.2 w • outer (leg p.1) (leg (lastLeg p.2 w)) := by
  induction w generalizing p with
  | nil =>
    simp [pathWeight, lastLeg, canonicalBlock_outer]
  | cons a rest ih =>
    change canonicalBlock p * ((a::rest).map canonicalBlock).prod =
      (bond p.2 a.1 * pathWeight a.2 rest) •
        outer (leg p.1) (leg (lastLeg a.2 rest))
    rw [ih a, canonicalBlock_outer, outer_mul_scaled]
    simp [bond, mul_comm]

def boundaryAmplitude (D : VirtualMat) (b a : Fin 3) : ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2, leg b i * D i j * leg a j

theorem trace_defect_outer (D : VirtualMat) (a b : Fin 3) (c : ℂ) :
    (D * (c • outer (leg a) (leg b))).trace =
      c * boundaryAmplitude D b a := by
  simp [Matrix.trace, Matrix.mul_apply, outer, boundaryAmplitude, Fin.sum_univ_two]
  ring

/-- Exact local-defect amplitude, with all sites outside the defect
reduced to a product of clean bonds. -/
theorem canonical_defect_trace (D : VirtualMat)
    (p : BlockAlphabet) (w : List BlockAlphabet) :
    (D * ((p::w).map canonicalBlock).prod).trace =
      pathWeight p.2 w * boundaryAmplitude D (lastLeg p.2 w) p.1 := by
  rw [canonicalBlock_product, trace_defect_outer]

theorem boundaryAmplitude_one (b a : Fin 3) :
    boundaryAmplitude (1 : VirtualMat) b a = bond b a := by
  simp [boundaryAmplitude, bond, Fin.sum_univ_two, Matrix.one_apply]

end PC003074

#print axioms PC003074.canonicalBlock_outer
#print axioms PC003074.canonicalBlock_product
#print axioms PC003074.canonical_defect_trace
#print axioms PC003074.boundaryAmplitude_one


namespace PC003074

/-- A vector polynomial over the complex numbers vanishes identically
if and only if every coefficient vanishes. -/
theorem vectorPolynomial_zero_iff {I : Type*} (N : ℕ) (v : ℕ → I → ℂ) :
    (∀ z : ℂ, ∀ i : I, (∑ n ∈ Finset.range N, v n i * z^n) = 0) ↔
    ∀ n < N, ∀ i : I, v n i = 0 := by
  classical
  constructor
  · intro h n hn i
    let P : Polynomial ℂ := ∑ j ∈ Finset.range N, Polynomial.monomial j (v j i)
    have hP : P = 0 := by
      apply Polynomial.funext
      intro z
      simpa [P, Polynomial.eval_finsetSum, Polynomial.eval_monomial] using h z i
    have hc : P.coeff n = v n i := by
      simp only [P, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
      rw [Finset.sum_eq_single n]
      · simp
      · intro j _ hj
        simp [hj, Ne.symm hj]
      · intro hnot
        exact (hnot (Finset.mem_range.2 hn)).elim
    rw [← hc, hP, Polynomial.coeff_zero]
  · intro h z i
    apply Finset.sum_eq_zero
    intro n hn
    rw [h n (Finset.mem_range.1 hn) i, zero_mul]

abbrev Ket (L : ℕ) := (Fin L → Fin 3) → ℂ

/-- Site raising, directly in the computational basis. The only nonzero
transition is from spin -1 to spin +1. -/
def siteRaise {L : ℕ} (j : Fin L) : Module.End ℂ (Ket L) where
  toFun ψ w := if w j = 0 then ψ (Function.update w j 2) else 0
  map_add' ψ φ := by
    funext w
    by_cases h : w j = 0 <;> simp [h]
  map_smul' c ψ := by
    funext w
    by_cases h : w j = 0 <;> simp [h]

theorem siteRaise_square {L : ℕ} (j : Fin L) :
    (siteRaise j)^2 = 0 := by
  apply LinearMap.ext
  intro ψ
  funext w
  change siteRaise j (siteRaise j ψ) w = 0
  by_cases h : w j = 0 <;> simp [siteRaise, h]

theorem siteRaise_commute {L : ℕ} (j k : Fin L) :
    Commute (siteRaise j) (siteRaise k) := by
  by_cases h : j = k
  · subst k
    exact Commute.refl _
  show siteRaise j * siteRaise k = siteRaise k * siteRaise j
  apply LinearMap.ext
  intro ψ
  funext w
  change siteRaise j (siteRaise k ψ) w = siteRaise k (siteRaise j ψ) w
  by_cases hj : w j = 0 <;> by_cases hk : w k = 0 <;>
    simp [siteRaise, hj, hk, Function.update_of_ne h, Function.update_of_ne (Ne.symm h),
      Function.update_comm h]

/-- Finite-dimensional polynomial span of a nilpotent tower. -/
def coherentPolynomial {I : Type*}
    (Q : Module.End ℂ (I → ℂ)) (g : I → ℂ) (N : ℕ) (z : ℂ) : I → ℂ :=
  ∑ n ∈ Finset.range N, (z^n * (n.factorial : ℂ)⁻¹) • ((Q^n) g)

theorem tower_coherent_scalar_iff {I : Type*}
    (Q H : Module.End ℂ (I → ℂ)) (g : I → ℂ) (N : ℕ)
    (hN : Q^N = 0) (energy : ℂ) :
    (∀ z : ℂ, H (coherentPolynomial Q g N z) =
        energy • coherentPolynomial Q g N z) ↔
    ∀ n : ℕ, H ((Q^n) g) = energy • ((Q^n) g) := by
  classical
  let B : Module.End ℂ (I → ℂ) := H - energy • LinearMap.id
  let v : ℕ → I → ℂ := fun n => (n.factorial : ℂ)⁻¹ • B ((Q^n) g)
  have hEval (z : ℂ) (i : I) :
      B (coherentPolynomial Q g N z) i =
        ∑ n ∈ Finset.range N, v n i * z^n := by
    simp only [coherentPolynomial, map_sum, map_smul, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, v]
    apply Finset.sum_congr rfl
    intro n _
    ring
  have hB (x : I → ℂ) : H x = energy • x ↔ B x = 0 := by
    change H x = energy • x ↔ H x - energy • x = 0
    exact sub_eq_zero.symm
  constructor
  · intro h n
    have hzero : ∀ z : ℂ, ∀ i : I, (∑ k ∈ Finset.range N, v k i * z^k) = 0 := by
      intro z i
      rw [← hEval]
      rw [(hB _).1 (h z)]
      rfl
    by_cases hn : n < N
    · apply (hB _).2
      funext i
      have hz := (vectorPolynomial_zero_iff N v).1 hzero n hn i
      change (n.factorial : ℂ)⁻¹ * B ((Q^n) g) i = 0 at hz
      have hnz : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
      exact (mul_eq_zero.mp hz).resolve_left (inv_ne_zero hnz)
    · have hpow : Q^n = 0 := pow_eq_zero_of_le (by omega) hN
      simp [hpow]
  · intro h z
    apply (hB _).2
    funext i
    rw [hEval]
    apply Finset.sum_eq_zero
    intro n _
    simp [v, (hB _).1 (h n)]

end PC003074

#print axioms PC003074.vectorPolynomial_zero_iff
#print axioms PC003074.siteRaise_square
#print axioms PC003074.siteRaise_commute
#print axioms PC003074.tower_coherent_scalar_iff


namespace PC003074

/-- Product of the same coordinate map at every site. -/
def tensorLift {I A : Type*} [Fintype I] (K : Matrix A A ℂ) :
    Matrix (I → A) (I → A) ℂ :=
  fun w v => ∏ i : I, K (w i) (v i)

theorem tensorLift_mul {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (K J : Matrix A A ℂ) :
    tensorLift (I := I) K * tensorLift (I := I) J = tensorLift (I := I) (K*J) := by
  classical
  ext w v
  simp only [Matrix.mul_apply, tensorLift]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]

theorem tensorLift_one {I A : Type*} [Fintype I] [DecidableEq A] :
    tensorLift (I := I) (1 : Matrix A A ℂ) = 1 := by
  classical
  ext w v
  by_cases h : w = v
  · subst v
    simp [tensorLift, Matrix.one_apply]
  · have he : ∃ i, w i ≠ v i := by
      by_contra hn
      push_neg at hn
      exact h (funext hn)
    obtain ⟨i, hi⟩ := he
    have hz : (∏ j : I, (1 : Matrix A A ℂ) (w j) (v j)) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [Matrix.one_apply, hi]
    simpa [tensorLift, Matrix.one_apply, h] using hz

theorem tensorLift_preserves_zero {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    [DecidableEq A] (K J : Matrix A A ℂ) (h : J*K = 1)
    (ψ : (I → A) → ℂ) :
    (tensorLift (I := I) K).mulVec ψ = 0 ↔ ψ = 0 := by
  classical
  have hj : tensorLift (I := I) J * tensorLift (I := I) K = 1 := by
    rw [tensorLift_mul, h, tensorLift_one]
  constructor
  · intro hψ
    have h' := congrArg (fun v => (tensorLift (I := I) J).mulVec v) hψ
    simpa [Matrix.mulVec_mulVec, hj] using h'
  · intro hψ
    simp [hψ]

/-- A single bond vector has just two equal nonzero coordinates. One
elementary row operation sends it to the distinguished product basis state. -/
def bondNormalize : (BlockAlphabet → ℂ) ≃ₗ[ℂ] (BlockAlphabet → ℂ) where
  toFun v p := if p = (1,1) then v p - v (0,0) else v p
  invFun v p := if p = (1,1) then v p + v (0,0) else v p
  left_inv v := by
    funext p
    by_cases hp : p = (1,1) <;> simp [hp]
  right_inv v := by
    funext p
    by_cases hp : p = (1,1) <;> simp [hp]
  map_add' x y := by
    funext p
    by_cases hp : p = (1,1) <;> simp [hp] <;> ring
  map_smul' c x := by
    funext p
    by_cases hp : p = (1,1) <;> simp [hp, mul_sub]

theorem bondNormalize_reference :
    bondNormalize (fun p : BlockAlphabet => bond p.1 p.2) =
      (Pi.single ((0,0) : BlockAlphabet) 1 : BlockAlphabet → ℂ) := by
  funext p
  rcases p with ⟨a,b⟩
  fin_cases a <;> fin_cases b <;>
    simp [bondNormalize, bond, leg, Fin.sum_univ_two, Pi.single_apply]

end PC003074

#print axioms PC003074.tensorLift_mul
#print axioms PC003074.tensorLift_one
#print axioms PC003074.tensorLift_preserves_zero
#print axioms PC003074.bondNormalize_reference


namespace PC003074

/-- Coordinate changes on a product vector factor into single-site actions. -/
theorem tensorLift_product_action {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (K : Matrix A A ℂ) (v : I → A → ℂ) (w : I → A) :
    (tensorLift (I := I) K).mulVec (fun x => ∏ i : I, v i (x i)) w =
      ∏ i : I, (K.mulVec (v i)) (w i) := by
  classical
  simp only [Matrix.mulVec, dotProduct, tensorLift]
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]

/-- A product of one-hot vectors is the one-hot vector of the full word. -/
theorem wordDelta_factor {I A : Type*} [Fintype I] [DecidableEq A]
    (w v : I → A) :
    (∏ i : I, if w i = v i then (1 : ℂ) else 0) =
      if w = v then 1 else 0 := by
  classical
  by_cases h : w = v
  · subst v
    simp
  · have hex : ∃ i, w i ≠ v i := by
      by_contra hh
      push_neg at hh
      exact h (funext hh)
    obtain ⟨i,hi⟩ := hex
    have hz : (∏ j : I, if w j = v j then (1 : ℂ) else 0) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ i)
      simp [hi]
    simp [h,hz]

/-- Invertible single-site coordinates send every product of inverse
basis vectors to the associated full-word basis vector. -/
theorem tensorLift_inverse_columns {I A : Type*} [Fintype I] [DecidableEq I]
    [Fintype A] [DecidableEq A] (K J : Matrix A A ℂ) (h : K*J = 1)
    (v w : I → A) :
    (tensorLift (I := I) K).mulVec (fun x => ∏ i : I, J (x i) (v i)) w =
      if w = v then 1 else 0 := by
  calc
    _ = ∏ i : I, (K.mulVec (fun a => J a (v i))) (w i) :=
      tensorLift_product_action K (fun i a => J a (v i)) w
    _ = _ := ?_
  have he (i : I) : K.mulVec (fun a => J a (v i)) (w i) =
      if w i = v i then 1 else 0 := by
    change (K*J) (w i) (v i) = _
    rw [h, Matrix.one_apply]
  simp only [he]
  exact wordDelta_factor w v

end PC003074

#print axioms PC003074.tensorLift_product_action
#print axioms PC003074.wordDelta_factor
#print axioms PC003074.tensorLift_inverse_columns


namespace PC003074

/-- Expansion of an ordered product of locally transformed matrices.
This uses genuine multilinearity and does not commute the virtual matrices. -/
theorem weightedMatrixProduct {S : Type*} [Fintype S] (n : ℕ)
    (A : Fin n → S → VirtualMat) (c : Fin n → S → ℂ) :
    (∑ w : Fin n → S, (∏ i : Fin n, c i (w i)) •
      (List.ofFn (fun i : Fin n => A i (w i))).prod) =
    (List.ofFn (fun i : Fin n => ∑ a : S, c i a • A i a)).prod := by
  classical
  let F := MultilinearMap.mkPiAlgebraFin ℂ n VirtualMat
  change (∑ w : Fin n → S, (∏ i : Fin n, c i (w i)) •
    F (fun i => A i (w i))) = F (fun i => ∑ a : S, c i a • A i a)
  rw [F.map_sum]
  apply Finset.sum_congr rfl
  intro w _
  exact (F.map_smul_univ (fun i => c i (w i)) (fun i => A i (w i))).symm

theorem alternatingProduct_append {S M : Type*} [Monoid M]
    (A : Bool → S → M) (p : Bool) (u v : List S) :
    alternatingProduct A p (u++v) =
      alternatingProduct A p u * alternatingProduct A (advanceParity p u) v := by
  induction u generalizing p with
  | nil => simp [alternatingProduct, advanceParity]
  | cons a u ih => simp [alternatingProduct, advanceParity, ih, mul_assoc]

theorem aZero_square : aZero * aZero = (1 : VirtualMat) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [aZero, Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]

theorem tracePairing_nondegenerate (D : VirtualMat)
    (h : ∀ X : VirtualMat, (D * X).trace = 0) : D = 0 := by
  ext i j
  have hz := h (matrixUnitTensor (j,i))
  fin_cases i <;> fin_cases j <;>
    simpa [matrixUnitTensor, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two] using hz

/-- The two-site trace tests separate every virtual defect matrix. -/
theorem twoSite_trace_separating (z : ℂ) (D : VirtualMat)
    (h : ∀ a : BlockAlphabet, (D * physicalBlock z a).trace = 0) :
    D = 0 := by
  apply tracePairing_nondegenerate D
  intro X
  obtain ⟨c,hc⟩ := physicalBlock_surjective z X
  rw [← hc]
  change (D * ∑ a : BlockAlphabet, c a • physicalBlock z a).trace = 0
  rw [Finset.mul_sum, Matrix.trace_sum]
  simp [Matrix.mul_smul, Matrix.trace_smul, h]

def staggeredTensor (z : ℂ) (p : Bool) (a : Fin 3) : VirtualMat :=
  physicalA (if p then -z else z) a

theorem zeroWord_product (z : ℂ) (p : Bool) (n : ℕ) :
    alternatingProduct (staggeredTensor z) p (List.replicate n (1 : Fin 3)) =
      aZero^n := by
  induction n generalizing p with
  | zero => simp [alternatingProduct]
  | succ n ih =>
    simp [List.replicate_succ, alternatingProduct, staggeredTensor, physicalA,
      ih, pow_succ']

theorem aZero_pow_involution (n : ℕ) : aZero^n * aZero^n = 1 := by
  rw [← pow_add]
  have he : n+n = 2*n := by omega
  rw [he, pow_mul, pow_two, aZero_square, one_pow]

/-- Every complement of at least two sites separates all virtual matrix
coefficients, for every coherent parameter and both starting parities. -/
theorem longComplement_trace_separating (z : ℂ) (p : Bool) (n : ℕ)
    (D : VirtualMat)
    (h : ∀ w : List (Fin 3), w.length = n+2 →
      (D * alternatingProduct (staggeredTensor z) p w).trace = 0) :
    D = 0 := by
  let Z := aZero^n
  have hz : Z*Z = 1 := aZero_pow_involution n
  have ht : ∀ a : BlockAlphabet,
      (Z*D * physicalBlock (if p then -z else z) a).trace = 0 := by
    intro a
    have hh := h (a.1 :: a.2 :: List.replicate n (1 : Fin 3)) (by simp; omega)
    have he : alternatingProduct (staggeredTensor z) p
        (a.1 :: a.2 :: List.replicate n (1 : Fin 3)) =
        physicalBlock (if p then -z else z) a * Z := by
      cases p <;>
        simp [alternatingProduct, staggeredTensor, physicalBlock, zeroWord_product, Z, mul_assoc]
    rw [he, ← mul_assoc, Matrix.trace_mul_comm Z (D * physicalBlock (if p then -z else z) a)] at hh
    simpa [mul_assoc] using hh
  have hzero := twoSite_trace_separating (if p then -z else z) (Z*D) ht
  calc
    D = Z * (Z*D) := by rw [← mul_assoc, hz, one_mul]
    _ = 0 := by rw [hzero,mul_zero]

end PC003074

#print axioms PC003074.weightedMatrixProduct
#print axioms PC003074.alternatingProduct_append
#print axioms PC003074.twoSite_trace_separating
#print axioms PC003074.longComplement_trace_separating
