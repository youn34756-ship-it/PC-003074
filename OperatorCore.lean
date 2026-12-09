import Mathlib

open scoped BigOperators Matrix

namespace PhysicsCommons.PC003074

noncomputable section

-- The public mathematical definitions used by the registered theorem.
abbrev Word (length : ℕ) := Fin length → Fin 3
abbrev SpinOperator (length : ℕ) := Matrix (Word length) (Word length) ℂ

def blockSite {length range : ℕ} (start : Fin length) (offset : Fin range) :
    Fin length :=
  ⟨(start.val + offset.val) % length, Nat.mod_lt _ (Nat.zero_lt_of_lt start.isLt)⟩

def embed {length range : ℕ} (density : SpinOperator range) (start : Fin length) :
    SpinOperator length := by
  classical
  exact fun row column =>
    if ∀ site : Fin length, (∀ offset : Fin range, blockSite start offset ≠ site) →
        row site = column site then
      density (fun offset => row (blockSite start offset))
        (fun offset => column (blockSite start offset))
    else 0

def translateSum (length : ℕ) {range : ℕ} (density : SpinOperator range) :
    SpinOperator length :=
  ∑ start : Fin length, embed density start

def akltTensor (spin : Fin 3) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![!![0, ↑(Real.sqrt 2); 0, 0], !![-1, 0; 0, 1], !![0, 0; -↑(Real.sqrt 2), 0]] spin

def groundKet (length : ℕ) (word : Word length) : ℂ :=
  (List.ofFn (fun site : Fin length => akltTensor (word site))).prod.trace

def raiseOne : SpinOperator 1 :=
  fun row column => if row 0 = 0 ∧ column 0 = 2 then 1 else 0

def staggeredRaise (length : ℕ) : SpinOperator length :=
  ∑ site : Fin length, ((-1 : ℂ) ^ site.val) • embed raiseOne site

def towerKet (length n : ℕ) : Word length → ℂ :=
  ((staggeredRaise length) ^ n).mulVec (groundKet length)

def actsByCommonScalar {length : ℕ} (hamiltonian : SpinOperator length) : Prop :=
  ∃ energy : ℝ, ∀ n : ℕ,
    hamiltonian.mulVec (towerKet length n) = (energy : ℂ) • towerKet length n

def inScalarSpace (range : ℕ) {length : ℕ} (hamiltonian : SpinOperator length) : Prop :=
  actsByCommonScalar hamiltonian ∧
    ∃ density : SpinOperator range, density.IsHermitian ∧
      translateSum length density = hamiltonian

def inTypeI (range : ℕ) {length : ℕ} (hamiltonian : SpinOperator length) : Prop :=
  ∃ density : SpinOperator range, density.IsHermitian ∧
    translateSum length density = hamiltonian ∧
    ∀ start : Fin length, actsByCommonScalar (embed density start)

/-- Hermitian local densities form a real linear subspace. -/
def hermitianSpace (r : ℕ) : Submodule ℝ (SpinOperator r) where
  carrier := {h | h.IsHermitian}
  zero_mem' := Matrix.isHermitian_zero
  add_mem' := by
    intro a b ha hb
    exact Matrix.IsHermitian.add ha hb
  smul_mem' := by
    intro c a ha
    exact Matrix.IsHermitian.smul ha (by simp [IsSelfAdjoint])

/-- Real-linearity of the registered local embedding. -/
def embedLinear (L r : ℕ) (j : Fin L) : SpinOperator r →ₗ[ℝ] SpinOperator L where
  toFun h := embed h j
  map_add' a b := by
    classical
    ext u v
    simp only [embed, Matrix.add_apply]
    split <;> simp_all
  map_smul' c a := by
    classical
    ext u v
    simp only [embed, Matrix.smul_apply]
    split <;> simp_all

def translateLinear (L r : ℕ) : SpinOperator r →ₗ[ℝ] SpinOperator L :=
  ∑ j : Fin L, embedLinear L r j

@[simp] theorem embedLinear_apply (L r : ℕ) (j : Fin L) (h : SpinOperator r) :
    embedLinear L r j h = embed h j := rfl

@[simp] theorem translateLinear_apply (L r : ℕ) (h : SpinOperator r) :
    translateLinear L r h = translateSum L h := by
  simp [translateLinear, translateSum, LinearMap.sum_apply]

/-- Real subspace of operators with one common real scalar on the full tower. -/
def commonScalarSubspace (L : ℕ) : Submodule ℝ (SpinOperator L) where
  carrier := {H | actsByCommonScalar H}
  zero_mem' := by
    refine ⟨0, fun n => ?_⟩
    simp
  add_mem' := by
    rintro A B ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a+b, fun n => ?_⟩
    rw [Matrix.add_mulVec, ha, hb, Complex.ofReal_add, add_smul]
  smul_mem' := by
    rintro a H ⟨b, hb⟩
    refine ⟨a*b, fun n => ?_⟩
    rw [Matrix.smul_mulVec, hb]
    ext i
    simp [Pi.smul_apply, Complex.real_smul, smul_eq_mul, mul_assoc]

abbrev HermitianDensity (r : ℕ) := ↥(hermitianSpace r)

def sumDensityLinear (L r : ℕ) : HermitianDensity r →ₗ[ℝ] SpinOperator L :=
  (translateLinear L r).comp (hermitianSpace r).subtype

@[simp] theorem sumDensityLinear_apply (L r : ℕ) (h : HermitianDensity r) :
    sumDensityLinear L r h = translateSum L (h : SpinOperator r) := by
  simp [sumDensityLinear]

def scalarSpace (L r : ℕ) : Submodule ℝ (SpinOperator L) :=
  commonScalarSubspace L ⊓ LinearMap.range (sumDensityLinear L r)

def locallyScalarDensities (L r : ℕ) : Submodule ℝ (HermitianDensity r) :=
  ⨅ j : Fin L,
    (commonScalarSubspace L).comap ((embedLinear L r j).comp (hermitianSpace r).subtype)

def typeISpace (L r : ℕ) : Submodule ℝ (SpinOperator L) :=
  (locallyScalarDensities L r).map (sumDensityLinear L r)

@[simp] theorem locallyScalarDensities_iff (L r : ℕ) (h : HermitianDensity r) :
    h ∈ locallyScalarDensities L r ↔
      ∀ j : Fin L, actsByCommonScalar (embed (h : SpinOperator r) j) := by
  simp only [locallyScalarDensities, Submodule.mem_iInf, Submodule.mem_comap,
    LinearMap.comp_apply, Submodule.subtype_apply, embedLinear_apply]
  rfl

theorem scalarSpace_iff (L r : ℕ) (H : SpinOperator L) :
    H ∈ scalarSpace L r ↔ inScalarSpace r H := by
  constructor
  · rintro ⟨ha, h, hh⟩
    exact ⟨ha, (h : SpinOperator r), h.property, by simpa using hh⟩
  · rintro ⟨ha, h, hh, he⟩
    refine ⟨ha, ⟨⟨h,hh⟩, ?_⟩⟩
    simpa using he

theorem typeISpace_iff (L r : ℕ) (H : SpinOperator L) :
    H ∈ typeISpace L r ↔ inTypeI r H := by
  constructor
  · rintro ⟨h, hh, he⟩
    exact ⟨(h : SpinOperator r), h.property, by simpa using he,
      (locallyScalarDensities_iff L r h).1 hh⟩
  · rintro ⟨h, hh, he, hloc⟩
    refine ⟨⟨h,hh⟩, (locallyScalarDensities_iff L r ⟨h,hh⟩).2 hloc, ?_⟩
    simpa using he

theorem typeI_preimage (L r : ℕ) :
    (typeISpace L r).comap (sumDensityLinear L r) =
      locallyScalarDensities L r ⊔ LinearMap.ker (sumDensityLinear L r) := by
  exact Submodule.comap_map_eq _ _

/-- The single-site embedding agrees with computational-basis raising. -/
theorem blockSite_one {L : ℕ} (j : Fin L) (o : Fin 1) :
    blockSite j o = j := by
  have ho : o.val = 0 := by omega
  apply Fin.ext
  simp [blockSite, ho, Nat.mod_eq_of_lt j.isLt]

theorem raiseOne_embed_entry {L : ℕ} (j : Fin L) (w v : Word L) :
    embed raiseOne j w v =
      if w j = 0 ∧ v = Function.update w j 2 then 1 else 0 := by
  classical
  have hout :
      (∀ site : Fin L, (∀ offset : Fin 1, blockSite j offset ≠ site) →
        w site = v site) ↔ ∀ i : Fin L, i ≠ j → w i = v i := by
    simp only [blockSite_one]
    constructor
    · intro h i hi
      exact h i (fun _ => Ne.symm hi)
    · intro h i hi
      exact h i (Ne.symm (hi 0))
  have heq : (∀ i : Fin L, i ≠ j → w i = v i) ∧ v j = 2 ↔
      v = Function.update w j 2 := by
    constructor
    · rintro ⟨h,hj⟩
      funext i
      by_cases hi : i = j
      · subst i
        simpa using hj
      · rw [Function.update_of_ne hi]
        exact (h i hi).symm
    · rintro rfl
      exact ⟨fun i hi => (Function.update_of_ne hi _ _).symm, by simp⟩
  unfold embed
  by_cases ho : ∀ i : Fin L, i ≠ j → w i = v i
  · rw [if_pos (hout.mpr ho)]
    simp only [raiseOne, blockSite_one]
    by_cases hv : v j = 2
    · have he := heq.mp ⟨ho, hv⟩
      simp [hv, he]
    · have he : v ≠ Function.update w j 2 := fun he => hv (heq.mpr he).2
      simp [hv, he]
  · rw [if_neg (fun h => ho (hout.mp h))]
    have he : v ≠ Function.update w j 2 := fun he => ho (heq.mpr he).1
    simp [he]

theorem raiseOne_embed_action {L : ℕ} (j : Fin L) (ψ : Word L → ℂ)
    (w : Word L) :
    (embed raiseOne j).mulVec ψ w =
      if w j = 0 then ψ (Function.update w j 2) else 0 := by
  classical
  simp only [Matrix.mulVec, dotProduct, raiseOne_embed_entry]
  by_cases h : w j = 0
  · simp only [h, true_and, if_true]
    rw [Finset.sum_eq_single (Function.update w j 2)]
    · simp
    · intro v _ hv
      simp [hv]
    · simp
  · simp [h]

/-- The scalar-space preimage imposes just the common-scalar condition:
representability is automatic on the local-density domain. -/
theorem scalarSpace_preimage_iff (L r : ℕ) (h : HermitianDensity r) :
    h ∈ (scalarSpace L r).comap (sumDensityLinear L r) ↔
    actsByCommonScalar (translateSum L (h : SpinOperator r)) := by
  change sumDensityLinear L r h ∈ scalarSpace L r ↔ _
  rw [scalarSpace_iff]
  constructor
  · exact fun x => by simpa using x.1
  · intro x
    refine ⟨?_, (h : SpinOperator r), h.property, ?_⟩
    · simpa using x
    · simp

/-- Every operator in the scalar space has a Hermitian density preimage. -/
theorem scalarSpace_range (L r : ℕ) :
    scalarSpace L r ≤ LinearMap.range (sumDensityLinear L r) := by
  intro H hH
  exact hH.2

/-- Embedding the local identity gives the full identity, including
the case of a wrapped block. -/
theorem embed_one {L r : ℕ} (j : Fin L) :
    embed (1 : SpinOperator r) j = (1 : SpinOperator L) := by
  classical
  ext w v
  simp only [embed, Matrix.one_apply]
  by_cases he : w = v
  · subst v
    simp
  · have hh : ¬(∀ i : Fin L, w i = v i) := fun h => he (funext h)
    by_cases ho : ∀ site : Fin L,
        (∀ offset : Fin r, blockSite j offset ≠ site) → w site = v site
    · have hn : (fun offset : Fin r => w (blockSite j offset)) ≠
          (fun offset : Fin r => v (blockSite j offset)) := by
        intro hi
        apply hh
        intro site
        by_cases hs : ∃ offset : Fin r, blockSite j offset = site
        · obtain ⟨o,ho'⟩ := hs
          simpa only [ho'] using congrFun hi o
        · exact ho site (fun o h => hs ⟨o,h⟩)
      simp [ho, hn, he]
    · simp [ho, he]

theorem translateSum_one (L r : ℕ) :
    translateSum L (1 : SpinOperator r) =
      (L : ℝ) • (1 : SpinOperator L) := by
  classical
  simp only [translateSum, embed_one, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, Nat.cast_smul_eq_nsmul]

/-- Separate the scalar contribution from a density's tower action.
The real coefficient of the identity is the energy per site. -/
theorem commonScalar_iff_shift_annihilator {L r : ℕ} (hL : 0 < L)
    (h : SpinOperator r) :
    actsByCommonScalar (translateSum L h) ↔
    ∃ e : ℝ, ∀ n : ℕ,
      (translateSum L (h - e • (1 : SpinOperator r))).mulVec
        (towerKet L n) = 0 := by
  have hsum (e : ℝ) :
      translateSum L (h - e • (1 : SpinOperator r)) =
        translateSum L h - (e * (L : ℝ)) • (1 : SpinOperator L) := by
    rw [← translateLinear_apply, map_sub, map_smul,
      translateLinear_apply, translateLinear_apply, translateSum_one, smul_smul]
  have hentry (e : ℝ) (n : ℕ) :
      (translateSum L (h - e • (1 : SpinOperator r))).mulVec (towerKet L n) =
        (translateSum L h).mulVec (towerKet L n) -
          ((e * (L : ℝ) : ℝ) : ℂ) • towerKet L n := by
    rw [hsum, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rfl
  constructor
  · rintro ⟨e,he⟩
    refine ⟨e / (L : ℝ), fun n => ?_⟩
    rw [hentry, he n, div_mul_cancel₀ _ (by positivity : (L : ℝ) ≠ 0), sub_self]
  · rintro ⟨e,he⟩
    exact ⟨e * (L : ℝ), fun n => sub_eq_zero.mp (by simpa only [hentry] using he n)⟩

/-- A consecutive modular window is injective when its range is no larger
than the chain. -/
theorem blockSite_injective {L r : ℕ} (hr : r ≤ L) (j : Fin L) :
    Function.Injective (blockSite (range := r) j) := by
  intro a b hab
  have hmod := congrArg Fin.val hab
  change (j.val+a.val)%L = (j.val+b.val)%L at hmod
  have h := (ZMod.natCast_eq_natCast_iff' (j.val+a.val) (j.val+b.val) L).2 hmod
  push_cast at h
  have hc : (a.val : ZMod L) = (b.val : ZMod L) := add_left_cancel h
  have he := (ZMod.natCast_eq_natCast_iff' a.val b.val L).1 hc
  rw [Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hr),
    Nat.mod_eq_of_lt (lt_of_lt_of_le b.isLt hr)] at he
  exact Fin.ext he

/-- The inner interval does not wrap inside the padded density. -/
theorem blockSite_comp {L m r : ℕ} (j : Fin L) (o : Fin m)
    (ho : o.val+r ≤ m) (i : Fin r) :
    blockSite j (blockSite o i) = blockSite (blockSite j o) i := by
  apply Fin.ext
  change (j.val+(o.val+i.val)%m)%L = ((j.val+o.val)%L+i.val)%L
  rw [Nat.mod_eq_of_lt (by omega : o.val + i.val < m)]
  rw [Nat.add_mod_mod]
  congr 1 <;> omega

/-- Padding a local operator by identities and subsequently placing the
padded density on the ring is the original local placement. -/
theorem embed_embed {L m r : ℕ} (hm : m ≤ L) (j : Fin L) (o : Fin m)
    (ho : o.val+r ≤ m) (h : SpinOperator r) :
    embed (embed h o) j = embed h (blockSite j o) := by
  classical
  ext u v
  let O : Prop := ∀ x : Fin L, (∀ k : Fin m, blockSite j k ≠ x) → u x = v x
  let I : Prop := ∀ k : Fin m, (∀ i : Fin r, blockSite o i ≠ k) →
    u (blockSite j k) = v (blockSite j k)
  let F : Prop := ∀ x : Fin L, (∀ i : Fin r, blockSite (blockSite j o) i ≠ x) →
    u x = v x
  have he : O ∧ I ↔ F := by
    constructor
    · rintro ⟨hO,hI⟩ x hx
      by_cases hxO : ∃ k : Fin m, blockSite j k = x
      · obtain ⟨k,rfl⟩ := hxO
        apply hI k
        intro i hi
        apply hx i
        rw [← blockSite_comp j o ho i,hi]
      · exact hO x (fun k hk => hxO ⟨k,hk⟩)
    · intro hF
      constructor
      · intro x hx
        apply hF x
        intro i hi
        apply hx (blockSite o i)
        rw [blockSite_comp j o ho i]
        exact hi
      · intro k hk
        apply hF (blockSite j k)
        intro i hi
        apply hk i
        apply blockSite_injective hm j
        rw [blockSite_comp j o ho i]
        exact hi
  have hrow : (fun i : Fin r => u (blockSite j (blockSite o i))) =
      fun i : Fin r => u (blockSite (blockSite j o) i) := by
    funext i
    rw [blockSite_comp j o ho]
  have hcol : (fun i : Fin r => v (blockSite j (blockSite o i))) =
      fun i : Fin r => v (blockSite (blockSite j o) i) := by
    funext i
    rw [blockSite_comp j o ho]
  change (if O then (if I then
      h (fun i : Fin r => u (blockSite j (blockSite o i)))
        (fun i : Fin r => v (blockSite j (blockSite o i))) else 0) else 0) =
      if F then h (fun i => u (blockSite (blockSite j o) i))
        (fun i => v (blockSite (blockSite j o) i)) else 0
  rw [hrow,hcol]
  by_cases hO : O <;> by_cases hI : I
  · have hF : F := he.mp ⟨hO,hI⟩
    simp [hO,hI,hF]
  · have hF : ¬F := fun hF => hI (he.mpr hF).2
    simp [hO,hI,hF]
  · have hF : ¬F := fun hF => hO (he.mpr hF).1
    simp [hO,hI,hF]
  · have hF : ¬F := fun hF => hO (he.mpr hF).1
    simp [hO,hI,hF]

end

end PhysicsCommons.PC003074

#print axioms PhysicsCommons.PC003074.embedLinear
#print axioms PhysicsCommons.PC003074.commonScalarSubspace
#print axioms PhysicsCommons.PC003074.scalarSpace_iff
#print axioms PhysicsCommons.PC003074.typeISpace_iff
#print axioms PhysicsCommons.PC003074.typeI_preimage

#print axioms PhysicsCommons.PC003074.raiseOne_embed_action

#print axioms PhysicsCommons.PC003074.scalarSpace_preimage_iff
#print axioms PhysicsCommons.PC003074.scalarSpace_range

#print axioms PhysicsCommons.PC003074.embed_one
#print axioms PhysicsCommons.PC003074.translateSum_one
#print axioms PhysicsCommons.PC003074.commonScalar_iff_shift_annihilator

#print axioms PhysicsCommons.PC003074.blockSite_injective
#print axioms PhysicsCommons.PC003074.embed_embed
