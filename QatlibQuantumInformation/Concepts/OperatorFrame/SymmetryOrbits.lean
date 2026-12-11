module

public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.Quotient

@[expose] public section

/-!
# Operator bases, unitary symmetry groups, and commutant orbit counting

This module provides reusable finite-dimensional operator-frame machinery for studying
unitary symmetry groups acting by conjugation on `Matrix d d ℂ`:

* `unitaryConj`: conjugation `A ↦ U A U†` by a unitary matrix `U : Matrix.unitaryGroup d ℂ`.
* `commutant`: the commutant subspace `{M | ∀ g, U_g M U_g† = M}` of a unitary group
  representation `ρ : G →* Matrix.unitaryGroup d ℂ`.
* `BasisPermAction`: a unitary representation that permutes a complex operator basis
  `B : Module.Basis ι ℂ (Matrix d d ℂ)`.
* `commutant_finrank_eq_orbit_card`: the commutant dimension equals the number of orbits
  of the symmetry group on the basis elements.
* `isPretransitive_iff_commutant_finrank_eq_one`: transitive action on an operator basis
  holds if and only if the commutant is one-dimensional (scalar multiples of the identity).
* `doublyTransitive_iff_stabilizer_commutant_finrank_eq_two`: a transitive operator basis
  is doubly transitive (supersymmetric) if and only if the stabilizer of a basis element
  has a two-dimensional commutant.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Concepts.OperatorFrame

open scoped BigOperators Matrix

/-- Unitary conjugation `A ↦ U * A * Uᴴ` on `Matrix d d ℂ`. -/
def unitaryConj {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  U.1 * A * U.1ᴴ

/-- Unitary conjugation by the identity matrix is the identity map. -/
theorem unitaryConj_one {d : Type*} [Fintype d] [DecidableEq d] (A : Matrix d d ℂ) :
    unitaryConj (1 : Matrix.unitaryGroup d ℂ) A = A := by
  simp [unitaryConj]

/-- Unitary conjugation respects group multiplication. -/
theorem unitaryConj_mul {d : Type*} [Fintype d] [DecidableEq d]
    (U V : Matrix.unitaryGroup d ℂ) (A : Matrix d d ℂ) :
    unitaryConj (U * V) A = unitaryConj U (unitaryConj V A) := by
  simp [unitaryConj, Matrix.conjTranspose_mul, Matrix.mul_assoc]

/-- Unitary conjugation is additive in the operator argument. -/
theorem unitaryConj_add {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (A B : Matrix d d ℂ) :
    unitaryConj U (A + B) = unitaryConj U A + unitaryConj U B := by
  simp [unitaryConj, Matrix.mul_add, Matrix.add_mul]

/-- Unitary conjugation is `ℂ`-homogeneous in the operator argument. -/
theorem unitaryConj_smul {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (c : ℂ) (A : Matrix d d ℂ) :
    unitaryConj U (c • A) = c • unitaryConj U A := by
  simp [unitaryConj]

/-- Unitary conjugation preserves the identity matrix. -/
theorem unitaryConj_identity {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) :
    unitaryConj U (1 : Matrix d d ℂ) = 1 := by
  have hU : U.1 * U.1ᴴ = 1 := (Matrix.mem_unitaryGroup_iff.mp U.2)
  simpa [unitaryConj] using hU

/-- Unitary conjugation distributes over finite sums. -/
theorem unitaryConj_sum {d α : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (s : Finset α) (f : α → Matrix d d ℂ) :
    unitaryConj U (∑ i ∈ s, f i) = ∑ i ∈ s, unitaryConj U (f i) := by
  simp [unitaryConj, Matrix.mul_sum, Matrix.sum_mul]

/-- Unitary conjugation preserves matrix multiplication. -/
theorem unitaryConj_mat_mul {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (A B : Matrix d d ℂ) :
    unitaryConj U (A * B) = unitaryConj U A * unitaryConj U B := by
  have hU : U.1ᴴ * U.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp U.2)
  calc
    unitaryConj U (A * B) = U.1 * A * (1 * B) * U.1ᴴ := by simp [unitaryConj, Matrix.mul_assoc]
    _ = U.1 * A * ((U.1ᴴ * U.1) * B) * U.1ᴴ := by rw [hU]
    _ = (U.1 * A * U.1ᴴ) * (U.1 * B * U.1ᴴ) := by simp [Matrix.mul_assoc]

/-- Unitary conjugation preserves the trace. -/
theorem trace_unitaryConj {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (A : Matrix d d ℂ) :
    (unitaryConj U A).trace = A.trace := by
  have hU : U.1ᴴ * U.1 = 1 := (Matrix.mem_unitaryGroup_iff'.mp U.2)
  calc
    (unitaryConj U A).trace = (U.1 * A * U.1ᴴ).trace := rfl
    _ = (U.1ᴴ * (U.1 * A)).trace := Matrix.trace_mul_comm _ _
    _ = ((U.1ᴴ * U.1) * A).trace := by rw [Matrix.mul_assoc]
    _ = A.trace := by rw [hU, Matrix.one_mul]

/-- Unitary conjugation preserves the Hilbert–Schmidt trace inner product `Tr(Aᴴ B)`. -/
theorem trace_conjTranspose_mul_unitaryConj {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (A B : Matrix d d ℂ) :
    ((unitaryConj U A)ᴴ * unitaryConj U B).trace = (Aᴴ * B).trace := by
  have hconj : (unitaryConj U A)ᴴ = unitaryConj U Aᴴ := by
    simp [unitaryConj, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  rw [hconj, ← unitaryConj_mat_mul, trace_unitaryConj]

/-- A matrix is fixed by `unitaryConj U` if and only if it commutes with `U`. -/
theorem unitaryConj_eq_self_iff_commute {d : Type*} [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (M : Matrix d d ℂ) :
    unitaryConj U M = M ↔ U.1 * M = M * U.1 := by
  have hU1 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hU2 : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  constructor
  · intro h
    calc
      U.1 * M = (U.1 * M * U.1ᴴ) * U.1 := by simp [Matrix.mul_assoc, hU2]
      _ = M * U.1 := by rw [show U.1 * M * U.1ᴴ = M from h]
  · intro h
    calc
      unitaryConj U M = (U.1 * M) * U.1ᴴ := rfl
      _ = (M * U.1) * U.1ᴴ := by rw [h]
      _ = M * (U.1 * U.1ᴴ) := by rw [Matrix.mul_assoc]
      _ = M := by rw [hU1, Matrix.mul_one]

/-- The commutant subspace of a unitary group representation `ρ : G →* Matrix.unitaryGroup d ℂ`:
the set of operators on `d` fixed under conjugation by every `ρ g`. -/
def commutant {G d : Type*} [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.unitaryGroup d ℂ) : Submodule ℂ (Matrix d d ℂ) where
  carrier := {M : Matrix d d ℂ | ∀ g : G, unitaryConj (ρ g) M = M}
  add_mem' {A B} hA hB g := by rw [unitaryConj_add, hA g, hB g]
  zero_mem' g := by simp [unitaryConj]
  smul_mem' c {A} hA g := by rw [unitaryConj_smul, hA g]

/-- Membership characterization of `commutant ρ`. -/
theorem mem_commutant_iff {G d : Type*} [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.unitaryGroup d ℂ) (M : Matrix d d ℂ) :
    M ∈ commutant ρ ↔ ∀ g : G, unitaryConj (ρ g) M = M :=
  Iff.rfl

/-- The identity matrix always belongs to `commutant ρ`. -/
theorem one_mem_commutant {G d : Type*} [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.unitaryGroup d ℂ) :
    (1 : Matrix d d ℂ) ∈ commutant ρ :=
  fun g => unitaryConj_identity (ρ g)

/-- A unitary representation `ρ` permuting a complex operator basis `B` of `Matrix d d ℂ`. -/
structure BasisPermAction {G d ι : Type*} [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.unitaryGroup d ℂ) (B : Module.Basis ι ℂ (Matrix d d ℂ)) where
  /-- Permutation of basis indices induced by each group element. -/
  perm : G →* Equiv.Perm ι
  /-- Conjugation by `ρ g` permutes the basis elements according to `perm g`. -/
  conj_basis : ∀ (g : G) (i : ι), unitaryConj (ρ g) (B i) = B (perm g i)

/-- The `MulAction` of `G` on the basis index set `ι` induced by `act : BasisPermAction ρ B`. -/
@[instance_reducible]
def BasisPermAction.toMulAction {G d ι : Type*} [Group G] [Fintype d] [DecidableEq d]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) : MulAction G ι :=
  MulAction.compHom ι act.perm

/-- A basis permutation action is doubly transitive (supersymmetric) if every ordered pair of
distinct basis elements can be mapped to any other ordered pair of distinct basis elements. -/
def DoublyTransitive {G d ι : Type*} [Group G] [Fintype d] [DecidableEq d]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) : Prop :=
  ∀ i₁ j₁ i₂ j₂ : ι, i₁ ≠ j₁ → i₂ ≠ j₂ → ∃ g : G, act.perm g i₁ = i₂ ∧ act.perm g j₁ = j₂

/-- Restriction of a unitary representation `ρ` to a subgroup `H ≤ G`. -/
def restrictRep {G d : Type*} [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.unitaryGroup d ℂ) (H : Subgroup G) : H →* Matrix.unitaryGroup d ℂ :=
  ρ.comp H.subtype

/-- Restriction of a `BasisPermAction` to a subgroup `H ≤ G`. -/
def BasisPermAction.restrict {G d ι : Type*} [Group G] [Fintype d] [DecidableEq d]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) (H : Subgroup G) :
    BasisPermAction (restrictRep ρ H) B where
  perm := act.perm.comp H.subtype
  conj_basis g i := act.conj_basis g.1 i

/-- For a finite operator basis permuted by `ρ`, the basis coordinates of `unitaryConj (ρ g) M`
are obtained by permuting the basis coordinates of `M`. -/
theorem repr_unitaryConj_eq {G d ι : Type*} [Group G] [Fintype d] [DecidableEq d] [Fintype ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) (g : G) (M : Matrix d d ℂ) (j : ι) :
    B.repr (unitaryConj (ρ g) M) j = B.repr M ((act.perm g)⁻¹ j) := by
  have hM : M = ∑ i : ι, B.repr M i • B i := (B.sum_repr M).symm
  have hconj : unitaryConj (ρ g) M = ∑ j' : ι, B.repr M ((act.perm g)⁻¹ j') • B j' := by
    conv_lhs => rw [hM]
    rw [unitaryConj_sum]
    simp_rw [unitaryConj_smul, act.conj_basis]
    exact Fintype.sum_equiv (act.perm g) _ _ fun i => by simp
  classical
  rw [hconj, map_sum]
  simp [Finsupp.finsetSum_apply, B.repr_self, Finsupp.single_apply]

/-- An operator lies in `commutant ρ` if and only if its basis coordinates are constant on
every orbit of `act`. -/
theorem mem_commutant_iff_repr_invariant {G d ι : Type*} [Group G] [Fintype d] [DecidableEq d]
    [Fintype ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) (M : Matrix d d ℂ) :
    M ∈ commutant ρ ↔ ∀ (g : G) (i : ι), B.repr M (act.perm g i) = B.repr M i := by
  constructor
  · intro hM g i
    have h1 := congrArg (fun X => B.repr X (act.perm g i)) (hM g)
    rw [repr_unitaryConj_eq act g M (act.perm g i)] at h1
    simpa using h1.symm
  · intro hinv g
    apply B.repr.injective
    ext j
    rw [repr_unitaryConj_eq act g M j]
    have h := hinv g ((act.perm g)⁻¹ j)
    simpa using h.symm

/-- Linear equivalence between `commutant ρ` and complex-valued functions on the set of orbits
of `G` acting on the operator basis `B`. -/
def commutantEquivOrbitFun {G d ι : Type*} [Group G] [Fintype d] [DecidableEq d] [Fintype ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) :
    letI : MulAction G ι := act.toMulAction
    commutant ρ ≃ₗ[ℂ] (Quotient (MulAction.orbitRel G ι) → ℂ) := by
  letI : MulAction G ι := act.toMulAction
  refine
    { toFun := fun M => Quotient.lift (fun i => B.repr M.1 i) (fun i j hij => by
        rcases hij with ⟨g, hg⟩
        have hinv := (mem_commutant_iff_repr_invariant act M.1).mp M.2 g j
        have hg' : act.perm g j = i := hg
        rw [← hg']
        exact hinv)
      map_add' := fun M N => by
        funext q
        refine Quotient.inductionOn q fun i => ?_
        simp
      map_smul' := fun c M => by
        funext q
        refine Quotient.inductionOn q fun i => ?_
        simp
      invFun := fun f =>
        ⟨∑ i : ι, f ⟦i⟧ • B i, by
          rw [mem_commutant_iff_repr_invariant act]
          intro g i
          have hcoord : ∀ k : ι, B.repr (∑ x : ι, f ⟦x⟧ • B x) k = f ⟦k⟧ := by
            intro k
            classical
            rw [map_sum]
            simp [Finsupp.finsetSum_apply, B.repr_self, Finsupp.single_apply]
          rw [hcoord, hcoord]
          congr 1
          exact Quotient.sound ⟨g, rfl⟩⟩
      left_inv := fun M => by
        apply Subtype.ext
        simp
      right_inv := fun f => by
        funext q
        refine Quotient.inductionOn q fun i => ?_
        classical
        change B.repr (∑ x : ι, f ⟦x⟧ • B x) i = f ⟦i⟧
        rw [map_sum]
        simp [Finsupp.finsetSum_apply, B.repr_self, Finsupp.single_apply] }

/-- **Orbit–commutant dimension theorem (Lemma 1):** for any unitary representation `ρ`
permuting an operator basis `B` indexed by a finite set `ι`, the complex dimension of the
commutant `commutant ρ` equals the number of orbits of `G` on `ι`. -/
theorem commutant_finrank_eq_orbit_card {G d ι : Type*} [Group G] [Fintype d] [DecidableEq d]
    [Fintype ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) :
    letI : MulAction G ι := act.toMulAction
    letI : Fintype (Quotient (MulAction.orbitRel G ι)) := Fintype.ofFinite _
    Module.finrank ℂ (commutant ρ) = Fintype.card (Quotient (MulAction.orbitRel G ι)) := by
  classical
  let _ : MulAction G ι := act.toMulAction
  let _ : Fintype (Quotient (MulAction.orbitRel G ι)) := Fintype.ofFinite _
  rw [(commutantEquivOrbitFun act).finrank_eq]
  simp

/-- A unitary symmetry group acts transitively on a nonempty operator basis if and only if
its commutant is one-dimensional. -/
theorem isPretransitive_iff_commutant_finrank_eq_one {G d ι : Type*} [Group G] [Fintype d]
    [DecidableEq d] [Fintype ι] [Nonempty ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) :
    letI : MulAction G ι := act.toMulAction
    MulAction.IsPretransitive G ι ↔ Module.finrank ℂ (commutant ρ) = 1 := by
  classical
  let _ : MulAction G ι := act.toMulAction
  let _ : Fintype (Quotient (MulAction.orbitRel G ι)) := Fintype.ofFinite _
  rw [commutant_finrank_eq_orbit_card act]
  constructor
  · intro htrans
    rw [Fintype.card_eq_one_iff]
    obtain ⟨i₀⟩ := ‹Nonempty ι›
    refine ⟨⟦i₀⟧, fun q => ?_⟩
    refine Quotient.inductionOn q fun i => ?_
    obtain ⟨g, hg⟩ := htrans.exists_smul_eq i₀ i
    exact Quotient.sound ⟨g, hg⟩
  · intro hcard
    obtain ⟨q₀, hq₀⟩ := Fintype.card_eq_one_iff.mp hcard
    refine ⟨fun i j => ?_⟩
    have hq : (⟦j⟧ : Quotient (MulAction.orbitRel G ι)) = ⟦i⟧ :=
      (hq₀ ⟦j⟧).trans (hq₀ ⟦i⟧).symm
    exact Quotient.exact hq

/-- If a commutant is one-dimensional on a nonempty Hilbert space, it equals the scalar span
of the identity matrix. -/
theorem commutant_eq_span_one_of_finrank_eq_one {G d : Type*} [Group G] [Fintype d] [DecidableEq d]
    [Nonempty d] (ρ : G →* Matrix.unitaryGroup d ℂ)
    (h1 : Module.finrank ℂ (commutant ρ) = 1) :
    commutant ρ = Submodule.span ℂ {(1 : Matrix d d ℂ)} := by
  have hle : Submodule.span ℂ {(1 : Matrix d d ℂ)} ≤ commutant ρ :=
    Submodule.span_le.mpr (Set.singleton_subset_iff.mpr (one_mem_commutant ρ))
  have hne : (1 : Matrix d d ℂ) ≠ 0 := one_ne_zero
  have hfin : Module.finrank ℂ (Submodule.span ℂ {(1 : Matrix d d ℂ)}) = 1 :=
    finrank_span_singleton hne
  exact (Submodule.eq_of_le_of_finrank_eq hle (hfin.trans h1.symm)).symm

/-- **Double transitivity via stabilizer commutant (Lemma 2):** if a symmetry group `G` acts
transitively on an operator basis `B` of cardinality at least `2`, then `B` is doubly
transitive (supersymmetric) if and only if the stabilizer of any basis element `i₀` has a
two-dimensional commutant. -/
theorem doublyTransitive_iff_stabilizer_commutant_finrank_eq_two {G d ι : Type*} [Group G]
    [Fintype d] [DecidableEq d] [Fintype ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) (i₀ : ι)
    (hcard : 2 ≤ Fintype.card ι)
    (htrans : ∀ i j : ι, ∃ g : G, act.perm g i = j) :
    letI : MulAction G ι := act.toMulAction
    DoublyTransitive act ↔
      Module.finrank ℂ (commutant (restrictRep ρ (MulAction.stabilizer G i₀))) = 2 := by
  classical
  let _ : MulAction G ι := act.toMulAction
  let S : Subgroup G := MulAction.stabilizer G i₀
  let actS := act.restrict S
  let _ : MulAction S ι := actS.toMulAction
  let _ : Fintype (Quotient (MulAction.orbitRel S ι)) := Fintype.ofFinite _
  have hfin : Module.finrank ℂ (commutant (restrictRep ρ S)) =
      Fintype.card (Quotient (MulAction.orbitRel S ι)) :=
    commutant_finrank_eq_orbit_card actS
  rw [hfin]
  have hexists_ne : ∃ j₀ : ι, j₀ ≠ i₀ := by
    by_contra h
    push Not at h
    have hle : Fintype.card ι ≤ 1 := by
      have : Subsingleton ι := ⟨fun a b => (h a).trans (h b).symm⟩
      exact Fintype.card_le_one_iff_subsingleton.mpr this
    omega
  obtain ⟨j₀, hj₀⟩ := hexists_ne
  have hneq_quot : (⟦j₀⟧ : Quotient (MulAction.orbitRel S ι)) ≠ ⟦i₀⟧ := by
    intro heq
    rcases Quotient.exact heq with ⟨⟨s, hs⟩, hsj⟩
    have hs_fix : act.perm s i₀ = i₀ := hs
    have hs_eq : act.perm s i₀ = j₀ := hsj
    exact hj₀ (hs_eq.symm.trans hs_fix)
  constructor
  · intro hdt
    have hsub : ∀ q : Quotient (MulAction.orbitRel S ι), q = ⟦i₀⟧ ∨ q = ⟦j₀⟧ := by
      intro q
      refine Quotient.inductionOn q fun k => ?_
      by_cases hk : k = i₀
      · left; subst hk; rfl
      · right
        obtain ⟨g, hg1, hg2⟩ := hdt i₀ j₀ i₀ k hj₀.symm (Ne.symm hk)
        have hgS : g ∈ S := hg1
        exact Quotient.sound ⟨⟨g, hgS⟩, hg2⟩
    have huniv : (Finset.univ : Finset (Quotient (MulAction.orbitRel S ι))) = {⟦i₀⟧, ⟦j₀⟧} := by
      ext q
      simp [hsub q]
    rw [Fintype.card, huniv, Finset.card_pair hneq_quot.symm]
  · intro htwo i₁ j₁ i₂ j₂ hne₁ hne₂
    have hsub : ∀ q : Quotient (MulAction.orbitRel S ι), q = ⟦i₀⟧ ∨ q = ⟦j₀⟧ := by
      have hpair_sub : ({⟦i₀⟧, ⟦j₀⟧} : Finset (Quotient (MulAction.orbitRel S ι))) ⊆ Finset.univ :=
        Finset.subset_univ _
      have hpair_card : ({⟦i₀⟧, ⟦j₀⟧} : Finset (Quotient (MulAction.orbitRel S ι))).card =
          (Finset.univ : Finset (Quotient (MulAction.orbitRel S ι))).card := by
        rw [Finset.card_pair hneq_quot.symm]
        exact htwo.symm
      have heq_finset := Finset.eq_of_subset_of_card_le hpair_sub hpair_card.ge
      intro q
      have hmem : q ∈ ({⟦i₀⟧, ⟦j₀⟧} : Finset (Quotient (MulAction.orbitRel S ι))) := by
        rw [heq_finset]; exact Finset.mem_univ q
      simpa using hmem
    obtain ⟨g₁, hg₁⟩ := htrans i₁ i₀
    obtain ⟨g₂, hg₂⟩ := htrans i₂ i₀
    have hk₁_ne : act.perm g₁ j₁ ≠ i₀ := by
      intro heq
      exact hne₁ ((act.perm g₁).injective (hg₁.trans heq.symm))
    have hk₂_ne : act.perm g₂ j₂ ≠ i₀ := by
      intro heq
      exact hne₂ ((act.perm g₂).injective (hg₂.trans heq.symm))
    have hq₁ : (⟦act.perm g₁ j₁⟧ : Quotient (MulAction.orbitRel S ι)) = ⟦j₀⟧ := by
      rcases hsub ⟦act.perm g₁ j₁⟧ with h | h
      · exfalso
        rcases Quotient.exact h with ⟨⟨s, hs⟩, hsj⟩
        exact hk₁_ne (hsj.symm.trans hs)
      · exact h
    have hq₂ : (⟦act.perm g₂ j₂⟧ : Quotient (MulAction.orbitRel S ι)) = ⟦j₀⟧ := by
      rcases hsub ⟦act.perm g₂ j₂⟧ with h | h
      · exfalso
        rcases Quotient.exact h with ⟨⟨s, hs⟩, hsj⟩
        exact hk₂_ne (hsj.symm.trans hs)
      · exact h
    rcases Quotient.exact (hq₂.trans hq₁.symm) with ⟨⟨s, hs⟩, hsk⟩
    refine ⟨g₂⁻¹ * s * g₁, ?_, ?_⟩
    · have hs' : act.perm s i₀ = i₀ := hs
      simp only [map_mul, map_inv, Equiv.Perm.mul_apply, hg₁, hs']
      exact (act.perm g₂).symm_apply_eq.mpr hg₂.symm
    · have hsk' : act.perm s (act.perm g₁ j₁) = act.perm g₂ j₂ := hsk
      simp only [map_mul, map_inv, Equiv.Perm.mul_apply, hsk']
      exact (act.perm g₂).symm_apply_apply j₂

end QatlibQuantumInformation.Concepts.OperatorFrame
