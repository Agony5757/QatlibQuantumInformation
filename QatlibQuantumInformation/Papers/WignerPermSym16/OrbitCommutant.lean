module

public import QatlibQuantumInformation.Concepts.OperatorFrame.SymmetryOrbits
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

/-!
# Supersymmetric operator bases and unitary 2-designs

This module formalizes Lemma 1, Lemma 2, and Theorem 1 (together with the unitary 2-design
twirling formula Eq. (2)) of Huangjun Zhu, *Permutation Symmetry Determines the Discrete
Wigner Function* (arXiv:1504.03773v2; Phys. Rev. Lett. 116, 040501, 2016):

* `kroneckerBasis`: given an operator basis `B` on `Matrix d d ℂ`, the Kronecker products
  `B i ⊗ₖ B j` form an operator basis on `Matrix (d × d) (d × d) ℂ`.
* `twoCopyRep` and `twoCopyAction`: the two-copy unitary representation `g ↦ ρ g ⊗ₖ ρ g`
  permutes `kroneckerBasis B` diagonally via `(i, j) ↦ (perm g i, perm g j)`.
* `swapMatrix`, `swapMatrix_mem_twoCopy_commutant`, `one_swapMatrix_linearIndependent`:
  for `2 ≤ |d|`, the identity and SWAP operators are linearly independent elements of the
  two-copy commutant.
* `theorem1_supersymmetric_iff_two_copy_commutant` and
  `theorem1_supersymmetric_iff_unitary_two_design`: for `2 ≤ |d|` and any finite unitary
  symmetry group `G` permuting an operator basis `B`, double transitivity (supersymmetry)
  holds if and only if the two-copy commutant has dimension `2`, if and only if it equals
  `span {I ⊗ I, SWAP}`, if and only if the finite-group two-copy twirl equals the Haar
  unitary 2-design twirl (Eq. (2)) for every bipartite operator `M`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.WignerPermSym16

open scoped BigOperators Kronecker Matrix
open QatlibQuantumInformation.Concepts.OperatorFrame

/-- Two-copy Kronecker representation `g ↦ (ρ g) ⊗ₖ (ρ g)` in `Matrix.unitaryGroup (d × d) ℂ`. -/
def twoCopyRep {G d : Type*} [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.unitaryGroup d ℂ) : G →* Matrix.unitaryGroup (d × d) ℂ where
  toFun g :=
    ⟨(ρ g).1 ⊗ₖ (ρ g).1, by
      rw [Matrix.mem_unitaryGroup_iff]
      have hU : (ρ g).1 * star (ρ g).1 = 1 := Matrix.mem_unitaryGroup_iff.mp (ρ g).2
      have hconj : star ((ρ g).1 ⊗ₖ (ρ g).1) = star (ρ g).1 ⊗ₖ star (ρ g).1 := by
        ext ⟨a, b⟩ ⟨c, e⟩
        simp [Matrix.star_apply, Matrix.kroneckerMap_apply]
      rw [hconj, ← Matrix.mul_kronecker_mul, hU, Matrix.one_kronecker_one]⟩
  map_one' := by
    apply Subtype.ext
    simp
  map_mul' g h := by
    apply Subtype.ext
    dsimp only
    rw [map_mul]
    change ((ρ g).1 * (ρ h).1) ⊗ₖ ((ρ g).1 * (ρ h).1) =
      ((ρ g).1 ⊗ₖ (ρ g).1) * ((ρ h).1 ⊗ₖ (ρ h).1)
    rw [← Matrix.mul_kronecker_mul]

/-- Unitary conjugation by `twoCopyRep ρ g` factors over Kronecker products. -/
theorem unitaryConj_twoCopyRep_kronecker {G d : Type*} [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.unitaryGroup d ℂ) (g : G) (A B : Matrix d d ℂ) :
    unitaryConj (twoCopyRep ρ g) (A ⊗ₖ B) = unitaryConj (ρ g) A ⊗ₖ unitaryConj (ρ g) B := by
  unfold unitaryConj twoCopyRep
  dsimp only [MonoidHom.coe_mk, OneHom.coe_mk]
  have hconj : ((ρ g).1 ⊗ₖ (ρ g).1)ᴴ = (ρ g).1ᴴ ⊗ₖ (ρ g).1ᴴ := by
    ext ⟨a, b⟩ ⟨c, e⟩
    simp [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  rw [hconj, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]

/-- Kronecker product operator basis `B ⊗ₖ B` on `Matrix (d × d) (d × d) ℂ`. -/
def kroneckerBasis {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℂ (Matrix d d ℂ)) :
    Module.Basis (ι × ι) ℂ (Matrix (d × d) (d × d) ℂ) := by
  let slice (M : Matrix (d × d) (d × d) ℂ) (a₁ a₂ : d) : Matrix d d ℂ :=
    Matrix.of fun b₁ b₂ => M (a₁, b₁) (a₂, b₂)
  let outer (M : Matrix (d × d) (d × d) ℂ) (j : ι) : Matrix d d ℂ :=
    Matrix.of fun a₁ a₂ => B.repr (slice M a₁ a₂) j
  let φ : Matrix (d × d) (d × d) ℂ →ₗ[ℂ] (ι × ι → ℂ) :=
    { toFun := fun M p => B.repr (outer M p.2) p.1
      map_add' := fun M N => by
        funext ⟨i, j⟩
        have hslice : ∀ a₁ a₂, slice (M + N) a₁ a₂ = slice M a₁ a₂ + slice N a₁ a₂ :=
          fun a₁ a₂ => by ext b₁ b₂; rfl
        have houter : outer (M + N) j = outer M j + outer N j := by
          ext a₁ a₂
          change B.repr (slice (M + N) a₁ a₂) j = B.repr (slice M a₁ a₂) j + B.repr (slice N a₁ a₂) j
          rw [hslice, map_add, Finsupp.add_apply]
        change B.repr (outer (M + N) j) i = B.repr (outer M j) i + B.repr (outer N j) i
        rw [houter, map_add, Finsupp.add_apply]
      map_smul' := fun c M => by
        funext ⟨i, j⟩
        have hslice : ∀ a₁ a₂, slice (c • M) a₁ a₂ = c • slice M a₁ a₂ :=
          fun a₁ a₂ => by ext b₁ b₂; rfl
        have houter : outer (c • M) j = c • outer M j := by
          ext a₁ a₂
          change B.repr (slice (c • M) a₁ a₂) j = c * B.repr (slice M a₁ a₂) j
          rw [hslice, map_smul, Finsupp.smul_apply, smul_eq_mul]
        change B.repr (outer (c • M) j) i = c * B.repr (outer M j) i
        rw [houter, map_smul, Finsupp.smul_apply, smul_eq_mul] }
  let ψ : (ι × ι → ℂ) →ₗ[ℂ] Matrix (d × d) (d × d) ℂ :=
    { toFun := fun f => ∑ p : ι × ι, f p • (B p.1 ⊗ₖ B p.2)
      map_add' := fun f g => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun c f => by
        simp [Finset.smul_sum, smul_smul] }
  have hleft : ∀ M, ψ (φ M) = M := by
    intro M
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    dsimp [φ, ψ]
    simp only [Matrix.sum_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type]
    have hsum1 : ∀ j : ι,
        (∑ i : ι, B.repr (outer M j) i • (B i a₁ a₂ * B j b₁ b₂)) =
        B.repr (slice M a₁ a₂) j * B j b₁ b₂ := by
      intro j
      have hrec := congrFun (congrFun (B.sum_repr (outer M j)) a₁) a₂
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] at hrec
      have hrec' : (∑ i : ι, B.repr (outer M j) i * B i a₁ a₂) = B.repr (slice M a₁ a₂) j := hrec
      calc
        ∑ i : ι, B.repr (outer M j) i • (B i a₁ a₂ * B j b₁ b₂)
            = (∑ i : ι, B.repr (outer M j) i * B i a₁ a₂) * B j b₁ b₂ := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun i _ => ?_
              simp [smul_eq_mul, mul_assoc]
        _ = B.repr (slice M a₁ a₂) j * B j b₁ b₂ := by rw [hrec']
    rw [Finset.sum_comm]
    simp_rw [hsum1]
    have hrec2 := congrFun (congrFun (B.sum_repr (slice M a₁ a₂)) b₁) b₂
    simpa [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, slice] using hrec2
  have hright : ∀ f, φ (ψ f) = f := by
    intro f
    funext ⟨i, j⟩
    have hbasis : ∀ p : ι × ι, φ (B p.1 ⊗ₖ B p.2) (i, j) = if p = (i, j) then 1 else 0 := by
      rintro ⟨i₀, j₀⟩
      have hslice : ∀ a₁ a₂, slice (B i₀ ⊗ₖ B j₀) a₁ a₂ = (B i₀ a₁ a₂) • B j₀ := by
        intro a₁ a₂
        ext b₁ b₂
        simp [slice, Matrix.kroneckerMap_apply]
      have houter : outer (B i₀ ⊗ₖ B j₀) j = (B.repr (B j₀) j) • B i₀ := by
        ext a₁ a₂
        change B.repr (slice (B i₀ ⊗ₖ B j₀) a₁ a₂) j = B.repr (B j₀) j * B i₀ a₁ a₂
        rw [hslice, map_smul, Finsupp.smul_apply, smul_eq_mul, mul_comm]
      change B.repr (outer (B i₀ ⊗ₖ B j₀) j) i = if (i₀, j₀) = (i, j) then 1 else 0
      rw [houter, map_smul, Finsupp.smul_apply, B.repr_self, B.repr_self]
      by_cases hi : i₀ = i <;> by_cases hj : j₀ = j <;> simp [hi, hj]
    dsimp [ψ]
    rw [map_sum]
    simp only [Finset.sum_apply, LinearMap.map_smul, Pi.smul_apply, smul_eq_mul, hbasis]
    simp
  exact Module.Basis.ofEquivFun (LinearEquiv.ofLinearMap φ ψ
    (LinearMap.ext hright) (LinearMap.ext hleft))

/-- The basis elements of `kroneckerBasis B` are the Kronecker products `B p.1 ⊗ₖ B p.2`. -/
theorem kroneckerBasis_apply {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (B : Module.Basis ι ℂ (Matrix d d ℂ)) (p : ι × ι) :
    kroneckerBasis B p = B p.1 ⊗ₖ B p.2 := by
  unfold kroneckerBasis
  rw [Module.Basis.coe_ofEquivFun]
  change (∑ q : ι × ι, (Pi.single (M := fun _ : ι × ι => ℂ) p (1 : ℂ) q) • (B q.1 ⊗ₖ B q.2)) =
    B p.1 ⊗ₖ B p.2
  simp [Pi.single_apply]

/-- Two-copy diagonal permutation action on `kroneckerBasis B`. -/
def twoCopyAction {G d ι : Type*} [Group G] [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) :
    BasisPermAction (twoCopyRep ρ) (kroneckerBasis B) where
  perm :=
    { toFun := fun g => Equiv.prodCongr (act.perm g) (act.perm g)
      map_one' := by ext ⟨i, j⟩ <;> simp
      map_mul' := fun g h => by ext ⟨i, j⟩ <;> simp }
  conj_basis g p := by
    rw [kroneckerBasis_apply, kroneckerBasis_apply, unitaryConj_twoCopyRep_kronecker,
      act.conj_basis, act.conj_basis]
    rfl

/-- The bipartite SWAP operator on `d × d`. -/
def swapMatrix (d : Type*) [DecidableEq d] : Matrix (d × d) (d × d) ℂ :=
  Matrix.of fun p q => if p.1 = q.2 ∧ p.2 = q.1 then 1 else 0

/-- `swapMatrix d` is an involution: `SWAP * SWAP = 1`. -/
theorem swapMatrix_mul_self (d : Type*) [Fintype d] [DecidableEq d] :
    swapMatrix d * swapMatrix d = 1 := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [swapMatrix, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hinner : ∀ x : d,
      (∑ y : d, (if a = y ∧ b = x then (1 : ℂ) else 0) * (if x = e ∧ y = c then 1 else 0)) =
      if a = c ∧ b = x ∧ x = e then 1 else 0 := by
    intro x
    by_cases hbx : b = x
    · subst hbx
      by_cases hxe : b = e
      · subst hxe
        by_cases hac : a = c
        · subst hac; simp
        · simp [hac]
      · simp [hxe]
    · simp [hbx]
  simp_rw [hinner]
  by_cases hac : a = c <;> by_cases hbe : b = e
  · subst hac; subst hbe
    have hsum : (∑ x : d, if a = a ∧ b = x ∧ x = b then (1 : ℂ) else 0) =
        ∑ x : d, if x = b then (1 : ℂ) else 0 := by
      refine Finset.sum_congr rfl fun x _ => ?_
      by_cases hx : x = b
      · subst hx; simp
      · simp [hx]
    rw [hsum]
    simp
  · subst hac; simp [hbe]
  · simp [hac]
  · simp [hac]

/-- `swapMatrix d` commutes with every Kronecker square `U ⊗ₖ U`. -/
theorem swapMatrix_mem_twoCopy_commutant {G d : Type*} [Group G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.unitaryGroup d ℂ) :
    swapMatrix d ∈ commutant (twoCopyRep ρ) := by
  intro g
  rw [unitaryConj_eq_self_iff_commute]
  simp only [twoCopyRep, MonoidHom.coe_mk, OneHom.coe_mk]
  ext ⟨a, b⟩ ⟨c, e⟩
  simp only [Matrix.mul_apply, Matrix.kroneckerMap_apply, swapMatrix, Matrix.of_apply,
    Fintype.sum_prod_type]
  have hL : (∑ x : d, ∑ y : d, (ρ g).1 a x * (ρ g).1 b y * (if x = e ∧ y = c then 1 else 0)) =
      (ρ g).1 a e * (ρ g).1 b c := by
    have h1 : ∀ x : d,
        (∑ y : d, (ρ g).1 a x * (ρ g).1 b y * (if x = e ∧ y = c then 1 else 0)) =
        if x = e then (ρ g).1 a e * (ρ g).1 b c else 0 := by
      intro x
      by_cases hxe : x = e
      · subst hxe; simp
      · simp [hxe]
    simp_rw [h1]
    simp
  have hR : (∑ x : d, ∑ y : d, (if a = y ∧ b = x then (1 : ℂ) else 0) * ((ρ g).1 x c * (ρ g).1 y e)) =
      (ρ g).1 b c * (ρ g).1 a e := by
    have h1 : ∀ x : d,
        (∑ y : d, (if a = y ∧ b = x then (1 : ℂ) else 0) * ((ρ g).1 x c * (ρ g).1 y e)) =
        if b = x then (ρ g).1 b c * (ρ g).1 a e else 0 := by
      intro x
      by_cases hbx : b = x
      · subst hbx; simp
      · simp [hbx]
    simp_rw [h1]
    simp
  rw [hL, hR, mul_comm]

/-- Trace of the bipartite identity matrix is `|d| ^ 2`. -/
theorem trace_one_prod (d : Type*) [Fintype d] [DecidableEq d] :
    (1 : Matrix (d × d) (d × d) ℂ).trace = (Fintype.card d : ℂ) ^ 2 := by
  simp [Matrix.trace, Matrix.diag, pow_two]

/-- Trace of `swapMatrix d` is `|d|`. -/
theorem trace_swapMatrix (d : Type*) [Fintype d] [DecidableEq d] :
    (swapMatrix d).trace = (Fintype.card d : ℂ) := by
  simp only [Matrix.trace, Matrix.diag, swapMatrix, Matrix.of_apply, Fintype.sum_prod_type]
  have h1 : ∀ a : d, (∑ b : d, if a = b ∧ b = a then (1 : ℂ) else 0) = 1 := by
    intro a
    have hcond : ∀ b : d, (if a = b ∧ b = a then (1 : ℂ) else 0) = if b = a then 1 else 0 := by
      intro b
      by_cases h : b = a
      · subst h; simp
      · have h' : a ≠ b := Ne.symm h
        simp [h, h']
    simp_rw [hcond]
    simp
  simp_rw [h1]
  simp

/-- For `2 ≤ Fintype.card d`, the identity and SWAP operators span a two-dimensional
subspace of `Matrix (d × d) (d × d) ℂ`. -/
theorem finrank_span_one_swapMatrix {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) :
    Module.finrank ℂ (Submodule.span ℂ {(1 : Matrix (d × d) (d × d) ℂ), swapMatrix d}) = 2 := by
  have hne : ∃ a b : d, a ≠ b := Fintype.one_lt_card_iff.mp (by omega)
  obtain ⟨a, b, hab⟩ := hne
  have hlin : LinearIndependent ℂ ![((1 : Matrix (d × d) (d × d) ℂ)), swapMatrix d] := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    have h00 := congrFun (congrFun hc (a, b)) (a, b)
    have h01 := congrFun (congrFun hc (a, b)) (b, a)
    simp only [Fin.sum_univ_two, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.one_apply, swapMatrix, Matrix.of_apply,
      smul_eq_mul] at h00 h01
    have hneq_ab : (a, b) ≠ (b, a) := by
      intro h
      exact hab (congrArg Prod.fst h)
    have hc0 : c 0 = 0 := by
      simpa [hab, Ne.symm hab] using h00
    have hc1 : c 1 = 0 := by
      simpa [hneq_ab] using h01
    fin_cases i
    · exact hc0
    · exact hc1
  have hrange : Set.range ![((1 : Matrix (d × d) (d × d) ℂ)), swapMatrix d] =
      {(1 : Matrix (d × d) (d × d) ℂ), swapMatrix d} := by
    ext x
    simp
    tauto
  rw [← hrange, finrank_span_eq_card hlin]
  simp

/-- Finite-group two-copy twirling channel `(1 / |G|) ∑_g (U_g ⊗ U_g) M (U_g ⊗ U_g)†`. -/
def twoCopyTwirl {G d : Type*} [Group G] [Fintype G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.unitaryGroup d ℂ) (M : Matrix (d × d) (d × d) ℂ) :
    Matrix (d × d) (d × d) ℂ :=
  ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, unitaryConj (twoCopyRep ρ g) M

/-- Haar unitary two-copy twirling channel (right-hand side of Eq. (2) of arXiv:1504.03773v2),
given explicitly by the orthogonal projection onto `span {I ⊗ I, SWAP}`. -/
def haarTwoCopyTwirl {d : Type*} [Fintype d] [DecidableEq d]
    (M : Matrix (d × d) (d × d) ℂ) : Matrix (d × d) (d × d) ℂ :=
  let D : ℂ := (Fintype.card d : ℂ)
  (((D * M.trace - (swapMatrix d * M).trace) / (D * (D ^ 2 - 1))) • (1 : Matrix (d × d) (d × d) ℂ)) +
  (((D * (swapMatrix d * M).trace - M.trace) / (D * (D ^ 2 - 1))) • swapMatrix d)

/-- `twoCopyTwirl ρ M` always lies in the two-copy commutant of `ρ`. -/
theorem twoCopyTwirl_mem_commutant {G d : Type*} [Group G] [Fintype G] [Fintype d] [DecidableEq d]
    (ρ : G →* Matrix.unitaryGroup d ℂ) (M : Matrix (d × d) (d × d) ℂ) :
    twoCopyTwirl ρ M ∈ commutant (twoCopyRep ρ) := by
  intro h
  unfold twoCopyTwirl
  rw [unitaryConj_smul, unitaryConj_sum]
  congr 1
  simp_rw [← unitaryConj_mul, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft h) _ _ fun g => rfl

/-- `twoCopyTwirl ρ` fixes every element of the two-copy commutant. -/
theorem twoCopyTwirl_eq_self_of_mem_commutant {G d : Type*} [Group G] [Fintype G] [Nonempty G]
    [Fintype d] [DecidableEq d] (ρ : G →* Matrix.unitaryGroup d ℂ)
    {M : Matrix (d × d) (d × d) ℂ} (hM : M ∈ commutant (twoCopyRep ρ)) :
    twoCopyTwirl ρ M = M := by
  unfold twoCopyTwirl
  have hsum : ∑ g : G, unitaryConj (twoCopyRep ρ g) M = (Fintype.card G : ℂ) • M := by
    have hM' : ∀ g : G, unitaryConj (twoCopyRep ρ g) M = M := hM
    simp_rw [hM']
    rw [Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℂ]
  rw [hsum, smul_smul]
  have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [inv_mul_cancel₀ hne, one_smul]

/-- `twoCopyTwirl ρ` preserves `Tr(M)` and `Tr(SWAP * M)`. -/
theorem trace_twoCopyTwirl {G d : Type*} [Group G] [Fintype G] [Nonempty G]
    [Fintype d] [DecidableEq d] (ρ : G →* Matrix.unitaryGroup d ℂ)
    (M : Matrix (d × d) (d × d) ℂ) :
    (twoCopyTwirl ρ M).trace = M.trace ∧
    (swapMatrix d * twoCopyTwirl ρ M).trace = (swapMatrix d * M).trace := by
  have hne : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  constructor
  · unfold twoCopyTwirl
    rw [Matrix.trace_smul, Matrix.trace_sum]
    simp_rw [trace_unitaryConj]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]
  · unfold twoCopyTwirl
    rw [Matrix.mul_smul, Matrix.trace_smul, Matrix.mul_sum, Matrix.trace_sum]
    have hterm : ∀ g : G,
        (swapMatrix d * unitaryConj (twoCopyRep ρ g) M).trace = (swapMatrix d * M).trace := by
      intro g
      have hsw : swapMatrix d = unitaryConj (twoCopyRep ρ g) (swapMatrix d) :=
        (swapMatrix_mem_twoCopy_commutant ρ g).symm
      conv_lhs => rw [hsw]
      rw [← unitaryConj_mat_mul, trace_unitaryConj]
    simp_rw [hterm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, smul_eq_mul, ← mul_assoc,
      inv_mul_cancel₀ hne, one_mul]

/-- Every element of `span {I ⊗ I, SWAP}` is uniquely determined by `Tr(X)` and `Tr(SWAP * X)`
and coincides with `haarTwoCopyTwirl X`. -/
theorem eq_haarTwoCopyTwirl_of_mem_span {d : Type*} [Fintype d] [DecidableEq d]
    (hd : 2 ≤ Fintype.card d) {X M : Matrix (d × d) (d × d) ℂ}
    (hX : X ∈ Submodule.span ℂ {(1 : Matrix (d × d) (d × d) ℂ), swapMatrix d})
    (htr1 : X.trace = M.trace)
    (htr2 : (swapMatrix d * X).trace = (swapMatrix d * M).trace) :
    X = haarTwoCopyTwirl M := by
  rw [Submodule.mem_span_pair] at hX
  rcases hX with ⟨α, β, rfl⟩
  set D : ℂ := (Fintype.card d : ℂ)
  have hD_ne : D ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hD2_ne : D ^ 2 - 1 ≠ 0 := by
    have hgt : (1 : ℝ) < (Fintype.card d : ℝ) := by exact_mod_cast (show 1 < Fintype.card d by omega)
    have hpos : (0 : ℝ) < (Fintype.card d : ℝ) ^ 2 - 1 := by nlinarith
    intro h0
    have hre := congrArg Complex.re h0
    simp [D, pow_two] at hre
    nlinarith
  have hden_ne : D * (D ^ 2 - 1) ≠ 0 := mul_ne_zero hD_ne hD2_ne
  have heq1 : α * D ^ 2 + β * D = M.trace := by
    have h := htr1
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_one_prod, trace_swapMatrix] at h
    simpa [smul_eq_mul, D] using h
  have heq2 : α * D + β * D ^ 2 = (swapMatrix d * M).trace := by
    have h := htr2
    rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one, swapMatrix_mul_self,
      Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, trace_swapMatrix, trace_one_prod] at h
    simpa [smul_eq_mul, D] using h
  have hα : α = (D * M.trace - (swapMatrix d * M).trace) / (D * (D ^ 2 - 1)) := by
    rw [eq_div_iff hden_ne, ← heq1, ← heq2]
    ring
  have hβ : β = (D * (swapMatrix d * M).trace - M.trace) / (D * (D ^ 2 - 1)) := by
    rw [eq_div_iff hden_ne, ← heq1, ← heq2]
    ring
  unfold haarTwoCopyTwirl
  dsimp only
  rw [hα, hβ]

/-- **Theorem 1 (commutant form, arXiv:1504.03773v2):** for a finite operator basis `B` of
cardinality at least `2` permuted by a unitary group `ρ : G →* U(d)`, `B` is supersymmetric
(doubly transitive) if and only if the two-copy commutant has dimension `2`. -/
theorem theorem1_supersymmetric_iff_two_copy_commutant {G d ι : Type*} [Group G]
    [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) (hcard : 2 ≤ Fintype.card ι) :
    DoublyTransitive act ↔ Module.finrank ℂ (commutant (twoCopyRep ρ)) = 2 := by
  classical
  let act2 := twoCopyAction act
  let _ : MulAction G (ι × ι) := act2.toMulAction
  let _ : Fintype (Quotient (MulAction.orbitRel G (ι × ι))) := Fintype.ofFinite _
  rw [commutant_finrank_eq_orbit_card act2]
  have hexists : ∃ i₀ j₀ : ι, i₀ ≠ j₀ := Fintype.one_lt_card_iff.mp (by omega)
  obtain ⟨i₀, j₀, hne₀⟩ := hexists
  have hq_ne : (⟦(i₀, i₀)⟧ : Quotient (MulAction.orbitRel G (ι × ι))) ≠ ⟦(i₀, j₀)⟧ := by
    intro heq
    rcases Quotient.exact heq with ⟨g, hg⟩
    have h1 : act.perm g i₀ = i₀ := congrArg Prod.fst hg
    have h2 : act.perm g j₀ = i₀ := congrArg Prod.snd hg
    exact hne₀ ((act.perm g).injective (h1.trans h2.symm))
  constructor
  · intro hdt
    have hsub : ∀ q : Quotient (MulAction.orbitRel G (ι × ι)), q = ⟦(i₀, i₀)⟧ ∨ q = ⟦(i₀, j₀)⟧ := by
      intro q
      refine Quotient.inductionOn q fun ⟨a, b⟩ => ?_
      by_cases hab : a = b
      · left
        subst hab
        -- Double transitivity implies transitivity when `|ι| ≥ 2`.
        have hex_c : ∃ c : ι, c ≠ a := by
          by_cases h : i₀ = a
          · exact ⟨j₀, h ▸ hne₀.symm⟩
          · exact ⟨i₀, h⟩
        obtain ⟨c, hca⟩ := hex_c
        obtain ⟨g, hg1, _⟩ := hdt i₀ j₀ a c hne₀ hca.symm
        exact Quotient.sound ⟨g, Prod.ext hg1 hg1⟩
      · right
        obtain ⟨g, hg1, hg2⟩ := hdt i₀ j₀ a b hne₀ hab
        exact Quotient.sound ⟨g, Prod.ext hg1 hg2⟩
    have huniv : (Finset.univ : Finset (Quotient (MulAction.orbitRel G (ι × ι)))) =
        {⟦(i₀, i₀)⟧, ⟦(i₀, j₀)⟧} := by
      ext q
      simp [hsub q]
    rw [Fintype.card, huniv, Finset.card_pair hq_ne]
  · intro htwo i₁ j₁ i₂ j₂ hne₁ hne₂
    have hsub : ∀ q : Quotient (MulAction.orbitRel G (ι × ι)), q = ⟦(i₀, i₀)⟧ ∨ q = ⟦(i₀, j₀)⟧ := by
      have hpair_sub :
          ({⟦(i₀, i₀)⟧, ⟦(i₀, j₀)⟧} : Finset (Quotient (MulAction.orbitRel G (ι × ι)))) ⊆
            Finset.univ := Finset.subset_univ _
      have hpair_card :
          ({⟦(i₀, i₀)⟧, ⟦(i₀, j₀)⟧} : Finset (Quotient (MulAction.orbitRel G (ι × ι)))).card =
          (Finset.univ : Finset (Quotient (MulAction.orbitRel G (ι × ι)))).card := by
        rw [Finset.card_pair hq_ne]
        exact htwo.symm
      have heq_finset := Finset.eq_of_subset_of_card_le hpair_sub hpair_card.ge
      intro q
      have hmem : q ∈ ({⟦(i₀, i₀)⟧, ⟦(i₀, j₀)⟧} : Finset (Quotient (MulAction.orbitRel G (ι × ι)))) := by
        rw [heq_finset]; exact Finset.mem_univ q
      simpa using hmem
    have hoff : ∀ a b : ι, a ≠ b →
        (⟦(a, b)⟧ : Quotient (MulAction.orbitRel G (ι × ι))) = ⟦(i₀, j₀)⟧ := by
      intro a b hab
      rcases hsub ⟦(a, b)⟧ with h | h
      · exfalso
        rcases Quotient.exact h with ⟨g, hg⟩
        have h1 : act.perm g i₀ = a := congrArg Prod.fst hg
        have h2 : act.perm g i₀ = b := congrArg Prod.snd hg
        exact hab (h1.symm.trans h2)
      · exact h
    have hsame : (⟦(i₂, j₂)⟧ : Quotient (MulAction.orbitRel G (ι × ι))) = ⟦(i₁, j₁)⟧ :=
      (hoff i₂ j₂ hne₂).trans (hoff i₁ j₁ hne₁).symm
    rcases Quotient.exact hsame with ⟨g, hg⟩
    exact ⟨g, congrArg Prod.fst hg, congrArg Prod.snd hg⟩

/-- **Theorem 1 (full unitary 2-design equivalence, arXiv:1504.03773v2):** for a Hilbert space
of dimension `d ≥ 2` and a finite unitary symmetry group `G` permuting an operator basis `B`,
the following are equivalent:
1. `B` is supersymmetric (doubly transitive);
2. the two-copy commutant of `ρ` has complex dimension `2`;
3. the two-copy commutant of `ρ` equals `span {I ⊗ I, SWAP}`;
4. `ρ` is a unitary 2-design in the sense of Eq. (2): `twoCopyTwirl ρ M = haarTwoCopyTwirl M`
   for every bipartite operator `M`. -/
theorem theorem1_supersymmetric_iff_unitary_two_design {G d ι : Type*} [Group G] [Fintype G]
    [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    {ρ : G →* Matrix.unitaryGroup d ℂ} {B : Module.Basis ι ℂ (Matrix d d ℂ)}
    (act : BasisPermAction ρ B) (hd : 2 ≤ Fintype.card d) :
    (DoublyTransitive act ↔ Module.finrank ℂ (commutant (twoCopyRep ρ)) = 2) ∧
    (Module.finrank ℂ (commutant (twoCopyRep ρ)) = 2 ↔
      commutant (twoCopyRep ρ) =
        Submodule.span ℂ {(1 : Matrix (d × d) (d × d) ℂ), swapMatrix d}) ∧
    (commutant (twoCopyRep ρ) =
        Submodule.span ℂ {(1 : Matrix (d × d) (d × d) ℂ), swapMatrix d} ↔
      ∀ M : Matrix (d × d) (d × d) ℂ, twoCopyTwirl ρ M = haarTwoCopyTwirl M) := by
  have hcard_ι : 2 ≤ Fintype.card ι := by
    have hdim : Fintype.card ι = Fintype.card d * Fintype.card d := by
      have h1 := Module.finrank_eq_card_basis B
      have h2 : Module.finrank ℂ (Matrix d d ℂ) = Fintype.card d * Fintype.card d := by
        simp [Module.finrank_matrix]
      omega
    nlinarith
  have hspan_le :
      Submodule.span ℂ {(1 : Matrix (d × d) (d × d) ℂ), swapMatrix d} ≤
        commutant (twoCopyRep ρ) := by
    rw [Submodule.span_le]
    intro X hX
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hX
    rcases hX with rfl | rfl
    · exact one_mem_commutant (twoCopyRep ρ)
    · exact swapMatrix_mem_twoCopy_commutant ρ
  have hspan_dim :
      Module.finrank ℂ (Submodule.span ℂ {(1 : Matrix (d × d) (d × d) ℂ), swapMatrix d}) = 2 :=
    finrank_span_one_swapMatrix hd
  refine ⟨theorem1_supersymmetric_iff_two_copy_commutant act hcard_ι, ?_, ?_⟩
  · constructor
    · intro h2
      exact (Submodule.eq_of_le_of_finrank_eq hspan_le (hspan_dim.trans h2.symm)).symm
    · intro heq
      rw [heq, hspan_dim]
  · constructor
    · intro heq M
      have hmem : twoCopyTwirl ρ M ∈
          Submodule.span ℂ {(1 : Matrix (d × d) (d × d) ℂ), swapMatrix d} := by
        rw [← heq]
        exact twoCopyTwirl_mem_commutant ρ M
      obtain ⟨htr1, htr2⟩ := trace_twoCopyTwirl ρ M
      exact eq_haarTwoCopyTwirl_of_mem_span hd hmem htr1 htr2
    · intro htwirl
      apply le_antisymm _ hspan_le
      intro M hM
      have hfix : twoCopyTwirl ρ M = M := twoCopyTwirl_eq_self_of_mem_commutant ρ hM
      rw [← hfix, htwirl M]
      unfold haarTwoCopyTwirl
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))

end QatlibQuantumInformation.Papers.WignerPermSym16
