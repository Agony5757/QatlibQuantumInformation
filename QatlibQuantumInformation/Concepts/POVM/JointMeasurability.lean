module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt

@[expose] public section

/-!
# Joint measurability of finite POVMs and induced local hidden state assemblages

This module develops reusable definitions and theorems for finite-outcome POVMs on finite
Hilbert spaces using `QuantumInfo.Measurements.POVM` and `MState`:

* `PostProcessing`: classical stochastic post-processing kernels `p(x | λ)` and their action
  on a parent (grand) POVM `G`, automatically preserving positivity and normalization.
* `JointlyMeasurable` and `JointlyMeasurablePair`: compatibility via a single parent POVM
  and stochastic post-processings, together with construction of a canonical product-outcome
  marginal POVM.
* `bipartiteJointProb` and `steeredOp`: Born joint probabilities for bipartite local
  measurements and steered Alice subnormalized operators / normalized states.
* `jointlyMeasurable_lhs_decomposition`: any pair of jointly measurable POVMs on Bob induces
  a local hidden state (LHS) decomposition of Alice–Bob measurement statistics for every
  bipartite quantum state `ρ`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Concepts.POVM

open scoped BigOperators ComplexOrder RealInnerProductSpace Matrix

/-- Two POVMs with the same effect operators are equal. -/
theorem povm_ext {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]
    {E₁ E₂ : POVM X d} (h : ∀ x, E₁.mats x = E₂.mats x) : E₁ = E₂ := by
  cases E₁
  cases E₂
  congr 1
  funext x
  exact h x

/-- A finite classical stochastic post-processing kernel `p(x | λ)` mapping parent outcomes
`λ : Λ` to target outcomes `x : X`. -/
structure PostProcessing (Λ X : Type*) [Fintype Λ] [Fintype X] where
  /-- Conditional probability `prob l x = p(x | l)`. -/
  prob : Λ → X → ℝ
  /-- All post-processing probabilities are nonnegative. -/
  nonneg : ∀ l x, 0 ≤ prob l x
  /-- For each parent outcome `l`, post-processing probabilities sum to `1`. -/
  sum_one : ∀ l, ∑ x, prob l x = 1

/-- Applying a classical post-processing kernel `P` to a grand POVM `G` produces a valid
POVM whose effects are `E(x) = ∑ λ, p(x | λ) G(λ)`. -/
def PostProcessing.apply {Λ X d : Type*} [Fintype Λ] [Fintype X] [Fintype d] [DecidableEq d]
    (P : PostProcessing Λ X) (G : POVM Λ d) : POVM X d where
  mats x := ∑ l, P.prob l x • G.mats l
  nonneg x :=
    Finset.sum_nonneg fun l _ => smul_nonneg (P.nonneg l x) (G.nonneg l)
  normalized := by
    rw [Finset.sum_comm]
    have h : ∀ l, ∑ x, P.prob l x • G.mats l = G.mats l := by
      intro l
      rw [← Finset.sum_smul, P.sum_one l, one_smul]
    simp_rw [h]
    exact G.normalized

/-- Outcome probabilities of a post-processed POVM equal the classical post-processing of
the parent POVM's outcome probabilities: `Tr(ρ E(x)) = ∑ λ, p(λ) p(x | λ)`. -/
theorem PostProcessing.measure_apply {Λ X d : Type*} [Fintype Λ] [Fintype X] [Fintype d]
    [DecidableEq d] (P : PostProcessing Λ X) (G : POVM Λ d) (ρ : MState d) (x : X) :
    ((P.apply G).measure ρ x : ℝ) = ∑ l, (G.measure ρ l : ℝ) * P.prob l x := by
  change ⟪∑ l, P.prob l x • G.mats l, ρ.M⟫ = ∑ l, ⟪G.mats l, ρ.M⟫ * P.prob l x
  rw [sum_inner]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [real_inner_smul_left, mul_comm]

/-- A family of POVMs `E : ι → POVM X d` is jointly measurable if all members arise by
classical post-processing from a single finite grand POVM `G`. -/
def JointlyMeasurable {ι X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (E : ι → POVM X d) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (G : POVM Λ d) (P : ι → PostProcessing Λ X),
    ∀ i, E i = (P i).apply G

/-- Two POVMs `E₁ : POVM X₁ d` and `E₂ : POVM X₂ d` (possibly with distinct finite outcome
sets) are jointly measurable if both arise by classical post-processing from a single finite
grand POVM `G`. -/
def JointlyMeasurablePair {X₁ X₂ d : Type} [Fintype X₁] [Fintype X₂] [Fintype d] [DecidableEq d]
    (E₁ : POVM X₁ d) (E₂ : POVM X₂ d) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (G : POVM Λ d)
    (P₁ : PostProcessing Λ X₁) (P₂ : PostProcessing Λ X₂),
    E₁ = P₁.apply G ∧ E₂ = P₂.apply G

/-- Marginalizing a product-outcome POVM `M : POVM (X₁ × X₂) d` onto the first coordinate
yields a valid POVM on `X₁`. -/
def marginalFst {X₁ X₂ d : Type*} [Fintype X₁] [Fintype X₂] [Fintype d] [DecidableEq d]
    (M : POVM (X₁ × X₂) d) : POVM X₁ d where
  mats x₁ := ∑ x₂, M.mats (x₁, x₂)
  nonneg x₁ := Finset.sum_nonneg fun x₂ _ => M.nonneg (x₁, x₂)
  normalized := by
    rw [← Fintype.sum_prod_type]
    exact M.normalized

/-- Marginalizing a product-outcome POVM `M : POVM (X₁ × X₂) d` onto the second coordinate
yields a valid POVM on `X₂`. -/
def marginalSnd {X₁ X₂ d : Type*} [Fintype X₁] [Fintype X₂] [Fintype d] [DecidableEq d]
    (M : POVM (X₁ × X₂) d) : POVM X₂ d where
  mats x₂ := ∑ x₁, M.mats (x₁, x₂)
  nonneg x₂ := Finset.sum_nonneg fun x₁ _ => M.nonneg (x₁, x₂)
  normalized := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type]
    exact M.normalized

/-- Two POVMs are jointly measurable if and only if they are the marginals of a single
product-outcome POVM on `X₁ × X₂`. -/
theorem jointlyMeasurablePair_iff_exists_marginal {X₁ X₂ d : Type}
    [Fintype X₁] [Fintype X₂] [Fintype d] [DecidableEq d] [DecidableEq X₁] [DecidableEq X₂]
    (E₁ : POVM X₁ d) (E₂ : POVM X₂ d) :
    JointlyMeasurablePair E₁ E₂ ↔
      ∃ M : POVM (X₁ × X₂) d, E₁ = marginalFst M ∧ E₂ = marginalSnd M := by
  constructor
  · rintro ⟨Λ, _, G, P₁, P₂, h₁, h₂⟩
    let M : POVM (X₁ × X₂) d := {
      mats := fun p => ∑ l, (P₁.prob l p.1 * P₂.prob l p.2) • G.mats l
      nonneg := fun p => Finset.sum_nonneg fun l _ =>
        smul_nonneg (mul_nonneg (P₁.nonneg l p.1) (P₂.nonneg l p.2)) (G.nonneg l)
      normalized := by
        rw [Fintype.sum_prod_type]
        have hstep : ∀ x₁, ∑ x₂, ∑ l, (P₁.prob l x₁ * P₂.prob l x₂) • G.mats l =
            ∑ l, P₁.prob l x₁ • G.mats l := by
          intro x₁
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [← Finset.sum_smul, ← Finset.mul_sum, P₂.sum_one l, mul_one]
        simp_rw [hstep]
        rw [Finset.sum_comm]
        have hsum1 : ∀ l, ∑ x₁, P₁.prob l x₁ • G.mats l = G.mats l := by
          intro l
          rw [← Finset.sum_smul, P₁.sum_one l, one_smul]
        simp_rw [hsum1]
        exact G.normalized
    }
    refine ⟨M, ?_, ?_⟩
    · apply povm_ext
      intro x₁
      rw [h₁]
      change ∑ l, P₁.prob l x₁ • G.mats l = ∑ x₂, ∑ l, (P₁.prob l x₁ * P₂.prob l x₂) • G.mats l
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, ← Finset.mul_sum, P₂.sum_one l, mul_one]
    · apply povm_ext
      intro x₂
      rw [h₂]
      change ∑ l, P₂.prob l x₂ • G.mats l = ∑ x₁, ∑ l, (P₁.prob l x₁ * P₂.prob l x₂) • G.mats l
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_smul, ← Finset.sum_mul, P₁.sum_one l, one_mul]
  · rintro ⟨M, h₁, h₂⟩
    let P₁ : PostProcessing (X₁ × X₂) X₁ := {
      prob := fun p x₁ => if p.1 = x₁ then 1 else 0
      nonneg := fun p x₁ => by split_ifs <;> norm_num
      sum_one := fun p => by simp
    }
    let P₂ : PostProcessing (X₁ × X₂) X₂ := {
      prob := fun p x₂ => if p.2 = x₂ then 1 else 0
      nonneg := fun p x₂ => by split_ifs <;> norm_num
      sum_one := fun p => by simp
    }
    refine ⟨X₁ × X₂, inferInstance, M, P₁, P₂, ?_, ?_⟩
    · apply povm_ext
      intro x₁
      rw [h₁]
      change ∑ x₂, M.mats (x₁, x₂) = ∑ p : X₁ × X₂, (if p.1 = x₁ then (1 : ℝ) else 0) • M.mats p
      rw [Fintype.sum_prod_type]
      simp
    · apply povm_ext
      intro x₂
      rw [h₂]
      change ∑ x₁, M.mats (x₁, x₂) = ∑ p : X₁ × X₂, (if p.2 = x₂ then (1 : ℝ) else 0) • M.mats p
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp

/-- Joint Born probability `p(x, y) = Tr((A(x) ⊗ B(y)) ρ)` of local POVM measurements
`A` on subsystem `dA` and `B` on subsystem `dB` in a bipartite state `ρ`. -/
def bipartiteJointProb {dA dB X Y : Type*} [Fintype dA] [Fintype dB] [Fintype X] [Fintype Y]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (A : POVM X dA) (B : POVM Y dB) (x : X) (y : Y) : ℝ :=
  ⟪(A.mats x).kronecker (B.mats y), ρ.M⟫

/-- Bipartite joint Born probabilities are nonnegative. -/
theorem bipartiteJointProb_nonneg {dA dB X Y : Type*} [Fintype dA] [Fintype dB] [Fintype X] [Fintype Y]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (A : POVM X dA) (B : POVM Y dB) (x : X) (y : Y) :
    0 ≤ bipartiteJointProb ρ A B x y :=
  HermitianMat.inner_ge_zero (HermitianMat.kronecker_nonneg (A.nonneg x) (B.nonneg y)) ρ.nonneg

/-- Bipartite joint Born probabilities sum to `1` over all outcome pairs `(x, y)`. -/
theorem bipartiteJointProb_sum_one {dA dB X Y : Type*} [Fintype dA] [Fintype dB] [Fintype X] [Fintype Y]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (A : POVM X dA) (B : POVM Y dB) :
    ∑ x, ∑ y, bipartiteJointProb ρ A B x y = 1 := by
  unfold bipartiteJointProb
  have h1 : ∀ x, ∑ y, ⟪(A.mats x).kronecker (B.mats y), ρ.M⟫ =
      ⟪(A.mats x).kronecker (1 : HermitianMat dB ℂ), ρ.M⟫ := by
    intro x
    rw [← sum_inner]
    congr 1
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply,
      ← Finset.mul_sum]
    have hB : ∑ y, (B.mats y).mat b₁ b₂ = (1 : HermitianMat dB ℂ).mat b₁ b₂ := by
      have h := congrArg HermitianMat.mat B.normalized
      rw [HermitianMat.mat_finset_sum] at h
      simpa [Matrix.sum_apply] using congrFun (congrFun h b₁) b₂
    rw [hB]
  simp_rw [h1]
  rw [← sum_inner]
  have h2 : (∑ x, (A.mats x).kronecker (1 : HermitianMat dB ℂ)) = 1 := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply,
      ← Finset.sum_mul]
    have hA : ∑ x, (A.mats x).mat a₁ a₂ = (1 : HermitianMat dA ℂ).mat a₁ a₂ := by
      have h := congrArg HermitianMat.mat A.normalized
      rw [HermitianMat.mat_finset_sum] at h
      simpa [Matrix.sum_apply] using congrFun (congrFun h a₁) a₂
    rw [hA]
    by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]
  rw [h2, HermitianMat.one_inner, ρ.tr]

/-- Unnormalized steered operator on subsystem `dA` induced by observing effect `E` on
subsystem `dB` of a bipartite state `ρ`: `σ_E = Tr_B((I ⊗ √E) ρ (I ⊗ √E))`. -/
def steeredOp {dA dB : Type*} [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (E : HermitianMat dB ℂ) : HermitianMat dA ℂ :=
  (ρ.M.conj ((1 : HermitianMat dA ℂ).kronecker E.sqrt).mat).traceRight

/-- The steered operator `steeredOp ρ E` is positive semidefinite. -/
theorem steeredOp_nonneg {dA dB : Type*} [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (E : HermitianMat dB ℂ) :
    0 ≤ steeredOp ρ E := by
  unfold steeredOp
  rw [HermitianMat.zero_le_iff, HermitianMat.traceRight_mat]
  exact ((HermitianMat.zero_le_iff).mp (HermitianMat.conj_nonneg _ ρ.nonneg)).traceRight

/-- Inner product with `steeredOp ρ E` reproduces the bipartite Born expectation
`Tr((A ⊗ E) ρ)` whenever `0 ≤ E`. -/
theorem inner_steeredOp {dA dB : Type*} [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) (A : HermitianMat dA ℂ) {E : HermitianMat dB ℂ} (hE : 0 ≤ E) :
    ⟪A, steeredOp ρ E⟫ = ⟪A.kronecker E, ρ.M⟫ := by
  open scoped Kronecker in
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  congr 1
  have hsq : E.sqrt.mat * E.sqrt.mat = E.mat := HermitianMat.sqrt_sq hE
  have hconj : ((1 : HermitianMat dA ℂ).kronecker E.sqrt).matᴴ =
      ((1 : HermitianMat dA ℂ).kronecker E.sqrt).mat :=
    ((1 : HermitianMat dA ℂ).kronecker E.sqrt).H
  have htr_gen : ∀ (S : Matrix (dA × dB) (dA × dB) ℂ),
      (A.mat * S.traceRight).trace = ((A.mat ⊗ₖ (1 : Matrix dB dB ℂ)) * S).trace := by
    intro S
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.traceRight,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    trans (∑ a₂ : dA, ∑ b₁ : dB, A.mat a₁ a₂ * S (a₂, b₁) (a₁, b₁))
    · refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.mul_sum]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      have hdelta : ∀ b₂ : dB,
          (A.mat a₁ a₂ * if b₁ = b₂ then (1 : ℂ) else 0) * S (a₂, b₂) (a₁, b₁) =
          if b₂ = b₁ then A.mat a₁ a₂ * S (a₂, b₁) (a₁, b₁) else 0 := by
        intro b₂
        by_cases hb : b₂ = b₁
        · subst hb; simp
        · have hb' : b₁ ≠ b₂ := Ne.symm hb
          simp [hb, hb']
      simp_rw [hdelta]
      simp
  have hsteered_mat : (steeredOp ρ E).mat =
      (((1 : Matrix dA dA ℂ) ⊗ₖ E.sqrt.mat) * ρ.m * ((1 : Matrix dA dA ℂ) ⊗ₖ E.sqrt.mat)).traceRight := by
    unfold steeredOp
    rw [HermitianMat.traceRight_mat, HermitianMat.conj_apply_mat, hconj]
    simp only [HermitianMat.kronecker_mat, HermitianMat.mat_one]
    rfl
  rw [hsteered_mat, htr_gen, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  have hprod :
      ((1 : Matrix dA dA ℂ) ⊗ₖ E.sqrt.mat) * (A.mat ⊗ₖ (1 : Matrix dB dB ℂ)) *
        ((1 : Matrix dA dA ℂ) ⊗ₖ E.sqrt.mat) = A.mat ⊗ₖ E.mat := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, one_mul, mul_one, mul_one, hsq]
  simpa [Matrix.mul_assoc, HermitianMat.kronecker_mat] using
    congrArg (fun M => (M * ρ.m).trace) hprod

/-- The trace of `steeredOp ρ E` equals the local Bob Born probability `⟪E, ρ.traceLeft.M⟫`. -/
theorem trace_steeredOp {dA dB : Type*} [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) {E : HermitianMat dB ℂ} (hE : 0 ≤ E) :
    (steeredOp ρ E).trace = ⟪E, ρ.traceLeft.M⟫ := by
  open scoped Kronecker in
  rw [← HermitianMat.one_inner, inner_steeredOp ρ 1 hE]
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  congr 1
  have htr_left : ∀ (S : Matrix (dA × dB) (dA × dB) ℂ),
      (((1 : Matrix dA dA ℂ) ⊗ₖ E.mat) * S).trace = (E.mat * S.traceLeft).trace := by
    intro S
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.traceLeft,
      Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    trans (∑ b₂ : dB, ∑ a₁ : dA, E.mat b₁ b₂ * S (a₁, b₂) (a₁, b₁))
    · have hinner : ∀ a₁ : dA,
          (∑ a₂ : dA, ∑ b₂ : dB, ((if a₁ = a₂ then (1 : ℂ) else 0) * E.mat b₁ b₂) *
            S (a₂, b₂) (a₁, b₁)) =
          ∑ b₂ : dB, E.mat b₁ b₂ * S (a₁, b₂) (a₁, b₁) := by
        intro a₁
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        have hdelta : ∀ a₂ : dA,
            ((if a₁ = a₂ then (1 : ℂ) else 0) * E.mat b₁ b₂) * S (a₂, b₂) (a₁, b₁) =
            if a₂ = a₁ then E.mat b₁ b₂ * S (a₁, b₂) (a₁, b₁) else 0 := by
          intro a₂
          by_cases ha : a₂ = a₁
          · subst ha; simp
          · have ha' : a₁ ≠ a₂ := Ne.symm ha
            simp [ha, ha']
        simp_rw [hdelta]
        simp
      simp_rw [hinner]
      exact Finset.sum_comm
    · refine Finset.sum_congr rfl fun b₂ _ => ?_
      rw [Finset.mul_sum]
  simpa [HermitianMat.kronecker_mat, HermitianMat.mat_one, MState.traceLeft,
    HermitianMat.traceLeft_mat] using htr_left ρ.m

/-- Normalized steered quantum state on subsystem `dA` conditioned on observing effect `E`
with positive probability on subsystem `dB`. -/
def steeredState {dA dB : Type*} [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB)) {E : HermitianMat dB ℂ} (hE : 0 ≤ E)
    (hpos : 0 < ⟪E, ρ.traceLeft.M⟫) : MState dA where
  M := (⟪E, ρ.traceLeft.M⟫)⁻¹ • steeredOp ρ E
  nonneg := smul_nonneg (inv_nonneg.mpr hpos.le) (steeredOp_nonneg ρ E)
  tr := by
    rw [HermitianMat.trace_smul, trace_steeredOp ρ hE, inv_mul_cancel₀ hpos.ne']

/-- Jointly measurable POVMs on Bob induce a local hidden state (LHS) decomposition of the
Alice–Bob joint measurement statistics for every bipartite quantum state `ρ`. -/
theorem jointlyMeasurable_lhs_decomposition {dA dB X₁ X₂ Y₁ Y₂ : Type}
    [Fintype dA] [Fintype dB] [Fintype X₁] [Fintype X₂] [Fintype Y₁] [Fintype Y₂]
    [DecidableEq dA] [DecidableEq dB]
    (ρ : MState (dA × dB))
    (A₁ : POVM X₁ dA) (A₂ : POVM X₂ dA)
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB)
    (hjm : JointlyMeasurablePair B₁ B₂) :
    ∃ (Λ : Type) (_ : Fintype Λ) (w : Λ → ℝ) (σ : Λ → MState dA)
      (P₁ : PostProcessing Λ Y₁) (P₂ : PostProcessing Λ Y₂),
      (∀ l, 0 ≤ w l) ∧ (∑ l, w l = 1) ∧
      (∀ x₁ y₁, bipartiteJointProb ρ A₁ B₁ x₁ y₁ =
        ∑ l, w l * P₁.prob l y₁ * (A₁.measure (σ l) x₁ : ℝ)) ∧
      (∀ x₂ y₂, bipartiteJointProb ρ A₂ B₂ x₂ y₂ =
        ∑ l, w l * P₂.prob l y₂ * (A₂.measure (σ l) x₂ : ℝ)) := by
  classical
  rcases hjm with ⟨Λ, hFin, G, P₁, P₂, hB₁, hB₂⟩
  let w : Λ → ℝ := fun l => (G.measure ρ.traceLeft l : ℝ)
  let σ : Λ → MState dA := fun l =>
    if h : 0 < ⟪G.mats l, ρ.traceLeft.M⟫ then
      steeredState ρ (G.nonneg l) h
    else
      ρ.traceRight
  have hw0 : ∀ l, 0 ≤ w l := fun l => (G.measure ρ.traceLeft l).zero_le_coe
  have hw1 : ∑ l, w l = 1 := by
    simp [w]
  have hfactor : ∀ {X Y : Type} [Fintype X] [Fintype Y]
      (A : POVM X dA) (B : POVM Y dB) (P : PostProcessing Λ Y),
      B = P.apply G →
      ∀ x y, bipartiteJointProb ρ A B x y = ∑ l, w l * P.prob l y * (A.measure (σ l) x : ℝ) := by
    intro X Y _ _ A B P hB x y
    subst hB
    unfold bipartiteJointProb
    have hkron : (A.mats x).kronecker ((P.apply G).mats y) =
        ∑ l, P.prob l y • ((A.mats x).kronecker (G.mats l)) := by
      apply HermitianMat.ext
      rw [HermitianMat.kronecker_mat, HermitianMat.mat_finset_sum]
      change Matrix.kroneckerMap (· * ·) (A.mats x).mat (∑ l, P.prob l y • G.mats l).mat = _
      rw [HermitianMat.mat_finset_sum]
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [Matrix.sum_apply, HermitianMat.kronecker_mat, Finset.mul_sum, mul_left_comm]
    rw [hkron, sum_inner]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [real_inner_smul_left, ← inner_steeredOp ρ (A.mats x) (G.nonneg l)]
    by_cases hpos : 0 < ⟪G.mats l, ρ.traceLeft.M⟫
    · have hσ : σ l = steeredState ρ (G.nonneg l) hpos := by
        dsimp only [σ]
        split_ifs
        rfl
      rw [hσ]
      change P.prob l y * ⟪A.mats x, steeredOp ρ (G.mats l)⟫ =
        ⟪G.mats l, ρ.traceLeft.M⟫ * P.prob l y *
          ⟪A.mats x, (⟪G.mats l, ρ.traceLeft.M⟫)⁻¹ • steeredOp ρ (G.mats l)⟫
      rw [real_inner_smul_right]
      have hne : ⟪G.mats l, ρ.traceLeft.M⟫ ≠ 0 := hpos.ne'
      field_simp [hne]
    · have hzero : ⟪G.mats l, ρ.traceLeft.M⟫ = 0 :=
        le_antisymm (not_lt.mp hpos) (HermitianMat.inner_ge_zero (G.nonneg l) ρ.traceLeft.nonneg)
      have hwz : w l = 0 := hzero
      have htr_zero : (steeredOp ρ (G.mats l)).trace = 0 := by
        rw [trace_steeredOp ρ (G.nonneg l), hzero]
      have hsteered_zero : steeredOp ρ (G.mats l) = 0 := by
        have hle : steeredOp ρ (G.mats l) ≤ (steeredOp ρ (G.mats l)).trace • 1 :=
          HermitianMat.le_trace_smul_one (steeredOp_nonneg ρ (G.mats l))
        rw [htr_zero, zero_smul] at hle
        exact le_antisymm hle (steeredOp_nonneg ρ (G.mats l))
      simp [hwz, hsteered_zero]
  exact ⟨Λ, hFin, w, σ, P₁, P₂, hw0, hw1, hfactor A₁ B₁ P₁ hB₁, hfactor A₂ B₂ P₂ hB₂⟩

end QatlibQuantumInformation.Concepts.POVM
