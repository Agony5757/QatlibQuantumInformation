module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Symmetric

@[expose] public section

/-!
# Pure-state observable variance, covariance, and uncertainty inequalities

This module provides reusable definitions and theorems for pure-state expectation values,
centered observables, standard deviations, variances, quantum correlation functions, and the
Aharonov–Vaidman decomposition on a complex inner product space `H`.

All observables are modeled as bounded (continuous) linear operators `H →L[ℂ] H`, with
self-adjointness expressed via `LinearMap.IsSymmetric (A : H →ₗ[ℂ] H)` so the API works
uniformly on both finite- and infinite-dimensional complex Hilbert spaces.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Concepts.ObservableVariance

open scoped ComplexOrder InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- The real expectation value `⟨A⟩_φ = Re ⟨φ, A φ⟩` of a bounded operator `A` in state `φ`.
When `A` is symmetric, `⟨φ, A φ⟩` is already real and equals `(expectVal A φ : ℂ)`. -/
def expectVal (A : H →L[ℂ] H) (φ : H) : ℝ :=
  (⟪φ, A φ⟫_ℂ).re

/-- The centered observable `δ_φ A = A - ⟨A⟩_φ I`. -/
def centeredOp (A : H →L[ℂ] H) (φ : H) : H →L[ℂ] H :=
  A - (expectVal A φ : ℂ) • ContinuousLinearMap.id ℂ H

/-- The standard deviation `Δ_φ A = ‖δ_φ A |φ⟩‖` of `A` in state `φ`. -/
def stdDev (A : H →L[ℂ] H) (φ : H) : ℝ :=
  ‖centeredOp A φ φ‖

/-- The variance `(Δ_φ A)^2 = ‖δ_φ A |φ⟩‖^2` of `A` in state `φ`. -/
def variance (A : H →L[ℂ] H) (φ : H) : ℝ :=
  ‖centeredOp A φ φ‖ ^ 2

/-- The quantum correlation function `C_φ(A, B) = ⟨δ_φ A |φ⟩, δ_φ B |φ⟩⟩`. For symmetric `A`,
this equals `⟨φ, (δ_φ A)(δ_φ B) φ⟩ = ⟨φ, A B φ⟩ - ⟨A⟩_φ ⟨B⟩_φ`. -/
def qCorr (A B : H →L[ℂ] H) (φ : H) : ℂ :=
  ⟪centeredOp A φ φ, centeredOp B φ φ⟫_ℂ

/-- The classical (symmetrized) covariance `cov_φ(A, B) = Re C_φ(A, B)`. -/
def qCov (A B : H →L[ℂ] H) (φ : H) : ℝ :=
  (qCorr A B φ).re

/-- The operator commutator `[A, B] = A ∘ B - B ∘ A`. -/
def commutator (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  A.comp B - B.comp A

/-- Direct inner-product symmetry lemma for a continuous symmetric operator `A : H →L[ℂ] H`. -/
theorem isSymmetric_inner {A : H →L[ℂ] H} (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (x y : H) :
    ⟪A x, y⟫_ℂ = ⟪x, A y⟫_ℂ :=
  hA x y

/-- For a symmetric operator `A`, the inner product `⟨φ, A φ⟩` is real and equals
`(expectVal A φ : ℂ)`. -/
theorem inner_self_eq_expectVal {A : H →L[ℂ] H} (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    ⟪φ, A φ⟫_ℂ = (expectVal A φ : ℂ) := by
  have hreal : ⟪φ, A φ⟫_ℂ = starRingEnd ℂ ⟪φ, A φ⟫_ℂ := by
    rw [inner_conj_symm]
    exact (isSymmetric_inner hA φ φ).symm
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hreal
    rw [Complex.conj_im] at him
    simp [expectVal]
    linarith

/-- The real expectation value is additive in the observable. -/
theorem expectVal_add (A B : H →L[ℂ] H) (φ : H) :
    expectVal (A + B) φ = expectVal A φ + expectVal B φ := by
  simp [expectVal, inner_add_right]

/-- The real expectation value is linear under subtraction. -/
theorem expectVal_sub (A B : H →L[ℂ] H) (φ : H) :
    expectVal (A - B) φ = expectVal A φ - expectVal B φ := by
  simp [expectVal, inner_sub_right]

/-- Scaling an observable by a real scalar scales its expectation value by the same scalar. -/
theorem expectVal_smul_real (c : ℝ) (A : H →L[ℂ] H) (φ : H) :
    expectVal ((c : ℂ) • A) φ = c * expectVal A φ := by
  unfold expectVal
  change (⟪φ, (c : ℂ) • A φ⟫_ℂ).re = c * (⟪φ, A φ⟫_ℂ).re
  rw [inner_smul_right]
  simp

/-- The centered observable of a sum is the sum of centered observables. -/
theorem centeredOp_add (A B : H →L[ℂ] H) (φ : H) :
    centeredOp (A + B) φ = centeredOp A φ + centeredOp B φ := by
  ext x
  simp [centeredOp, expectVal_add, add_smul]
  abel

/-- The centered observable of a difference is the difference of centered observables. -/
theorem centeredOp_sub (A B : H →L[ℂ] H) (φ : H) :
    centeredOp (A - B) φ = centeredOp A φ - centeredOp B φ := by
  ext x
  simp [centeredOp, expectVal_sub, sub_smul]
  abel

/-- Centering commutes with scaling by a real scalar. -/
theorem centeredOp_smul_real (c : ℝ) (A : H →L[ℂ] H) (φ : H) :
    centeredOp ((c : ℂ) • A) φ = (c : ℂ) • centeredOp A φ := by
  ext x
  change ((c : ℂ) • A) x - (expectVal ((c : ℂ) • A) φ : ℂ) • x =
    (c : ℂ) • (A x - (expectVal A φ : ℂ) • x)
  rw [expectVal_smul_real, Complex.ofReal_mul, smul_sub, smul_smul]
  rfl

/-- Centering a finite sum of observables distributes over the sum. -/
theorem centeredOp_sum {ι : Type*} (s : Finset ι) (A : ι → H →L[ℂ] H) (φ : H) :
    centeredOp (∑ i ∈ s, A i) φ = ∑ i ∈ s, centeredOp (A i) φ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [centeredOp, expectVal]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, centeredOp_add, ih, Finset.sum_insert ha]

/-- Centering preserves symmetry of an observable. -/
theorem centeredOp_isSymmetric {A : H →L[ℂ] H} (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    ((centeredOp A φ : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  change ⟪A x - (expectVal A φ : ℂ) • x, y⟫_ℂ = ⟪x, A y - (expectVal A φ : ℂ) • y⟫_ℂ
  rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    isSymmetric_inner hA x y, Complex.conj_ofReal]

/-- For a unit state `φ` and symmetric observable `A`, the centered vector `δ_φ A |φ⟩` is
orthogonal to `φ`. -/
theorem inner_state_centeredOp_eq_zero {A : H →L[ℂ] H} (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    ⟪φ, centeredOp A φ φ⟫_ℂ = 0 := by
  change ⟪φ, A φ - (expectVal A φ : ℂ) • φ⟫_ℂ = 0
  rw [inner_sub_right, inner_smul_right, inner_self_eq_expectVal hA φ,
    inner_self_eq_norm_sq_to_K, hφ]
  simp

/-- Standard deviation is always nonnegative. -/
theorem stdDev_nonneg (A : H →L[ℂ] H) (φ : H) : 0 ≤ stdDev A φ :=
  norm_nonneg _

/-- Variance equals the square of standard deviation. -/
theorem variance_eq_stdDev_sq (A : H →L[ℂ] H) (φ : H) : variance A φ = (stdDev A φ) ^ 2 :=
  rfl

/-- Variance is always nonnegative. -/
theorem variance_nonneg (A : H →L[ℂ] H) (φ : H) : 0 ≤ variance A φ :=
  sq_nonneg _

/-- Scaling an observable by a real scalar `c` scales its standard deviation by `|c|`. -/
theorem stdDev_smul_real (c : ℝ) (A : H →L[ℂ] H) (φ : H) :
    stdDev ((c : ℂ) • A) φ = |c| * stdDev A φ := by
  unfold stdDev
  rw [centeredOp_smul_real]
  change ‖(c : ℂ) • centeredOp A φ φ‖ = |c| * ‖centeredOp A φ φ‖
  rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]

/-- For a unit state `φ` and symmetric `A`, `variance A φ = ⟨A²⟩_φ - ⟨A⟩_φ²`. -/
theorem variance_eq_expect_sq_sub_sq {A : H →L[ℂ] H} (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    variance A φ = expectVal (A.comp A) φ - (expectVal A φ) ^ 2 := by
  have h1 : (variance A φ : ℂ) = ⟪centeredOp A φ φ, centeredOp A φ φ⟫_ℂ := by
    simp [variance, inner_self_eq_norm_sq_to_K]
  have h2 : ⟪centeredOp A φ φ, centeredOp A φ φ⟫_ℂ =
      ⟪φ, (A.comp A) φ⟫_ℂ - ((expectVal A φ : ℂ) ^ 2) := by
    change ⟪A φ - (expectVal A φ : ℂ) • φ, A φ - (expectVal A φ : ℂ) • φ⟫_ℂ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right]
    have hAA : ⟪A φ, A φ⟫_ℂ = ⟪φ, (A.comp A) φ⟫_ℂ := isSymmetric_inner hA φ (A φ)
    have hAφ : ⟪A φ, φ⟫_ℂ = (expectVal A φ : ℂ) := by
      rw [isSymmetric_inner hA φ φ, inner_self_eq_expectVal hA φ]
    have hφA : ⟪φ, A φ⟫_ℂ = (expectVal A φ : ℂ) := inner_self_eq_expectVal hA φ
    have hφφ : ⟪φ, φ⟫_ℂ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, hφ]
      simp
    rw [hAA, hAφ, hφA, hφφ, Complex.conj_ofReal]
    ring
  have hre := congrArg Complex.re (h1.trans h2)
  rw [Complex.ofReal_re, Complex.sub_re, ← Complex.ofReal_pow, Complex.ofReal_re] at hre
  exact hre

/-- For symmetric `A` and unit `φ`, `qCorr A B φ = ⟨φ, (A ∘ B) φ⟩ - ⟨A⟩_φ ⟨φ, B φ⟩`. -/
theorem qCorr_eq_inner_comp_sub {A B : H →L[ℂ] H} (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    qCorr A B φ = ⟪φ, (A.comp B) φ⟫_ℂ - (expectVal A φ : ℂ) * ⟪φ, B φ⟫_ℂ := by
  have hA' := centeredOp_isSymmetric hA φ
  unfold qCorr
  rw [isSymmetric_inner hA' φ (centeredOp B φ φ)]
  change ⟪φ, A (B φ - (expectVal B φ : ℂ) • φ) -
      (expectVal A φ : ℂ) • (B φ - (expectVal B φ : ℂ) • φ)⟫_ℂ = _
  rw [map_sub, map_smul, inner_sub_right, inner_sub_right, inner_smul_right, inner_smul_right,
    inner_sub_right, inner_smul_right]
  have hφA : ⟪φ, A φ⟫_ℂ = (expectVal A φ : ℂ) := inner_self_eq_expectVal hA φ
  have hφφ : ⟪φ, φ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hφ]
    simp
  rw [hφA, hφφ]
  simp only [ContinuousLinearMap.comp_apply]
  ring

/-- The commutator of two observables equals the commutator of their centered observables. -/
theorem commutator_eq_centered_commutator (A B : H →L[ℂ] H) (φ : H) :
    commutator A B = commutator (centeredOp A φ) (centeredOp B φ) := by
  ext x
  change A (B x) - B (A x) =
    (A (B x - (expectVal B φ : ℂ) • x) -
        (expectVal A φ : ℂ) • (B x - (expectVal B φ : ℂ) • x)) -
      (B (A x - (expectVal A φ : ℂ) • x) -
        (expectVal B φ : ℂ) • (A x - (expectVal A φ : ℂ) • x))
  rw [map_sub, map_smul, map_sub, map_smul, smul_sub, smul_sub, smul_smul, smul_smul,
    mul_comm (expectVal A φ : ℂ) (expectVal B φ : ℂ)]
  abel

/-- For symmetric `A, B`, the expectation of `[A, B]` equals `2 i Im C_φ(A, B)`. -/
theorem inner_commutator_eq_two_I_im_qCorr {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    ⟪φ, commutator A B φ⟫_ℂ = 2 * Complex.I * ((qCorr A B φ).im : ℂ) := by
  rw [commutator_eq_centered_commutator A B φ]
  change ⟪φ, centeredOp A φ (centeredOp B φ φ) - centeredOp B φ (centeredOp A φ φ)⟫_ℂ = _
  rw [inner_sub_right]
  have hA' := centeredOp_isSymmetric hA φ
  have hB' := centeredOp_isSymmetric hB φ
  have h1 : ⟪φ, centeredOp A φ (centeredOp B φ φ)⟫_ℂ = qCorr A B φ :=
    (isSymmetric_inner hA' φ (centeredOp B φ φ)).symm
  have h2 : ⟪φ, centeredOp B φ (centeredOp A φ φ)⟫_ℂ = starRingEnd ℂ (qCorr A B φ) := by
    rw [(isSymmetric_inner hB' φ (centeredOp A φ φ)).symm, ← inner_conj_symm]
    rfl
  rw [h1, h2]
  apply Complex.ext
  · simp
  · simp; ring

/-- The modulus of `⟨φ, [A, B] φ⟩` for symmetric `A, B` equals `2 |Im C_φ(A, B)|`. -/
theorem norm_inner_commutator_eq {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    ‖⟪φ, commutator A B φ⟫_ℂ‖ = 2 * |(qCorr A B φ).im| := by
  rw [inner_commutator_eq_two_I_im_qCorr hA hB φ]
  simp [Complex.norm_real]

/-- Compact Schrödinger–Robertson uncertainty relation: `Δ_φ A · Δ_φ B ≥ |C_φ(A, B)|`. -/
theorem schrodinger_robertson_stdDev (A B : H →L[ℂ] H) (φ : H) :
    ‖qCorr A B φ‖ ≤ stdDev A φ * stdDev B φ :=
  norm_inner_le_norm (centeredOp A φ φ) (centeredOp B φ φ)

/-- Squared Schrödinger–Robertson uncertainty relation:
`(Δ_φ A)² (Δ_φ B)² ≥ (Re C_φ(A, B))² + (Im C_φ(A, B))²`. -/
theorem schrodinger_robertson_variance (A B : H →L[ℂ] H) (φ : H) :
    (qCov A B φ) ^ 2 + ((qCorr A B φ).im) ^ 2 ≤ variance A φ * variance B φ := by
  have h := schrodinger_robertson_stdDev A B φ
  have hsq : ‖qCorr A B φ‖ ^ 2 ≤ (stdDev A φ * stdDev B φ) ^ 2 := by
    nlinarith [norm_nonneg (qCorr A B φ), stdDev_nonneg A φ, stdDev_nonneg B φ]
  have hnorm : ‖qCorr A B φ‖ ^ 2 = (qCov A B φ) ^ 2 + ((qCorr A B φ).im) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp [qCov, sq]
  rw [hnorm] at hsq
  simpa [variance_eq_stdDev_sq, mul_pow] using hsq

/-- Heisenberg–Robertson uncertainty relation: `Δ_φ A · Δ_φ B ≥ (1/2) |⟨φ, [A, B] φ⟩|`. -/
theorem heisenberg_robertson {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    (1 / 2 : ℝ) * ‖⟪φ, commutator A B φ⟫_ℂ‖ ≤ stdDev A φ * stdDev B φ := by
  rw [norm_inner_commutator_eq hA hB φ]
  have h1 : |(qCorr A B φ).im| ≤ ‖qCorr A B φ‖ := Complex.abs_im_le_norm (qCorr A B φ)
  have h2 : ‖qCorr A B φ‖ ≤ stdDev A φ * stdDev B φ := schrodinger_robertson_stdDev A B φ
  linarith

/-- If `φ` is a unit eigenvector of `B` with real eigenvalue `b`, then `⟨B⟩_φ = b`. -/
theorem eigenstate_expectVal {B : H →L[ℂ] H} {φ : H} {b : ℝ}
    (hφ : ‖φ‖ = 1) (heig : B φ = (b : ℂ) • φ) :
    expectVal B φ = b := by
  unfold expectVal
  rw [heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hφ]
  simp

/-- If `φ` is a unit eigenvector of `B` with real eigenvalue `b`, then `δ_φ B |φ⟩ = 0`. -/
theorem eigenstate_centered_eq_zero {B : H →L[ℂ] H} {φ : H} {b : ℝ}
    (hφ : ‖φ‖ = 1) (heig : B φ = (b : ℂ) • φ) :
    centeredOp B φ φ = 0 := by
  change B φ - (expectVal B φ : ℂ) • φ = 0
  rw [eigenstate_expectVal hφ heig, heig, sub_self]

/-- If `φ` is a unit eigenvector of `B` with real eigenvalue `b`, then `Δ_φ B = 0`. -/
theorem eigenstate_stdDev_eq_zero {B : H →L[ℂ] H} {φ : H} {b : ℝ}
    (hφ : ‖φ‖ = 1) (heig : B φ = (b : ℂ) • φ) :
    stdDev B φ = 0 := by
  simp [stdDev, eigenstate_centered_eq_zero hφ heig]

/-- If `φ` is a unit eigenvector of `B` with real eigenvalue `b`, then `(Δ_φ B)² = 0`. -/
theorem eigenstate_variance_eq_zero {B : H →L[ℂ] H} {φ : H} {b : ℝ}
    (hφ : ‖φ‖ = 1) (heig : B φ = (b : ℂ) • φ) :
    variance B φ = 0 := by
  simp [variance, eigenstate_centered_eq_zero hφ heig]

/-- If `φ` is a unit eigenvector of `B` and `A, B` are symmetric, then `⟨φ, [A, B] φ⟩ = 0`. -/
theorem eigenstate_commutator_eq_zero {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} {b : ℝ} (hφ : ‖φ‖ = 1) (heig : B φ = (b : ℂ) • φ) :
    ⟪φ, commutator A B φ⟫_ℂ = 0 := by
  rw [inner_commutator_eq_two_I_im_qCorr hA hB φ]
  simp [qCorr, eigenstate_centered_eq_zero hφ heig]

/-- The canonical Aharonov–Vaidman orthogonal unit vector `|φ_F^⊥⟩ = (Δ_φ F)⁻¹ δ_φ F |φ⟩`
(defined as `0` when `Δ_φ F = 0`). -/
def aharonovVaidmanVec (F : H →L[ℂ] H) (φ : H) : H :=
  ((stdDev F φ : ℂ)⁻¹) • centeredOp F φ φ

/-- The Aharonov–Vaidman vector is orthogonal to `φ` whenever `F` is symmetric and `‖φ‖ = 1`. -/
theorem inner_state_aharonovVaidmanVec {F : H →L[ℂ] H} (hF : (F : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    ⟪φ, aharonovVaidmanVec F φ⟫_ℂ = 0 := by
  simp [aharonovVaidmanVec, inner_smul_right, inner_state_centeredOp_eq_zero hF hφ]

/-- When `Δ_φ F > 0`, the Aharonov–Vaidman vector has unit norm. -/
theorem norm_aharonovVaidmanVec {F : H →L[ℂ] H} {φ : H} (hpos : 0 < stdDev F φ) :
    ‖aharonovVaidmanVec F φ‖ = 1 := by
  rw [aharonovVaidmanVec, norm_smul, norm_inv, Complex.norm_real,
    Real.norm_of_nonneg (le_of_lt hpos)]
  exact inv_mul_cancel₀ (ne_of_gt hpos)

/-- The Aharonov–Vaidman identity: `F |φ⟩ = ⟨F⟩_φ |φ⟩ + (Δ_φ F) |φ_F^⊥⟩`. -/
theorem aharonov_vaidman_identity (F : H →L[ℂ] H) (φ : H) :
    F φ = (expectVal F φ : ℂ) • φ + (stdDev F φ : ℂ) • aharonovVaidmanVec F φ := by
  by_cases h0 : stdDev F φ = 0
  · have hc : centeredOp F φ φ = 0 := norm_eq_zero.mp h0
    have hFφ : F φ = (expectVal F φ : ℂ) • φ := sub_eq_zero.mp hc
    simp [h0, hFφ]
  · rw [aharonovVaidmanVec, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_smul]
    change F φ = (expectVal F φ : ℂ) • φ + (F φ - (expectVal F φ : ℂ) • φ)
    abel

/-- The matrix element `⟨φ_F^⊥, F φ⟩` equals `Δ_φ F` for symmetric `F` and unit `φ`. -/
theorem inner_aharonovVaidmanVec_apply {F : H →L[ℂ] H} (hF : (F : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    ⟪aharonovVaidmanVec F φ, F φ⟫_ℂ = (stdDev F φ : ℂ) := by
  by_cases h0 : stdDev F φ = 0
  · simp [aharonovVaidmanVec, h0]
  · have hpos : 0 < stdDev F φ := lt_of_le_of_ne (stdDev_nonneg F φ) (Ne.symm h0)
    rw [aharonov_vaidman_identity F φ, inner_add_right, inner_smul_right, inner_smul_right]
    have horth : ⟪aharonovVaidmanVec F φ, φ⟫_ℂ = 0 := by
      rw [← inner_conj_symm, inner_state_aharonovVaidmanVec hF hφ, map_zero]
    rw [horth, inner_self_eq_norm_sq_to_K, norm_aharonovVaidmanVec hpos]
    simp

end QatlibQuantumInformation.Concepts.ObservableVariance
