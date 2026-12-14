module

public import QatlibQuantumInformation.Concepts.ObservableVariance.PureStateVariance
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# About Heisenberg Uncertainty Relation (Schrödinger 1930; Angelow–Batoni 1999)

Formalization of Erwin Schrödinger's 1930 Prussian Academy paper *Zum Heisenbergschen
Unschärfeprinzip* (as translated and annotated by A. Angelow and M.-C. Batoni,
`arXiv:quant-ph/9903100v3`), covering:

* **Annotation (Eqs. `1†`–`6†`)**: symmetrized quantum covariance `Cov[A, B]`, the 2×2
  covariance matrix `σ[A, B]`, the canonical determinant uncertainty relation
  `det(σ[A, B]) ≥ (1/4) |⟨[A, B]⟩|²`, phase-space rotation invariance of `det(σ[A, B])`
  and `|[A, B]|`, and an explicit qubit witness showing non-invariance of the bare
  Heisenberg variance product `Var[A] Var[B]`.
* **§1 (Eqs. `1`–`11` and pp. 5–6)**: operator product splitting into symmetric product and
  half-commutator (Eq. `4`), uncentered Cauchy–Schwarz bounds (Eqs. `7'`, `8`), real shifts
  leading to Schrödinger's full uncertainty relation (Eqs. `9`–`10`), specialization to
  canonically conjugate operators (Eq. `11`), vanishing covariance at Heisenberg saturation
  (p. 5), and covariance elimination by canonical-conjugate shifting `B ↦ B + ε A` (p. 6).
* **§2 (Eqs. `12`–`16`)**: free-particle Heisenberg evolution `q(t) = q₀ + (t/m) p₀`,
  exact variance expansion, optimal initial spread `(Δq₀)² = h t / (4 π m)` yielding the
  minimum later position spread `Δq = √(h t / (2 π m))` (Eq. `13`), and the relativistic
  Lorentz-contraction / time-dilation spread identity `Δq = √(1 - β²) √(h t / (2 π m))`
  (Eqs. `14`–`16`).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.SchrodingerUR30

open scoped ComplexOrder InnerProductSpace Matrix
open QatlibQuantumInformation.Concepts.ObservableVariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Symmetrized operator product `(A B + B A) / 2` (Eq. 4, Annotation p. 2). -/
def symmProduct (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 / 2 : ℝ) : ℂ) • (A.comp B + B.comp A)

/-- Half commutator `(A B - B A) / 2` (Eq. 4). -/
def halfCommutator (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 / 2 : ℝ) : ℂ) • commutator A B

/-- Eq. (4): decomposition of a product of two operators into its symmetric product and
half-commutator: `A B = (A B + B A)/2 + (A B - B A)/2`. -/
theorem operator_product_decomposition_eq4 (A B : H →L[ℂ] H) :
    A.comp B = symmProduct A B + halfCommutator A B := by
  ext x
  change A (B x) =
    ((1 / 2 : ℝ) : ℂ) • (A (B x) + B (A x)) + ((1 / 2 : ℝ) : ℂ) • (A (B x) - B (A x))
  rw [← smul_add]
  have h : (A (B x) + B (A x)) + (A (B x) - B (A x)) = (2 : ℂ) • A (B x) := by
    rw [two_smul]
    abel
  rw [h, smul_smul]
  have h1 : ((1 / 2 : ℝ) : ℂ) * (2 : ℂ) = 1 := by norm_num
  rw [h1, one_smul]

/-- The symmetrized product of two symmetric operators is symmetric (§1, property 3). -/
theorem symmProduct_isSymmetric {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) :
    ((symmProduct A B : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  change ⟪((1 / 2 : ℝ) : ℂ) • (A (B x) + B (A x)), y⟫_ℂ =
    ⟪x, ((1 / 2 : ℝ) : ℂ) • (A (B y) + B (A y))⟫_ℂ
  rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal, inner_add_left, inner_add_right]
  rw [isSymmetric_inner hA (B x) y, isSymmetric_inner hB x (A y)]
  rw [isSymmetric_inner hB (A x) y, isSymmetric_inner hA x (B y)]
  ring

/-- The expectation value of `A B` splits into real symmetric-product part and pure-imaginary
half-commutator part (§1, property 3 & Eq. 4). -/
theorem inner_comp_split {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    ⟪φ, (A.comp B) φ⟫_ℂ =
      (expectVal (symmProduct A B) φ : ℂ) + ⟪φ, halfCommutator A B φ⟫_ℂ := by
  have hdecomp := congrArg (fun T : H →L[ℂ] H => ⟪φ, T φ⟫_ℂ)
    (operator_product_decomposition_eq4 A B)
  change ⟪φ, (A.comp B) φ⟫_ℂ = ⟪φ, symmProduct A B φ + halfCommutator A B φ⟫_ℂ at hdecomp
  rw [inner_add_right, inner_self_eq_expectVal (symmProduct_isSymmetric hA hB) φ] at hdecomp
  exact hdecomp

/-- The expectation value of the half-commutator of two symmetric operators is purely imaginary
(§1, property 3). -/
theorem inner_halfCommutator_re_zero {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    (⟪φ, halfCommutator A B φ⟫_ℂ).re = 0 := by
  change (⟪φ, ((1 / 2 : ℝ) : ℂ) • commutator A B φ⟫_ℂ).re = 0
  rw [inner_smul_right, inner_commutator_eq_two_I_im_qCorr hA hB φ]
  simp

/-- The expectation value of `symmProduct A B` equals the real part of `⟨φ, A B φ⟩`. -/
theorem expectVal_symmProduct_eq_re {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    expectVal (symmProduct A B) φ = (⟪φ, (A.comp B) φ⟫_ℂ).re := by
  have h := congrArg Complex.re (inner_comp_split hA hB φ)
  rw [Complex.add_re, Complex.ofReal_re, inner_halfCommutator_re_zero hA hB φ, add_zero] at h
  exact h.symm

private theorem inner_self_eq_ofReal_norm_sq (v : H) :
    ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- Eq. (7'): uncentered Cauchy–Schwarz inequality `⟨A²⟩ ⟨B²⟩ ≥ |⟨A B⟩|²`. -/
theorem uncentered_schrodinger_eq7p {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    ‖⟪φ, (A.comp B) φ⟫_ℂ‖ ^ 2 ≤ expectVal (A.comp A) φ * expectVal (B.comp B) φ := by
  have hAB : ⟪A φ, B φ⟫_ℂ = ⟪φ, (A.comp B) φ⟫_ℂ := isSymmetric_inner hA φ (B φ)
  have hAnorm : expectVal (A.comp A) φ = ‖A φ‖ ^ 2 := by
    unfold expectVal
    rw [ContinuousLinearMap.comp_apply, ← isSymmetric_inner hA φ (A φ),
      inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  have hBnorm : expectVal (B.comp B) φ = ‖B φ‖ ^ 2 := by
    unfold expectVal
    rw [ContinuousLinearMap.comp_apply, ← isSymmetric_inner hB φ (B φ),
      inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  rw [hAnorm, hBnorm, ← hAB, ← mul_pow]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (A φ) (B φ)
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-- Eq. (8): uncentered Schrödinger decomposition
`⟨A²⟩ ⟨B²⟩ ≥ ⟨(A B + B A)/2⟩² + |⟨(A B - B A)/2⟩|²`. -/
theorem uncentered_schrodinger_eq8 {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    (expectVal (symmProduct A B) φ) ^ 2 + ‖⟪φ, halfCommutator A B φ⟫_ℂ‖ ^ 2 ≤
      expectVal (A.comp A) φ * expectVal (B.comp B) φ := by
  have hsplit := inner_comp_split hA hB φ
  have hre0 := inner_halfCommutator_re_zero hA hB φ
  have hnorm : ‖⟪φ, (A.comp B) φ⟫_ℂ‖ ^ 2 =
      (expectVal (symmProduct A B) φ) ^ 2 + ‖⟪φ, halfCommutator A B φ⟫_ℂ‖ ^ 2 := by
    rw [hsplit, Complex.sq_norm, Complex.sq_norm, Complex.normSq_apply, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, hre0,
      add_zero, zero_add, mul_zero, sq]
  rw [← hnorm]
  exact uncentered_schrodinger_eq7p hA hB φ

/-- Symmetrized quantum covariance `Cov[A, B] = ⟨(A B + B A)/2⟩ - ⟨A⟩ ⟨B⟩`
(Annotation Eq. `4†`, §1 Eq. `9`). -/
def symmCov (A B : H →L[ℂ] H) (φ : H) : ℝ :=
  expectVal (symmProduct A B) φ - expectVal A φ * expectVal B φ

/-- Equivalence between the expanded covariance `Eq. (4†)` and `Concepts.ObservableVariance.qCov`
for symmetric operators and a unit state `φ`. -/
theorem symmCov_eq_qCov {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    symmCov A B φ = qCov A B φ := by
  unfold symmCov qCov
  rw [qCorr_eq_inner_comp_sub hA hφ, inner_self_eq_expectVal hB φ,
    expectVal_symmProduct_eq_re hA hB φ]
  simp

/-- Equivalence between `Eq. (4†)` and the centralized symmetric product `Eq. (3†)` / `Eq. (10)`:
`Cov[A, B] = ⟨((A - ⟨A⟩)(B - ⟨B⟩) + (B - ⟨B⟩)(A - ⟨A⟩)) / 2⟩`. -/
theorem symmCov_eq_centered_eq3dag {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    symmCov A B φ = expectVal (symmProduct (centeredOp A φ) (centeredOp B φ)) φ := by
  rw [symmCov_eq_qCov hA hB hφ,
    expectVal_symmProduct_eq_re (centeredOp_isSymmetric hA φ) (centeredOp_isSymmetric hB φ) φ]
  have h1 : ⟪φ, ((centeredOp A φ).comp (centeredOp B φ)) φ⟫_ℂ = qCorr A B φ :=
    (isSymmetric_inner (centeredOp_isSymmetric hA φ) φ (centeredOp B φ φ)).symm
  rw [h1]
  rfl

/-- Symmetry of the quantum covariance: `Cov[B, A] = Cov[A, B]` (Annotation p. 1). -/
theorem symmCov_comm (A B : H →L[ℂ] H) (φ : H) :
    symmCov B A φ = symmCov A B φ := by
  unfold symmCov symmProduct
  rw [add_comm (B.comp A) (A.comp B), mul_comm (expectVal B φ)]

/-- Footnote `†††`: setting `B = A` recovers the variance `Cov[A, A] = Var[A]`. -/
theorem symmCov_self {A : H →L[ℂ] H} (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    symmCov A A φ = variance A φ := by
  rw [symmCov_eq_qCov hA hA hφ]
  unfold qCov qCorr variance
  rw [inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]

/-- Real-shift step (p. 4): applying Eq. (8) to `A - α I` and `B - β I` for arbitrary real
constants `α, β`. -/
theorem schrodinger_shifted_bound {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (φ : H) (α β : ℝ) :
    let A' := A - (α : ℂ) • ContinuousLinearMap.id ℂ H
    let B' := B - (β : ℂ) • ContinuousLinearMap.id ℂ H
    (expectVal (symmProduct A' B') φ) ^ 2 + ‖⟪φ, halfCommutator A B φ⟫_ℂ‖ ^ 2 ≤
      expectVal (A'.comp A') φ * expectVal (B'.comp B') φ := by
  intro A' B'
  have hA' : (A' : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    change ⟪A x - (α : ℂ) • x, y⟫_ℂ = ⟪x, A y - (α : ℂ) • y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      isSymmetric_inner hA x y, Complex.conj_ofReal]
  have hB' : (B' : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    change ⟪B x - (β : ℂ) • x, y⟫_ℂ = ⟪x, B y - (β : ℂ) • y⟫_ℂ
    rw [inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
      isSymmetric_inner hB x y, Complex.conj_ofReal]
  have hcomm : halfCommutator A' B' = halfCommutator A B := by
    ext x
    change ((1 / 2 : ℝ) : ℂ) •
        ((A (B x - (β : ℂ) • x) - (α : ℂ) • (B x - (β : ℂ) • x)) -
         (B (A x - (α : ℂ) • x) - (β : ℂ) • (A x - (α : ℂ) • x))) =
      ((1 / 2 : ℝ) : ℂ) • (A (B x) - B (A x))
    congr 1
    rw [map_sub, map_smul, map_sub, map_smul, smul_sub, smul_sub, smul_smul, smul_smul,
      mul_comm (α : ℂ)]
    abel
  rw [← hcomm]
  exact uncentered_schrodinger_eq8 hA' hB' φ

/-- Norm of the half-commutator expectation equals `(1/2) |⟨[A, B]⟩|`. -/
theorem norm_inner_halfCommutator_eq (A B : H →L[ℂ] H) (φ : H) :
    ‖⟪φ, halfCommutator A B φ⟫_ℂ‖ = (1 / 2 : ℝ) * ‖⟪φ, commutator A B φ⟫_ℂ‖ := by
  change ‖⟪φ, ((1 / 2 : ℝ) : ℂ) • commutator A B φ⟫_ℂ‖ = _
  rw [inner_smul_right, norm_mul, Complex.norm_real]
  norm_num

/-- Eq. (9): Schrödinger's complete uncertainty relation
`(ΔA)² (ΔB)² ≥ (⟨(AB + BA)/2⟩ - ⟨A⟩⟨B⟩)² + |⟨(AB - BA)/2⟩|²`. -/
theorem schrodinger_uncertainty_eq9 {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    (symmCov A B φ) ^ 2 + ‖⟪φ, halfCommutator A B φ⟫_ℂ‖ ^ 2 ≤
      variance A φ * variance B φ := by
  have hsr := schrodinger_robertson_variance A B φ
  rw [← symmCov_eq_qCov hA hB hφ] at hsr
  have him : ‖⟪φ, halfCommutator A B φ⟫_ℂ‖ = |(qCorr A B φ).im| := by
    rw [norm_inner_halfCommutator_eq, norm_inner_commutator_eq hA hB φ]
    ring
  rw [him, sq_abs]
  exact hsr

/-- Annotation Eq. (5†): the 2×2 symmetrized quantum covariance matrix `σ[A, B]`. -/
def covMatrix (A B : H →L[ℂ] H) (φ : H) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![variance A φ, symmCov A B φ; symmCov B A φ, variance B φ]

/-- Determinant of the 2×2 covariance matrix: `det(σ[A, B]) = Var[A] Var[B] - Cov[A, B]²`. -/
theorem covMatrix_det_eq (A B : H →L[ℂ] H) (φ : H) :
    Matrix.det (covMatrix A B φ) = variance A φ * variance B φ - (symmCov A B φ) ^ 2 := by
  unfold covMatrix
  rw [Matrix.det_fin_two_of, symmCov_comm B A φ, sq]

/-- Annotation Eq. (6†): canonical determinant form of Schrödinger's uncertainty principle,
`det(σ[A, B]) ≥ (1/4) |⟨[A, B]⟩|²`. -/
theorem schrodinger_canonical_det_eq6dag {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    (1 / 4 : ℝ) * ‖⟪φ, commutator A B φ⟫_ℂ‖ ^ 2 ≤ Matrix.det (covMatrix A B φ) := by
  rw [covMatrix_det_eq]
  have h9 := schrodinger_uncertainty_eq9 hA hB hφ
  rw [norm_inner_halfCommutator_eq, mul_pow] at h9
  linarith

/-- Phase-space rotation of `(A, B)` by angle `θ` (Annotation p. 2). -/
def phaseSpaceRotA (θ : ℝ) (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  ((Real.cos θ : ℝ) : ℂ) • A + ((Real.sin θ : ℝ) : ℂ) • B

/-- Second component of phase-space rotation of `(A, B)` by angle `θ` (Annotation p. 2). -/
def phaseSpaceRotB (θ : ℝ) (A B : H →L[ℂ] H) : H →L[ℂ] H :=
  ((-(Real.sin θ) : ℝ) : ℂ) • A + ((Real.cos θ : ℝ) : ℂ) • B

/-- Phase-space rotation preserves operator symmetry. -/
theorem phaseSpaceRotA_isSymmetric (θ : ℝ) {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) :
    ((phaseSpaceRotA θ A B : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  change ⟪((Real.cos θ : ℝ) : ℂ) • A x + ((Real.sin θ : ℝ) : ℂ) • B x, y⟫_ℂ =
    ⟪x, ((Real.cos θ : ℝ) : ℂ) • A y + ((Real.sin θ : ℝ) : ℂ) • B y⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal,
    isSymmetric_inner hA x y, isSymmetric_inner hB x y]

/-- Second component of phase-space rotation preserves operator symmetry. -/
theorem phaseSpaceRotB_isSymmetric (θ : ℝ) {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) :
    ((phaseSpaceRotB θ A B : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  change ⟪((-(Real.sin θ) : ℝ) : ℂ) • A x + ((Real.cos θ : ℝ) : ℂ) • B x, y⟫_ℂ =
    ⟪x, ((-(Real.sin θ) : ℝ) : ℂ) • A y + ((Real.cos θ : ℝ) : ℂ) • B y⟫_ℂ
  rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal,
    isSymmetric_inner hA x y, isSymmetric_inner hB x y]

/-- The commutator `[A, B]` is invariant under phase-space rotation `(A, B) ↦ (A', B')`. -/
theorem commutator_phaseSpaceRot (θ : ℝ) (A B : H →L[ℂ] H) :
    commutator (phaseSpaceRotA θ A B) (phaseSpaceRotB θ A B) = commutator A B := by
  ext x
  change (((Real.cos θ : ℝ) : ℂ) • A (((-(Real.sin θ) : ℝ) : ℂ) • A x + ((Real.cos θ : ℝ) : ℂ) • B x) +
      ((Real.sin θ : ℝ) : ℂ) • B (((-(Real.sin θ) : ℝ) : ℂ) • A x + ((Real.cos θ : ℝ) : ℂ) • B x)) -
    (((-(Real.sin θ) : ℝ) : ℂ) • A (((Real.cos θ : ℝ) : ℂ) • A x + ((Real.sin θ : ℝ) : ℂ) • B x) +
      ((Real.cos θ : ℝ) : ℂ) • B (((Real.cos θ : ℝ) : ℂ) • A x + ((Real.sin θ : ℝ) : ℂ) • B x)) =
    A (B x) - B (A x)
  simp only [map_add, map_smul, smul_add, smul_smul]
  have htrig : ((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) +
      ((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ) = 1 := by
    norm_cast
    simpa [sq] using Real.cos_sq_add_sin_sq θ
  have hstep :
      ((((Real.cos θ : ℝ) : ℂ) * ((-(Real.sin θ) : ℝ) : ℂ)) • A (A x) +
        (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) • A (B x) +
        ((((Real.sin θ : ℝ) : ℂ) * ((-(Real.sin θ) : ℝ) : ℂ)) • B (A x) +
          (((Real.sin θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) • B (B x))) -
      ((((-(Real.sin θ) : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) • A (A x) +
        (((-(Real.sin θ) : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) • A (B x) +
        ((((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ)) • B (A x) +
          (((Real.cos θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) • B (B x))) =
      (((Real.cos θ : ℝ) : ℂ) * ((Real.cos θ : ℝ) : ℂ) +
        ((Real.sin θ : ℝ) : ℂ) * ((Real.sin θ : ℝ) : ℂ)) • (A (B x) - B (A x)) := by
    simp only [Complex.ofReal_neg, neg_mul, mul_neg, neg_smul, smul_sub, add_smul,
      mul_comm ((Real.sin θ : ℝ) : ℂ) ((Real.cos θ : ℝ) : ℂ)]
    abel
  rw [hstep, htrig, one_smul]

/-- Helper: variance of a real linear combination `a A + b B`. -/
theorem variance_linear_comb (a b : ℝ) {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    variance ((a : ℂ) • A + (b : ℂ) • B) φ =
      a ^ 2 * variance A φ + 2 * a * b * symmCov A B φ + b ^ 2 * variance B φ := by
  rw [symmCov_eq_qCov hA hB hφ]
  unfold variance qCov qCorr
  rw [centeredOp_add, centeredOp_smul_real, centeredOp_smul_real]
  change ‖(a : ℂ) • centeredOp A φ φ + (b : ℂ) • centeredOp B φ φ‖ ^ 2 = _
  have hnorm : ((‖(a : ℂ) • centeredOp A φ φ + (b : ℂ) • centeredOp B φ φ‖ ^ 2 : ℝ) : ℂ) =
      ⟪(a : ℂ) • centeredOp A φ φ + (b : ℂ) • centeredOp B φ φ,
        (a : ℂ) • centeredOp A φ φ + (b : ℂ) • centeredOp B φ φ⟫_ℂ :=
    (inner_self_eq_ofReal_norm_sq _).symm
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.conj_ofReal,
    inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at hnorm
  have hconj : ⟪centeredOp B φ φ, centeredOp A φ φ⟫_ℂ =
      starRingEnd ℂ ⟪centeredOp A φ φ, centeredOp B φ φ⟫_ℂ :=
    (inner_conj_symm _ _).symm
  rw [hconj] at hnorm
  have hre := congrArg Complex.re hnorm
  simp only [Complex.ofReal_re, Complex.add_re, Complex.mul_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, zero_mul, sub_zero] at hre
  nlinarith

/-- Helper: covariance of two real linear combinations `a A + b B` and `c A + d B`. -/
theorem symmCov_linear_comb (a b c d : ℝ) {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    symmCov ((a : ℂ) • A + (b : ℂ) • B) ((c : ℂ) • A + (d : ℂ) • B) φ =
      a * c * variance A φ + (a * d + b * c) * symmCov A B φ + b * d * variance B φ := by
  have hAB1 : (((a : ℂ) • A + (b : ℂ) • B : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    change ⟪(a : ℂ) • A x + (b : ℂ) • B x, y⟫_ℂ = ⟪x, (a : ℂ) • A y + (b : ℂ) • B y⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal,
      isSymmetric_inner hA x y, isSymmetric_inner hB x y]
  have hAB2 : (((c : ℂ) • A + (d : ℂ) • B : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    change ⟪(c : ℂ) • A x + (d : ℂ) • B x, y⟫_ℂ = ⟪x, (c : ℂ) • A y + (d : ℂ) • B y⟫_ℂ
    rw [inner_add_left, inner_add_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, Complex.conj_ofReal, Complex.conj_ofReal,
      isSymmetric_inner hA x y, isSymmetric_inner hB x y]
  rw [symmCov_eq_qCov hAB1 hAB2 hφ, symmCov_eq_qCov hA hB hφ]
  unfold qCov qCorr variance
  rw [centeredOp_add, centeredOp_add, centeredOp_smul_real, centeredOp_smul_real,
    centeredOp_smul_real, centeredOp_smul_real]
  change (⟪(a : ℂ) • centeredOp A φ φ + (b : ℂ) • centeredOp B φ φ,
    (c : ℂ) • centeredOp A φ φ + (d : ℂ) • centeredOp B φ φ⟫_ℂ).re = _
  rw [inner_add_left, inner_add_right, inner_add_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    Complex.conj_ofReal, Complex.conj_ofReal,
    inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq]
  have hconj : ⟪centeredOp B φ φ, centeredOp A φ φ⟫_ℂ =
      starRingEnd ℂ ⟪centeredOp A φ φ, centeredOp B φ φ⟫_ℂ :=
    (inner_conj_symm _ _).symm
  rw [hconj]
  simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.conj_re, Complex.conj_im, zero_mul, sub_zero]
  ring

/-- Annotation p. 2: `det(σ[A, B])` is strictly invariant under phase-space rotations
`(A, B) ↦ (cos θ A + sin θ B, -sin θ A + cos θ B)`. -/
theorem covMatrix_det_phaseSpaceRot_invariant (θ : ℝ) {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    Matrix.det (covMatrix (phaseSpaceRotA θ A B) (phaseSpaceRotB θ A B) φ) =
      Matrix.det (covMatrix A B φ) := by
  rw [covMatrix_det_eq, covMatrix_det_eq]
  unfold phaseSpaceRotA phaseSpaceRotB
  rw [variance_linear_comb (Real.cos θ) (Real.sin θ) hA hB hφ,
    variance_linear_comb (-(Real.sin θ)) (Real.cos θ) hA hB hφ,
    symmCov_linear_comb (Real.cos θ) (Real.sin θ) (-(Real.sin θ)) (Real.cos θ) hA hB hφ]
  have htrig : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hfac :
      (Real.cos θ ^ 2 * variance A φ + 2 * Real.cos θ * Real.sin θ * symmCov A B φ +
          Real.sin θ ^ 2 * variance B φ) *
        ((-Real.sin θ) ^ 2 * variance A φ + 2 * -Real.sin θ * Real.cos θ * symmCov A B φ +
          Real.cos θ ^ 2 * variance B φ) -
      (Real.cos θ * -Real.sin θ * variance A φ +
          (Real.cos θ * Real.cos θ + Real.sin θ * -Real.sin θ) * symmCov A B φ +
          Real.sin θ * Real.cos θ * variance B φ) ^ 2 =
      (Real.cos θ ^ 2 + Real.sin θ ^ 2) ^ 2 *
        (variance A φ * variance B φ - symmCov A B φ ^ 2) := by
    ring
  rw [hfac, htrig]
  ring

/-- Annotation p. 2 contrast: unlike `det(σ[A, B])`, the bare Heisenberg variance product
`Var[A] Var[B]` is NOT invariant under phase-space rotation. Explicitly witnessed on `ℂ²`
with `A = diag(1, -1)` (`σ_z`), `B = [[0, 1], [1, 0]]` (`σ_x`), state `|0⟩`, and `θ = π/4`. -/
theorem heisenberg_product_not_rotation_invariant :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (φ : EuclideanSpace ℂ (Fin 2)) (θ : ℝ),
      (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric ∧
      (B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric ∧
      ‖φ‖ = 1 ∧
      variance (phaseSpaceRotA θ A B) φ * variance (phaseSpaceRotB θ A B) φ ≠
        variance A φ * variance B φ := by
  let σzLin : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![v 0, -v 1]
      map_add' := fun u v => by
        ext i
        fin_cases i
        · simp
        · simp [add_comm]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let σxLin : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![v 1, v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := σzLin.toContinuousLinearMap
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := σxLin.toContinuousLinearMap
  let φ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), 0]
  have hA : (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric := by
    intro x y
    simp [A, σzLin, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hB : (B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric := by
    intro x y
    simp [B, σxLin, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hφ : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [φ, Fin.sum_univ_two]
    nlinarith [norm_nonneg φ]
  have hAφ : A φ = ((1 : ℝ) : ℂ) • φ := by
    ext i
    fin_cases i <;> simp [A, σzLin, φ]
  have hvarA : variance A φ = 0 := eigenstate_variance_eq_zero hφ hAφ
  have hBφ : expectVal B φ = 0 := by
    simp [expectVal, B, σxLin, φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
  have hvarB : variance B φ = 1 := by
    unfold variance centeredOp
    rw [hBφ]
    change ‖B φ - ((0 : ℝ) : ℂ) • φ‖ ^ 2 = 1
    simp only [Complex.ofReal_zero, zero_smul, sub_zero]
    rw [EuclideanSpace.norm_sq_eq]
    simp [B, σxLin, φ, Fin.sum_univ_two]
  have hcov : symmCov A B φ = 0 := by
    rw [symmCov_eq_qCov hA hB hφ]
    have hc : centeredOp A φ φ = 0 := eigenstate_centered_eq_zero hφ hAφ
    simp [qCov, qCorr, hc]
  refine ⟨A, B, φ, Real.pi / 4, hA, hB, hφ, ?_⟩
  rw [phaseSpaceRotA, phaseSpaceRotB,
    variance_linear_comb (Real.cos (Real.pi / 4)) (Real.sin (Real.pi / 4)) hA hB hφ,
    variance_linear_comb (-(Real.sin (Real.pi / 4))) (Real.cos (Real.pi / 4)) hA hB hφ,
    hvarA, hvarB, hcov]
  rw [Real.cos_pi_div_four, Real.sin_pi_div_four]
  norm_num

/-- Canonical commutation relation `[A, B] = (h / (2 π i)) I` (Eq. 11 preamble). -/
def CanonicalConjugate (h : ℝ) (A B : H →L[ℂ] H) : Prop :=
  commutator A B = (((h / (2 * Real.pi)) : ℝ) : ℂ) • ((-Complex.I) • ContinuousLinearMap.id ℂ H)

/-- Expectation norm of the commutator for canonically conjugate operators on a unit state. -/
theorem norm_inner_commutator_canonical {h : ℝ} (hh : 0 ≤ h) {A B : H →L[ℂ] H}
    (hcc : CanonicalConjugate h A B) {φ : H} (hφ : ‖φ‖ = 1) :
    ‖⟪φ, commutator A B φ⟫_ℂ‖ = h / (2 * Real.pi) := by
  rw [hcc]
  change ‖⟪φ, (((h / (2 * Real.pi)) : ℝ) : ℂ) • ((-Complex.I) • φ)⟫_ℂ‖ = _
  rw [inner_smul_right, inner_smul_right, inner_self_eq_ofReal_norm_sq, hφ, one_pow,
    Complex.ofReal_one, mul_one, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    norm_neg, Complex.norm_I, mul_one]
  exact abs_of_nonneg (div_nonneg hh (by positivity))

/-- Eq. (11): Heisenberg uncertainty inequality `ΔA · ΔB ≥ h / (4 π)` for canonically conjugate
operators. -/
theorem heisenberg_canonical_eq11 {h : ℝ} (hh : 0 ≤ h) {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hcc : CanonicalConjugate h A B) {φ : H} (hφ : ‖φ‖ = 1) :
    h / (4 * Real.pi) ≤ stdDev A φ * stdDev B φ := by
  have hr := heisenberg_robertson hA hB φ
  rw [norm_inner_commutator_canonical hh hcc hφ] at hr
  have hhalf : (1 / 2 : ℝ) * (h / (2 * Real.pi)) = h / (4 * Real.pi) := by ring
  linarith

/-- §1 p. 5 saturation corollary (used in §2): if a state achieves the Heisenberg minimum
`ΔA · ΔB = h / (4 π)` for canonically conjugate `A, B`, then the symmetrized covariance
necessarily vanishes: `Cov[A, B] = 0`. -/
theorem heisenberg_saturation_implies_cov_zero {h : ℝ} (hh : 0 ≤ h) {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hcc : CanonicalConjugate h A B) {φ : H} (hφ : ‖φ‖ = 1)
    (hsat : stdDev A φ * stdDev B φ = h / (4 * Real.pi)) :
    symmCov A B φ = 0 := by
  have hdet := schrodinger_canonical_det_eq6dag hA hB hφ
  rw [covMatrix_det_eq, norm_inner_commutator_canonical hh hcc hφ] at hdet
  have hprod : variance A φ * variance B φ = (h / (4 * Real.pi)) ^ 2 := by
    rw [variance_eq_stdDev_sq, variance_eq_stdDev_sq, ← mul_pow, hsat]
  rw [hprod] at hdet
  have hq : (1 / 4 : ℝ) * (h / (2 * Real.pi)) ^ 2 = (h / (4 * Real.pi)) ^ 2 := by ring
  have hsq : (symmCov A B φ) ^ 2 ≤ 0 := by linarith
  exact sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))

/-- §1 p. 6: shifting `B ↦ B + ε A` leaves the commutator `[A, B]` invariant. -/
theorem commutator_shift_right (ε : ℝ) (A B : H →L[ℂ] H) :
    commutator A (B + (ε : ℂ) • A) = commutator A B := by
  ext x
  change A (B x + (ε : ℂ) • A x) - (B (A x) + (ε : ℂ) • A (A x)) = A (B x) - B (A x)
  rw [map_add, map_smul]
  abel

/-- §1 p. 6: shifting `A ↦ A + ε B` leaves the commutator `[A, B]` invariant. -/
theorem commutator_shift_left (ε : ℝ) (A B : H →L[ℂ] H) :
    commutator (A + (ε : ℂ) • B) B = commutator A B := by
  ext x
  change (A (B x) + (ε : ℂ) • B (B x)) - B (A x + (ε : ℂ) • B x) = A (B x) - B (A x)
  rw [map_add, map_smul]
  abel

/-- §1 p. 6: shifting `B ↦ B + ε A` shifts the covariance by `ε (ΔA)²`. -/
theorem symmCov_shift_right (ε : ℝ) {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    symmCov A (B + (ε : ℂ) • A) φ = symmCov A B φ + ε * variance A φ := by
  have h1 : A = ((1 : ℝ) : ℂ) • A + ((0 : ℝ) : ℂ) • B := by simp
  have h2 : B + (ε : ℂ) • A = (ε : ℂ) • A + ((1 : ℝ) : ℂ) • B := by simp [add_comm]
  rw [h2]
  conv_lhs => arg 1; rw [h1]
  rw [symmCov_linear_comb 1 0 ε 1 hA hB hφ]
  ring

/-- §1 p. 6: shifting `A ↦ A + ε B` shifts the covariance by `ε (ΔB)²`. -/
theorem symmCov_shift_left (ε : ℝ) {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    symmCov (A + (ε : ℂ) • B) B φ = symmCov A B φ + ε * variance B φ := by
  rw [symmCov_comm, symmCov_shift_right ε hB hA hφ, symmCov_comm]

/-- §1 p. 6: whenever `ΔA ≠ 0`, one can choose `ε = -Cov[A, B] / (ΔA)²` so that
`B' = B + ε A` remains canonically conjugate to `A` and has zero covariance with `A` in `φ`. -/
theorem exists_canonical_shift_zero_cov {h : ℝ} {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hcc : CanonicalConjugate h A B) {φ : H} (hφ : ‖φ‖ = 1) (hvar : variance A φ ≠ 0) :
    ∃ ε : ℝ, CanonicalConjugate h A (B + (ε : ℂ) • A) ∧
      symmCov A (B + (ε : ℂ) • A) φ = 0 := by
  refine ⟨-(symmCov A B φ) / variance A φ, ?_, ?_⟩
  · unfold CanonicalConjugate
    rw [commutator_shift_right]
    exact hcc
  · rw [symmCov_shift_right _ hA hB hφ, div_mul_cancel₀ _ hvar]
    ring

/-- §2 p. 6: Heisenberg-picture position operator `q(t) = q₀ + (t/m) p₀` of a free particle. -/
def freePosition (q₀ p₀ : H →L[ℂ] H) (t m : ℝ) : H →L[ℂ] H :=
  q₀ + ((t / m : ℝ) : ℂ) • p₀

/-- §2 p. 7: exact variance expansion of the free-particle position operator at time `t`,
`(Δq(t))² = (Δq₀)² + (2 t / m) Cov[q₀, p₀] + (t² / m²) (Δp₀)²`. -/
theorem freePosition_variance_expansion {q₀ p₀ : H →L[ℂ] H}
    (hq : (q₀ : H →ₗ[ℂ] H).IsSymmetric) (hp : (p₀ : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) (t m : ℝ) :
    variance (freePosition q₀ p₀ t m) φ =
      variance q₀ φ + (2 * t / m) * symmCov q₀ p₀ φ + (t / m) ^ 2 * variance p₀ φ := by
  have h1 : freePosition q₀ p₀ t m = ((1 : ℝ) : ℂ) • q₀ + ((t / m : ℝ) : ℂ) • p₀ := by
    simp [freePosition]
  rw [h1, variance_linear_comb 1 (t / m) hq hp hφ]
  ring

/-- §2 p. 7: under minimal initial uncertainty `Δq₀ Δp₀ = h / (4 π)` (Eq. 12), the covariance
term vanishes and `(Δq(t))² = (Δq₀)² + (h / (4 π))² (t / m)² / (Δq₀)²`. -/
theorem freePosition_variance_optimal_init {h t m : ℝ} (hh : 0 ≤ h)
    {q₀ p₀ : H →L[ℂ] H}
    (hq : (q₀ : H →ₗ[ℂ] H).IsSymmetric) (hp : (p₀ : H →ₗ[ℂ] H).IsSymmetric)
    (hcc : CanonicalConjugate h q₀ p₀) {φ : H} (hφ : ‖φ‖ = 1)
    (hsat : stdDev q₀ φ * stdDev p₀ φ = h / (4 * Real.pi)) (hqpos : 0 < variance q₀ φ) :
    variance (freePosition q₀ p₀ t m) φ =
      variance q₀ φ + (h / (4 * Real.pi)) ^ 2 * (t / m) ^ 2 / variance q₀ φ := by
  rw [freePosition_variance_expansion hq hp hφ t m,
    heisenberg_saturation_implies_cov_zero hh hq hp hcc hφ hsat]
  have hprod : variance q₀ φ * variance p₀ φ = (h / (4 * Real.pi)) ^ 2 := by
    rw [variance_eq_stdDev_sq, variance_eq_stdDev_sq, ← mul_pow, hsat]
  have hvp : variance p₀ φ = (h / (4 * Real.pi)) ^ 2 / variance q₀ φ :=
    eq_div_of_mul_eq (ne_of_gt hqpos) (by linarith)
  rw [hvp]
  ring

/-- §2 Eq. (13): minimum achievable position spread at time `t` for an optimally prepared free
particle of mass `m`: `Δq(t) ≥ √(h t / (2 π m))`, with equality iff `(Δq₀)² = h t / (4 π m)`. -/
theorem freePosition_min_spread_eq13 {h t m : ℝ} (hh : 0 < h) (ht : 0 < t) (hm : 0 < m)
    {q₀ p₀ : H →L[ℂ] H}
    (hq : (q₀ : H →ₗ[ℂ] H).IsSymmetric) (hp : (p₀ : H →ₗ[ℂ] H).IsSymmetric)
    (hcc : CanonicalConjugate h q₀ p₀) {φ : H} (hφ : ‖φ‖ = 1)
    (hsat : stdDev q₀ φ * stdDev p₀ φ = h / (4 * Real.pi)) (hqpos : 0 < variance q₀ φ) :
    Real.sqrt (h * t / (2 * Real.pi * m)) ≤ stdDev (freePosition q₀ p₀ t m) φ ∧
    (stdDev (freePosition q₀ p₀ t m) φ = Real.sqrt (h * t / (2 * Real.pi * m)) ↔
      variance q₀ φ = h * t / (4 * Real.pi * m)) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hexp := freePosition_variance_optimal_init (t := t) (m := m) hh.le hq hp hcc hφ hsat hqpos
  have hdiff : variance (freePosition q₀ p₀ t m) φ - h * t / (2 * Real.pi * m) =
      (variance q₀ φ - h * t / (4 * Real.pi * m)) ^ 2 / variance q₀ φ := by
    rw [hexp]
    field_simp [ne_of_gt hqpos, ne_of_gt hpi, ne_of_gt hm]
    ring
  have hvar_ge : h * t / (2 * Real.pi * m) ≤ variance (freePosition q₀ p₀ t m) φ := by
    have hnn : 0 ≤ (variance q₀ φ - h * t / (4 * Real.pi * m)) ^ 2 / variance q₀ φ :=
      div_nonneg (sq_nonneg _) hqpos.le
    linarith
  have hstd : Real.sqrt (h * t / (2 * Real.pi * m)) ≤ stdDev (freePosition q₀ p₀ t m) φ := by
    have h1 := Real.sqrt_le_sqrt hvar_ge
    rwa [variance_eq_stdDev_sq, Real.sqrt_sq (stdDev_nonneg _ _)] at h1
  refine ⟨hstd, ?_⟩
  constructor
  · intro heq
    have hsq : variance (freePosition q₀ p₀ t m) φ = h * t / (2 * Real.pi * m) := by
      rw [variance_eq_stdDev_sq, heq, Real.sq_sqrt (by positivity)]
    have hzero : (variance q₀ φ - h * t / (4 * Real.pi * m)) ^ 2 / variance q₀ φ = 0 := by
      linarith
    have hnum : (variance q₀ φ - h * t / (4 * Real.pi * m)) ^ 2 = 0 :=
      (div_eq_zero_iff.mp hzero).resolve_right (ne_of_gt hqpos)
    linarith [sq_eq_zero_iff.mp hnum]
  · intro hopt
    have hsq : variance (freePosition q₀ p₀ t m) φ = h * t / (2 * Real.pi * m) := by
      rw [hopt] at hdiff
      simp only [sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div] at hdiff
      linarith
    rw [← Real.sqrt_sq (stdDev_nonneg (freePosition q₀ p₀ t m) φ), ← variance_eq_stdDev_sq, hsq]

/-- §2 p. 7: at the optimal initial width `(Δq₀)² = h t / (4 π m)`, the later variance is
exactly twice the initial variance: `(Δq(t))² = 2 (Δq₀)²`. -/
theorem freePosition_optimal_variance_double {h t m : ℝ} (hh : 0 < h) (ht : 0 < t) (hm : 0 < m)
    {q₀ p₀ : H →L[ℂ] H}
    (hq : (q₀ : H →ₗ[ℂ] H).IsSymmetric) (hp : (p₀ : H →ₗ[ℂ] H).IsSymmetric)
    (hcc : CanonicalConjugate h q₀ p₀) {φ : H} (hφ : ‖φ‖ = 1)
    (hsat : stdDev q₀ φ * stdDev p₀ φ = h / (4 * Real.pi))
    (hopt : variance q₀ φ = h * t / (4 * Real.pi * m)) :
    variance (freePosition q₀ p₀ t m) φ = 2 * variance q₀ φ := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hqpos : 0 < variance q₀ φ := by rw [hopt]; positivity
  rw [freePosition_variance_optimal_init (t := t) (m := m) hh.le hq hp hcc hφ hsat hqpos, hopt]
  field_simp [ne_of_gt hpi, ne_of_gt hm, ne_of_gt hh, ne_of_gt ht]
  ring

/-- §2 Eqs. (14)–(16): relativistic Lorentz contraction and time dilation of the minimal
position spread. With rest-frame spread `(Δq)_r = √(h t_r / (2 π m_r))` (Eq. 14), dilated
observer time `t = t_r / √(1 - β²)` (Eq. 15), and relativistic mass `m = m_r / √(1 - β²)`,
the Lorentz-contracted spread satisfies `√(1 - β²) (Δq)_r = √(1 - β²) √(h t / (2 π m))`
(Eq. 16). -/
theorem relativistic_min_spread_eq16 {h t_r m_r β : ℝ}
    (hmr : 0 < m_r) (hβ : β ^ 2 < 1) :
    let γInv := Real.sqrt (1 - β ^ 2)
    let t := t_r / γInv
    let m := m_r / γInv
    let dq_r := Real.sqrt (h * t_r / (2 * Real.pi * m_r))
    γInv * dq_r = γInv * Real.sqrt (h * t / (2 * Real.pi * m)) ∧
    γInv * dq_r ≤ dq_r := by
  intro γInv t m dq_r
  have hγpos : 0 < γInv := Real.sqrt_pos.mpr (by linarith)
  have hγle : γInv ≤ 1 := by
    have : 1 - β ^ 2 ≤ 1 := by nlinarith [sq_nonneg β]
    simpa [γInv] using Real.sqrt_le_sqrt this
  have hratio : h * t / (2 * Real.pi * m) = h * t_r / (2 * Real.pi * m_r) := by
    simp only [t, m]
    field_simp [ne_of_gt hγpos, ne_of_gt hmr, ne_of_gt Real.pi_pos]
  refine ⟨by rw [hratio], ?_⟩
  have hdq_nn : 0 ≤ dq_r := Real.sqrt_nonneg _
  nlinarith

end QatlibQuantumInformation.Papers.SchrodingerUR30
