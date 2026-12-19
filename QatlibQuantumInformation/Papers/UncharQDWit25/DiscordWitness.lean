module

public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import QatlibQuantumInformation.Papers.TwoQuditGD24.BlochGeometricDiscord

@[expose] public section

/-!
# Quantum discord witness with uncharacterized devices: covariance determinants

Formalization of Secs. II–IV of:
Rong Wang, Yao Yao, Zhen-Qiang Yin,
*Quantum Discord Witness With Uncharacterized Devices*,
`arXiv:2303.11167v3` (DOI `10.1103/hht6-mvyz`).

## Main results
1. **Covariance factorization (Eqs. (4)–(6), (12)–(13))**: for Hermitian observables `A_x`, `B_y`
   with coefficients `coeff` in traceless Hermitian bases, the covariance
   `Q_xy = ⟨A_x ⊗ B_y⟩ - ⟨A_x⟩⟨B_y⟩` equals `α_xᵀ Ŝ β_y` with `Ŝ = T - tᴬ (tᴮ)ᵀ`
   (`covQ_eq_shat`), and the covariance matrix is `vecMat * Ŝ * vecMatᵀ` (`Qmat_apply`).
2. **Two-qubit cross-product form (Eq. (7))**:
   `witness = (α₀ ⨯₃ α₁) ⬝ᵥ ((Ŝ *ᵥ β₀) ⨯₃ (Ŝ *ᵥ β₁))` (`witness_eq_cross_dot_cross`).
3. **Vanishing on classical-quantum states (Sec. III Eq. (9), Sec. IV Eqs. (15)–(17))**: for
   `χ = ∑ i, p i • (|i⟩⟨i| ⊗ ρ i)` the matrix `Ŝ_χ = ∑ i, p i • u i (v i - tᴮ)ᵀ` (`shat_cqState`),
   so every covariance determinant with at least `d₁` measurements vanishes
   (`det_Qmat_eq_zero_of_cqState`, also up to a local unitary on `A` in
   `det_Qmat_eq_zero_of_cqState_conj_unitary`); the covariance matrix is unchanged by local
   unitaries on `A` (`Qmat_conj_unitary`).

Bob-classical states, the two-qubit symmetric case and the boundary erratum `e001` are treated in
`QatlibQuantumInformation.Papers.UncharQDWit25.BobClassical`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.UncharQDWit25

open scoped BigOperators ComplexOrder Matrix Kronecker

open QatlibQuantumInformation.Papers.TwoQuditGD24

section Framework

variable {d d₁ d₂ m n q : ℕ}

theorem trace_eq_sum_diag {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) :
    M.trace = ∑ i, M i i := rfl

theorem trace_im_eq_zero_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.IsHermitian) : M.trace.im = 0 := by
  simpa [Matrix.one_mul] using trace_mul_hermitian_im_zero 1 M (by simp [Matrix.IsHermitian]) hM

theorem trace_m_eq_one {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : MState ι) : ρ.m.trace = 1 := by
  have h := ρ.tr
  rw [HermitianMat.trace_eq_re_trace] at h
  apply Complex.ext
  · exact h
  · exact trace_im_eq_zero_of_hermitian ρ.Hermitian

theorem im_diag_eq_zero_of_hermitian {ι : Type*} [Fintype ι] [DecidableEq ι]
    {A : Matrix ι ι ℂ} (hA : A.IsHermitian) (i : ι) : (A i i).im = 0 :=
  RCLike.conj_eq_iff_im.mp (by simpa only [RCLike.star_def] using hA.apply i i)

/-- Coefficient `α_i = Re Tr(A Υ_i) / 2` of a Hermitian operator `A` in the traceless Hermitian basis. -/
def coeff (B : TracelessHermBasis d) (A : Matrix (Fin d) (Fin d) ℂ) (i : Fin (d ^ 2 - 1)) : ℝ :=
  (((A * B.op i).trace : ℂ).re) / (2 : ℝ)

/-- Every Hermitian operator is `A = (Tr A / d) • 1 + ∑ i, coeff B A i • Υ_i`. -/
theorem hermitian_expansion (B : TracelessHermBasis d) (hd : 2 ≤ d) {A : Matrix (Fin d) (Fin d) ℂ}
    (hA : A.IsHermitian) :
    A = (A.trace / ((d : ℝ) : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      ∑ i, ((coeff B A i : ℂ) • B.op i) := by
  have hcast : ((d : ℝ) : ℂ) = (d : ℂ) := by simp
  rw [hcast]
  refine (B.basis_complete hd A).trans (congrArg₂ (· + ·) rfl (Finset.sum_congr rfl fun i _ => ?_))
  have him : ((A * B.op i).trace).im = 0 := trace_mul_hermitian_im_zero _ _ hA (B.isHermitian i)
  have hre : ((A * B.op i).trace : ℂ) = (((A * B.op i).trace).re : ℝ) := by
    apply Complex.ext
    · exact Complex.ofReal_re _
    · simpa using him
  simp only [coeff]
  conv_lhs => rw [hre]
  push_cast
  ring_nf

/-- Raw marginal coefficient `tᴬ_i = Re Tr(ρ_A Υ_i)`. -/
def margA (B₁ : TracelessHermBasis d₁) (ρ : MState (Fin d₁ × Fin d₂)) : Fin (d₁ ^ 2 - 1) → ℝ :=
  fun i => (ρ.traceRight.m * B₁.op i).trace.re

/-- Raw marginal coefficient `tᴮ_j = Re Tr(ρ_B Υ_j)`. -/
def margB (B₂ : TracelessHermBasis d₂) (ρ : MState (Fin d₁ × Fin d₂)) : Fin (d₂ ^ 2 - 1) → ℝ :=
  fun j => (ρ.traceLeft.m * B₂.op j).trace.re

/-- `Ŝ = T - tᴬ (tᴮ)ᵀ` in trace normalization (Eqs. (6) and (13)). -/
def shat (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂) (ρ : MState (Fin d₁ × Fin d₂)) :
    Matrix (Fin (d₁ ^ 2 - 1)) (Fin (d₂ ^ 2 - 1)) ℝ :=
  corrMat B₁ B₂ ρ -
    (Matrix.of fun i (_ : Fin 1) => margA B₁ ρ i) * (Matrix.of fun (_ : Fin 1) j => margB B₂ ρ j)

theorem shat_apply (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) (i : Fin (d₁ ^ 2 - 1)) (j : Fin (d₂ ^ 2 - 1)) :
    shat B₁ B₂ ρ i j = corrMat B₁ B₂ ρ i j - margA B₁ ρ i * margB B₂ ρ j := by
  simp [shat, Matrix.mul_apply]

theorem margA_eq (B₁ : TracelessHermBasis d₁) (ρ : MState (Fin d₁ × Fin d₂)) (i : Fin (d₁ ^ 2 - 1)) :
    margA B₁ ρ i = (ρ.m * (B₁.op i ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))).trace.re := by
  rw [margA, trace_mul_kron_one_right]

theorem margB_eq (B₂ : TracelessHermBasis d₂) (ρ : MState (Fin d₁ × Fin d₂)) (j : Fin (d₂ ^ 2 - 1)) :
    margB B₂ ρ j = (ρ.m * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B₂.op j)).trace.re := by
  rw [margB, trace_mul_one_kron_left]

theorem kronecker_sum_left {n : ℕ} (f : Fin n → Matrix (Fin d₁) (Fin d₁) ℂ)
    (Y : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (∑ i, f i) ⊗ₖ Y = ∑ i, f i ⊗ₖ Y := by
  ext ⟨a, b⟩ ⟨c, e⟩
  simp [Matrix.sum_apply, Finset.sum_mul]

theorem traceRight_mul_hermitian (B₁ : TracelessHermBasis d₁) (hd₁ : 2 ≤ d₁)
    (ρ : MState (Fin d₁ × Fin d₂)) {A : Matrix (Fin d₁) (Fin d₁) ℂ} (hA : A.IsHermitian) :
    (ρ.traceRight.m * A).trace =
      A.trace / ((d₁ : ℝ) : ℂ) + ∑ i, (coeff B₁ A i : ℂ) * (ρ.traceRight.m * B₁.op i).trace := by
  conv_lhs => rw [hermitian_expansion B₁ hd₁ hA]
  simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.mul_one, trace_m_eq_one, mul_one]

theorem traceLeft_mul_hermitian (B₂ : TracelessHermBasis d₂) (hd₂ : 2 ≤ d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hB : B.IsHermitian) :
    (ρ.traceLeft.m * B).trace =
      B.trace / ((d₂ : ℝ) : ℂ) + ∑ j, (coeff B₂ B j : ℂ) * (ρ.traceLeft.m * B₂.op j).trace := by
  conv_lhs => rw [hermitian_expansion B₂ hd₂ hB]
  simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul,
    Matrix.trace_smul, smul_eq_mul]
  rw [Matrix.mul_one, trace_m_eq_one, mul_one]

theorem trace_kron_hermitian (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (ρ : MState (Fin d₁ × Fin d₂))
    {A : Matrix (Fin d₁) (Fin d₁) ℂ} (hA : A.IsHermitian) {B : Matrix (Fin d₂) (Fin d₂) ℂ}
    (hB : B.IsHermitian) :
    (ρ.m * (A ⊗ₖ B)).trace =
      (A.trace / ((d₁ : ℝ) : ℂ)) * (B.trace / ((d₂ : ℝ) : ℂ)) +
        (A.trace / ((d₁ : ℝ) : ℂ)) * ∑ j, (coeff B₂ B j : ℂ) * (ρ.traceLeft.m * B₂.op j).trace +
        (B.trace / ((d₂ : ℝ) : ℂ)) * ∑ i, (coeff B₁ A i : ℂ) * (ρ.traceRight.m * B₁.op i).trace +
        ∑ i, ∑ j, (coeff B₁ A i : ℂ) * (ρ.m * (B₁.op i ⊗ₖ B₂.op j)).trace * (coeff B₂ B j : ℂ) := by
  have expandB : ∀ X : Matrix (Fin d₁) (Fin d₁) ℂ, (ρ.m * (X ⊗ₖ B)).trace =
      (B.trace / ((d₂ : ℝ) : ℂ)) * (ρ.m * (X ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))).trace +
        ∑ j, (coeff B₂ B j : ℂ) * (ρ.m * (X ⊗ₖ B₂.op j)).trace := by
    intro X
    conv_lhs => rw [hermitian_expansion B₂ hd₂ hB]
    simp only [Matrix.kronecker_add, Matrix.kronecker_smul, kronecker_sum_right, Matrix.mul_add,
      Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
  have expandA : ∀ Y : Matrix (Fin d₂) (Fin d₂) ℂ, (ρ.m * (A ⊗ₖ Y)).trace =
      (A.trace / ((d₁ : ℝ) : ℂ)) * (ρ.m * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ Y)).trace +
        ∑ i, (coeff B₁ A i : ℂ) * (ρ.m * (B₁.op i ⊗ₖ Y)).trace := by
    intro Y
    conv_lhs => rw [hermitian_expansion B₁ hd₁ hA]
    simp only [Matrix.add_kronecker, Matrix.smul_kronecker, kronecker_sum_left, Matrix.mul_add,
      Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
      smul_eq_mul]
  rw [expandA B]
  simp only [expandB, trace_mul_kron_one_right, trace_mul_one_kron_left, Matrix.one_kronecker_one,
    trace_m_eq_one, mul_one]
  simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum, div_eq_mul_inv]
  have e1 : ∀ x, (coeff B₁ A x : ℂ) *
      (B.trace * (((d₂ : ℝ) : ℂ))⁻¹ * (ρ.traceRight.m * B₁.op x).trace) =
      B.trace * (((d₂ : ℝ) : ℂ))⁻¹ * (coeff B₁ A x : ℂ) * (ρ.traceRight.m * B₁.op x).trace :=
    fun x => by ring
  have e2 : ∀ i j, (coeff B₁ A i : ℂ) * ((coeff B₂ B j : ℂ) * (ρ.m * (B₁.op i ⊗ₖ B₂.op j)).trace) =
      (coeff B₁ A i : ℂ) * (ρ.m * (B₁.op i ⊗ₖ B₂.op j)).trace * (coeff B₂ B j : ℂ) :=
    fun i j => by ring
  simp only [e1, e2]
  ring_nf

/-- Covariance `Q_xy = ⟨A_x ⊗ B_y⟩ - ⟨A_x⟩⟨B_y⟩` (Eqs. (2), (6)). -/
def covQ (ρ : MState (Fin d₁ × Fin d₂)) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) : ℝ :=
  (ρ.m * (A ⊗ₖ B)).trace.re - (ρ.traceRight.m * A).trace.re * (ρ.traceLeft.m * B).trace.re

theorem covQ_eq_trace (ρ : MState (Fin d₁ × Fin d₂)) (A : Matrix (Fin d₁) (Fin d₁) ℂ)
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    covQ ρ A B =
      (ρ.m * (A ⊗ₖ B)).trace.re -
        (ρ.m * (A ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))).trace.re *
          (ρ.m * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B)).trace.re := by
  simp only [covQ, trace_mul_kron_one_right, trace_mul_one_kron_left]

/-- Eq. (6) / Eq. (13): `Q_xy = ∑ i j, α_i Ŝ_ij β_j`. -/
theorem covQ_eq_shat (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂) (hd₁ : 2 ≤ d₁)
    (hd₂ : 2 ≤ d₂) (ρ : MState (Fin d₁ × Fin d₂)) {A : Matrix (Fin d₁) (Fin d₁) ℂ}
    (hA : A.IsHermitian) {B : Matrix (Fin d₂) (Fin d₂) ℂ} (hB : B.IsHermitian) :
    covQ ρ A B = ∑ i, ∑ j, coeff B₁ A i * shat B₁ B₂ ρ i j * coeff B₂ B j := by
  have himrA : (ρ.traceRight.m * A).trace.im = 0 :=
    trace_mul_hermitian_im_zero _ _ ρ.traceRight.Hermitian hA
  have himrB : (ρ.traceLeft.m * B).trace.im = 0 :=
    trace_mul_hermitian_im_zero _ _ ρ.traceLeft.Hermitian hB
  have h1 := trace_kron_hermitian B₁ B₂ hd₁ hd₂ ρ hA hB
  have h2 := traceRight_mul_hermitian B₁ hd₁ ρ hA
  have h3 := traceLeft_mul_hermitian B₂ hd₂ ρ hB
  have hcov : covQ ρ A B = ((ρ.m * (A ⊗ₖ B)).trace - (ρ.traceRight.m * A).trace *
      (ρ.traceLeft.m * B).trace).re := by
    rw [covQ, Complex.sub_re, Complex.mul_re, himrA, himrB, mul_zero, sub_zero]
  have himA : ∀ i, (ρ.traceRight.m * B₁.op i).trace.im = 0 := fun i =>
    trace_mul_hermitian_im_zero _ _ ρ.traceRight.Hermitian (B₁.isHermitian i)
  have himB : ∀ j, (ρ.traceLeft.m * B₂.op j).trace.im = 0 := fun j =>
    trace_mul_hermitian_im_zero _ _ ρ.traceLeft.Hermitian (B₂.isHermitian j)
  have himC : ∀ i j, (ρ.m * (B₁.op i ⊗ₖ B₂.op j)).trace.im = 0 := fun i j =>
    trace_mul_hermitian_im_zero _ _ ρ.Hermitian
      (show (B₁.op i ⊗ₖ B₂.op j).IsHermitian by
        rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, (B₁.isHermitian i).eq,
          (B₂.isHermitian j).eq])
  rw [hcov, h1, h2, h3]
  have hE : (A.trace / ((d₁ : ℝ) : ℂ)) * (B.trace / ((d₂ : ℝ) : ℂ)) +
        (A.trace / ((d₁ : ℝ) : ℂ)) * ∑ j, (coeff B₂ B j : ℂ) * (ρ.traceLeft.m * B₂.op j).trace +
        (B.trace / ((d₂ : ℝ) : ℂ)) * ∑ i, (coeff B₁ A i : ℂ) * (ρ.traceRight.m * B₁.op i).trace +
        ∑ i, ∑ j, (coeff B₁ A i : ℂ) * (ρ.m * (B₁.op i ⊗ₖ B₂.op j)).trace * (coeff B₂ B j : ℂ) -
        (A.trace / ((d₁ : ℝ) : ℂ) + ∑ i, (coeff B₁ A i : ℂ) * (ρ.traceRight.m * B₁.op i).trace) *
          (B.trace / ((d₂ : ℝ) : ℂ) + ∑ j, (coeff B₂ B j : ℂ) * (ρ.traceLeft.m * B₂.op j).trace) =
      (∑ i, ∑ j, (coeff B₁ A i : ℂ) * (ρ.m * (B₁.op i ⊗ₖ B₂.op j)).trace * (coeff B₂ B j : ℂ)) -
        (∑ i, (coeff B₁ A i : ℂ) * (ρ.traceRight.m * B₁.op i).trace) *
          (∑ j, (coeff B₂ B j : ℂ) * (ρ.traceLeft.m * B₂.op j).trace) := by ring
  rw [hE]
  simp only [Complex.sub_re, Complex.re_sum, Complex.im_sum, Complex.mul_re, Complex.mul_im,
    Complex.ofReal_re, Complex.ofReal_im, himA, himB, himC, zero_mul, sub_zero, mul_zero,
    add_zero, Finset.sum_const_zero]
  rw [Finset.sum_mul_sum]
  have hPG : (∑ i, ∑ j, (coeff B₁ A i * (ρ.traceRight.m * B₁.op i).trace.re) *
        (coeff B₂ B j * (ρ.traceLeft.m * B₂.op j).trace.re)) =
      ∑ i, ∑ j, coeff B₁ A i *
        ((ρ.traceRight.m * B₁.op i).trace.re * (ρ.traceLeft.m * B₂.op j).trace.re) *
        coeff B₂ B j := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hPG]
  simp only [shat_apply, corrMat, Matrix.of_apply, margA, margB, mul_sub, sub_mul,
    Finset.sum_sub_distrib]

/-- Row vector of coefficients `x ↦ coeff B (A x)`. -/
def vecMat (B : TracelessHermBasis d) (As : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin m) (Fin (d ^ 2 - 1)) ℝ :=
  Matrix.of fun x i => coeff B (As x) i

/-- Covariance matrix `Q = vecMat B₁ As * Ŝ * (vecMat B₂ Bs)ᵀ` (Eqs. (2), (6), (14)). -/
def Qmat (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂) (ρ : MState (Fin d₁ × Fin d₂))
    (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ) (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ) :
    Matrix (Fin m) (Fin m) ℝ :=
  vecMat B₁ As * shat B₁ B₂ ρ * (vecMat B₂ Bs)ᵀ

/-- The entries of `Qmat` are the covariances `Q_xy`. -/
theorem Qmat_apply (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂) (hd₁ : 2 ≤ d₁)
    (hd₂ : 2 ≤ d₂) (ρ : MState (Fin d₁ × Fin d₂)) (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ)
    (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ) (hAs : ∀ x, (As x).IsHermitian)
    (hBs : ∀ y, (Bs y).IsHermitian) (x y : Fin m) :
    Qmat B₁ B₂ ρ As Bs x y = covQ ρ (As x) (Bs y) := by
  simp only [Qmat, Matrix.mul_apply, Matrix.transpose_apply, vecMat, Matrix.of_apply,
    covQ_eq_shat B₁ B₂ hd₁ hd₂ ρ (hAs x) (hBs y), Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]

/-- Determinant witness `W = det Q` (Eqs. (2), (14)). -/
def witness (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂) (ρ : MState (Fin d₁ × Fin d₂))
    (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ) (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ) : ℝ :=
  (Qmat B₁ B₂ ρ As Bs).det

/-- Column vector `colVec u` with entries `u`. -/
def colVec (u : Fin n → ℝ) : Matrix (Fin n) (Fin 1) ℝ :=
  Matrix.of fun k _ => u k

/-- Row vector `rowVec v` with entries `v`. -/
def rowVec (v : Fin q → ℝ) : Matrix (Fin 1) (Fin q) ℝ :=
  Matrix.of fun _ l => v l

theorem smul_colVec (c : ℝ) (u : Fin n → ℝ) : c • colVec u = colVec (c • u) := rfl

theorem mul_colVec (A : Matrix (Fin m) (Fin n) ℝ) (u : Fin n → ℝ) :
    A * colVec u = colVec (A *ᵥ u) := by
  ext x i
  fin_cases i
  simp [colVec, Matrix.mul_apply, Matrix.mulVec, dotProduct]

theorem rowVec_mul_transpose (B : Matrix (Fin m) (Fin q) ℝ) (v : Fin q → ℝ) :
    rowVec v * Bᵀ = rowVec (B *ᵥ v) := by
  ext i y
  fin_cases i
  simp only [rowVec, Matrix.of_apply, Matrix.mul_apply, Matrix.transpose_apply, Matrix.mulVec,
    dotProduct]
  exact Finset.sum_congr rfl fun l _ => by ring

theorem colVec_mul_rowVec_apply (a : Fin m → ℝ) (b : Fin q → ℝ) (x : Fin m) (y : Fin q) :
    (colVec a * rowVec b) x y = a x * b y := by
  simp [colVec, rowVec, Matrix.mul_apply]

theorem mulVec_smul (A : Matrix (Fin m) (Fin n) ℝ) (c : ℝ) (u : Fin n → ℝ) :
    A *ᵥ (c • u) = fun x => c * (A *ᵥ u) x := by
  funext x
  simp only [Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun j _ => by ring

theorem mul_transpose_eq_sum_colVec_rowVec (M : Matrix (Fin m) (Fin n) ℝ)
    (N : Matrix (Fin m) (Fin n) ℝ) :
    M * Nᵀ = ∑ i, colVec (fun x => M x i) * rowVec (fun y => N y i) := by
  ext x y
  simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.sum_apply, colVec, rowVec]

end Framework

section TwoQubit

/-- Eq. (7): for two qubits `W = (α₀ ⨯₃ α₁) ⬝ᵥ ((Ŝ *ᵥ β₀) ⨯₃ (Ŝ *ᵥ β₁))`. -/
theorem witness_eq_cross_dot_cross (ρ : MState (Fin 2 × Fin 2))
    (As : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ) (Bs : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ)
    (hAs : ∀ x, (As x).IsHermitian) (hBs : ∀ y, (Bs y).IsHermitian) :
    witness pauliBasis pauliBasis ρ As Bs =
      (coeff pauliBasis (As 0) ⨯₃ coeff pauliBasis (As 1)) ⬝ᵥ
        ((shat pauliBasis pauliBasis ρ *ᵥ coeff pauliBasis (Bs 0)) ⨯₃
          (shat pauliBasis pauliBasis ρ *ᵥ coeff pauliBasis (Bs 1))) := by
  have hQ : ∀ x y, Qmat pauliBasis pauliBasis ρ As Bs x y =
      (coeff pauliBasis (As x)) ⬝ᵥ (shat pauliBasis pauliBasis ρ *ᵥ coeff pauliBasis (Bs y)) := by
    intro x y
    rw [Qmat_apply pauliBasis pauliBasis (by norm_num) (by norm_num) ρ As Bs hAs hBs x y]
    simp only [covQ_eq_shat pauliBasis pauliBasis (by norm_num) (by norm_num) ρ (hAs x) (hBs y),
      Matrix.mulVec, dotProduct, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [witness, Matrix.det_fin_two]
  rw [hQ 0 0, hQ 0 1, hQ 1 0, hQ 1 1, cross_dot_cross]

end TwoQubit

section ClassicalQuantum

variable {d d₁ d₂ m : ℕ}

/-- Matrix of the classical-quantum state `χ = ∑ i, p i • (|i⟩⟨i| ⊗ ρ i)` (classical on Alice). -/
def cqMat (p : Fin d₁ → ℝ) (ρs : Fin d₁ → MState (Fin d₂)) :
    Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ :=
  Matrix.of fun (i, b) (j, c) => if i = j then ((p i : ℝ) : ℂ) * (ρs i).m b c else 0

/-- Pairing the `i`-th block of `cqMat p ρs` with a kernel `κ` picks the diagonal block. -/
theorem sum_cq_block (p : Fin d₁ → ℝ) (ρs : Fin d₁ → MState (Fin d₂)) (i : Fin d₁) (b : Fin d₂)
    (κ : Fin d₁ → Fin d₂ → ℂ) :
    ∑ j, ∑ c, (if i = j then ((p i : ℝ) : ℂ) * (ρs i).m b c else 0) * κ j c =
      ∑ c, ((p i : ℝ) : ℂ) * (ρs i).m b c * κ i c := by
  have hj : ∀ j, ∑ c, (if i = j then ((p i : ℝ) : ℂ) * (ρs i).m b c else 0) * κ j c =
      if i = j then ∑ c, ((p i : ℝ) : ℂ) * (ρs i).m b c * κ i c else 0 := by
    intro j
    by_cases h : i = j
    · subst h
      simp only [eq_self, ite_true]
    · simp only [ite_eq_right h, zero_mul, Finset.sum_const_zero]
  rw [Finset.sum_congr rfl fun j _ => hj j, Finset.sum_ite_eq]
  simp only [Finset.mem_univ, ite_true]

/-- Pairing a matrix `M` with a Kronecker product `P ⊗ₖ Q` picks the `i`-th diagonal block. -/
theorem sum_kron_mul_diag (M : Matrix (Fin d₂) (Fin d₂) ℂ) (P : Matrix (Fin d₁) (Fin d₁) ℂ)
    (Q : Matrix (Fin d₂) (Fin d₂) ℂ) (i : Fin d₁) :
    ∑ b, ∑ c, M b c * ((P ⊗ₖ Q) (i, c) (i, b)) = P i i * (M * Q).trace := by
  simp only [Matrix.kronecker_apply, Matrix.mul_apply, Matrix.trace, Matrix.diag, Finset.mul_sum]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => by ring

/-- Pairing a matrix `M` with `P ⊗ₖ 1` picks `P i i • Tr M`. -/
theorem sum_kron_one_diag (M : Matrix (Fin d₂) (Fin d₂) ℂ) (P : Matrix (Fin d₁) (Fin d₁) ℂ)
    (i : Fin d₁) :
    ∑ b, ∑ c, M b c * ((P ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) (i, c) (i, b)) = P i i * M.trace := by
  simp only [Matrix.kronecker_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true, ← Finset.sum_mul, ← trace_eq_sum_diag,
    mul_comm]

theorem cqMat_mul_trace (p : Fin d₁ → ℝ) (ρs : Fin d₁ → MState (Fin d₂))
    (K : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) :
    (cqMat p ρs * K).trace =
      ∑ i, ((p i : ℝ) : ℂ) * ∑ b, ∑ c, (ρs i).m b c * K (i, c) (i, b) := by
  have h1 : (cqMat p ρs * K).trace =
      ∑ i, ∑ b, ∑ j, ∑ c,
        (if i = j then ((p i : ℝ) : ℂ) * (ρs i).m b c else 0) * K (j, c) (i, b) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, cqMat,
      Matrix.of_apply]
  rw [h1]
  simp only [sum_cq_block, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ =>
    Finset.sum_congr rfl fun c _ => by ring

theorem cqMat_isHermitian (p : Fin d₁ → ℝ) (ρs : Fin d₁ → MState (Fin d₂)) :
    (cqMat p ρs).IsHermitian := by
  rw [Matrix.IsHermitian]
  ext ⟨i, b⟩ ⟨j, c⟩
  by_cases h : i = j
  · subst h
    have hH : ∀ u v, star ((ρs i).m u v) = (ρs i).m v u := fun u v => (ρs i).Hermitian.apply v u
    have hs : star (((p i : ℝ) : ℂ)) = ((p i : ℝ) : ℂ) := by
      rw [RCLike.star_def]
      exact Complex.conj_ofReal _
    simp only [Matrix.conjTranspose_apply, cqMat, Matrix.of_apply, eq_self, ite_true, star_mul',
      hs, hH]
  · simp only [Matrix.conjTranspose_apply, cqMat, Matrix.of_apply, ite_eq_right h,
      ite_eq_right (Ne.symm h), star_zero]

theorem cqMat_posSemidef (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i) (ρs : Fin d₁ → MState (Fin d₂)) :
    (cqMat p ρs).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨cqMat_isHermitian p ρs, fun w => ?_⟩
  have hpsd : ∀ i, 0 ≤ (star (fun b => w (i, b)) ⬝ᵥ (ρs i).m *ᵥ (fun b => w (i, b))).re ∧
      (star (fun b => w (i, b)) ⬝ᵥ (ρs i).m *ᵥ (fun b => w (i, b))).im = 0 :=
    fun i => RCLike.nonneg_iff.mp ((ρs i).psd.dotProduct_mulVec_nonneg _)
  have heq : (star w ⬝ᵥ cqMat p ρs *ᵥ w) =
      ∑ i, ((p i : ℝ) : ℂ) * (star (fun b => w (i, b)) ⬝ᵥ (ρs i).m *ᵥ (fun b => w (i, b))) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, cqMat, Matrix.of_apply,
      Pi.star_apply, sum_cq_block, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun b _ => ?_
    refine Finset.sum_congr rfl fun c _ => ?_
    ring
  rw [heq, RCLike.nonneg_iff]
  simp only [RCLike.re_eq_complex_re, RCLike.im_eq_complex_im, Complex.re_sum, Complex.im_sum]
  constructor
  · refine Finset.sum_nonneg fun i _ => ?_
    have h1 := (hpsd i).1
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hp i) h1
  · refine Finset.sum_eq_zero fun i _ => ?_
    have h2 := (hpsd i).2
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, h2, mul_zero,
      add_zero]

/-- Classical-quantum state `χ = ∑ i, p i • (|i⟩⟨i| ⊗ ρ i)` on `Fin d₁ × Fin d₂`. -/
def cqState (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (ρs : Fin d₁ → MState (Fin d₂)) : MState (Fin d₁ × Fin d₂) where
  M := ⟨cqMat p ρs, cqMat_isHermitian p ρs⟩
  nonneg := HermitianMat.zero_le_iff.mpr (cqMat_posSemidef p hp ρs)
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    have htr : (cqMat p ρs).trace = 1 := by
      have hi : ∀ i, ∑ b, ((p i : ℝ) : ℂ) * (ρs i).m b b = ((p i : ℝ) : ℂ) := by
        intro i
        have h1 : (∑ b, (ρs i).m b b) = 1 := by
          rw [← trace_eq_sum_diag]
          exact trace_m_eq_one _
        simp only [← Finset.mul_sum, h1, mul_one]
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, cqMat, Matrix.of_apply,
        eq_self, ite_true, hi, ← Complex.ofReal_sum, hpsum, Complex.ofReal_one]
    rw [HermitianMat.mat_mk, htr, RCLike.one_re]

theorem cqState_mul_trace (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1)
    (ρs : Fin d₁ → MState (Fin d₂)) (K : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) :
    ((cqState p hp hpsum ρs).m * K).trace =
      ∑ i, ((p i : ℝ) : ℂ) * ∑ b, ∑ c, (ρs i).m b c * K (i, c) (i, b) :=
  cqMat_mul_trace p ρs K

theorem margA_cqState (B₁ : TracelessHermBasis d₁) (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) (ρs : Fin d₁ → MState (Fin d₂)) (k : Fin (d₁ ^ 2 - 1)) :
    margA B₁ (cqState p hp hpsum ρs) k = ∑ i, p i * ((B₁.op k) i i).re := by
  rw [margA_eq, cqState_mul_trace]
  have hi : ∀ i : Fin d₁, ∑ b, ∑ c, (ρs i).m b c *
      ((B₁.op k ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) (i, c) (i, b)) = ((B₁.op k) i i : ℂ) := by
    intro i
    rw [sum_kron_one_diag, trace_m_eq_one, mul_one]
  simp only [hi, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

theorem margB_cqState (B₂ : TracelessHermBasis d₂) (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) (ρs : Fin d₁ → MState (Fin d₂)) (l : Fin (d₂ ^ 2 - 1)) :
    margB B₂ (cqState p hp hpsum ρs) l = ∑ i, p i * ((ρs i).m * B₂.op l).trace.re := by
  rw [margB_eq, cqState_mul_trace]
  have hi : ∀ i : Fin d₁, ∑ b, ∑ c, (ρs i).m b c *
      (((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B₂.op l) (i, c) (i, b)) =
      ((ρs i).m * B₂.op l).trace := by
    intro i
    rw [sum_kron_mul_diag]
    simp
  simp only [hi, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero]

theorem corrMat_cqState (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (ρs : Fin d₁ → MState (Fin d₂))
    (k : Fin (d₁ ^ 2 - 1)) (l : Fin (d₂ ^ 2 - 1)) :
    corrMat B₁ B₂ (cqState p hp hpsum ρs) k l =
      ∑ i, p i * ((B₁.op k) i i).re * ((ρs i).m * B₂.op l).trace.re := by
  have himk : ∀ i, ((B₁.op k) i i).im = 0 := fun i => im_diag_eq_zero_of_hermitian (B₁.isHermitian k) i
  simp only [corrMat, Matrix.of_apply, cqState_mul_trace, sum_kron_mul_diag, Complex.re_sum,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, himk]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- `Ŝ_χ = ∑ i, p i • u i (v i - tᴮ)ᵀ` where `u i k = Re (Υ_k)_{ii}` and `v i l = Re Tr(ρ_i Υ_l)`. -/
theorem shat_cqState (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (ρs : Fin d₁ → MState (Fin d₂)) :
    shat B₁ B₂ (cqState p hp hpsum ρs) =
      ∑ i, ((p i : ℝ) • colVec (fun k => ((B₁.op k) i i).re)) *
        rowVec (fun l => ((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l) := by
  ext k l
  simp only [Matrix.sum_apply, Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_one,
    Matrix.smul_apply, smul_eq_mul, colVec, rowVec]
  rw [shat_apply, corrMat_cqState, margA_cqState]
  simp only [mul_sub, Finset.sum_sub_distrib]
  rw [Finset.sum_mul]

theorem shat_cqState_apply (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (ρs : Fin d₁ → MState (Fin d₂))
    (k : Fin (d₁ ^ 2 - 1)) (l : Fin (d₂ ^ 2 - 1)) :
    shat B₁ B₂ (cqState p hp hpsum ρs) k l =
      ∑ i, p i * ((B₁.op k) i i).re *
        (((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l) := by
  rw [shat_cqState B₁ B₂ p hp hpsum ρs]
  have h1 : ∀ i : Fin d₁, ((p i • colVec (fun k => (B₁.op k i i).re)) *
      rowVec (fun l => ((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l)) k l =
      p i * (B₁.op k i i).re *
        (((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l) := by
    intro i
    rw [smul_colVec, colVec_mul_rowVec_apply]
    simp
  rw [Matrix.sum_apply]
  exact Finset.sum_congr rfl fun i _ => h1 i

/-- Coefficients of a basis element in its own basis. -/
theorem coeff_op (B : TracelessHermBasis d) (i k : Fin (d ^ 2 - 1)) :
    coeff B (B.op i) k = if i = k then 1 else 0 := by
  simp only [coeff, B.ortho i k]
  split <;> simp

/-- Entrywise form of the covariance matrix. -/
theorem Qmat_apply' (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ)
    (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ) (x : Fin m) (y : Fin m) :
    Qmat B₁ B₂ ρ As Bs x y =
      ∑ k, vecMat B₁ As x k * ∑ l, shat B₁ B₂ ρ k l * vecMat B₂ Bs y l := by
  simp only [Qmat, Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul, Finset.mul_sum]
  conv_lhs => rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

theorem rank_lt_card_of_mulVec_eq_zero {m n : ℕ} (R : Matrix (Fin m) (Fin n) ℝ) {v : Fin n → ℝ}
    (hv : v ≠ 0) (hR : R *ᵥ v = 0) : R.rank < n := by
  by_contra hcon
  have hrank : R.rank = n := by
    have hle : R.rank ≤ Fintype.card (Fin n) := R.rank_le_card_width
    simp only [Fintype.card_fin] at hle
    omega
  have hfrange : Module.finrank ℝ (LinearMap.range R.mulVecLin) = n := hrank
  have hker : LinearMap.ker R.mulVecLin = ⊥ := by
    have h1 := LinearMap.finrank_range_add_finrank_ker R.mulVecLin
    rw [hfrange, Module.finrank_fin_fun] at h1
    exact Submodule.finrank_eq_zero.mp (by omega)
  have hinj : Function.Injective R.mulVecLin := LinearMap.ker_eq_bot.mp hker
  have h0 : R.mulVecLin v = 0 := by
    rw [Matrix.mulVecLin_apply]
    simpa using hR
  have hv0 : v = 0 := hinj (by rw [h0]; simp)
  contradiction

/-- Every covariance determinant with at least `d₁` measurements vanishes on a classical-quantum
state on Alice's side (Sec. III Eq. (9), Sec. IV Eqs. (15)–(17)). -/
theorem det_Qmat_eq_zero_of_cqState (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (ρs : Fin d₁ → MState (Fin d₂))
    (hm : d₁ ≤ m) (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ)
    (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ) :
    (Qmat B₁ B₂ (cqState p hp hpsum ρs) As Bs).det = 0 := by
  set u : Fin d₁ → Fin (d₁ ^ 2 - 1) → ℝ := fun i k => ((B₁.op k) i i).re with hu
  set w : Fin d₁ → Fin (d₂ ^ 2 - 1) → ℝ :=
    fun i l => ((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l with hw
  set A : Matrix (Fin m) (Fin (d₁ ^ 2 - 1)) ℝ := vecMat B₁ As with hA
  set Bm : Matrix (Fin m) (Fin (d₂ ^ 2 - 1)) ℝ := vecMat B₂ Bs with hB
  set C : Matrix (Fin m) (Fin d₁) ℝ := Matrix.of fun x i => p i * (A *ᵥ u i) x with hC
  set R : Matrix (Fin m) (Fin d₁) ℝ := Matrix.of fun y i => (Bm *ᵥ w i) y with hR
  have hQ : Qmat B₁ B₂ (cqState p hp hpsum ρs) As Bs = C * Rᵀ := by
    rw [Qmat, shat_cqState B₁ B₂ p hp hpsum ρs]
    have hterm : ∀ i : Fin d₁, vecMat B₁ As *
          ((p i • colVec (fun k => (B₁.op k i i).re)) *
            rowVec (fun l => ((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l)) *
          (vecMat B₂ Bs)ᵀ =
        colVec (fun x => p i * (vecMat B₁ As *ᵥ (fun k => (B₁.op k i i).re)) x) *
          rowVec (fun y => (vecMat B₂ Bs *ᵥ
            (fun l => ((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l)) y) := by
      intro i
      rw [← Matrix.mul_assoc, smul_colVec, mul_colVec, Matrix.mul_assoc, rowVec_mul_transpose,
        mulVec_smul]
    rw [Matrix.mul_sum, Matrix.sum_mul, Finset.sum_congr rfl fun i _ => hterm i,
      mul_transpose_eq_sum_colVec_rowVec]
    simp only [hC, hR, hA, hu, hB, hw, Matrix.of_apply]
  have hwsum : ∑ i, p i • w i = 0 := by
    funext l
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hw, mul_sub,
      Finset.sum_sub_distrib]
    have h2 : (∑ i, p i * margB B₂ (cqState p hp hpsum ρs) l) =
        margB B₂ (cqState p hp hpsum ρs) l := by
      rw [← Finset.sum_mul, hpsum, one_mul]
    rw [h2, margB_cqState B₂ p hp hpsum ρs l, sub_self]
    rfl
  have hpne : (p : Fin d₁ → ℝ) ≠ 0 := by
    intro h
    rw [h] at hpsum
    simp at hpsum
  have hR0 : R *ᵥ p = 0 := by
    funext y
    have hmul : ∀ i, R y i * p i = (Bm *ᵥ (p i • w i)) y := by
      intro i
      simp only [hR, Matrix.of_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul,
        Finset.sum_mul]
      exact Finset.sum_congr rfl fun l _ => by ring
    have key : ∑ i, R y i * p i = (Bm *ᵥ ∑ i, p i • w i) y := by
      rw [Matrix.mulVec_sum]
      simp only [Finset.sum_apply]
      exact Finset.sum_congr rfl fun i _ => hmul i
    show ∑ i, R y i * p i = (0 : Fin m → ℝ) y
    rw [key, hwsum]
    simp
  have hrankR : R.rank < d₁ := rank_lt_card_of_mulVec_eq_zero R hpne hR0
  have hrankQ : (Qmat B₁ B₂ (cqState p hp hpsum ρs) As Bs).rank < m := by
    rw [hQ]
    refine lt_of_le_of_lt (Matrix.rank_mul_le_right _ _) ?_
    rw [Matrix.rank_transpose]
    exact lt_of_lt_of_le hrankR hm
  by_contra hdet
  have hdetpos := Matrix.rank_of_det_ne_zero hdet
  simp only [Fintype.card_fin] at hdetpos
  omega

/-- The covariance matrix is unchanged when the state is conjugated by a local unitary on `A`
and the `A`-observables are conjugated by its adjoint. -/
theorem Qmat_conj_unitary (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (χ : MState (Fin d₁ × Fin d₂)) (V : Matrix (Fin d₁) (Fin d₁) ℂ)
    (hV : V ∈ Matrix.unitaryGroup (Fin d₁) ℂ)
    (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ) (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hAs : ∀ x, (As x).IsHermitian) (hBs : ∀ y, (Bs y).IsHermitian)
    (ρ : MState (Fin d₁ × Fin d₂))
    (hρ : ρ.m = (V ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * χ.m *
      ((Vᴴ ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)))) :
    Qmat B₁ B₂ ρ As Bs = Qmat B₁ B₂ χ (fun x => Vᴴ * As x * V) Bs := by
  have hVstar : Vᴴ * V = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hV
    simpa only [Matrix.star_eq_conjTranspose] using h
  have hVH : ∀ x, (Vᴴ * As x * V).IsHermitian := by
    intro x
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, (hAs x).eq, Matrix.mul_assoc]
  have htrace : ∀ K : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ,
      (ρ.m * K).trace =
        (χ.m * ((Vᴴ ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * K *
          (V ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)))).trace := by
    intro K
    rw [hρ]
    have h1 : (V ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * χ.m *
        (Vᴴ ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * K =
        (V ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) *
          (χ.m * ((Vᴴ ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * K)) := by
      noncomm_ring
    rw [h1, Matrix.trace_mul_comm, Matrix.mul_assoc]
  ext x y
  rw [Qmat_apply B₁ B₂ hd₁ hd₂ ρ As Bs hAs hBs x y,
    Qmat_apply B₁ B₂ hd₁ hd₂ χ (fun x => Vᴴ * As x * V) Bs hVH hBs x y]
  rw [covQ_eq_trace ρ (As x) (Bs y), covQ_eq_trace χ (Vᴴ * As x * V) (Bs y)]
  rw [htrace, htrace, htrace]
  simp only [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hVstar]

/-- Every covariance determinant with at least `d₁` measurements vanishes on a classical-quantum
state up to a local unitary on Alice's side (Sec. III Eq. (9), Sec. IV Eqs. (15)–(17)). -/
theorem det_Qmat_eq_zero_of_cqState_conj_unitary (B₁ : TracelessHermBasis d₁)
    (B₂ : TracelessHermBasis d₂) (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂) (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hpsum : ∑ i, p i = 1) (ρs : Fin d₁ → MState (Fin d₂)) (hm : d₁ ≤ m)
    (As : Fin m → Matrix (Fin d₁) (Fin d₁) ℂ) (Bs : Fin m → Matrix (Fin d₂) (Fin d₂) ℂ)
    (hAs : ∀ x, (As x).IsHermitian) (hBs : ∀ y, (Bs y).IsHermitian)
    (V : Matrix (Fin d₁) (Fin d₁) ℂ) (hV : V ∈ Matrix.unitaryGroup (Fin d₁) ℂ)
    (ρ : MState (Fin d₁ × Fin d₂))
    (hρ : ρ.m = (V ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) * (cqState p hp hpsum ρs).m *
      (Vᴴ ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))) :
    (Qmat B₁ B₂ ρ As Bs).det = 0 := by
  rw [Qmat_conj_unitary B₁ B₂ hd₁ hd₂ (cqState p hp hpsum ρs) V hV As Bs hAs hBs ρ hρ]
  exact det_Qmat_eq_zero_of_cqState B₁ B₂ p hp hpsum ρs hm (fun x => Vᴴ * As x * V) Bs

/-- `rank Ŝ_χ < d₁` (Eqs. (16)-(17)): every row of `Ŝ_χ` lies in the span of the vectors
`v i - tᴮ`, which are linearly dependent through the probabilities. -/
theorem rank_shat_cqState_lt (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (p : Fin d₁ → ℝ) (hp : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) (ρs : Fin d₁ → MState (Fin d₂)) :
    (shat B₁ B₂ (cqState p hp hpsum ρs)).rank < d₁ := by
  have hS : shat B₁ B₂ (cqState p hp hpsum ρs) =
      (Matrix.of fun (i : Fin d₁) (k : Fin (d₁ ^ 2 - 1)) => p i * ((B₁.op k) i i).re)ᵀ *
        (Matrix.of fun (i : Fin d₁) (l : Fin (d₂ ^ 2 - 1)) =>
          ((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l) := by
    ext k l
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
    rw [shat_cqState_apply]
  have hpne : (p : Fin d₁ → ℝ) ≠ 0 := by
    intro h
    rw [h] at hpsum
    simp at hpsum
  have hker : (Matrix.of fun (i : Fin d₁) (l : Fin (d₂ ^ 2 - 1)) =>
      ((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l)ᵀ *ᵥ p = 0 := by
    funext l
    have step1 : ∀ i : Fin d₁, (((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l) * p i =
        p i * ((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l * p i :=
      fun i => by ring
    have hA : ∑ i, (((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l) * p i =
        (∑ i, p i * ((ρs i).m * B₂.op l).trace.re) - ∑ i, margB B₂ (cqState p hp hpsum ρs) l * p i := by
      rw [Finset.sum_congr rfl (fun i _ => step1 i), Finset.sum_sub_distrib]
    have hB : (∑ i, margB B₂ (cqState p hp hpsum ρs) l * p i) = margB B₂ (cqState p hp hpsum ρs) l := by
      rw [← Finset.mul_sum, hpsum, mul_one]
    show ∑ i, (((ρs i).m * B₂.op l).trace.re - margB B₂ (cqState p hp hpsum ρs) l) * p i = 0
    rw [hA, hB, margB_cqState B₂ p hp hpsum ρs l, sub_self]
  rw [hS]
  refine lt_of_le_of_lt (Matrix.rank_mul_le_right _ _) ?_
  simpa only [Matrix.rank_transpose] using rank_lt_card_of_mulVec_eq_zero _ hpne hker

end ClassicalQuantum

end QatlibQuantumInformation.Papers.UncharQDWit25
