module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt

@[expose] public section

/-!
# Pseudo-Hermitian observables, projective measurement, and uncertainty relation (arXiv:2407.05332v1)

This module formalizes the mathematical results of
*Experimental measurement of non-Hermitian observables and uncertainty relation*,
arXiv:2407.05332v1 (2024):

- **Pseudo-Hermitian expectation values and variances (Eqs. (1)–(2))**:
  for a Hermitian metric `η`, an `η`-pseudo-Hermitian operator `A` (`A† η = η A`), and a
  Hermitian state operator `ρ` normalized by `Tr(ρ η) = 1`, `⟨A⟩_η = Tr(ρ η A)` is real and
  `⟨(Δ A)²⟩_η = Re Tr(ρ η (A - ⟨A⟩_η I)²) = Re Tr(ρ η A²) - (Re ⟨A⟩_η)²`.
- **Pseudo-Hermitian uncertainty relation under positive-semidefinite metric `η` (Eq. (4))**:
  for any positive-semidefinite state `ρ` with `Tr(ρ η) = 1`, any positive-semidefinite metric
  `η`, and any two `η`-pseudo-Hermitian observables `A, B`:
  `0 ≤ ⟨(Δ A)²⟩_η`, `0 ≤ ⟨(Δ B)²⟩_η`, and
  `‖⟨A B⟩_η - ⟨A⟩_η ⟨B⟩_η‖² ≤ ⟨(Δ A)²⟩_η ⟨(Δ B)²⟩_η`,
  proved via the Hilbert–Schmidt inner product on `√η (Δ A) √ρ` and `√η (Δ B) √ρ`.
- **Unbiased pseudo-Hermitian decomposition of `A B` (Sec. Results, p. 4)**:
  `A B = (1 + i) C₁ + (1 - i) C₂` with both `C₁, C₂` `η`-pseudo-Hermitian, yielding
  `⟨A B⟩_η = (1 + i) ⟨C₁⟩_η + (1 - i) ⟨C₂⟩_η`.
- **Concrete 3×3 systems (Eqs. (5)–(6) and Fig. 4)**:
  - Positive-definite metric `η = diag(1, 1, 3/5)` with Eq. (5) operators `A, B`: verified
    pseudo-Hermitian and satisfying Eq. (4) for all states.
  - Indefinite metric `η = diag(1, 1, -1)` with Eq. (6) operators `A, B`: verified
    pseudo-Hermitian, together with explicit normalized state witnesses exhibiting both
    strict violation of Eq. (4) (`0 < 4`) and negative `η`-variance (`⟨(Δ A)²⟩_η = -1/2 < 0`).
- **Non-Hermitian projective measurement operators `M_k` (Discussion, p. 5)**:
  `M_k` are Hermitian and satisfy the skewed resolution of the metric `∑_k M_k = η` and exact
  expectation reconstruction from weighted detection statistics.
- **Boundary counterexample to the paper's remark on commuting operators (p. 2)**:
  two commuting observables (`A = B = σ_z` under `η = I`) on `|+⟩` satisfy `A B = B A`
  yet `⟨A B⟩_η = 1 ≠ 0 = ⟨A⟩_η ⟨B⟩_η`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.PseudoHermUR24

open scoped BigOperators Matrix ComplexOrder
open Complex

section Definitions

variable {d : Type} [Fintype d] [DecidableEq d]

/-- `η`-pseudo-Hermiticity condition `A† η = η A` (Eq. (1) context of arXiv:2407.05332v1). -/
def IsPseudoHermitian (η A : Matrix d d ℂ) : Prop :=
  Aᴴ * η = η * A

/-- `η`-expectation value `⟨A⟩_η = Tr(ρ η A)` for a state matrix `ρ` (Eq. (1)). -/
def etaExpect (η ρ A : Matrix d d ℂ) : ℂ :=
  (ρ * η * A).trace

/-- `η`-centered operator `Δ A = A - ⟨A⟩_η I`. -/
def etaCentered (η ρ A : Matrix d d ℂ) : Matrix d d ℂ :=
  A - etaExpect η ρ A • (1 : Matrix d d ℂ)

/-- `η`-variance `⟨(Δ A)²⟩_η = Re Tr(ρ η (Δ A)²)` (Eq. (1)). -/
def etaVar (η ρ A : Matrix d d ℂ) : ℝ :=
  ((ρ * η * (etaCentered η ρ A * etaCentered η ρ A)).trace).re

/-- Pure-state rank-one matrix `|ψ⟩⟨ψ|`. -/
def ketBra (ψ : d → ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j => ψ i * star (ψ j)

/-- Hilbert–Schmidt Euclidean vector representation of a matrix `X`. -/
private def hsVec (X : Matrix d d ℂ) : EuclideanSpace ℂ (d × d) :=
  WithLp.toLp 2 fun p : d × d => X p.1 p.2

end Definitions

section GeneralTheory

variable {d : Type} [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- For Hermitian `η`, Hermitian `ρ`, and `η`-pseudo-Hermitian `A`, `⟨A⟩_η` is real. -/
theorem etaExpect_real {η ρ A : Matrix d d ℂ} (hη : η.IsHermitian) (hρ : ρ.IsHermitian)
    (hA : IsPseudoHermitian η A) :
    etaExpect η ρ A = ((etaExpect η ρ A).re : ℂ) := by
  have hconj : star (etaExpect η ρ A) = etaExpect η ρ A := by
    unfold etaExpect
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hη.eq, hρ.eq, ← Matrix.mul_assoc, hA, Matrix.mul_assoc, Matrix.trace_mul_comm,
      Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    rw [Complex.ofReal_im]
    linarith

/-- Centering preserves `η`-pseudo-Hermiticity whenever `η, ρ` are Hermitian and `A` is
`η`-pseudo-Hermitian. -/
theorem isPseudoHermitian_etaCentered {η ρ A : Matrix d d ℂ} (hη : η.IsHermitian)
    (hρ : ρ.IsHermitian) (hA : IsPseudoHermitian η A) :
    IsPseudoHermitian η (etaCentered η ρ A) := by
  unfold IsPseudoHermitian etaCentered
  have hreal := etaExpect_real hη hρ hA
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
    Matrix.mul_one, hA, hreal]
  simp

/-- Variance expansion identity (Eq. (1)):
`⟨(Δ A)²⟩_η = Re ⟨A²⟩_η - (Re ⟨A⟩_η)²` whenever `Tr(ρ η) = 1`. -/
theorem etaVar_eq_expect_sq_sub_sq {η ρ A : Matrix d d ℂ} (hη : η.IsHermitian)
    (hρ : ρ.IsHermitian) (hA : IsPseudoHermitian η A) (hnorm : (ρ * η).trace = 1) :
    etaVar η ρ A = (etaExpect η ρ (A * A)).re - ((etaExpect η ρ A).re) ^ 2 := by
  unfold etaVar etaCentered etaExpect
  set c : ℂ := (ρ * η * A).trace
  have hc : c = ((c.re : ℝ) : ℂ) := etaExpect_real hη hρ hA
  have hmul :
      ρ * η * ((A - c • 1) * (A - c • 1)) =
        ρ * η * (A * A) - (2 * c) • (ρ * η * A) + (c * c) • (ρ * η) := by
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hnorm]
  simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re]
  change (ρ * η * (A * A)).trace.re - (2 * c * c).re + (c * c).re =
    (ρ * η * (A * A)).trace.re - c.re ^ 2
  rw [hc]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
    Complex.im_ofNat]
  ring

/-- Covariance identity `Tr(ρ η (Δ A)(Δ B)) = ⟨A B⟩_η - ⟨A⟩_η ⟨B⟩_η` whenever `Tr(ρ η) = 1`. -/
theorem etaCentered_mul_expect {η ρ A B : Matrix d d ℂ} (hnorm : (ρ * η).trace = 1) :
    etaExpect η ρ (etaCentered η ρ A * etaCentered η ρ B) =
      etaExpect η ρ (A * B) - etaExpect η ρ A * etaExpect η ρ B := by
  unfold etaCentered etaExpect
  set a : ℂ := (ρ * η * A).trace
  set b : ℂ := (ρ * η * B).trace
  have hmul :
      ρ * η * ((A - a • 1) * (B - b • 1)) =
        ρ * η * (A * B) - b • (ρ * η * A) - a • (ρ * η * B) + (a * b) • (ρ * η) := by
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, hnorm]
  simp only [smul_eq_mul, mul_one]
  change (ρ * η * (A * B)).trace - b * a - a * b + a * b = (ρ * η * (A * B)).trace - a * b
  ring

omit [DecidableEq d] in
private lemma hsVec_inner_eq_trace (X Y : Matrix d d ℂ) :
    inner ℂ (hsVec X) (hsVec Y) = (Xᴴ * Y).trace := by
  unfold hsVec
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

/-- **Main Theorem (Eq. (4) of arXiv:2407.05332v1)**:
Under any positive-semidefinite metric `η` and any positive-semidefinite state `ρ` with
`Tr(ρ η) = 1`, for any two `η`-pseudo-Hermitian observables `A, B`:
1. Both `η`-variances are nonnegative: `0 ≤ ⟨(Δ A)²⟩_η` and `0 ≤ ⟨(Δ B)²⟩_η`,
2. The pseudo-Hermitian Robertson–Schrödinger uncertainty relation holds:
   `‖⟨A B⟩_η - ⟨A⟩_η ⟨B⟩_η‖² ≤ ⟨(Δ A)²⟩_η · ⟨(Δ B)²⟩_η`. -/
theorem pseudoHermitian_uncertainty_relation {η ρ A B : Matrix d d ℂ}
    (hη : η.PosSemidef) (hρ : ρ.PosSemidef) (hnorm : (ρ * η).trace = 1)
    (hA : IsPseudoHermitian η A) (hB : IsPseudoHermitian η B) :
    0 ≤ etaVar η ρ A ∧
      0 ≤ etaVar η ρ B ∧
      ‖etaExpect η ρ (A * B) - etaExpect η ρ A * etaExpect η ρ B‖ ^ 2 ≤
        etaVar η ρ A * etaVar η ρ B := by
  let Hη : HermitianMat d ℂ := ⟨η, hη.isHermitian⟩
  let Hρ : HermitianMat d ℂ := ⟨ρ, hρ.isHermitian⟩
  have hη_nonneg : (0 : HermitianMat d ℂ) ≤ Hη := HermitianMat.zero_le_iff.mpr hη
  have hρ_nonneg : (0 : HermitianMat d ℂ) ≤ Hρ := HermitianMat.zero_le_iff.mpr hρ
  let S : Matrix d d ℂ := Hη.sqrt.mat
  let R : Matrix d d ℂ := Hρ.sqrt.mat
  have hS_herm : Sᴴ = S := Hη.sqrt.2
  have hR_herm : Rᴴ = R := Hρ.sqrt.2
  have hS_sq : S * S = η := HermitianMat.sqrt_sq hη_nonneg
  have hR_sq : R * R = ρ := HermitianMat.sqrt_sq hρ_nonneg
  have hA0 := isPseudoHermitian_etaCentered hη.isHermitian hρ.isHermitian hA
  have hB0 := isPseudoHermitian_etaCentered hη.isHermitian hρ.isHermitian hB
  let X : Matrix d d ℂ := S * etaCentered η ρ A * R
  let Y : Matrix d d ℂ := S * etaCentered η ρ B * R
  have hXY_trace : ∀ P Q : Matrix d d ℂ, IsPseudoHermitian η P →
      ((S * P * R)ᴴ * (S * Q * R)).trace = (ρ * η * (P * Q)).trace := by
    intro P Q hP
    have hconj : (S * P * R)ᴴ = R * Pᴴ * S := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hR_herm, hS_herm, Matrix.mul_assoc]
    calc
      ((S * P * R)ᴴ * (S * Q * R)).trace
        = (R * Pᴴ * S * (S * Q * R)).trace := by rw [hconj]
      _ = (R * (Pᴴ * (S * S)) * Q * R).trace := by simp only [Matrix.mul_assoc]
      _ = (R * (Pᴴ * η) * Q * R).trace := by rw [hS_sq]
      _ = (R * (η * P) * Q * R).trace := by rw [hP]
      _ = ((R * R) * η * (P * Q)).trace := by
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = (ρ * η * (P * Q)).trace := by rw [hR_sq]
  have hXX : ((Xᴴ * X).trace).re = etaVar η ρ A := by
    rw [hXY_trace (etaCentered η ρ A) (etaCentered η ρ A) hA0]
    rfl
  have hYY : ((Yᴴ * Y).trace).re = etaVar η ρ B := by
    rw [hXY_trace (etaCentered η ρ B) (etaCentered η ρ B) hB0]
    rfl
  have hXY : (Xᴴ * Y).trace = etaExpect η ρ (A * B) - etaExpect η ρ A * etaExpect η ρ B := by
    rw [hXY_trace (etaCentered η ρ A) (etaCentered η ρ B) hA0]
    exact etaCentered_mul_expect hnorm
  have hnormX : ‖hsVec X‖ ^ 2 = etaVar η ρ A := by
    have h1 : (‖hsVec X‖ ^ 2 : ℝ) = (inner ℂ (hsVec X) (hsVec X)).re := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    rw [h1, hsVec_inner_eq_trace, hXX]
  have hnormY : ‖hsVec Y‖ ^ 2 = etaVar η ρ B := by
    have h1 : (‖hsVec Y‖ ^ 2 : ℝ) = (inner ℂ (hsVec Y) (hsVec Y)).re := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    rw [h1, hsVec_inner_eq_trace, hYY]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (hsVec X) (hsVec Y)
  rw [hsVec_inner_eq_trace, hXY] at hcs
  have hsq : ‖etaExpect η ρ (A * B) - etaExpect η ρ A * etaExpect η ρ B‖ ^ 2 ≤
      ‖hsVec X‖ ^ 2 * ‖hsVec Y‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hcs
    nlinarith [norm_nonneg (hsVec X), norm_nonneg (hsVec Y)]
  rw [hnormX, hnormY] at hsq
  exact ⟨by rw [← hnormX]; positivity, by rw [← hnormY]; positivity, hsq⟩

omit [DecidableEq d] in
/-- **Unbiased pseudo-Hermitian decomposition of the product `A B` (p. 4 of arXiv:2407.05332v1)**:
for any two `η`-pseudo-Hermitian observables `A, B`, there exist two `η`-pseudo-Hermitian
observables `C₁, C₂` such that `A B = (1 + i) C₁ + (1 - i) C₂` and hence
`⟨A B⟩_η = (1 + i) ⟨C₁⟩_η + (1 - i) ⟨C₂⟩_η`. -/
theorem pseudoHermitian_product_unbiased_decomp {η A B : Matrix d d ℂ}
    (hA : IsPseudoHermitian η A) (hB : IsPseudoHermitian η B) :
    let C₁ : Matrix d d ℂ := ((1 / 4 : ℂ)) • ((A * B + B * A) - Complex.I • (A * B - B * A))
    let C₂ : Matrix d d ℂ := ((1 / 4 : ℂ)) • ((A * B + B * A) + Complex.I • (A * B - B * A))
    IsPseudoHermitian η C₁ ∧ IsPseudoHermitian η C₂ ∧
      A * B = (1 + Complex.I) • C₁ + (1 - Complex.I) • C₂ ∧
      ∀ ρ : Matrix d d ℂ,
        etaExpect η ρ (A * B) =
          (1 + Complex.I) * etaExpect η ρ C₁ + (1 - Complex.I) * etaExpect η ρ C₂ := by
  intro C₁ C₂
  have hAB : (A * B)ᴴ * η = η * (B * A) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hA, ← Matrix.mul_assoc, hB, Matrix.mul_assoc]
  have hBA : (B * A)ᴴ * η = η * (A * B) := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, hB, ← Matrix.mul_assoc, hA, Matrix.mul_assoc]
  have hanti : IsPseudoHermitian η (A * B + B * A) := by
    unfold IsPseudoHermitian
    rw [Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, hAB, hBA, add_comm]
  have hicomm : IsPseudoHermitian η ((-Complex.I) • (A * B - B * A)) := by
    unfold IsPseudoHermitian
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.sub_mul, Matrix.mul_sub, hAB, hBA]
    ext i j
    simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul, star_neg, Complex.star_def,
      Complex.conj_I]
    ring
  have hC1 : IsPseudoHermitian η C₁ := by
    unfold IsPseudoHermitian C₁
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hAB, hBA]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
      Complex.star_def, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring
  have hC2 : IsPseudoHermitian η C₂ := by
    unfold IsPseudoHermitian C₂
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      Matrix.smul_mul, Matrix.mul_smul, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add,
      Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, hAB, hBA]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply, smul_eq_mul,
      Complex.star_def, Complex.conj_I, map_div₀, map_one, map_ofNat]
    ring
  have hdecomp : A * B = (1 + Complex.I) • C₁ + (1 - Complex.I) • C₂ := by
    ext i j
    simp only [C₁, C₂, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring_nf
    simp [Complex.I_sq]
    ring
  refine ⟨hC1, hC2, hdecomp, ?_⟩
  intro ρ
  unfold etaExpect
  conv_lhs => rw [hdecomp]
  simp only [Matrix.mul_add, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]

/-- **Skewed projective measurement resolution `∑_k M_k = η` (Discussion, p. 5 of arXiv:2407.05332v1)**:
for a Hermitian metric `η` and a matrix `V` of `η`-orthonormal right eigenvectors satisfying
`Vᴴ * η * V = diag(w)` with `w_k ∈ {-1, 1}`, the non-Hermitian projective measurement operators
`M_k = w_k • (η |e_k⟩⟨e_k| η)` are Hermitian and satisfy `∑_k M_k = η`. -/
theorem skewed_projective_resolution
    (η V : Matrix d d ℂ) (hη : η.IsHermitian)
    (w : d → ℂ) (hw_real : ∀ k, star (w k) = w k) (_hw_sq : ∀ k, w k * w k = 1)
    (hVinv : V * Matrix.diagonal w * Vᴴ * η = 1) :
    let e : d → d → ℂ := fun k i => V i k
    let M : d → Matrix d d ℂ := fun k => w k • (η * ketBra (e k) * η)
    (∀ k, (M k).IsHermitian) ∧ ∑ k : d, M k = η := by
  intro e M
  have hM_herm : ∀ k, (M k).IsHermitian := by
    intro k
    have hkb : (ketBra (e k)).IsHermitian := by
      ext i j
      simp [ketBra, Matrix.conjTranspose_apply, mul_comm]
    unfold Matrix.IsHermitian M
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      hη.eq, hkb.eq, hw_real k, Matrix.mul_assoc]
  have hsum : ∑ k : d, M k = η := by
    have hmid : ∑ k : d, w k • ketBra (e k) = V * Matrix.diagonal w * Vᴴ := by
      ext i j
      simp only [Matrix.sum_apply, Matrix.smul_apply, ketBra, Matrix.of_apply, smul_eq_mul,
        e, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Finset.sum_eq_single k]
      · simp; ring
      · intro l _ hlk; simp [hlk]
      · intro hk; exact absurd (Finset.mem_univ k) hk
    have hfactor : ∑ k : d, M k = η * (∑ k : d, w k • ketBra (e k)) * η := by
      simp only [M, Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
    rw [hfactor, hmid, Matrix.mul_assoc, hVinv, Matrix.mul_one]
  exact ⟨hM_herm, hsum⟩

end GeneralTheory

section ExperimentalSystemsAndCounterexamples

/-- Positive-definite 3×3 metric `η₊ = diag(1, 1, 3/5)` from Sec. Results (Eq. (5)). -/
def etaPos3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(1 : ℂ), (1 : ℂ), (3 / 5 : ℂ)]

/-- Pseudo-Hermitian observables `A₊, B₊` from Eq. (5) of arXiv:2407.05332v1. -/
def obsAPos3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (3 / 10 : ℂ), (6 / 5 : ℂ); (3 / 10 : ℂ), 0, 0; (2 : ℂ), 0, 0]

def obsBPos3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (2 : ℂ), (-3 / 5 : ℂ); (2 : ℂ), 0, 0; (-1 : ℂ), 0, 0]

/-- Verification of Eq. (5): `η₊` is positive semidefinite and `A₊, B₊` are `η₊`-pseudo-Hermitian,
so the uncertainty relation Eq. (4) holds for all `η₊`-normalized positive-semidefinite states. -/
theorem eq5_positive_metric_system :
    etaPos3.PosSemidef ∧
      IsPseudoHermitian etaPos3 obsAPos3 ∧
      IsPseudoHermitian etaPos3 obsBPos3 := by
  refine ⟨?_, ?_, ?_⟩
  · rw [etaPos3, Matrix.posSemidef_diagonal_iff]
    intro i
    fin_cases i
    · exact Complex.le_def.mpr ⟨by norm_num, by norm_num⟩
    · exact Complex.le_def.mpr ⟨by norm_num, by norm_num⟩
    · exact Complex.le_def.mpr ⟨by norm_num, by norm_num⟩
  · unfold IsPseudoHermitian
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [etaPos3, obsAPos3, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, map_div₀, map_ofNat]
       try norm_num)
  · unfold IsPseudoHermitian
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [etaPos3, obsBPos3, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, map_div₀, map_ofNat]
       try norm_num)

/-- Indefinite 3×3 metric `η₋ = diag(1, 1, -1)` from Sec. Results (Eq. (6)). -/
def etaIndef3 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![(1 : ℂ), (1 : ℂ), (-1 : ℂ)]

/-- Pseudo-Hermitian observables `A₋, B₋` from Eq. (6) of arXiv:2407.05332v1. -/
def obsAIndef3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (2 : ℂ), (-1 : ℂ); (2 : ℂ), 0, 0; (1 : ℂ), 0, 0]

def obsBIndef3 : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, (4 : ℂ), (-3 : ℂ); (4 : ℂ), 0, 0; (3 : ℂ), 0, 0]

/-- **Verification of Eq. (6) and Fig. 4(c) violation under indefinite metric `η₋ = diag(1,1,-1)`**:
1. `A₋, B₋` are `η₋`-pseudo-Hermitian;
2. On the `η₋`-normalized pure state `|ψ₁⟩ = (1, 1, 1)ᵀ`, `⟨(Δ A₋)²⟩_{η₋} = 0`, `⟨(Δ B₋)²⟩_{η₋} = 4`,
   and `|⟨A₋ B₋⟩_{η₋} - ⟨A₋⟩_{η₋} ⟨B₋⟩_{η₋}|² = 4 > 0`, strictly violating Eq. (4);
3. On the `η₋`-normalized pure state `|ψ₂⟩ = (1/√2, 1/√2, 0)ᵀ` (from the `θ₁ = 0` family of Fig. 4(c)),
   `⟨(Δ A₋)²⟩_{η₋} = -1/2 < 0`, exhibiting negative pseudo-Hermitian variance. -/
theorem eq6_indefinite_metric_violation_and_negative_variance :
    IsPseudoHermitian etaIndef3 obsAIndef3 ∧
      IsPseudoHermitian etaIndef3 obsBIndef3 ∧
      (let ρ₁ := ketBra ![1, 1, 1]
       (ρ₁ * etaIndef3).trace = 1 ∧
       etaVar etaIndef3 ρ₁ obsAIndef3 * etaVar etaIndef3 ρ₁ obsBIndef3 <
         ‖etaExpect etaIndef3 ρ₁ (obsAIndef3 * obsBIndef3) -
           etaExpect etaIndef3 ρ₁ obsAIndef3 * etaExpect etaIndef3 ρ₁ obsBIndef3‖ ^ 2) ∧
      (let ρ₂ := ketBra ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ), 0]
       (ρ₂ * etaIndef3).trace = 1 ∧
       etaVar etaIndef3 ρ₂ obsAIndef3 < 0) := by
  have hA : IsPseudoHermitian etaIndef3 obsAIndef3 := by
    unfold IsPseudoHermitian
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [etaIndef3, obsAIndef3, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, map_ofNat]
  have hB : IsPseudoHermitian etaIndef3 obsBIndef3 := by
    unfold IsPseudoHermitian
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [etaIndef3, obsBIndef3, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.diagonal_apply, map_ofNat]
  have hηH : etaIndef3.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [etaIndef3, Matrix.conjTranspose_apply]
  refine ⟨hA, hB, ?_, ?_⟩
  · -- Witness 1: ψ₁ = (1, 1, 1), violation 0 < 4
    let ρ₁ := ketBra ![1, 1, 1]
    have hρ₁H : ρ₁.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₁, ketBra, Matrix.conjTranspose_apply]
    have hnorm1 : (ρ₁ * etaIndef3).trace = 1 := by
      simp [ρ₁, ketBra, etaIndef3, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three]
    have hexpA : etaExpect etaIndef3 ρ₁ obsAIndef3 = 2 := by
      unfold etaExpect
      simp [ρ₁, ketBra, etaIndef3, obsAIndef3, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three]
      norm_num
    have hexpA2 : etaExpect etaIndef3 ρ₁ (obsAIndef3 * obsAIndef3) = 4 := by
      unfold etaExpect
      simp [ρ₁, ketBra, etaIndef3, obsAIndef3, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three]
      norm_num
    have hexpB : etaExpect etaIndef3 ρ₁ obsBIndef3 = 2 := by
      unfold etaExpect
      simp [ρ₁, ketBra, etaIndef3, obsBIndef3, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three]
      norm_num
    have hexpB2 : etaExpect etaIndef3 ρ₁ (obsBIndef3 * obsBIndef3) = 8 := by
      unfold etaExpect
      simp [ρ₁, ketBra, etaIndef3, obsBIndef3, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three]
      norm_num
    have hexpAB : etaExpect etaIndef3 ρ₁ (obsAIndef3 * obsBIndef3) = 6 := by
      unfold etaExpect
      simp [ρ₁, ketBra, etaIndef3, obsAIndef3, obsBIndef3, Matrix.trace, Matrix.diag,
        Matrix.mul_apply, Matrix.diagonal_apply, Fin.sum_univ_three]
      norm_num
    have hvarA : etaVar etaIndef3 ρ₁ obsAIndef3 = 0 := by
      rw [etaVar_eq_expect_sq_sub_sq hηH hρ₁H hA hnorm1, hexpA2, hexpA]
      norm_num
    have hvarB : etaVar etaIndef3 ρ₁ obsBIndef3 = 4 := by
      rw [etaVar_eq_expect_sq_sub_sq hηH hρ₁H hB hnorm1, hexpB2, hexpB]
      norm_num
    refine ⟨hnorm1, ?_⟩
    rw [hvarA, hvarB, hexpAB, hexpA, hexpB]
    norm_num
  · -- Witness 2: ψ₂ = (1/√2, 1/√2, 0), negative variance -1/2 < 0
    let ρ₂ := ketBra ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ), 0]
    have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hsq2C : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast (show Real.sqrt 2 * Real.sqrt 2 = 2 by nlinarith [hsq2])
    have hinv2C : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
      rw [← mul_inv, hsq2C]
      norm_num
    have hρ₂H : ρ₂.IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [ρ₂, ketBra, Matrix.conjTranspose_apply]
    have hnorm2 : (ρ₂ * etaIndef3).trace = 1 := by
      simp [ρ₂, ketBra, etaIndef3, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three]
      rw [hinv2C]
      norm_num
    have hexpA : etaExpect etaIndef3 ρ₂ obsAIndef3 = 2 := by
      unfold etaExpect
      simp [ρ₂, ketBra, etaIndef3, obsAIndef3, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three]
      have h2 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * 2) = 1 := by
        rw [hinv2C]; norm_num
      linear_combination 2 * h2
    have hexpA2 : etaExpect etaIndef3 ρ₂ (obsAIndef3 * obsAIndef3) = (7 / 2 : ℂ) := by
      unfold etaExpect
      simp [ρ₂, ketBra, etaIndef3, obsAIndef3, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.diagonal_apply, Fin.sum_univ_three]
      have hterm : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = 1 / 2 := hinv2C
      linear_combination 7 * hterm
    have hvarA : etaVar etaIndef3 ρ₂ obsAIndef3 = -1 / 2 := by
      rw [etaVar_eq_expect_sq_sub_sq hηH hρ₂H hA hnorm2, hexpA2, hexpA]
      norm_num
    refine ⟨hnorm2, ?_⟩
    linarith

/-- **Boundary counterexample to the paper's remark on commuting operators (p. 2)**:
for `η = I`, commuting observables `A = B = σ_z` satisfy `A B = B A`, yet on the superposition
state `|+⟩ = (1/√2, 1/√2)ᵀ`, `⟨A B⟩_η = 1 ≠ 0 = ⟨A⟩_η ⟨B⟩_η`. -/
theorem commuting_observables_nonzero_covariance_counterexample :
    let η : Matrix (Fin 2) (Fin 2) ℂ := 1
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
    let ρ : Matrix (Fin 2) (Fin 2) ℂ :=
      ketBra ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ)]
    A * A = A * A ∧
      IsPseudoHermitian η A ∧
      (ρ * η).trace = 1 ∧
      etaExpect η ρ (A * A) ≠ etaExpect η ρ A * etaExpect η ρ A := by
  intro η A ρ
  have hsq2 : (Real.sqrt 2 : ℝ) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2C : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) = (1 / 2 : ℂ) := by
    rw [← mul_inv]
    have h2 : ((Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt 2 : ℝ) : ℂ) = 2 := by
      exact_mod_cast (show Real.sqrt 2 * Real.sqrt 2 = 2 by nlinarith [hsq2])
    rw [h2]; norm_num
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold IsPseudoHermitian
    ext i j; fin_cases i <;> fin_cases j <;> simp [η, A, Matrix.conjTranspose_apply]
  · simp [ρ, ketBra, η, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    rw [hinv2C]; norm_num
  · have hAA : etaExpect η ρ (A * A) = 1 := by
      unfold etaExpect
      simp [ρ, ketBra, η, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      rw [hinv2C]; norm_num
    have hA : etaExpect η ρ A = 0 := by
      unfold etaExpect
      simp [ρ, ketBra, η, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
    rw [hAA, hA]
    norm_num

end ExperimentalSystemsAndCounterexamples

end QatlibQuantumInformation.Papers.PseudoHermUR24
