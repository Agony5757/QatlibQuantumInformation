module

public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Mixed-State Uncertainty Equalities and Wigner–Yanase Skew Information

Formalization of Sections II.A–B and III.A (Eqs. (1)–(2), (7), (13)–(16), (19)–(22),
Theorems 1–3, Corollary 1) of:
Sahil, *State-dependent and state-independent uncertainty relations for skew information and
standard deviation*, arXiv:2402.03159v3 (2024).

## Main results
* `opVar_nonneg`, `opVar_hermitian` (Eq. (1)): mixed-state variance for arbitrary (possibly
  non-Hermitian) operators.
* `mixed_sum_uncertainty_equality`, `mixed_product_uncertainty_equality`,
  `mixed_product_uncertainty_equality_nontrivial` (Theorem 1, Eqs. (13)–(15)): exact mixed-state
  sum and product uncertainty equalities with explicit commutator terms.
* `wySkewInfo_nonneg`, `wySkewInfo_le_opVar`, `wySkewInfo_pure_eq_opVar` (Eqs. (2), (7)):
  Wigner–Yanase skew information, its universal upper bound by mixed-state variance, and equality
  on pure states.
* `wy_product_uncertainty_equality`, `wy_product_uncertainty_corollary` (Theorem 2 & Corollary 1,
  Eqs. (16), (19) at `s = 1/2`).
* `opVar_hermitian_decomp`, `wySkewInfo_hermitian_decomp` (Theorem 3, Eqs. (21)–(22)).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.SkewInfoUR24

open scoped BigOperators ComplexOrder Matrix

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Operator commutator `[A, B] = A B - B A`. -/
def matComm (A B : Matrix d d ℂ) : Matrix d d ℂ :=
  A * B - B * A

/-- Hermitian part `A₁ = (1/2) (A + A†)` of an arbitrary operator `A` (Eq. (20)). -/
def hermPart (A : Matrix d d ℂ) : Matrix d d ℂ :=
  ((1 / 2 : ℂ)) • (A + Aᴴ)

/-- Imaginary Hermitian part `A₂ = (-i/2) (A - A†)` of `A` so `A = A₁ + i A₂` (Eq. (20)). -/
def imagPart (A : Matrix d d ℂ) : Matrix d d ℂ :=
  ((-Complex.I / 2 : ℂ)) • (A - Aᴴ)

/-- Mixed-state variance `V_ρ(A) = (1/2) Re Tr((A† A + A A†) ρ) - |Tr(A ρ)|²` for an arbitrary
(not necessarily Hermitian) operator `A` (Eq. (1)). -/
def opVar (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  (1 / 2 : ℝ) * (((Aᴴ * A + A * Aᴴ) * ρ.m).trace).re - ‖(A * ρ.m).trace‖ ^ 2

/-- Mixed-state standard deviation `⟨Δ A⟩_ρ = √(V_ρ(A))` (Eq. (1)). -/
def opStdDev (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  Real.sqrt (opVar ρ A)

/-- Wigner–Yanase skew information `I_ρ(A) = (1/2) Re Tr([√ρ, A]† [√ρ, A])` (Eq. (2)). -/
def wySkewInfo (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  (1 / 2 : ℝ) * (((matComm ρ.M.sqrt.mat A)ᴴ * matComm ρ.M.sqrt.mat A).trace).re

private lemma star_mul_self_eq_norm_sq (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma mul_star_self_eq_norm_sq (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma trace_herm_mul_state_real (ρ : MState d) {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    (A * ρ.m).trace = (((A * ρ.m).trace).re : ℂ) := by
  have hconj : star (A * ρ.m).trace = (A * ρ.m).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, ρ.Hermitian.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hconj
    rw [Complex.star_def, Complex.conj_im] at him
    simp
    linarith

omit [DecidableEq d] in
/-- The Frobenius inner product trace `Re Tr(X† X)` is nonnegative for every matrix `X`. -/
theorem trace_conjTranspose_mul_self_nonneg (X : Matrix d d ℂ) :
    0 ≤ ((Xᴴ * X).trace).re := by
  have htr : ((Xᴴ * X).trace).re = ∑ i : d, ∑ j : d, ‖X j i‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul_self_eq_norm_sq, Complex.ofReal_re]
  rw [htr]
  exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _

/-- For any density matrix `ρ` and matrix `X`, `Re Tr(X† X ρ) ≥ 0`. -/
theorem trace_conjTranspose_mul_mul_state_nonneg (ρ : MState d) (X : Matrix d d ℂ) :
    0 ≤ ((Xᴴ * X * ρ.m).trace).re := by
  have hsq : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
  have hH : ρ.M.sqrt.matᴴ = ρ.M.sqrt.mat := ρ.M.sqrt.2
  have heq : (Xᴴ * X * ρ.m).trace = ((X * ρ.M.sqrt.mat)ᴴ * (X * ρ.M.sqrt.mat)).trace := by
    rw [← hsq, Matrix.conjTranspose_mul, hH]
    calc (Xᴴ * X * (ρ.M.sqrt.mat * ρ.M.sqrt.mat)).trace
        = ((Xᴴ * X * ρ.M.sqrt.mat) * ρ.M.sqrt.mat).trace := by simp [Matrix.mul_assoc]
      _ = (ρ.M.sqrt.mat * (Xᴴ * X * ρ.M.sqrt.mat)).trace := Matrix.trace_mul_comm _ _
      _ = (ρ.M.sqrt.mat * Xᴴ * (X * ρ.M.sqrt.mat)).trace := by simp [Matrix.mul_assoc]
  rw [heq]
  exact trace_conjTranspose_mul_self_nonneg _

/-- For any density matrix `ρ` and matrix `X`, `Re Tr(X X† ρ) ≥ 0`. -/
theorem trace_mul_conjTranspose_mul_state_nonneg (ρ : MState d) (X : Matrix d d ℂ) :
    0 ≤ ((X * Xᴴ * ρ.m).trace).re := by
  simpa [Matrix.conjTranspose_conjTranspose] using
    trace_conjTranspose_mul_mul_state_nonneg ρ Xᴴ

/-- Shifting an operator by its expectation value subtracts `|Tr(X ρ)|²` from `Tr(X† X ρ)`. -/
theorem trace_centered_conjTranspose_mul (ρ : MState d) (X : Matrix d d ℂ) :
    (((X - (X * ρ.m).trace • (1 : Matrix d d ℂ))ᴴ *
      (X - (X * ρ.m).trace • (1 : Matrix d d ℂ)) * ρ.m).trace).re =
      ((Xᴴ * X * ρ.m).trace).re - ‖(X * ρ.m).trace‖ ^ 2 := by
  set c : ℂ := (X * ρ.m).trace
  have h1 :
      (X - c • (1 : Matrix d d ℂ))ᴴ * (X - c • (1 : Matrix d d ℂ)) * ρ.m =
        Xᴴ * X * ρ.m - c • (Xᴴ * ρ.m) - star c • (X * ρ.m) + (star c * c) • ρ.m := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
      sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, Matrix.mul_one,
      smul_smul, mul_comm c (star c)]
    abel
  have hXdag : (Xᴴ * ρ.m).trace = star c := by
    have htr : (Xᴴ * ρ.m).trace = ((ρ.m * X)ᴴ).trace := by
      rw [Matrix.conjTranspose_mul, ρ.Hermitian.eq]
    rw [htr, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  rw [h1]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hXdag, ρ.tr', smul_eq_mul,
    mul_one]
  change ((Xᴴ * X * ρ.m).trace - c * star c - star c * c + star c * c).re = _
  rw [star_mul_self_eq_norm_sq, mul_star_self_eq_norm_sq]
  simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
  ring

/-- Shifting an operator by its expectation value subtracts `|Tr(X ρ)|²` from `Tr(X X† ρ)`. -/
theorem trace_centered_mul_conjTranspose (ρ : MState d) (X : Matrix d d ℂ) :
    (((X - (X * ρ.m).trace • (1 : Matrix d d ℂ)) *
      (X - (X * ρ.m).trace • (1 : Matrix d d ℂ))ᴴ * ρ.m).trace).re =
      ((X * Xᴴ * ρ.m).trace).re - ‖(X * ρ.m).trace‖ ^ 2 := by
  have h1 := trace_centered_conjTranspose_mul ρ Xᴴ
  have hXdag : (Xᴴ * ρ.m).trace = star (X * ρ.m).trace := by
    have htr : (Xᴴ * ρ.m).trace = ((ρ.m * X)ᴴ).trace := by
      rw [Matrix.conjTranspose_mul, ρ.Hermitian.eq]
    rw [htr, Matrix.trace_conjTranspose, Matrix.trace_mul_comm]
  rw [hXdag, norm_star] at h1
  have hmat :
      (X - (X * ρ.m).trace • (1 : Matrix d d ℂ)) *
          (X - (X * ρ.m).trace • (1 : Matrix d d ℂ))ᴴ =
        (Xᴴ - star (X * ρ.m).trace • (1 : Matrix d d ℂ))ᴴ *
          (Xᴴ - star (X * ρ.m).trace • (1 : Matrix d d ℂ)) := by
    simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one]
  rw [hmat]
  simpa [Matrix.conjTranspose_conjTranspose] using h1

/-- Nonnegativity of the mixed-state variance `V_ρ(A) ≥ 0` for every operator `A` (Eq. (1)). -/
theorem opVar_nonneg (ρ : MState d) (A : Matrix d d ℂ) : 0 ≤ opVar ρ A := by
  have h1 := trace_centered_conjTranspose_mul ρ A
  have h2 := trace_centered_mul_conjTranspose ρ A
  have hn1 := trace_conjTranspose_mul_mul_state_nonneg ρ (A - (A * ρ.m).trace • 1)
  have hn2 := trace_mul_conjTranspose_mul_state_nonneg ρ (A - (A * ρ.m).trace • 1)
  unfold opVar
  rw [add_mul, Matrix.trace_add, Complex.add_re]
  linarith

/-- For a Hermitian operator `A`, `V_ρ(A) = Re Tr(A² ρ) - (Re Tr(A ρ))²` (Sec. II.A.1). -/
theorem opVar_hermitian (ρ : MState d) {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    opVar ρ A = ((A * A * ρ.m).trace).re - ((A * ρ.m).trace).re ^ 2 := by
  have htr_real := trace_herm_mul_state_real ρ hA
  have hnorm : ‖(A * ρ.m).trace‖ ^ 2 = ((A * ρ.m).trace).re ^ 2 := by
    conv_lhs => rw [htr_real]
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  unfold opVar
  rw [hA.eq, hnorm, add_mul, Matrix.trace_add, Complex.add_re]
  ring

/-- Standard deviation squared equals variance. -/
theorem opStdDev_sq (ρ : MState d) (A : Matrix d d ℂ) :
    (opStdDev ρ A) ^ 2 = opVar ρ A :=
  Real.sq_sqrt (opVar_nonneg ρ A)

/-- Scaling `A` by a real constant `c` scales `opVar ρ A` by `c²`. -/
theorem opVar_smul_real (ρ : MState d) (c : ℝ) (A : Matrix d d ℂ) :
    opVar ρ ((c : ℂ) • A) = c ^ 2 * opVar ρ A := by
  unfold opVar
  have h1 :
      (((c : ℂ) • A)ᴴ * ((c : ℂ) • A) + ((c : ℂ) • A) * ((c : ℂ) • A)ᴴ) * ρ.m =
        (((c ^ 2 : ℝ) : ℂ)) • ((Aᴴ * A + A * Aᴴ) * ρ.m) := by
    simp only [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      Complex.star_def, Complex.conj_ofReal, ← smul_add, sq, Complex.ofReal_mul]
  rw [h1, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have h2 : (((c : ℂ) • A) * ρ.m).trace = (c : ℂ) * (A * ρ.m).trace := by
    rw [Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  rw [h2, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  ring

omit [Fintype d] [DecidableEq d] in
/-- The Hermitian decomposition `A = A₁ + i A₂` (Eq. (20)), with both `A₁` and `A₂` Hermitian. -/
theorem herm_imag_decomp (A : Matrix d d ℂ) :
    (hermPart A).IsHermitian ∧ (imagPart A).IsHermitian ∧
      A = hermPart A + Complex.I • imagPart A := by
  refine ⟨?_, ?_, ?_⟩
  · unfold hermPart Matrix.IsHermitian
    simp [Matrix.conjTranspose_smul, Matrix.conjTranspose_add, add_comm]
  · unfold imagPart Matrix.IsHermitian
    ext i j
    simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul,
      map_mul, map_sub, map_div₀, map_neg, Complex.star_def, Complex.conj_I, map_ofNat,
      starRingEnd_self_apply]
    ring
  · ext i j
    simp only [hermPart, imagPart, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring_nf
    rw [Complex.I_sq]
    ring

/-! ### Theorem 1: Mixed-state standard-deviation uncertainty equalities (Eqs. (13)–(15)) -/

/-- Theorem 1, Eq. (13): exact sum uncertainty equality for any two operators `A, B` (not
necessarily Hermitian) on any mixed state `ρ` and either sign `s ∈ {1, -1}`:
`V_ρ(A) + V_ρ(B) = s · (1/2) Re(i Tr(([A†, B] + [A, B†]) ρ)) + (1/2) Re Tr((M† M + N N†) ρ)`. -/
theorem mixed_sum_uncertainty_equality (ρ : MState d) (A B : Matrix d d ℂ)
    (s : ℝ) (hs : s ^ 2 = 1) :
    let X := A - ((s : ℂ) * Complex.I) • B
    let Y := A + ((s : ℂ) * Complex.I) • B
    let M := X - (X * ρ.m).trace • (1 : Matrix d d ℂ)
    let N := Y - (Y * ρ.m).trace • (1 : Matrix d d ℂ)
    opVar ρ A + opVar ρ B =
      s * (1 / 2 : ℝ) * (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * ρ.m).trace).re +
        (1 / 2 : ℝ) * (((Mᴴ * M + N * Nᴴ) * ρ.m).trace).re := by
  intro X Y M N
  have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
  have hM := trace_centered_conjTranspose_mul ρ X
  have hN := trace_centered_mul_conjTranspose ρ Y
  have hnorm_sum :
      ‖(X * ρ.m).trace‖ ^ 2 + ‖(Y * ρ.m).trace‖ ^ 2 =
        2 * (‖(A * ρ.m).trace‖ ^ 2 + ‖(B * ρ.m).trace‖ ^ 2) := by
    set a : ℂ := (A * ρ.m).trace
    set b : ℂ := (B * ρ.m).trace
    have hXtr : (X * ρ.m).trace = a - ((s : ℂ) * Complex.I) * b := by
      simp [X, sub_mul, Matrix.trace_sub, Matrix.trace_smul, a, b]
    have hYtr : (Y * ρ.m).trace = a + ((s : ℂ) * Complex.I) * b := by
      simp [Y, add_mul, Matrix.trace_add, Matrix.trace_smul, a, b]
    rw [hXtr, hYtr]
    have hpar := parallelogram_law_with_norm (𝕜 := ℂ) a (((s : ℂ) * Complex.I) * b)
    have hsb : ‖((s : ℂ) * Complex.I) * b‖ ^ 2 = ‖b‖ ^ 2 := by
      rw [norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, mul_pow,
        Real.norm_eq_abs, sq_abs, hs, one_mul]
    nlinarith [hpar, hsb]
  have hmat_id :
      Xᴴ * X + Y * Yᴴ + ((s : ℂ) * Complex.I) • (matComm Aᴴ B + matComm A Bᴴ) =
        (Aᴴ * A + A * Aᴴ) + (Bᴴ * B + B * Bᴴ) := by
    have hc1 : star ((s : ℂ) * Complex.I) = -((s : ℂ) * Complex.I) := by simp
    have hsi2 : ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = -1 := by
      calc ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I)
          = (s : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
        _ = 1 * (-1) := by rw [hsC, Complex.I_mul_I]
        _ = -1 := by ring
    simp only [X, Y, matComm, Matrix.conjTranspose_sub, Matrix.conjTranspose_add,
      Matrix.conjTranspose_smul, hc1, sub_mul, mul_sub, add_mul, mul_add,
      Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_neg, Matrix.neg_mul, Matrix.mul_neg,
      smul_smul, smul_add, smul_sub, hsi2, neg_neg, one_smul]
    abel
  have htr_id :
      ((Xᴴ * X * ρ.m).trace).re + ((Y * Yᴴ * ρ.m).trace).re +
          s * (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * ρ.m).trace).re =
        ((Aᴴ * A + A * Aᴴ) * ρ.m).trace.re + ((Bᴴ * B + B * Bᴴ) * ρ.m).trace.re := by
    have h := congrArg (fun Z : Matrix d d ℂ => ((Z * ρ.m).trace).re) hmat_id
    have hL :
        (((Xᴴ * X + Y * Yᴴ + ((s : ℂ) * Complex.I) • (matComm Aᴴ B + matComm A Bᴴ)) * ρ.m).trace).re =
          ((Xᴴ * X * ρ.m).trace).re + ((Y * Yᴴ * ρ.m).trace).re +
            s * (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * ρ.m).trace).re := by
      rw [add_mul (Xᴴ * X + Y * Yᴴ), add_mul (Xᴴ * X), Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.add_re,
        mul_assoc (s : ℂ) Complex.I, Complex.re_ofReal_mul]
    have hR :
        ((((Aᴴ * A + A * Aᴴ) + (Bᴴ * B + B * Bᴴ)) * ρ.m).trace).re =
          ((Aᴴ * A + A * Aᴴ) * ρ.m).trace.re + ((Bᴴ * B + B * Bᴴ) * ρ.m).trace.re := by
      rw [add_mul (Aᴴ * A + A * Aᴴ), Matrix.trace_add, Complex.add_re]
    rw [hL, hR] at h
    exact h
  have hMN :
      (((Mᴴ * M + N * Nᴴ) * ρ.m).trace).re =
        ((Xᴴ * X * ρ.m).trace).re + ((Y * Yᴴ * ρ.m).trace).re -
          (‖(X * ρ.m).trace‖ ^ 2 + ‖(Y * ρ.m).trace‖ ^ 2) := by
    rw [add_mul, Matrix.trace_add, Complex.add_re, hM, hN]
    ring
  unfold opVar
  rw [hMN, hnorm_sum]
  linarith

/-- Theorem 1, Eq. (14): exact mixed-state product uncertainty equality obtained by normalizing
`A ↦ A / ⟨Δ A⟩_ρ`, `B ↦ B / ⟨Δ B⟩_ρ` in Eq. (13). -/
theorem mixed_product_uncertainty_equality (ρ : MState d) (A B : Matrix d d ℂ)
    (hA : 0 < opStdDev ρ A) (hB : 0 < opStdDev ρ B) (s : ℝ) (hs : s ^ 2 = 1) :
    let A' := (((opStdDev ρ A)⁻¹ : ℝ) : ℂ) • A
    let B' := (((opStdDev ρ B)⁻¹ : ℝ) : ℂ) • B
    let R := (A' - ((s : ℂ) * Complex.I) • B') -
      ((A' - ((s : ℂ) * Complex.I) • B') * ρ.m).trace • (1 : Matrix d d ℂ)
    let S := (A' + ((s : ℂ) * Complex.I) • B') -
      ((A' + ((s : ℂ) * Complex.I) • B') * ρ.m).trace • (1 : Matrix d d ℂ)
    opStdDev ρ A * opStdDev ρ B *
        (1 - (1 / 4 : ℝ) * (((Rᴴ * R + S * Sᴴ) * ρ.m).trace).re) =
      s * (1 / 4 : ℝ) * (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * ρ.m).trace).re := by
  intro A' B' R S
  have h13 := mixed_sum_uncertainty_equality ρ A' B' s hs
  have hVA' : opVar ρ A' = 1 := by
    rw [opVar_smul_real, ← opStdDev_sq ρ A]
    field_simp [ne_of_gt hA]
  have hVB' : opVar ρ B' = 1 := by
    rw [opVar_smul_real, ← opStdDev_sq ρ B]
    field_simp [ne_of_gt hB]
  have hcomm_scale :
      (Complex.I * ((matComm A'ᴴ B' + matComm A' B'ᴴ) * ρ.m).trace).re =
        ((opStdDev ρ A)⁻¹ * (opStdDev ρ B)⁻¹) *
          (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * ρ.m).trace).re := by
    have hmat :
        matComm A'ᴴ B' + matComm A' B'ᴴ =
          ((((opStdDev ρ A)⁻¹ * (opStdDev ρ B)⁻¹ : ℝ) : ℂ)) •
            (matComm Aᴴ B + matComm A Bᴴ) := by
      simp only [A', B', matComm, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, smul_add, Complex.ofReal_mul]
      have hcm : (((opStdDev ρ B)⁻¹ : ℝ) : ℂ) * (((opStdDev ρ A)⁻¹ : ℝ) : ℂ) =
          (((opStdDev ρ A)⁻¹ : ℝ) : ℂ) * (((opStdDev ρ B)⁻¹ : ℝ) : ℂ) := mul_comm _ _
      rw [hcm]
    rw [hmat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_left_comm, Complex.re_ofReal_mul]
  rw [hVA', hVB', hcomm_scale] at h13
  have hmul :
      2 - (1 / 2 : ℝ) * (((Rᴴ * R + S * Sᴴ) * ρ.m).trace).re =
        s * (1 / 2 : ℝ) * ((opStdDev ρ A)⁻¹ * (opStdDev ρ B)⁻¹) *
          (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * ρ.m).trace).re := by
    linarith
  have hmul2 := congrArg (fun t => (1 / 2 : ℝ) * (opStdDev ρ A * opStdDev ρ B) * t) hmul
  have hLHS :
      (1 / 2 : ℝ) * (opStdDev ρ A * opStdDev ρ B) *
          (2 - (1 / 2 : ℝ) * (((Rᴴ * R + S * Sᴴ) * ρ.m).trace).re) =
        opStdDev ρ A * opStdDev ρ B *
          (1 - (1 / 4 : ℝ) * (((Rᴴ * R + S * Sᴴ) * ρ.m).trace).re) := by ring
  have hRHS :
      (1 / 2 : ℝ) * (opStdDev ρ A * opStdDev ρ B) *
          (s * (1 / 2 : ℝ) * ((opStdDev ρ A)⁻¹ * (opStdDev ρ B)⁻¹) *
            (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * ρ.m).trace).re) =
        s * (1 / 4 : ℝ) * (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * ρ.m).trace).re := by
    field_simp [ne_of_gt hA, ne_of_gt hB]
    ring
  linarith

/-- Theorem 1, Eq. (15): nontrivial mixed-state product uncertainty equality without any
vanishing-denominator issue. -/
theorem mixed_product_uncertainty_equality_nontrivial (ρ : MState d) (A B : Matrix d d ℂ)
    (hA : 0 < opStdDev ρ A) (hB : 0 < opStdDev ρ B) (s : ℝ) (hs : s ^ 2 = 1) :
    let α : ℝ := Real.sqrt (opStdDev ρ B / opStdDev ρ A)
    let β : ℝ := Real.sqrt (opStdDev ρ A / opStdDev ρ B)
    let At := ((α : ℂ)) • A
    let Bt := ((β : ℂ)) • B
    let Mt := (At - ((s : ℂ) * Complex.I) • Bt) -
      ((At - ((s : ℂ) * Complex.I) • Bt) * ρ.m).trace • (1 : Matrix d d ℂ)
    let Nt := (At + ((s : ℂ) * Complex.I) • Bt) -
      ((At + ((s : ℂ) * Complex.I) • Bt) * ρ.m).trace • (1 : Matrix d d ℂ)
    opStdDev ρ A * opStdDev ρ B =
      s * (1 / 4 : ℝ) * (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * ρ.m).trace).re +
        (1 / 4 : ℝ) * (((Mtᴴ * Mt + Nt * Ntᴴ) * ρ.m).trace).re := by
  intro α β At Bt Mt Nt
  have h13 := mixed_sum_uncertainty_equality ρ At Bt s hs
  have hαsq : α ^ 2 = opStdDev ρ B / opStdDev ρ A := Real.sq_sqrt (div_nonneg hB.le hA.le)
  have hβsq : β ^ 2 = opStdDev ρ A / opStdDev ρ B := Real.sq_sqrt (div_nonneg hA.le hB.le)
  have hαβ : α * β = 1 := by
    rw [← Real.sqrt_mul (div_nonneg hB.le hA.le)]
    have hmul : opStdDev ρ B / opStdDev ρ A * (opStdDev ρ A / opStdDev ρ B) = 1 := by
      field_simp [ne_of_gt hA, ne_of_gt hB]
    rw [hmul, Real.sqrt_one]
  have hVAt : opVar ρ At = opStdDev ρ A * opStdDev ρ B := by
    rw [opVar_smul_real, hαsq, ← opStdDev_sq ρ A]
    field_simp [ne_of_gt hA]
  have hVBt : opVar ρ Bt = opStdDev ρ A * opStdDev ρ B := by
    rw [opVar_smul_real, hβsq, ← opStdDev_sq ρ B]
    field_simp [ne_of_gt hB]
  have hcomm : matComm Atᴴ Bt + matComm At Btᴴ = matComm Aᴴ B + matComm A Bᴴ := by
    have hαβC : (α : ℂ) * (β : ℂ) = 1 := by exact_mod_cast hαβ
    have hβαC : (β : ℂ) * (α : ℂ) = 1 := by rw [mul_comm, hαβC]
    simp only [At, Bt, matComm, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      Matrix.smul_mul, Matrix.mul_smul, smul_smul, hαβC, hβαC, one_smul]
  rw [hVAt, hVBt, hcomm] at h13
  linarith

/-! ### Wigner–Yanase skew information, Theorem 2 (s = 1/2), Corollary 1, and Theorem 3 -/

/-- Nonnegativity of the Wigner–Yanase skew information `I_ρ(A) ≥ 0` (Eq. (2)). -/
theorem wySkewInfo_nonneg (ρ : MState d) (A : Matrix d d ℂ) : 0 ≤ wySkewInfo ρ A :=
  mul_nonneg (by norm_num) (trace_conjTranspose_mul_self_nonneg _)

/-- Trace expansion of Wigner–Yanase skew information:
`I_ρ(A) = (1/2) Re Tr((A† A + A A†) ρ) - Re Tr(√ρ A† √ρ A)` (Eq. (B1) at `s = 1/2`). -/
theorem wySkewInfo_eq_trace_sub (ρ : MState d) (A : Matrix d d ℂ) :
    wySkewInfo ρ A =
      (1 / 2 : ℝ) * (((Aᴴ * A + A * Aᴴ) * ρ.m).trace).re -
        ((ρ.M.sqrt.mat * Aᴴ * ρ.M.sqrt.mat * A).trace).re := by
  set S : Matrix d d ℂ := ρ.M.sqrt.mat
  have hSH : Sᴴ = S := ρ.M.sqrt.2
  have hSsq : S * S = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
  have hexp :
      (matComm S A)ᴴ * matComm S A =
        Aᴴ * S * S * A + S * Aᴴ * A * S - Aᴴ * S * A * S - S * Aᴴ * S * A := by
    simp only [matComm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hSH,
      sub_mul, mul_sub, Matrix.mul_assoc]
    abel
  have ht1 : (Aᴴ * S * S * A).trace = (A * Aᴴ * ρ.m).trace := by
    calc (Aᴴ * S * S * A).trace
        = ((Aᴴ * (S * S)) * A).trace := by simp [Matrix.mul_assoc]
      _ = (A * (Aᴴ * ρ.m)).trace := by rw [hSsq, Matrix.trace_mul_comm]
      _ = (A * Aᴴ * ρ.m).trace := by simp [Matrix.mul_assoc]
  have ht2 : (S * Aᴴ * A * S).trace = (Aᴴ * A * ρ.m).trace := by
    calc (S * Aᴴ * A * S).trace
        = (S * (Aᴴ * A * S)).trace := by simp [Matrix.mul_assoc]
      _ = ((Aᴴ * A * S) * S).trace := Matrix.trace_mul_comm _ _
      _ = (Aᴴ * A * (S * S)).trace := by simp [Matrix.mul_assoc]
      _ = (Aᴴ * A * ρ.m).trace := by rw [hSsq]
  have ht3 : ((Aᴴ * S * A * S).trace).re = ((S * Aᴴ * S * A).trace).re := by
    have hconj : star (S * Aᴴ * S * A).trace = (Aᴴ * S * A * S).trace := by
      rw [← Matrix.trace_conjTranspose]
      simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hSH]
      simp [Matrix.mul_assoc]
    rw [← hconj, Complex.star_def, Complex.conj_re]
  unfold wySkewInfo
  rw [hexp]
  simp only [Matrix.trace_add, Matrix.trace_sub, Complex.add_re, Complex.sub_re,
    ht1, ht2, ht3, add_mul]
  ring

/-- Eq. (7) (`s = 1/2`): Wigner–Yanase skew information never exceeds mixed-state variance,
`0 ≤ I_ρ(A) ≤ V_ρ(A)`, for every (possibly non-Hermitian) operator `A`. -/
theorem wySkewInfo_le_opVar (ρ : MState d) (A : Matrix d d ℂ) :
    wySkewInfo ρ A ≤ opVar ρ A := by
  set S : HermitianMat d ℂ := ρ.M.sqrt
  set Q : Matrix d d ℂ := S.sqrt.mat
  have hS_nonneg : 0 ≤ S := HermitianMat.sqrt_nonneg ρ.M
  have hQsq : Q * Q = S.mat := HermitianMat.sqrt_sq hS_nonneg
  have hSsq : S.mat * S.mat = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
  have hQH : Qᴴ = Q := S.sqrt.2
  have hSH : S.matᴴ = S.mat := S.2
  set U : Matrix d d ℂ := S.mat
  set V : Matrix d d ℂ := Q * A * Q
  have hUV : (Uᴴ * V).trace = (A * ρ.m).trace := by
    rw [hSH]
    calc (S.mat * (Q * A * Q)).trace
        = ((S.mat * Q * A) * Q).trace := by simp [Matrix.mul_assoc]
      _ = (Q * (S.mat * Q * A)).trace := Matrix.trace_mul_comm _ _
      _ = ((Q * S.mat * Q) * A).trace := by simp [Matrix.mul_assoc]
      _ = (ρ.m * A).trace := by
          have hQSQ : Q * S.mat * Q = ρ.m := by
            calc Q * S.mat * Q = Q * (Q * Q) * Q := by rw [hQsq]
              _ = (Q * Q) * (Q * Q) := by simp [Matrix.mul_assoc]
              _ = S.mat * S.mat := by rw [hQsq]
              _ = ρ.m := hSsq
          rw [hQSQ]
      _ = (A * ρ.m).trace := Matrix.trace_mul_comm _ _
  have hVV : ((Vᴴ * V).trace).re = ((S.mat * Aᴴ * S.mat * A).trace).re := by
    have hV : Vᴴ * V = Q * Aᴴ * S.mat * A * Q := by
      have h1 : Vᴴ = Q * Aᴴ * Q := by
        simp only [V, Matrix.conjTranspose_mul, hQH, Matrix.mul_assoc]
      rw [h1]
      calc Q * Aᴴ * Q * (Q * A * Q)
          = Q * Aᴴ * (Q * Q) * A * Q := by simp [Matrix.mul_assoc]
        _ = Q * Aᴴ * S.mat * A * Q := by rw [hQsq]
    rw [hV]
    have htr : (Q * Aᴴ * S.mat * A * Q).trace = (S.mat * Aᴴ * S.mat * A).trace := by
      calc (Q * Aᴴ * S.mat * A * Q).trace
          = ((Q * Aᴴ * S.mat * A) * Q).trace := rfl
        _ = (Q * (Q * Aᴴ * S.mat * A)).trace := Matrix.trace_mul_comm _ _
        _ = ((Q * Q) * Aᴴ * S.mat * A).trace := by simp [Matrix.mul_assoc]
        _ = (S.mat * Aᴴ * S.mat * A).trace := by rw [hQsq]
    rw [htr]
  have hCS : ‖(A * ρ.m).trace‖ ^ 2 ≤ ((S.mat * Aᴴ * S.mat * A).trace).re := by
    rw [← hUV, ← hVV]
    set z : ℂ := (Uᴴ * V).trace
    have hnonneg : 0 ≤ (((V - z • U)ᴴ * (V - z • U)).trace).re :=
      trace_conjTranspose_mul_self_nonneg (V - z • U)
    have hexp :
        (((V - z • U)ᴴ * (V - z • U)).trace).re =
          ((Vᴴ * V).trace).re - ‖z‖ ^ 2 := by
      have hmat :
          (V - z • U)ᴴ * (V - z • U) =
            Vᴴ * V - z • (Vᴴ * U) - star z • (Uᴴ * V) + (star z * z) • (Uᴴ * U) := by
        simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, sub_mul, mul_sub,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, mul_comm z (star z)]
        abel
      have hVU : (Vᴴ * U).trace = star z := by
        have h : (Vᴴ * U).trace = ((Uᴴ * V)ᴴ).trace := by
          simp [Matrix.conjTranspose_mul]
        rw [h, Matrix.trace_conjTranspose]
      rw [hmat]
      simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, hVU, smul_eq_mul]
      have hUtr : (Uᴴ * U).trace = 1 := by
        rw [hSH, hSsq, ρ.tr']
      rw [hUtr, mul_one]
      change ((Vᴴ * V).trace - z * star z - star z * z + star z * z).re = _
      rw [star_mul_self_eq_norm_sq, mul_star_self_eq_norm_sq]
      simp only [Complex.add_re, Complex.sub_re, Complex.ofReal_re]
      ring
    linarith
  rw [wySkewInfo_eq_trace_sub]
  unfold opVar
  linarith

/-- For a pure state `ρ = |ψ⟩⟨ψ|`, `√ρ = ρ`. -/
theorem pure_sqrt_eq_self (ψ : Ket d) :
    (MState.pure ψ).M.sqrt = (MState.pure ψ).M := by
  set ρ := MState.pure ψ
  rcases MState.spectrum_pure_eq_constant ψ with ⟨i₀, hi₀⟩
  have heq : ρ.M.cfc Real.sqrt = ρ.M.cfc id := by
    rw [HermitianMat.cfc_eq_cfc_iff_eqOn]
    intro x hx
    rw [ρ.M.H.spectrum_real_eq_range_eigenvalues] at hx
    rcases hx with ⟨j, rfl⟩
    have hj : (ρ.spectrum j : ℝ) = ((ProbDistribution.constant i₀) j : ℝ) := by
      rw [hi₀]
    have hval : ρ.M.H.eigenvalues j = if i₀ = j then 1 else 0 := by
      have hj' : (ρ.spectrum j : ℝ) = if i₀ = j then 1 else 0 := by
        rw [hj]
        by_cases h : i₀ = j <;> simp [ProbDistribution.constant, h]
      simpa [MState.spectrum, ProbDistribution.mk'] using hj'
    rw [hval]
    split_ifs <;> simp
  have hid : ρ.M.cfc id = ρ.M := by simp
  rw [HermitianMat.sqrt, heq, hid]

/-- For a pure state `ρ = |ψ⟩⟨ψ|`, Wigner–Yanase skew information equals variance:
`I_{|ψ⟩⟨ψ|}(A) = V_{|ψ⟩⟨ψ|}(A)` (Sec. I & III.B.2). -/
theorem wySkewInfo_pure_eq_opVar (ψ : Ket d) (A : Matrix d d ℂ) :
    wySkewInfo (MState.pure ψ) A = opVar (MState.pure ψ) A := by
  set ρ := MState.pure ψ
  have hS : ρ.M.sqrt.mat = ρ.m := congrArg HermitianMat.mat (pure_sqrt_eq_self ψ)
  have htr_rank1 : (ρ.m * Aᴴ * ρ.m * A).trace = ((‖(A * ρ.m).trace‖ ^ 2 : ℝ) : ℂ) := by
    have hAρ : (A * ρ.m).trace = ∑ i : d, ∑ j : d, A i j * ψ j * star (ψ i) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, MState.pure_apply, ρ]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def]; ring
    have hLHS :
        (ρ.m * Aᴴ * ρ.m * A).trace =
          (∑ i : d, ∑ j : d, A i j * ψ j * star (ψ i)) *
            star (∑ i : d, ∑ j : d, A i j * ψ j * star (ψ i)) := by
      have hstar_sum :
          star (∑ i : d, ∑ j : d, A i j * ψ j * star (ψ i)) =
            ∑ c : d, ∑ e : d, star (A c e) * star (ψ e) * ψ c := by
        simp only [star_sum, star_mul', star_star]
      rw [hstar_sum]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        MState.pure_apply, ρ]
      calc ∑ a : d, ∑ b : d,
            (∑ c : d, (∑ e : d, ψ a * (starRingEnd ℂ) (ψ e) * star (A c e)) *
              (ψ c * (starRingEnd ℂ) (ψ b))) * A b a
          = ∑ a : d, ∑ b : d, ∑ c : d, ∑ e : d,
              (A b a * ψ a * star (ψ b)) * (star (A c e) * star (ψ e) * ψ c) := by
            refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_mul, Finset.sum_mul]
            refine Finset.sum_congr rfl fun e _ => ?_
            simp only [Complex.star_def]; ring
        _ = (∑ b : d, ∑ a : d, A b a * ψ a * star (ψ b)) *
              (∑ c : d, ∑ e : d, star (A c e) * star (ψ e) * ψ c) := by
            rw [Finset.sum_comm]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [hLHS, ← hAρ, mul_star_self_eq_norm_sq]
  rw [wySkewInfo_eq_trace_sub, hS, htr_rank1, Complex.ofReal_re]
  rfl

/-- Theorem 3, Eq. (22): the mixed-state variance of any operator `A` equals the sum of the
variances of its Hermitian and imaginary parts `A₁, A₂`: `V_ρ(A) = V_ρ(A₁) + V_ρ(A₂)`. -/
theorem opVar_hermitian_decomp (ρ : MState d) (A : Matrix d d ℂ) :
    opVar ρ A = opVar ρ (hermPart A) + opVar ρ (imagPart A) := by
  rcases herm_imag_decomp A with ⟨h1, h2, hAeq⟩
  have h1sq : (hermPart A) * (hermPart A) + (imagPart A) * (imagPart A) =
      ((1 / 2 : ℂ)) • (Aᴴ * A + A * Aᴴ) := by
    ext i j
    simp only [hermPart, imagPart, Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply,
      Matrix.smul_apply, smul_eq_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination ((1 / 4 : ℂ) * (A i k - Aᴴ i k) * (A k j - Aᴴ k j)) * hI
  have hA1 := trace_herm_mul_state_real ρ h1
  have hA2 := trace_herm_mul_state_real ρ h2
  have htr_sum :
      (A * ρ.m).trace =
        (((hermPart A * ρ.m).trace).re : ℂ) + Complex.I * (((imagPart A * ρ.m).trace).re : ℂ) := by
    conv_lhs => rw [hAeq]
    rw [add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
    exact congrArg₂ (fun x y => x + Complex.I * y) hA1 hA2
  have htr_re : ((hermPart A * ρ.m).trace).re = ((A * ρ.m).trace).re := by
    have := congrArg Complex.re htr_sum
    simp at this
    exact this.symm
  have htr_im : ((imagPart A * ρ.m).trace).re = ((A * ρ.m).trace).im := by
    have := congrArg Complex.im htr_sum
    simp at this
    exact this.symm
  rw [opVar_hermitian ρ h1, opVar_hermitian ρ h2, htr_re, htr_im]
  have hnorm : ‖(A * ρ.m).trace‖ ^ 2 = ((A * ρ.m).trace).re ^ 2 + ((A * ρ.m).trace).im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]; ring
  have hquad :
      ((hermPart A * hermPart A * ρ.m).trace).re + ((imagPart A * imagPart A * ρ.m).trace).re =
        (1 / 2 : ℝ) * (((Aᴴ * A + A * Aᴴ) * ρ.m).trace).re := by
    rw [← Complex.add_re, ← Matrix.trace_add, ← add_mul, h1sq, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
    have hhalf : ((1 / 2 : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by norm_num
    rw [hhalf, Complex.re_ofReal_mul]
  unfold opVar
  linarith

/-- Theorem 3, Eq. (21) (`s = 1/2`): the Wigner–Yanase skew information of any operator `A` equals
the sum of the skew informations of its Hermitian parts: `I_ρ(A) = I_ρ(A₁) + I_ρ(A₂)`. -/
theorem wySkewInfo_hermitian_decomp (ρ : MState d) (A : Matrix d d ℂ) :
    wySkewInfo ρ A = wySkewInfo ρ (hermPart A) + wySkewInfo ρ (imagPart A) := by
  rcases herm_imag_decomp A with ⟨h1, h2, hAeq⟩
  set S : Matrix d d ℂ := ρ.M.sqrt.mat
  have hSH : Sᴴ = S := ρ.M.sqrt.2
  have hcomm_decomp : matComm S A = matComm S (hermPart A) + Complex.I • matComm S (imagPart A) := by
    conv_lhs => rw [hAeq]
    simp only [matComm, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, smul_sub]
    abel
  have h1_anti : (matComm S (hermPart A))ᴴ = -matComm S (hermPart A) := by
    simp [matComm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hSH, h1.eq]
  have h2_anti : (matComm S (imagPart A))ᴴ = -matComm S (imagPart A) := by
    simp [matComm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hSH, h2.eq]
  set C1 := matComm S (hermPart A)
  set C2 := matComm S (imagPart A)
  have hcross :
      ((C1ᴴ * (Complex.I • C2) + (Complex.I • C2)ᴴ * C1).trace).re = 0 := by
    have htr1 : (C1ᴴ * C2).trace = (C2ᴴ * C1).trace := by
      rw [h1_anti, h2_anti, neg_mul, neg_mul, Matrix.trace_neg, Matrix.trace_neg,
        Matrix.trace_mul_comm]
    have h2' :
        (C1ᴴ * (Complex.I • C2) + (Complex.I • C2)ᴴ * C1).trace =
          Complex.I * (C1ᴴ * C2).trace - Complex.I * (C2ᴴ * C1).trace := by
      have hconjI : (Complex.I • C2)ᴴ = (-Complex.I) • C2ᴴ := by
        rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I]
      rw [hconjI, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul, smul_eq_mul, smul_eq_mul, neg_mul, sub_eq_add_neg]
    rw [h2', ← htr1, sub_self, Complex.zero_re]
  unfold wySkewInfo
  rw [hcomm_decomp]
  have hexp :
      (C1 + Complex.I • C2)ᴴ * (C1 + Complex.I • C2) =
        C1ᴴ * C1 + C2ᴴ * C2 + (C1ᴴ * (Complex.I • C2) + (Complex.I • C2)ᴴ * C1) := by
    have hI2 : (Complex.I • C2)ᴴ * (Complex.I • C2) = C2ᴴ * C2 := by
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_I, Matrix.smul_mul,
        Matrix.mul_smul, smul_smul, neg_mul, Complex.I_mul_I, neg_neg, one_smul]
    simp only [Matrix.conjTranspose_add, add_mul, mul_add, hI2]
    abel
  rw [hexp, Matrix.trace_add, Matrix.trace_add, Complex.add_re, Complex.add_re, hcross, add_zero]
  ring

/-- Theorem 2, Eq. (16) at `s = 1/2` (Wigner–Yanase skew-information product uncertainty equality):
for any two operators `A, B` with `I_ρ(A) > 0`, `I_ρ(B) > 0`, and either sign `t ∈ {1, -1}`,
`√(I_ρ(A) I_ρ(B)) · (1 + Ω - (1/4) Re Tr((ξ + η)(I - √ρ))) = t · (1/4) Re(i Tr(([A†,B] + [A,B†]) √ρ))`. -/
theorem wy_product_uncertainty_equality (ρ : MState d) (A B : Matrix d d ℂ)
    (hA : 0 < wySkewInfo ρ A) (hB : 0 < wySkewInfo ρ B) (t : ℝ) (ht : t ^ 2 = 1) :
    let S : Matrix d d ℂ := ρ.M.sqrt.mat
    let a : ℝ := Real.sqrt (wySkewInfo ρ A)
    let b : ℝ := Real.sqrt (wySkewInfo ρ B)
    let A' : Matrix d d ℂ := ((a⁻¹ : ℝ) : ℂ) • A
    let B' : Matrix d d ℂ := ((b⁻¹ : ℝ) : ℂ) • B
    let U : Matrix d d ℂ := A' + ((t : ℂ) * Complex.I) • B'
    let V : Matrix d d ℂ := A' - ((t : ℂ) * Complex.I) • B'
    let ξ : Matrix d d ℂ := Uᴴ * S * U
    let η : Matrix d d ℂ := V * S * Vᴴ
    let σ : Matrix d d ℂ := S - ρ.m
    let Ω : ℝ := (((Aᴴ * A + A * Aᴴ) * σ).trace).re / (4 * wySkewInfo ρ A) +
      (((Bᴴ * B + B * Bᴴ) * σ).trace).re / (4 * wySkewInfo ρ B)
    a * b * (1 + Ω - (1 / 4 : ℝ) * (((ξ + η) * (1 - S)).trace).re) =
      t * (1 / 4 : ℝ) * (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * S).trace).re := by
  intro S a b A' B' U V ξ η σ Ω
  have htC : (t : ℂ) ^ 2 = 1 := by exact_mod_cast ht
  have ha_sq : a ^ 2 = wySkewInfo ρ A := Real.sq_sqrt hA.le
  have hb_sq : b ^ 2 = wySkewInfo ρ B := Real.sq_sqrt hB.le
  have ha_pos : 0 < a := Real.sqrt_pos.mpr hA
  have hb_pos : 0 < b := Real.sqrt_pos.mpr hB
  have hti2 : ((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I) = -1 := by
    calc ((t : ℂ) * Complex.I) * ((t : ℂ) * Complex.I)
        = (t : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
      _ = 1 * (-1) := by rw [htC, Complex.I_mul_I]
      _ = -1 := by ring
  have hc1 : star ((t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) := by simp
  have hB4 :
      (((ξ + η).trace).re) =
        (((A'ᴴ * A' + A' * A'ᴴ) * S).trace).re + (((B'ᴴ * B' + B' * B'ᴴ) * S).trace).re -
          t * (Complex.I * ((matComm A'ᴴ B' + matComm A' B'ᴴ) * S).trace).re := by
    have hξ : ξ.trace = (U * Uᴴ * S).trace := by
      calc (Uᴴ * S * U).trace = ((Uᴴ * S) * U).trace := rfl
        _ = (U * (Uᴴ * S)).trace := Matrix.trace_mul_comm _ _
        _ = (U * Uᴴ * S).trace := by simp [Matrix.mul_assoc]
    have hη : η.trace = (Vᴴ * V * S).trace := by
      calc (V * S * Vᴴ).trace = ((V * S) * Vᴴ).trace := rfl
        _ = (Vᴴ * (V * S)).trace := Matrix.trace_mul_comm _ _
        _ = (Vᴴ * V * S).trace := by simp [Matrix.mul_assoc]
    have hmat :
        U * Uᴴ + Vᴴ * V + ((t : ℂ) * Complex.I) • (matComm A'ᴴ B' + matComm A' B'ᴴ) =
          (A'ᴴ * A' + A' * A'ᴴ) + (B'ᴴ * B' + B' * B'ᴴ) := by
      simp only [U, V, matComm, Matrix.conjTranspose_add, Matrix.conjTranspose_sub,
        Matrix.conjTranspose_smul, hc1, add_mul, mul_add, sub_mul, mul_sub,
        Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_neg, Matrix.neg_mul, Matrix.mul_neg,
        smul_smul, smul_add, smul_sub, hti2, neg_neg, one_smul]
      abel
    have htr := congrArg (fun Z : Matrix d d ℂ => ((Z * S).trace).re) hmat
    have hL :
        (((U * Uᴴ + Vᴴ * V + ((t : ℂ) * Complex.I) • (matComm A'ᴴ B' + matComm A' B'ᴴ)) * S).trace).re =
          ((U * Uᴴ * S).trace).re + ((Vᴴ * V * S).trace).re +
            t * (Complex.I * ((matComm A'ᴴ B' + matComm A' B'ᴴ) * S).trace).re := by
      rw [add_mul (U * Uᴴ + Vᴴ * V), add_mul (U * Uᴴ), Matrix.smul_mul, Matrix.trace_add,
        Matrix.trace_add, Matrix.trace_smul, smul_eq_mul, Complex.add_re, Complex.add_re,
        mul_assoc (t : ℂ) Complex.I, Complex.re_ofReal_mul]
    have hR :
        ((((A'ᴴ * A' + A' * A'ᴴ) + (B'ᴴ * B' + B' * B'ᴴ)) * S).trace).re =
          ((A'ᴴ * A' + A' * A'ᴴ) * S).trace.re + ((B'ᴴ * B' + B' * B'ᴴ) * S).trace.re := by
      rw [add_mul (A'ᴴ * A' + A' * A'ᴴ), Matrix.trace_add, Complex.add_re]
    rw [hL, hR] at htr
    rw [Matrix.trace_add, hξ, hη, Complex.add_re]
    linarith
  have hB6 :
      (((ξ + η) * S).trace).re =
        2 * ((S * A'ᴴ * S * A').trace).re + 2 * ((S * B'ᴴ * S * B').trace).re := by
    have hξS :
        (ξ * S).trace =
          (S * A'ᴴ * S * A').trace + (S * B'ᴴ * S * B').trace +
            ((t : ℂ) * Complex.I) * ((S * A'ᴴ * S * B').trace - (S * B'ᴴ * S * A').trace) := by
      have hcyc : (ξ * S).trace = (S * Uᴴ * S * U).trace := by
        calc (Uᴴ * S * U * S).trace = ((Uᴴ * S * U) * S).trace := rfl
          _ = (S * (Uᴴ * S * U)).trace := Matrix.trace_mul_comm _ _
          _ = (S * Uᴴ * S * U).trace := by simp [Matrix.mul_assoc]
      rw [hcyc]
      have hexp :
          S * Uᴴ * S * U =
            S * A'ᴴ * S * A' + S * B'ᴴ * S * B' +
              ((t : ℂ) * Complex.I) • (S * A'ᴴ * S * B' - S * B'ᴴ * S * A') := by
        simp only [U, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hc1,
          add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, neg_smul, smul_neg,
          Matrix.neg_mul, Matrix.mul_neg, smul_smul, smul_sub, hti2, neg_neg, one_smul]
        abel
      rw [hexp]
      simp [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul]
    have hηS :
        (η * S).trace =
          (S * A' * S * A'ᴴ).trace + (S * B' * S * B'ᴴ).trace -
            ((t : ℂ) * Complex.I) * ((S * B' * S * A'ᴴ).trace - (S * A' * S * B'ᴴ).trace) := by
      have hcyc : (η * S).trace = (S * V * S * Vᴴ).trace := by
        calc (V * S * Vᴴ * S).trace = ((V * S * Vᴴ) * S).trace := rfl
          _ = (S * (V * S * Vᴴ)).trace := Matrix.trace_mul_comm _ _
          _ = (S * V * S * Vᴴ).trace := by simp [Matrix.mul_assoc]
      rw [hcyc]
      have hexp :
          S * V * S * Vᴴ =
            S * A' * S * A'ᴴ + S * B' * S * B'ᴴ -
              ((t : ℂ) * Complex.I) • (S * B' * S * A'ᴴ - S * A' * S * B'ᴴ) := by
        simp only [V, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hc1,
          sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, neg_smul,
          Matrix.mul_neg, smul_smul, smul_sub, hti2, neg_neg, one_smul]
        abel
      rw [hexp]
      simp [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul]
    have hcycXY : ∀ X Y : Matrix d d ℂ, (S * X * S * Y).trace = (S * Y * S * X).trace := by
      intro X Y
      calc (S * X * S * Y).trace = ((S * X) * (S * Y)).trace := by simp [Matrix.mul_assoc]
        _ = ((S * Y) * (S * X)).trace := Matrix.trace_mul_comm _ _
        _ = (S * Y * S * X).trace := by simp [Matrix.mul_assoc]
    rw [add_mul, Matrix.trace_add, hξS, hηS,
      hcycXY A' A'ᴴ, hcycXY B' B'ᴴ, hcycXY B' A'ᴴ, hcycXY A' B'ᴴ]
    have hcancel :
        (S * A'ᴴ * S * A').trace + (S * B'ᴴ * S * B').trace +
            ((t : ℂ) * Complex.I) * ((S * A'ᴴ * S * B').trace - (S * B'ᴴ * S * A').trace) +
          ((S * A'ᴴ * S * A').trace + (S * B'ᴴ * S * B').trace -
            ((t : ℂ) * Complex.I) * ((S * A'ᴴ * S * B').trace - (S * B'ᴴ * S * A').trace)) =
          2 * (S * A'ᴴ * S * A').trace + 2 * (S * B'ᴴ * S * B').trace := by ring
    rw [hcancel]
    simp [Complex.add_re]
  have hdiff :
      (((ξ + η) * (1 - S)).trace).re =
        (((ξ + η).trace).re) - (((ξ + η) * S).trace).re := by
    rw [mul_sub, mul_one, Matrix.trace_sub, Complex.sub_re]
  have hscaleA :
      (((A'ᴴ * A' + A' * A'ᴴ) * S).trace).re - 2 * ((S * A'ᴴ * S * A').trace).re =
        2 + (((Aᴴ * A + A * Aᴴ) * σ).trace).re / wySkewInfo ρ A := by
    have h1 :
        ((A'ᴴ * A' + A' * A'ᴴ) * S).trace =
          (((a⁻¹ ^ 2 : ℝ) : ℂ)) * ((Aᴴ * A + A * Aᴴ) * S).trace := by
      have hm :
          (A'ᴴ * A' + A' * A'ᴴ) * S =
            (((a⁻¹ ^ 2 : ℝ) : ℂ)) • ((Aᴴ * A + A * Aᴴ) * S) := by
        simp only [A', Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, sq, Complex.ofReal_mul]
      rw [hm, Matrix.trace_smul, smul_eq_mul]
    have h2 :
        (S * A'ᴴ * S * A').trace =
          (((a⁻¹ ^ 2 : ℝ) : ℂ)) * (S * Aᴴ * S * A).trace := by
      have hm : S * A'ᴴ * S * A' = (((a⁻¹ ^ 2 : ℝ) : ℂ)) • (S * Aᴴ * S * A) := by
        simp only [A', Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, Complex.ofReal_mul]
      rw [hm, Matrix.trace_smul, smul_eq_mul]
    rw [h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hsplit : ((Aᴴ * A + A * Aᴴ) * S).trace.re =
        ((Aᴴ * A + A * Aᴴ) * ρ.m).trace.re + ((Aᴴ * A + A * Aᴴ) * σ).trace.re := by
      have hS_eq : S = ρ.m + σ := by simp [σ]
      conv_lhs => rw [hS_eq]
      rw [mul_add, Matrix.trace_add, Complex.add_re]
    rw [hsplit]
    have hwy := wySkewInfo_eq_trace_sub ρ A
    have ha_inv : a⁻¹ ^ 2 = (wySkewInfo ρ A)⁻¹ := by rw [inv_pow, ha_sq]
    rw [ha_inv]
    field_simp [ne_of_gt hA]
    linarith
  have hscaleB :
      (((B'ᴴ * B' + B' * B'ᴴ) * S).trace).re - 2 * ((S * B'ᴴ * S * B').trace).re =
        2 + (((Bᴴ * B + B * Bᴴ) * σ).trace).re / wySkewInfo ρ B := by
    have h1 :
        ((B'ᴴ * B' + B' * B'ᴴ) * S).trace =
          (((b⁻¹ ^ 2 : ℝ) : ℂ)) * ((Bᴴ * B + B * Bᴴ) * S).trace := by
      have hm :
          (B'ᴴ * B' + B' * B'ᴴ) * S =
            (((b⁻¹ ^ 2 : ℝ) : ℂ)) • ((Bᴴ * B + B * Bᴴ) * S) := by
        simp only [B', Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← smul_add, sq, Complex.ofReal_mul]
      rw [hm, Matrix.trace_smul, smul_eq_mul]
    have h2 :
        (S * B'ᴴ * S * B').trace =
          (((b⁻¹ ^ 2 : ℝ) : ℂ)) * (S * Bᴴ * S * B).trace := by
      have hm : S * B'ᴴ * S * B' = (((b⁻¹ ^ 2 : ℝ) : ℂ)) • (S * Bᴴ * S * B) := by
        simp only [B', Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
          Matrix.smul_mul, Matrix.mul_smul, smul_smul, sq, Complex.ofReal_mul]
      rw [hm, Matrix.trace_smul, smul_eq_mul]
    rw [h1, h2, Complex.re_ofReal_mul, Complex.re_ofReal_mul]
    have hsplit : ((Bᴴ * B + B * Bᴴ) * S).trace.re =
        ((Bᴴ * B + B * Bᴴ) * ρ.m).trace.re + ((Bᴴ * B + B * Bᴴ) * σ).trace.re := by
      have hS_eq : S = ρ.m + σ := by simp [σ]
      conv_lhs => rw [hS_eq]
      rw [mul_add, Matrix.trace_add, Complex.add_re]
    rw [hsplit]
    have hwy := wySkewInfo_eq_trace_sub ρ B
    have hb_inv : b⁻¹ ^ 2 = (wySkewInfo ρ B)⁻¹ := by rw [inv_pow, hb_sq]
    rw [hb_inv]
    field_simp [ne_of_gt hB]
    linarith
  have hcomm_scale :
      (Complex.I * ((matComm A'ᴴ B' + matComm A' B'ᴴ) * S).trace).re =
        (a⁻¹ * b⁻¹) * (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * S).trace).re := by
    have hmat :
        matComm A'ᴴ B' + matComm A' B'ᴴ =
          (((a⁻¹ * b⁻¹ : ℝ) : ℂ)) • (matComm Aᴴ B + matComm A Bᴴ) := by
      simp only [A', B', matComm, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub, smul_add, Complex.ofReal_mul]
      have hcm : ((b⁻¹ : ℝ) : ℂ) * ((a⁻¹ : ℝ) : ℂ) = ((a⁻¹ : ℝ) : ℂ) * ((b⁻¹ : ℝ) : ℂ) :=
        mul_comm _ _
      rw [hcm]
    rw [hmat, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, mul_left_comm, Complex.re_ofReal_mul]
  have hB7 :
      (((ξ + η) * (1 - S)).trace).re =
        4 + 4 * Ω - t * (a⁻¹ * b⁻¹) * (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * S).trace).re := by
    rw [hdiff, hB4, hB6, hcomm_scale]
    have hΩ4 :
        4 * Ω =
          (((Aᴴ * A + A * Aᴴ) * σ).trace).re / wySkewInfo ρ A +
            (((Bᴴ * B + B * Bᴴ) * σ).trace).re / wySkewInfo ρ B := by
      simp only [Ω]; ring
    linarith
  have hmul :
      1 + Ω - (1 / 4 : ℝ) * (((ξ + η) * (1 - S)).trace).re =
        t * (1 / 4 : ℝ) * (a⁻¹ * b⁻¹) *
          (Complex.I * ((matComm Aᴴ B + matComm A Bᴴ) * S).trace).re := by
    linarith
  rw [hmul]
  field_simp [ne_of_gt ha_pos, ne_of_gt hb_pos]

/-- Corollary 1, Eq. (19) at `s = 1/2`: product of standard deviations is bounded below by the
geometric mean of Wigner–Yanase skew informations. -/
theorem wy_product_uncertainty_corollary (ρ : MState d) (A B : Matrix d d ℂ) :
    Real.sqrt (wySkewInfo ρ A * wySkewInfo ρ B) ≤ opStdDev ρ A * opStdDev ρ B := by
  rw [Real.sqrt_mul (wySkewInfo_nonneg ρ A)]
  exact mul_le_mul (Real.sqrt_le_sqrt (wySkewInfo_le_opVar ρ A))
    (Real.sqrt_le_sqrt (wySkewInfo_le_opVar ρ B))
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

end QatlibQuantumInformation.Papers.SkewInfoUR24
