module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# An uncertainty relation in the case of four observables (Minyi Huang 2025)

Formalization of Minyi Huang, *An uncertainty relation in the case of four observables*,
`arXiv:2512.24950v2` (2025/2026), covering:

* **Sec. II (Eqs. `4`–`11`)**: the 2×2 block operator `R` (Eq. `4`), its exact product `R R†`
  blocks `R₁, R₂, R₃, R₄`, positivity of `Tr((μ ⊗ ν) R R†) ≥ 0` for any 2×2 density matrix
  `μ = [[cos² α, r], [r*, sin² α]]` with `|r|² ≤ cos² α sin² α`, the trace expansion (Eq. `5`),
  complex Cauchy–Schwarz and scalar bound (Eqs. `6`–`9`), optimal `(α, r)` saturation (Eq. `10`),
  and the four-observable sum uncertainty relation (Eq. `11`) with tight constant `1 / √3`
  (explicitly clarifying that the sum `∑_{i<j, k<l}` ranges over the 3 unordered complementary
  pairings `(12,34)`, `(13,24)`, `(14,23)`).
* **Sec. III (Eqs. `12`–`14`, `2`–`3`)**: unified derivation of the two-observable Robertson
  uncertainty relation (Eqs. `12`–`14`) and the three-observable summation and product
  uncertainty relations (Eqs. `3` and `2`).
* **Sec. IV (Eqs. `15`–`17`, Fig. 1)**: explicit non-commuting 2×2 tightness family saturating
  Eq. `11` with constant `1 / √3`; proof that `k₄ < 1 / √3` via Eqs. `16`–`17` (also
  recording and witnessing the missing absolute value / sign typo in the paper's intermediate
  formula `∑ 2 Im(c e^{-i β_j})` on p. 3); and the analytic Fig. 1 family
  `ν(t) = diag(1 - t, t)` with `∑ (ΔH_j)² = 3 + 4t - 4t² ≥ 3 |1 - 2t|`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.FourObsUR25

open scoped BigOperators Matrix ComplexOrder Kronecker
open Complex

section Aux

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Conjugation fixes coerced reals. -/
private theorem star_coe_real (x : ℝ) : star ((x : ℝ) : ℂ) = ((x : ℝ) : ℂ) := by
  rw [Complex.star_def]
  exact Complex.conj_ofReal x

private theorem star_I : star (Complex.I : ℂ) = -Complex.I := by
  rw [Complex.star_def]
  exact Complex.conj_I

private theorem star_mul_self_coe (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def]
  exact (RCLike.conj_mul z).trans (Complex.ofReal_pow _ _).symm

private theorem re_star_mul_self (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [star_mul_self_coe, Complex.ofReal_re]

private theorem im_star_mul_self (z : ℂ) : (star z * z).im = 0 := by
  rw [star_mul_self_coe, Complex.ofReal_im]

private theorem re_ofReal_mul (t : ℝ) (z : ℂ) : (((t : ℝ) : ℂ) * z).re = t * z.re := by
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem im_ofReal_mul (t : ℝ) (z : ℂ) : (((t : ℝ) : ℂ) * z).im = t * z.im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private theorem re_conj_add_self (z : ℂ) : (z + star z).re = 2 * z.re := by
  rw [Complex.add_re, Complex.star_def, Complex.conj_re]
  ring

private theorem im_conj_add_self (z : ℂ) : (z + star z).im = 0 := by
  rw [Complex.add_im, Complex.star_def, Complex.conj_im]
  ring

private theorem norm_sq_of_re_zero (z : ℂ) (hz : z.re = 0) : ‖z‖ ^ 2 = z.im ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, hz]
  ring

private theorem norm_sq_of_im_form (b c : ℝ) :
    ‖(b : ℂ) + (c : ℂ) * Complex.I‖ ^ 2 = b ^ 2 + c ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im]
  ring

private theorem norm_sq_sub_I_mul (X Y : ℂ) (hX : X.re = 0) (hY : Y.re = 0) :
    ‖Y - Complex.I * X‖ ^ 2 = X.im ^ 2 + Y.im ^ 2 := by
  have hX' : X = (X.im : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im X]
    rw [hX]
    simp
  have hY' : Y = (Y.im : ℂ) * Complex.I := by
    conv_lhs => rw [← Complex.re_add_im Y]
    rw [hY]
    simp
  have key : ‖Y - Complex.I * X‖ ^ 2 = ‖(X.im : ℂ) + (Y.im : ℂ) * Complex.I‖ ^ 2 := by
    conv_lhs => rw [hX', hY']
    have h1 : Complex.I * ((X.im : ℂ) * Complex.I) = -(X.im : ℂ) := by
      rw [mul_left_comm, Complex.I_mul_I, mul_neg_one]
    rw [h1, sub_neg_eq_add, add_comm]
  rw [key, norm_sq_of_im_form]

private theorem re_smul_conj_mul (t : ℝ) (z : ℂ) : (((t : ℝ) : ℂ) * (star z * z)).re = t * ‖z‖ ^ 2 := by
  rw [star_mul_self_coe, ← Complex.ofReal_mul, Complex.ofReal_re]

private theorem im_mul_ofReal (c : ℝ) (z : ℂ) : (((c : ℝ) : ℂ) * z).im = c * z.im := by
  rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

omit [Fintype d] [DecidableEq d] in
private theorem smul_smul' (a b : ℂ) (Y : Matrix d d ℂ) : a • (b • Y) = (a * b) • Y := by
  ext i j
  show a * (b * Y i j) = (a * b) * Y i j
  ring

/-- `exp (i β) = cos β + i sin β` for real `β`, with real cosine and sine. -/
private theorem exp_I_sin (β : ℝ) : Complex.exp (((β : ℝ) : ℂ) * Complex.I) =
    ((Real.cos β : ℝ) : ℂ) + ((Real.sin β : ℝ) : ℂ) * Complex.I := by
  rw [Complex.exp_mul_I, ← Complex.ofReal_sin, ← Complex.ofReal_cos]

/-- `|e^{iδ} - e^{-iδ}| = 2 |sin δ|`. -/
private theorem norm_exp_I_sub (δ : ℝ) :
    ‖Complex.exp (((δ : ℝ) : ℂ) * Complex.I) - Complex.exp (-(((δ : ℝ) : ℂ) * Complex.I))‖ =
      2 * |Real.sin δ| := by
  rw [exp_I_sin, show -(((δ : ℝ) : ℂ) * Complex.I) = ((-δ : ℝ) : ℂ) * Complex.I by
    push_cast
    ring, exp_I_sin, Real.cos_neg, Real.sin_neg, Complex.ofReal_neg]
  have hz : ((Real.cos δ : ℝ) : ℂ) + ((Real.sin δ : ℝ) : ℂ) * Complex.I -
      (((Real.cos δ : ℝ) : ℂ) + -((Real.sin δ : ℝ) : ℂ) * Complex.I) =
      2 * Complex.I * ((Real.sin δ : ℝ) : ℂ) := by
    ring
  rw [hz, norm_mul, norm_mul, Complex.norm_two, Complex.norm_I, Complex.norm_real,
    Real.norm_eq_abs, mul_one]

private theorem quad_key (u v A B ρ R : ℝ) (hu : 0 ≤ u) (hv : 0 ≤ v) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hρuv : ρ ≤ u * v) (hR2 : R ^ 2 ≤ ρ * (A * B)) :
    0 ≤ u * A + v * B + 2 * R := by
  have hSnn : 0 ≤ u * A + v * B := add_nonneg (mul_nonneg hu hA) (mul_nonneg hv hB)
  have hTsq : (2 * R) ^ 2 ≤ (u * A + v * B) ^ 2 := by
    have h1 := sq_nonneg (u * A - v * B)
    have h2 := mul_nonneg (mul_nonneg hA hB) (sub_nonneg.mpr hρuv)
    nlinarith
  have hge : -(u * A + v * B) ≤ 2 * R := by
    by_contra h
    push Not at h
    have h1 : u * A + v * B + 2 * R < 0 := by linarith
    have h2 : 0 < u * A + v * B - 2 * R := by linarith
    have hneg : (u * A + v * B - 2 * R) * (u * A + v * B + 2 * R) < 0 :=
      mul_neg_of_pos_of_neg h2 h1
    nlinarith
  linarith

private theorem cs_key (e1 e2 p q A B : ℝ) (hid : e1 ^ 2 + e2 ^ 2 = A * B) :
    (e1 * p + e2 * q) ^ 2 ≤ (p ^ 2 + q ^ 2) * (A * B) := by
  nlinarith [sq_nonneg (e1 * q - e2 * p)]

/-- Saturation of the quadratic test family: if `S + (cos² α - sin² α) a + 2 t w ≥ 0` for all
admissible `(α, t)` with `t² w ≤ cos² α sin² α`, then `√(a² + w) ≤ S`. -/
private theorem quad_saturation (S a w : ℝ) (hw : 0 ≤ w)
    (h : ∀ α t : ℝ, t ^ 2 * w ≤ Real.cos α ^ 2 * Real.sin α ^ 2 →
      0 ≤ S + (Real.cos α ^ 2 - Real.sin α ^ 2) * a + 2 * t * w) :
    Real.sqrt (a ^ 2 + w) ≤ S := by
  rw [Real.sqrt_le_iff]
  refine ⟨?_, ?_⟩
  · have h0 := h 0 0 (by simp)
    have h1 := h (Real.pi / 2) 0 (by simp [Real.cos_pi_div_two, Real.sin_pi_div_two])
    norm_num at h0 h1
    linarith
  · by_cases hN : a ^ 2 + w = 0
    · have ha : a = 0 := by nlinarith [sq_nonneg a]
      have hw0 : w = 0 := by nlinarith [sq_nonneg a]
      have h0 := h 0 0 (by simp)
      norm_num at h0
      rw [ha] at h0
      rw [ha, hw0]
      nlinarith [sq_nonneg S]
    · have hNpos : 0 < Real.sqrt (a ^ 2 + w) :=
        Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) (Ne.symm hN))
      have hNsq : Real.sqrt (a ^ 2 + w) ^ 2 = a ^ 2 + w := Real.sq_sqrt (by positivity)
      set N := Real.sqrt (a ^ 2 + w) with hNdef
      have haN : |a| ≤ N := Real.abs_le_sqrt (by nlinarith [sq_nonneg w])
      have hb : |a / N| ≤ 1 := by
        rw [abs_div, abs_of_pos hNpos]
        exact (div_le_one hNpos).mpr haN
      have hb' := abs_le.mp hb
      have hb1 : -(a / N) ≤ 1 := by linarith
      have hb2 : -1 ≤ -(a / N) := by linarith
      have hc : Real.cos (Real.arccos (-(a / N))) = -(a / N) := Real.cos_arccos hb2 hb1
      obtain ⟨α, hα⟩ : ∃ α : ℝ, 2 * α = Real.arccos (-(a / N)) :=
        ⟨Real.arccos (-(a / N)) / 2, by ring⟩
      have hct : Real.cos (2 * α) = 2 * Real.cos α ^ 2 - 1 := Real.cos_two_mul α
      rw [hα, hc] at hct
      have htrig : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
      have hcos2 : 2 * Real.cos α ^ 2 = 1 - a / N := by linarith
      have hsin2 : 2 * Real.sin α ^ 2 = 1 + a / N := by linarith
      have hprod : Real.cos α ^ 2 * Real.sin α ^ 2 = w / (4 * N ^ 2) := by
        have h1 : (2 * Real.cos α ^ 2) * (2 * Real.sin α ^ 2) =
            4 * (Real.cos α ^ 2 * Real.sin α ^ 2) := by ring
        rw [hcos2, hsin2] at h1
        have h2 : (1 - a / N) * (1 + a / N) = w / N ^ 2 := by
          field_simp [ne_of_gt hNpos]; nlinarith [hNsq]
        calc Real.cos α ^ 2 * Real.sin α ^ 2 = ((1 - a / N) * (1 + a / N)) / 4 := by
                rw [h1]
                ring
              _ = (w / N ^ 2) / 4 := by rw [h2]
              _ = w / (4 * N ^ 2) := by ring
      have htw : (-1 / (2 * N)) ^ 2 * w ≤ Real.cos α ^ 2 * Real.sin α ^ 2 := by
        have heq : (-1 / (2 * N)) ^ 2 * w = w / (4 * N ^ 2) := by
          field_simp [ne_of_gt hNpos]; ring
        rw [heq, hprod]
      have hS := h α (-1 / (2 * N)) htw
      have hid : ((1 - a / N) / 2 - (1 + a / N) / 2) * a + 2 * (-1 / (2 * N)) * w = -N := by
        field_simp [ne_of_gt hNpos]; nlinarith [hNsq]
      have hcos' : Real.cos α ^ 2 = (1 - a / N) / 2 := by linarith
      have hsin' : Real.sin α ^ 2 = (1 + a / N) / 2 := by linarith
      rw [hcos', hsin'] at hS
      have hSN : N ≤ S := by linarith
      have hprod2 : 0 ≤ (S - N) * (S + N) := mul_nonneg (by linarith) (by linarith)
      nlinarith [hNsq]

omit [DecidableEq d] in
/-- Trace of a product with a Kronecker factor, as a sum over the `2×2` blocks of `M`. -/
private theorem trace_kronecker_mul (μ : Matrix (Fin 2) (Fin 2) ℂ) (ν : Matrix d d ℂ)
    (M : Matrix (Fin 2 × d) (Fin 2 × d) ℂ) :
    ((μ ⊗ₖ ν) * M).trace =
      ∑ i, ∑ j, μ i j * (ν * Matrix.of fun k k' => M (j, k) (i, k')).trace := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Finset.mul_sum, Matrix.of_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm
    (f := fun (k : d) (j : Fin 2) => ∑ k' : d, μ i j * ν k k' * M (j, k') (i, k))]
  exact Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun k' _ => by ring

/-- Real part of the saturated linear combination of Eq. (5). -/
private theorem re_combination (r x y z : ℂ) (u v : ℝ) (huv : u + v = 1) :
    (((u : ℂ) * (x - Complex.I * y) + r * z + (star r * star z + (v : ℂ) * (x + Complex.I * y))).re) =
      x.re + (u - v) * y.im + 2 * (r * z).re := by
  have h1 : (Complex.I * y).re = -y.im := by simp
  have h2 : (star r * star z).re = (r * z).re := by
    rw [show star r * star z = star (r * z) from by rw [star_mul]; ring]
    rw [Complex.star_def]
    exact Complex.conj_re (r * z)
  rw [add_assoc]
  simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    h1, h2]
  linear_combination huv * x.re

end Aux

section General

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Operator commutator `[A, B] = A B - B A`. -/
def comm (A B : Matrix d d ℂ) : Matrix d d ℂ :=
  A * B - B * A

/-- Expectation value `⟨A⟩_ν = Tr(ν A)`. -/
def expVal (ν : MState d) (A : Matrix d d ℂ) : ℂ :=
  (ν.m * A).trace

/-- Real expectation value `Re Tr(ν A)`. -/
def expValRe (ν : MState d) (A : Matrix d d ℂ) : ℝ :=
  (expVal ν A).re

/-- Variance `(ΔH)² = Re Tr(ν H²) - (Re Tr(ν H))²`. -/
def obsVar (ν : MState d) (H : Matrix d d ℂ) : ℝ :=
  ((ν.m * (H * H)).trace).re - (expValRe ν H) ^ 2

/-- Centered observable `H - ⟨H⟩_ν I`. -/
def centered (ν : MState d) (H : Matrix d d ℂ) : Matrix d d ℂ :=
  H - (expValRe ν H : ℂ) • (1 : Matrix d d ℂ)

/-- Variance of the zero observable vanishes. -/
theorem obsVar_zero (ν : MState d) : obsVar ν 0 = 0 := by
  simp [obsVar, expValRe, expVal]

/-- Centered observable has the same commutator with any other observable. -/
theorem comm_centered (ν : MState d) (A B : Matrix d d ℂ) :
    comm (centered ν A) (centered ν B) = comm A B := by
  unfold comm centered
  ext i j
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Centering preserves Hermiticity. -/
theorem centered_isHermitian (ν : MState d) {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    (centered ν H).IsHermitian := by
  unfold centered
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hH.eq, RCLike.star_def, Complex.conj_ofReal]

/-- For a Hermitian matrix `H` and state `ν`, `Tr(ν H)` is real. -/
theorem expVal_eq_ofReal (ν : MState d) {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    expVal ν H = (expValRe ν H : ℂ) := by
  have hconj : star (expVal ν H) = expVal ν H := by
    unfold expVal
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hH.eq, ν.Hermitian.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hconj
    rw [RCLike.star_def, Complex.conj_im] at him
    simp [expValRe]
    linarith

/-- For a Hermitian matrix `H`, `Re Tr(ν (H - ⟨H⟩ I)²) = obsVar ν H`. -/
theorem trace_centered_sq_eq_obsVar (ν : MState d) {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    ((ν.m * (centered ν H * centered ν H)).trace).re = obsVar ν H := by
  have htr : ν.m.trace = 1 := ν.tr'
  have hmul : ν.m * (centered ν H * centered ν H) =
      ν.m * (H * H) - (2 * (expValRe ν H : ℂ)) • (ν.m * H) +
        ((expValRe ν H : ℂ) ^ 2) • ν.m := by
    unfold centered
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, htr]
  change ((ν.m * (H * H)).trace - (2 * (expValRe ν H : ℂ)) * expVal ν H +
    (expValRe ν H : ℂ) ^ 2 * 1).re = obsVar ν H
  rw [expVal_eq_ofReal ν hH]
  simp only [obsVar, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.re_ofNat, Complex.im_ofNat, mul_zero, sub_zero, mul_one,
    ← Complex.ofReal_pow]
  ring

/-- For Hermitian `A, B`, `Tr(ν (i [A, B]))` is real, so `Tr(ν [A, B])` is purely imaginary. -/
theorem expVal_comm_re_zero (ν : MState d) {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (expVal ν (comm A B)).re = 0 := by
  have hconj : star (expVal ν (comm A B)) = -expVal ν (comm A B) := by
    unfold expVal comm
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_sub,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq, ν.Hermitian.eq,
      Matrix.sub_mul, Matrix.trace_sub, Matrix.mul_sub, Matrix.trace_sub]
    have h1 : (B * A * ν.m).trace = (ν.m * (B * A)).trace := Matrix.trace_mul_comm (B * A) ν.m
    have h2 : (A * B * ν.m).trace = (ν.m * (A * B)).trace := Matrix.trace_mul_comm (A * B) ν.m
    rw [h1, h2]
    ring
  have hre := congrArg Complex.re hconj
  rw [RCLike.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- Eq. (4): the 2×2 block operator `R = [[H₁ + iH₂, iH₃ + H₄], [iH₃ - H₄, H₁ - iH₂]]`. -/
def blockR (H₁ H₂ H₃ H₄ : Matrix d d ℂ) : Matrix (Fin 2 × d) (Fin 2 × d) ℂ :=
  Matrix.of fun p q =>
    match p.1, q.1 with
    | 0, 0 => (H₁ + Complex.I • H₂) p.2 q.2
    | 0, 1 => (Complex.I • H₃ + H₄) p.2 q.2
    | 1, 0 => (Complex.I • H₃ - H₄) p.2 q.2
    | 1, 1 => (H₁ - Complex.I • H₂) p.2 q.2

/-- The 2×2 ancillary state `μ(α, r) = [[cos² α, r], [r*, sin² α]]` (Sec. II p. 2). -/
def ancillaMu (α : ℝ) (r : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.cos α ^ 2 : ℝ) : ℂ), r; star r, ((Real.sin α ^ 2 : ℝ) : ℂ)]

/-- Hermiticity of the ancillary matrix `μ(α, r)`. -/
theorem ancillaMu_herm (α : ℝ) (r : ℂ) : (ancillaMu α r)ᴴ = ancillaMu α r := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact star_coe_real _
  · exact star_star r
  · rfl
  · exact star_coe_real _

/-- Positivity of `μ(α, r)` whenever `‖r‖² ≤ cos² α sin² α` (Sec. II p. 2). -/
theorem ancillaMu_posSemidef (α : ℝ) (r : ℂ)
    (hr : ‖r‖ ^ 2 ≤ Real.cos α ^ 2 * Real.sin α ^ 2) :
    (ancillaMu α r).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨ancillaMu_herm α r, fun x => ?_⟩
  have hquad : star x ⬝ᵥ (ancillaMu α r).mulVec x =
      star (x 0) * (((Real.cos α ^ 2 : ℝ) : ℂ) * x 0 + r * x 1) +
      star (x 1) * (star r * x 0 + ((Real.sin α ^ 2 : ℝ) : ℂ) * x 1) := by
    simp [dotProduct, Matrix.mulVec, ancillaMu, Fin.sum_univ_two]
  set a := (x 0).re with ha
  set b := (x 0).im with hb
  set c := (x 1).re with hc
  set e := (x 1).im with he
  set p := r.re with hp
  set q := r.im with hq
  have hQ : star (x 0) * (((Real.cos α ^ 2 : ℝ) : ℂ) * x 0 + r * x 1) +
      star (x 1) * (star r * x 0 + ((Real.sin α ^ 2 : ℝ) : ℂ) * x 1) =
      ((Real.cos α ^ 2 : ℝ) : ℂ) * (star (x 0) * x 0) +
        ((Real.sin α ^ 2 : ℝ) : ℂ) * (star (x 1) * x 1) +
        (star (x 0) * r * x 1 + star (star (x 0) * r * x 1)) := by
    have hconj : star (x 1) * (star r * x 0) = star (star (x 0) * r * x 1) := by
      rw [star_mul, star_mul, star_star]
    rw [mul_add, mul_add, hconj]
    ring
  have him : (star (x 0) * (((Real.cos α ^ 2 : ℝ) : ℂ) * x 0 + r * x 1) +
      star (x 1) * (star r * x 0 + ((Real.sin α ^ 2 : ℝ) : ℂ) * x 1)).im = 0 := by
    rw [hQ, Complex.add_im, Complex.add_im, im_conj_add_self, im_ofReal_mul, im_ofReal_mul,
      im_star_mul_self, im_star_mul_self]
    ring
  have hre_eq : (star (x 0) * (((Real.cos α ^ 2 : ℝ) : ℂ) * x 0 + r * x 1) +
      star (x 1) * (star r * x 0 + ((Real.sin α ^ 2 : ℝ) : ℂ) * x 1)).re =
      Real.cos α ^ 2 * (a ^ 2 + b ^ 2) + Real.sin α ^ 2 * (c ^ 2 + e ^ 2) +
        2 * ((a * c + b * e) * p + (b * c - a * e) * q) := by
    rw [hQ, Complex.add_re, Complex.add_re, re_conj_add_self, re_ofReal_mul, re_ofReal_mul,
      re_star_mul_self, re_star_mul_self]
    rw [show ‖x 0‖ ^ 2 = a ^ 2 + b ^ 2 from by
        rw [Complex.sq_norm, Complex.normSq_apply, ha, hb]
        ring,
      show ‖x 1‖ ^ 2 = c ^ 2 + e ^ 2 from by
        rw [Complex.sq_norm, Complex.normSq_apply, hc, he]
        ring,
      show (star (x 0) * r * x 1).re = (a * c + b * e) * p + (b * c - a * e) * q from by
        rw [Complex.star_def]
        simp only [Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im]
        rw [ha, hb, hc, he, hp, hq]
        ring]
  have hid : (a * c + b * e) ^ 2 + (b * c - a * e) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + e ^ 2) := by
    ring
  have hrn : ‖r‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply, hp, hq]
    ring
  have hcs := cs_key (a * c + b * e) (b * c - a * e) p q (a ^ 2 + b ^ 2) (c ^ 2 + e ^ 2) hid
  rw [← hrn] at hcs
  have hkey := quad_key (Real.cos α ^ 2) (Real.sin α ^ 2) (a ^ 2 + b ^ 2) (c ^ 2 + e ^ 2)
    (‖r‖ ^ 2) ((a * c + b * e) * p + (b * c - a * e) * q)
    (by positivity) (by positivity) (by positivity) (by positivity) hr hcs
  have hge : 0 ≤ (star (x 0) * (((Real.cos α ^ 2 : ℝ) : ℂ) * x 0 + r * x 1) +
      star (x 1) * (star r * x 0 + ((Real.sin α ^ 2 : ℝ) : ℂ) * x 1)).re := by
    rw [hre_eq]
    exact hkey
  rw [hquad]
  exact Complex.nonneg_iff.mpr ⟨hge, him.symm⟩

/-- Positivity of `Tr((μ ⊗ ν) (R R†)) ≥ 0` for any positive semidefinite `μ` and state `ν`. -/
theorem trace_kronecker_RR_nonneg {μ : Matrix (Fin 2) (Fin 2) ℂ} (hμ : μ.PosSemidef)
    (ν : MState d) (R : Matrix (Fin 2 × d) (Fin 2 × d) ℂ) :
    0 ≤ (((μ ⊗ₖ ν.m) * (R * Rᴴ)).trace).re := by
  have hρ : (μ ⊗ₖ ν.m).PosSemidef := hμ.PosSemidef_kronecker ν.psd
  have h1 : (Rᴴ * (μ ⊗ₖ ν.m) * R).PosSemidef := hρ.conjTranspose_mul_mul_same R
  have htr : ((μ ⊗ₖ ν.m) * (R * Rᴴ)).trace = (Rᴴ * (μ ⊗ₖ ν.m) * R).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]
  rw [htr]
  exact (RCLike.nonneg_iff.mp h1.trace_nonneg).1

/-- Eq. (5): exact trace expansion of `Tr((μ(α, r) ⊗ ν) R R†)` for four Hermitian observables. -/
theorem trace_prod_blockR_eq5 (ν : MState d) (α : ℝ) (r : ℂ)
    {H₁ H₂ H₃ H₄ : Matrix d d ℂ}
    (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) (h3 : H₃.IsHermitian) (h4 : H₄.IsHermitian) :
    (((ancillaMu α r ⊗ₖ ν.m) * (blockR H₁ H₂ H₃ H₄ * (blockR H₁ H₂ H₃ H₄)ᴴ)).trace).re =
      ((ν.m * (H₁ * H₁)).trace).re + ((ν.m * (H₂ * H₂)).trace).re +
      ((ν.m * (H₃ * H₃)).trace).re + ((ν.m * (H₄ * H₄)).trace).re +
      (Real.cos α ^ 2 - Real.sin α ^ 2) *
        (expVal ν (comm H₁ H₂) - expVal ν (comm H₃ H₄)).im +
      2 * (r * ((expVal ν (comm H₁ H₄) - expVal ν (comm H₂ H₃)) -
        Complex.I * (expVal ν (comm H₁ H₃) + expVal ν (comm H₂ H₄)))).re := by
  set R := blockR H₁ H₂ H₃ H₄ with hR
  set A := H₁ + Complex.I • H₂ with hA
  set B := Complex.I • H₃ + H₄ with hB
  set C := Complex.I • H₃ - H₄ with hC
  set D := H₁ - Complex.I • H₂ with hD
  have hii : ∀ X : Matrix d d ℂ, Complex.I • (Complex.I • X) = -X := by
    intro X
    ext i j
    show (Complex.I • (Complex.I • X)) i j = -(X i j)
    rw [show (Complex.I • (Complex.I • X)) i j = Complex.I * (Complex.I * X i j) from rfl,
      ← mul_assoc, Complex.I_mul_I, neg_one_mul]
  have hA_adj : Aᴴ = D := by
    simp only [hA, hD, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h1.eq, h2.eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hD_adj : Dᴴ = A := by
    simp only [hA, hD, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h1.eq, h2.eq,
      Complex.star_def, Complex.conj_I, neg_smul, sub_neg_eq_add]
  have hB_adj : Bᴴ = -C := by
    have hB' : Bᴴ = (star (Complex.I : ℂ)) • H₃ + H₄ := by
      simp only [hB, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, h3.eq, h4.eq]
    rw [hB', star_I, hC, neg_smul, neg_sub, sub_eq_add_neg]
    abel
  have hC_adj : Cᴴ = -B := by
    have hC' : Cᴴ = (star (Complex.I : ℂ)) • H₃ - H₄ := by
      simp only [hC, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, h3.eq, h4.eq]
    rw [hC', star_I, hB, neg_smul, sub_eq_add_neg, neg_add]
  have hRR00 : ∀ i j, (R * Rᴴ) (0, i) (0, j) = (A * D - B * C) i j := by
    intro i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    change (∑ k, A i k * (Aᴴ) k j) + (∑ k, B i k * (Bᴴ) k j) = _
    rw [hA_adj, hB_adj]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  have hRR11 : ∀ i j, (R * Rᴴ) (1, i) (1, j) = (D * A - C * B) i j := by
    intro i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    change (∑ k, C i k * (Cᴴ) k j) + (∑ k, D i k * (Dᴴ) k j) = _
    rw [hC_adj, hD_adj]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  have hRR10 : ∀ i j, (R * Rᴴ) (1, i) (0, j) = (C * D - D * C) i j := by
    intro i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    change (∑ k, C i k * (Aᴴ) k j) + (∑ k, D i k * (Bᴴ) k j) = _
    rw [hA_adj, hB_adj]
    simp only [Matrix.sub_apply, Matrix.mul_apply, Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
    ring
  have hRR01 : ∀ i j, (R * Rᴴ) (0, i) (1, j) = (-A * B + B * A) i j := by
    intro i j
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    change (∑ k, A i k * (Cᴴ) k j) + (∑ k, B i k * (Dᴴ) k j) = _
    rw [hC_adj, hD_adj]
    simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.neg_apply, mul_neg, neg_mul,
      Finset.sum_neg_distrib]
  have htr := trace_kronecker_mul (ancillaMu α r) ν.m (R * Rᴴ)
  have h00 : Matrix.of (fun k k' => (R * Rᴴ) (0, k) (0, k')) = A * D - B * C := by
    ext k k'
    exact hRR00 k k'
  have h01 : Matrix.of (fun k k' => (R * Rᴴ) (0, k) (1, k')) = -A * B + B * A := by
    ext k k'
    exact hRR01 k k'
  have h10 : Matrix.of (fun k k' => (R * Rᴴ) (1, k) (0, k')) = C * D - D * C := by
    ext k k'
    exact hRR10 k k'
  have h11 : Matrix.of (fun k k' => (R * Rᴴ) (1, k) (1, k')) = D * A - C * B := by
    ext k k'
    exact hRR11 k k'
  have hAD : A * D - B * C = H₁ * H₁ + H₂ * H₂ + H₃ * H₃ + H₄ * H₄ -
      Complex.I • comm H₁ H₂ + Complex.I • comm H₃ H₄ := by
    simp only [hA, hB, hC, hD, comm, Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul,
      Matrix.mul_smul, smul_add, smul_sub, hii]
    abel
  have hDA : D * A - C * B = H₁ * H₁ + H₂ * H₂ + H₃ * H₃ + H₄ * H₄ +
      Complex.I • comm H₁ H₂ - Complex.I • comm H₃ H₄ := by
    simp only [hA, hB, hC, hD, comm, Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul,
      Matrix.mul_smul, smul_sub, hii]
    abel
  have hCD : C * D - D * C = comm H₁ H₄ - comm H₂ H₃ -
      Complex.I • (comm H₁ H₃ + comm H₂ H₄) := by
    simp only [hC, hD, comm, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_sub, hii]
    abel
  have hAB : -A * B + B * A = (C * D - D * C)ᴴ := by
    simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hC_adj, hD_adj,
      Matrix.mul_neg, Matrix.neg_mul]
    abel
  have hconj_tr : (ν.m * (C * D - D * C)ᴴ).trace = star ((ν.m * (C * D - D * C)).trace) := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ν.Hermitian.eq]
    exact Matrix.trace_mul_comm _ _
  have htr_sum : (ν.m * (H₁ * H₁ + H₂ * H₂ + H₃ * H₃ + H₄ * H₄)).trace =
      (ν.m * (H₁ * H₁)).trace + (ν.m * (H₂ * H₂)).trace +
      (ν.m * (H₃ * H₃)).trace + (ν.m * (H₄ * H₄)).trace := by
    simp only [Matrix.mul_add, Matrix.trace_add]
  have h1_tr : (ν.m * (H₁ * H₁ + H₂ * H₂ + H₃ * H₃ + H₄ * H₄ - Complex.I • comm H₁ H₂ +
      Complex.I • comm H₃ H₄)).trace =
      (ν.m * (H₁ * H₁ + H₂ * H₂ + H₃ * H₃ + H₄ * H₄)).trace -
      Complex.I * (expVal ν (comm H₁ H₂) - expVal ν (comm H₃ H₄)) := by
    simp only [expVal, comm, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  have h2_tr : (ν.m * (H₁ * H₁ + H₂ * H₂ + H₃ * H₃ + H₄ * H₄ + Complex.I • comm H₁ H₂ -
      Complex.I • comm H₃ H₄)).trace =
      (ν.m * (H₁ * H₁ + H₂ * H₂ + H₃ * H₃ + H₄ * H₄)).trace +
      Complex.I * (expVal ν (comm H₁ H₂) - expVal ν (comm H₃ H₄)) := by
    simp only [expVal, comm, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
    ring
  have h3_tr : (ν.m * (comm H₁ H₄ - comm H₂ H₃ - Complex.I • (comm H₁ H₃ + comm H₂ H₄))).trace =
      (expVal ν (comm H₁ H₄) - expVal ν (comm H₂ H₃)) -
      Complex.I * (expVal ν (comm H₁ H₃) + expVal ν (comm H₂ H₄)) := by
    simp only [expVal, comm, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_add,
      Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul]
  rw [htr]
  simp only [Fin.sum_univ_two]
  simp only [ancillaMu, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one]
  rw [h00, h01, h10, h11, hAB, hconj_tr, hAD, hDA, hCD, h1_tr, h2_tr, h3_tr, htr_sum,
    re_combination r _ _ _ _ _ (Real.cos_sq_add_sin_sq α)]
  simp only [Complex.add_re]

/-- Eq. (10) (and Eqs. 8–9): Euclidean commutator lower bound for four Hermitian observables
`∑_{j=1}^4 Re Tr(ν H_j²) ≥ √(|⟨[H₁,H₂]⟩ - ⟨[H₃,H₄]⟩|² + |⟨[H₁,H₃]⟩ + ⟨[H₂,H₄]⟩|² + |⟨[H₁,H₄]⟩ - ⟨[H₂,H₃]⟩|²)`. -/
theorem four_obs_euclid_bound_eq10 (ν : MState d)
    {H₁ H₂ H₃ H₄ : Matrix d d ℂ}
    (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) (h3 : H₃.IsHermitian) (h4 : H₄.IsHermitian) :
    Real.sqrt
      (‖expVal ν (comm H₁ H₂) - expVal ν (comm H₃ H₄)‖ ^ 2 +
       ‖expVal ν (comm H₁ H₃) + expVal ν (comm H₂ H₄)‖ ^ 2 +
       ‖expVal ν (comm H₁ H₄) - expVal ν (comm H₂ H₃)‖ ^ 2) ≤
      ((ν.m * (H₁ * H₁)).trace).re + ((ν.m * (H₂ * H₂)).trace).re +
      ((ν.m * (H₃ * H₃)).trace).re + ((ν.m * (H₄ * H₄)).trace).re := by
  set e12 := expVal ν (comm H₁ H₂) with he12
  set e34 := expVal ν (comm H₃ H₄) with he34
  set e13 := expVal ν (comm H₁ H₃) with he13
  set e24 := expVal ν (comm H₂ H₄) with he24
  set e14 := expVal ν (comm H₁ H₄) with he14
  set e23 := expVal ν (comm H₂ H₃) with he23
  have ha_re : (e12 - e34).re = 0 := by
    rw [he12, he34]
    simp only [Complex.sub_re, expVal_comm_re_zero ν h1 h2, expVal_comm_re_zero ν h3 h4, sub_zero]
  have hb_re : (e13 + e24).re = 0 := by
    rw [he13, he24]
    simp only [Complex.add_re, expVal_comm_re_zero ν h1 h3, expVal_comm_re_zero ν h2 h4, add_zero]
  have hc_re : (e14 - e23).re = 0 := by
    rw [he14, he23]
    simp only [Complex.sub_re, expVal_comm_re_zero ν h1 h4, expVal_comm_re_zero ν h2 h3, sub_zero]
  rw [norm_sq_of_re_zero _ ha_re, norm_sq_of_re_zero _ hb_re, norm_sq_of_re_zero _ hc_re, add_assoc]
  have hw : 0 ≤ (e13 + e24).im ^ 2 + (e14 - e23).im ^ 2 := by positivity
  refine quad_saturation _ _ _ hw ?_
  intro α t ht
  set r : ℂ := (t : ℝ) * star ((e14 - e23) - Complex.I * (e13 + e24)) with hr
  have hr_norm : ‖r‖ ^ 2 ≤ Real.cos α ^ 2 * Real.sin α ^ 2 := by
    rw [hr, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, Complex.star_def,
      Complex.norm_conj, norm_sq_sub_I_mul _ _ hb_re hc_re, sq_abs]
    exact ht
  have hpos := trace_kronecker_RR_nonneg (ancillaMu_posSemidef α r hr_norm) ν
    (blockR H₁ H₂ H₃ H₄)
  have h5 := trace_prod_blockR_eq5 ν α r h1 h2 h3 h4
  rw [← he12, ← he34, ← he13, ← he24, ← he14, ← he23] at h5
  have hZre : (r * ((e14 - e23) - Complex.I * (e13 + e24))).re =
      t * ((e13 + e24).im ^ 2 + (e14 - e23).im ^ 2) := by
    rw [hr, show ((t : ℝ) : ℂ) * star ((e14 - e23) - Complex.I * (e13 + e24)) *
        ((e14 - e23) - Complex.I * (e13 + e24)) =
        ((t : ℝ) : ℂ) * (star ((e14 - e23) - Complex.I * (e13 + e24)) *
          ((e14 - e23) - Complex.I * (e13 + e24))) from by ring,
      re_smul_conj_mul, norm_sq_sub_I_mul _ _ hb_re hc_re]
  rw [hZre] at h5
  rw [h5] at hpos
  linarith

/-- Eq. (11) (Main Theorem): four-observable sum uncertainty relation with tight constant
`1 / √3`, summed over the 3 unordered complementary pairings `(12,34)`, `(13,24)`, `(14,23)`. -/
theorem four_obs_uncertainty_eq11 (ν : MState d)
    {H₁ H₂ H₃ H₄ : Matrix d d ℂ}
    (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) (h3 : H₃.IsHermitian) (h4 : H₄.IsHermitian) :
    (1 / Real.sqrt 3) *
      (‖expVal ν (comm H₁ H₂) - expVal ν (comm H₃ H₄)‖ +
       ‖expVal ν (comm H₁ H₃) + expVal ν (comm H₂ H₄)‖ +
       ‖expVal ν (comm H₁ H₄) - expVal ν (comm H₂ H₃)‖) ≤
      obsVar ν H₁ + obsVar ν H₂ + obsVar ν H₃ + obsVar ν H₄ := by
  have heuc := four_obs_euclid_bound_eq10 ν
    (centered_isHermitian ν h1) (centered_isHermitian ν h2)
    (centered_isHermitian ν h3) (centered_isHermitian ν h4)
  simp_rw [comm_centered, trace_centered_sq_eq_obsVar ν h1, trace_centered_sq_eq_obsVar ν h2,
    trace_centered_sq_eq_obsVar ν h3, trace_centered_sq_eq_obsVar ν h4] at heuc
  set x := ‖expVal ν (comm H₁ H₂) - expVal ν (comm H₃ H₄)‖
  set y := ‖expVal ν (comm H₁ H₃) + expVal ν (comm H₂ H₄)‖
  set z := ‖expVal ν (comm H₁ H₄) - expVal ν (comm H₂ H₃)‖
  have hrms : (1 / Real.sqrt 3) * (x + y + z) ≤ Real.sqrt (x ^ 2 + y ^ 2 + z ^ 2) := by
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hpos3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hnn : 0 ≤ (1 / Real.sqrt 3) * (x + y + z) := by positivity
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    rw [mul_pow, one_div, inv_pow, hsq3]
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - z), sq_nonneg (z - x)]
  exact hrms.trans heuc

omit [DecidableEq d] in
private theorem comm_zero_right (H : Matrix d d ℂ) : comm H 0 = 0 := by
  simp only [comm, Matrix.mul_zero, Matrix.zero_mul, sub_self]

private theorem expVal_zero (ν : MState d) : expVal ν 0 = 0 := by
  simp only [expVal, Matrix.mul_zero, Matrix.trace_zero]

/-- Sec. III Eq. (12): setting `H₃ = H₄ = 0` yields `Tr(ν(H₁² + H₂²)) ≥ |⟨[H₁, H₂]⟩|`. -/
theorem two_obs_second_moment_eq12 (ν : MState d) {H₁ H₂ : Matrix d d ℂ}
    (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) :
    ‖expVal ν (comm H₁ H₂)‖ ≤ ((ν.m * (H₁ * H₁)).trace).re + ((ν.m * (H₂ * H₂)).trace).re := by
  have h := four_obs_euclid_bound_eq10 ν h1 h2 Matrix.isHermitian_zero Matrix.isHermitian_zero
  rw [comm_zero_right, comm_zero_right, comm_zero_right, expVal_zero, sub_zero, add_zero,
    sub_self, norm_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, add_zero,
    Real.sqrt_sq (norm_nonneg _), Matrix.mul_zero, Matrix.mul_zero, Matrix.trace_zero,
    Complex.zero_re, add_zero, add_zero] at h
  exact h

/-- Sec. III Eq. (13): `(ΔH₁)² + (ΔH₂)² ≥ |⟨[H₁, H₂]⟩|`. -/
theorem two_obs_var_sum_eq13 (ν : MState d) {H₁ H₂ : Matrix d d ℂ}
    (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) :
    ‖expVal ν (comm H₁ H₂)‖ ≤ obsVar ν H₁ + obsVar ν H₂ := by
  have h := two_obs_second_moment_eq12 ν (centered_isHermitian ν h1) (centered_isHermitian ν h2)
  rwa [comm_centered, trace_centered_sq_eq_obsVar ν h1, trace_centered_sq_eq_obsVar ν h2] at h

omit [Fintype d] [DecidableEq d] in
private theorem isHermitian_smul_real {H : Matrix d d ℂ} (hH : H.IsHermitian) (c : ℝ) :
    (((c : ℝ) : ℂ) • H).IsHermitian := by
  show (((c : ℝ) : ℂ) • H)ᴴ = ((c : ℝ) : ℂ) • H
  rw [Matrix.conjTranspose_smul, star_coe_real, hH.eq]

omit [DecidableEq d] in
private theorem comm_smul_real (a b : ℝ) (H₁ H₂ : Matrix d d ℂ) :
    comm (((a : ℝ) : ℂ) • H₁) (((b : ℝ) : ℂ) • H₂) = ((a * b : ℝ) : ℂ) • comm H₁ H₂ := by
  simp only [comm, Matrix.smul_mul, Matrix.mul_smul, smul_smul', smul_sub]
  rw [Complex.ofReal_mul, mul_comm ((b : ℝ) : ℂ)]

private theorem obsVar_smul_real (ν : MState d) (c : ℝ) (H : Matrix d d ℂ) :
    obsVar ν (((c : ℝ) : ℂ) • H) = c ^ 2 * obsVar ν H := by
  have hmul : (((c : ℝ) : ℂ) • H) * (((c : ℝ) : ℂ) • H) = ((c ^ 2 : ℝ) : ℂ) • (H * H) := by
    rw [Matrix.mul_smul, Matrix.smul_mul, smul_smul', ← Complex.ofReal_mul, ← sq]
  have htr1 : (ν.m * ((((c : ℝ) : ℂ) • H) * (((c : ℝ) : ℂ) • H))).trace =
      ((c ^ 2 : ℝ) : ℂ) * (ν.m * (H * H)).trace := by
    rw [hmul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have htr2 : (ν.m * (((c : ℝ) : ℂ) • H)).trace = ((c : ℝ) : ℂ) * (ν.m * H).trace := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  unfold obsVar expValRe expVal
  rw [htr1, htr2, re_ofReal_mul, re_ofReal_mul]
  ring

/-- Non-negativity of observable variance `obsVar ν H ≥ 0` for any Hermitian `H`. -/
theorem obsVar_nonneg (ν : MState d) {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    0 ≤ obsVar ν H := by
  have h := two_obs_var_sum_eq13 ν hH Matrix.isHermitian_zero
  rw [comm_zero_right, expVal_zero, norm_zero, obsVar_zero, add_zero] at h
  exact h

/-- Sec. III Eq. (14) (and Eq. 1): scaling `H₁ ↦ √t H₁`, `H₂ ↦ (1/√t) H₂` in Eq. (13) recovers
Robertson's uncertainty relation `ΔH₁ ΔH₂ ≥ (1/2) |⟨[H₁, H₂]⟩|`. -/
theorem robertson_from_four_obs_eq14 (ν : MState d) {H₁ H₂ : Matrix d d ℂ}
    (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) :
    (1 / 2 : ℝ) * ‖expVal ν (comm H₁ H₂)‖ ≤
      Real.sqrt (obsVar ν H₁) * Real.sqrt (obsVar ν H₂) := by
  have hscale : ∀ t : ℝ, 0 < t →
      ‖expVal ν (comm H₁ H₂)‖ ≤ t * obsVar ν H₁ + t⁻¹ * obsVar ν H₂ := by
    intro t ht
    have hinv : 0 ≤ t⁻¹ := inv_nonneg.mpr ht.le
    have h13 := two_obs_var_sum_eq13 ν
      (isHermitian_smul_real h1 (Real.sqrt t))
      (isHermitian_smul_real h2 (Real.sqrt t⁻¹))
    have hprod : Real.sqrt t * Real.sqrt t⁻¹ = 1 := by
      rw [← Real.sqrt_mul ht.le, mul_inv_cancel₀ (ne_of_gt ht), Real.sqrt_one]
    rw [comm_smul_real, hprod, Complex.ofReal_one, one_smul,
      obsVar_smul_real, obsVar_smul_real, Real.sq_sqrt ht.le, Real.sq_sqrt hinv] at h13
    exact h13
  have hv1_nn : 0 ≤ obsVar ν H₁ := obsVar_nonneg ν h1
  have hv2_nn : 0 ≤ obsVar ν H₂ := obsVar_nonneg ν h2
  by_cases h1z : obsVar ν H₁ = 0
  · rw [h1z, Real.sqrt_zero, zero_mul]
    by_contra hlt
    push Not at hlt
    have hpos : 0 < ‖expVal ν (comm H₁ H₂)‖ := by linarith
    have tpos : 0 < (obsVar ν H₂ + 1) / (‖expVal ν (comm H₁ H₂)‖ / 2) := by positivity
    have hsc := hscale _ tpos
    rw [h1z, mul_zero, zero_add] at hsc
    have hfrac : obsVar ν H₂ / (obsVar ν H₂ + 1) < 1 :=
      (div_lt_one (by linarith)).mpr (by linarith)
    have heq : ((obsVar ν H₂ + 1) / (‖expVal ν (comm H₁ H₂)‖ / 2))⁻¹ * obsVar ν H₂ =
        (‖expVal ν (comm H₁ H₂)‖ / 2) * (obsVar ν H₂ / (obsVar ν H₂ + 1)) := by
      rw [inv_div, div_mul_eq_mul_div, ← mul_div_assoc]
    rw [heq] at hsc
    nlinarith
  · by_cases h2z : obsVar ν H₂ = 0
    · rw [h2z, Real.sqrt_zero, mul_zero]
      by_contra hlt
      push Not at hlt
      have hpos : 0 < ‖expVal ν (comm H₁ H₂)‖ := by linarith
      have tpos : 0 < (‖expVal ν (comm H₁ H₂)‖ / 2) / (obsVar ν H₁ + 1) := by positivity
      have hsc := hscale _ tpos
      rw [h2z, mul_zero, add_zero] at hsc
      have hfrac : obsVar ν H₁ / (obsVar ν H₁ + 1) < 1 :=
        (div_lt_one (by linarith)).mpr (by linarith)
      have heq : (‖expVal ν (comm H₁ H₂)‖ / 2) / (obsVar ν H₁ + 1) * obsVar ν H₁ =
          (‖expVal ν (comm H₁ H₂)‖ / 2) * (obsVar ν H₁ / (obsVar ν H₁ + 1)) := by
        rw [div_mul_eq_mul_div, ← mul_div_assoc]
      rw [heq] at hsc
      nlinarith
    · have hv1 : 0 < obsVar ν H₁ := lt_of_le_of_ne hv1_nn (Ne.symm h1z)
      have hv2 : 0 < obsVar ν H₂ := lt_of_le_of_ne hv2_nn (Ne.symm h2z)
      have tpos : 0 < Real.sqrt (obsVar ν H₂) / Real.sqrt (obsVar ν H₁) :=
        div_pos (Real.sqrt_pos.mpr hv2) (Real.sqrt_pos.mpr hv1)
      have hsc := hscale _ tpos
      have heval : Real.sqrt (obsVar ν H₂) / Real.sqrt (obsVar ν H₁) * obsVar ν H₁ +
          (Real.sqrt (obsVar ν H₂) / Real.sqrt (obsVar ν H₁))⁻¹ * obsVar ν H₂ =
          2 * (Real.sqrt (obsVar ν H₁) * Real.sqrt (obsVar ν H₂)) := by
        have h1s : Real.sqrt (obsVar ν H₁) ^ 2 = obsVar ν H₁ := Real.sq_sqrt hv1_nn
        have h2s : Real.sqrt (obsVar ν H₂) ^ 2 = obsVar ν H₂ := Real.sq_sqrt hv2_nn
        field_simp [ne_of_gt (Real.sqrt_pos.mpr hv1), ne_of_gt (Real.sqrt_pos.mpr hv2)]
        nlinarith
      rw [heval] at hsc
      linarith

/-- Sec. III Eq. (3): setting `H₄ = 0` in Eq. (11) recovers the tight three-observable
summation uncertainty relation `∑_{j=1}^3 (ΔH_j)² ≥ (1/√3) ∑_{i<j} |⟨[H_i, H_j]⟩|`. -/
theorem three_obs_sum_eq3 (ν : MState d) {H₁ H₂ H₃ : Matrix d d ℂ}
    (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) (h3 : H₃.IsHermitian) :
    (1 / Real.sqrt 3) *
      (‖expVal ν (comm H₁ H₂)‖ + ‖expVal ν (comm H₁ H₃)‖ + ‖expVal ν (comm H₂ H₃)‖) ≤
      obsVar ν H₁ + obsVar ν H₂ + obsVar ν H₃ := by
  have h := four_obs_uncertainty_eq11 ν h1 h2 h3 Matrix.isHermitian_zero
  rw [comm_zero_right, comm_zero_right, comm_zero_right, expVal_zero, sub_zero, add_zero,
    zero_sub, norm_neg, obsVar_zero, add_zero] at h
  exact h

/-- Sec. III Eq. (2): rescaling `H_j ↦ H_j / ΔH_j` in Eq. (3) and applying 3-term AM-GM yields
the tight three-observable product uncertainty relation
`(ΔH₁)² (ΔH₂)² (ΔH₃)² ≥ (1/√3)³ |⟨[H₁, H₂]⟩| |⟨[H₁, H₃]⟩| |⟨[H₂, H₃]⟩|`. -/
theorem three_obs_prod_eq2 (ν : MState d) {H₁ H₂ H₃ : Matrix d d ℂ}
    (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) (h3 : H₃.IsHermitian) :
    (1 / Real.sqrt 3) ^ 3 *
      (‖expVal ν (comm H₁ H₂)‖ * ‖expVal ν (comm H₁ H₃)‖ * ‖expVal ν (comm H₂ H₃)‖) ≤
      obsVar ν H₁ * obsVar ν H₂ * obsVar ν H₃ := by
  have hv1_nn := obsVar_nonneg ν h1
  have hv2_nn := obsVar_nonneg ν h2
  have hv3_nn := obsVar_nonneg ν h3
  by_cases h1z : obsVar ν H₁ = 0
  · have hr := robertson_from_four_obs_eq14 ν h1 h2
    rw [h1z, Real.sqrt_zero, zero_mul] at hr
    have hc : ‖expVal ν (comm H₁ H₂)‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
    rw [hc, h1z]
    simp
  · by_cases h2z : obsVar ν H₂ = 0
    · have hr := robertson_from_four_obs_eq14 ν h1 h2
      rw [h2z, Real.sqrt_zero, mul_zero] at hr
      have hc : ‖expVal ν (comm H₁ H₂)‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
      rw [hc, h2z]
      simp
    · by_cases h3z : obsVar ν H₃ = 0
      · have hr := robertson_from_four_obs_eq14 ν h1 h3
        rw [h3z, Real.sqrt_zero, mul_zero] at hr
        have hc : ‖expVal ν (comm H₁ H₃)‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
        rw [hc, h3z]
        simp
      · have hv1 : 0 < obsVar ν H₁ := lt_of_le_of_ne hv1_nn (Ne.symm h1z)
        have hv2 : 0 < obsVar ν H₂ := lt_of_le_of_ne hv2_nn (Ne.symm h2z)
        have hv3 : 0 < obsVar ν H₃ := lt_of_le_of_ne hv3_nn (Ne.symm h3z)
        set s₁ := Real.sqrt (obsVar ν H₁)
        set s₂ := Real.sqrt (obsVar ν H₂)
        set s₃ := Real.sqrt (obsVar ν H₃)
        have hs1_pos : 0 < s₁ := Real.sqrt_pos.mpr hv1
        have hs2_pos : 0 < s₂ := Real.sqrt_pos.mpr hv2
        have hs3_pos : 0 < s₃ := Real.sqrt_pos.mpr hv3
        have hs1_sq : s₁ ^ 2 = obsVar ν H₁ := Real.sq_sqrt hv1_nn
        have hs2_sq : s₂ ^ 2 = obsVar ν H₂ := Real.sq_sqrt hv2_nn
        have hs3_sq : s₃ ^ 2 = obsVar ν H₃ := Real.sq_sqrt hv3_nn
        have h3s := three_obs_sum_eq3 ν
          (isHermitian_smul_real h1 s₁⁻¹)
          (isHermitian_smul_real h2 s₂⁻¹)
          (isHermitian_smul_real h3 s₃⁻¹)
        have hv_unit : ∀ (s : ℝ) (v : ℝ), 0 < s → s ^ 2 = v → s⁻¹ ^ 2 * v = 1 := by
          intro s v hs hsq
          rw [inv_pow, hsq, inv_mul_cancel₀ (by rw [← hsq]; positivity)]
        rw [obsVar_smul_real, obsVar_smul_real, obsVar_smul_real,
          hv_unit s₁ _ hs1_pos hs1_sq, hv_unit s₂ _ hs2_pos hs2_sq,
          hv_unit s₃ _ hs3_pos hs3_sq] at h3s
        have hnorm_smul : ∀ (a b : ℝ) (A B : Matrix d d ℂ), 0 ≤ a → 0 ≤ b →
            ‖expVal ν (comm (((a : ℝ) : ℂ) • A) (((b : ℝ) : ℂ) • B))‖ =
              (a * b) * ‖expVal ν (comm A B)‖ := by
          intro a b A B ha hb
          rw [comm_smul_real]
          unfold expVal
          rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, norm_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha hb)]
        rw [hnorm_smul s₁⁻¹ s₂⁻¹ _ _ (inv_nonneg.mpr hs1_pos.le) (inv_nonneg.mpr hs2_pos.le),
          hnorm_smul s₁⁻¹ s₃⁻¹ _ _ (inv_nonneg.mpr hs1_pos.le) (inv_nonneg.mpr hs3_pos.le),
          hnorm_smul s₂⁻¹ s₃⁻¹ _ _ (inv_nonneg.mpr hs2_pos.le) (inv_nonneg.mpr hs3_pos.le)] at h3s
        set u := (s₁⁻¹ * s₂⁻¹) * ‖expVal ν (comm H₁ H₂)‖
        set v := (s₁⁻¹ * s₃⁻¹) * ‖expVal ν (comm H₁ H₃)‖
        set w := (s₂⁻¹ * s₃⁻¹) * ‖expVal ν (comm H₂ H₃)‖
        have hu : 0 ≤ u := by positivity
        have hv : 0 ≤ v := by positivity
        have hw : 0 ≤ w := by positivity
        have hsq3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
        have hsum : u + v + w ≤ 3 * Real.sqrt 3 := by
          have hmul := mul_le_mul_of_nonneg_left h3s hsq3.le
          have hl : Real.sqrt 3 * (1 / Real.sqrt 3 * (u + v + w)) = u + v + w := by
            field_simp [ne_of_gt hsq3]
          linarith
        have hamgm : 27 * (u * v * w) ≤ (u + v + w) ^ 3 := by
          set m := (u + v) / 2
          have h1m : u * v ≤ m ^ 2 := by dsimp only [m]; nlinarith [sq_nonneg (u - v)]
          have h2m : 27 * (m ^ 2 * w) ≤ (u + v + w) ^ 3 := by
            have hfac : (u + v + w) ^ 3 - 27 * (m ^ 2 * w) = (m - w) ^ 2 * (8 * m + w) := by
              dsimp only [m]
              ring
            have hnn : 0 ≤ (m - w) ^ 2 * (8 * m + w) :=
              mul_nonneg (sq_nonneg _) (by dsimp only [m]; linarith)
            linarith
          have h3m : 27 * (u * v * w) ≤ 27 * (m ^ 2 * w) := by
            nlinarith
          linarith
        have hcube : (u + v + w) ^ 3 ≤ (3 * Real.sqrt 3) ^ 3 :=
          pow_le_pow_left₀ (by linarith) hsum 3
        have huvw : u * v * w ≤ Real.sqrt 3 ^ 3 := by
          have h27 : (3 * Real.sqrt 3) ^ 3 = 27 * Real.sqrt 3 ^ 3 := by ring
          linarith
        have hprod_eq : u * v * w * (obsVar ν H₁ * obsVar ν H₂ * obsVar ν H₃) =
            ‖expVal ν (comm H₁ H₂)‖ * ‖expVal ν (comm H₁ H₃)‖ * ‖expVal ν (comm H₂ H₃)‖ := by
          dsimp only [u, v, w]
          rw [← hs1_sq, ← hs2_sq, ← hs3_sq]
          field_simp [ne_of_gt hs1_pos, ne_of_gt hs2_pos, ne_of_gt hs3_pos]
        have hmul := mul_le_mul_of_nonneg_right huvw
          (mul_nonneg (mul_nonneg hv1_nn hv2_nn) hv3_nn)
        rw [hprod_eq] at hmul
        have hdiv := mul_le_mul_of_nonneg_left hmul (pow_nonneg (by positivity : 0 ≤ 1 / Real.sqrt 3) 3)
        have hcancel : (1 / Real.sqrt 3) ^ 3 * (Real.sqrt 3 ^ 3 * (obsVar ν H₁ * obsVar ν H₂ * obsVar ν H₃)) =
            obsVar ν H₁ * obsVar ν H₂ * obsVar ν H₃ := by
          field_simp [ne_of_gt hsq3]
        linarith

end General

section TightnessAndComparison

/-- Auxiliary 2×2 Hermitian observable `H(β) = [[1, e^{-i β}], [e^{i β}, 1]]` (Sec. IV). -/
def tightObs (β : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, Complex.exp (-(((β : ℝ) : ℂ) * Complex.I));
     Complex.exp (((β : ℝ) : ℂ) * Complex.I), 1]

theorem tightObs_isHermitian (β : ℝ) : (tightObs β).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact star_one ℂ
  · change star (Complex.exp (((β : ℝ) : ℂ) * Complex.I)) =
      Complex.exp (-(((β : ℝ) : ℂ) * Complex.I))
    rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg]
  · change star (Complex.exp (-(((β : ℝ) : ℂ) * Complex.I))) =
      Complex.exp (((β : ℝ) : ℂ) * Complex.I)
    rw [Complex.star_def, ← Complex.exp_conj, map_neg, map_mul, Complex.conj_ofReal,
      Complex.conj_I, mul_neg, neg_neg]
  · exact star_one ℂ

/-- The matrix `|0⟩⟨0|`. -/
def ket0Mat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 : ℂ), 0; 0, 0]

theorem ket0Mat_herm : ket0Matᴴ = ket0Mat := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [ket0Mat, Matrix.conjTranspose_apply]

theorem ket0Mat_posSemidef : ket0Mat.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨ket0Mat_herm, fun x => ?_⟩
  have hquad : star x ⬝ᵥ ket0Mat.mulVec x = star (x 0) * x 0 := by
    simp [dotProduct, Matrix.mulVec, ket0Mat, Fin.sum_univ_two]
  rw [hquad, star_mul_self_coe]
  exact Complex.nonneg_iff.mpr ⟨sq_nonneg _, rfl⟩

/-- Pure state `|0⟩⟨0|` on `ℂ²`. -/
def ket0State : MState (Fin 2) where
  M := ⟨ket0Mat, ket0Mat_herm⟩
  nonneg := HermitianMat.zero_le_iff.mpr ket0Mat_posSemidef
  tr := by
    change (ket0Mat).trace.re = 1
    simp [Matrix.trace, Matrix.diag, ket0Mat, Fin.sum_univ_two]

/-- Expectation values in `|0⟩⟨0|` read off the `(0, 0)` entry. -/
theorem expVal_ket0 (M : Matrix (Fin 2) (Fin 2) ℂ) : expVal ket0State M = M 0 0 := by
  simp [expVal, MState.m, ket0State, ket0Mat, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Fin.sum_univ_two]

private theorem tightObs_sq_00 (β : ℝ) : (tightObs β * tightObs β) 0 0 = 2 := by
  simp only [tightObs, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Complex.exp_add]
  have h0 : (-(((β : ℝ) : ℂ) * Complex.I)) + ((β : ℝ) : ℂ) * Complex.I = 0 := by ring
  rw [h0, Complex.exp_zero]
  norm_num

private theorem tightObs_sq_11 (β : ℝ) : (tightObs β * tightObs β) 1 1 = 2 := by
  simp only [tightObs, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [← Complex.exp_add]
  have h0 : (((β : ℝ) : ℂ) * Complex.I) + (-(((β : ℝ) : ℂ) * Complex.I)) = 0 := by ring
  rw [h0, Complex.exp_zero]
  norm_num

private theorem comm_tightObs_00 (β γ : ℝ) :
    (comm (tightObs β) (tightObs γ)) 0 0 =
      Complex.exp (((γ - β : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((γ - β : ℝ) : ℂ) * Complex.I)) := by
  simp only [comm, tightObs, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : (((γ - β : ℝ) : ℂ) * Complex.I) =
      -(((β : ℝ) : ℂ) * Complex.I) + ((γ : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  have h2 : -(((γ - β : ℝ) : ℂ) * Complex.I) =
      -(((γ : ℝ) : ℂ) * Complex.I) + ((β : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h2, h1, ← Complex.exp_add, ← Complex.exp_add]
  ring

private theorem comm_tightObs_11 (β γ : ℝ) :
    (comm (tightObs β) (tightObs γ)) 1 1 =
      -(Complex.exp (((γ - β : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((γ - β : ℝ) : ℂ) * Complex.I))) := by
  simp only [comm, tightObs, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have h1 : (((γ - β : ℝ) : ℂ) * Complex.I) =
      ((γ : ℝ) : ℂ) * Complex.I + (-(((β : ℝ) : ℂ) * Complex.I)) := by
    push_cast
    ring
  have h2 : -(((γ - β : ℝ) : ℂ) * Complex.I) =
      ((β : ℝ) : ℂ) * Complex.I + (-(((γ : ℝ) : ℂ) * Complex.I)) := by
    push_cast
    ring
  rw [h2, h1, ← Complex.exp_add, ← Complex.exp_add]
  ring

/-- Sec. IV p. 3: explicit non-commuting 2×2 family saturating Eq. (11) with constant `1 / √3`
(`LHS = 3 = RHS` for `H₁ = diag(λ₁, λ₂)` and `H_j = tightObs (2π(j-1)/3)` in `|0⟩⟨0|`). -/
theorem eq11_tightness_witness (l₁ l₂ : ℝ) :
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(l₁ : ℂ), 0; 0, (l₂ : ℂ)]
    let H₂ := tightObs (2 * Real.pi / 3)
    let H₃ := tightObs (4 * Real.pi / 3)
    let H₄ := tightObs (2 * Real.pi)
    (1 / Real.sqrt 3) *
      (‖expVal ket0State (comm H₁ H₂) - expVal ket0State (comm H₃ H₄)‖ +
       ‖expVal ket0State (comm H₁ H₃) + expVal ket0State (comm H₂ H₄)‖ +
       ‖expVal ket0State (comm H₁ H₄) - expVal ket0State (comm H₂ H₃)‖) =
      obsVar ket0State H₁ + obsVar ket0State H₂ + obsVar ket0State H₃ + obsVar ket0State H₄ := by
  intro H₁ H₂ H₃ H₄
  have hk : ∀ M : Matrix (Fin 2) (Fin 2) ℂ, (ket0State.m * M).trace = M 0 0 := fun M => expVal_ket0 M
  have hvar1 : obsVar ket0State H₁ = 0 := by
    change ((ket0State.m * (H₁ * H₁)).trace).re - ((ket0State.m * H₁).trace).re ^ 2 = 0
    rw [hk, hk]
    simp [H₁, Matrix.mul_apply, Fin.sum_univ_two, ← pow_two, ← Complex.ofReal_pow]
  have hvar_t : ∀ β : ℝ, obsVar ket0State (tightObs β) = 1 := by
    intro β
    change ((ket0State.m * (tightObs β * tightObs β)).trace).re -
      ((ket0State.m * tightObs β).trace).re ^ 2 = 1
    rw [hk, hk, tightObs_sq_00]
    simp only [tightObs, Matrix.of_apply, Matrix.cons_val_zero, Complex.re_ofNat, Complex.one_re]
    norm_num
  have hc1 : ∀ β : ℝ, expVal ket0State (comm H₁ (tightObs β)) = 0 := by
    intro β
    rw [expVal_ket0]
    simp [comm, H₁, tightObs]
  have hs2 : 2 * |Real.sin (2 * Real.pi / 3)| = Real.sqrt 3 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three, abs_of_pos (by positivity)]
    ring
  have hs4 : 2 * |Real.sin (4 * Real.pi / 3)| = Real.sqrt 3 := by
    rw [show 4 * Real.pi / 3 = Real.pi - (-(Real.pi / 3)) by ring, Real.sin_pi_sub,
      Real.sin_neg, abs_neg, Real.sin_pi_div_three, abs_of_pos (by positivity)]
    ring
  dsimp only [H₂, H₃, H₄]
  rw [hvar1, hvar_t, hvar_t, hvar_t]
  simp only [hc1, expVal_ket0, comm_tightObs_00, zero_sub, zero_add, norm_neg]
  rw [norm_exp_I_sub, norm_exp_I_sub, norm_exp_I_sub]
  rw [show (2 * Real.pi - 4 * Real.pi / 3 : ℝ) = 2 * Real.pi / 3 by ring]
  rw [show (2 * Real.pi - 2 * Real.pi / 3 : ℝ) = 4 * Real.pi / 3 by ring]
  rw [show (4 * Real.pi / 3 - 2 * Real.pi / 3 : ℝ) = 2 * Real.pi / 3 by ring]
  rw [hs2, hs4]
  have h0 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  field_simp [h0]

/-- Commutator expectation in `|0⟩⟨0|` between `H₁ = [[d, c], [c, d]]` (real `c, d`) and
`tightObs β`: `|⟨[H₁, H(β)]⟩| = 2 |c sin β|`. -/
theorem norm_expVal_comm_offdiag_tightObs (c d β : ℝ) :
    ‖expVal ket0State (comm !![(d : ℂ), (c : ℂ); (c : ℂ), (d : ℂ)] (tightObs β))‖ =
      2 * |c * Real.sin β| := by
  rw [expVal_ket0]
  have h00 : (comm !![(d : ℂ), (c : ℂ); (c : ℂ), (d : ℂ)] (tightObs β)) 0 0 =
      (c : ℂ) * (Complex.exp (((β : ℝ) : ℂ) * Complex.I) -
        Complex.exp (-(((β : ℝ) : ℂ) * Complex.I))) := by
    simp only [comm, tightObs, Matrix.sub_apply, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    ring
  rw [h00, norm_mul, norm_exp_I_sub, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  ring

/-- Sec. IV p. 3 erratum witness & strict `k₄ < 1 / √3` (Eqs. 16–17):
for `β_j = 2π/3, 4π/3, 2π` and `H₁ = [[1, c], [c, 1]]` (`0 < c < 2`) in `|0⟩⟨0|`,
(1) the paper's un-absoluted intermediate sum `∑_{j=2}^4 2 Im(c e^{-i β_j})` vanishes identically,
whereas (2) the true commutator sum gives `ΔH₁² = c² < (1/√3) ∑_{j=2}^4 |⟨[H₁, H_j]⟩| = 2c`,
proving `k₄ < 1 / √3`. -/
theorem eq17_erratum_and_strict_k4 (c : ℝ) (hc0 : 0 < c) (hc2 : c < 2) :
    let β₂ := 2 * Real.pi / 3
    let β₃ := 4 * Real.pi / 3
    let β₄ := 2 * Real.pi
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), (c : ℂ); (c : ℂ), 1]
    (2 * ((c : ℂ) * Complex.exp (-(((β₂ : ℝ) : ℂ) * Complex.I))).im +
     2 * ((c : ℂ) * Complex.exp (-(((β₃ : ℝ) : ℂ) * Complex.I))).im +
     2 * ((c : ℂ) * Complex.exp (-(((β₄ : ℝ) : ℂ) * Complex.I))).im = 0) ∧
    (obsVar ket0State H₁ < (1 / Real.sqrt 3) *
      (‖expVal ket0State (comm H₁ (tightObs β₂))‖ +
       ‖expVal ket0State (comm H₁ (tightObs β₃))‖ +
       ‖expVal ket0State (comm H₁ (tightObs β₄))‖)) := by
  intro β₂ β₃ β₄ H₁
  have him_neg : ∀ β : ℝ,
      ((c : ℂ) * Complex.exp (-(((β : ℝ) : ℂ) * Complex.I))).im = -c * Real.sin β := by
    intro β
    rw [im_mul_ofReal, show -(((β : ℝ) : ℂ) * Complex.I) = ((-β : ℝ) : ℂ) * Complex.I by
      push_cast
      ring, exp_I_sin]
    simp only [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.I_im,
      Complex.ofReal_re, mul_zero, mul_one, add_zero, zero_add, Real.sin_neg]
    ring
  have hs2 : Real.sin β₂ = Real.sqrt 3 / 2 := by
    dsimp only [β₂]
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three]
  have hs3 : Real.sin β₃ = -(Real.sqrt 3 / 2) := by
    dsimp only [β₃]
    rw [show 4 * Real.pi / 3 = Real.pi - (-(Real.pi / 3)) by ring, Real.sin_pi_sub,
      Real.sin_neg, Real.sin_pi_div_three]
  have hs4 : Real.sin β₄ = 0 := by
    dsimp only [β₄]
    exact Real.sin_two_pi
  constructor
  · rw [him_neg, him_neg, him_neg, hs2, hs3, hs4]
    ring
  · have hvar1 : obsVar ket0State H₁ = c ^ 2 := by
      change (expVal ket0State (H₁ * H₁)).re - (expVal ket0State H₁).re ^ 2 = c ^ 2
      rw [expVal_ket0, expVal_ket0]
      simp only [H₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        Complex.add_re, Complex.mul_re, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hH1 : H₁ = !![((1 : ℝ) : ℂ), (c : ℂ); (c : ℂ), ((1 : ℝ) : ℂ)] := by
      simp [H₁]
    rw [hvar1, hH1, norm_expVal_comm_offdiag_tightObs, norm_expVal_comm_offdiag_tightObs,
      norm_expVal_comm_offdiag_tightObs, hs2, hs3, hs4]
    simp only [mul_zero, abs_zero, mul_neg, abs_neg]
    rw [abs_of_pos (show 0 < c * (Real.sqrt 3 / 2) by positivity)]
    have hval : (1 / Real.sqrt 3) * (2 * (c * (Real.sqrt 3 / 2)) + 2 * (c * (Real.sqrt 3 / 2)) + 0) =
        2 * c := by
      have h0 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
      field_simp [h0]
      ring
    rw [hval]
    nlinarith

/-- Diagonal qubit density matrix `ν(t) = diag(1 - t, t)` (Sec. IV, Fig. 1). -/
def diagQubitMat (t : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((1 - t : ℝ) : ℂ), 0; 0, (t : ℂ)]

theorem diagQubitMat_herm (t : ℝ) : (diagQubitMat t)ᴴ = diagQubitMat t := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact star_coe_real _
  · exact star_zero ℂ
  · exact star_zero ℂ
  · exact star_coe_real _

theorem diagQubitMat_posSemidef {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (diagQubitMat t).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨diagQubitMat_herm t, fun x => ?_⟩
  have hquad : star x ⬝ᵥ (diagQubitMat t).mulVec x =
      ((((1 - t) * ‖x 0‖ ^ 2 + t * ‖x 1‖ ^ 2 : ℝ) : ℂ)) := by
    have h0 : star x ⬝ᵥ (diagQubitMat t).mulVec x =
        ((1 - t : ℝ) : ℂ) * (star (x 0) * x 0) + ((t : ℝ) : ℂ) * (star (x 1) * x 1) := by
      simp only [dotProduct, Matrix.mulVec, diagQubitMat, Fin.sum_univ_two, Pi.star_apply,
        Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        zero_mul, add_zero, zero_add]
      ring
    rw [h0, star_mul_self_coe, star_mul_self_coe]
    push_cast
    ring
  rw [hquad]
  refine Complex.nonneg_iff.mpr ⟨?_, rfl⟩
  rw [Complex.ofReal_re]
  nlinarith [sq_nonneg ‖x 0‖, sq_nonneg ‖x 1‖]

/-- Diagonal mixed qubit state `ν(t) = diag(1 - t, t)` for `0 ≤ t ≤ 1` (Sec. IV, Fig. 1). -/
def diagQubitState (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : MState (Fin 2) where
  M := ⟨diagQubitMat t, diagQubitMat_herm t⟩
  nonneg := HermitianMat.zero_le_iff.mpr (diagQubitMat_posSemidef ht0 ht1)
  tr := by
    change (diagQubitMat t).trace.re = 1
    simp only [Matrix.trace, Matrix.diag, diagQubitMat, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.add_re, Complex.ofReal_re]
    ring

theorem expVal_diagQubitState {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (M : Matrix (Fin 2) (Fin 2) ℂ) :
    expVal (diagQubitState t ht0 ht1) M =
      ((1 - t : ℝ) : ℂ) * M 0 0 + (t : ℂ) * M 1 1 := by
  change (diagQubitMat t * M).trace = ((1 - t : ℝ) : ℂ) * M 0 0 + (t : ℂ) * M 1 1
  simp only [diagQubitMat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    zero_mul, add_zero, zero_add]

/-- Sec. IV Fig. 1 analytic mixed-state family `ν(t) = diag(1 - t, t)` (`0 ≤ t ≤ 1`) with
`H₁ = σ_z` and `H_j = tightObs (2π(j-1)/3)`:
`∑_{j=1}^4 (ΔH_j)² = 3 + 4t - 4t²`, the Eq. (11) lower bound equals `3 |1 - 2t|`, and
`3 |1 - 2t| ≤ 3 + 4t - 4t²` (with equality at `t = 0` and `t = 1`). -/
theorem fig1_mixed_state_family (t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let ν := diagQubitState t ht0 ht1
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(1 : ℂ), 0; 0, -1]
    let H₂ := tightObs (2 * Real.pi / 3)
    let H₃ := tightObs (4 * Real.pi / 3)
    let H₄ := tightObs (2 * Real.pi)
    (obsVar ν H₁ + obsVar ν H₂ + obsVar ν H₃ + obsVar ν H₄ = 3 + 4 * t - 4 * t ^ 2) ∧
    ((1 / Real.sqrt 3) *
      (‖expVal ν (comm H₁ H₂) - expVal ν (comm H₃ H₄)‖ +
       ‖expVal ν (comm H₁ H₃) + expVal ν (comm H₂ H₄)‖ +
       ‖expVal ν (comm H₁ H₄) - expVal ν (comm H₂ H₃)‖) = 3 * |1 - 2 * t|) ∧
    (3 * |1 - 2 * t| ≤ 3 + 4 * t - 4 * t ^ 2) := by
  intro ν H₁ H₂ H₃ H₄
  have hvar1 : obsVar ν H₁ = 4 * t - 4 * t ^ 2 := by
    change (expVal ν (H₁ * H₁)).re - (expVal ν H₁).re ^ 2 = 4 * t - 4 * t ^ 2
    rw [expVal_diagQubitState, expVal_diagQubitState]
    simp only [H₁, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.add_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, Complex.zero_re, Complex.zero_im]
    ring
  have hvar_t : ∀ β : ℝ, obsVar ν (tightObs β) = 1 := by
    intro β
    change (expVal ν (tightObs β * tightObs β)).re - (expVal ν (tightObs β)).re ^ 2 = 1
    rw [expVal_diagQubitState, expVal_diagQubitState, tightObs_sq_00, tightObs_sq_11]
    simp only [tightObs, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.re_ofNat, Complex.im_ofNat]
    ring
  have hc1 : ∀ β : ℝ, expVal ν (comm H₁ (tightObs β)) = 0 := by
    intro β
    rw [expVal_diagQubitState]
    simp [comm, H₁, tightObs]
  have hct : ∀ β γ : ℝ, expVal ν (comm (tightObs β) (tightObs γ)) =
      ((1 - 2 * t : ℝ) : ℂ) *
        (Complex.exp (((γ - β : ℝ) : ℂ) * Complex.I) -
          Complex.exp (-(((γ - β : ℝ) : ℂ) * Complex.I))) := by
    intro β γ
    rw [expVal_diagQubitState, comm_tightObs_00, comm_tightObs_11]
    push_cast
    ring
  have hnt : ∀ β γ : ℝ, ‖expVal ν (comm (tightObs β) (tightObs γ))‖ =
      |1 - 2 * t| * (2 * |Real.sin (γ - β)|) := by
    intro β γ
    rw [hct, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_sub]
  have hs2 : 2 * |Real.sin (2 * Real.pi / 3)| = Real.sqrt 3 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.sin_pi_sub,
      Real.sin_pi_div_three, abs_of_pos (by positivity)]
    ring
  have hs4 : 2 * |Real.sin (4 * Real.pi / 3)| = Real.sqrt 3 := by
    rw [show 4 * Real.pi / 3 = Real.pi - (-(Real.pi / 3)) by ring, Real.sin_pi_sub,
      Real.sin_neg, abs_neg, Real.sin_pi_div_three, abs_of_pos (by positivity)]
    ring
  refine ⟨?_, ?_, ?_⟩
  · dsimp only [H₂, H₃, H₄]
    rw [hvar1, hvar_t, hvar_t, hvar_t]
    ring
  · dsimp only [H₂, H₃, H₄]
    simp only [hc1, zero_sub, zero_add, norm_neg]
    rw [hnt, hnt, hnt]
    rw [show (2 * Real.pi - 4 * Real.pi / 3 : ℝ) = 2 * Real.pi / 3 by ring]
    rw [show (2 * Real.pi - 2 * Real.pi / 3 : ℝ) = 4 * Real.pi / 3 by ring]
    rw [show (4 * Real.pi / 3 - 2 * Real.pi / 3 : ℝ) = 2 * Real.pi / 3 by ring]
    rw [hs2, hs4]
    have h0 : Real.sqrt 3 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    field_simp [h0]
    ring
  · rcases le_or_gt (1 - 2 * t) 0 with hle | hgt
    · rw [abs_of_nonpos hle]
      nlinarith
    · rw [abs_of_pos hgt]
      nlinarith

end TightnessAndComparison

end QatlibQuantumInformation.Papers.FourObsUR25
