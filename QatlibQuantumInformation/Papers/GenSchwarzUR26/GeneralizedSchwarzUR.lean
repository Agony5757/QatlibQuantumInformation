module

public import QuantumInfo.ForMathlib.HermitianMat.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Generalized Schwarz and Jensen Inequalities and the Resulting Uncertainty Relations and Correlations

Formalization of Krzysztof Apolinary Urbanowski,
*"Generalized Schwarz and Jensen inequalities and the resulting uncertainty relations and
correlations"*, arXiv:2604.12410v4 (2026).

## Main results formalized

* **Section II (Hilbert-space inequalities)**:
  - `cs_triple_product_eq8`, `cs_quad_product_eq9`: 3- and 4-vector multiplicative Cauchy–Schwarz
    inequalities (Eqs. (8)–(9)).
  - `buzano_inequality_eq10`, `buzano_weak_eq12`: Buzano's 3-vector inequality and its weaker
    product form (Eqs. (10), (12)).
  - `gram3_det_nonneg`, `generalized_schwarz_three_eq11`, `generalized_schwarz_three_weak_eq13`:
    3-vector Gram determinant inequality, the Lupu–Schwarz generalized Schwarz inequality
    Eq. (11), and its weaker form Eq. (13).
  - `jensen_norm_eq17`, `jensen_norm_sq_eq18`, `generalized_triangle_eq19`,
    `sum_norm_sq_ge_avg_eq20`, `second_triangle_eq21`: Jensen norm and squared-norm inequalities
    (Eqs. (17)–(21)).
* **Section III–IV (Generalized Robertson–Schrödinger, Heisenberg–Robertson, and sum URs)**:
  - Pure-state expectation `expValPure`, centered vector `centeredVec`, standard deviation
    `stdDevPure`, and quantum covariance `covPure` (Eqs. (1)–(2), (22), (24)).
  - Two-observable SR and HR uncertainty relations (Eqs. (23), (25)), 3- and 4-observable product
    SR/HR relations (Eqs. (26)–(29); note the exact coefficient `1/64 = (1/2)^6` in Eq. (29)),
    Buzano 3-observable SR/HR relations and intelligent-state reduction (Eqs. (30)–(32), (37)),
    Gram-type 3-observable SR/HR relations (Eqs. (33)–(35); note the exact coefficient
    `1/12 = (1/3)·(1/2)^2` in Eq. (35)), and `N`-observable sum/variance uncertainty relations
    (Eqs. (42)–(43)).
* **Section VI (Quantum Pearson correlation coefficient & correlation matrices)**:
  - `theorem1_qubit_no_uncorrelated_non_eigenstate` (**Theorem 1 & Corollary 1**): in a 2D state
    space `EuclideanSpace ℂ (Fin 2)`, no normalized state that is not an eigenstate of either
    `A` or `B` can satisfy `covPure φ A B = 0`.
  - `pearsonCoeff` (Eq. (52)), properties Eqs. (53)–(59), correlation matrices `corrMat2`,
    `corrMat3`, and determinant bounds `det_corrMat2_eq_and_nonneg` (Eq. (62)),
    `det_corrMat3_eq_and_nonneg` (Eq. (63)).
  - `theorem2_intelligent_state_equal_correlations` (**Theorem 2**, Eqs. (64)–(65)): if
    `pearsonCoeff φ A₁ A₂ = 1`, then `pearsonCoeff φ A₁ A₃ = pearsonCoeff φ A₂ A₃`.
  - `corollary2_intelligent_transitivity` (**Corollary 2**): if `r_φ(A₁, A₂) = 1` and
    `r_φ(A₂, A₃) = 1`, then `r_φ(A₁, A₃) = 1`.
  - `uncorrelated_pair_correlation_circle_eq66` (Eq. (66)): if `r_φ(A₁, A₂) = 0`, then
    `r_φ(A₁, A₃)² + r_φ(A₂, A₃)² ≤ 1`.
-/

@[expose] public section

set_option autoImplicit false

open scoped InnerProductSpace Matrix ComplexOrder BigOperators

namespace QatlibQuantumInformation.Papers.GenSchwarzUR26

/-! ## Section II: Generalized Schwarz and Jensen Inequalities in Complex Inner Product Spaces -/

section InnerProductInequalities

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem cs_complex (u v : E) : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ :=
  @norm_inner_le_norm ℂ E _ _ _ u v

/-- **Eq. (8)** — Multiplicative Cauchy–Schwarz inequality for three vectors. -/
theorem cs_triple_product_eq8 (ψ₁ ψ₂ ψ₃ : E) :
    ‖⟪ψ₁, ψ₂⟫_ℂ‖ * ‖⟪ψ₂, ψ₃⟫_ℂ‖ * ‖⟪ψ₁, ψ₃⟫_ℂ‖ ≤ ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 := by
  have h12 : ‖⟪ψ₁, ψ₂⟫_ℂ‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ := cs_complex ψ₁ ψ₂
  have h23 : ‖⟪ψ₂, ψ₃⟫_ℂ‖ ≤ ‖ψ₂‖ * ‖ψ₃‖ := cs_complex ψ₂ ψ₃
  have h13 : ‖⟪ψ₁, ψ₃⟫_ℂ‖ ≤ ‖ψ₁‖ * ‖ψ₃‖ := cs_complex ψ₁ ψ₃
  have h1223 : ‖⟪ψ₁, ψ₂⟫_ℂ‖ * ‖⟪ψ₂, ψ₃⟫_ℂ‖ ≤ (‖ψ₁‖ * ‖ψ₂‖) * (‖ψ₂‖ * ‖ψ₃‖) :=
    mul_le_mul h12 h23 (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have hall := mul_le_mul h1223 h13 (norm_nonneg _)
    (mul_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)))
  linarith [show (‖ψ₁‖ * ‖ψ₂‖) * (‖ψ₂‖ * ‖ψ₃‖) * (‖ψ₁‖ * ‖ψ₃‖) =
    ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 by ring]

/-- **Eq. (9)** — Multiplicative Cauchy–Schwarz inequality for four vectors. -/
theorem cs_quad_product_eq9 (ψ₁ ψ₂ ψ₃ ψ₄ : E) :
    ‖⟪ψ₁, ψ₂⟫_ℂ‖ * ‖⟪ψ₁, ψ₃⟫_ℂ‖ * ‖⟪ψ₁, ψ₄⟫_ℂ‖ *
      ‖⟪ψ₂, ψ₃⟫_ℂ‖ * ‖⟪ψ₂, ψ₄⟫_ℂ‖ * ‖⟪ψ₃, ψ₄⟫_ℂ‖ ≤
    ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3 * ‖ψ₄‖ ^ 3 := by
  have h12 := cs_complex ψ₁ ψ₂
  have h13 := cs_complex ψ₁ ψ₃
  have h14 := cs_complex ψ₁ ψ₄
  have h23 := cs_complex ψ₂ ψ₃
  have h24 := cs_complex ψ₂ ψ₄
  have h34 := cs_complex ψ₃ ψ₄
  have ha : ‖⟪ψ₁, ψ₂⟫_ℂ‖ * ‖⟪ψ₁, ψ₃⟫_ℂ‖ ≤ (‖ψ₁‖ * ‖ψ₂‖) * (‖ψ₁‖ * ‖ψ₃‖) :=
    mul_le_mul h12 h13 (norm_nonneg _) (by positivity)
  have hb : ‖⟪ψ₁, ψ₂⟫_ℂ‖ * ‖⟪ψ₁, ψ₃⟫_ℂ‖ * ‖⟪ψ₁, ψ₄⟫_ℂ‖ ≤
      (‖ψ₁‖ * ‖ψ₂‖) * (‖ψ₁‖ * ‖ψ₃‖) * (‖ψ₁‖ * ‖ψ₄‖) :=
    mul_le_mul ha h14 (norm_nonneg _) (by positivity)
  have hc : ‖⟪ψ₂, ψ₃⟫_ℂ‖ * ‖⟪ψ₂, ψ₄⟫_ℂ‖ ≤ (‖ψ₂‖ * ‖ψ₃‖) * (‖ψ₂‖ * ‖ψ₄‖) :=
    mul_le_mul h23 h24 (norm_nonneg _) (by positivity)
  have hd : ‖⟪ψ₂, ψ₃⟫_ℂ‖ * ‖⟪ψ₂, ψ₄⟫_ℂ‖ * ‖⟪ψ₃, ψ₄⟫_ℂ‖ ≤
      (‖ψ₂‖ * ‖ψ₃‖) * (‖ψ₂‖ * ‖ψ₄‖) * (‖ψ₃‖ * ‖ψ₄‖) :=
    mul_le_mul hc h34 (norm_nonneg _) (by positivity)
  have hall := mul_le_mul hb hd (by positivity) (by positivity)
  have heq :
      (‖ψ₁‖ * ‖ψ₂‖) * (‖ψ₁‖ * ‖ψ₃‖) * (‖ψ₁‖ * ‖ψ₄‖) *
        ((‖ψ₂‖ * ‖ψ₃‖) * (‖ψ₂‖ * ‖ψ₄‖) * (‖ψ₃‖ * ‖ψ₄‖)) =
      ‖ψ₁‖ ^ 3 * ‖ψ₂‖ ^ 3 * ‖ψ₃‖ ^ 3 * ‖ψ₄‖ ^ 3 := by ring
  linarith [mul_assoc (‖⟪ψ₁, ψ₂⟫_ℂ‖ * ‖⟪ψ₁, ψ₃⟫_ℂ‖ * ‖⟪ψ₁, ψ₄⟫_ℂ‖)
    (‖⟪ψ₂, ψ₃⟫_ℂ‖ * ‖⟪ψ₂, ψ₄⟫_ℂ‖) ‖⟪ψ₃, ψ₄⟫_ℂ‖]

private theorem inner_self_complex (u : E) : ⟪u, u⟫_ℂ = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  change ((‖u‖ : ℂ) ^ 2) = ((‖u‖ ^ 2 : ℝ) : ℂ)
  rw [Complex.ofReal_pow]

/-- **Eq. (10)** — Buzano's three-vector inequality in complex inner product spaces:
`2 * ‖⟪ψ₁, ψ₃⟫ * ⟪ψ₃, ψ₂⟫‖ ≤ (‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫‖) * ‖ψ₃‖²`. -/
theorem buzano_inequality_eq10 (ψ₁ ψ₂ ψ₃ : E) :
    2 * ‖⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ‖ ≤ (‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_ℂ‖) * ‖ψ₃‖ ^ 2 := by
  by_cases h3 : ψ₃ = 0
  · subst h3; simp
  · have h3pos : 0 < ‖ψ₃‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h3)
    -- Reflection `w = (2 * ⟪ψ₃, ψ₁⟫ / ‖ψ₃‖²) • ψ₃ - ψ₁` satisfies `‖w‖ = ‖ψ₁‖`.
    set n3 : ℂ := ((‖ψ₃‖ ^ 2 : ℝ) : ℂ)
    set c : ℂ := (2 : ℂ) * ⟪ψ₃, ψ₁⟫_ℂ / n3
    set w : E := c • ψ₃ - ψ₁
    have hne : n3 ≠ 0 := Complex.ofReal_ne_zero.mpr h3pos.ne'
    have hnorm_w_sq : ‖w‖ ^ 2 = ‖ψ₁‖ ^ 2 := by
      have hre : ‖w‖ ^ 2 = (⟪w, w⟫_ℂ).re := by
        rw [inner_self_complex, Complex.ofReal_re]
      have hinner_ww : ⟪w, w⟫_ℂ = ⟪ψ₁, ψ₁⟫_ℂ := by
        dsimp [w]
        rw [inner_sub_left, inner_sub_right, inner_sub_right,
          inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
          inner_self_complex, show ⟪ψ₁, ψ₃⟫_ℂ = starRingEnd ℂ ⟪ψ₃, ψ₁⟫_ℂ from
            (inner_conj_symm ψ₁ ψ₃).symm]
        dsimp [c]
        have hconj : (starRingEnd ℂ) (((2 : ℂ) * ⟪ψ₃, ψ₁⟫_ℂ) / n3) =
            ((2 : ℂ) * (starRingEnd ℂ) ⟪ψ₃, ψ₁⟫_ℂ) / n3 := by
          rw [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal]
        rw [hconj]
        change ((2 : ℂ) * (starRingEnd ℂ) ⟪ψ₃, ψ₁⟫_ℂ / n3) * ((2 : ℂ) * ⟪ψ₃, ψ₁⟫_ℂ / n3 * n3) -
            ((2 : ℂ) * (starRingEnd ℂ) ⟪ψ₃, ψ₁⟫_ℂ / n3) * ⟪ψ₃, ψ₁⟫_ℂ -
            ((2 : ℂ) * ⟪ψ₃, ψ₁⟫_ℂ / n3 * (starRingEnd ℂ) ⟪ψ₃, ψ₁⟫_ℂ - ⟪ψ₁, ψ₁⟫_ℂ) =
          ⟪ψ₁, ψ₁⟫_ℂ
        field_simp [hne]
        ring
      rw [hre, hinner_ww, inner_self_complex, Complex.ofReal_re]
    have hnorm_w : ‖w‖ = ‖ψ₁‖ := by
      nlinarith [norm_nonneg w, norm_nonneg ψ₁]
    have hcs : ‖⟪w, ψ₂⟫_ℂ‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ := by
      simpa [hnorm_w] using cs_complex w ψ₂
    have hinner_w2 : ⟪w, ψ₂⟫_ℂ =
        ((2 : ℂ) * (⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ)) / n3 - ⟪ψ₁, ψ₂⟫_ℂ := by
      dsimp [w]
      rw [inner_sub_left, inner_smul_left]
      dsimp [c]
      have hconj : (starRingEnd ℂ) (((2 : ℂ) * ⟪ψ₃, ψ₁⟫_ℂ) / n3) =
          ((2 : ℂ) * ⟪ψ₁, ψ₃⟫_ℂ) / n3 := by
        rw [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, inner_conj_symm]
      rw [hconj]
      ring
    have htri : ‖((2 : ℂ) * (⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ)) / n3‖ -
        ‖⟪ψ₁, ψ₂⟫_ℂ‖ ≤ ‖⟪w, ψ₂⟫_ℂ‖ := by
      rw [hinner_w2]
      exact norm_sub_norm_le _ _
    have hdiv : ‖((2 : ℂ) * (⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ)) / n3‖ =
        (2 * ‖⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ‖) / ‖ψ₃‖ ^ 2 := by
      dsimp [n3]
      rw [norm_div, norm_mul, Complex.norm_real, Real.norm_of_nonneg h3pos.le]
      norm_num
    rw [hdiv] at htri
    have hbound : (2 * ‖⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ‖) / ‖ψ₃‖ ^ 2 ≤ ‖ψ₁‖ * ‖ψ₂‖ + ‖⟪ψ₁, ψ₂⟫_ℂ‖ := by
      linarith
    exact (div_le_iff₀ h3pos).mp hbound

/-- **Eq. (12)** — Weaker form of Buzano's inequality. -/
theorem buzano_weak_eq12 (ψ₁ ψ₂ ψ₃ : E) :
    ‖⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ‖ ≤ ‖ψ₁‖ * ‖ψ₂‖ * ‖ψ₃‖ ^ 2 := by
  have hb := buzano_inequality_eq10 ψ₁ ψ₂ ψ₃
  have h12 := cs_complex ψ₁ ψ₂
  nlinarith [sq_nonneg ‖ψ₃‖]

/-- **Three-vector Gram determinant non-negativity**:
`‖ψ₁‖² ‖ψ₂‖² ‖ψ₃‖² + 2 Re(⟪ψ₁, ψ₂⟫ ⟪ψ₂, ψ₃⟫ ⟪ψ₃, ψ₁⟫) - ‖ψ₁‖² ‖⟪ψ₂, ψ₃⟫‖² - ‖ψ₂‖² ‖⟪ψ₃, ψ₁⟫‖² - ‖ψ₃‖² ‖⟪ψ₁, ψ₂⟫‖² ≥ 0`. -/
theorem gram3_det_nonneg (ψ₁ ψ₂ ψ₃ : E) :
    ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_ℂ‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_ℂ‖ ^ 2 +
      ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_ℂ‖ ^ 2 ≤
    ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 +
      2 * (⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ).re := by
  by_cases h3 : ψ₃ = 0
  · subst h3; simp
  · have h3pos : 0 < ‖ψ₃‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr h3)
    -- Project `ψ₁` and `ψ₂` orthogonally to `ψ₃`: `w_i = ‖ψ₃‖² ψ_i - ⟪ψ₃, ψ_i⟫ ψ₃`.
    set a : ℂ := ((‖ψ₃‖ ^ 2 : ℝ) : ℂ)
    set w₁ : E := a • ψ₁ - ⟪ψ₃, ψ₁⟫_ℂ • ψ₃
    set w₂ : E := a • ψ₂ - ⟪ψ₃, ψ₂⟫_ℂ • ψ₃
    have hcs : ‖⟪w₁, w₂⟫_ℂ‖ ^ 2 ≤ ‖w₁‖ ^ 2 * ‖w₂‖ ^ 2 := by
      have h := cs_complex w₁ w₂
      have hsq := sq_le_sq' (by linarith [norm_nonneg ⟪w₁, w₂⟫_ℂ, norm_nonneg w₁, norm_nonneg w₂]) h
      simpa [mul_pow] using hsq
    have hnorm_sq : ∀ (ψ : E), ‖a • ψ - ⟪ψ₃, ψ⟫_ℂ • ψ₃‖ ^ 2 =
        ‖ψ₃‖ ^ 2 * (‖ψ‖ ^ 2 * ‖ψ₃‖ ^ 2 - ‖⟪ψ₃, ψ⟫_ℂ‖ ^ 2) := by
      intro ψ
      have hre : ‖a • ψ - ⟪ψ₃, ψ⟫_ℂ • ψ₃‖ ^ 2 =
          (⟪a • ψ - ⟪ψ₃, ψ⟫_ℂ • ψ₃, a • ψ - ⟪ψ₃, ψ⟫_ℂ • ψ₃⟫_ℂ).re := by
        rw [inner_self_complex, Complex.ofReal_re]
      rw [hre, inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_self_complex, inner_self_complex]
      have ha_conj : (starRingEnd ℂ) a = a := Complex.conj_ofReal _
      have hsymm : ⟪ψ, ψ₃⟫_ℂ = (starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ := (inner_conj_symm ψ ψ₃).symm
      rw [ha_conj, hsymm]
      have h1 : ⟪ψ₃, ψ⟫_ℂ * (starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ = ((‖⟪ψ₃, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : (starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ * ⟪ψ₃, ψ⟫_ℂ = ((‖⟪ψ₃, ψ⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, h1]
      have hcomb :
          a * (a * ((‖ψ‖ ^ 2 : ℝ) : ℂ)) - a * (⟪ψ₃, ψ⟫_ℂ * (starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ) -
            ((starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ * (a * ⟪ψ₃, ψ⟫_ℂ) -
              (starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ * (⟪ψ₃, ψ⟫_ℂ * ((‖ψ₃‖ ^ 2 : ℝ) : ℂ))) =
          ((‖ψ₃‖ ^ 2 * (‖ψ‖ ^ 2 * ‖ψ₃‖ ^ 2 - ‖⟪ψ₃, ψ⟫_ℂ‖ ^ 2) : ℝ) : ℂ) := by
        calc
          a * (a * ((‖ψ‖ ^ 2 : ℝ) : ℂ)) - a * (⟪ψ₃, ψ⟫_ℂ * (starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ) -
              ((starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ * (a * ⟪ψ₃, ψ⟫_ℂ) -
                (starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ * (⟪ψ₃, ψ⟫_ℂ * ((‖ψ₃‖ ^ 2 : ℝ) : ℂ)))
              = a * a * ((‖ψ‖ ^ 2 : ℝ) : ℂ) - a * (⟪ψ₃, ψ⟫_ℂ * (starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ) -
                a * ((starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ * ⟪ψ₃, ψ⟫_ℂ) +
                ((starRingEnd ℂ) ⟪ψ₃, ψ⟫_ℂ * ⟪ψ₃, ψ⟫_ℂ) * a := by
                  dsimp [a]; ring
          _ = ((‖ψ₃‖ ^ 2 * (‖ψ‖ ^ 2 * ‖ψ₃‖ ^ 2 - ‖⟪ψ₃, ψ⟫_ℂ‖ ^ 2) : ℝ) : ℂ) := by
                  rw [h1, h2]; dsimp [a]; push_cast; ring
      rw [hcomb, Complex.ofReal_re]
    have hinner_w12 : ⟪w₁, w₂⟫_ℂ = a * (a * ⟪ψ₁, ψ₂⟫_ℂ - ⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ) := by
      dsimp [w₁, w₂]
      rw [inner_sub_left, inner_sub_right, inner_sub_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
        inner_self_complex]
      have ha_conj : (starRingEnd ℂ) a = a := Complex.conj_ofReal _
      have h1 : (starRingEnd ℂ) ⟪ψ₃, ψ₁⟫_ℂ = ⟪ψ₁, ψ₃⟫_ℂ := inner_conj_symm ψ₁ ψ₃
      rw [ha_conj, h1]
      change a * (a * ⟪ψ₁, ψ₂⟫_ℂ) - a * (⟪ψ₃, ψ₂⟫_ℂ * ⟪ψ₁, ψ₃⟫_ℂ) -
          (⟪ψ₁, ψ₃⟫_ℂ * (a * ⟪ψ₃, ψ₂⟫_ℂ) - ⟪ψ₁, ψ₃⟫_ℂ * (⟪ψ₃, ψ₂⟫_ℂ * a)) = _
      ring
    have hnorm_w12_sq : ‖⟪w₁, w₂⟫_ℂ‖ ^ 2 =
        ‖ψ₃‖ ^ 4 * (‖ψ₃‖ ^ 4 * ‖⟪ψ₁, ψ₂⟫_ℂ‖ ^ 2 -
          2 * ‖ψ₃‖ ^ 2 * (⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ).re +
          ‖⟪ψ₁, ψ₃⟫_ℂ‖ ^ 2 * ‖⟪ψ₃, ψ₂⟫_ℂ‖ ^ 2) := by
      rw [hinner_w12, norm_mul, mul_pow]
      have ha_n : ‖a‖ = ‖ψ₃‖ ^ 2 := by
        dsimp [a]; rw [Complex.norm_real, Real.norm_of_nonneg h3pos.le]
      have hdiff : ‖a * ⟪ψ₁, ψ₂⟫_ℂ - ⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ‖ ^ 2 =
          ‖a * ⟪ψ₁, ψ₂⟫_ℂ‖ ^ 2 -
            2 * ((a * ⟪ψ₁, ψ₂⟫_ℂ) * (starRingEnd ℂ) (⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ)).re +
            ‖⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ‖ ^ 2 := by
        have hsq : ∀ u v : ℂ, ‖u - v‖ ^ 2 = ‖u‖ ^ 2 - 2 * (u * (starRingEnd ℂ) v).re + ‖v‖ ^ 2 := by
          intro u v
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
            Complex.normSq_sub]
          simp [Complex.normSq_apply, Complex.mul_re]
          ring
        exact hsq _ _
      rw [hdiff, norm_mul, mul_pow, norm_mul, mul_pow, ha_n]
      have hconj_prod : (starRingEnd ℂ) (⟪ψ₁, ψ₃⟫_ℂ * ⟪ψ₃, ψ₂⟫_ℂ) = ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ := by
        rw [map_mul, inner_conj_symm, inner_conj_symm, mul_comm]
      rw [hconj_prod]
      have hre_a : ((a * ⟪ψ₁, ψ₂⟫_ℂ) * (⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ)).re =
          ‖ψ₃‖ ^ 2 * (⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ).re := by
        dsimp [a]
        rw [show ((‖ψ₃‖ ^ 2 : ℝ) : ℂ) * ⟪ψ₁, ψ₂⟫_ℂ * (⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ) =
          ((‖ψ₃‖ ^ 2 : ℝ) : ℂ) * (⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ) by ring,
          Complex.re_ofReal_mul]
      rw [hre_a]
      ring
    rw [hnorm_w12_sq, hnorm_sq ψ₁, hnorm_sq ψ₂] at hcs
    have hsym23 : ‖⟪ψ₃, ψ₂⟫_ℂ‖ = ‖⟪ψ₂, ψ₃⟫_ℂ‖ := by
      rw [← inner_conj_symm ψ₃ ψ₂, RCLike.norm_conj]
    have hsym13 : ‖⟪ψ₁, ψ₃⟫_ℂ‖ = ‖⟪ψ₃, ψ₁⟫_ℂ‖ := by
      rw [← inner_conj_symm ψ₁ ψ₃, RCLike.norm_conj]
    rw [hsym23, hsym13] at hcs
    have hfactor : 0 ≤ ‖ψ₃‖ ^ 6 *
        (‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 + 2 * (⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ).re -
          (‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_ℂ‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_ℂ‖ ^ 2 +
            ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_ℂ‖ ^ 2)) := by
      linarith
    have h6pos : 0 < ‖ψ₃‖ ^ 6 := by positivity
    nlinarith

/-- **Eq. (11)** — Generalized Schwarz inequality for three vectors (Lupu–Schwarz):
`‖ψ₁‖² ‖⟪ψ₂, ψ₃⟫‖² + ‖ψ₂‖² ‖⟪ψ₃, ψ₁⟫‖² + ‖ψ₃‖² ‖⟪ψ₁, ψ₂⟫‖² ≤ ‖ψ₁‖² ‖ψ₂‖² ‖ψ₃‖² + 2 ‖⟪ψ₁, ψ₂⟫ ⟪ψ₂, ψ₃⟫ ⟪ψ₃, ψ₁⟫‖`. -/
theorem generalized_schwarz_three_eq11 (ψ₁ ψ₂ ψ₃ : E) :
    ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_ℂ‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_ℂ‖ ^ 2 +
      ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_ℂ‖ ^ 2 ≤
    ‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2 +
      2 * ‖⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ‖ := by
  have hgram := gram3_det_nonneg ψ₁ ψ₂ ψ₃
  have hre : (⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ).re ≤
      ‖⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ‖ := Complex.re_le_norm _
  linarith

/-- **Eq. (13)** — Weaker symmetric three-vector Schwarz inequality. -/
theorem generalized_schwarz_three_weak_eq13 (ψ₁ ψ₂ ψ₃ : E) :
    ‖ψ₁‖ ^ 2 * ‖⟪ψ₂, ψ₃⟫_ℂ‖ ^ 2 + ‖ψ₂‖ ^ 2 * ‖⟪ψ₃, ψ₁⟫_ℂ‖ ^ 2 +
      ‖ψ₃‖ ^ 2 * ‖⟪ψ₁, ψ₂⟫_ℂ‖ ^ 2 ≤
    3 * (‖ψ₁‖ ^ 2 * ‖ψ₂‖ ^ 2 * ‖ψ₃‖ ^ 2) := by
  have h11 := generalized_schwarz_three_eq11 ψ₁ ψ₂ ψ₃
  have h8 := cs_triple_product_eq8 ψ₁ ψ₂ ψ₃
  have hnorm_prod : ‖⟪ψ₁, ψ₂⟫_ℂ * ⟪ψ₂, ψ₃⟫_ℂ * ⟪ψ₃, ψ₁⟫_ℂ‖ =
      ‖⟪ψ₁, ψ₂⟫_ℂ‖ * ‖⟪ψ₂, ψ₃⟫_ℂ‖ * ‖⟪ψ₁, ψ₃⟫_ℂ‖ := by
    rw [norm_mul, norm_mul, ← inner_conj_symm ψ₁ ψ₃, RCLike.norm_conj]
  rw [hnorm_prod] at h11
  linarith

/-- **Eq. (17)** — Jensen's inequality for the Hilbert-space norm. -/
theorem jensen_norm_eq17 {ι : Type*} (s : Finset ι) (p : ι → ℝ) (ψ : ι → E)
    (hp : ∀ i ∈ s, 0 ≤ p i) :
    ‖∑ i ∈ s, (p i : ℂ) • ψ i‖ ≤ ∑ i ∈ s, p i * ‖ψ i‖ := by
  calc
    ‖∑ i ∈ s, (p i : ℂ) • ψ i‖ ≤ ∑ i ∈ s, ‖(p i : ℂ) • ψ i‖ := norm_sum_le _ _
    _ = ∑ i ∈ s, p i * ‖ψ i‖ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (hp i hi)]

/-- **Eq. (18)** — Jensen's inequality for the squared Hilbert-space norm. -/
theorem jensen_norm_sq_eq18 {ι : Type*} (s : Finset ι) (p : ι → ℝ) (ψ : ι → E)
    (hp : ∀ i ∈ s, 0 ≤ p i) (hsum : ∑ i ∈ s, p i = 1) :
    ‖∑ i ∈ s, (p i : ℂ) • ψ i‖ ^ 2 ≤ ∑ i ∈ s, p i * ‖ψ i‖ ^ 2 := by
  have h1 : ‖∑ i ∈ s, (p i : ℂ) • ψ i‖ ≤ ∑ i ∈ s, p i * ‖ψ i‖ := jensen_norm_eq17 s p ψ hp
  have h2 : (∑ i ∈ s, p i * ‖ψ i‖) ^ 2 ≤ ∑ i ∈ s, p i * ‖ψ i‖ ^ 2 := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => Real.sqrt (p i))
      (fun i => Real.sqrt (p i) * ‖ψ i‖)
    have hlhs : ∑ i ∈ s, Real.sqrt (p i) * (Real.sqrt (p i) * ‖ψ i‖) = ∑ i ∈ s, p i * ‖ψ i‖ := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [← mul_assoc, Real.mul_self_sqrt (hp i hi)]
    have hrhs1 : ∑ i ∈ s, Real.sqrt (p i) ^ 2 = 1 := by
      have : ∑ i ∈ s, Real.sqrt (p i) ^ 2 = ∑ i ∈ s, p i :=
        Finset.sum_congr rfl fun i hi => Real.sq_sqrt (hp i hi)
      rw [this, hsum]
    have hrhs2 : ∑ i ∈ s, (Real.sqrt (p i) * ‖ψ i‖) ^ 2 = ∑ i ∈ s, p i * ‖ψ i‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [mul_pow, Real.sq_sqrt (hp i hi)]
    rw [hlhs, hrhs1, hrhs2, one_mul] at hcs
    exact hcs
  have hsq : ‖∑ i ∈ s, (p i : ℂ) • ψ i‖ ^ 2 ≤ (∑ i ∈ s, p i * ‖ψ i‖) ^ 2 :=
    sq_le_sq' (by linarith [norm_nonneg (∑ i ∈ s, (p i : ℂ) • ψ i),
      Finset.sum_nonneg fun i hi => mul_nonneg (hp i hi) (norm_nonneg (ψ i))]) h1
  linarith

omit [InnerProductSpace ℂ E] in
/-- **Eq. (19)** — Generalized triangle inequality for `N` vectors. -/
theorem generalized_triangle_eq19 {N : ℕ} (ψ : Fin N → E) :
    ‖∑ i : Fin N, ψ i‖ ≤ ∑ i : Fin N, ‖ψ i‖ :=
  norm_sum_le Finset.univ ψ

/-- **Eq. (20)** — Sum of squared norms dominates `(1 / N) * ‖∑ ψ_i‖²`. -/
theorem sum_norm_sq_ge_avg_eq20 {N : ℕ} (hN : 0 < N) (ψ : Fin N → E) :
    (1 / (N : ℝ)) * ‖∑ i : Fin N, ψ i‖ ^ 2 ≤ ∑ i : Fin N, ‖ψ i‖ ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hj := jensen_norm_sq_eq18 Finset.univ (fun _ : Fin N => (1 / (N : ℝ))) ψ
    (fun _ _ => by positivity) (by simp [hNpos.ne'])
  have hsmul : ∑ i : Fin N, ((1 / (N : ℝ) : ℝ) : ℂ) • ψ i =
      ((1 / (N : ℝ) : ℝ) : ℂ) • ∑ i : Fin N, ψ i := (Finset.smul_sum).symm
  rw [hsmul, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
    ← Finset.mul_sum] at hj
  have hmul := mul_le_mul_of_nonneg_left hj hNpos.le
  have h1 : (N : ℝ) * ((1 / (N : ℝ)) ^ 2 * ‖∑ i : Fin N, ψ i‖ ^ 2) =
      (1 / (N : ℝ)) * ‖∑ i : Fin N, ψ i‖ ^ 2 := by field_simp [hNpos.ne']
  have h2 : (N : ℝ) * ((1 / (N : ℝ)) * ∑ i : Fin N, ‖ψ i‖ ^ 2) =
      ∑ i : Fin N, ‖ψ i‖ ^ 2 := by field_simp [hNpos.ne']
  linarith

/-- **Eq. (21)** — Triangle inequality of the second kind for two vectors. -/
theorem second_triangle_eq21 (ψ₁ ψ₂ : E) :
    (1 / 2 : ℝ) * ‖ψ₁ + ψ₂‖ ^ 2 ≤ ‖ψ₁‖ ^ 2 + ‖ψ₂‖ ^ 2 := by
  have h := sum_norm_sq_ge_avg_eq20 (N := 2) (by norm_num) ![ψ₁, ψ₂]
  simpa [Fin.sum_univ_two] using h

end InnerProductInequalities

/-! ## Section III–IV: Pure-State Observables, Covariance, and Generalized Uncertainty Relations -/

section PureStateObservables

variable {d : Type*} [Fintype d]

/-- Action of a Hermitian matrix `A` on a state vector `φ : EuclideanSpace ℂ d`. -/
noncomputable def applyHerm (A : HermitianMat d ℂ) (φ : EuclideanSpace ℂ d) : EuclideanSpace ℂ d :=
  WithLp.toLp 2 (A.mat.mulVec φ.ofLp)

/-- Real expectation value `⟨A⟩_φ = Re ⟪φ, A φ⟫` of a Hermitian observable `A` in state `φ`. -/
noncomputable def expValPure (φ : EuclideanSpace ℂ d) (A : HermitianMat d ℂ) : ℝ :=
  (⟪φ, applyHerm A φ⟫_ℂ).re

/-- **Eqs. (2), (22)** — Centered fluctuation vector `δ_φ A |φ⟩ = A |φ⟩ - ⟨A⟩_φ |φ⟩`. -/
noncomputable def centeredVec (φ : EuclideanSpace ℂ d) (A : HermitianMat d ℂ) : EuclideanSpace ℂ d :=
  applyHerm A φ - ((expValPure φ A : ℝ) : ℂ) • φ

/-- **Eq. (1)** — Pure-state standard deviation `Δ_φ A = ‖δ_φ A |φ⟩‖`. -/
noncomputable def stdDevPure (φ : EuclideanSpace ℂ d) (A : HermitianMat d ℂ) : ℝ :=
  ‖centeredVec φ A‖

/-- **Eq. (24)** — Quantum correlation function (covariance) `C_φ(A, B) = ⟪δ_φ A φ, δ_φ B φ⟫`. -/
noncomputable def covPure (φ : EuclideanSpace ℂ d) (A B : HermitianMat d ℂ) : ℂ :=
  ⟪centeredVec φ A, centeredVec φ B⟫_ℂ

/-- Hermitian inner-product symmetry `⟪applyHerm A u, v⟫ = ⟪u, applyHerm A v⟫`. -/
theorem inner_applyHerm_left (A : HermitianMat d ℂ) (u v : EuclideanSpace ℂ d) :
    ⟪applyHerm A u, v⟫_ℂ = ⟪u, applyHerm A v⟫_ℂ := by
  simp only [applyHerm, EuclideanSpace.inner_eq_star_dotProduct]
  change v.ofLp ⬝ᵥ star (A.mat.mulVec u.ofLp) = (A.mat.mulVec v.ofLp) ⬝ᵥ star u.ofLp
  simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul']
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hH : star (A.mat j i) = A.mat i j := by
    have := congrFun (congrFun A.H.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hH]
  ring

/-- `⟪φ, A φ⟫` is real for every Hermitian matrix `A`. -/
theorem inner_applyHerm_self_real (A : HermitianMat d ℂ) (φ : EuclideanSpace ℂ d) :
    ⟪φ, applyHerm A φ⟫_ℂ = ((expValPure φ A : ℝ) : ℂ) := by
  have hconj : (starRingEnd ℂ) ⟪φ, applyHerm A φ⟫_ℂ = ⟪φ, applyHerm A φ⟫_ℂ := by
    rw [inner_conj_symm, inner_applyHerm_left]
  have him : (⟪φ, applyHerm A φ⟫_ℂ).im = 0 := by
    have := congrArg Complex.im hconj
    simp only [Complex.conj_im] at this
    linarith
  exact Complex.ext (by rfl) (by simpa using him)

/-- For normalized `φ` (`‖φ‖ = 1`), `φ` is orthogonal to `centeredVec φ A`. -/
theorem inner_self_centeredVec_eq_zero (φ : EuclideanSpace ℂ d) (hφ : ‖φ‖ = 1)
    (A : HermitianMat d ℂ) :
    ⟪φ, centeredVec φ A⟫_ℂ = 0 := by
  unfold centeredVec
  rw [inner_sub_right, inner_smul_right, inner_self_complex, hφ, one_pow,
    Complex.ofReal_one, mul_one, inner_applyHerm_self_real, sub_self]

/-- **Eq. (24) expansion**: `covPure φ A B = ⟪φ, A (B φ)⟫ - ⟨A⟩_φ ⟨B⟩_φ` for `‖φ‖ = 1`. -/
theorem covPure_eq_inner_sub_prod (φ : EuclideanSpace ℂ d) (hφ : ‖φ‖ = 1)
    (A B : HermitianMat d ℂ) :
    covPure φ A B = ⟪φ, applyHerm A (applyHerm B φ)⟫_ℂ -
      ((expValPure φ A : ℝ) : ℂ) * ((expValPure φ B : ℝ) : ℂ) := by
  unfold covPure centeredVec
  rw [inner_sub_left, inner_sub_right, inner_sub_right,
    inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
    inner_applyHerm_left, inner_self_complex, hφ, one_pow, Complex.ofReal_one,
    Complex.conj_ofReal, inner_applyHerm_self_real]
  have hA : ⟪applyHerm A φ, φ⟫_ℂ = ((expValPure φ A : ℝ) : ℂ) := by
    rw [inner_applyHerm_left, inner_applyHerm_self_real]
  rw [hA]
  ring

/-- Imaginary part of `covPure φ A B` equals `(1 / (2i)) ⟪φ, [A, B] φ⟫`, i.e.,
`2 * |(covPure φ A B).im| = ‖⟪φ, [A, B] φ⟫‖`. -/
theorem two_abs_covPure_im_eq_norm_comm (φ : EuclideanSpace ℂ d) (hφ : ‖φ‖ = 1)
    (A B : HermitianMat d ℂ) :
    2 * |(covPure φ A B).im| =
      ‖⟪φ, applyHerm A (applyHerm B φ)⟫_ℂ - ⟪φ, applyHerm B (applyHerm A φ)⟫_ℂ‖ := by
  have h1 := covPure_eq_inner_sub_prod φ hφ A B
  have h2 := covPure_eq_inner_sub_prod φ hφ B A
  have hsymm : covPure φ B A = (starRingEnd ℂ) (covPure φ A B) := by
    unfold covPure
    exact (inner_conj_symm _ _).symm
  have hdiff : covPure φ A B - (starRingEnd ℂ) (covPure φ A B) =
      ⟪φ, applyHerm A (applyHerm B φ)⟫_ℂ - ⟪φ, applyHerm B (applyHerm A φ)⟫_ℂ := by
    rw [← hsymm, h1, h2]
    ring
  rw [← hdiff]
  have hz : covPure φ A B - (starRingEnd ℂ) (covPure φ A B) =
      ((2 * (covPure φ A B).im : ℝ) : ℂ) * Complex.I := by
    apply Complex.ext
    · simp
    · simp; ring
  rw [hz, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2)]

/-- `‖⟪φ, [A, B] φ⟫‖ / 2 ≤ ‖covPure φ A B‖`. -/
theorem half_norm_comm_le_norm_covPure (φ : EuclideanSpace ℂ d) (hφ : ‖φ‖ = 1)
    (A B : HermitianMat d ℂ) :
    (1 / 2 : ℝ) * ‖⟪φ, applyHerm A (applyHerm B φ)⟫_ℂ - ⟪φ, applyHerm B (applyHerm A φ)⟫_ℂ‖ ≤
      ‖covPure φ A B‖ := by
  rw [← two_abs_covPure_im_eq_norm_comm φ hφ A B]
  have him : |(covPure φ A B).im| ≤ ‖covPure φ A B‖ := Complex.abs_im_le_norm _
  linarith

/-- **Eq. (23)** — Robertson–Schrödinger uncertainty relation for two observables. -/
theorem robertson_schrodinger_eq23 (φ : EuclideanSpace ℂ d) (A B : HermitianMat d ℂ) :
    ‖covPure φ A B‖ ≤ stdDevPure φ A * stdDevPure φ B :=
  cs_complex (centeredVec φ A) (centeredVec φ B)

/-- **Eq. (25)** — Heisenberg–Robertson uncertainty relation for two observables. -/
theorem heisenberg_robertson_eq25 (φ : EuclideanSpace ℂ d) (hφ : ‖φ‖ = 1)
    (A B : HermitianMat d ℂ) :
    (1 / 2 : ℝ) * ‖⟪φ, applyHerm A (applyHerm B φ)⟫_ℂ - ⟪φ, applyHerm B (applyHerm A φ)⟫_ℂ‖ ≤
      stdDevPure φ A * stdDevPure φ B :=
  le_trans (half_norm_comm_le_norm_covPure φ hφ A B) (robertson_schrodinger_eq23 φ A B)

/-- **Eq. (26)** — Multiplicative three-observable Robertson–Schrödinger uncertainty relation. -/
theorem triple_sr_eq26 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ) :
    ‖covPure φ A₁ A₂‖ * ‖covPure φ A₂ A₃‖ * ‖covPure φ A₁ A₃‖ ≤
      stdDevPure φ A₁ ^ 2 * stdDevPure φ A₂ ^ 2 * stdDevPure φ A₃ ^ 2 :=
  cs_triple_product_eq8 (centeredVec φ A₁) (centeredVec φ A₂) (centeredVec φ A₃)

/-- **Eq. (27)** — Multiplicative three-observable Heisenberg–Robertson uncertainty relation. -/
theorem triple_hr_eq27 (φ : EuclideanSpace ℂ d) (hφ : ‖φ‖ = 1) (A₁ A₂ A₃ : HermitianMat d ℂ) :
    (1 / 8 : ℝ) *
      ‖⟪φ, applyHerm A₁ (applyHerm A₂ φ)⟫_ℂ - ⟪φ, applyHerm A₂ (applyHerm A₁ φ)⟫_ℂ‖ *
      ‖⟪φ, applyHerm A₂ (applyHerm A₃ φ)⟫_ℂ - ⟪φ, applyHerm A₃ (applyHerm A₂ φ)⟫_ℂ‖ *
      ‖⟪φ, applyHerm A₁ (applyHerm A₃ φ)⟫_ℂ - ⟪φ, applyHerm A₃ (applyHerm A₁ φ)⟫_ℂ‖ ≤
    stdDevPure φ A₁ ^ 2 * stdDevPure φ A₂ ^ 2 * stdDevPure φ A₃ ^ 2 := by
  have h12 := half_norm_comm_le_norm_covPure φ hφ A₁ A₂
  have h23 := half_norm_comm_le_norm_covPure φ hφ A₂ A₃
  have h13 := half_norm_comm_le_norm_covPure φ hφ A₁ A₃
  have ha := mul_le_mul h12 h23 (by positivity) (by positivity)
  have hb := mul_le_mul ha h13 (by positivity) (by positivity)
  have h26 := triple_sr_eq26 φ A₁ A₂ A₃
  linarith

/-- **Eq. (28)** — Multiplicative four-observable Robertson–Schrödinger uncertainty relation. -/
theorem quad_sr_eq28 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ A₄ : HermitianMat d ℂ) :
    ‖covPure φ A₁ A₂‖ * ‖covPure φ A₁ A₃‖ * ‖covPure φ A₁ A₄‖ *
      ‖covPure φ A₂ A₃‖ * ‖covPure φ A₂ A₄‖ * ‖covPure φ A₃ A₄‖ ≤
    stdDevPure φ A₁ ^ 3 * stdDevPure φ A₂ ^ 3 * stdDevPure φ A₃ ^ 3 * stdDevPure φ A₄ ^ 3 :=
  cs_quad_product_eq9 (centeredVec φ A₁) (centeredVec φ A₂) (centeredVec φ A₃) (centeredVec φ A₄)

/-- **Eq. (29) (exact constant `1/64 = (1/2)^6`)** — Multiplicative four-observable
Heisenberg–Robertson uncertainty relation. Note: the paper prints `1/16` in Eq. (29), whereas
multiplying six factors of `1/2` gives `1/64`. -/
theorem quad_hr_eq29_exact (φ : EuclideanSpace ℂ d) (hφ : ‖φ‖ = 1)
    (A₁ A₂ A₃ A₄ : HermitianMat d ℂ) :
    (1 / 64 : ℝ) *
      ‖⟪φ, applyHerm A₁ (applyHerm A₂ φ)⟫_ℂ - ⟪φ, applyHerm A₂ (applyHerm A₁ φ)⟫_ℂ‖ *
      ‖⟪φ, applyHerm A₁ (applyHerm A₃ φ)⟫_ℂ - ⟪φ, applyHerm A₃ (applyHerm A₁ φ)⟫_ℂ‖ *
      ‖⟪φ, applyHerm A₁ (applyHerm A₄ φ)⟫_ℂ - ⟪φ, applyHerm A₄ (applyHerm A₁ φ)⟫_ℂ‖ *
      ‖⟪φ, applyHerm A₂ (applyHerm A₃ φ)⟫_ℂ - ⟪φ, applyHerm A₃ (applyHerm A₂ φ)⟫_ℂ‖ *
      ‖⟪φ, applyHerm A₂ (applyHerm A₄ φ)⟫_ℂ - ⟪φ, applyHerm A₄ (applyHerm A₂ φ)⟫_ℂ‖ *
      ‖⟪φ, applyHerm A₃ (applyHerm A₄ φ)⟫_ℂ - ⟪φ, applyHerm A₄ (applyHerm A₃ φ)⟫_ℂ‖ ≤
    stdDevPure φ A₁ ^ 3 * stdDevPure φ A₂ ^ 3 * stdDevPure φ A₃ ^ 3 * stdDevPure φ A₄ ^ 3 := by
  have h12 := half_norm_comm_le_norm_covPure φ hφ A₁ A₂
  have h13 := half_norm_comm_le_norm_covPure φ hφ A₁ A₃
  have h14 := half_norm_comm_le_norm_covPure φ hφ A₁ A₄
  have h23 := half_norm_comm_le_norm_covPure φ hφ A₂ A₃
  have h24 := half_norm_comm_le_norm_covPure φ hφ A₂ A₄
  have h34 := half_norm_comm_le_norm_covPure φ hφ A₃ A₄
  have ha := mul_le_mul h12 h13 (by positivity) (by positivity)
  have hb := mul_le_mul ha h14 (by positivity) (by positivity)
  have hc := mul_le_mul h23 h24 (by positivity) (by positivity)
  have hd := mul_le_mul hc h34 (by positivity) (by positivity)
  have hall := mul_le_mul hb hd (by positivity) (by positivity)
  have h28 := quad_sr_eq28 φ A₁ A₂ A₃ A₄
  linarith

/-- **Eq. (30)** — Buzano-type three-observable Robertson–Schrödinger uncertainty relation. -/
theorem buzano_sr_eq30 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ) :
    2 * ‖covPure φ A₁ A₃ * covPure φ A₃ A₂‖ ≤
      (stdDevPure φ A₁ * stdDevPure φ A₂ + ‖covPure φ A₁ A₂‖) * stdDevPure φ A₃ ^ 2 :=
  buzano_inequality_eq10 (centeredVec φ A₁) (centeredVec φ A₂) (centeredVec φ A₃)

/-- **Eq. (31)** — Weak Buzano-type three-observable Robertson–Schrödinger uncertainty relation. -/
theorem buzano_sr_weak_eq31 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ) :
    ‖covPure φ A₁ A₃ * covPure φ A₃ A₂‖ ≤
      stdDevPure φ A₁ * stdDevPure φ A₂ * stdDevPure φ A₃ ^ 2 :=
  buzano_weak_eq12 (centeredVec φ A₁) (centeredVec φ A₂) (centeredVec φ A₃)

/-- **Eq. (32)** — Weak Buzano-type three-observable Heisenberg–Robertson uncertainty relation. -/
theorem buzano_hr_eq32 (φ : EuclideanSpace ℂ d) (hφ : ‖φ‖ = 1) (A₁ A₂ A₃ : HermitianMat d ℂ) :
    (1 / 4 : ℝ) *
      ‖⟪φ, applyHerm A₁ (applyHerm A₃ φ)⟫_ℂ - ⟪φ, applyHerm A₃ (applyHerm A₁ φ)⟫_ℂ‖ *
      ‖⟪φ, applyHerm A₃ (applyHerm A₂ φ)⟫_ℂ - ⟪φ, applyHerm A₂ (applyHerm A₃ φ)⟫_ℂ‖ ≤
    stdDevPure φ A₁ * stdDevPure φ A₂ * stdDevPure φ A₃ ^ 2 := by
  have h13 := half_norm_comm_le_norm_covPure φ hφ A₁ A₃
  have h32 := half_norm_comm_le_norm_covPure φ hφ A₃ A₂
  have hm := mul_le_mul h13 h32 (by positivity) (by positivity)
  have h31 := buzano_sr_weak_eq31 φ A₁ A₂ A₃
  rw [norm_mul] at h31
  linarith

/-- **Eq. (37)** — Intelligent-state single-variance lower bound from Eq. (30). -/
theorem intelligent_buzano_eq37 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ)
    (hint : stdDevPure φ A₁ * stdDevPure φ A₂ = ‖covPure φ A₁ A₂‖) :
    ‖covPure φ A₁ A₃ * covPure φ A₃ A₂‖ ≤ stdDevPure φ A₃ ^ 2 * ‖covPure φ A₁ A₂‖ := by
  have h30 := buzano_sr_eq30 φ A₁ A₂ A₃
  rw [hint] at h30
  linarith

/-- **Eq. (33)** — Generalized three-observable Robertson–Schrödinger relation from Eq. (11). -/
theorem generalized_triple_sr_eq33 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ) :
    stdDevPure φ A₁ ^ 2 * ‖covPure φ A₂ A₃‖ ^ 2 +
      stdDevPure φ A₂ ^ 2 * ‖covPure φ A₃ A₁‖ ^ 2 +
      stdDevPure φ A₃ ^ 2 * ‖covPure φ A₁ A₂‖ ^ 2 -
      2 * ‖covPure φ A₁ A₂ * covPure φ A₂ A₃ * covPure φ A₃ A₁‖ ≤
    stdDevPure φ A₁ ^ 2 * stdDevPure φ A₂ ^ 2 * stdDevPure φ A₃ ^ 2 := by
  unfold stdDevPure covPure
  have h := generalized_schwarz_three_eq11 (centeredVec φ A₁) (centeredVec φ A₂) (centeredVec φ A₃)
  linarith

/-- **Eqs. (38)–(39)** — Intelligent-state covariance proportion identity from Eq. (33):
if `stdDevPure φ A₁ * stdDevPure φ A₂ = ‖covPure φ A₁ A₂‖`, then
`stdDevPure φ A₁ * ‖covPure φ A₂ A₃‖ = stdDevPure φ A₂ * ‖covPure φ A₁ A₃‖`. -/
theorem intelligent_cov_ratio_eq39 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ)
    (hint : stdDevPure φ A₁ * stdDevPure φ A₂ = ‖covPure φ A₁ A₂‖) :
    stdDevPure φ A₁ * ‖covPure φ A₂ A₃‖ = stdDevPure φ A₂ * ‖covPure φ A₁ A₃‖ := by
  have h33 := generalized_triple_sr_eq33 φ A₁ A₂ A₃
  have hsym : ‖covPure φ A₃ A₁‖ = ‖covPure φ A₁ A₃‖ := by
    unfold covPure
    rw [← inner_conj_symm, RCLike.norm_conj]
  have hprod : ‖covPure φ A₁ A₂ * covPure φ A₂ A₃ * covPure φ A₃ A₁‖ =
      ‖covPure φ A₁ A₂‖ * ‖covPure φ A₂ A₃‖ * ‖covPure φ A₁ A₃‖ := by
    rw [norm_mul, norm_mul, hsym]
  rw [hprod, hsym, ← hint] at h33
  have hsq : (stdDevPure φ A₁ * ‖covPure φ A₂ A₃‖ - stdDevPure φ A₂ * ‖covPure φ A₁ A₃‖) ^ 2 ≤ 0 := by
    linarith
  have hzero : stdDevPure φ A₁ * ‖covPure φ A₂ A₃‖ - stdDevPure φ A₂ * ‖covPure φ A₁ A₃‖ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  linarith

/-- **Eq. (34)** — Weaker symmetric three-observable Robertson–Schrödinger relation. -/
theorem generalized_triple_sr_weak_eq34 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ) :
    (1 / 3 : ℝ) * (stdDevPure φ A₁ ^ 2 * ‖covPure φ A₂ A₃‖ ^ 2 +
      stdDevPure φ A₂ ^ 2 * ‖covPure φ A₃ A₁‖ ^ 2 +
      stdDevPure φ A₃ ^ 2 * ‖covPure φ A₁ A₂‖ ^ 2) ≤
    stdDevPure φ A₁ ^ 2 * stdDevPure φ A₂ ^ 2 * stdDevPure φ A₃ ^ 2 := by
  unfold stdDevPure covPure
  have h := generalized_schwarz_three_weak_eq13
    (centeredVec φ A₁) (centeredVec φ A₂) (centeredVec φ A₃)
  linarith

/-- **Eq. (35) (exact constant `1/12 = (1/3)·(1/2)^2`)** — Symmetric three-observable
Heisenberg–Robertson relation. Note: the paper prints `1/6` in Eq. (35), whereas combining
Eq. (34)'s `1/3` with `|C|² ≥ (1/4)|⟨[A,B]⟩|²` gives `1/12`. -/
theorem generalized_triple_hr_eq35_exact (φ : EuclideanSpace ℂ d) (hφ : ‖φ‖ = 1)
    (A₁ A₂ A₃ : HermitianMat d ℂ) :
    (1 / 12 : ℝ) *
      (stdDevPure φ A₁ ^ 2 *
          ‖⟪φ, applyHerm A₂ (applyHerm A₃ φ)⟫_ℂ - ⟪φ, applyHerm A₃ (applyHerm A₂ φ)⟫_ℂ‖ ^ 2 +
        stdDevPure φ A₂ ^ 2 *
          ‖⟪φ, applyHerm A₁ (applyHerm A₃ φ)⟫_ℂ - ⟪φ, applyHerm A₃ (applyHerm A₁ φ)⟫_ℂ‖ ^ 2 +
        stdDevPure φ A₃ ^ 2 *
          ‖⟪φ, applyHerm A₁ (applyHerm A₂ φ)⟫_ℂ - ⟪φ, applyHerm A₂ (applyHerm A₁ φ)⟫_ℂ‖ ^ 2) ≤
    stdDevPure φ A₁ ^ 2 * stdDevPure φ A₂ ^ 2 * stdDevPure φ A₃ ^ 2 := by
  have hsq_le : ∀ X Y : HermitianMat d ℂ,
      (1 / 4 : ℝ) * ‖⟪φ, applyHerm X (applyHerm Y φ)⟫_ℂ - ⟪φ, applyHerm Y (applyHerm X φ)⟫_ℂ‖ ^ 2 ≤
        ‖covPure φ X Y‖ ^ 2 := by
    intro X Y
    have h := half_norm_comm_le_norm_covPure φ hφ X Y
    have hnn : 0 ≤ (1 / 2 : ℝ) *
        ‖⟪φ, applyHerm X (applyHerm Y φ)⟫_ℂ - ⟪φ, applyHerm Y (applyHerm X φ)⟫_ℂ‖ := by positivity
    have hsq := sq_le_sq' (by linarith [norm_nonneg (covPure φ X Y)]) h
    linarith [show ((1 / 2 : ℝ) * ‖⟪φ, applyHerm X (applyHerm Y φ)⟫_ℂ -
      ⟪φ, applyHerm Y (applyHerm X φ)⟫_ℂ‖) ^ 2 =
      (1 / 4 : ℝ) * ‖⟪φ, applyHerm X (applyHerm Y φ)⟫_ℂ -
        ⟪φ, applyHerm Y (applyHerm X φ)⟫_ℂ‖ ^ 2 by ring]
  have h23 := hsq_le A₂ A₃
  have h13 := hsq_le A₁ A₃
  have h12 := hsq_le A₁ A₂
  have hsym : ‖covPure φ A₃ A₁‖ = ‖covPure φ A₁ A₃‖ := by
    unfold covPure; rw [← inner_conj_symm, RCLike.norm_conj]
  have h34 := generalized_triple_sr_weak_eq34 φ A₁ A₂ A₃
  rw [hsym] at h34
  nlinarith [sq_nonneg (stdDevPure φ A₁), sq_nonneg (stdDevPure φ A₂), sq_nonneg (stdDevPure φ A₃)]

/-- Linearity of `centeredVec` in a finite sum of Hermitian observables (Eq. (40)). -/
theorem centeredVec_sum_eq40 {N : ℕ} (φ : EuclideanSpace ℂ d) (A : Fin N → HermitianMat d ℂ) :
    centeredVec φ (∑ i : Fin N, A i) = ∑ i : Fin N, centeredVec φ (A i) := by
  have happly : applyHerm (∑ i : Fin N, A i) φ = ∑ i : Fin N, applyHerm (A i) φ := by
    ext k
    change ((∑ i : Fin N, A i).mat.mulVec φ.ofLp) k =
      (∑ i : Fin N, WithLp.toLp 2 ((A i).mat.mulVec φ.ofLp)).ofLp k
    rw [HermitianMat.mat_finset_sum, Matrix.sum_mulVec, Finset.sum_apply]
    simp [Finset.sum_apply]
  have hexp : expValPure φ (∑ i : Fin N, A i) = ∑ i : Fin N, expValPure φ (A i) := by
    unfold expValPure
    rw [happly, inner_sum, Complex.re_sum]
  unfold centeredVec
  rw [happly, hexp, Finset.sum_sub_distrib]
  congr 1
  rw [Complex.ofReal_sum, Finset.sum_smul]

/-- **Eq. (42)** — `N`-observable sum uncertainty relation. -/
theorem sum_stdDev_ur_eq42 {N : ℕ} (φ : EuclideanSpace ℂ d) (A : Fin N → HermitianMat d ℂ) :
    stdDevPure φ (∑ i : Fin N, A i) ≤ ∑ i : Fin N, stdDevPure φ (A i) := by
  unfold stdDevPure
  rw [centeredVec_sum_eq40]
  exact generalized_triangle_eq19 (fun i => centeredVec φ (A i))

/-- **Eq. (43)** — `N`-observable variance sum uncertainty relation. -/
theorem sum_var_ur_eq43 {N : ℕ} (hN : 0 < N) (φ : EuclideanSpace ℂ d)
    (A : Fin N → HermitianMat d ℂ) :
    (1 / (N : ℝ)) * stdDevPure φ (∑ i : Fin N, A i) ^ 2 ≤
      ∑ i : Fin N, stdDevPure φ (A i) ^ 2 := by
  unfold stdDevPure
  rw [centeredVec_sum_eq40]
  exact sum_norm_sq_ge_avg_eq20 hN (fun i => centeredVec φ (A i))

end PureStateObservables

/-! ## Section VI: Theorem 1, Quantum Pearson Coefficient, Correlation Matrices, Theorem 2 & Corollary 2 -/

section CorrelationsAndTheorems

/-- **Theorem 1 & Corollary 1 (Sec. VI)**:
In a two-dimensional complex Hilbert space `EuclideanSpace ℂ (Fin 2)`, if `φ` is a normalized state
that is not an eigenstate of either `A` or `B` (so `Δ_φ A > 0` and `Δ_φ B > 0`), then `A` and `B`
cannot be completely uncorrelated in `φ`: `covPure φ A B ≠ 0`. -/
theorem theorem1_qubit_no_uncorrelated_non_eigenstate
    (φ : EuclideanSpace ℂ (Fin 2)) (hφ : ‖φ‖ = 1) (A B : HermitianMat (Fin 2) ℂ)
    (hA : 0 < stdDevPure φ A) (hB : 0 < stdDevPure φ B) :
    covPure φ A B ≠ 0 := by
  intro hcov
  let v : Fin 3 → EuclideanSpace ℂ (Fin 2) := ![φ, centeredVec φ A, centeredVec φ B]
  have hv_ne : ∀ i : Fin 3, v i ≠ 0 := by
    intro i
    fin_cases i
    · change φ ≠ 0; exact norm_ne_zero_iff.mp (by rw [hφ]; norm_num)
    · change centeredVec φ A ≠ 0; exact norm_ne_zero_iff.mp hA.ne'
    · change centeredVec φ B ≠ 0; exact norm_ne_zero_iff.mp hB.ne'
  have hv_orth : ∀ i j : Fin 3, i ≠ j → ⟪v i, v j⟫_ℂ = 0 := by
    intro i j hij
    have h01 : ⟪φ, centeredVec φ A⟫_ℂ = 0 := inner_self_centeredVec_eq_zero φ hφ A
    have h02 : ⟪φ, centeredVec φ B⟫_ℂ = 0 := inner_self_centeredVec_eq_zero φ hφ B
    have h12 : ⟪centeredVec φ A, centeredVec φ B⟫_ℂ = 0 := hcov
    have h10 : ⟪centeredVec φ A, φ⟫_ℂ = 0 := by rw [← inner_conj_symm, h01, map_zero]
    have h20 : ⟪centeredVec φ B, φ⟫_ℂ = 0 := by rw [← inner_conj_symm, h02, map_zero]
    have h21 : ⟪centeredVec φ B, centeredVec φ A⟫_ℂ = 0 := by
      rw [← inner_conj_symm, h12, map_zero]
    fin_cases i <;> fin_cases j <;> simp_all [v]
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    have h0 : ⟪v j, ∑ i : Fin 3, g i • v i⟫_ℂ = 0 := by rw [hg, inner_zero_right]
    rw [inner_sum] at h0
    have hsingle : ∑ i : Fin 3, ⟪v j, g i • v i⟫_ℂ = g j * ⟪v j, v j⟫_ℂ := by
      rw [Finset.sum_eq_single j]
      · rw [inner_smul_right]
      · intro i _ hij
        rw [inner_smul_right, hv_orth j i hij.symm, mul_zero]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hsingle] at h0
    have hvv : ⟪v j, v j⟫_ℂ ≠ 0 := inner_self_ne_zero.mpr (hv_ne j)
    exact (mul_eq_zero.mp h0).resolve_right hvv
  have hcard : Fintype.card (Fin 3) ≤ Module.finrank ℂ (EuclideanSpace ℂ (Fin 2)) :=
    hli.fintype_card_le_finrank
  rw [Fintype.card_fin, finrank_euclideanSpace_fin] at hcard
  omega

variable {d : Type*} [Fintype d]

/-- **Eq. (52)** — Quantum Pearson correlation coefficient:
`r_φ(A, B) = |C_φ(A, B)| / (Δ_φ A · Δ_φ B)`. -/
noncomputable def pearsonCoeff (φ : EuclideanSpace ℂ d) (A B : HermitianMat d ℂ) : ℝ :=
  ‖covPure φ A B‖ / (stdDevPure φ A * stdDevPure φ B)

/-- **Eq. (53)** — Basic properties of `pearsonCoeff`: non-negativity, symmetry, and unit diagonal. -/
theorem pearsonCoeff_nonneg (φ : EuclideanSpace ℂ d) (A B : HermitianMat d ℂ) :
    0 ≤ pearsonCoeff φ A B := by
  unfold pearsonCoeff stdDevPure
  positivity

theorem pearsonCoeff_symm (φ : EuclideanSpace ℂ d) (A B : HermitianMat d ℂ) :
    pearsonCoeff φ A B = pearsonCoeff φ B A := by
  unfold pearsonCoeff covPure
  rw [← inner_conj_symm, RCLike.norm_conj, mul_comm]

theorem pearsonCoeff_self (φ : EuclideanSpace ℂ d) (A : HermitianMat d ℂ)
    (hA : 0 < stdDevPure φ A) :
    pearsonCoeff φ A A = 1 := by
  unfold pearsonCoeff covPure stdDevPure
  rw [inner_self_complex, Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), sq]
  have hne : ‖centeredVec φ A‖ * ‖centeredVec φ A‖ ≠ 0 := mul_ne_zero hA.ne' hA.ne'
  exact div_self hne

/-- **Eq. (54)** — Equivalent Pearson form of the Robertson–Schrödinger uncertainty relation:
`r_φ(A, B) ≤ 1`. -/
theorem pearsonCoeff_le_one_eq54 (φ : EuclideanSpace ℂ d) (A B : HermitianMat d ℂ) :
    pearsonCoeff φ A B ≤ 1 := by
  unfold pearsonCoeff
  by_cases h : stdDevPure φ A * stdDevPure φ B = 0
  · rw [h, div_zero]; norm_num
  · have hpos : 0 < stdDevPure φ A * stdDevPure φ B := by
      have hnn : 0 ≤ stdDevPure φ A * stdDevPure φ B := by unfold stdDevPure; positivity
      exact lt_of_le_of_ne hnn (Ne.symm h)
    exact (div_le_one hpos).mpr (robertson_schrodinger_eq23 φ A B)

/-- **Eq. (57)** — Pearson form of Buzano's uncertainty relation Eq. (30). -/
theorem pearson_buzano_eq57 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ)
    (h1 : 0 < stdDevPure φ A₁) (h2 : 0 < stdDevPure φ A₂) (h3 : 0 < stdDevPure φ A₃) :
    2 * (pearsonCoeff φ A₁ A₃ * pearsonCoeff φ A₂ A₃) ≤ 1 + pearsonCoeff φ A₁ A₂ := by
  have h30 := buzano_sr_eq30 φ A₁ A₂ A₃
  have hsym : ‖covPure φ A₃ A₂‖ = ‖covPure φ A₂ A₃‖ := by
    unfold covPure; rw [← inner_conj_symm, RCLike.norm_conj]
  rw [norm_mul, hsym] at h30
  have hden : 0 < stdDevPure φ A₁ * stdDevPure φ A₂ * stdDevPure φ A₃ ^ 2 := by positivity
  unfold pearsonCoeff
  have hdiv := div_le_div_of_nonneg_right h30 hden.le
  have hlhs : 2 * (‖covPure φ A₁ A₃‖ * ‖covPure φ A₂ A₃‖) /
      (stdDevPure φ A₁ * stdDevPure φ A₂ * stdDevPure φ A₃ ^ 2) =
      2 * (‖covPure φ A₁ A₃‖ / (stdDevPure φ A₁ * stdDevPure φ A₃) *
        (‖covPure φ A₂ A₃‖ / (stdDevPure φ A₂ * stdDevPure φ A₃))) := by
    field_simp [h1.ne', h2.ne', h3.ne']
  have hrhs : (stdDevPure φ A₁ * stdDevPure φ A₂ + ‖covPure φ A₁ A₂‖) * stdDevPure φ A₃ ^ 2 /
      (stdDevPure φ A₁ * stdDevPure φ A₂ * stdDevPure φ A₃ ^ 2) =
      1 + ‖covPure φ A₁ A₂‖ / (stdDevPure φ A₁ * stdDevPure φ A₂) := by
    field_simp [h1.ne', h2.ne', h3.ne']
  linarith

/-- **Eq. (59)** — Pearson form of the three-observable generalized Schwarz relation Eq. (33). -/
theorem pearson_triple_eq59 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ)
    (h1 : 0 < stdDevPure φ A₁) (h2 : 0 < stdDevPure φ A₂) (h3 : 0 < stdDevPure φ A₃) :
    pearsonCoeff φ A₁ A₂ ^ 2 + pearsonCoeff φ A₁ A₃ ^ 2 + pearsonCoeff φ A₂ A₃ ^ 2 ≤
      1 + 2 * pearsonCoeff φ A₁ A₂ * pearsonCoeff φ A₁ A₃ * pearsonCoeff φ A₂ A₃ := by
  have h33 := generalized_triple_sr_eq33 φ A₁ A₂ A₃
  have hsym : ‖covPure φ A₃ A₁‖ = ‖covPure φ A₁ A₃‖ := by
    unfold covPure; rw [← inner_conj_symm, RCLike.norm_conj]
  rw [norm_mul, norm_mul, hsym] at h33
  have hden : 0 < stdDevPure φ A₁ ^ 2 * stdDevPure φ A₂ ^ 2 * stdDevPure φ A₃ ^ 2 := by positivity
  unfold pearsonCoeff
  have hdiv := div_le_div_of_nonneg_right h33 hden.le
  have hlhs :
      (stdDevPure φ A₁ ^ 2 * ‖covPure φ A₂ A₃‖ ^ 2 +
          stdDevPure φ A₂ ^ 2 * ‖covPure φ A₁ A₃‖ ^ 2 +
          stdDevPure φ A₃ ^ 2 * ‖covPure φ A₁ A₂‖ ^ 2 -
          2 * (‖covPure φ A₁ A₂‖ * ‖covPure φ A₂ A₃‖ * ‖covPure φ A₁ A₃‖)) /
        (stdDevPure φ A₁ ^ 2 * stdDevPure φ A₂ ^ 2 * stdDevPure φ A₃ ^ 2) =
      (‖covPure φ A₁ A₂‖ / (stdDevPure φ A₁ * stdDevPure φ A₂)) ^ 2 +
        (‖covPure φ A₁ A₃‖ / (stdDevPure φ A₁ * stdDevPure φ A₃)) ^ 2 +
        (‖covPure φ A₂ A₃‖ / (stdDevPure φ A₂ * stdDevPure φ A₃)) ^ 2 -
        2 * (‖covPure φ A₁ A₂‖ / (stdDevPure φ A₁ * stdDevPure φ A₂)) *
          (‖covPure φ A₁ A₃‖ / (stdDevPure φ A₁ * stdDevPure φ A₃)) *
          (‖covPure φ A₂ A₃‖ / (stdDevPure φ A₂ * stdDevPure φ A₃)) := by
    field_simp [h1.ne', h2.ne', h3.ne']
    ring
  have hrhs : (stdDevPure φ A₁ ^ 2 * stdDevPure φ A₂ ^ 2 * stdDevPure φ A₃ ^ 2) /
      (stdDevPure φ A₁ ^ 2 * stdDevPure φ A₂ ^ 2 * stdDevPure φ A₃ ^ 2) = 1 :=
    div_self hden.ne'
  linarith

/-- **Eq. (60)** — 2×2 quantum Pearson correlation matrix `CM(2)`. -/
noncomputable def corrMat2 (φ : EuclideanSpace ℂ d) (A₁ A₂ : HermitianMat d ℂ) :
    Matrix (Fin 2) (Fin 2) ℝ :=
  !![1, pearsonCoeff φ A₁ A₂; pearsonCoeff φ A₁ A₂, 1]

/-- **Eq. (61)** — 3×3 quantum Pearson correlation matrix `CM(3)`. -/
noncomputable def corrMat3 (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ) :
    Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, pearsonCoeff φ A₁ A₂, pearsonCoeff φ A₁ A₃;
     pearsonCoeff φ A₁ A₂, 1, pearsonCoeff φ A₂ A₃;
     pearsonCoeff φ A₁ A₃, pearsonCoeff φ A₂ A₃, 1]

/-- **Eq. (62)** — Explicit determinant of `CM(2)` and its non-negativity. -/
theorem det_corrMat2_eq_and_nonneg (φ : EuclideanSpace ℂ d) (A₁ A₂ : HermitianMat d ℂ) :
    (corrMat2 φ A₁ A₂).det = 1 - pearsonCoeff φ A₁ A₂ ^ 2 ∧
    0 ≤ (corrMat2 φ A₁ A₂).det := by
  have hdet : (corrMat2 φ A₁ A₂).det = 1 - pearsonCoeff φ A₁ A₂ ^ 2 := by
    simp [corrMat2, Matrix.det_fin_two]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  have h0 := pearsonCoeff_nonneg φ A₁ A₂
  have h1 := pearsonCoeff_le_one_eq54 φ A₁ A₂
  nlinarith

/-- **Eq. (63)** — Explicit determinant of `CM(3)` and its non-negativity. -/
theorem det_corrMat3_eq_and_nonneg (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ)
    (h1 : 0 < stdDevPure φ A₁) (h2 : 0 < stdDevPure φ A₂) (h3 : 0 < stdDevPure φ A₃) :
    (corrMat3 φ A₁ A₂ A₃).det =
      1 + 2 * pearsonCoeff φ A₁ A₂ * pearsonCoeff φ A₁ A₃ * pearsonCoeff φ A₂ A₃ -
        pearsonCoeff φ A₁ A₂ ^ 2 - pearsonCoeff φ A₁ A₃ ^ 2 - pearsonCoeff φ A₂ A₃ ^ 2 ∧
    0 ≤ (corrMat3 φ A₁ A₂ A₃).det := by
  have hdet : (corrMat3 φ A₁ A₂ A₃).det =
      1 + 2 * pearsonCoeff φ A₁ A₂ * pearsonCoeff φ A₁ A₃ * pearsonCoeff φ A₂ A₃ -
        pearsonCoeff φ A₁ A₂ ^ 2 - pearsonCoeff φ A₁ A₃ ^ 2 - pearsonCoeff φ A₂ A₃ ^ 2 := by
    simp [corrMat3, Matrix.det_fin_three]
    ring
  refine ⟨hdet, ?_⟩
  rw [hdet]
  linarith [pearson_triple_eq59 φ A₁ A₂ A₃ h1 h2 h3]

/-- **Theorem 2 (Sec. VI, Eqs. (64)–(65))**:
If `φ` is an intelligent state for `(A₁, A₂)`, i.e., `r_φ(A₁, A₂) = 1`, then the Pearson
correlations of `A₁` with `A₃` and `A₂` with `A₃` must coincide:
`r_φ(A₁, A₃) = r_φ(A₂, A₃)`. -/
theorem theorem2_intelligent_state_equal_correlations (φ : EuclideanSpace ℂ d)
    (A₁ A₂ A₃ : HermitianMat d ℂ)
    (h1 : 0 < stdDevPure φ A₁) (h2 : 0 < stdDevPure φ A₂) (h3 : 0 < stdDevPure φ A₃)
    (hint : pearsonCoeff φ A₁ A₂ = 1) :
    pearsonCoeff φ A₁ A₃ = pearsonCoeff φ A₂ A₃ := by
  have hdet := (det_corrMat3_eq_and_nonneg φ A₁ A₂ A₃ h1 h2 h3).2
  have heq := (det_corrMat3_eq_and_nonneg φ A₁ A₂ A₃ h1 h2 h3).1
  rw [heq, hint] at hdet
  have hsq : (pearsonCoeff φ A₁ A₃ - pearsonCoeff φ A₂ A₃) ^ 2 ≤ 0 := by linarith
  have h0 : pearsonCoeff φ A₁ A₃ - pearsonCoeff φ A₂ A₃ = 0 :=
    sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _))
  linarith

/-- **Corollary 2 (Sec. VI)**:
Transitivity of intelligent states: if `r_φ(A₁, A₂) = 1` and `r_φ(A₂, A₃) = 1`, then
`r_φ(A₁, A₃) = 1`. -/
theorem corollary2_intelligent_transitivity (φ : EuclideanSpace ℂ d)
    (A₁ A₂ A₃ : HermitianMat d ℂ)
    (h1 : 0 < stdDevPure φ A₁) (h2 : 0 < stdDevPure φ A₂) (h3 : 0 < stdDevPure φ A₃)
    (h12 : pearsonCoeff φ A₁ A₂ = 1) (h23 : pearsonCoeff φ A₂ A₃ = 1) :
    pearsonCoeff φ A₁ A₃ = 1 := by
  rw [theorem2_intelligent_state_equal_correlations φ A₁ A₂ A₃ h1 h2 h3 h12, h23]

/-- **Eq. (66)** — Uncorrelated-pair correlation circle bound:
if `r_φ(A₁, A₂) = 0`, then `r_φ(A₁, A₃)² + r_φ(A₂, A₃)² ≤ 1`. -/
theorem uncorrelated_pair_correlation_circle_eq66 (φ : EuclideanSpace ℂ d)
    (A₁ A₂ A₃ : HermitianMat d ℂ)
    (h1 : 0 < stdDevPure φ A₁) (h2 : 0 < stdDevPure φ A₂) (h3 : 0 < stdDevPure φ A₃)
    (h0 : pearsonCoeff φ A₁ A₂ = 0) :
    pearsonCoeff φ A₁ A₃ ^ 2 + pearsonCoeff φ A₂ A₃ ^ 2 ≤ 1 := by
  have h59 := pearson_triple_eq59 φ A₁ A₂ A₃ h1 h2 h3
  rw [h0] at h59
  linarith

end CorrelationsAndTheorems

end QatlibQuantumInformation.Papers.GenSchwarzUR26
