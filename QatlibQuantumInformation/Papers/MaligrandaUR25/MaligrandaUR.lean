module

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import QatlibQuantumInformation.Concepts.ObservableVariance.PureStateVariance

/-!
# Strengthening the Uncertainty and Reverse Uncertainty Relation Limits via Maligranda's Inequality

Formalization of M. Y. Abd-Rabbou and Cong-Feng Qiao,
*Strengthening the Uncertainty and the Reverse Uncertainty Relation Limits*,
arXiv:2508.02036v1 (2025).

## Main results

- `maligranda_inequality`, `maligranda_norm_sq_bounds`: **Eqs. (5)–(12)** — direct proof of
  Maligranda's refinement of the triangle inequality in any real normed vector space and the
  resulting forward and reverse sum-of-squares bounds.
- `projected_maligranda_bounds`: projected version of Eqs. (5)–(12) onto any unit (or
  sub-unit) vector `u` in a complex inner product space.
- `cov_bounds_eq14`, `cov_orth_bounds_eq18`, `comm_bounds_eq21`, `comm_orth_bounds_eq23`,
  `combined_bounds_eq25`: **Eqs. (13)–(25)** — all four families of covariance-sensitive and
  commutator-sensitive forward and reverse uncertainty relations for two symmetric observables
  `A, B` on any complex Hilbert space, together with their `min`/`max` combined form.
- `kato_inequality`, `kato_norm_sq_bounds`, `multi_observable_bounds_eq35`,
  `multi_observable_orth_bounds_eq36_corrected`: **Eqs. (32)–(36)** — Kato–Saito–Tamura
  generalization of the triangle inequality to `n ≥ 1` vectors and the resulting multi-observable
  forward and reverse uncertainty relations.
- `eq36_min_typo_counterexample`: witnesses that the paper's printed formula for `U^⊥` in
  Eq. (36) (which writes `min_k {ΔA_k}` instead of `max_k {ΔA_k}`) fails already for `n = 2`
  (`0 < 5` when `ΔA₁ = 1, ΔA₂ = 2` and `F^⊥ = G^⊥ = 0`), while replacing `min` by `max` yields
  the valid bound proved in `multi_observable_orth_bounds_eq36_corrected`.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.MaligrandaUR25

open scoped BigOperators InnerProductSpace
open QatlibQuantumInformation.Concepts.ObservableVariance

/-! ## Section 1: Abstract Maligranda inequality and projected form (Eqs. 5–12) -/

/-- **Eq. (5)** (Maligranda's refinement of the triangle inequality): for nonzero vectors `x₁, x₂`
in a real normed vector space, letting `D = ‖x₁/‖x₁‖ + x₂/‖x₂‖‖`,
`min(‖x₁‖, ‖x₂‖)(2 − D) ≤ ‖x₁‖ + ‖x₂‖ − ‖x₁ + x₂‖ ≤ max(‖x₁‖, ‖x₂‖)(2 − D)`. -/
theorem maligranda_inequality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₁ x₂ : E} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    let a := ‖x₁‖
    let b := ‖x₂‖
    let D := ‖a⁻¹ • x₁ + b⁻¹ • x₂‖
    min a b * (2 - D) ≤ a + b - ‖x₁ + x₂‖ ∧
    a + b - ‖x₁ + x₂‖ ≤ max a b * (2 - D) := by
  intro a b D
  have ha : 0 < a := norm_pos_iff.mpr hx₁
  have hb : 0 < b := norm_pos_iff.mpr hx₂
  have haux : ∀ {u v : E}, u ≠ 0 → v ≠ 0 → ‖u‖ ≤ ‖v‖ →
      ‖u‖ * (2 - ‖‖u‖⁻¹ • u + ‖v‖⁻¹ • v‖) ≤ ‖u‖ + ‖v‖ - ‖u + v‖ ∧
      ‖u‖ + ‖v‖ - ‖u + v‖ ≤ ‖v‖ * (2 - ‖‖u‖⁻¹ • u + ‖v‖⁻¹ • v‖) := by
    intro u v hu hv huv
    have hu0 : 0 < ‖u‖ := norm_pos_iff.mpr hu
    have hv0 : 0 < ‖v‖ := norm_pos_iff.mpr hv
    have hnu : ‖‖u‖⁻¹ • u‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hu0), inv_mul_cancel₀ hu0.ne']
    have hnv : ‖‖v‖⁻¹ • v‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hv0), inv_mul_cancel₀ hv0.ne']
    have hid1 : u + v = ‖u‖ • (‖u‖⁻¹ • u + ‖v‖⁻¹ • v) + (‖v‖ - ‖u‖) • (‖v‖⁻¹ • v) := by
      rw [smul_add, smul_smul, mul_inv_cancel₀ hu0.ne', one_smul, smul_smul, smul_smul,
        add_assoc, ← add_smul]
      have hcoef : ‖u‖ * ‖v‖⁻¹ + (‖v‖ - ‖u‖) * ‖v‖⁻¹ = 1 := by field_simp [hv0.ne']; ring
      rw [hcoef, one_smul]
    have htri1 : ‖u + v‖ ≤ ‖u‖ * ‖‖u‖⁻¹ • u + ‖v‖⁻¹ • v‖ + (‖v‖ - ‖u‖) := by
      calc ‖u + v‖
          = ‖‖u‖ • (‖u‖⁻¹ • u + ‖v‖⁻¹ • v) + (‖v‖ - ‖u‖) • (‖v‖⁻¹ • v)‖ := by rw [hid1]
        _ ≤ ‖‖u‖ • (‖u‖⁻¹ • u + ‖v‖⁻¹ • v)‖ + ‖(‖v‖ - ‖u‖) • (‖v‖⁻¹ • v)‖ := norm_add_le _ _
        _ = ‖u‖ * ‖‖u‖⁻¹ • u + ‖v‖⁻¹ • v‖ + (‖v‖ - ‖u‖) := by
            rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_pos hu0, abs_of_nonneg (sub_nonneg.mpr huv), hnv, mul_one]
    have hid2 : ‖v‖ • (‖u‖⁻¹ • u + ‖v‖⁻¹ • v) = (u + v) + (‖v‖ - ‖u‖) • (‖u‖⁻¹ • u) := by
      rw [smul_add, smul_smul, smul_smul, mul_inv_cancel₀ hv0.ne', one_smul, smul_smul]
      have hcoef : (‖v‖ - ‖u‖) * ‖u‖⁻¹ = ‖v‖ * ‖u‖⁻¹ - 1 := by field_simp [hu0.ne']
      rw [hcoef, sub_smul, one_smul]
      abel
    have htri2 : ‖v‖ * ‖‖u‖⁻¹ • u + ‖v‖⁻¹ • v‖ ≤ ‖u + v‖ + (‖v‖ - ‖u‖) := by
      have hlhs : ‖‖v‖ • (‖u‖⁻¹ • u + ‖v‖⁻¹ • v)‖ = ‖v‖ * ‖‖u‖⁻¹ • u + ‖v‖⁻¹ • v‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hv0]
      calc ‖v‖ * ‖‖u‖⁻¹ • u + ‖v‖⁻¹ • v‖
          = ‖(u + v) + (‖v‖ - ‖u‖) • (‖u‖⁻¹ • u)‖ := by rw [← hlhs, hid2]
        _ ≤ ‖u + v‖ + ‖(‖v‖ - ‖u‖) • (‖u‖⁻¹ • u)‖ := norm_add_le _ _
        _ = ‖u + v‖ + (‖v‖ - ‖u‖) := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr huv), hnu, mul_one]
    exact ⟨by linarith, by linarith⟩
  rcases le_total a b with hab | hba
  · rw [min_eq_left hab, max_eq_right hab]
    exact haux hx₁ hx₂ hab
  · rw [min_eq_right hba, max_eq_left hba]
    have h := haux hx₂ hx₁ hba
    rw [add_comm x₂ x₁, add_comm (b⁻¹ • x₂) (a⁻¹ • x₁), add_comm b a] at h
    exact h

/-- **Eqs. (6)–(12)**: forward and reverse bounds on `‖x₁‖² + ‖x₂‖²` from Maligranda's
inequality. -/
theorem maligranda_norm_sq_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {x₁ x₂ : E} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) :
    let a := ‖x₁‖
    let b := ‖x₂‖
    let D := ‖a⁻¹ • x₁ + b⁻¹ • x₂‖
    let FR := (‖x₁ + x₂‖ + min a b * (2 - D)) ^ 2
    let FL := (‖x₁ + x₂‖ + max a b * (2 - D)) ^ 2
    (1 / 2 : ℝ) * FR ≤ a ^ 2 + b ^ 2 ∧
    a ^ 2 + b ^ 2 ≤ FL - 2 * a * b := by
  intro a b D FR FL
  obtain ⟨hlo, hhi⟩ := maligranda_inequality hx₁ hx₂
  have ha : 0 < a := norm_pos_iff.mpr hx₁
  have hb : 0 < b := norm_pos_iff.mpr hx₂
  have hD_le : D ≤ 2 := by
    have h1 : ‖a⁻¹ • x₁‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha), inv_mul_cancel₀ ha.ne']
    have h2 : ‖b⁻¹ • x₂‖ = 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), inv_mul_cancel₀ hb.ne']
    calc D ≤ ‖a⁻¹ • x₁‖ + ‖b⁻¹ • x₂‖ := norm_add_le _ _
      _ = 2 := by rw [h1, h2]; norm_num
  have hmin_nn : 0 ≤ min a b := le_min ha.le hb.le
  have hFR_base : 0 ≤ ‖x₁ + x₂‖ + min a b * (2 - D) :=
    add_nonneg (norm_nonneg _) (mul_nonneg hmin_nn (sub_nonneg.mpr hD_le))
  have hlo' : ‖x₁ + x₂‖ + min a b * (2 - D) ≤ a + b := by linarith
  have hhi' : a + b ≤ ‖x₁ + x₂‖ + max a b * (2 - D) := by linarith
  have hFR_sq : FR ≤ (a + b) ^ 2 := by
    dsimp only [FR]
    nlinarith
  have hFL_sq : (a + b) ^ 2 ≤ FL := by
    dsimp only [FL]
    nlinarith [ha, hb]
  constructor
  · have h2ab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    linarith
  · nlinarith

/-- Projected Maligranda bounds onto any vector `u` with `‖u‖ ≤ 1` in a complex inner product
space `H` (underlying Eqs. 18–19 and Eqs. 23–24). -/
theorem projected_maligranda_bounds {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {x₁ x₂ u : H} (hx₁ : x₁ ≠ 0) (hx₂ : x₂ ≠ 0) (hu : ‖u‖ ≤ 1) :
    let a := ‖x₁‖
    let b := ‖x₂‖
    let J := ‖⟪u, x₁ + x₂⟫_ℂ‖
    let K := 2 - ‖⟪u, (a⁻¹ : ℂ) • x₁ + (b⁻¹ : ℂ) • x₂⟫_ℂ‖
    (1 / 2 : ℝ) * (J + K * min a b) ^ 2 ≤ a ^ 2 + b ^ 2 ∧
    a ^ 2 + b ^ 2 ≤ (J + K * max a b) ^ 2 - 2 * a * b := by
  intro a b J K
  have ha : 0 < a := norm_pos_iff.mpr hx₁
  have hb : 0 < b := norm_pos_iff.mpr hx₂
  set z₁ : ℂ := ⟪u, x₁⟫_ℂ
  set z₂ : ℂ := ⟪u, x₂⟫_ℂ
  have hz₁ : ‖z₁‖ ≤ a := by
    calc ‖z₁‖ ≤ ‖u‖ * ‖x₁‖ := norm_inner_le_norm u x₁
      _ ≤ 1 * a := mul_le_mul_of_nonneg_right hu ha.le
      _ = a := one_mul a
  have hz₂ : ‖z₂‖ ≤ b := by
    calc ‖z₂‖ ≤ ‖u‖ * ‖x₂‖ := norm_inner_le_norm u x₂
      _ ≤ 1 * b := mul_le_mul_of_nonneg_right hu hb.le
      _ = b := one_mul b
  have hJ : J = ‖z₁ + z₂‖ := by simp [J, z₁, z₂, inner_add_right]
  have hD : ‖⟪u, (a⁻¹ : ℂ) • x₁ + (b⁻¹ : ℂ) • x₂⟫_ℂ‖ = ‖(a⁻¹ : ℂ) * z₁ + (b⁻¹ : ℂ) * z₂‖ := by
    simp [z₁, z₂, inner_add_right, inner_smul_right]
  have hD_le : ‖(a⁻¹ : ℂ) * z₁ + (b⁻¹ : ℂ) * z₂‖ ≤ 2 := by
    calc ‖(a⁻¹ : ℂ) * z₁ + (b⁻¹ : ℂ) * z₂‖
        ≤ ‖(a⁻¹ : ℂ) * z₁‖ + ‖(b⁻¹ : ℂ) * z₂‖ := norm_add_le _ _
      _ = a⁻¹ * ‖z₁‖ + b⁻¹ * ‖z₂‖ := by
          rw [norm_mul, norm_mul, norm_inv, norm_inv, Complex.norm_real, Complex.norm_real,
            Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha, abs_of_pos hb]
      _ ≤ a⁻¹ * a + b⁻¹ * b := add_le_add
          (mul_le_mul_of_nonneg_left hz₁ (inv_nonneg.mpr ha.le))
          (mul_le_mul_of_nonneg_left hz₂ (inv_nonneg.mpr hb.le))
      _ = 2 := by rw [inv_mul_cancel₀ ha.ne', inv_mul_cancel₀ hb.ne']; norm_num
  have hK_nn : 0 ≤ K := by dsimp only [K]; rw [hD]; linarith
  have hpair : ∀ {p q : ℝ} {w₁ w₂ : ℂ}, 0 < p → 0 < q → p ≤ q → ‖w₁‖ ≤ p → ‖w₂‖ ≤ q →
      ‖w₁ + w₂‖ + (2 - ‖(p⁻¹ : ℂ) * w₁ + (q⁻¹ : ℂ) * w₂‖) * p ≤ p + q ∧
      p + q ≤ ‖w₁ + w₂‖ + (2 - ‖(p⁻¹ : ℂ) * w₁ + (q⁻¹ : ℂ) * w₂‖) * q := by
    intro p q w₁ w₂ hp hq hpq hw₁ hw₂
    have hsp : p * ‖(p⁻¹ : ℂ) * w₁ + (q⁻¹ : ℂ) * w₂‖ = ‖w₁ + ((p / q : ℝ) : ℂ) * w₂‖ := by
      calc p * ‖(p⁻¹ : ℂ) * w₁ + (q⁻¹ : ℂ) * w₂‖
          = ‖(p : ℂ)‖ * ‖(p⁻¹ : ℂ) * w₁ + (q⁻¹ : ℂ) * w₂‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hp]
        _ = ‖(p : ℂ) * ((p⁻¹ : ℂ) * w₁ + (q⁻¹ : ℂ) * w₂)‖ := (norm_mul _ _).symm
        _ = ‖w₁ + ((p / q : ℝ) : ℂ) * w₂‖ := by
              congr 1
              rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
                ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ hp.ne',
                Complex.ofReal_one, one_mul, div_eq_mul_inv]
    have hsq : q * ‖(p⁻¹ : ℂ) * w₁ + (q⁻¹ : ℂ) * w₂‖ = ‖((q / p : ℝ) : ℂ) * w₁ + w₂‖ := by
      calc q * ‖(p⁻¹ : ℂ) * w₁ + (q⁻¹ : ℂ) * w₂‖
          = ‖(q : ℂ)‖ * ‖(p⁻¹ : ℂ) * w₁ + (q⁻¹ : ℂ) * w₂‖ := by
              rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hq]
        _ = ‖(q : ℂ) * ((p⁻¹ : ℂ) * w₁ + (q⁻¹ : ℂ) * w₂)‖ := (norm_mul _ _).symm
        _ = ‖((q / p : ℝ) : ℂ) * w₁ + w₂‖ := by
              congr 1
              rw [mul_add, ← mul_assoc, ← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_inv,
                ← Complex.ofReal_mul, ← Complex.ofReal_mul, mul_inv_cancel₀ hq.ne',
                Complex.ofReal_one, one_mul, div_eq_mul_inv]
    have h1 : ‖w₁ + w₂‖ - ‖w₁ + ((p / q : ℝ) : ℂ) * w₂‖ ≤ q - p := by
      have hdiff : (w₁ + w₂) - (w₁ + ((p / q : ℝ) : ℂ) * w₂) = ((1 - p / q : ℝ) : ℂ) * w₂ := by
        push_cast; ring
      have htri := norm_sub_norm_le (w₁ + w₂) (w₁ + ((p / q : ℝ) : ℂ) * w₂)
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
      have h1pq : 0 ≤ 1 - p / q := by
        have : p / q ≤ 1 := (div_le_one hq).mpr hpq
        linarith
      rw [abs_of_nonneg h1pq] at htri
      calc ‖w₁ + w₂‖ - ‖w₁ + ((p / q : ℝ) : ℂ) * w₂‖
          ≤ (1 - p / q) * ‖w₂‖ := htri
        _ ≤ (1 - p / q) * q := mul_le_mul_of_nonneg_left hw₂ h1pq
        _ = q - p := by field_simp [hq.ne']
    have h2 : ‖((q / p : ℝ) : ℂ) * w₁ + w₂‖ - ‖w₁ + w₂‖ ≤ q - p := by
      have hdiff : (((q / p : ℝ) : ℂ) * w₁ + w₂) - (w₁ + w₂) = ((q / p - 1 : ℝ) : ℂ) * w₁ := by
        push_cast; ring
      have htri := norm_sub_norm_le (((q / p : ℝ) : ℂ) * w₁ + w₂) (w₁ + w₂)
      rw [hdiff, norm_mul, Complex.norm_real, Real.norm_eq_abs] at htri
      have hqp1 : 0 ≤ q / p - 1 := by
        have : 1 ≤ q / p := (one_le_div hp).mpr hpq
        linarith
      rw [abs_of_nonneg hqp1] at htri
      calc ‖((q / p : ℝ) : ℂ) * w₁ + w₂‖ - ‖w₁ + w₂‖
          ≤ (q / p - 1) * ‖w₁‖ := htri
        _ ≤ (q / p - 1) * p := mul_le_mul_of_nonneg_left hw₁ hqp1
        _ = q - p := by field_simp [hp.ne']
    constructor <;> linarith
  have hbound : J + K * min a b ≤ a + b ∧ a + b ≤ J + K * max a b := by
    dsimp only [K]
    rw [hJ, hD]
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]
      exact hpair ha hb hab hz₁ hz₂
    · rw [min_eq_right hba, max_eq_left hba]
      have h := hpair hb ha hba hz₂ hz₁
      rw [add_comm z₂ z₁, add_comm ((b⁻¹ : ℂ) * z₂) ((a⁻¹ : ℂ) * z₁), add_comm b a] at h
      exact h
  have hlo_nn : 0 ≤ J + K * min a b :=
    add_nonneg (norm_nonneg _) (mul_nonneg hK_nn (le_min ha.le hb.le))
  constructor
  · have hsq : (J + K * min a b) ^ 2 ≤ (a + b) ^ 2 := by nlinarith [hbound.1, hlo_nn]
    have h2ab : (a + b) ^ 2 ≤ 2 * (a ^ 2 + b ^ 2) := by nlinarith [sq_nonneg (a - b)]
    linarith
  · have hsq : (a + b) ^ 2 ≤ (J + K * max a b) ^ 2 := by nlinarith [hbound.2, ha, hb]
    nlinarith

/-! ## Section 2: Four two-observable uncertainty & reverse uncertainty relations (Eqs. 13–25) -/

section TwoObservables

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Signed covariance-sensitive angular-distance factor `G_s = 2 − √(2 + 2 s Cov(A,B)/(ΔA ΔB))`
for `s ∈ {1, −1}` (Eq. 15). -/
def covAngFactor (A B : H →L[ℂ] H) (ψ : H) (s : ℝ) : ℝ :=
  2 - Real.sqrt (2 + 2 * s * qCov A B ψ / (stdDev A ψ * stdDev B ψ))

/-- **Eq. (15)** upper bound `U₁^s(A, B)` (`s = ±1`). -/
def U1 (A B : H →L[ℂ] H) (ψ : H) (s : ℝ) : ℝ :=
  (stdDev (A + (s : ℂ) • B) ψ + covAngFactor A B ψ s * max (stdDev A ψ) (stdDev B ψ)) ^ 2 -
    2 * stdDev A ψ * stdDev B ψ

/-- **Eq. (15)** lower bound `L₁^s(A, B)` (`s = ±1`). -/
def L1 (A B : H →L[ℂ] H) (ψ : H) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (stdDev (A + (s : ℂ) • B) ψ + covAngFactor A B ψ s * min (stdDev A ψ) (stdDev B ψ)) ^ 2

/-- Norm of the sum of normalized real-signed deviation vectors equals
`√(2 + 2 s Cov(A, B) / (ΔA ΔB))` for `s² = 1`. -/
theorem cov_angular_dist_eq (A B : H →L[ℂ] H) (ψ : H) {s : ℝ} (hs : s ^ 2 = 1)
    (hA : stdDev A ψ ≠ 0) (hB : stdDev B ψ ≠ 0) :
    ‖(stdDev A ψ)⁻¹ • centeredOp A ψ ψ + (stdDev B ψ)⁻¹ • ((s : ℂ) • centeredOp B ψ ψ)‖ =
      Real.sqrt (2 + 2 * s * qCov A B ψ / (stdDev A ψ * stdDev B ψ)) := by
  have ha : 0 < stdDev A ψ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA)
  have hb : 0 < stdDev B ψ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB)
  have hsabs : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  set u := (stdDev A ψ)⁻¹ • centeredOp A ψ ψ
  set v := (stdDev B ψ)⁻¹ • ((s : ℂ) • centeredOp B ψ ψ)
  have hnu : ‖u‖ = 1 := by
    simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
    exact inv_mul_cancel₀ ha.ne'
  have hnv : ‖v‖ = 1 := by
    simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), Complex.norm_real,
      hsabs, one_mul]
    exact inv_mul_cancel₀ hb.ne'
  have hsq : ‖u + v‖ ^ 2 = 2 + 2 * s * qCov A B ψ / (stdDev A ψ * stdDev B ψ) := by
    rw [norm_add_sq (𝕜 := ℂ), hnu, hnv]
    have hre : RCLike.re ⟪u, v⟫_ℂ = s * qCov A B ψ / (stdDev A ψ * stdDev B ψ) := by
      change (⟪((stdDev A ψ)⁻¹ : ℝ) • centeredOp A ψ ψ,
        ((stdDev B ψ)⁻¹ : ℝ) • ((s : ℂ) • centeredOp B ψ ψ)⟫_ℂ).re = _
      rw [← Complex.coe_smul, ← Complex.coe_smul,
        inner_smul_left, inner_smul_right, inner_smul_right]
      rw [Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_inv]
      have hfact : (stdDev A ψ : ℂ)⁻¹ * ((stdDev B ψ : ℂ)⁻¹ * ((s : ℂ) * qCorr A B ψ)) =
          (((stdDev A ψ)⁻¹ * (stdDev B ψ)⁻¹ * s : ℝ) : ℂ) * qCorr A B ψ := by
        push_cast; ring
      change ((stdDev A ψ : ℂ)⁻¹ * ((stdDev B ψ : ℂ)⁻¹ * ((s : ℂ) * qCorr A B ψ))).re = _
      rw [hfact, Complex.re_ofReal_mul]
      unfold qCov
      field_simp [ha.ne', hb.ne']
    rw [hre]
    ring
  rw [← hsq, Real.sqrt_sq (norm_nonneg _)]

/-- **Eq. (14)**: first (covariance-sensitive) family of forward and reverse uncertainty
relations for `s ∈ {1, −1}` (`s² = 1`). -/
theorem cov_bounds_eq14 (A B : H →L[ℂ] H) (ψ : H) {s : ℝ} (hs : s ^ 2 = 1)
    (hA : stdDev A ψ ≠ 0) (hB : stdDev B ψ ≠ 0) :
    L1 A B ψ s ≤ variance A ψ + variance B ψ ∧
    variance A ψ + variance B ψ ≤ U1 A B ψ s := by
  have hx₁ : centeredOp A ψ ψ ≠ 0 := by
    intro h; apply hA; simp [stdDev, h]
  have hsne : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hx₂ : (s : ℂ) • centeredOp B ψ ψ ≠ 0 := by
    intro h
    apply hB
    have h0 : centeredOp B ψ ψ = 0 := (smul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hsne)
    simp [stdDev, h0]
  have hnorm2 : ‖(s : ℂ) • centeredOp B ψ ψ‖ = stdDev B ψ := by
    have hsabs : |s| = 1 := by
      have h1 : |s| ^ 2 = 1 := by rw [sq_abs, hs]
      nlinarith [abs_nonneg s]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hsabs, one_mul]
    rfl
  have hsum : ‖centeredOp A ψ ψ + (s : ℂ) • centeredOp B ψ ψ‖ = stdDev (A + (s : ℂ) • B) ψ := by
    unfold stdDev
    rw [centeredOp_add, centeredOp_smul_real]
    rfl
  have hD := cov_angular_dist_eq A B ψ hs hA hB
  have hnorm1 : ‖centeredOp A ψ ψ‖ = stdDev A ψ := rfl
  have hm := maligranda_norm_sq_bounds hx₁ hx₂
  dsimp only at hm
  rw [hnorm1, hnorm2, hsum, hD] at hm
  simpa only [L1, U1, covAngFactor, variance, stdDev, mul_comm] using hm

/-- **Eq. (19)** orthogonal-state quantities `J_s`, `K_s`, `U₂^s`, `L₂^s`. -/
def Jcov (A B : H →L[ℂ] H) (ψ ψPerp : H) (s : ℝ) : ℝ :=
  ‖⟪ψPerp, (A + (s : ℂ) • B) ψ⟫_ℂ‖

def Kcov (A B : H →L[ℂ] H) (ψ ψPerp : H) (s : ℝ) : ℝ :=
  2 - ‖⟪ψPerp, ((stdDev A ψ)⁻¹ : ℂ) • A ψ + (((s * (stdDev B ψ)⁻¹ : ℝ) : ℂ) • B ψ)⟫_ℂ‖

def U2 (A B : H →L[ℂ] H) (ψ ψPerp : H) (s : ℝ) : ℝ :=
  (Jcov A B ψ ψPerp s + Kcov A B ψ ψPerp s * max (stdDev A ψ) (stdDev B ψ)) ^ 2 -
    2 * stdDev A ψ * stdDev B ψ

def L2 (A B : H →L[ℂ] H) (ψ ψPerp : H) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (Jcov A B ψ ψPerp s + Kcov A B ψ ψPerp s * min (stdDev A ψ) (stdDev B ψ)) ^ 2

/-- **Eq. (18)**: second (covariance-sensitive, orthogonal-state) family of forward and reverse
uncertainty relations for any unit (or sub-unit) vector `ψPerp ⊥ ψ` and `s² = 1`. -/
theorem cov_orth_bounds_eq18 (A B : H →L[ℂ] H) (ψ ψPerp : H) {s : ℝ} (hs : s ^ 2 = 1)
    (horth : ⟪ψPerp, ψ⟫_ℂ = 0) (hu : ‖ψPerp‖ ≤ 1)
    (hA : stdDev A ψ ≠ 0) (hB : stdDev B ψ ≠ 0) :
    L2 A B ψ ψPerp s ≤ variance A ψ + variance B ψ ∧
    variance A ψ + variance B ψ ≤ U2 A B ψ ψPerp s := by
  have hx₁ : centeredOp A ψ ψ ≠ 0 := by intro h; apply hA; simp [stdDev, h]
  have hsne : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hx₂ : (s : ℂ) • centeredOp B ψ ψ ≠ 0 := by
    intro h; apply hB
    have h0 : centeredOp B ψ ψ = 0 := (smul_eq_zero.mp h).resolve_left (Complex.ofReal_ne_zero.mpr hsne)
    simp [stdDev, h0]
  have hnorm2 : ‖(s : ℂ) • centeredOp B ψ ψ‖ = stdDev B ψ := by
    have hsabs : |s| = 1 := by
      have h1 : |s| ^ 2 = 1 := by rw [sq_abs, hs]
      nlinarith [abs_nonneg s]
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, hsabs, one_mul]; rfl
  have hinnerA : ⟪ψPerp, centeredOp A ψ ψ⟫_ℂ = ⟪ψPerp, A ψ⟫_ℂ := by
    change ⟪ψPerp, A ψ - (expectVal A ψ : ℂ) • ψ⟫_ℂ = ⟪ψPerp, A ψ⟫_ℂ
    rw [inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero]
  have hinnerB : ⟪ψPerp, centeredOp B ψ ψ⟫_ℂ = ⟪ψPerp, B ψ⟫_ℂ := by
    change ⟪ψPerp, B ψ - (expectVal B ψ : ℂ) • ψ⟫_ℂ = ⟪ψPerp, B ψ⟫_ℂ
    rw [inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero]
  have hJ : ‖⟪ψPerp, centeredOp A ψ ψ + (s : ℂ) • centeredOp B ψ ψ⟫_ℂ‖ = Jcov A B ψ ψPerp s := by
    unfold Jcov
    congr 1
    change ⟪ψPerp, centeredOp A ψ ψ + (s : ℂ) • centeredOp B ψ ψ⟫_ℂ =
      ⟪ψPerp, A ψ + (s : ℂ) • B ψ⟫_ℂ
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hinnerA, hinnerB]
  have hK : 2 - ‖⟪ψPerp, ((stdDev A ψ)⁻¹ : ℂ) • centeredOp A ψ ψ +
        ((stdDev B ψ)⁻¹ : ℂ) • ((s : ℂ) • centeredOp B ψ ψ)⟫_ℂ‖ = Kcov A B ψ ψPerp s := by
    unfold Kcov
    congr 2
    simp only [inner_add_right, inner_smul_right, hinnerA, hinnerB]
    push_cast
    ring
  have hnorm1 : ‖centeredOp A ψ ψ‖ = stdDev A ψ := rfl
  have hp := projected_maligranda_bounds hx₁ hx₂ hu
  dsimp only at hp
  rw [hnorm1, hnorm2, hJ, hK] at hp
  simpa only [L2, U2, variance, stdDev] using hp

/-- Commutator-sensitive angular-distance factor `ν_s = 2 − √(2 + s (i ⟨[A,B]⟩) / (ΔA ΔB))`
for `s ∈ {1, −1}` (Eq. 22). -/
def commAngFactor (A B : H →L[ℂ] H) (ψ : H) (s : ℝ) : ℝ :=
  2 - Real.sqrt (2 + s * (Complex.I * ⟪ψ, commutator A B ψ⟫_ℂ).re / (stdDev A ψ * stdDev B ψ))

/-- **Eq. (22)** upper bound `U₃^s(A, B)` (`s = ±1`). -/
def U3 (A B : H →L[ℂ] H) (ψ : H) (s : ℝ) : ℝ :=
  (‖centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ‖ +
    commAngFactor A B ψ s * max (stdDev A ψ) (stdDev B ψ)) ^ 2 -
    2 * stdDev A ψ * stdDev B ψ

/-- **Eq. (22)** lower bound `L₃^s(A, B)` (`s = ±1`). -/
def L3 (A B : H →L[ℂ] H) (ψ : H) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (‖centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ‖ +
      commAngFactor A B ψ s * min (stdDev A ψ) (stdDev B ψ)) ^ 2

/-- For symmetric operators `A, B` and a unit vector `ψ`, `2 Re ⟪δA ψ, (s i) δB ψ⟫` equals
`s * Re (i ⟨ψ, [A, B] ψ⟩)`. -/
theorem two_re_inner_comm {A B : H →L[ℂ] H}
    (hAsym : (A : H →ₗ[ℂ] H).IsSymmetric) (hBsym : (B : H →ₗ[ℂ] H).IsSymmetric)
    {ψ : H} (hψ : ‖ψ‖ = 1) (s : ℝ) :
    2 * (⟪centeredOp A ψ ψ, ((s : ℂ) * Complex.I) • centeredOp B ψ ψ⟫_ℂ).re =
      s * (Complex.I * ⟪ψ, commutator A B ψ⟫_ℂ).re := by
  have hψ2 : ⟪ψ, ψ⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; norm_num
  have hAB : qCorr A B ψ = ⟪ψ, A (B ψ)⟫_ℂ - (expectVal A ψ : ℂ) * (expectVal B ψ : ℂ) := by
    change ⟪A ψ - (expectVal A ψ : ℂ) • ψ, B ψ - (expectVal B ψ : ℂ) • ψ⟫_ℂ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, isSymmetric_inner hAsym ψ (B ψ),
      isSymmetric_inner hAsym ψ ψ, inner_self_eq_expectVal hAsym, inner_self_eq_expectVal hBsym,
      hψ2]
    simp only [Complex.conj_ofReal]
    ring
  have hBA : qCorr B A ψ = ⟪ψ, B (A ψ)⟫_ℂ - (expectVal B ψ : ℂ) * (expectVal A ψ : ℂ) := by
    change ⟪B ψ - (expectVal B ψ : ℂ) • ψ, A ψ - (expectVal A ψ : ℂ) • ψ⟫_ℂ = _
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_left,
      inner_smul_right, inner_smul_right, isSymmetric_inner hBsym ψ (A ψ),
      isSymmetric_inner hBsym ψ ψ, inner_self_eq_expectVal hAsym, inner_self_eq_expectVal hBsym,
      hψ2]
    simp only [Complex.conj_ofReal]
    ring
  have hcorr : qCorr A B ψ - qCorr B A ψ = ⟪ψ, commutator A B ψ⟫_ℂ := by
    rw [hAB, hBA]
    change (⟪ψ, A (B ψ)⟫_ℂ - (expectVal A ψ : ℂ) * (expectVal B ψ : ℂ)) -
      (⟪ψ, B (A ψ)⟫_ℂ - (expectVal B ψ : ℂ) * (expectVal A ψ : ℂ)) = ⟪ψ, A (B ψ) - B (A ψ)⟫_ℂ
    rw [inner_sub_right]
    ring
  have hconj : qCorr B A ψ = starRingEnd ℂ (qCorr A B ψ) := by
    unfold qCorr
    rw [inner_conj_symm]
  rw [inner_smul_right]
  change 2 * (((s : ℂ) * Complex.I) * qCorr A B ψ).re = s * (Complex.I * ⟪ψ, commutator A B ψ⟫_ℂ).re
  rw [← hcorr, hconj]
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re,
    Complex.I_im, Complex.sub_re, Complex.sub_im, Complex.conj_re, Complex.conj_im]
  ring

/-- **Eq. (21)**: third (commutator-sensitive) family of forward and reverse uncertainty relations
for symmetric observables `A, B`, unit vector `ψ`, and `s² = 1`. -/
theorem comm_bounds_eq21 {A B : H →L[ℂ] H}
    (hAsym : (A : H →ₗ[ℂ] H).IsSymmetric) (hBsym : (B : H →ₗ[ℂ] H).IsSymmetric)
    {ψ : H} (hψ : ‖ψ‖ = 1) {s : ℝ} (hs : s ^ 2 = 1)
    (hA : stdDev A ψ ≠ 0) (hB : stdDev B ψ ≠ 0) :
    L3 A B ψ s ≤ variance A ψ + variance B ψ ∧
    variance A ψ + variance B ψ ≤ U3 A B ψ s := by
  have ha : 0 < stdDev A ψ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hA)
  have hb : 0 < stdDev B ψ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hB)
  have hsabs : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  have hsne : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hx₁ : centeredOp A ψ ψ ≠ 0 := by intro h; apply hA; simp [stdDev, h]
  have hx₂ : ((s : ℂ) * Complex.I) • centeredOp B ψ ψ ≠ 0 := by
    intro h; apply hB
    have hcoef : (s : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hsne) Complex.I_ne_zero
    have h0 : centeredOp B ψ ψ = 0 := (smul_eq_zero.mp h).resolve_left hcoef
    simp [stdDev, h0]
  have hnorm2 : ‖((s : ℂ) * Complex.I) • centeredOp B ψ ψ‖ = stdDev B ψ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsabs, Complex.norm_I, mul_one, one_mul]
    rfl
  have hD : ‖(stdDev A ψ)⁻¹ • centeredOp A ψ ψ +
      (stdDev B ψ)⁻¹ • (((s : ℂ) * Complex.I) • centeredOp B ψ ψ)‖ =
      Real.sqrt (2 + s * (Complex.I * ⟪ψ, commutator A B ψ⟫_ℂ).re / (stdDev A ψ * stdDev B ψ)) := by
    set u := (stdDev A ψ)⁻¹ • centeredOp A ψ ψ
    set v := (stdDev B ψ)⁻¹ • (((s : ℂ) * Complex.I) • centeredOp B ψ ψ)
    have hnu : ‖u‖ = 1 := by
      simp only [u, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha)]
      exact inv_mul_cancel₀ ha.ne'
    have hnv : ‖v‖ = 1 := by
      simp only [v, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hb), hnorm2]
      exact inv_mul_cancel₀ hb.ne'
    have hsq : ‖u + v‖ ^ 2 = 2 + s * (Complex.I * ⟪ψ, commutator A B ψ⟫_ℂ).re / (stdDev A ψ * stdDev B ψ) := by
      rw [norm_add_sq (𝕜 := ℂ), hnu, hnv]
      have hre : 2 * RCLike.re ⟪u, v⟫_ℂ =
          s * (Complex.I * ⟪ψ, commutator A B ψ⟫_ℂ).re / (stdDev A ψ * stdDev B ψ) := by
        change 2 * (⟪((stdDev A ψ)⁻¹ : ℝ) • centeredOp A ψ ψ,
          ((stdDev B ψ)⁻¹ : ℝ) • (((s : ℂ) * Complex.I) • centeredOp B ψ ψ)⟫_ℂ).re = _
        rw [← Complex.coe_smul, ← Complex.coe_smul,
          inner_smul_left, inner_smul_right]
        rw [Complex.conj_ofReal, Complex.ofReal_inv, Complex.ofReal_inv]
        have hfact : (stdDev A ψ : ℂ)⁻¹ * ((stdDev B ψ : ℂ)⁻¹ *
            ⟪centeredOp A ψ ψ, ((s : ℂ) * Complex.I) • centeredOp B ψ ψ⟫_ℂ) =
            (((stdDev A ψ * stdDev B ψ)⁻¹ : ℝ) : ℂ) *
              ⟪centeredOp A ψ ψ, ((s : ℂ) * Complex.I) • centeredOp B ψ ψ⟫_ℂ := by
          push_cast; ring
        rw [hfact, Complex.re_ofReal_mul]
        have hcomm := two_re_inner_comm hAsym hBsym hψ s
        field_simp [ha.ne', hb.ne']
        linarith
      linarith
    rw [← hsq, Real.sqrt_sq (norm_nonneg _)]
  have hnorm1 : ‖centeredOp A ψ ψ‖ = stdDev A ψ := rfl
  have hm := maligranda_norm_sq_bounds hx₁ hx₂
  dsimp only at hm
  rw [hnorm1, hnorm2, hD] at hm
  simpa only [L3, U3, commAngFactor, variance, stdDev, mul_comm] using hm

/-- **Eq. (24)** orthogonal-state commutator-sensitive quantities `Λ_s`, `χ_s`, `U₄^s`, `L₄^s`. -/
def LambdaComm (A B : H →L[ℂ] H) (ψ ψPerp : H) (s : ℝ) : ℝ :=
  ‖⟪ψPerp, (A + ((s : ℂ) * Complex.I) • B) ψ⟫_ℂ‖

def chiComm (A B : H →L[ℂ] H) (ψ ψPerp : H) (s : ℝ) : ℝ :=
  2 - ‖⟪ψPerp, ((stdDev A ψ)⁻¹ : ℂ) • A ψ +
    ((((s * (stdDev B ψ)⁻¹ : ℝ) : ℂ) * Complex.I) • B ψ)⟫_ℂ‖

def U4 (A B : H →L[ℂ] H) (ψ ψPerp : H) (s : ℝ) : ℝ :=
  (LambdaComm A B ψ ψPerp s + chiComm A B ψ ψPerp s * max (stdDev A ψ) (stdDev B ψ)) ^ 2 -
    2 * stdDev A ψ * stdDev B ψ

def L4 (A B : H →L[ℂ] H) (ψ ψPerp : H) (s : ℝ) : ℝ :=
  (1 / 2 : ℝ) *
    (LambdaComm A B ψ ψPerp s + chiComm A B ψ ψPerp s * min (stdDev A ψ) (stdDev B ψ)) ^ 2

/-- **Eq. (23)**: fourth (commutator-sensitive, orthogonal-state) family of forward and reverse
uncertainty relations for any unit (or sub-unit) vector `ψPerp ⊥ ψ` and `s² = 1`. -/
theorem comm_orth_bounds_eq23 (A B : H →L[ℂ] H) (ψ ψPerp : H) {s : ℝ} (hs : s ^ 2 = 1)
    (horth : ⟪ψPerp, ψ⟫_ℂ = 0) (hu : ‖ψPerp‖ ≤ 1)
    (hA : stdDev A ψ ≠ 0) (hB : stdDev B ψ ≠ 0) :
    L4 A B ψ ψPerp s ≤ variance A ψ + variance B ψ ∧
    variance A ψ + variance B ψ ≤ U4 A B ψ ψPerp s := by
  have hsabs : |s| = 1 := by
    have h1 : |s| ^ 2 = 1 := by rw [sq_abs, hs]
    nlinarith [abs_nonneg s]
  have hsne : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have hx₁ : centeredOp A ψ ψ ≠ 0 := by intro h; apply hA; simp [stdDev, h]
  have hx₂ : ((s : ℂ) * Complex.I) • centeredOp B ψ ψ ≠ 0 := by
    intro h; apply hB
    have hcoef : (s : ℂ) * Complex.I ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr hsne) Complex.I_ne_zero
    have h0 : centeredOp B ψ ψ = 0 := (smul_eq_zero.mp h).resolve_left hcoef
    simp [stdDev, h0]
  have hnorm2 : ‖((s : ℂ) * Complex.I) • centeredOp B ψ ψ‖ = stdDev B ψ := by
    rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, hsabs, Complex.norm_I, mul_one, one_mul]
    rfl
  have hinnerA : ⟪ψPerp, centeredOp A ψ ψ⟫_ℂ = ⟪ψPerp, A ψ⟫_ℂ := by
    change ⟪ψPerp, A ψ - (expectVal A ψ : ℂ) • ψ⟫_ℂ = ⟪ψPerp, A ψ⟫_ℂ
    rw [inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero]
  have hinnerB : ⟪ψPerp, centeredOp B ψ ψ⟫_ℂ = ⟪ψPerp, B ψ⟫_ℂ := by
    change ⟪ψPerp, B ψ - (expectVal B ψ : ℂ) • ψ⟫_ℂ = ⟪ψPerp, B ψ⟫_ℂ
    rw [inner_sub_right, inner_smul_right, horth, mul_zero, sub_zero]
  have hJ : ‖⟪ψPerp, centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ⟫_ℂ‖ =
      LambdaComm A B ψ ψPerp s := by
    unfold LambdaComm
    congr 1
    change ⟪ψPerp, centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ⟫_ℂ =
      ⟪ψPerp, A ψ + ((s : ℂ) * Complex.I) • B ψ⟫_ℂ
    rw [inner_add_right, inner_add_right, inner_smul_right, inner_smul_right, hinnerA, hinnerB]
  have hK : 2 - ‖⟪ψPerp, ((stdDev A ψ)⁻¹ : ℂ) • centeredOp A ψ ψ +
      ((stdDev B ψ)⁻¹ : ℂ) • (((s : ℂ) * Complex.I) • centeredOp B ψ ψ)⟫_ℂ‖ =
      chiComm A B ψ ψPerp s := by
    unfold chiComm
    congr 2
    simp only [inner_add_right, inner_smul_right, hinnerA, hinnerB]
    push_cast
    ring
  have hnorm1 : ‖centeredOp A ψ ψ‖ = stdDev A ψ := rfl
  have hp := projected_maligranda_bounds hx₁ hx₂ hu
  dsimp only at hp
  rw [hnorm1, hnorm2, hJ, hK] at hp
  simpa only [L4, U4, variance, stdDev] using hp

/-- **Eq. (25)**: combined `min`/`max` tightening for any pair of `±` forward and reverse bounds. -/
theorem combined_bounds_eq25 {V Lp Lm Up Um : ℝ}
    (hp : Lp ≤ V ∧ V ≤ Up) (hm : Lm ≤ V ∧ V ≤ Um) :
    max Lp Lm ≤ V ∧ V ≤ min Up Um :=
  ⟨max_le hp.1 hm.1, le_min hp.2 hm.2⟩

end TwoObservables

/-! ## Section 3: Multi-observable Kato–Saito–Tamura generalization (Eqs. 32–36) -/

/-- **Eq. (32)** (Kato–Saito–Tamura refinement of the generalized triangle inequality): for
`n ≥ 1` nonzero vectors `x : Fin n → E` in a real normed vector space, with `m = min_k ‖x k‖`
and `M = max_k ‖x k‖`,
`m * (n − ‖∑ x_j/‖x_j‖‖) ≤ ∑ ‖x_j‖ − ‖∑ x_j‖ ≤ M * (n − ‖∑ x_j/‖x_j‖‖)`. -/
theorem kato_inequality {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) (x : Fin n → E) (hx : ∀ j, x j ≠ 0) :
    let m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun k => ‖x k‖)
    let M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun k => ‖x k‖)
    let G := ‖∑ j : Fin n, ‖x j‖⁻¹ • x j‖
    m * ((n : ℝ) - G) ≤ (∑ j : Fin n, ‖x j‖) - ‖∑ j : Fin n, x j‖ ∧
    (∑ j : Fin n, ‖x j‖) - ‖∑ j : Fin n, x j‖ ≤ M * ((n : ℝ) - G) := by
  intro m M G
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hm_le : ∀ j : Fin n, m ≤ ‖x j‖ := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  have hM_ge : ∀ j : Fin n, ‖x j‖ ≤ M := fun j => Finset.le_sup' (fun k => ‖x k‖) (Finset.mem_univ j)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun j _ => norm_pos_iff.mpr (hx j)
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos (hm_le ⟨0, hn⟩ |>.trans (hM_ge ⟨0, hn⟩))
  have hunit : ∀ j : Fin n, ‖‖x j‖⁻¹ • x j‖ = 1 := fun j => by
    have hj : 0 < ‖x j‖ := norm_pos_iff.mpr (hx j)
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hj), inv_mul_cancel₀ hj.ne']
  have hid1 : ∑ j : Fin n, x j =
      m • (∑ j : Fin n, ‖x j‖⁻¹ • x j) + ∑ j : Fin n, (‖x j‖ - m) • (‖x j‖⁻¹ • x j) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : 0 < ‖x j‖ := norm_pos_iff.mpr (hx j)
    rw [smul_smul, smul_smul, ← add_smul]
    have hc : m * ‖x j‖⁻¹ + (‖x j‖ - m) * ‖x j‖⁻¹ = 1 := by field_simp [hj.ne']; ring
    rw [hc, one_smul]
  have htri1 : ‖∑ j : Fin n, x j‖ ≤ m * G + ∑ j : Fin n, (‖x j‖ - m) := by
    calc ‖∑ j : Fin n, x j‖
        = ‖m • (∑ j : Fin n, ‖x j‖⁻¹ • x j) + ∑ j : Fin n, (‖x j‖ - m) • (‖x j‖⁻¹ • x j)‖ := by
            rw [hid1]
      _ ≤ ‖m • (∑ j : Fin n, ‖x j‖⁻¹ • x j)‖ + ‖∑ j : Fin n, (‖x j‖ - m) • (‖x j‖⁻¹ • x j)‖ :=
            norm_add_le _ _
      _ ≤ m * G + ∑ j : Fin n, ‖(‖x j‖ - m) • (‖x j‖⁻¹ • x j)‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hm_pos]
            exact add_le_add (le_refl _) (norm_sum_le _ _)
      _ = m * G + ∑ j : Fin n, (‖x j‖ - m) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hm_le j)), hunit j, mul_one]
  have hsum_m : ∑ j : Fin n, (‖x j‖ - m) = (∑ j : Fin n, ‖x j‖) - (n : ℝ) * m := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hid2 : M • (∑ j : Fin n, ‖x j‖⁻¹ • x j) =
      (∑ j : Fin n, x j) + ∑ j : Fin n, (M - ‖x j‖) • (‖x j‖⁻¹ • x j) := by
    rw [Finset.smul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hj : 0 < ‖x j‖ := norm_pos_iff.mpr (hx j)
    rw [smul_smul, smul_smul]
    have hc : (M - ‖x j‖) * ‖x j‖⁻¹ = M * ‖x j‖⁻¹ - 1 := by field_simp [hj.ne']
    rw [hc, sub_smul, one_smul]
    abel
  have htri2 : M * G ≤ ‖∑ j : Fin n, x j‖ + ∑ j : Fin n, (M - ‖x j‖) := by
    have hlhs : ‖M • (∑ j : Fin n, ‖x j‖⁻¹ • x j)‖ = M * G := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hM_pos]
    calc M * G
        = ‖(∑ j : Fin n, x j) + ∑ j : Fin n, (M - ‖x j‖) • (‖x j‖⁻¹ • x j)‖ := by rw [← hlhs, hid2]
      _ ≤ ‖∑ j : Fin n, x j‖ + ‖∑ j : Fin n, (M - ‖x j‖) • (‖x j‖⁻¹ • x j)‖ := norm_add_le _ _
      _ ≤ ‖∑ j : Fin n, x j‖ + ∑ j : Fin n, ‖(M - ‖x j‖) • (‖x j‖⁻¹ • x j)‖ :=
            add_le_add (le_refl _) (norm_sum_le _ _)
      _ = ‖∑ j : Fin n, x j‖ + ∑ j : Fin n, (M - ‖x j‖) := by
            congr 1
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hM_ge j)), hunit j, mul_one]
  have hsum_M : ∑ j : Fin n, (M - ‖x j‖) = (n : ℝ) * M - ∑ j : Fin n, ‖x j‖ := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  constructor <;> linarith

/-- **Eq. (33)**: multi-vector sum-of-squares forward and reverse bounds from Kato's inequality
and Cauchy–Schwarz. -/
theorem kato_norm_sq_bounds {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : ℕ} (hn : 0 < n) (x : Fin n → E) (hx : ∀ j, x j ≠ 0) :
    let m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun k => ‖x k‖)
    let M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun k => ‖x k‖)
    let Xi := (n : ℝ) - ‖∑ j : Fin n, ‖x j‖⁻¹ • x j‖
    (1 / (n : ℝ)) * (‖∑ j : Fin n, x j‖ + Xi * m) ^ 2 ≤ ∑ j : Fin n, ‖x j‖ ^ 2 ∧
    ∑ j : Fin n, ‖x j‖ ^ 2 ≤
      (‖∑ j : Fin n, x j‖ + Xi * M) ^ 2 -
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖x i‖ * ‖x j‖ := by
  intro m M Xi
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun j _ => norm_pos_iff.mpr (hx j)
  have hG_le : ‖∑ j : Fin n, ‖x j‖⁻¹ • x j‖ ≤ (n : ℝ) := by
    calc ‖∑ j : Fin n, ‖x j‖⁻¹ • x j‖
        ≤ ∑ j : Fin n, ‖‖x j‖⁻¹ • x j‖ := norm_sum_le _ _
      _ = ∑ _j : Fin n, (1 : ℝ) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          have hj : 0 < ‖x j‖ := norm_pos_iff.mpr (hx j)
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hj), inv_mul_cancel₀ hj.ne']
      _ = (n : ℝ) := by simp
  have hXi_nn : 0 ≤ Xi := sub_nonneg.mpr hG_le
  obtain ⟨hlo, hhi⟩ := kato_inequality hn x hx
  have hlo' : ‖∑ j : Fin n, x j‖ + Xi * m ≤ ∑ j : Fin n, ‖x j‖ := by dsimp only [Xi]; linarith
  have hhi' : ∑ j : Fin n, ‖x j‖ ≤ ‖∑ j : Fin n, x j‖ + Xi * M := by dsimp only [Xi]; linarith
  have hsum_nn : 0 ≤ ∑ j : Fin n, ‖x j‖ := Finset.sum_nonneg fun j _ => norm_nonneg _
  have hlo_nn : 0 ≤ ‖∑ j : Fin n, x j‖ + Xi * m :=
    add_nonneg (norm_nonneg _) (mul_nonneg hXi_nn hm_pos.le)
  have hsq_exp : (∑ j : Fin n, ‖x j‖) ^ 2 =
      (∑ j : Fin n, ‖x j‖ ^ 2) + ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, ‖x i‖ * ‖x j‖ := by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ (fun j => ‖x i‖ * ‖x j‖) (Finset.mem_univ i), sq]
  have hcs : (∑ j : Fin n, ‖x j‖) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖x j‖ ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) (fun j => ‖x j‖)
    simpa [Fintype.card_fin] using h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · have h1 : (‖∑ j : Fin n, x j‖ + Xi * m) ^ 2 ≤ (∑ j : Fin n, ‖x j‖) ^ 2 := by
      nlinarith [hlo', hlo_nn]
    have h2 : (‖∑ j : Fin n, x j‖ + Xi * m) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, ‖x j‖ ^ 2 :=
      h1.trans hcs
    rw [one_div, inv_mul_le_iff₀ hn_pos]
    exact h2
  · have h1 : (∑ j : Fin n, ‖x j‖) ^ 2 ≤ (‖∑ j : Fin n, x j‖ + Xi * M) ^ 2 := by
      nlinarith [hhi', hsum_nn]
    linarith

/-- **Eq. (35)**: multi-observable forward and reverse uncertainty relations for `n ≥ 1`
observables `A : Fin n → (H →L[ℂ] H)` with unit-modulus weights `‖a j‖ = 1` (in particular
`a j ∈ {±1, ±i}`). -/
theorem multi_observable_bounds_eq35 {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {n : ℕ} (hn : 0 < n) (A : Fin n → (H →L[ℂ] H)) (a : Fin n → ℂ) (ha : ∀ j, ‖a j‖ = 1)
    (ζ : H) (hA : ∀ j, stdDev (A j) ζ ≠ 0) :
    let x : Fin n → H := fun j => a j • centeredOp (A j) ζ ζ
    let m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun k => stdDev (A k) ζ)
    let M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun k => stdDev (A k) ζ)
    let F := ‖∑ j : Fin n, x j‖
    let G := ‖∑ j : Fin n, (stdDev (A j) ζ)⁻¹ • x j‖
    (1 / (n : ℝ)) * (F + ((n : ℝ) - G) * m) ^ 2 ≤ ∑ j : Fin n, variance (A j) ζ ∧
    ∑ j : Fin n, variance (A j) ζ ≤
      (F + ((n : ℝ) - G) * M) ^ 2 -
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, stdDev (A i) ζ * stdDev (A j) ζ := by
  intro x m M F G
  have hnorm : ∀ j : Fin n, ‖x j‖ = stdDev (A j) ζ := fun j => by
    simp [x, norm_smul, ha j, stdDev]
  have hx : ∀ j : Fin n, x j ≠ 0 := fun j h => by
    have := hnorm j
    rw [h, norm_zero] at this
    exact hA j this.symm
  have hk := kato_norm_sq_bounds hn x hx
  dsimp only at hk
  simp_rw [hnorm] at hk
  simpa only [F, G, m, M, variance, stdDev] using hk

/-- **Eq. (36) (corrected `U^⊥` using `max` instead of `min`)**: multi-observable orthogonal-state
forward and reverse uncertainty relations for any unit (or sub-unit) vector `ζPerp ⊥ ζ`. -/
theorem multi_observable_orth_bounds_eq36_corrected {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {n : ℕ} (hn : 0 < n) (A : Fin n → (H →L[ℂ] H)) (a : Fin n → ℂ)
    (ha : ∀ j, ‖a j‖ = 1) (ζ ζPerp : H) (horth : ⟪ζPerp, ζ⟫_ℂ = 0) (hu : ‖ζPerp‖ ≤ 1)
    (hA : ∀ j, stdDev (A j) ζ ≠ 0) :
    let m := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun k => stdDev (A k) ζ)
    let M := Finset.univ.sup' (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)) (fun k => stdDev (A k) ζ)
    let Fp := ‖⟪ζPerp, ∑ j : Fin n, a j • A j ζ⟫_ℂ‖
    let Gp := ‖⟪ζPerp, ∑ j : Fin n, (a j * ((stdDev (A j) ζ)⁻¹ : ℂ)) • A j ζ⟫_ℂ‖
    (1 / (n : ℝ)) * (Fp + ((n : ℝ) - Gp) * m) ^ 2 ≤ ∑ j : Fin n, variance (A j) ζ ∧
    ∑ j : Fin n, variance (A j) ζ ≤
      (Fp + ((n : ℝ) - Gp) * M) ^ 2 -
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, stdDev (A i) ζ * stdDev (A j) ζ := by
  intro m M Fp Gp
  have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hn)
  have hd_pos : ∀ j : Fin n, 0 < stdDev (A j) ζ := fun j =>
    lt_of_le_of_ne (norm_nonneg _) (Ne.symm (hA j))
  have hm_le : ∀ j : Fin n, m ≤ stdDev (A j) ζ := fun j => Finset.inf'_le _ (Finset.mem_univ j)
  have hM_ge : ∀ j : Fin n, stdDev (A j) ζ ≤ M := fun j =>
    Finset.le_sup' (fun k => stdDev (A k) ζ) (Finset.mem_univ j)
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hne).mpr fun j _ => hd_pos j
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos ((hm_le ⟨0, hn⟩).trans (hM_ge ⟨0, hn⟩))
  set z : Fin n → ℂ := fun j => ⟪ζPerp, a j • A j ζ⟫_ℂ
  have hz_le : ∀ j : Fin n, ‖z j‖ ≤ stdDev (A j) ζ := fun j => by
    have hinner : z j = ⟪ζPerp, a j • centeredOp (A j) ζ ζ⟫_ℂ := by
      change ⟪ζPerp, a j • A j ζ⟫_ℂ = ⟪ζPerp, a j • (A j ζ - (expectVal (A j) ζ : ℂ) • ζ)⟫_ℂ
      rw [inner_smul_right, inner_smul_right, inner_sub_right, inner_smul_right, horth, mul_zero,
        sub_zero]
    rw [hinner]
    calc ‖⟪ζPerp, a j • centeredOp (A j) ζ ζ⟫_ℂ‖
        ≤ ‖ζPerp‖ * ‖a j • centeredOp (A j) ζ ζ‖ := norm_inner_le_norm _ _
      _ ≤ 1 * stdDev (A j) ζ := by
          rw [norm_smul, ha j, one_mul]
          exact mul_le_mul_of_nonneg_right hu (hd_pos j).le
      _ = stdDev (A j) ζ := one_mul _
  have hFp : Fp = ‖∑ j : Fin n, z j‖ := by
    simp [Fp, z, inner_sum]
  have hGp : Gp = ‖∑ j : Fin n, ((stdDev (A j) ζ)⁻¹ : ℂ) * z j‖ := by
    unfold Gp
    congr 1
    rw [inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [z, inner_smul_right]
    ring
  have hGp_le : Gp ≤ (n : ℝ) := by
    rw [hGp]
    calc ‖∑ j : Fin n, ((stdDev (A j) ζ)⁻¹ : ℂ) * z j‖
        ≤ ∑ j : Fin n, ‖((stdDev (A j) ζ)⁻¹ : ℂ) * z j‖ := norm_sum_le _ _
      _ ≤ ∑ _j : Fin n, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ => ?_
          rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (hd_pos j)]
          calc (stdDev (A j) ζ)⁻¹ * ‖z j‖
              ≤ (stdDev (A j) ζ)⁻¹ * stdDev (A j) ζ :=
                mul_le_mul_of_nonneg_left (hz_le j) (inv_nonneg.mpr (hd_pos j).le)
            _ = 1 := inv_mul_cancel₀ (hd_pos j).ne'
      _ = (n : ℝ) := by simp
  have hsm : m * Gp = ‖∑ j : Fin n, ((m / stdDev (A j) ζ : ℝ) : ℂ) * z j‖ := by
    rw [hGp]
    calc m * ‖∑ j : Fin n, ((stdDev (A j) ζ)⁻¹ : ℂ) * z j‖
        = ‖(m : ℂ)‖ * ‖∑ j : Fin n, ((stdDev (A j) ζ)⁻¹ : ℂ) * z j‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hm_pos]
      _ = ‖(m : ℂ) * ∑ j : Fin n, ((stdDev (A j) ζ)⁻¹ : ℂ) * z j‖ := (norm_mul _ _).symm
      _ = ‖∑ j : Fin n, ((m / stdDev (A j) ζ : ℝ) : ℂ) * z j‖ := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_mul_inv]
  have hsM : M * Gp = ‖∑ j : Fin n, ((M / stdDev (A j) ζ : ℝ) : ℂ) * z j‖ := by
    rw [hGp]
    calc M * ‖∑ j : Fin n, ((stdDev (A j) ζ)⁻¹ : ℂ) * z j‖
        = ‖(M : ℂ)‖ * ‖∑ j : Fin n, ((stdDev (A j) ζ)⁻¹ : ℂ) * z j‖ := by
            rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos hM_pos]
      _ = ‖(M : ℂ) * ∑ j : Fin n, ((stdDev (A j) ζ)⁻¹ : ℂ) * z j‖ := (norm_mul _ _).symm
      _ = ‖∑ j : Fin n, ((M / stdDev (A j) ζ : ℝ) : ℂ) * z j‖ := by
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← mul_assoc, ← Complex.ofReal_inv, ← Complex.ofReal_mul, div_eq_mul_inv]
  have hlo : Fp + ((n : ℝ) - Gp) * m ≤ ∑ j : Fin n, stdDev (A j) ζ := by
    have hdiff : Fp - m * Gp ≤ (∑ j : Fin n, stdDev (A j) ζ) - (n : ℝ) * m := by
      rw [hFp, hsm]
      calc ‖∑ j : Fin n, z j‖ - ‖∑ j : Fin n, ((m / stdDev (A j) ζ : ℝ) : ℂ) * z j‖
          ≤ ‖(∑ j : Fin n, z j) - ∑ j : Fin n, ((m / stdDev (A j) ζ : ℝ) : ℂ) * z j‖ :=
            norm_sub_norm_le _ _
        _ = ‖∑ j : Fin n, ((1 - m / stdDev (A j) ζ : ℝ) : ℂ) * z j‖ := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        _ ≤ ∑ j : Fin n, ‖((1 - m / stdDev (A j) ζ : ℝ) : ℂ) * z j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, (stdDev (A j) ζ - m) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have h1mj : 0 ≤ 1 - m / stdDev (A j) ζ := by
              have : m / stdDev (A j) ζ ≤ 1 := (div_le_one (hd_pos j)).mpr (hm_le j)
              linarith
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg h1mj]
            calc (1 - m / stdDev (A j) ζ) * ‖z j‖
                ≤ (1 - m / stdDev (A j) ζ) * stdDev (A j) ζ :=
                  mul_le_mul_of_nonneg_left (hz_le j) h1mj
              _ = stdDev (A j) ζ - m := by field_simp [(hd_pos j).ne']
        _ = (∑ j : Fin n, stdDev (A j) ζ) - (n : ℝ) * m := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    linarith
  have hhi : ∑ j : Fin n, stdDev (A j) ζ ≤ Fp + ((n : ℝ) - Gp) * M := by
    have hdiff : M * Gp - Fp ≤ (n : ℝ) * M - ∑ j : Fin n, stdDev (A j) ζ := by
      rw [hFp, hsM]
      calc ‖∑ j : Fin n, ((M / stdDev (A j) ζ : ℝ) : ℂ) * z j‖ - ‖∑ j : Fin n, z j‖
          ≤ ‖(∑ j : Fin n, ((M / stdDev (A j) ζ : ℝ) : ℂ) * z j) - ∑ j : Fin n, z j‖ :=
            norm_sub_norm_le _ _
        _ = ‖∑ j : Fin n, ((M / stdDev (A j) ζ - 1 : ℝ) : ℂ) * z j‖ := by
            congr 1
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun j _ => by push_cast; ring
        _ ≤ ∑ j : Fin n, ‖((M / stdDev (A j) ζ - 1 : ℝ) : ℂ) * z j‖ := norm_sum_le _ _
        _ ≤ ∑ j : Fin n, (M - stdDev (A j) ζ) := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hMj1 : 0 ≤ M / stdDev (A j) ζ - 1 := by
              have : 1 ≤ M / stdDev (A j) ζ := (one_le_div (hd_pos j)).mpr (hM_ge j)
              linarith
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hMj1]
            calc (M / stdDev (A j) ζ - 1) * ‖z j‖
                ≤ (M / stdDev (A j) ζ - 1) * stdDev (A j) ζ :=
                  mul_le_mul_of_nonneg_left (hz_le j) hMj1
              _ = M - stdDev (A j) ζ := by field_simp [(hd_pos j).ne']
        _ = (n : ℝ) * M - ∑ j : Fin n, stdDev (A j) ζ := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
    linarith
  have hsum_nn : 0 ≤ ∑ j : Fin n, stdDev (A j) ζ := Finset.sum_nonneg fun j _ => (hd_pos j).le
  have hlo_nn : 0 ≤ Fp + ((n : ℝ) - Gp) * m :=
    add_nonneg (norm_nonneg _) (mul_nonneg (sub_nonneg.mpr hGp_le) hm_pos.le)
  have hsq_exp : (∑ j : Fin n, stdDev (A j) ζ) ^ 2 =
      (∑ j : Fin n, variance (A j) ζ) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.erase i, stdDev (A i) ζ * stdDev (A j) ζ := by
    rw [sq, Finset.sum_mul, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum,
      ← Finset.add_sum_erase Finset.univ (fun j => stdDev (A i) ζ * stdDev (A j) ζ) (Finset.mem_univ i)]
    simp [variance, stdDev, sq]
  have hcs : (∑ j : Fin n, stdDev (A j) ζ) ^ 2 ≤ (n : ℝ) * ∑ j : Fin n, variance (A j) ζ := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n)) (fun _ => (1 : ℝ)) (fun j => stdDev (A j) ζ)
    simpa [Fintype.card_fin, variance, stdDev] using h
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  constructor
  · have h1 : (Fp + ((n : ℝ) - Gp) * m) ^ 2 ≤ (∑ j : Fin n, stdDev (A j) ζ) ^ 2 := by
      nlinarith [hlo, hlo_nn]
    rw [one_div, inv_mul_le_iff₀ hn_pos]
    exact h1.trans hcs
  · have h1 : (∑ j : Fin n, stdDev (A j) ζ) ^ 2 ≤ (Fp + ((n : ℝ) - Gp) * M) ^ 2 := by
      nlinarith [hhi, hsum_nn]
    linarith

/-- **Erratum witness for Eq. (36) `U^⊥`**: the printed formula in Eq. (36) writes
`min_k {ΔA_k}` instead of `max_k {ΔA_k}` in `U^⊥`; for `n = 2` with `ΔA₁ = 1, ΔA₂ = 2` and
`F^⊥ = G^⊥ = 0` (realized when `ζ^⊥` is orthogonal to `ζ, A₁ζ, A₂ζ`), the printed `U^⊥` gives
`(0 + 2 · 1)² − 2 · 1 · 2 = 0 < 5 = 1² + 2²`. -/
theorem eq36_min_typo_counterexample :
    let d1 : ℝ := 1
    let d2 : ℝ := 2
    ((0 : ℝ) + (2 - 0) * min d1 d2) ^ 2 - (d1 * d2 + d2 * d1) < d1 ^ 2 + d2 ^ 2 := by
  norm_num

end QatlibQuantumInformation.Papers.MaligrandaUR25
