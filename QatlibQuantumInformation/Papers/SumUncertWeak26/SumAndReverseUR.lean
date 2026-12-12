module

public import QatlibQuantumInformation.Concepts.ObservableVariance.PureStateVariance

@[expose] public section

/-!
# Closer Look at Some Sum Uncertainty Relations and Related Relations: Their Weak Points

Complete formalization of Sections 2–6 and Appendices A–B (Eqs. (2)–(72), (A1)–(A5), (B1)–(B4)) of:
Krzysztof Urbanowski, *Closer look at some sum uncertainty relations and related relations:
Their weak points*, arXiv:2504.09122v3 (2026).

## Main results
* Section 3 (`norm_diff_mul_norm_add_sq_eq`, `barnett_knight_norm_ineq`,
  `urbanowski_norm_sq_sum_le_inner`, `urbanowski_norm_sq_sum_le_prod`,
  `urbanowski_norm_fourth_sum_le`, `dunkl_williams_ineq`): Hilbert-space vector norm inequalities
  Eqs. (16)–(35), including the paper's new reverse norm inequalities Eqs. (31)–(33).
* Section 4 (`sum_ur_two`, `sum_ur_finset`, `stronger_sum_ur_add`, `stronger_sum_ur_sub`,
  `reverse_ur_diff`, `mondal_bagchi_pati_reverse_ur`, `mondal_bagchi_pati_collinear_singularity`,
  `reverse_triangle_ur`, `barnett_knight_ur`, `urbanowski_reverse_ur_corr`,
  `urbanowski_reverse_ur_prod`, `urbanowski_reverse_ur_fourth`): sum, stronger sum, and reverse
  uncertainty relations Eqs. (38)–(54), including the paper's new reverse variance-sum upper bounds
  Eqs. (52)–(54) and the exact collinearity singularity witness for Eq. (46).
* Section 5 & Appendices A–B (`eigenstate_sum_ur_collapse`, `eigenstate_reverse_ur_collapse`,
  `uncorrelated_sum_ur_collapse`, `zero_im_corr_real_cov_bound`,
  `schrodinger_robertson_dominates_stronger_sum`): critical-point degeneracy analyses on
  eigenstates (Eqs. (55)–(62)) and uncorrelated states (Eqs. (63)–(66)), the Appendix A derivation
  of Eq. (68) when `Im C_φ(A, B) = 0`, and the Appendix B Schrödinger–Robertson comparison
  Eqs. (B2)–(B4).
* Section 6 (`variance_parallelogram_eq`, `variance_chain_hr`, `variance_chain_reverse_stronger`,
  `variance_chain_reverse_amgm`): variance-sum parallelogram equality Eq. (69) and two-sided chains
  Eqs. (70)–(72).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.SumUncertWeak26

open scoped BigOperators ComplexOrder InnerProductSpace
open QatlibQuantumInformation.Concepts.ObservableVariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ### Section 3: Hilbert-space vector norm inequalities (Eqs. (16)–(35)) -/

/-- Eq. (28): Product identity `‖u - v‖² ‖u + v‖² = (‖u‖² + ‖v‖²)² - 4 (Re ⟨u, v⟩)²`. -/
theorem norm_diff_mul_norm_add_sq_eq (u v : H) :
    ‖u - v‖ ^ 2 * ‖u + v‖ ^ 2 =
      (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 - 4 * ((⟪u, v⟫_ℂ).re) ^ 2 := by
  have h1 : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ)]; change ‖u‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 = _; ring
  have h2 : ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re := by
    rw [norm_add_sq (𝕜 := ℂ)]; change ‖u‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 = _; ring
  rw [h1, h2]
  ring

/-- Eq. (29) (Barnett–Knight norm inequality): `‖u - v‖ ‖u + v‖ ≤ ‖u‖² + ‖v‖²`. -/
theorem barnett_knight_norm_ineq (u v : H) :
    ‖u - v‖ * ‖u + v‖ ≤ ‖u‖ ^ 2 + ‖v‖ ^ 2 := by
  have hsq : (‖u - v‖ * ‖u + v‖) ^ 2 ≤ (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 := by
    rw [mul_pow, norm_diff_mul_norm_add_sq_eq]
    nlinarith [sq_nonneg (⟪u, v⟫_ℂ).re]
  nlinarith [norm_nonneg (u - v), norm_nonneg (u + v), norm_nonneg u, norm_nonneg v]

/-- Eq. (31) (new vector inequality): `(‖u‖² + ‖v‖²)² ≤ ‖u - v‖² ‖u + v‖² + 4 ‖⟨u, v⟩‖²`. -/
theorem urbanowski_norm_sq_sum_le_inner (u v : H) :
    (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 ≤ ‖u - v‖ ^ 2 * ‖u + v‖ ^ 2 + 4 * ‖⟪u, v⟫_ℂ‖ ^ 2 := by
  have hre : ((⟪u, v⟫_ℂ).re) ^ 2 ≤ ‖⟪u, v⟫_ℂ‖ ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (⟪u, v⟫_ℂ).im]
  linarith [norm_diff_mul_norm_add_sq_eq u v]

/-- Eq. (32) (new vector inequality): `(‖u‖² + ‖v‖²)² ≤ ‖u - v‖² ‖u + v‖² + 4 ‖u‖² ‖v‖²`. -/
theorem urbanowski_norm_sq_sum_le_prod (u v : H) :
    (‖u‖ ^ 2 + ‖v‖ ^ 2) ^ 2 ≤ ‖u - v‖ ^ 2 * ‖u + v‖ ^ 2 + 4 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  have hcs : ‖⟪u, v⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
    have h := norm_inner_le_norm (𝕜 := ℂ) u v
    nlinarith [norm_nonneg ⟪u, v⟫_ℂ, norm_nonneg u, norm_nonneg v]
  linarith [urbanowski_norm_sq_sum_le_inner u v]

/-- Eq. (33) (equivalent fourth-power form of Eq. (32)):
`‖u‖⁴ + ‖v‖⁴ ≤ ‖u - v‖² ‖u + v‖² + 2 ‖u‖² ‖v‖²`. -/
theorem urbanowski_norm_fourth_sum_le (u v : H) :
    ‖u‖ ^ 4 + ‖v‖ ^ 4 ≤ ‖u - v‖ ^ 2 * ‖u + v‖ ^ 2 + 2 * ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
  linarith [urbanowski_norm_sq_sum_le_prod u v]

/-- Eq. (35) (Dunkl–Williams inequality): for nonzero vectors `u, v ∈ H`,
`(1/2) (‖u‖ + ‖v‖) ‖‖u‖⁻¹ u - ‖v‖⁻¹ v‖ ≤ ‖u - v‖`. -/
theorem dunkl_williams_ineq {u v : H} (hu : u ≠ 0) (hv : v ≠ 0) :
    (1 / 2 : ℝ) * (‖u‖ + ‖v‖) * ‖((‖u‖ : ℂ)⁻¹) • u - ((‖v‖ : ℂ)⁻¹) • v‖ ≤ ‖u - v‖ := by
  have ha : 0 < ‖u‖ := norm_pos_iff.mpr hu
  have hb : 0 < ‖v‖ := norm_pos_iff.mpr hv
  have hunit_u : ‖((‖u‖ : ℂ)⁻¹) • u‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt ha)]
    exact inv_mul_cancel₀ (ne_of_gt ha)
  have hunit_v : ‖((‖v‖ : ℂ)⁻¹) • v‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hb)]
    exact inv_mul_cancel₀ (ne_of_gt hb)
  have hinner_unit :
      (⟪((‖u‖ : ℂ)⁻¹) • u, ((‖v‖ : ℂ)⁻¹) • v⟫_ℂ).re = (⟪u, v⟫_ℂ).re / (‖u‖ * ‖v‖) := by
    rw [inner_smul_left, inner_smul_right]
    have hconj : (starRingEnd ℂ) ((‖u‖ : ℂ)⁻¹) = (‖u‖⁻¹ : ℝ) := by simp
    have hinv : ((‖v‖ : ℂ)⁻¹) = (‖v‖⁻¹ : ℝ) := by simp
    rw [hconj, hinv, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    ring
  have hunit_sq :
      ‖((‖u‖ : ℂ)⁻¹) • u - ((‖v‖ : ℂ)⁻¹) • v‖ ^ 2 = 2 * (1 - (⟪u, v⟫_ℂ).re / (‖u‖ * ‖v‖)) := by
    rw [norm_sub_sq (𝕜 := ℂ), hunit_u, hunit_v]
    change 1 ^ 2 - 2 * (⟪((‖u‖ : ℂ)⁻¹) • u, ((‖v‖ : ℂ)⁻¹) • v⟫_ℂ).re + 1 ^ 2 = _
    rw [hinner_unit]
    ring
  have hdiff_sq : ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re := by
    rw [norm_sub_sq (𝕜 := ℂ)]; change ‖u‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re + ‖v‖ ^ 2 = _; ring
  have hcs : -(‖u‖ * ‖v‖) ≤ (⟪u, v⟫_ℂ).re := by
    have h1 : |(⟪u, v⟫_ℂ).re| ≤ ‖⟪u, v⟫_ℂ‖ := Complex.abs_re_le_norm _
    have h2 : ‖⟪u, v⟫_ℂ‖ ≤ ‖u‖ * ‖v‖ := norm_inner_le_norm u v
    linarith [neg_abs_le (⟪u, v⟫_ℂ).re]
  have hab : 0 < ‖u‖ * ‖v‖ := mul_pos ha hb
  have hsq :
      ((1 / 2 : ℝ) * (‖u‖ + ‖v‖) * ‖((‖u‖ : ℂ)⁻¹) • u - ((‖v‖ : ℂ)⁻¹) • v‖) ^ 2 ≤ ‖u - v‖ ^ 2 := by
    have hrew :
        ((1 / 2 : ℝ) * (‖u‖ + ‖v‖) * ‖((‖u‖ : ℂ)⁻¹) • u - ((‖v‖ : ℂ)⁻¹) • v‖) ^ 2 =
          (1 / 4 : ℝ) * (‖u‖ + ‖v‖) ^ 2 * ‖((‖u‖ : ℂ)⁻¹) • u - ((‖v‖ : ℂ)⁻¹) • v‖ ^ 2 := by ring
    rw [hrew, hunit_sq, hdiff_sq]
    have hmul :
        (1 / 4 : ℝ) * (‖u‖ + ‖v‖) ^ 2 * (2 * (1 - (⟪u, v⟫_ℂ).re / (‖u‖ * ‖v‖))) * (2 * (‖u‖ * ‖v‖)) ≤
          (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re) * (2 * (‖u‖ * ‖v‖)) := by
      have hLHS :
          (1 / 4 : ℝ) * (‖u‖ + ‖v‖) ^ 2 * (2 * (1 - (⟪u, v⟫_ℂ).re / (‖u‖ * ‖v‖))) * (2 * (‖u‖ * ‖v‖)) =
            (‖u‖ + ‖v‖) ^ 2 * (‖u‖ * ‖v‖ - (⟪u, v⟫_ℂ).re) := by
        field_simp [ne_of_gt hab]
        ring
      rw [hLHS]
      have hid :
          (‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re) * (2 * (‖u‖ * ‖v‖)) -
              (‖u‖ + ‖v‖) ^ 2 * (‖u‖ * ‖v‖ - (⟪u, v⟫_ℂ).re) =
            (‖u‖ - ‖v‖) ^ 2 * (‖u‖ * ‖v‖ + (⟪u, v⟫_ℂ).re) := by ring
      have hpos : 0 ≤ (‖u‖ - ‖v‖) ^ 2 * (‖u‖ * ‖v‖ + (⟪u, v⟫_ℂ).re) :=
        mul_nonneg (sq_nonneg _) (by linarith)
      linarith
    exact le_of_mul_le_mul_right hmul (by positivity)
  have hnn : 0 ≤ (1 / 2 : ℝ) * (‖u‖ + ‖v‖) * ‖((‖u‖ : ℂ)⁻¹) • u - ((‖v‖ : ℂ)⁻¹) • v‖ := by
    positivity
  nlinarith [norm_nonneg (u - v)]

/-! ### Section 4: Sum, stronger sum, and reverse uncertainty relations (Eqs. (38)–(54)) -/

/-- Eq. (38) (Pati–Sahu sum uncertainty relation): `Δ_φ A + Δ_φ B ≥ Δ_φ (A + B)`. -/
theorem sum_ur_two (A B : H →L[ℂ] H) (φ : H) :
    stdDev (A + B) φ ≤ stdDev A φ + stdDev B φ := by
  simpa [stdDev, centeredOp_add] using norm_add_le (centeredOp A φ φ) (centeredOp B φ φ)

/-- Eq. (40) (`N`-observable sum uncertainty relation): `∑ i, Δ_φ A_i ≥ Δ_φ (∑ i, A_i)`. -/
theorem sum_ur_finset {ι : Type*} (s : Finset ι) (A : ι → H →L[ℂ] H) (φ : H) :
    stdDev (∑ i ∈ s, A i) φ ≤ ∑ i ∈ s, stdDev (A i) φ := by
  have hsum : centeredOp (∑ i ∈ s, A i) φ φ = ∑ i ∈ s, centeredOp (A i) φ φ := by
    rw [centeredOp_sum]
    simp
  simpa [stdDev, hsum] using norm_sum_le s (fun i => centeredOp (A i) φ φ)

/-- Eq. (43) (Maccone–Pati stronger sum uncertainty relation):
`(Δ_φ A)² + (Δ_φ B)² ≥ (1/2) (Δ_φ (A + B))²`. -/
theorem stronger_sum_ur_add (A B : H →L[ℂ] H) (φ : H) :
    (1 / 2 : ℝ) * variance (A + B) φ ≤ variance A φ + variance B φ := by
  have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (centeredOp A φ φ) (centeredOp B φ φ)
  have hsum : centeredOp (A + B) φ φ = centeredOp A φ φ + centeredOp B φ φ := by
    rw [centeredOp_add]; rfl
  rw [variance, hsum]
  change (1 / 2 : ℝ) * ‖centeredOp A φ φ + centeredOp B φ φ‖ ^ 2 ≤
    ‖centeredOp A φ φ‖ ^ 2 + ‖centeredOp B φ φ‖ ^ 2
  nlinarith [sq_nonneg ‖centeredOp A φ φ - centeredOp B φ φ‖]

/-- Eq. (44): Difference counterpart `(Δ_φ A)² + (Δ_φ B)² ≥ (1/2) (Δ_φ (A - B))²`. -/
theorem stronger_sum_ur_sub (A B : H →L[ℂ] H) (φ : H) :
    (1 / 2 : ℝ) * variance (A - B) φ ≤ variance A φ + variance B φ := by
  have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (centeredOp A φ φ) (centeredOp B φ φ)
  have hsub : centeredOp (A - B) φ φ = centeredOp A φ φ - centeredOp B φ φ := by
    rw [centeredOp_sub]; rfl
  rw [variance, hsub]
  change (1 / 2 : ℝ) * ‖centeredOp A φ φ - centeredOp B φ φ‖ ^ 2 ≤
    ‖centeredOp A φ φ‖ ^ 2 + ‖centeredOp B φ φ‖ ^ 2
  nlinarith [sq_nonneg ‖centeredOp A φ φ + centeredOp B φ φ‖]

/-- Eq. (45): Reverse uncertainty relation `(Δ_φ A)² + (Δ_φ B)² ≤ (Δ_φ (A - B))² + 2 Δ_φ A Δ_φ B`. -/
theorem reverse_ur_diff (A B : H →L[ℂ] H) (φ : H) :
    variance A φ + variance B φ ≤ variance (A - B) φ + 2 * stdDev A φ * stdDev B φ := by
  have hsub : centeredOp (A - B) φ φ = centeredOp A φ φ - centeredOp B φ φ := by
    rw [centeredOp_sub]; rfl
  have h1 : variance (A - B) φ = variance A φ + variance B φ - 2 * qCov A B φ := by
    rw [variance, hsub, norm_sub_sq (𝕜 := ℂ)]
    change variance A φ - 2 * qCov A B φ + variance B φ = _
    ring
  have hcs : qCov A B φ ≤ stdDev A φ * stdDev B φ :=
    (Complex.re_le_norm _).trans (schrodinger_robertson_stdDev A B φ)
  linarith

/-- Eq. (48) (reverse triangle uncertainty relation): `|Δ_φ A - Δ_φ B| ≤ Δ_φ (A - B)`. -/
theorem reverse_triangle_ur (A B : H →L[ℂ] H) (φ : H) :
    |stdDev A φ - stdDev B φ| ≤ stdDev (A - B) φ := by
  have hsub : centeredOp (A - B) φ φ = centeredOp A φ φ - centeredOp B φ φ := by
    rw [centeredOp_sub]; rfl
  simpa [stdDev, hsub] using abs_norm_sub_norm_le (centeredOp A φ φ) (centeredOp B φ φ)

/-- Eq. (46) (Mondal–Bagchi–Pati reverse uncertainty relation): when `Δ_φ A > 0`, `Δ_φ B > 0`,
and `cov_φ(A, B) < Δ_φ A Δ_φ B`,
`(Δ_φ A)² + (Δ_φ B)² ≤ 2 (Δ_φ (A - B))² / (1 - cov_φ(A, B) / (Δ_φ A Δ_φ B)) - 2 Δ_φ A Δ_φ B`. -/
theorem mondal_bagchi_pati_reverse_ur {A B : H →L[ℂ] H} {φ : H}
    (hA : 0 < stdDev A φ) (hB : 0 < stdDev B φ)
    (hdenom : qCov A B φ < stdDev A φ * stdDev B φ) :
    variance A φ + variance B φ ≤
      2 * variance (A - B) φ / (1 - qCov A B φ / (stdDev A φ * stdDev B φ)) -
        2 * stdDev A φ * stdDev B φ := by
  have hu : centeredOp A φ φ ≠ 0 := by intro h; simp [stdDev, h] at hA
  have hv : centeredOp B φ φ ≠ 0 := by intro h; simp [stdDev, h] at hB
  have hdw := dunkl_williams_ineq hu hv
  have hsub : centeredOp (A - B) φ φ = centeredOp A φ φ - centeredOp B φ φ := by
    rw [centeredOp_sub]; rfl
  have hunit_u : ‖((stdDev A φ : ℂ)⁻¹) • centeredOp A φ φ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hA)]
    exact inv_mul_cancel₀ (ne_of_gt hA)
  have hunit_v : ‖((stdDev B φ : ℂ)⁻¹) • centeredOp B φ φ‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hB)]
    exact inv_mul_cancel₀ (ne_of_gt hB)
  have hinner_unit :
      (⟪((stdDev A φ : ℂ)⁻¹) • centeredOp A φ φ,
        ((stdDev B φ : ℂ)⁻¹) • centeredOp B φ φ⟫_ℂ).re =
        qCov A B φ / (stdDev A φ * stdDev B φ) := by
    rw [inner_smul_left, inner_smul_right]
    have hconj : (starRingEnd ℂ) ((stdDev A φ : ℂ)⁻¹) = ((stdDev A φ)⁻¹ : ℝ) := by simp
    have hinv : ((stdDev B φ : ℂ)⁻¹) = ((stdDev B φ)⁻¹ : ℝ) := by simp
    rw [hconj, hinv, ← mul_assoc, ← Complex.ofReal_mul, Complex.re_ofReal_mul]
    change (stdDev A φ)⁻¹ * (stdDev B φ)⁻¹ * qCov A B φ = _
    ring
  have hunit_sq :
      ‖((stdDev A φ : ℂ)⁻¹) • centeredOp A φ φ -
          ((stdDev B φ : ℂ)⁻¹) • centeredOp B φ φ‖ ^ 2 =
        2 * (1 - qCov A B φ / (stdDev A φ * stdDev B φ)) := by
    rw [norm_sub_sq (𝕜 := ℂ), hunit_u, hunit_v]
    change 1 ^ 2 - 2 * (⟪((stdDev A φ : ℂ)⁻¹) • centeredOp A φ φ,
        ((stdDev B φ : ℂ)⁻¹) • centeredOp B φ φ⟫_ℂ).re + 1 ^ 2 = _
    rw [hinner_unit]
    ring
  have hdw_sq :
      (1 / 4 : ℝ) * (stdDev A φ + stdDev B φ) ^ 2 *
          (2 * (1 - qCov A B φ / (stdDev A φ * stdDev B φ))) ≤
        variance (A - B) φ := by
    have hnn : 0 ≤ (1 / 2 : ℝ) * (‖centeredOp A φ φ‖ + ‖centeredOp B φ φ‖) *
        ‖((‖centeredOp A φ φ‖ : ℂ)⁻¹) • centeredOp A φ φ -
          ((‖centeredOp B φ φ‖ : ℂ)⁻¹) • centeredOp B φ φ‖ := by positivity
    have hsq := mul_self_le_mul_self hnn hdw
    rw [variance, hsub]
    calc (1 / 4 : ℝ) * (stdDev A φ + stdDev B φ) ^ 2 *
            (2 * (1 - qCov A B φ / (stdDev A φ * stdDev B φ)))
        = ((1 / 2 : ℝ) * (stdDev A φ + stdDev B φ) *
            ‖((stdDev A φ : ℂ)⁻¹) • centeredOp A φ φ -
              ((stdDev B φ : ℂ)⁻¹) • centeredOp B φ φ‖) ^ 2 := by
          rw [← hunit_sq]; ring
      _ ≤ ‖centeredOp A φ φ - centeredOp B φ φ‖ ^ 2 := by simpa [sq, stdDev] using hsq
  have hden_pos : 0 < 1 - qCov A B φ / (stdDev A φ * stdDev B φ) := by
    rw [sub_pos, div_lt_one (mul_pos hA hB)]
    exact hdenom
  have hkey :
      (stdDev A φ + stdDev B φ) ^ 2 ≤
        2 * variance (A - B) φ / (1 - qCov A B φ / (stdDev A φ * stdDev B φ)) := by
    rw [le_div_iff₀ hden_pos]
    linarith
  have hexp : variance A φ + variance B φ =
      (stdDev A φ + stdDev B φ) ^ 2 - 2 * stdDev A φ * stdDev B φ := by
    simp only [variance_eq_stdDev_sq]; ring
  linarith

/-- Sec. 4 collinearity singularity of Eq. (46): if `B φ = λ A φ` with `λ > 0` and `Δ_φ A > 0`,
then `Δ_φ B = λ Δ_φ A`, `C_φ(A, B) = λ (Δ_φ A)²`, and the denominator
`1 - cov_φ(A, B) / (Δ_φ A Δ_φ B)` vanishes identically (producing `0 / 0` when `λ = 1`). -/
theorem mondal_bagchi_pati_collinear_singularity {A B : H →L[ℂ] H} {φ : H} {lam : ℝ}
    (hlam : 0 < lam) (hcol : B φ = (lam : ℂ) • A φ) (hA : 0 < stdDev A φ) :
    stdDev B φ = lam * stdDev A φ ∧
      qCorr A B φ = (lam * variance A φ : ℂ) ∧
      1 - qCov A B φ / (stdDev A φ * stdDev B φ) = 0 ∧
      (lam = 1 → variance (A - B) φ = 0) := by
  have hexpB : expectVal B φ = lam * expectVal A φ := by
    unfold expectVal
    rw [hcol, inner_smul_right]
    simp
  have hcB : centeredOp B φ φ = (lam : ℂ) • centeredOp A φ φ := by
    change B φ - (expectVal B φ : ℂ) • φ = (lam : ℂ) • (A φ - (expectVal A φ : ℂ) • φ)
    rw [hcol, hexpB, Complex.ofReal_mul, smul_sub, smul_smul]
  have hsdB : stdDev B φ = lam * stdDev A φ := by
    rw [stdDev, hcB, norm_smul, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hlam)]
    rfl
  have hcorr : qCorr A B φ = (lam * variance A φ : ℂ) := by
    rw [qCorr, hcB, inner_smul_right, inner_self_eq_norm_sq_to_K]
    simp [variance, Complex.ofReal_pow]
  have hcov : qCov A B φ = lam * variance A φ := by
    change (qCorr A B φ).re = _
    rw [hcorr]
    simp
  have hden : 1 - qCov A B φ / (stdDev A φ * stdDev B φ) = 0 := by
    rw [hcov, hsdB, variance_eq_stdDev_sq]
    have hne : stdDev A φ * (lam * stdDev A φ) ≠ 0 := by positivity
    field_simp [hne]
    ring
  refine ⟨hsdB, hcorr, hden, ?_⟩
  intro h1
  have hsub : centeredOp (A - B) φ φ = 0 := by
    rw [centeredOp_sub]
    change centeredOp A φ φ - centeredOp B φ φ = 0
    rw [hcB, h1]
    simp
  simp [variance, hsub]

/-- Eq. (50): AM–GM lower bound `2 Δ_φ A Δ_φ B ≤ (Δ_φ A)² + (Δ_φ B)²`. -/
theorem am_gm_variance_sum (A B : H →L[ℂ] H) (φ : H) :
    2 * stdDev A φ * stdDev B φ ≤ variance A φ + variance B φ := by
  simp only [variance_eq_stdDev_sq]
  nlinarith [sq_nonneg (stdDev A φ - stdDev B φ)]

/-- Eq. (51) (Barnett–Knight sum uncertainty relation):
`Δ_φ (A - B) · Δ_φ (A + B) ≤ (Δ_φ A)² + (Δ_φ B)²`. -/
theorem barnett_knight_ur (A B : H →L[ℂ] H) (φ : H) :
    stdDev (A - B) φ * stdDev (A + B) φ ≤ variance A φ + variance B φ := by
  have hsub : centeredOp (A - B) φ φ = centeredOp A φ φ - centeredOp B φ φ := by
    rw [centeredOp_sub]; rfl
  have hadd : centeredOp (A + B) φ φ = centeredOp A φ φ + centeredOp B φ φ := by
    rw [centeredOp_add]; rfl
  simpa [stdDev, variance, hsub, hadd] using
    barnett_knight_norm_ineq (centeredOp A φ φ) (centeredOp B φ φ)

/-- Eq. (52) (new reverse variance-sum uncertainty relation):
`((Δ_φ A)² + (Δ_φ B)²)² ≤ (Δ_φ (A - B) · Δ_φ (A + B))² + 4 |C_φ(A, B)|²`. -/
theorem urbanowski_reverse_ur_corr (A B : H →L[ℂ] H) (φ : H) :
    (variance A φ + variance B φ) ^ 2 ≤
      (stdDev (A - B) φ * stdDev (A + B) φ) ^ 2 + 4 * ‖qCorr A B φ‖ ^ 2 := by
  have hsub : centeredOp (A - B) φ φ = centeredOp A φ φ - centeredOp B φ φ := by
    rw [centeredOp_sub]; rfl
  have hadd : centeredOp (A + B) φ φ = centeredOp A φ φ + centeredOp B φ φ := by
    rw [centeredOp_add]; rfl
  simpa [stdDev, variance, qCorr, hsub, hadd, mul_pow] using
    urbanowski_norm_sq_sum_le_inner (centeredOp A φ φ) (centeredOp B φ φ)

/-- Eq. (53) (weaker new reverse variance-sum uncertainty relation):
`((Δ_φ A)² + (Δ_φ B)²)² ≤ (Δ_φ (A - B) · Δ_φ (A + B))² + 4 (Δ_φ A · Δ_φ B)²`. -/
theorem urbanowski_reverse_ur_prod (A B : H →L[ℂ] H) (φ : H) :
    (variance A φ + variance B φ) ^ 2 ≤
      (stdDev (A - B) φ * stdDev (A + B) φ) ^ 2 + 4 * (stdDev A φ * stdDev B φ) ^ 2 := by
  have hsub : centeredOp (A - B) φ φ = centeredOp A φ φ - centeredOp B φ φ := by
    rw [centeredOp_sub]; rfl
  have hadd : centeredOp (A + B) φ φ = centeredOp A φ φ + centeredOp B φ φ := by
    rw [centeredOp_add]; rfl
  simpa [stdDev, variance, hsub, hadd, mul_pow, mul_assoc] using
    urbanowski_norm_sq_sum_le_prod (centeredOp A φ φ) (centeredOp B φ φ)

/-- Eq. (54) (fourth-power reverse uncertainty relation):
`(Δ_φ A)⁴ + (Δ_φ B)⁴ ≤ (Δ_φ (A - B) · Δ_φ (A + B))² + 2 (Δ_φ A)² (Δ_φ B)²`. -/
theorem urbanowski_reverse_ur_fourth (A B : H →L[ℂ] H) (φ : H) :
    (stdDev A φ) ^ 4 + (stdDev B φ) ^ 4 ≤
      (stdDev (A - B) φ * stdDev (A + B) φ) ^ 2 + 2 * variance A φ * variance B φ := by
  have hsub : centeredOp (A - B) φ φ = centeredOp A φ φ - centeredOp B φ φ := by
    rw [centeredOp_sub]; rfl
  have hadd : centeredOp (A + B) φ φ = centeredOp A φ φ + centeredOp B φ φ := by
    rw [centeredOp_add]; rfl
  simpa [stdDev, variance, hsub, hadd, mul_pow, mul_assoc] using
    urbanowski_norm_fourth_sum_le (centeredOp A φ φ) (centeredOp B φ φ)

/-! ### Section 5 & Appendices A–B: Critical cases and Schrödinger–Robertson comparison -/

/-- Eqs. (55)–(62): When `φ` is a unit eigenvector of `B`, `δ_φ (A ± B) φ = δ_φ A φ`,
`Δ_φ (A ± B) = Δ_φ A`, and all five sum/reverse relations Eqs. (38), (43), (45), (48), (51)
collapse to tautologies giving no positive lower bound on `Δ_φ A`. -/
theorem eigenstate_sum_and_reverse_collapse {A B : H →L[ℂ] H} {φ : H} {b : ℝ}
    (hφ : ‖φ‖ = 1) (heig : B φ = (b : ℂ) • φ) :
    stdDev (A + B) φ = stdDev A φ ∧
      stdDev (A - B) φ = stdDev A φ ∧
      variance A φ + variance B φ = variance A φ ∧
      variance (A - B) φ + 2 * stdDev A φ * stdDev B φ = variance A φ ∧
      stdDev (A - B) φ * stdDev (A + B) φ = variance A φ := by
  have hB0 : centeredOp B φ φ = 0 := eigenstate_centered_eq_zero hφ heig
  have hadd : centeredOp (A + B) φ φ = centeredOp A φ φ := by
    rw [centeredOp_add]; change centeredOp A φ φ + centeredOp B φ φ = _; rw [hB0, add_zero]
  have hsub : centeredOp (A - B) φ φ = centeredOp A φ φ := by
    rw [centeredOp_sub]; change centeredOp A φ φ - centeredOp B φ φ = _; rw [hB0, sub_zero]
  have hsd_add : stdDev (A + B) φ = stdDev A φ := by simp [stdDev, hadd]
  have hsd_sub : stdDev (A - B) φ = stdDev A φ := by simp [stdDev, hsub]
  have hsd_B : stdDev B φ = 0 := eigenstate_stdDev_eq_zero hφ heig
  have hvar_B : variance B φ = 0 := eigenstate_variance_eq_zero hφ heig
  refine ⟨hsd_add, hsd_sub, ?_, ?_, ?_⟩
  · rw [hvar_B, add_zero]
  · simp [variance_eq_stdDev_sq, hsd_sub, hsd_B]
  · rw [hsd_sub, hsd_add, variance_eq_stdDev_sq, sq]

/-- Eqs. (63)–(66): When `A` and `B` are uncorrelated in `φ` (`C_φ(A, B) = 0`), we have
`(Δ_φ (A ± B))² = (Δ_φ A)² + (Δ_φ B)²` and `⟨φ, [A, B] φ⟩ = 0`, so Eqs. (38) and (43) collapse
to `Δ_φ A · Δ_φ B ≥ 0` and `(Δ_φ A)² + (Δ_φ B)² ≥ 0` even when `Δ_φ A > 0` and `Δ_φ B > 0`. -/
theorem uncorrelated_state_collapse {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (huncorr : qCorr A B φ = 0) :
    variance (A + B) φ = variance A φ + variance B φ ∧
      variance (A - B) φ = variance A φ + variance B φ ∧
      ⟪φ, commutator A B φ⟫_ℂ = 0 := by
  have hcov : qCov A B φ = 0 := by simp [qCov, huncorr]
  have hadd : variance (A + B) φ = variance A φ + variance B φ := by
    have hsum : centeredOp (A + B) φ φ = centeredOp A φ φ + centeredOp B φ φ := by
      rw [centeredOp_add]; rfl
    rw [variance, hsum, norm_add_sq (𝕜 := ℂ)]
    change ‖centeredOp A φ φ‖ ^ 2 + 2 * qCov A B φ + ‖centeredOp B φ φ‖ ^ 2 = _
    rw [hcov]; simp [variance]
  have hsub : variance (A - B) φ = variance A φ + variance B φ := by
    have hdiff : centeredOp (A - B) φ φ = centeredOp A φ φ - centeredOp B φ φ := by
      rw [centeredOp_sub]; rfl
    rw [variance, hdiff, norm_sub_sq (𝕜 := ℂ)]
    change ‖centeredOp A φ φ‖ ^ 2 - 2 * qCov A B φ + ‖centeredOp B φ φ‖ ^ 2 = _
    rw [hcov]; simp [variance]
  have hcomm : ⟪φ, commutator A B φ⟫_ℂ = 0 := by
    rw [inner_commutator_eq_two_I_im_qCorr hA hB φ, huncorr]
    simp
  exact ⟨hadd, hsub, hcomm⟩

/-- Appendix A (Eqs. (A1)–(A5), Eq. (68)) and Appendix B (Eqs. (B2)–(B4)):
`2 |cov_φ(A, B)| ≤ 2 Δ_φ A Δ_φ B ≤ (Δ_φ A)² + (Δ_φ B)²`, showing that the Schrödinger–Robertson
relation `Δ_φ A Δ_φ B ≥ |cov_φ(A, B)|` already dominates the real-covariance bound Eq. (68)
whenever `Im C_φ(A, B) = 0`. -/
theorem schrodinger_robertson_dominates_stronger_sum (A B : H →L[ℂ] H) (φ : H) :
    |qCov A B φ| ≤ stdDev A φ * stdDev B φ ∧
      2 * |qCov A B φ| ≤ 2 * stdDev A φ * stdDev B φ ∧
      2 * stdDev A φ * stdDev B φ ≤ variance A φ + variance B φ := by
  have h1 : |qCov A B φ| ≤ stdDev A φ * stdDev B φ :=
    (Complex.abs_re_le_norm (qCorr A B φ)).trans (schrodinger_robertson_stdDev A B φ)
  exact ⟨h1, by linarith, am_gm_variance_sum A B φ⟩

/-! ### Section 6: Parallelogram equality and two-sided chains (Eqs. (69)–(72)) -/

/-- Eq. (69): Exact variance-sum parallelogram equality
`(Δ_φ A)² + (Δ_φ B)² = (1/2) ((Δ_φ (A + B))² + (Δ_φ (A - B))²)`. -/
theorem variance_parallelogram_eq (A B : H →L[ℂ] H) (φ : H) :
    variance A φ + variance B φ =
      (1 / 2 : ℝ) * (variance (A + B) φ + variance (A - B) φ) := by
  have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (centeredOp A φ φ) (centeredOp B φ φ)
  have hadd : centeredOp (A + B) φ φ = centeredOp A φ φ + centeredOp B φ φ := by
    rw [centeredOp_add]; rfl
  have hsub : centeredOp (A - B) φ φ = centeredOp A φ φ - centeredOp B φ φ := by
    rw [centeredOp_sub]; rfl
  rw [variance, variance, variance, variance, hadd, hsub]
  linarith

/-- Eq. (70): `(1/2) |⟨φ, [A, B] φ⟩| ≤ Δ_φ A Δ_φ B ≤ (1/2) ((Δ_φ A)² + (Δ_φ B)²)`. -/
theorem variance_chain_hr {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (φ : H) :
    (1 / 2 : ℝ) * ‖⟪φ, commutator A B φ⟫_ℂ‖ ≤ stdDev A φ * stdDev B φ ∧
      stdDev A φ * stdDev B φ ≤ (1 / 2 : ℝ) * (variance A φ + variance B φ) :=
  ⟨heisenberg_robertson hA hB φ, by linarith [am_gm_variance_sum A B φ]⟩

/-- Eq. (71): `(1/2) (Δ_φ (A + B))² ≤ (Δ_φ A)² + (Δ_φ B)² ≤ (Δ_φ (A - B))² + 2 Δ_φ A Δ_φ B`. -/
theorem variance_chain_reverse_stronger (A B : H →L[ℂ] H) (φ : H) :
    (1 / 2 : ℝ) * variance (A + B) φ ≤ variance A φ + variance B φ ∧
      variance A φ + variance B φ ≤ variance (A - B) φ + 2 * stdDev A φ * stdDev B φ :=
  ⟨stronger_sum_ur_add A B φ, reverse_ur_diff A B φ⟩

/-- Eq. (72): `2 Δ_φ A Δ_φ B ≤ (Δ_φ A)² + (Δ_φ B)² ≤ (Δ_φ (A - B))² + 2 Δ_φ A Δ_φ B`. -/
theorem variance_chain_reverse_amgm (A B : H →L[ℂ] H) (φ : H) :
    2 * stdDev A φ * stdDev B φ ≤ variance A φ + variance B φ ∧
      variance A φ + variance B φ ≤ variance (A - B) φ + 2 * stdDev A φ * stdDev B φ :=
  ⟨am_gm_variance_sum A B φ, reverse_ur_diff A B φ⟩

end QatlibQuantumInformation.Papers.SumUncertWeak26
