module

public import QatlibQuantumInformation.Papers.TripleCanonUR14.TripleCanonicalUR
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Hermitian

@[expose] public section

/-!
# Stronger Schrödinger-like Uncertainty Relations

This module formalizes Qiu-Cheng Song and Cong-Feng Qiao,
*Stronger Schrödinger-like Uncertainty Relations*
(Phys. Lett. A **380**, 2925–2929 (2016), arXiv:1504.01137v3):

* **Two-observable stronger Schrödinger-like uncertainty relations (Sec. II, Eqs. (9)–(21))**:
  - `eq12_to_eq14_variational_bound`: general variational inequality Eqs. (12)–(14) for arbitrary
    test state `|φ⟩` and real weights `c_A, c_B, c, τ`.
  - `eq9_eq17_stronger_schrodinger_sum`: for any complex inner-product space `H`, centered
    observable vectors `a = Ā|ψ⟩, b = B̄|ψ⟩`, and any unit vector `ψ⊥`,
    `‖a‖² + ‖b‖² ≥ 2‖⟪a, b⟫‖ + ‖⟪a - e^{-iα} b, ψ⊥⟫‖²` (note that in bra-ket notation,
    `⟪(A - e^{-iα} B)ψ, ψ⊥⟫ = ⟨ψ | A - e^{iα} B | ψ⊥⟩`), strictly dominating Maccone–Pati Eq. (3)
    and the Schrödinger sum bound Eq. (10).
  - `eq11_eq21_stronger_schrodinger_product`: multiplicative stronger Schrödinger-like uncertainty
    relation Eq. (11) / (20)–(21), strictly dominating the Schrödinger relation Eq. (2) and
    reducing to Maccone–Pati Eq. (5) when covariance vanishes.
  - Explicit finite-dimensional Hermitian matrix instantiations (`eq9_matrix_form`,
    `eq11_matrix_form`) using `2⟪Āψ, B̄ψ⟫ = ⟨[A, B]⟩ + ⟨{A, B}⟩ - 2⟨A⟩⟨B⟩` (Eq. (18)).
* **Three-observable additive uncertainty relations (Sec. III, Eqs. (22)–(34))**:
  - `eq23_eq34_three_observable_sum_ur`: exact cube-root-of-unity algebraic identity yielding
    `‖a‖² + ‖b‖² + ‖c‖² ≥ (1/3)‖a + b + c‖² + (2√3/3)|Im⟪a,b⟫ + Im⟪b,c⟫ + Im⟪c,a⟫| +
      (2/3)‖⟪a + ω^{±1} b + ω^{∓1} c, ψ⊥⟫‖²` (Eqs. (23), (34)).
  - `eq24_stronger_than_triple_canonical_ur`: instantiation on Kechrimparis–Weigert's
    `TripleCanonUR14.CanonicalStateData` yielding `Var(q) + Var(p) + Var(r) ≥ √3 ℏ + (2/3)‖...‖²`,
    strictly strengthening `TripleCanonUR14.heisenberg_triple_sum_ur`.
  - `eq26_symmetrized_three_observable_ur`: unconditional symmetric three-observable bound
    `‖a‖² + ‖b‖² + ‖c‖² ≥ (2√3/3)(|Im⟪a,b⟫| + |Im⟪b,c⟫| + |Im⟪c,a⟫|)` (Eq. (26)), combining
    both sign flips `±A, ±B, ±C` and a transposition `(A, B, C) ↦ (B, A, C)` to handle both
    `Im⟪a,b⟫ Im⟪b,c⟫ Im⟪c,a⟫ ≥ 0` and `< 0`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.StrongSchrod16

open scoped BigOperators Matrix RealInnerProductSpace
open QatlibQuantumInformation.Papers.TripleCanonUR14

/-! ## Section 1: Inner-product preliminaries, phase alignment, and Bessel projection -/

/-- Exact phase alignment: for any `z : ℂ`, there exists `α : ℝ` (`α = z.arg`) such that
`Complex.exp (-Complex.I * α) * z = ‖z‖`. -/
theorem exists_phase_align (z : ℂ) :
    ∃ α : ℝ, Complex.exp (-Complex.I * (α : ℂ)) * z = (‖z‖ : ℂ) := by
  refine ⟨z.arg, ?_⟩
  have hpolar := Complex.norm_mul_exp_arg_mul_I z
  have h1 : Complex.exp (-Complex.I * (z.arg : ℂ)) * z =
      Complex.exp (-((z.arg : ℂ) * Complex.I)) * ((‖z‖ : ℂ) * Complex.exp ((z.arg : ℂ) * Complex.I)) := by
    rw [hpolar]; congr 1; congr 1; ring
  rw [h1, mul_left_comm, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

/-- Unit-modulus property `‖Complex.exp (Complex.I * α)‖ = 1` for real `α`. -/
theorem norm_exp_I_mul_real (α : ℝ) : ‖Complex.exp (Complex.I * (α : ℂ))‖ = 1 := by
  have h : Complex.I * (α : ℂ) = (α : ℂ) * Complex.I := mul_comm _ _
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Unit-modulus property `‖Complex.exp (-Complex.I * α)‖ = 1` for real `α`. -/
theorem norm_exp_neg_I_mul_real (α : ℝ) : ‖Complex.exp (-Complex.I * (α : ℂ))‖ = 1 := by
  have h : -Complex.I * (α : ℂ) = ((-α : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

/-- Bessel/Cauchy–Schwarz lower bound: for any vector `u` and unit vector `e` (`‖e‖ = 1`) in a
complex inner-product space, `‖⟪u, e⟫_ℂ‖² ≤ ‖u‖²`. -/
theorem norm_inner_sq_le_norm_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (u e : H) (he : ‖e‖ = 1) :
    ‖inner ℂ u e‖ ^ 2 ≤ ‖u‖ ^ 2 := by
  have hcs : ‖inner ℂ u e‖ ≤ ‖u‖ * ‖e‖ := norm_inner_le_norm u e
  rw [he, mul_one] at hcs
  exact pow_le_pow_left₀ (norm_nonneg _) hcs 2

/-! ## Section 2: Two-observable stronger Schrödinger-like uncertainty relations (Eqs. (9)–(21)) -/

/-- **Variational inequality (Eqs. (12)–(14))**:
For any vectors `a, b, ψ, φ` in a complex inner-product space with `‖ψ‖ = 1`, `‖φ‖ = 1`,
`⟪ψ, a⟫ = ⟪ψ, b⟫ = 0`, and real scalars `cA, cB, c, τ`:
`cA² ‖a‖² + cB² ‖b‖² ≥ -λ c² + c · cross + cA cB · δ`
where `λ = 2 (1 - Re ⟪ψ, φ⟫)`. Optimizing `c` when `λ > 0` yields Eq. (14). -/
theorem eq12_to_eq14_variational_bound {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (a b ψ φ : H) (hψ : ‖ψ‖ = 1) (hφ : ‖φ‖ = 1)
    (ha : inner ℂ ψ a = 0) (hb : inner ℂ ψ b = 0)
    (cA cB c τ : ℝ) :
    let u : H := (cA : ℂ) • a - ((cB : ℂ) * Complex.exp (Complex.I * (τ : ℂ))) • b
    let lam : ℝ := 2 * (1 - (inner ℂ ψ φ).re)
    let cross : ℝ := 2 * (inner ℂ u φ).re
    let delta : ℝ := 2 * (Complex.exp (Complex.I * (τ : ℂ)) * inner ℂ a b).re
    cA ^ 2 * ‖a‖ ^ 2 + cB ^ 2 * ‖b‖ ^ 2 ≥
      -lam * c ^ 2 + c * cross + cA * cB * delta := by
  intro u lam cross delta
  have hnn : 0 ≤ ‖u + (c : ℂ) • (ψ - φ)‖ ^ 2 := sq_nonneg _
  have hu_sq : ‖u‖ ^ 2 = cA ^ 2 * ‖a‖ ^ 2 + cB ^ 2 * ‖b‖ ^ 2 - cA * cB * delta := by
    have h1 : ‖u‖ ^ 2 = ‖(cA : ℂ) • a‖ ^ 2 -
        2 * (inner ℂ ((cA : ℂ) • a) (((cB : ℂ) * Complex.exp (Complex.I * (τ : ℂ))) • b)).re +
        ‖((cB : ℂ) * Complex.exp (Complex.I * (τ : ℂ))) • b‖ ^ 2 := by
      dsimp only [u]
      rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex]
    have hna : ‖(cA : ℂ) • a‖ ^ 2 = cA ^ 2 * ‖a‖ ^ 2 := by
      rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hnb : ‖((cB : ℂ) * Complex.exp (Complex.I * (τ : ℂ))) • b‖ ^ 2 = cB ^ 2 * ‖b‖ ^ 2 := by
      rw [norm_smul, norm_mul, Complex.norm_real, Real.norm_eq_abs, norm_exp_I_mul_real,
        mul_one, mul_pow, sq_abs]
    have hin : (inner ℂ ((cA : ℂ) • a) (((cB : ℂ) * Complex.exp (Complex.I * (τ : ℂ))) • b)).re =
        cA * cB * (Complex.exp (Complex.I * (τ : ℂ)) * inner ℂ a b).re := by
      rw [inner_smul_left, inner_smul_right, Complex.conj_ofReal]
      have heq : (cA : ℂ) * ((cB : ℂ) * Complex.exp (Complex.I * (τ : ℂ)) * inner ℂ a b) =
          ((cA * cB : ℝ) : ℂ) * (Complex.exp (Complex.I * (τ : ℂ)) * inner ℂ a b) := by
        push_cast; ring
      rw [heq, Complex.re_ofReal_mul]
    rw [h1, hna, hnb, hin]
    dsimp only [delta]; ring
  have hdiff_sq : ‖ψ - φ‖ ^ 2 = lam := by
    rw [norm_sub_sq (𝕜 := ℂ), RCLike.re_to_complex, hψ, hφ]
    dsimp only [lam]; ring
  have huψ : inner ℂ u ψ = 0 := by
    dsimp only [u]
    rw [inner_sub_left, inner_smul_left, inner_smul_left]
    have ha' : inner ℂ a ψ = 0 := by rw [← inner_conj_symm, ha, map_zero]
    have hb' : inner ℂ b ψ = 0 := by rw [← inner_conj_symm, hb, map_zero]
    rw [ha', hb', mul_zero, mul_zero, sub_zero]
  have hexp : ‖u + (c : ℂ) • (ψ - φ)‖ ^ 2 =
      ‖u‖ ^ 2 + 2 * (inner ℂ u ((c : ℂ) • (ψ - φ))).re + ‖(c : ℂ) • (ψ - φ)‖ ^ 2 := by
    simpa [RCLike.re_to_complex] using norm_add_sq (𝕜 := ℂ) u ((c : ℂ) • (ψ - φ))
  have hnc : ‖(c : ℂ) • (ψ - φ)‖ ^ 2 = c ^ 2 * lam := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs, hdiff_sq]
  have hcross_eq : 2 * (inner ℂ u ((c : ℂ) • (ψ - φ))).re = -c * cross := by
    rw [inner_smul_right, inner_sub_right, huψ, zero_sub, mul_neg, Complex.neg_re,
      Complex.re_ofReal_mul]
    dsimp only [cross]; ring
  rw [hexp, hu_sq, hnc, hcross_eq] at hnn
  linarith

/-- **First Stronger Schrödinger-like Uncertainty Relation (Eqs. (9), (10), (17))**:
For any centered observable vectors `a, b` in a complex inner-product space `H` and any unit vector
`ψ⊥ : H` (`‖ψ⊥‖ = 1`), there exists `α : ℝ` (`α = (inner ℂ a b).arg`) such that:
1. `‖a‖² + ‖b‖² ≥ 2 * ‖⟪a, b⟫_ℂ‖ + ‖⟪a - e^{-iα} • b, ψ⊥⟫_ℂ‖²` (Eq. (17) / Eq. (9));
2. `‖a‖² + ‖b‖² ≥ 2 * ‖⟪a, b⟫_ℂ‖` (Eq. (10));
3. `2 * ‖⟪a, b⟫_ℂ‖ ≥ 2 * |(⟪a, b⟫_ℂ).im|` (dominating Maccone–Pati Eq. (3) and Heisenberg–Robertson). -/
theorem eq9_eq17_stronger_schrodinger_sum {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b ψ_perp : H) (hperp : ‖ψ_perp‖ = 1) :
    ∃ α : ℝ,
      Complex.exp (-Complex.I * (α : ℂ)) * inner ℂ a b = (‖inner ℂ a b‖ : ℂ) ∧
      2 * ‖inner ℂ a b‖ + ‖inner ℂ (a - Complex.exp (-Complex.I * (α : ℂ)) • b) ψ_perp‖ ^ 2 ≤
        ‖a‖ ^ 2 + ‖b‖ ^ 2 ∧
      2 * ‖inner ℂ a b‖ ≤ ‖a‖ ^ 2 + ‖b‖ ^ 2 ∧
      2 * |(inner ℂ a b).im| ≤ 2 * ‖inner ℂ a b‖ := by
  obtain ⟨α, hα⟩ := exists_phase_align (inner ℂ a b)
  have hnorm_id : ‖a - Complex.exp (-Complex.I * (α : ℂ)) • b‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 - 2 * ‖inner ℂ a b‖ := by
    have h1 := norm_sub_sq (𝕜 := ℂ) a (Complex.exp (-Complex.I * (α : ℂ)) • b)
    have hnb : ‖Complex.exp (-Complex.I * (α : ℂ)) • b‖ ^ 2 = ‖b‖ ^ 2 := by
      rw [norm_smul, norm_exp_neg_I_mul_real, one_mul]
    have hin : (inner ℂ a (Complex.exp (-Complex.I * (α : ℂ)) • b)).re = ‖inner ℂ a b‖ := by
      rw [inner_smul_right, hα, Complex.ofReal_re]
    rw [h1, RCLike.re_to_complex, hnb, hin]
    ring
  have hbessel : ‖inner ℂ (a - Complex.exp (-Complex.I * (α : ℂ)) • b) ψ_perp‖ ^ 2 ≤
      ‖a - Complex.exp (-Complex.I * (α : ℂ)) • b‖ ^ 2 :=
    norm_inner_sq_le_norm_sq _ ψ_perp hperp
  refine ⟨α, hα, ?_, ?_, ?_⟩
  · linarith
  · linarith [sq_nonneg ‖inner ℂ (a - Complex.exp (-Complex.I * (α : ℂ)) • b) ψ_perp‖]
  · linarith [Complex.abs_im_le_norm (inner ℂ a b)]

/-- **Second Stronger Schrödinger-like Uncertainty Relation — Product Form (Eqs. (11), (20)–(21))**:
For any nonzero centered observable vectors `a, b` (`‖a‖ > 0`, `‖b‖ > 0`) and any unit vector
`ψ⊥` (`‖ψ⊥‖ = 1`), with `α = (inner ℂ a b).arg` and
`p := (1 / 2) * ‖⟪(1/‖a‖) • a - (e^{-iα} / ‖b‖) • b, ψ⊥⟫_ℂ‖²`:
1. `‖a‖ * ‖b‖ ≥ ‖a‖ * ‖b‖ * p + ‖⟪a, b⟫_ℂ‖` (Eq. (20));
2. Whenever `p < 1`, `‖a‖ * ‖b‖ ≥ ‖⟪a, b⟫_ℂ‖ / (1 - p)` (Eq. (21)) and
   `‖a‖² * ‖b‖² ≥ ‖⟪a, b⟫_ℂ‖² / (1 - p)² ≥ ‖⟪a, b⟫_ℂ‖²` (Eq. (11), strictly strengthening
   the Schrödinger uncertainty relation Eq. (2)). -/
theorem eq11_eq21_stronger_schrodinger_product {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b ψ_perp : H) (ha : 0 < ‖a‖) (hb : 0 < ‖b‖)
    (hperp : ‖ψ_perp‖ = 1) :
    ∃ α : ℝ,
      Complex.exp (-Complex.I * (α : ℂ)) * inner ℂ a b = (‖inner ℂ a b‖ : ℂ) ∧
      let p : ℝ := (1 / 2) *
        ‖inner ℂ (((‖a‖⁻¹ : ℝ) : ℂ) • a -
          (Complex.exp (-Complex.I * (α : ℂ)) * ((‖b‖⁻¹ : ℝ) : ℂ)) • b) ψ_perp‖ ^ 2
      0 ≤ p ∧
      ‖a‖ * ‖b‖ * p + ‖inner ℂ a b‖ ≤ ‖a‖ * ‖b‖ ∧
      (p < 1 →
        ‖inner ℂ a b‖ / (1 - p) ≤ ‖a‖ * ‖b‖ ∧
        ‖inner ℂ a b‖ ^ 2 ≤ ‖inner ℂ a b‖ ^ 2 / (1 - p) ^ 2 ∧
        ‖inner ℂ a b‖ ^ 2 / (1 - p) ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2) := by
  let a' : H := ((‖a‖⁻¹ : ℝ) : ℂ) • a
  let b' : H := ((‖b‖⁻¹ : ℝ) : ℂ) • b
  have ha'_norm : ‖a'‖ = 1 := by
    simp only [a', norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr ha.le)]
    exact inv_mul_cancel₀ ha.ne'
  have hb'_norm : ‖b'‖ = 1 := by
    simp only [b', norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr hb.le)]
    exact inv_mul_cancel₀ hb.ne'
  have hin_scale : inner ℂ a' b' = (((‖a‖ * ‖b‖)⁻¹ : ℝ) : ℂ) * inner ℂ a b := by
    simp only [a', b', inner_smul_left, inner_smul_right, Complex.conj_ofReal]
    push_cast; ring
  have hnorm_in : ‖inner ℂ a' b'‖ = ‖inner ℂ a b‖ / (‖a‖ * ‖b‖) := by
    rw [hin_scale, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_nonneg.mpr (mul_pos ha hb).le), div_eq_inv_mul]
  obtain ⟨α, hα⟩ := exists_phase_align (inner ℂ a b)
  have hα' : Complex.exp (-Complex.I * (α : ℂ)) * inner ℂ a' b' = (‖inner ℂ a' b'‖ : ℂ) := by
    rw [hnorm_in, hin_scale, mul_left_comm, hα, div_eq_inv_mul]
    push_cast; ring
  have hnorm_id : ‖a' - Complex.exp (-Complex.I * (α : ℂ)) • b'‖ ^ 2 =
      2 - 2 * ‖inner ℂ a' b'‖ := by
    have h1 := norm_sub_sq (𝕜 := ℂ) a' (Complex.exp (-Complex.I * (α : ℂ)) • b')
    have hnb : ‖Complex.exp (-Complex.I * (α : ℂ)) • b'‖ ^ 2 = 1 := by
      rw [norm_smul, norm_exp_neg_I_mul_real, one_mul, hb'_norm, one_pow]
    have hin : (inner ℂ a' (Complex.exp (-Complex.I * (α : ℂ)) • b')).re = ‖inner ℂ a' b'‖ := by
      rw [inner_smul_right, hα', Complex.ofReal_re]
    rw [h1, RCLike.re_to_complex, ha'_norm, hnb, hin]
    ring
  have hvec_eq : a' - Complex.exp (-Complex.I * (α : ℂ)) • b' =
      ((‖a‖⁻¹ : ℝ) : ℂ) • a - (Complex.exp (-Complex.I * (α : ℂ)) * ((‖b‖⁻¹ : ℝ) : ℂ)) • b := by
    simp only [a', b', smul_smul]
  have hbessel : ‖inner ℂ (a' - Complex.exp (-Complex.I * (α : ℂ)) • b') ψ_perp‖ ^ 2 ≤
      2 - 2 * ‖inner ℂ a' b'‖ := by
    rw [← hnorm_id]
    exact norm_inner_sq_le_norm_sq _ ψ_perp hperp
  refine ⟨α, hα, ?_⟩
  intro p
  have hp_nn : 0 ≤ p := by positivity
  have hab_pos : 0 < ‖a‖ * ‖b‖ := mul_pos ha hb
  have hp_bound : ‖inner ℂ a' b'‖ ≤ 1 - p := by
    have hp_eq : p = (1 / 2) * ‖inner ℂ (a' - Complex.exp (-Complex.I * (α : ℂ)) • b') ψ_perp‖ ^ 2 := by
      dsimp only [p]; rw [hvec_eq]
    linarith
  have heq20 : ‖a‖ * ‖b‖ * p + ‖inner ℂ a b‖ ≤ ‖a‖ * ‖b‖ := by
    have hmul := mul_le_mul_of_nonneg_left hp_bound hab_pos.le
    rw [hnorm_in, mul_div_cancel₀ _ hab_pos.ne'] at hmul
    linarith
  refine ⟨hp_nn, heq20, fun hp1 => ?_⟩
  have h1mp_pos : 0 < 1 - p := by linarith
  have h1mp_le1 : 1 - p ≤ 1 := by linarith
  have heq21 : ‖inner ℂ a b‖ / (1 - p) ≤ ‖a‖ * ‖b‖ := by
    rw [div_le_iff₀ h1mp_pos]
    linarith
  have hsq1 : ‖inner ℂ a b‖ ^ 2 ≤ ‖inner ℂ a b‖ ^ 2 / (1 - p) ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos h1mp_pos)]
    have h1sq : (1 - p) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg ‖inner ℂ a b‖]
  have hsq2 : ‖inner ℂ a b‖ ^ 2 / (1 - p) ^ 2 ≤ ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
    have hsq := pow_le_pow_left₀ (div_nonneg (norm_nonneg _) h1mp_pos.le) heq21 2
    rw [div_pow, mul_pow] at hsq
    exact hsq
  exact ⟨heq21, hsq1, hsq2⟩

/-! ## Section 3: Explicit finite-dimensional Hermitian matrix forms (Eqs. (9), (11), (18)) -/

/-- Centered observable action `Ā|ψ⟩ = (A - ⟨ψ|A|ψ⟩ I)|ψ⟩` in `EuclideanSpace ℂ d`. -/
def matExpVal {d : Type*} [Fintype d] (A : Matrix d d ℂ) (ψ : EuclideanSpace ℂ d) : ℂ :=
  inner ℂ ψ (WithLp.toLp 2 (A *ᵥ ψ.ofLp))

/-- Centered observable vector `Ā|ψ⟩` in `EuclideanSpace ℂ d`. -/
def matCenteredVec {d : Type*} [Fintype d] (A : Matrix d d ℂ) (ψ : EuclideanSpace ℂ d) :
    EuclideanSpace ℂ d :=
  WithLp.toLp 2 (A *ᵥ ψ.ofLp) - matExpVal A ψ • ψ

/-- Variance `∆A² = ‖Ā|ψ⟩‖²` in `EuclideanSpace ℂ d`. -/
def matVar {d : Type*} [Fintype d] (A : Matrix d d ℂ) (ψ : EuclideanSpace ℂ d) : ℝ :=
  ‖matCenteredVec A ψ‖ ^ 2

/-- **Eq. (18) operator decomposition identity**:
For Hermitian matrices `A, B` and a normalized state `ψ : EuclideanSpace ℂ d`,
`2 ⟪Āψ, B̄ψ⟫_ℂ = ⟨[A, B]⟩ + ⟨{A, B}⟩ - 2 ⟨A⟩ ⟨B⟩` where `[A, B] = AB - BA`, `{A, B} = AB + BA`. -/
theorem eq18_matrix_correlator_identity {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hA : A.IsHermitian) (_hB : B.IsHermitian)
    (ψ : EuclideanSpace ℂ d) (hψ : ‖ψ‖ = 1) :
    2 * inner ℂ (matCenteredVec A ψ) (matCenteredVec B ψ) =
      matExpVal (A * B - B * A) ψ + matExpVal (A * B + B * A) ψ -
        2 * matExpVal A ψ * matExpVal B ψ := by
  have hinner_mat : ∀ M : Matrix d d ℂ,
      inner ℂ ψ (WithLp.toLp 2 (M *ᵥ ψ.ofLp)) = star ψ.ofLp ⬝ᵥ (M *ᵥ ψ.ofLp) := fun M => by
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply, mul_comm]
  have hself : inner ℂ ψ ψ = 1 := by
    rw [inner_self_eq_norm_sq_to_K, hψ]; simp
  have hA_real : star (matExpVal A ψ) = matExpVal A ψ := by
    unfold matExpVal
    rw [hinner_mat A]
    have h1 : star (star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp)) = star ψ.ofLp ⬝ᵥ (Aᴴ *ᵥ ψ.ofLp) := by
      calc star (star ψ.ofLp ⬝ᵥ (A *ᵥ ψ.ofLp))
          = star (A *ᵥ ψ.ofLp) ⬝ᵥ ψ.ofLp := by
            simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply, mul_comm]
        _ = (star ψ.ofLp ᵥ* Aᴴ) ⬝ᵥ ψ.ofLp := by rw [Matrix.star_mulVec]
        _ = star ψ.ofLp ⬝ᵥ (Aᴴ *ᵥ ψ.ofLp) := by rw [← Matrix.dotProduct_mulVec]
    rw [h1, hA.eq]
  have hAB : inner ℂ (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) (WithLp.toLp 2 (B *ᵥ ψ.ofLp)) =
      matExpVal (A * B) ψ := by
    unfold matExpVal
    rw [hinner_mat (A * B)]
    simp only [EuclideanSpace.inner_eq_star_dotProduct]
    have h1 : star (A *ᵥ ψ.ofLp) ⬝ᵥ (B *ᵥ ψ.ofLp) = star ψ.ofLp ⬝ᵥ ((A * B) *ᵥ ψ.ofLp) := by
      calc star (A *ᵥ ψ.ofLp) ⬝ᵥ (B *ᵥ ψ.ofLp)
          = (star ψ.ofLp ᵥ* Aᴴ) ⬝ᵥ (B *ᵥ ψ.ofLp) := by rw [Matrix.star_mulVec]
        _ = star ψ.ofLp ⬝ᵥ (Aᴴ *ᵥ (B *ᵥ ψ.ofLp)) := by rw [← Matrix.dotProduct_mulVec]
        _ = star ψ.ofLp ⬝ᵥ ((Aᴴ * B) *ᵥ ψ.ofLp) := by rw [Matrix.mulVec_mulVec]
        _ = star ψ.ofLp ⬝ᵥ ((A * B) *ᵥ ψ.ofLp) := by rw [hA.eq]
    simpa [dotProduct, mul_comm] using h1
  have hAψ : inner ℂ (WithLp.toLp 2 (A *ᵥ ψ.ofLp)) ψ = matExpVal A ψ := by
    rw [← inner_conj_symm]
    exact hA_real
  have hcen : inner ℂ (matCenteredVec A ψ) (matCenteredVec B ψ) =
      matExpVal (A * B) ψ - matExpVal A ψ * matExpVal B ψ := by
    unfold matCenteredVec
    rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
      inner_smul_left, inner_smul_right, hAB, hAψ, hself]
    have hA_c : (starRingEnd ℂ) (matExpVal A ψ) = matExpVal A ψ := hA_real
    rw [hA_c]
    change matExpVal (A * B) ψ - matExpVal B ψ * matExpVal A ψ -
      (matExpVal A ψ * matExpVal B ψ - matExpVal A ψ * (matExpVal B ψ * 1)) = _
    ring
  have hlin : matExpVal (A * B - B * A) ψ + matExpVal (A * B + B * A) ψ =
      2 * matExpVal (A * B) ψ := by
    unfold matExpVal
    rw [hinner_mat, hinner_mat, hinner_mat]
    rw [Matrix.sub_mulVec, Matrix.add_mulVec, dotProduct_sub, dotProduct_add]
    ring
  rw [hcen, hlin]
  ring

/-- **Matrix form of Eq. (9)**: for Hermitian matrices `A, B`, normalized `ψ`, and unit `ψ⊥`
orthogonal to `ψ`, `Var(A) + Var(B) ≥ ‖⟨[A,B]⟩ + ⟨{A,B}⟩ - 2⟨A⟩⟨B⟩‖ + ‖⟪(A - e^{-iα} B)ψ, ψ⊥⟫‖²`. -/
theorem eq9_matrix_form {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ ψ_perp : EuclideanSpace ℂ d) (hψ : ‖ψ‖ = 1) (hperp : ‖ψ_perp‖ = 1)
    (horth : inner ℂ ψ ψ_perp = 0) :
    ∃ α : ℝ,
      ‖matExpVal (A * B - B * A) ψ + matExpVal (A * B + B * A) ψ -
          2 * matExpVal A ψ * matExpVal B ψ‖ +
        ‖inner ℂ (WithLp.toLp 2 ((A - Complex.exp (-Complex.I * (α : ℂ)) • B) *ᵥ ψ.ofLp))
          ψ_perp‖ ^ 2 ≤
        matVar A ψ + matVar B ψ := by
  obtain ⟨α, _, hsum, _, _⟩ :=
    eq9_eq17_stronger_schrodinger_sum (matCenteredVec A ψ) (matCenteredVec B ψ) ψ_perp hperp
  refine ⟨α, ?_⟩
  have hnorm2 : 2 * ‖inner ℂ (matCenteredVec A ψ) (matCenteredVec B ψ)‖ =
      ‖matExpVal (A * B - B * A) ψ + matExpVal (A * B + B * A) ψ -
        2 * matExpVal A ψ * matExpVal B ψ‖ := by
    rw [← eq18_matrix_correlator_identity A B hA hB ψ hψ, norm_mul]
    simp
  have hinner_eq :
      inner ℂ (matCenteredVec A ψ - Complex.exp (-Complex.I * (α : ℂ)) • matCenteredVec B ψ)
        ψ_perp =
      inner ℂ (WithLp.toLp 2 ((A - Complex.exp (-Complex.I * (α : ℂ)) • B) *ᵥ ψ.ofLp)) ψ_perp := by
    have hvec :
        matCenteredVec A ψ - Complex.exp (-Complex.I * (α : ℂ)) • matCenteredVec B ψ =
        WithLp.toLp 2 ((A - Complex.exp (-Complex.I * (α : ℂ)) • B) *ᵥ ψ.ofLp) -
        (matExpVal A ψ - Complex.exp (-Complex.I * (α : ℂ)) * matExpVal B ψ) • ψ := by
      ext i
      simp only [matCenteredVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Pi.sub_apply,
        Pi.smul_apply, WithLp.ofLp_sub, WithLp.ofLp_smul, smul_eq_mul]
      ring
    rw [hvec, inner_sub_left, inner_smul_left, horth, mul_zero, sub_zero]
  rw [← hnorm2, ← hinner_eq]
  exact hsum

/-! ## Section 4: Three-observable additive uncertainty relations (Eqs. (22)–(34)) -/

/-- Primitive cube root of unity `ω = -1/2 + i √3/2 = exp(i 2π/3)`. -/
def omega3 : ℂ := ⟨-(1 / 2 : ℝ), Real.sqrt 3 / 2⟩

theorem omega3_props :
    ‖omega3‖ = 1 ∧
    star omega3 = ⟨-(1 / 2 : ℝ), -(Real.sqrt 3 / 2)⟩ ∧
    star omega3 * omega3 = 1 ∧
    omega3 * omega3 = star omega3 ∧
    star omega3 * star omega3 = omega3 := by
  have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hnsq : Complex.normSq omega3 = 1 := by
    simp only [Complex.normSq_apply, omega3]
    nlinarith
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [Complex.norm_def, hnsq, Real.sqrt_one]
  · apply Complex.ext <;> simp [omega3]
  · apply Complex.ext <;> simp [omega3] <;> nlinarith
  · apply Complex.ext <;> simp [omega3] <;> nlinarith
  · apply Complex.ext <;> simp [omega3] <;> nlinarith

/-- Exact algebraic identity behind Eqs. (23) and (34): for any three vectors `a, b, c` in a
complex inner-product space and `s ∈ {1, -1}` (corresponding to `ω` and `ω̄`),
`‖a‖² + ‖b‖² + ‖c‖² = (1/3) ‖a + b + c‖² + (2√3/3) * s * (Im⟪a,b⟫ + Im⟪b,c⟫ + Im⟪c,a⟫) +
  (2/3) ‖a + ω_s • b + ω_s² • c‖²`. -/
theorem three_observable_exact_identity {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b c : H) (sgn : Bool) :
    let ω : ℂ := if sgn then omega3 else star omega3
    let s : ℝ := if sgn then 1 else -1
    ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 =
      (1 / 3) * ‖a + b + c‖ ^ 2 +
      (2 * Real.sqrt 3 / 3) * s * ((inner ℂ a b).im + (inner ℂ b c).im + (inner ℂ c a).im) +
      (2 / 3) * ‖a + ω • b + (ω * ω) • c‖ ^ 2 := by
  intro ω s
  have hω_norm : ‖ω‖ = 1 := by
    cases sgn
    · simp only [ω, Bool.false_eq_true, ↓reduceIte, norm_star, omega3_props.1]
    · simp only [ω, ↓reduceIte, omega3_props.1]
  have hω2_norm : ‖ω * ω‖ = 1 := by rw [norm_mul, hω_norm, mul_one]
  have hstar_ω_ω2 : star ω * (ω * ω) = ω := by
    cases sgn
    · simp only [ω, Bool.false_eq_true, ↓reduceIte, star_star]
      rw [omega3_props.2.2.2.2, omega3_props.2.2.2.1]
    · simp only [ω, ↓reduceIte]
      rw [← mul_assoc, omega3_props.2.2.1, one_mul]
  have hre_ω : ∀ z : ℂ, (ω * z).re = -(1 / 2) * z.re - (s * (Real.sqrt 3 / 2)) * z.im := by
    intro z
    cases sgn
    · dsimp only [ω, s]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [omega3_props.2.1, Complex.mul_re]
      ring
    · dsimp only [ω, s]
      simp only [↓reduceIte, omega3, Complex.mul_re]
      ring
  have hre_ω2 : ∀ z : ℂ, (ω * ω * z).re = -(1 / 2) * z.re + (s * (Real.sqrt 3 / 2)) * z.im := by
    intro z
    cases sgn
    · dsimp only [ω, s]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [omega3_props.2.2.2.2]
      simp only [omega3, Complex.mul_re]
      ring
    · dsimp only [ω, s]
      simp only [↓reduceIte]
      rw [omega3_props.2.2.2.1, omega3_props.2.1, Complex.mul_re]
      ring
  have hsum_sq : ‖a + b + c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 +
      2 * ((inner ℂ a b).re + (inner ℂ b c).re + (inner ℂ c a).re) := by
    have h1 := norm_add_sq (𝕜 := ℂ) (a + b) c
    have h2 := norm_add_sq (𝕜 := ℂ) a b
    have hca : (inner ℂ a c).re = (inner ℂ c a).re := by
      rw [← inner_conj_symm, Complex.conj_re]
    rw [h1, h2, RCLike.re_to_complex, RCLike.re_to_complex, inner_add_left, Complex.add_re, hca]
    ring
  have hrot_sq : ‖a + ω • b + (ω * ω) • c‖ ^ 2 =
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 -
      ((inner ℂ a b).re + (inner ℂ b c).re + (inner ℂ c a).re) -
      Real.sqrt 3 * s * ((inner ℂ a b).im + (inner ℂ b c).im + (inner ℂ c a).im) := by
    have h1 := norm_add_sq (𝕜 := ℂ) (a + ω • b) ((ω * ω) • c)
    have h2 := norm_add_sq (𝕜 := ℂ) a (ω • b)
    have hnb : ‖ω • b‖ ^ 2 = ‖b‖ ^ 2 := by rw [norm_smul, hω_norm, one_mul]
    have hnc : ‖(ω * ω) • c‖ ^ 2 = ‖c‖ ^ 2 := by rw [norm_smul, hω2_norm, one_mul]
    have hab : (inner ℂ a (ω • b)).re =
        -(1 / 2) * (inner ℂ a b).re - (s * (Real.sqrt 3 / 2)) * (inner ℂ a b).im := by
      rw [inner_smul_right, hre_ω]
    have hac : (inner ℂ a ((ω * ω) • c)).re =
        -(1 / 2) * (inner ℂ c a).re - (s * (Real.sqrt 3 / 2)) * (inner ℂ c a).im := by
      rw [inner_smul_right, hre_ω2]
      have hre_ca : (inner ℂ a c).re = (inner ℂ c a).re := by
        rw [← inner_conj_symm, Complex.conj_re]
      have him_ca : (inner ℂ a c).im = -(inner ℂ c a).im := by
        rw [← inner_conj_symm, Complex.conj_im]
      rw [hre_ca, him_ca]; ring
    have hbc : (inner ℂ (ω • b) ((ω * ω) • c)).re =
        -(1 / 2) * (inner ℂ b c).re - (s * (Real.sqrt 3 / 2)) * (inner ℂ b c).im := by
      rw [inner_smul_left, inner_smul_right]
      have hmul : (starRingEnd ℂ) ω * (ω * ω * inner ℂ b c) = ω * inner ℂ b c := by
        rw [← mul_assoc]
        have hs : (starRingEnd ℂ) ω * (ω * ω) = ω := hstar_ω_ω2
        rw [hs]
      rw [hmul, hre_ω]
    rw [h1, h2, RCLike.re_to_complex, RCLike.re_to_complex, hnb, hnc, inner_add_left,
      Complex.add_re, hab, hac, hbc]
    ring
  linarith

/-- **Three-observable stronger additive uncertainty relation (Eqs. (23) and (34))**:
For any three centered observable vectors `a, b, c` in a complex inner-product space and any unit
vector `ψ⊥` (`‖ψ⊥‖ = 1`), choosing `sgn = true` if `Im⟪a,b⟫ + Im⟪b,c⟫ + Im⟪c,a⟫ ≥ 0` and `false`
otherwise yields:
`‖a‖² + ‖b‖² + ‖c‖² ≥ (1/3) ‖a + b + c‖² + (2√3/3) |Im⟪a,b⟫ + Im⟪b,c⟫ + Im⟪c,a⟫| +
  (2/3) ‖⟪a + ω_s • b + ω_s² • c, ψ⊥⟫_ℂ‖²`. -/
theorem eq23_eq34_three_observable_sum_ur {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b c ψ_perp : H) (hperp : ‖ψ_perp‖ = 1) :
    let cyc : ℝ := (inner ℂ a b).im + (inner ℂ b c).im + (inner ℂ c a).im
    let ω : ℂ := if 0 ≤ cyc then omega3 else star omega3
    (1 / 3) * ‖a + b + c‖ ^ 2 +
      (2 * Real.sqrt 3 / 3) * |cyc| +
      (2 / 3) * ‖inner ℂ (a + ω • b + (ω * ω) • c) ψ_perp‖ ^ 2 ≤
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  intro cyc ω
  by_cases hcyc : 0 ≤ cyc
  · have hid := three_observable_exact_identity a b c true
    have hbessel := norm_inner_sq_le_norm_sq (a + omega3 • b + (omega3 * omega3) • c) ψ_perp hperp
    simp only [hcyc, ↓reduceIte, ω, abs_of_nonneg hcyc]
    simp only [↓reduceIte] at hid
    linarith
  · have hid := three_observable_exact_identity a b c false
    have hbessel := norm_inner_sq_le_norm_sq
      (a + star omega3 • b + (star omega3 * star omega3) • c) ψ_perp hperp
    simp only [hcyc, ↓reduceIte, ω, abs_of_neg (lt_of_not_ge hcyc)]
    simp only [Bool.false_eq_true, ↓reduceIte] at hid
    linarith

/-- **Eq. (24) — Strict strengthening of Kechrimparis–Weigert's additive triple canonical relation
(`TripleCanonUR14.heisenberg_triple_sum_ur`)**:
For any `CanonicalStateData H ℏ` (`[q, p] = [p, r] = [r, q] = iℏ`, `r = -q - p`) and any unit vector
`ψ⊥` (`‖ψ⊥‖ = 1`),
`Var(q) + Var(p) + Var(r) ≥ √3 ℏ + (2/3) ‖⟪q̄ + ω p̄ + ω² r̄, ψ⊥⟫_ℂ‖² ≥ √3 ℏ`. -/
theorem eq24_stronger_than_triple_canonical_ur {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ℏ : ℝ} (d : CanonicalStateData H ℏ) (ψ_perp : H) (hperp : ‖ψ_perp‖ = 1) :
    Real.sqrt 3 * ℏ +
      (2 / 3) * ‖inner ℂ (d.centeredQ + omega3 • d.centeredP +
        (omega3 * omega3) • d.centeredR) ψ_perp‖ ^ 2 ≤
      d.varQ + d.varP + d.varR := by
  have hsum0 : d.centeredQ + d.centeredP + d.centeredR = 0 := by
    rw [d.centeredR_eq]; abel
  -- Note `⟪q̄, p̄⟫ - ⟪p̄, q̄⟫ = iℏ` → `Im⟪q̄, p̄⟫ = ℏ / 2`!
  have him_qp : (inner ℂ d.centeredQ d.centeredP).im = ℏ / 2 := by
    have hcomm : inner ℂ d.qψ d.pψ - inner ℂ d.pψ d.qψ = Complex.I * (ℏ : ℂ) := by
      have hc := d.comm_eq
      linear_combination -hc
    have hself : inner ℂ d.ψ d.ψ = 1 := by
      rw [inner_self_eq_norm_sq_to_K, d.norm_eq_one]; simp
    have hq : inner ℂ d.ψ d.qψ = (d.expQ : ℂ) := by
      apply Complex.ext
      · simp [CanonicalStateData.expQ]
      · simpa using d.q_symm
    have hp : inner ℂ d.ψ d.pψ = (d.expP : ℂ) := by
      apply Complex.ext
      · simp [CanonicalStateData.expP]
      · simpa using d.p_symm
    have hq' : inner ℂ d.qψ d.ψ = (d.expQ : ℂ) := by
      rw [← inner_conj_symm, hq, Complex.conj_ofReal]
    have hp' : inner ℂ d.pψ d.ψ = (d.expP : ℂ) := by
      rw [← inner_conj_symm, hp, Complex.conj_ofReal]
    have hdiff : inner ℂ d.centeredQ d.centeredP - inner ℂ d.centeredP d.centeredQ =
        Complex.I * (ℏ : ℂ) := by
      have h1 : inner ℂ d.centeredQ d.centeredP = inner ℂ d.qψ d.pψ - (d.expQ : ℂ) * (d.expP : ℂ) := by
        unfold CanonicalStateData.centeredQ CanonicalStateData.centeredP
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, Complex.conj_ofReal, hself, hp, hq']
        ring
      have h2 : inner ℂ d.centeredP d.centeredQ = inner ℂ d.pψ d.qψ - (d.expP : ℂ) * (d.expQ : ℂ) := by
        unfold CanonicalStateData.centeredQ CanonicalStateData.centeredP
        rw [inner_sub_left, inner_sub_right, inner_sub_right, inner_smul_left, inner_smul_right,
          inner_smul_left, inner_smul_right, Complex.conj_ofReal, hself, hq, hp']
        ring
      rw [h1, h2]
      linear_combination hcomm
    have hconj : inner ℂ d.centeredP d.centeredQ = star (inner ℂ d.centeredQ d.centeredP) :=
      (inner_conj_symm _ _).symm
    rw [hconj] at hdiff
    have him := congrArg Complex.im hdiff
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.mul_im, Complex.I_re,
      Complex.I_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, one_mul] at him
    linarith
  have him_pr : (inner ℂ d.centeredP d.centeredR).im = ℏ / 2 := by
    rw [d.centeredR_eq, inner_sub_right, inner_neg_right, Complex.sub_im, Complex.neg_im]
    have hpp : (inner ℂ d.centeredP d.centeredP).im = 0 := by
      simpa [RCLike.im_to_complex] using inner_self_im (𝕜 := ℂ) d.centeredP
    have hpq : (inner ℂ d.centeredP d.centeredQ).im = -(inner ℂ d.centeredQ d.centeredP).im := by
      rw [← inner_conj_symm, Complex.conj_im]
    linarith
  have him_rq : (inner ℂ d.centeredR d.centeredQ).im = ℏ / 2 := by
    rw [d.centeredR_eq, inner_sub_left, inner_neg_left, Complex.sub_im, Complex.neg_im]
    have hqq : (inner ℂ d.centeredQ d.centeredQ).im = 0 := by
      simpa [RCLike.im_to_complex] using inner_self_im (𝕜 := ℂ) d.centeredQ
    have hpq : (inner ℂ d.centeredP d.centeredQ).im = -(inner ℂ d.centeredQ d.centeredP).im := by
      rw [← inner_conj_symm, Complex.conj_im]
    linarith
  have hid := three_observable_exact_identity d.centeredQ d.centeredP d.centeredR true
  have hbessel := norm_inner_sq_le_norm_sq
    (d.centeredQ + omega3 • d.centeredP + (omega3 * omega3) • d.centeredR) ψ_perp hperp
  simp only [↓reduceIte, hsum0, norm_zero, zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add] at hid
  rw [him_qp, him_pr, him_rq] at hid
  change Real.sqrt 3 * ℏ + _ ≤ ‖d.centeredQ‖ ^ 2 + ‖d.centeredP‖ ^ 2 + ‖d.centeredR‖ ^ 2
  linarith

private lemma abs_sum_three_le_max (x y z : ℝ) (hprod : 0 ≤ x * y * z) :
    |x| + |y| + |z| ≤
      max (max |x + y + z| |-x + y + -z|) (max |-x + -y + z| |x + -y + -z|) := by
  rcases le_total 0 x with hx | hx <;> rcases le_total 0 y with hy | hy <;>
    rcases le_total 0 z with hz | hz
  · have h1 : |x| + |y| + |z| = |x + y + z| := by
      rw [abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg hz, abs_of_nonneg (by linarith)]
    rw [h1]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  · have h0 : x = 0 ∨ y = 0 ∨ z = 0 := by
      by_contra hne; push Not at hne
      have : x * y * z < 0 :=
        mul_neg_of_pos_of_neg (mul_pos (lt_of_le_of_ne hx (Ne.symm hne.1))
          (lt_of_le_of_ne hy (Ne.symm hne.2.1))) (lt_of_le_of_ne hz hne.2.2)
      linarith
    rcases h0 with rfl | rfl | rfl
    · have h1 : |(0 : ℝ)| + |y| + |z| = |-(0 : ℝ) + y + -z| := by
        rw [abs_zero, abs_of_nonneg hy, abs_of_nonpos hz, abs_of_nonneg (by linarith)]; ring
      rw [h1]; exact le_trans (le_max_right _ _) (le_max_left _ _)
    · have h1 : |x| + |(0 : ℝ)| + |z| = |x + -(0 : ℝ) + -z| := by
        rw [abs_zero, abs_of_nonneg hx, abs_of_nonpos hz, abs_of_nonneg (by linarith)]; ring
      rw [h1]; exact le_trans (le_max_right _ _) (le_max_right _ _)
    · have h1 : |x| + |y| + |(0 : ℝ)| = |x + y + 0| := by
        rw [abs_zero, abs_of_nonneg hx, abs_of_nonneg hy, abs_of_nonneg (by linarith)]
      rw [h1]; exact le_trans (le_max_left _ _) (le_max_left _ _)
  · have h0 : x = 0 ∨ y = 0 ∨ z = 0 := by
      by_contra hne; push Not at hne
      have : x * y * z < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (lt_of_le_of_ne hx (Ne.symm hne.1))
          (lt_of_le_of_ne hy hne.2.1)) (lt_of_le_of_ne hz (Ne.symm hne.2.2))
      linarith
    rcases h0 with rfl | rfl | rfl
    · have h1 : |(0 : ℝ)| + |y| + |z| = |-(0 : ℝ) + -y + z| := by
        rw [abs_zero, abs_of_nonpos hy, abs_of_nonneg hz, abs_of_nonneg (by linarith)]; ring
      rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · have h1 : |x| + |(0 : ℝ)| + |z| = |x + 0 + z| := by
        rw [abs_zero, abs_of_nonneg hx, abs_of_nonneg hz, abs_of_nonneg (by linarith)]
      rw [h1]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    · have h1 : |x| + |y| + |(0 : ℝ)| = |x + -y + -(0 : ℝ)| := by
        rw [abs_zero, abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonneg (by linarith)]; ring
      rw [h1]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  · have h1 : |x| + |y| + |z| = |x + -y + -z| := by
      rw [abs_of_nonneg hx, abs_of_nonpos hy, abs_of_nonpos hz, abs_of_nonneg (by linarith)]
    rw [h1]; exact le_trans (le_max_right _ _) (le_max_right _ _)
  · have h0 : x = 0 ∨ y = 0 ∨ z = 0 := by
      by_contra hne; push Not at hne
      have : x * y * z < 0 :=
        mul_neg_of_neg_of_pos (mul_neg_of_neg_of_pos (lt_of_le_of_ne hx hne.1)
          (lt_of_le_of_ne hy (Ne.symm hne.2.1))) (lt_of_le_of_ne hz (Ne.symm hne.2.2))
      linarith
    rcases h0 with rfl | rfl | rfl
    · have h1 : |(0 : ℝ)| + |y| + |z| = |0 + y + z| := by
        rw [abs_zero, abs_of_nonneg hy, abs_of_nonneg hz, abs_of_nonneg (by linarith)]
      rw [h1]; exact le_trans (le_max_left _ _) (le_max_left _ _)
    · have h1 : |x| + |(0 : ℝ)| + |z| = |-x + -(0 : ℝ) + z| := by
        rw [abs_zero, abs_of_nonpos hx, abs_of_nonneg hz, abs_of_nonneg (by linarith)]; ring
      rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
    · have h1 : |x| + |y| + |(0 : ℝ)| = |-x + y + -(0 : ℝ)| := by
        rw [abs_zero, abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonneg (by linarith)]; ring
      rw [h1]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · have h1 : |x| + |y| + |z| = |-x + y + -z| := by
      rw [abs_of_nonpos hx, abs_of_nonneg hy, abs_of_nonpos hz, abs_of_nonneg (by linarith)]
    rw [h1]; exact le_trans (le_max_right _ _) (le_max_left _ _)
  · have h1 : |x| + |y| + |z| = |-x + -y + z| := by
      rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonneg hz, abs_of_nonneg (by linarith)]
    rw [h1]; exact le_trans (le_max_left _ _) (le_max_right _ _)
  · have h1 : |x| + |y| + |z| = |x + y + z| := by
      rw [abs_of_nonpos hx, abs_of_nonpos hy, abs_of_nonpos hz, abs_of_nonpos (by linarith)]; ring
    rw [h1]; exact le_trans (le_max_left _ _) (le_max_left _ _)

/-- **Eq. (26) — Unconditional symmetrized three-observable uncertainty relation**:
For ANY three centered observable vectors `a, b, c` in any complex inner-product space,
`‖a‖² + ‖b‖² + ‖c‖² ≥ (2√3/3) * (|Im⟪a,b⟫| + |Im⟪b,c⟫| + |Im⟪c,a⟫|)`.
This proves the paper's symmetrized bound Eq. (26) unconditionally by combining sign flips
`(±a, ±b, ±c)` with the transposition `(a, b, c) ↦ (b, a, c)` (which flips the sign of
`Im⟪a,b⟫ · Im⟪b,c⟫ · Im⟪c,a⟫`). -/
theorem eq26_symmetrized_three_observable_ur {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b c : H) :
    (2 * Real.sqrt 3 / 3) * (|(inner ℂ a b).im| + |(inner ℂ b c).im| + |(inner ℂ c a).im|) ≤
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 := by
  have hbase : ∀ u v w : H,
      (2 * Real.sqrt 3 / 3) * |(inner ℂ u v).im + (inner ℂ v w).im + (inner ℂ w u).im| ≤
        ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    intro u v w
    have hp := three_observable_exact_identity u v w true
    have hm := three_observable_exact_identity u v w false
    simp only [↓reduceIte, Bool.false_eq_true] at hp hm
    have h1 : (2 * Real.sqrt 3 / 3) * ((inner ℂ u v).im + (inner ℂ v w).im + (inner ℂ w u).im) ≤
        ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
      linarith [sq_nonneg ‖u + v + w‖, sq_nonneg ‖u + omega3 • v + (omega3 * omega3) • w‖]
    have h2 : (2 * Real.sqrt 3 / 3) * -((inner ℂ u v).im + (inner ℂ v w).im + (inner ℂ w u).im) ≤
        ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
      linarith [sq_nonneg ‖u + v + w‖,
        sq_nonneg ‖u + star omega3 • v + (star omega3 * star omega3) • w‖]
    rcases le_or_gt 0 ((inner ℂ u v).im + (inner ℂ v w).im + (inner ℂ w u).im) with hge | hlt
    · rwa [abs_of_nonneg hge]
    · rw [abs_of_neg hlt]; exact h2
  have haligned : ∀ u v w : H,
      0 ≤ (inner ℂ u v).im * (inner ℂ v w).im * (inner ℂ w u).im →
      (2 * Real.sqrt 3 / 3) * (|(inner ℂ u v).im| + |(inner ℂ v w).im| + |(inner ℂ w u).im|) ≤
        ‖u‖ ^ 2 + ‖v‖ ^ 2 + ‖w‖ ^ 2 := by
    intro u v w hprod
    have h000 := hbase u v w
    have h100 := hbase (-u) v w
    have h010 := hbase u (-v) w
    have h001 := hbase u v (-w)
    simp only [inner_neg_left, inner_neg_right, Complex.neg_im, norm_neg] at h100 h010 h001
    have hcoeff : 0 ≤ 2 * Real.sqrt 3 / 3 := by positivity
    have hstep := mul_le_mul_of_nonneg_left
      (abs_sum_three_le_max (inner ℂ u v).im (inner ℂ v w).im (inner ℂ w u).im hprod) hcoeff
    rw [mul_max_of_nonneg _ _ hcoeff, mul_max_of_nonneg _ _ hcoeff,
      mul_max_of_nonneg _ _ hcoeff] at hstep
    exact hstep.trans (max_le (max_le h000 h100) (max_le h010 h001))
  rcases le_total 0 ((inner ℂ a b).im * (inner ℂ b c).im * (inner ℂ c a).im) with hge | hle
  · exact haligned a b c hge
  · have hba : (inner ℂ b a).im = -(inner ℂ a b).im := by rw [← inner_conj_symm, Complex.conj_im]
    have hac : (inner ℂ a c).im = -(inner ℂ c a).im := by rw [← inner_conj_symm, Complex.conj_im]
    have hcb : (inner ℂ c b).im = -(inner ℂ b c).im := by rw [← inner_conj_symm, Complex.conj_im]
    have hprod' : 0 ≤ (inner ℂ b a).im * (inner ℂ a c).im * (inner ℂ c b).im := by
      rw [hba, hac, hcb]; linarith
    have hsw := haligned b a c hprod'
    rw [hba, hac, hcb, abs_neg, abs_neg, abs_neg] at hsw
    linarith

end QatlibQuantumInformation.Papers.StrongSchrod16
