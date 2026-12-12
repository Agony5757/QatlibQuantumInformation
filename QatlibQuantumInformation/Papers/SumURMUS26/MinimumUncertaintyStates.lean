module

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import QatlibQuantumInformation.Concepts.ObservableVariance.PureStateVariance
public import QatlibQuantumInformation.Papers.StrongerUR25.WeakPoint

@[expose] public section

/-!
# Minimum Uncertainty States and Squeezed States from the Sum Uncertainty Relation

Formalization of:
Yatindra Kumar, Yashraj Jha, and Namrata Shukla,
*Minimum uncertainty states and squeezed states from sum uncertainty relation*,
arXiv:2407.16530v2 (2026).

## Main results
* `sum_ur_commutator_lower_bound` (Eqs. (7), (9)): `Var_ψ(A) + Var_ψ(B) ≥ 2 s Im(qCorr A B ψ)`
  and `Var_ψ(A) + Var_ψ(B) ≥ ‖⟪ψ, commutator A B ψ⟫‖`.
* `every_state_saturates_maccone_pati_eq5` (Sec. II, Eq. (8)): for every normalized state `ψ`,
  either `ψ` already saturates Eq. (7)/(9) (with zero orthogonal term for all `ψ_⊥`), or choosing
  `ψ_⊥ ∝ (A_c + s i B_c) ψ` saturates Eq. (5) identically.
* `sum_ur_mus_iff_eigenstate` (Sec. II & IV): `ψ` saturates Eq. (7)/(9) iff `ψ` is an eigenstate
  of `A + s i B` with eigenvalue `⟨A⟩ + s i ⟨B⟩`.
* `sum_ur_mus_implies_product_mus` (Abstract, Sec. I & IV): every MUS of the sum uncertainty
  relation Eq. (7) satisfies `ΔA = ΔB`, `Re Cov(A, B) = 0`, vanishes the orthogonal term in Eq. (5),
  and saturates the Heisenberg–Robertson product uncertainty relation Eq. (1)–(2).
* `quadrature_mus_and_squeezing_equivalence` (Sec. I & IV, Eq. (4)): for canonical quadratures
  `[X₁, X₂] = (i / 2) I`, the sum bound `ΔX₁² + ΔX₂² ≥ 1/2` and product bound `ΔX₁ ΔX₂ ≥ 1/4`
  share the same minimum uncertainty condition `ΔX₁² = ΔX₂² = 1/4` and squeezing threshold `ΔX₁² < 1/4`.
* `mus_satisfies_variational_eq14` and `rhs_variational_orthogonality_iff` (Sec. II, Eqs. (12)–(22)):
  for constant commutator `[A, B] = c i I`, any sum-UR MUS satisfies the variational eigenvalue equation
  Eq. (14); furthermore the unconstrained variational vector `(A - s i B) ψ` of Eq. (21) is orthogonal
  to `ψ` iff `⟨A⟩ = ⟨B⟩ = 0`, matching Eq. (14) and Eq. (22) precisely at zero means.
* `riccati_lhs_gaussian_solution`, `schrodinger_lhs_gaussian_solution`,
  `riccati_and_schrodinger_rhs_gaussian_solution`, and `eq36_const_modulus_nonnormalizable`
  (Sec. III, Eqs. (24)–(36)): exact analytic verification of the position–momentum Riccati and
  Schrödinger ODE solutions (coherent-state Gaussians) and non-normalizability of Eq. (36).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.SumURMUS26

open scoped InnerProductSpace ComplexConjugate
open QatlibQuantumInformation.Concepts.ObservableVariance
open QatlibQuantumInformation.Papers.StrongerUR25

/-! ### Section I–II & IV: Hilbert-Space MUS Characterization -/

section HilbertMUS

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

private lemma variance_sum_decomp_plus {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (ψ : H) (s : ℝ) (hs : s ^ 2 = 1) :
    variance A ψ + variance B ψ =
      2 * s * (qCorr A B ψ).im +
        ‖centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ‖ ^ 2 := by
  have h := variance_sum_eq_commutator_add_norm_sq hA hB ψ (-s) (by nlinarith)
  have hcomm : (Complex.I * ⟪ψ, Concepts.ObservableVariance.commutator A B ψ⟫_ℂ).re =
      -2 * (qCorr A B ψ).im := by
    rw [inner_commutator_eq_two_I_im_qCorr hA hB ψ]
    simp [mul_assoc]
  have hvec :
      centeredOp A ψ ψ - (((-s : ℝ) : ℂ) * Complex.I) • centeredOp B ψ ψ =
        centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ := by
    simp only [Complex.ofReal_neg, neg_mul, neg_smul, sub_neg_eq_add]
  rw [hcomm, hvec] at h
  linarith

private lemma inner_orth_plus_eq {A B : H →L[ℂ] H}
    {ψ ψ_perp : H} (hperp : ⟪ψ, ψ_perp⟫_ℂ = 0) (s : ℝ) :
    ⟪ψ_perp, centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ⟫_ℂ =
      ⟪ψ_perp, A ψ + ((s : ℂ) * Complex.I) • B ψ⟫_ℂ := by
  have hperp' : ⟪ψ_perp, ψ⟫_ℂ = 0 := by
    rw [← inner_conj_symm, hperp, map_zero]
  change ⟪ψ_perp, (A ψ - (expectVal A ψ : ℂ) • ψ) +
      ((s : ℂ) * Complex.I) • (B ψ - (expectVal B ψ : ℂ) • ψ)⟫_ℂ = _
  rw [inner_add_right, inner_sub_right, inner_smul_right, inner_smul_right, inner_sub_right,
    inner_smul_right, hperp', mul_zero, sub_zero, mul_zero, sub_zero, ← inner_smul_right,
    ← inner_add_right]

/-- Signed sum uncertainty lower bound (Eqs. (7), (9) of arXiv:2407.16530v2): for any symmetric
observables `A, B`, vector `ψ`, and sign `s ∈ {-1, 1}`,
`2 s Im(qCorr A B ψ) ≤ variance A ψ + variance B ψ`, and hence
`‖⟪ψ, commutator A B ψ⟫‖ ≤ Var(A) + Var(B)`. -/
theorem sum_ur_commutator_lower_bound {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (ψ : H) :
    (∀ s : ℝ, s ^ 2 = 1 → 2 * s * (qCorr A B ψ).im ≤ variance A ψ + variance B ψ) ∧
      ‖⟪ψ, Concepts.ObservableVariance.commutator A B ψ⟫_ℂ‖ ≤ variance A ψ + variance B ψ := by
  have hs_bound : ∀ s : ℝ, s ^ 2 = 1 → 2 * s * (qCorr A B ψ).im ≤ variance A ψ + variance B ψ := by
    intro s hs
    have hdecomp := variance_sum_decomp_plus hA hB ψ s hs
    have hnn : 0 ≤ ‖centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ‖ ^ 2 := sq_nonneg _
    linarith
  refine ⟨hs_bound, ?_⟩
  rw [norm_inner_commutator_eq hA hB]
  have h1 := hs_bound 1 (by norm_num)
  have h2 := hs_bound (-1) (by norm_num)
  have habs : |(qCorr A B ψ).im| ≤ (variance A ψ + variance B ψ) / 2 := by
    rw [abs_le]; constructor <;> linarith
  linarith

/-- Every normalized state `ψ` saturates the first Maccone–Pati inequality Eq. (5) for a suitable
unit orthogonal vector `ψ_⊥` whenever `ψ` does not already saturate Eq. (9) (Sec. II, Eq. (8)
of arXiv:2407.16530v2): letting `f = (A_c + s i B_c) ψ` (which is always orthogonal to `ψ`),
if `f ≠ 0` then `ψ_⊥ = ‖f‖⁻¹ • f` gives exact equality in Eq. (5), while if `f = 0` then
`Var(A) + Var(B) = 2 s Im(qCorr A B ψ)` and the orthogonal term vanishes for every `ψ_⊥ ⊥ ψ`. -/
theorem every_state_saturates_maccone_pati_eq5 {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) {ψ : H} (hψ : ‖ψ‖ = 1)
    (s : ℝ) (hs : s ^ 2 = 1) :
    let f : H := centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ
    ⟪ψ, f⟫_ℂ = 0 ∧
    (f = 0 →
      variance A ψ + variance B ψ = 2 * s * (qCorr A B ψ).im ∧
      ∀ ψ_perp : H, ⟪ψ, ψ_perp⟫_ℂ = 0 → ‖⟪ψ_perp, A ψ + ((s : ℂ) * Complex.I) • B ψ⟫_ℂ‖ ^ 2 = 0) ∧
    (f ≠ 0 →
      ∃ ψ_perp : H, ‖ψ_perp‖ = 1 ∧ ⟪ψ, ψ_perp⟫_ℂ = 0 ∧
        variance A ψ + variance B ψ =
          2 * s * (qCorr A B ψ).im + ‖⟪ψ_perp, A ψ + ((s : ℂ) * Complex.I) • B ψ⟫_ℂ‖ ^ 2) := by
  intro f
  have hdecomp : variance A ψ + variance B ψ = 2 * s * (qCorr A B ψ).im + ‖f‖ ^ 2 :=
    variance_sum_decomp_plus hA hB ψ s hs
  have horth_f : ⟪ψ, f⟫_ℂ = 0 := by
    simp only [f, inner_add_right, inner_smul_right,
      inner_state_centeredOp_eq_zero hA hψ, inner_state_centeredOp_eq_zero hB hψ, mul_zero, add_zero]
  refine ⟨horth_f, ?_, ?_⟩
  · intro hf0
    refine ⟨by rw [hdecomp, hf0, norm_zero, zero_pow (by norm_num), add_zero], ?_⟩
    intro ψ_perp hperp
    rw [← inner_orth_plus_eq hperp s]
    change ‖⟪ψ_perp, f⟫_ℂ‖ ^ 2 = 0
    rw [hf0, inner_zero_right, norm_zero, zero_pow (by norm_num)]
  · intro hfne
    have hfnorm_pos : 0 < ‖f‖ := norm_pos_iff.mpr hfne
    let ψ_perp : H := ((‖f‖⁻¹ : ℝ) : ℂ) • f
    have hperp : ⟪ψ, ψ_perp⟫_ℂ = 0 := by
      simp only [ψ_perp, inner_smul_right, horth_f, mul_zero]
    refine ⟨ψ_perp, ?_, hperp, ?_⟩
    · simp only [ψ_perp, norm_smul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (inv_pos.mpr hfnorm_pos)]
      exact inv_mul_cancel₀ (ne_of_gt hfnorm_pos)
    · rw [← inner_orth_plus_eq hperp s]
      change variance A ψ + variance B ψ = 2 * s * (qCorr A B ψ).im + ‖⟪ψ_perp, f⟫_ℂ‖ ^ 2
      have hinner : ⟪ψ_perp, f⟫_ℂ = (‖f‖ : ℂ) := by
        simp only [ψ_perp, inner_smul_left, Complex.conj_ofReal, inner_self_eq_norm_sq_to_K,
          RCLike.ofReal_eq_complex_ofReal]
        have hne : (‖f‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt hfnorm_pos)
        rw [Complex.ofReal_inv]
        field_simp [hne]
      rw [hinner, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hfnorm_pos]
      exact hdecomp

/-- Necessary and sufficient eigenstate characterization of minimum uncertainty states (MUS) for
the sum uncertainty relation Eq. (7)/(9) (Sec. II & IV of arXiv:2407.16530v2):
`Var_ψ(A) + Var_ψ(B) = 2 s Im(qCorr A B ψ)` iff `(A + s i B) ψ = (⟨A⟩ + s i ⟨B⟩) ψ`. -/
theorem sum_ur_mus_iff_eigenstate {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) (ψ : H)
    (s : ℝ) (hs : s ^ 2 = 1) :
    variance A ψ + variance B ψ = 2 * s * (qCorr A B ψ).im ↔
      A ψ + ((s : ℂ) * Complex.I) • B ψ =
        ((expectVal A ψ : ℂ) + (s : ℂ) * Complex.I * (expectVal B ψ : ℂ)) • ψ := by
  have hdecomp := variance_sum_decomp_plus hA hB ψ s hs
  have hshift :
      centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ =
        (A ψ + ((s : ℂ) * Complex.I) • B ψ) -
          ((expectVal A ψ : ℂ) + (s : ℂ) * Complex.I * (expectVal B ψ : ℂ)) • ψ := by
    change (A ψ - (expectVal A ψ : ℂ) • ψ) +
        ((s : ℂ) * Complex.I) • (B ψ - (expectVal B ψ : ℂ) • ψ) = _
    simp only [smul_sub, smul_smul, add_smul]
    abel
  constructor
  · intro heq
    have hnorm0 : ‖centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ‖ ^ 2 = 0 := by
      linarith
    have hvec0 : centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ = 0 :=
      norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
    rw [hshift] at hvec0
    exact sub_eq_zero.mp hvec0
  · intro heig
    have hvec0 : centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ = 0 := by
      rw [hshift, heig, sub_self]
    rw [hdecomp, hvec0, norm_zero, zero_pow (by norm_num), add_zero]

/-- Main equivalence theorem (Abstract, Sec. I & IV of arXiv:2407.16530v2): every MUS of the sum
uncertainty relation Eq. (7)/(9) has equal variances (`Var_ψ(A) = Var_ψ(B)`, `Δ_ψ A = Δ_ψ B`),
zero real covariance (`Re(qCorr A B ψ) = 0`), vanishing Maccone–Pati orthogonal term, and saturates
the traditional Heisenberg–Robertson product uncertainty relation Eq. (1)–(2). -/
theorem sum_ur_mus_implies_product_mus {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) {ψ : H} (hψ : ‖ψ‖ = 1)
    {s : ℝ} (hs : s ^ 2 = 1)
    (hmus : variance A ψ + variance B ψ = 2 * s * (qCorr A B ψ).im) :
    variance A ψ = variance B ψ ∧
      stdDev A ψ = stdDev B ψ ∧
      (qCorr A B ψ).re = 0 ∧
      stdDev A ψ * stdDev B ψ = (1 / 2 : ℝ) * ‖⟪ψ, Concepts.ObservableVariance.commutator A B ψ⟫_ℂ‖ ∧
      ∀ ψ_perp : H, ⟪ψ, ψ_perp⟫_ℂ = 0 →
        ‖⟪ψ_perp, A ψ + ((s : ℂ) * Complex.I) • B ψ⟫_ℂ‖ ^ 2 = 0 := by
  have hdecomp := variance_sum_decomp_plus hA hB ψ s hs
  have hf0 : centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hrel : centeredOp A ψ ψ = -(((s : ℂ) * Complex.I) • centeredOp B ψ ψ) :=
    eq_neg_of_add_eq_zero_left hf0
  have hnorm_eq : ‖centeredOp A ψ ψ‖ = ‖centeredOp B ψ ψ‖ := by
    rw [hrel, norm_neg, norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one,
      Real.norm_eq_abs]
    have habs : |s| = 1 := by
      have h1 : |s| ^ 2 = 1 := by rw [sq_abs, hs]
      nlinarith [abs_nonneg s]
    rw [habs, one_mul]
  have hvar_eq : variance A ψ = variance B ψ := by
    simp only [variance, hnorm_eq]
  have hstd_eq : stdDev A ψ = stdDev B ψ := hnorm_eq
  have hre0 : (qCorr A B ψ).re = 0 := by
    have hq : qCorr A B ψ = ((s : ℂ) * Complex.I) * ((variance B ψ : ℝ) : ℂ) := by
      unfold qCorr
      rw [hrel, inner_neg_left, inner_smul_left, inner_self_eq_norm_sq_to_K]
      simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, variance, Complex.ofReal_pow,
        RCLike.ofReal_eq_complex_ofReal]
      ring
    rw [hq]
    simp
  have hprod : stdDev A ψ * stdDev B ψ =
      (1 / 2 : ℝ) * ‖⟪ψ, Concepts.ObservableVariance.commutator A B ψ⟫_ℂ‖ := by
    have hnonneg : 0 ≤ 2 * s * (qCorr A B ψ).im := by
      linarith [variance_nonneg A ψ, variance_nonneg B ψ]
    have habs : |(qCorr A B ψ).im| = s * (qCorr A B ψ).im := by
      have hsq : (s * (qCorr A B ψ).im) ^ 2 = (qCorr A B ψ).im ^ 2 := by
        rw [mul_pow, hs, one_mul]
      have hsq2 : |(qCorr A B ψ).im| ^ 2 = (s * (qCorr A B ψ).im) ^ 2 := by
        rw [sq_abs, hsq]
      nlinarith [abs_nonneg (qCorr A B ψ).im]
    rw [norm_inner_commutator_eq hA hB, habs, ← hstd_eq, ← sq, ← variance_eq_stdDev_sq]
    linarith
  have horth0 := (every_state_saturates_maccone_pati_eq5 hA hB hψ s hs).2.1 hf0
  exact ⟨hvar_eq, hstd_eq, hre0, hprod, horth0.2⟩

/-- Quadrature operators `[X₁, X₂] = (i / 2) I` (Sec. I & IV, Eq. (4) of arXiv:2407.16530v2):
the sum bound `Var(X₁) + Var(X₂) ≥ 1/2` and the product bound `ΔX₁ ΔX₂ ≥ 1/4` hold for every
unit state `ψ`, and the symmetric MUS condition `Var(X₁) + Var(X₂) = 1/2` is equivalent to
`Var(X₁) = 1/4 ∧ Var(X₂) = 1/4` (so the coherent-state threshold and squeezing condition
`Var(X₁) < 1/4` are unaffected by passing from the product relation to the sum relation). -/
theorem quadrature_mus_and_squeezing_equivalence {X₁ X₂ : H →L[ℂ] H}
    (h1 : (X₁ : H →ₗ[ℂ] H).IsSymmetric) (h2 : (X₂ : H →ₗ[ℂ] H).IsSymmetric)
    (hccr : ∀ v : H, Concepts.ObservableVariance.commutator X₁ X₂ v = ((1 / 2 : ℂ) * Complex.I) • v)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    (1 / 2 : ℝ) ≤ variance X₁ ψ + variance X₂ ψ ∧
      (1 / 4 : ℝ) ≤ stdDev X₁ ψ * stdDev X₂ ψ ∧
      (variance X₁ ψ + variance X₂ ψ = 1 / 2 ↔ variance X₁ ψ = 1 / 4 ∧ variance X₂ ψ = 1 / 4) := by
  have hcomm_norm : ‖⟪ψ, Concepts.ObservableVariance.commutator X₁ X₂ ψ⟫_ℂ‖ = 1 / 2 := by
    rw [hccr ψ, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ]
    simp only [mul_one, norm_mul, Complex.norm_I]
    norm_num
  have hsum : (1 / 2 : ℝ) ≤ variance X₁ ψ + variance X₂ ψ := by
    have h := (sum_ur_commutator_lower_bound h1 h2 ψ).2
    linarith
  have hprod : (1 / 4 : ℝ) ≤ stdDev X₁ ψ * stdDev X₂ ψ := by
    have h := heisenberg_robertson h1 h2 ψ
    rw [hcomm_norm] at h
    linarith
  refine ⟨hsum, hprod, ?_⟩
  constructor
  · intro heq
    have hsq : (stdDev X₁ ψ * stdDev X₂ ψ) ^ 2 = variance X₁ ψ * variance X₂ ψ := by
      rw [mul_pow, ← variance_eq_stdDev_sq, ← variance_eq_stdDev_sq]
    have hprod_sq : (1 / 16 : ℝ) ≤ variance X₁ ψ * variance X₂ ψ := by
      have h0 : (1 / 4 : ℝ) ^ 2 ≤ (stdDev X₁ ψ * stdDev X₂ ψ) ^ 2 :=
        pow_le_pow_left₀ (by norm_num) hprod 2
      rw [hsq] at h0; norm_num at h0; linarith
    have hdiff_sq : (variance X₁ ψ - variance X₂ ψ) ^ 2 ≤ 0 := by nlinarith
    have hveq : variance X₁ ψ = variance X₂ ψ := by nlinarith [sq_nonneg (variance X₁ ψ - variance X₂ ψ)]
    constructor <;> linarith
  · rintro ⟨h1', h2'⟩; linarith

/-- Variational eigenvalue equation Eq. (14) of arXiv:2407.16530v2: when `[A, B] = c i I` for a
real constant `c`, every sum-UR MUS (`(A_c + s i B_c) ψ = 0`) is automatically an eigenstate of
`A_c² + B_c²` with eigenvalue `Var_ψ(A) + Var_ψ(B) = s * c`. -/
theorem mus_satisfies_variational_eq14 {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) {c : ℝ}
    (hccr : ∀ v : H, Concepts.ObservableVariance.commutator A B v = ((c : ℂ) * Complex.I) • v)
    {ψ : H} (hψ : ‖ψ‖ = 1) {s : ℝ} (hs : s ^ 2 = 1)
    (hmus : variance A ψ + variance B ψ = 2 * s * (qCorr A B ψ).im) :
    ((centeredOp A ψ).comp (centeredOp A ψ) + (centeredOp B ψ).comp (centeredOp B ψ)) ψ =
      ((variance A ψ + variance B ψ : ℝ) : ℂ) • ψ := by
  have hdecomp := variance_sum_decomp_plus hA hB ψ s hs
  have hf0 : centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ = 0 :=
    norm_eq_zero.mp (sq_eq_zero_iff.mp (by linarith))
  have hsi : ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = -1 := by
    have hsC : (s : ℂ) * (s : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← sq, hs, Complex.ofReal_one]
    calc ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I)
        = ((s : ℂ) * (s : ℂ)) * (Complex.I * Complex.I) := by ring
      _ = 1 * (-1) := by rw [hsC, Complex.I_mul_I]
      _ = -1 := by ring
  have hfact :
      (centeredOp A ψ - ((s : ℂ) * Complex.I) • centeredOp B ψ)
          (centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ) =
        ((centeredOp A ψ).comp (centeredOp A ψ) + (centeredOp B ψ).comp (centeredOp B ψ)) ψ +
          ((s : ℂ) * Complex.I) • (centeredOp A ψ (centeredOp B ψ ψ) - centeredOp B ψ (centeredOp A ψ ψ)) := by
    change centeredOp A ψ (centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ) -
        ((s : ℂ) * Complex.I) • centeredOp B ψ (centeredOp A ψ ψ + ((s : ℂ) * Complex.I) • centeredOp B ψ ψ) =
      (centeredOp A ψ (centeredOp A ψ ψ) + centeredOp B ψ (centeredOp B ψ ψ)) +
        ((s : ℂ) * Complex.I) • (centeredOp A ψ (centeredOp B ψ ψ) - centeredOp B ψ (centeredOp A ψ ψ))
    rw [map_add, map_smul, map_add, map_smul, smul_add, smul_smul, hsi, neg_one_smul, smul_sub]
    abel
  have hcomm_c : centeredOp A ψ (centeredOp B ψ ψ) - centeredOp B ψ (centeredOp A ψ ψ) =
      ((c : ℂ) * Complex.I) • ψ := by
    have h := commutator_eq_centered_commutator A B ψ
    have hv := congrArg (fun T : H →L[ℂ] H => T ψ) h
    change Concepts.ObservableVariance.commutator A B ψ =
      centeredOp A ψ (centeredOp B ψ ψ) - centeredOp B ψ (centeredOp A ψ ψ) at hv
    rw [← hv]
    exact hccr ψ
  have hval : (variance A ψ + variance B ψ : ℝ) = s * c := by
    have hinner := inner_commutator_eq_two_I_im_qCorr hA hB ψ
    rw [hccr ψ, inner_smul_right, inner_self_eq_norm_sq_to_K, hψ] at hinner
    have him := congrArg Complex.im hinner
    simp at him
    rw [hmus, him]; ring
  rw [hf0, map_zero, hcomm_c, smul_smul] at hfact
  have hcoef : ((s : ℂ) * Complex.I) * ((c : ℂ) * Complex.I) = -(((s * c : ℝ) : ℂ)) := by
    rw [Complex.ofReal_mul]
    calc ((s : ℂ) * Complex.I) * ((c : ℂ) * Complex.I)
        = (s : ℂ) * (c : ℂ) * (Complex.I * Complex.I) := by ring
      _ = (s : ℂ) * (c : ℂ) * (-1) := by rw [Complex.I_mul_I]
      _ = -((s : ℂ) * (c : ℂ)) := by ring
  rw [hcoef, neg_smul, ← sub_eq_add_neg] at hfact
  have heq : ((centeredOp A ψ).comp (centeredOp A ψ) + (centeredOp B ψ).comp (centeredOp B ψ)) ψ =
      ((s * c : ℝ) : ℂ) • ψ := sub_eq_zero.mp hfact.symm
  rw [hval]
  exact heq

/-- Boundary characterization of the unconstrained RHS variational step Eqs. (15)–(22) of
arXiv:2407.16530v2: the variational candidate `ψ_⊥ ∝ (A - s i B) ψ` in Eq. (21) is orthogonal to
`ψ` if and only if `⟨A⟩_ψ = 0 ∧ ⟨B⟩_ψ = 0` (the exact zero-mean condition under which Eq. (14)
and Eq. (22) coincide). -/
theorem rhs_variational_orthogonality_iff {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) {ψ : H}
    (s : ℝ) (hs : s ^ 2 = 1) :
    ⟪ψ, A ψ - ((s : ℂ) * Complex.I) • B ψ⟫_ℂ = 0 ↔ expectVal A ψ = 0 ∧ expectVal B ψ = 0 := by
  have hinner :
      ⟪ψ, A ψ - ((s : ℂ) * Complex.I) • B ψ⟫_ℂ =
        (expectVal A ψ : ℂ) - (s : ℂ) * Complex.I * (expectVal B ψ : ℂ) := by
    rw [inner_sub_right, inner_smul_right, inner_self_eq_expectVal hA ψ, inner_self_eq_expectVal hB ψ]
  rw [hinner, Complex.ext_iff]
  simp only [Complex.sub_re, Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    sub_zero, zero_mul, add_zero, Complex.zero_re, Complex.zero_im]
  have hsne : s ≠ 0 := by intro h0; rw [h0] at hs; norm_num at hs
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : s * expectVal B ψ = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left hsne
  · rintro ⟨h1, h2⟩
    simp [h1, h2]

end HilbertMUS

/-! ### Section III: Analytic Position–Momentum Riccati and Schrödinger Solutions (Eqs. (24)–(36)) -/

section PositionMomentumAnalytic

/-- Logarithmic derivative `u₁(x) = (-x + a + i b) / ℏ` solving the Riccati ODE Eq. (26)
of arXiv:2407.16530v2 for minimizing the LHS of Eq. (5) at `m = ℏ`. -/
def riccatiU1 (ℏ a b : ℝ) (x : ℝ) : ℂ :=
  ((-(x : ℂ) + (a : ℂ) + Complex.I * (b : ℂ)) / (ℏ : ℂ))

/-- Minimum-uncertainty coherent Gaussian wavefunction `ψ_L(x) = exp(-x²/(2ℏ) + ((a + i b)/ℏ) x)`
(Eq. (28) of arXiv:2407.16530v2, normalized up to an arbitrary nonzero constant `N_L`). -/
def gaussianPsiL (ℏ a b : ℝ) (x : ℝ) : ℂ :=
  Complex.exp ((-(x : ℂ) ^ 2 / (2 * (ℏ : ℂ))) + (((a : ℂ) + Complex.I * (b : ℂ)) / (ℏ : ℂ)) * (x : ℂ))

/-- Logarithmic derivative `u₂(x) = -x / ℏ` solving the Riccati ODE Eq. (32) at `m' = ℏ`. -/
def riccatiU2 (ℏ : ℝ) (x : ℝ) : ℂ :=
  -(x : ℂ) / (ℏ : ℂ)

/-- Harmonic-oscillator ground-state Gaussian `ψ_R(x) = exp(-x²/(2ℏ))` (Eq. (34)). -/
def gaussianPsiR (ℏ : ℝ) (x : ℝ) : ℂ :=
  Complex.exp (-(x : ℂ) ^ 2 / (2 * (ℏ : ℂ)))

/-- Oscillatory candidate `ψ_±(x) = C exp((i / ℏ)(-x² / 2 + (μ ± δ) x))` from Eq. (36). -/
def eq36Wavefunction (ℏ μ δ : ℝ) (C : ℂ) (x : ℝ) : ℂ :=
  C * Complex.exp ((Complex.I / (ℏ : ℂ)) * (-(x : ℂ) ^ 2 / 2 + (((μ + δ : ℝ) : ℂ)) * (x : ℂ)))

private lemma hasDerivAt_ofReal_id (x : ℝ) : HasDerivAt (fun t : ℝ => (t : ℂ)) (1 : ℂ) x := by
  simpa using (hasDerivAt_id x).ofReal_comp

private lemma hasDerivAt_riccatiU1 (ℏ a b x : ℝ) :
    HasDerivAt (riccatiU1 ℏ a b) (-(1 : ℂ) / (ℏ : ℂ)) x := by
  have hid := hasDerivAt_ofReal_id x
  exact (((hid.neg.add_const (a : ℂ)).add_const (Complex.I * (b : ℂ))).div_const (ℏ : ℂ))

/-- Analytic verification of the Riccati ODE Eq. (26) at `m = ℏ` (Sec. III, Eqs. (26)–(27)):
`u₁'(x) + u₁(x)² - (2 i b / ℏ) u₁(x) = ((x - a)² + b² - ℏ) / ℏ²`. -/
theorem riccati_lhs_gaussian_solution {ℏ : ℝ} (hℏ : ℏ ≠ 0) (a b x : ℝ) :
    deriv (riccatiU1 ℏ a b) x + (riccatiU1 ℏ a b x) ^ 2 -
        (2 * Complex.I * (b : ℂ) / (ℏ : ℂ)) * riccatiU1 ℏ a b x =
      (((x - a : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 - (ℏ : ℂ)) / (ℏ : ℂ) ^ 2 := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  rw [(hasDerivAt_riccatiU1 ℏ a b x).deriv]
  simp only [riccatiU1, Complex.ofReal_sub]
  field_simp [hℏC]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination -(b : ℂ) ^ 2 * hI2

/-- Analytic verification of the second-order Schrödinger ODE Eq. (24) at `m = ℏ` for the coherent
Gaussian `ψ_L` (Eq. (28) of arXiv:2407.16530v2):
`ψ_L''(x) - (2 i b / ℏ) ψ_L'(x) - (((x - a)² + b² - ℏ) / ℏ²) ψ_L(x) = 0`. -/
theorem schrodinger_lhs_gaussian_solution {ℏ : ℝ} (hℏ : ℏ ≠ 0) (a b x : ℝ) :
    deriv (deriv (gaussianPsiL ℏ a b)) x -
        (2 * Complex.I * (b : ℂ) / (ℏ : ℂ)) * deriv (gaussianPsiL ℏ a b) x -
        ((((x - a : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 - (ℏ : ℂ)) / (ℏ : ℂ) ^ 2) * gaussianPsiL ℏ a b x = 0 := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hd1 : ∀ t : ℝ, HasDerivAt (gaussianPsiL ℏ a b) (riccatiU1 ℏ a b t * gaussianPsiL ℏ a b t) t := by
    intro t
    have hid := hasDerivAt_ofReal_id t
    have hsq : HasDerivAt (fun y : ℝ => (y : ℂ) ^ 2) (2 * (t : ℂ)) t := by
      have hmul := hid.mul hid
      convert hmul using 1
      · ext y; simp [sq]
      · ring
    have hpart1 : HasDerivAt (fun y : ℝ => -(y : ℂ) ^ 2 / (2 * (ℏ : ℂ)))
        (-(2 * (t : ℂ)) / (2 * (ℏ : ℂ))) t := hsq.neg.div_const (2 * (ℏ : ℂ))
    have hpart2 : HasDerivAt (fun y : ℝ => (((a : ℂ) + Complex.I * (b : ℂ)) / (ℏ : ℂ)) * (y : ℂ))
        ((((a : ℂ) + Complex.I * (b : ℂ)) / (ℏ : ℂ)) * 1) t :=
      hid.const_mul (((a : ℂ) + Complex.I * (b : ℂ)) / (ℏ : ℂ))
    have harg :
        HasDerivAt
          (fun y : ℝ => (-(y : ℂ) ^ 2 / (2 * (ℏ : ℂ))) + (((a : ℂ) + Complex.I * (b : ℂ)) / (ℏ : ℂ)) * (y : ℂ))
          (riccatiU1 ℏ a b t) t := by
      convert hpart1.add hpart2 using 1
      simp only [riccatiU1]
      field_simp [hℏC]
      ring
    have hexp := harg.cexp
    have hmul_comm : gaussianPsiL ℏ a b t * riccatiU1 ℏ a b t =
        riccatiU1 ℏ a b t * gaussianPsiL ℏ a b t := mul_comm _ _
    rw [← hmul_comm]
    exact hexp
  have hderiv1 : deriv (gaussianPsiL ℏ a b) = fun t => riccatiU1 ℏ a b t * gaussianPsiL ℏ a b t := by
    ext t; exact (hd1 t).deriv
  have hdu := hasDerivAt_riccatiU1 ℏ a b x
  have hd2 : HasDerivAt (deriv (gaussianPsiL ℏ a b))
      ((-(1 : ℂ) / (ℏ : ℂ) + (riccatiU1 ℏ a b x) ^ 2) * gaussianPsiL ℏ a b x) x := by
    rw [hderiv1]
    have hmul := hdu.mul (hd1 x)
    convert hmul using 1
    ring
  rw [hd2.deriv, (hd1 x).deriv]
  have hric := riccati_lhs_gaussian_solution hℏ a b x
  rw [hdu.deriv] at hric
  have hlin :
      (-(1 : ℂ) / (ℏ : ℂ) + (riccatiU1 ℏ a b x) ^ 2) -
        (2 * Complex.I * (b : ℂ) / (ℏ : ℂ)) * riccatiU1 ℏ a b x -
        (((x - a : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 - (ℏ : ℂ)) / (ℏ : ℂ) ^ 2 = 0 := by
    linear_combination hric
  calc (-(1 : ℂ) / (ℏ : ℂ) + (riccatiU1 ℏ a b x) ^ 2) * gaussianPsiL ℏ a b x -
        (2 * Complex.I * (b : ℂ) / (ℏ : ℂ)) * (riccatiU1 ℏ a b x * gaussianPsiL ℏ a b x) -
        ((((x - a : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 - (ℏ : ℂ)) / (ℏ : ℂ) ^ 2) * gaussianPsiL ℏ a b x
      = ((-(1 : ℂ) / (ℏ : ℂ) + (riccatiU1 ℏ a b x) ^ 2) -
          (2 * Complex.I * (b : ℂ) / (ℏ : ℂ)) * riccatiU1 ℏ a b x -
          (((x - a : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 - (ℏ : ℂ)) / (ℏ : ℂ) ^ 2) * gaussianPsiL ℏ a b x := by ring
    _ = 0 * gaussianPsiL ℏ a b x := by rw [hlin]
    _ = 0 := zero_mul _

/-- Analytic verification of the Riccati ODE Eq. (32) and Schrödinger ODE Eq. (30) at `m' = ℏ`
for `u₂(x) = -x / ℏ` and `ψ_R(x) = exp(-x² / (2ℏ))` (Sec. III, Eqs. (30)–(34)). -/
theorem riccati_and_schrodinger_rhs_gaussian_solution {ℏ : ℝ} (hℏ : ℏ ≠ 0) (x : ℝ) :
    (deriv (riccatiU2 ℏ) x + (riccatiU2 ℏ x) ^ 2 = ((x : ℂ) ^ 2 - (ℏ : ℂ)) / (ℏ : ℂ) ^ 2) ∧
      ((ℏ : ℂ) ^ 2 * deriv (deriv (gaussianPsiR ℏ)) x = ((x : ℂ) ^ 2 - (ℏ : ℂ)) * gaussianPsiR ℏ x) := by
  have hℏC : (ℏ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hℏ
  have hu2_eq : riccatiU2 ℏ = riccatiU1 ℏ 0 0 := by
    ext t; simp [riccatiU2, riccatiU1]
  have hpsi_eq : gaussianPsiR ℏ = gaussianPsiL ℏ 0 0 := by
    ext t; simp [gaussianPsiR, gaussianPsiL]
  constructor
  · rw [hu2_eq]
    have h := riccati_lhs_gaussian_solution hℏ 0 0 x
    simpa using h
  · rw [hpsi_eq]
    have h := schrodinger_lhs_gaussian_solution hℏ 0 0 x
    simp only [sub_zero, Complex.ofReal_zero, mul_zero, zero_mul, zero_div,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
    have h1 : deriv (deriv (gaussianPsiL ℏ 0 0)) x =
        (((x : ℂ) ^ 2 - (ℏ : ℂ)) / (ℏ : ℂ) ^ 2) * gaussianPsiL ℏ 0 0 x := sub_eq_zero.mp h
    rw [h1]
    field_simp [hℏC]

/-- Non-normalizability witness for Eq. (36) of arXiv:2407.16530v2: for every `x : ℝ`,
the oscillatory wavefunction `ψ_±(x) = C exp((i / ℏ)(-x² / 2 + (μ + δ) x))` has constant modulus
`‖ψ_±(x)‖ = ‖C‖`, so `‖ψ_±(x)‖² = ‖C‖²` is strictly positive everywhere when `C ≠ 0` (and hence
has infinite `L²` integral on `ℝ`, admitting no normalized physical MUS for Eq. (6)). -/
theorem eq36_const_modulus_nonnormalizable (ℏ μ δ : ℝ) (C : ℂ) (x : ℝ) :
    ‖eq36Wavefunction ℏ μ δ C x‖ = ‖C‖ := by
  unfold eq36Wavefunction
  have harg :
      (Complex.I / (ℏ : ℂ)) * (-(x : ℂ) ^ 2 / 2 + (((μ + δ : ℝ) : ℂ)) * (x : ℂ)) =
        (((1 / ℏ) * (-x ^ 2 / 2 + (μ + δ) * x) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [harg, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one]

end PositionMomentumAnalytic

end QatlibQuantumInformation.Papers.SumURMUS26
