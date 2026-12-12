module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import QatlibQuantumInformation.Concepts.ObservableVariance.PureStateVariance

@[expose] public section

/-!
# On the Weak Point of the Stronger Uncertainty Relation

Complete formalization of:
K. Urbanowski, *On the Weak Point of the Stronger Uncertainty Relation*,
Academia Quantum 2, No. 1 (2025), doi:10.20935/AcadQuant7557, arXiv:2503.09201v1.

## Main results
* `maccone_pati_first_ineq` (Eq. (3)): Maccone–Pati first stronger sum-of-variances uncertainty
  relation for any unit orthogonal vector `|φ^⊥⟩`.
* `maccone_pati_second_ineq` & `maccone_pati_second_eq_half_sum_variance` (Eqs. (4), (8)–(10)):
  Maccone–Pati second stronger uncertainty relation and its equivalence with
  `(Δ_φ A)² + (Δ_φ B)² ≥ (1/2) (Δ_φ (A + B))²`.
* `eigenstate_first_ineq_collapse` & `eigenstate_first_ineq_trivial_solutions` (Eqs. (5)–(7),
  (12)–(14)): When `|φ⟩ = |ψ_b⟩` is an eigenstate of `B`, Eq. (3) reduces identically to
  `(Δ A)² ≥ (Δ A)² |⟨ψ_{b,A}^⊥, ψ_b^⊥⟩|²`, yielding only the trivial bound `(Δ A)² ≥ 0` and the
  Cauchy–Schwarz bound `|⟨ψ_{b,A}^⊥, ψ_b^⊥⟩|² ≤ 1`.
* `eigenstate_second_ineq_collapse` & `eigenstate_second_ineq_trivial` (Eqs. (11), (15)):
  When `|φ⟩ = |ψ_b⟩` is an eigenstate of `B`, Eq. (4)/(8) reduces identically to
  `(Δ A)² ≥ (1/2) (Δ A)²`, which is equivalent to `(Δ A)² ≥ 0`.
* `stronger_second_real_cov_bound` & `qubit_zero_commutator_nontrivial_witness` (Eq. (16), Sec. 3):
  The stronger relation Eq. (8) implies `(Δ_φ A)² + (Δ_φ B)² ≥ 2 |Re ⟨φ, δ_φ A δ_φ B φ⟩|`, and
  an explicit qubit state with `⟨φ, [σ_x, σ_z] φ⟩ = 0` witnesses a strictly positive bound where
  Heisenberg–Robertson vanishes.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.StrongerUR25

open scoped ComplexOrder InnerProductSpace
open QatlibQuantumInformation.Concepts.ObservableVariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Exact variance-sum expansion behind Maccone–Pati Eq. (3) with sign `s ∈ {1, -1}`:
`(Δ_φ A)² + (Δ_φ B)² = s · Re(i ⟨φ, [A, B] φ⟩) + ‖δ_φ A φ - s i δ_φ B φ‖²`. -/
theorem variance_sum_eq_commutator_add_norm_sq {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (φ : H) (s : ℝ) (hs : s ^ 2 = 1) :
    variance A φ + variance B φ =
      s * (Complex.I * ⟪φ, commutator A B φ⟫_ℂ).re +
        ‖centeredOp A φ φ - ((s : ℂ) * Complex.I) • centeredOp B φ φ‖ ^ 2 := by
  have hcomm : (Complex.I * ⟪φ, commutator A B φ⟫_ℂ).re = -2 * (qCorr A B φ).im := by
    rw [inner_commutator_eq_two_I_im_qCorr hA hB φ]
    simp [mul_assoc]
  have hnorm :
      ‖centeredOp A φ φ - ((s : ℂ) * Complex.I) • centeredOp B φ φ‖ ^ 2 =
        variance A φ + variance B φ + 2 * s * (qCorr A B φ).im := by
    rw [norm_sub_sq (𝕜 := ℂ)]
    have hns : ‖((s : ℂ) * Complex.I) • centeredOp B φ φ‖ ^ 2 = variance B φ := by
      rw [norm_smul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, mul_pow,
        Real.norm_eq_abs, sq_abs, hs, one_mul]
      rfl
    have hre :
        (⟪centeredOp A φ φ, ((s : ℂ) * Complex.I) • centeredOp B φ φ⟫_ℂ).re =
          -s * (qCorr A B φ).im := by
      rw [inner_smul_right]
      change (((s : ℂ) * Complex.I) * qCorr A B φ).re = -s * (qCorr A B φ).im
      simp [Complex.mul_re, Complex.mul_im]
    rw [hns]
    change variance A φ - 2 * (⟪centeredOp A φ φ, ((s : ℂ) * Complex.I) • centeredOp B φ φ⟫_ℂ).re +
        variance B φ = _
    rw [hre]
    ring
  rw [hcomm, hnorm]
  ring

/-- Matrix element identity for orthogonal `φ_perp` (`⟨φ, φ_perp⟩ = 0`):
`⟨φ, (A + s i B) φ_perp⟩ = ⟨δ_φ A φ - s i δ_φ B φ, φ_perp⟩`. -/
theorem inner_state_add_I_smul_orth {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ φ_perp : H} (horth : ⟪φ, φ_perp⟫_ℂ = 0) (s : ℝ) :
    ⟪φ, (A + ((s : ℂ) * Complex.I) • B) φ_perp⟫_ℂ =
      ⟪centeredOp A φ φ - ((s : ℂ) * Complex.I) • centeredOp B φ φ, φ_perp⟫_ℂ := by
  change ⟪φ, A φ_perp + ((s : ℂ) * Complex.I) • B φ_perp⟫_ℂ =
    ⟪(A φ - (expectVal A φ : ℂ) • φ) - ((s : ℂ) * Complex.I) • (B φ - (expectVal B φ : ℂ) • φ),
      φ_perp⟫_ℂ
  rw [inner_add_right, inner_smul_right, inner_sub_left, inner_sub_left, inner_smul_left,
    inner_smul_left, inner_sub_left, inner_smul_left]
  have h1 : ⟪φ, A φ_perp⟫_ℂ = ⟪A φ, φ_perp⟫_ℂ := (isSymmetric_inner hA φ φ_perp).symm
  have h2 : ⟪φ, B φ_perp⟫_ℂ = ⟪B φ, φ_perp⟫_ℂ := (isSymmetric_inner hB φ φ_perp).symm
  rw [h1, h2, horth]
  simp [Complex.conj_I]

/-- Eq. (3) (Maccone–Pati first stronger uncertainty relation): for symmetric `A, B`, any state `φ`,
any unit vector `φ_perp` orthogonal to `φ`, and either sign `s ∈ {1, -1}`,
`(Δ_φ A)² + (Δ_φ B)² ≥ s · Re(i ⟨φ, [A, B] φ⟩) + |⟨φ, (A + s i B) φ_perp⟩|²`. -/
theorem maccone_pati_first_ineq {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ φ_perp : H} (horth : ⟪φ, φ_perp⟫_ℂ = 0) (hperp : ‖φ_perp‖ = 1)
    (s : ℝ) (hs : s ^ 2 = 1) :
    s * (Complex.I * ⟪φ, commutator A B φ⟫_ℂ).re +
        ‖⟪φ, (A + ((s : ℂ) * Complex.I) • B) φ_perp⟫_ℂ‖ ^ 2 ≤
      variance A φ + variance B φ := by
  rw [variance_sum_eq_commutator_add_norm_sq hA hB φ s hs,
    inner_state_add_I_smul_orth hA hB horth s]
  have hcs :
      ‖⟪centeredOp A φ φ - ((s : ℂ) * Complex.I) • centeredOp B φ φ, φ_perp⟫_ℂ‖ ≤
        ‖centeredOp A φ φ - ((s : ℂ) * Complex.I) • centeredOp B φ φ‖ * ‖φ_perp‖ :=
    norm_inner_le_norm _ _
  rw [hperp, mul_one] at hcs
  have hsq :
      ‖⟪centeredOp A φ φ - ((s : ℂ) * Complex.I) • centeredOp B φ φ, φ_perp⟫_ℂ‖ ^ 2 ≤
        ‖centeredOp A φ φ - ((s : ℂ) * Complex.I) • centeredOp B φ φ‖ ^ 2 := by
    nlinarith [norm_nonneg ⟪centeredOp A φ φ - ((s : ℂ) * Complex.I) • centeredOp B φ φ, φ_perp⟫_ℂ,
      norm_nonneg (centeredOp A φ φ - ((s : ℂ) * Complex.I) • centeredOp B φ φ)]
  linarith

/-- Eq. (8): Maccone–Pati second stronger uncertainty relation in variance form,
`(Δ_φ A)² + (Δ_φ B)² ≥ (1/2) (Δ_φ (A + B))²`. -/
theorem maccone_pati_second_variance_ineq (A B : H →L[ℂ] H) (φ : H) :
    (1 / 2 : ℝ) * variance (A + B) φ ≤ variance A φ + variance B φ := by
  have hpar := parallelogram_law_with_norm (𝕜 := ℂ) (centeredOp A φ φ) (centeredOp B φ φ)
  have hsum : centeredOp (A + B) φ φ = centeredOp A φ φ + centeredOp B φ φ := by
    rw [centeredOp_add]
    rfl
  have hnonneg : 0 ≤ ‖centeredOp A φ φ - centeredOp B φ φ‖ ^ 2 := sq_nonneg _
  rw [variance, hsum]
  change (1 / 2 : ℝ) * ‖centeredOp A φ φ + centeredOp B φ φ‖ ^ 2 ≤
    ‖centeredOp A φ φ‖ ^ 2 + ‖centeredOp B φ φ‖ ^ 2
  nlinarith [hpar, hnonneg]

/-- Eqs. (9)–(10): For symmetric `A, B` and unit `φ`, the Aharonov–Vaidman matrix element satisfies
`⟨φ_{A+B}^⊥, (A + B) φ⟩ = Δ_φ (A + B)`, establishing exact equivalence between Eq. (4) and Eq. (8). -/
theorem maccone_pati_second_av_eq {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    ‖⟪aharonovVaidmanVec (A + B) φ, (A + B) φ⟫_ℂ‖ ^ 2 = variance (A + B) φ := by
  have hAB : ((A + B : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
    intro x y
    change ⟪A x + B x, y⟫_ℂ = ⟪x, A y + B y⟫_ℂ
    rw [inner_add_left, inner_add_right, isSymmetric_inner hA x y, isSymmetric_inner hB x y]
  rw [inner_aharonovVaidmanVec_apply hAB hφ, Complex.norm_real, Real.norm_of_nonneg (stdDev_nonneg _ _)]
  rfl

/-- Eq. (4) (Maccone–Pati second stronger uncertainty relation in Aharonov–Vaidman form):
`(Δ_φ A)² + (Δ_φ B)² ≥ (1/2) |⟨φ_{A+B}^⊥, (A + B) φ⟩|²`. -/
theorem maccone_pati_second_ineq {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    (1 / 2 : ℝ) * ‖⟪aharonovVaidmanVec (A + B) φ, (A + B) φ⟫_ℂ‖ ^ 2 ≤
      variance A φ + variance B φ := by
  rw [maccone_pati_second_av_eq hA hB hφ]
  exact maccone_pati_second_variance_ineq A B φ

/-- Eqs. (5)–(6): When `φ` is a unit eigenvector of symmetric `B` with real eigenvalue `b`,
the matrix element in Eq. (3) reduces to `⟨φ, (A + s i B) φ_perp⟩ = (Δ_φ A) ⟨φ_A^⊥, φ_perp⟩`
for every `φ_perp` orthogonal to `φ`. -/
theorem eigenstate_matrix_element_eq {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ φ_perp : H} {b : ℝ} (hφ : ‖φ‖ = 1) (heig : B φ = (b : ℂ) • φ)
    (horth : ⟪φ, φ_perp⟫_ℂ = 0) (s : ℝ) :
    ⟪φ, (A + ((s : ℂ) * Complex.I) • B) φ_perp⟫_ℂ =
      (stdDev A φ : ℂ) * ⟪aharonovVaidmanVec A φ, φ_perp⟫_ℂ := by
  rw [inner_state_add_I_smul_orth hA hB horth s, eigenstate_centered_eq_zero hφ heig,
    smul_zero, sub_zero]
  by_cases h0 : stdDev A φ = 0
  · have hc : centeredOp A φ φ = 0 := norm_eq_zero.mp h0
    simp [hc, h0]
  · have hvec : centeredOp A φ φ = (stdDev A φ : ℂ) • aharonovVaidmanVec A φ := by
      rw [aharonovVaidmanVec, smul_smul, mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0), one_smul]
    rw [hvec, inner_smul_left]
    simp

/-- Eq. (7): On an eigenstate `φ` of `B`, both sides of Maccone–Pati's first stronger uncertainty
relation Eq. (3) collapse to `(Δ_φ A)²` on the left and `(Δ_φ A)² |⟨φ_A^⊥, φ_perp⟩|²` on the right. -/
theorem eigenstate_first_ineq_collapse {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ φ_perp : H} {b : ℝ} (hφ : ‖φ‖ = 1) (heig : B φ = (b : ℂ) • φ)
    (horth : ⟪φ, φ_perp⟫_ℂ = 0) (s : ℝ) :
    variance A φ + variance B φ = variance A φ ∧
      s * (Complex.I * ⟪φ, commutator A B φ⟫_ℂ).re +
          ‖⟪φ, (A + ((s : ℂ) * Complex.I) • B) φ_perp⟫_ℂ‖ ^ 2 =
        variance A φ * ‖⟪aharonovVaidmanVec A φ, φ_perp⟫_ℂ‖ ^ 2 := by
  refine ⟨?_, ?_⟩
  · rw [eigenstate_variance_eq_zero hφ heig, add_zero]
  · rw [eigenstate_commutator_eq_zero hA hB hφ heig, mul_zero, Complex.zero_re, mul_zero, zero_add,
      eigenstate_matrix_element_eq hA hB hφ heig horth s, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (stdDev_nonneg A φ), mul_pow]
    rfl

/-- Eqs. (12)–(14): On an eigenstate of `B` with `Δ_φ A > 0`, Eq. (7) rearranges to
`(1 - |⟨φ_A^⊥, φ_perp⟩|²) (Δ_φ A)² ≥ 0`, which holds unconditionally for EVERY value of `Δ_φ A ≥ 0`
because `|⟨φ_A^⊥, φ_perp⟩|² ≤ 1`. -/
theorem eigenstate_first_ineq_trivial_solutions {A : H →L[ℂ] H}
    {φ φ_perp : H} (hApos : 0 < stdDev A φ) (hperp : ‖φ_perp‖ = 1) :
    ‖⟪aharonovVaidmanVec A φ, φ_perp⟫_ℂ‖ ^ 2 ≤ 1 ∧
      ∀ v : ℝ, 0 ≤ v → (1 - ‖⟪aharonovVaidmanVec A φ, φ_perp⟫_ℂ‖ ^ 2) * v ≥ 0 := by
  have hcs : ‖⟪aharonovVaidmanVec A φ, φ_perp⟫_ℂ‖ ≤ 1 := by
    calc ‖⟪aharonovVaidmanVec A φ, φ_perp⟫_ℂ‖
        ≤ ‖aharonovVaidmanVec A φ‖ * ‖φ_perp‖ := norm_inner_le_norm _ _
      _ = 1 * 1 := by rw [norm_aharonovVaidmanVec hApos, hperp]
      _ = 1 := one_mul 1
  have hsq : ‖⟪aharonovVaidmanVec A φ, φ_perp⟫_ℂ‖ ^ 2 ≤ 1 := by
    nlinarith [norm_nonneg ⟪aharonovVaidmanVec A φ, φ_perp⟫_ℂ]
  exact ⟨hsq, fun v hv => mul_nonneg (by linarith) hv⟩

/-- Eqs. (11) and (15): On an eigenstate `φ` of `B`, `Δ_φ (A + B) = Δ_φ A`, so Eq. (4)/(8)
reduces identically to `(Δ_φ A)² ≥ (1/2) (Δ_φ A)²`, which is equivalent to `(Δ_φ A)² ≥ 0`. -/
theorem eigenstate_second_ineq_collapse {A B : H →L[ℂ] H}
    {φ : H} {b : ℝ} (hφ : ‖φ‖ = 1) (heig : B φ = (b : ℂ) • φ) :
    stdDev (A + B) φ = stdDev A φ ∧
      variance A φ + variance B φ = variance A φ ∧
      (1 / 2 : ℝ) * variance (A + B) φ = (1 / 2 : ℝ) * variance A φ ∧
      ((1 / 2 : ℝ) * variance A φ ≤ variance A φ ↔ 0 ≤ variance A φ) := by
  have hc : centeredOp (A + B) φ φ = centeredOp A φ φ := by
    rw [centeredOp_add]
    change centeredOp A φ φ + centeredOp B φ φ = centeredOp A φ φ
    rw [eigenstate_centered_eq_zero hφ heig, add_zero]
  have hsd : stdDev (A + B) φ = stdDev A φ := by simp [stdDev, hc]
  have hvar : variance (A + B) φ = variance A φ := by simp [variance, hc]
  refine ⟨hsd, ?_, ?_, ?_⟩
  · rw [eigenstate_variance_eq_zero hφ heig, add_zero]
  · rw [hvar]
  · constructor <;> intro h <;> linarith

/-- Eq. (16) (Sec. 3): Expansion `(Δ_φ (A + B))² = (Δ_φ A)² + (Δ_φ B)² + 2 Re C_φ(A, B)` and the
equivalent real-covariance lower bound `(Δ_φ A)² + (Δ_φ B)² ≥ 2 |Re C_φ(A, B)|`. -/
theorem variance_add_eq_and_real_cov_bound (A B : H →L[ℂ] H) (φ : H) :
    variance (A + B) φ = variance A φ + variance B φ + 2 * qCov A B φ ∧
      2 * |qCov A B φ| ≤ variance A φ + variance B φ := by
  have hsum : centeredOp (A + B) φ φ = centeredOp A φ φ + centeredOp B φ φ := by
    rw [centeredOp_add]
    rfl
  have hexp : variance (A + B) φ = variance A φ + variance B φ + 2 * qCov A B φ := by
    rw [variance, hsum, norm_add_sq (𝕜 := ℂ)]
    change variance A φ + 2 * qCov A B φ + variance B φ = _
    ring
  have hsub : 0 ≤ variance A φ + variance B φ - 2 * qCov A B φ := by
    have hdiff : ‖centeredOp A φ φ - centeredOp B φ φ‖ ^ 2 =
        variance A φ + variance B φ - 2 * qCov A B φ := by
      rw [norm_sub_sq (𝕜 := ℂ)]
      change variance A φ - 2 * qCov A B φ + variance B φ = _
      ring
    rw [← hdiff]
    exact sq_nonneg _
  have hadd : 0 ≤ variance A φ + variance B φ + 2 * qCov A B φ := by
    rw [← hexp]
    exact variance_nonneg _ _
  refine ⟨hexp, ?_⟩
  have habs : |qCov A B φ| ≤ (variance A φ + variance B φ) / 2 := by
    rw [abs_le]
    constructor <;> linarith
  linarith

/-- Explicit qubit witness (Sec. 3 discussion): for Pauli `σ_x` and `σ_z` on the unit state
`|φ⟩ = (3/5)|0⟩ + (4/5)|1⟩ ∈ ℂ²`, `|φ⟩` is not an eigenstate of either observable and
`⟨φ, [σ_x, σ_z] φ⟩ = 0` (so the Heisenberg–Robertson lower bound vanishes), yet the real-covariance
bound `2 |Re C_φ(σ_x, σ_z)| = 336/625 > 0` is strictly positive. -/
theorem qubit_zero_commutator_nontrivial_witness :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (φ : EuclideanSpace ℂ (Fin 2)),
      (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric ∧
      (B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric ∧
      ‖φ‖ = 1 ∧
      ⟪φ, commutator A B φ⟫_ℂ = 0 ∧
      0 < stdDev A φ ∧ 0 < stdDev B φ ∧
      2 * |qCov A B φ| = 336 / 625 := by
  let σxLin : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![v 1, v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let σzLin : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![v 0, -v 1]
      map_add' := fun u v => by
        ext i
        fin_cases i
        · simp
        · simp [add_comm]
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := σxLin.toContinuousLinearMap
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := σzLin.toContinuousLinearMap
  let φ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(3 / 5 : ℂ), (4 / 5 : ℂ)]
  have hA : (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric := by
    intro u v
    simp [A, σxLin, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hB : (B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric := by
    intro u v
    simp [B, σzLin, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
  have hφ : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [φ, Fin.sum_univ_two]
      norm_num
    nlinarith [norm_nonneg φ]
  have hAexp : expectVal A φ = 24 / 25 := by
    simp [expectVal, A, σxLin, φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, map_ofNat]
    norm_num
  have hBexp : expectVal B φ = -7 / 25 := by
    simp [expectVal, B, σzLin, φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, map_ofNat]
    norm_num
  have hcorr : qCorr A B φ = (168 / 625 : ℂ) := by
    rw [qCorr_eq_inner_comp_sub hA hφ, hAexp]
    simp [A, B, σxLin, σzLin, φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two, map_ofNat]
    norm_num
  have hcomm : ⟪φ, commutator A B φ⟫_ℂ = 0 := by
    rw [inner_commutator_eq_two_I_im_qCorr hA hB φ, hcorr]
    simp
  have hAvar : variance A φ = 49 / 625 := by
    rw [variance_eq_expect_sq_sub_sq hA hφ, hAexp]
    have hA2 : expectVal (A.comp A) φ = 1 := by
      have hAAφ : (A.comp A) φ = φ := by
        ext i; fin_cases i <;> simp [A, σxLin]
      rw [expectVal, hAAφ, inner_self_eq_norm_sq_to_K, hφ]
      simp
    rw [hA2]
    norm_num
  have hBvar : variance B φ = 576 / 625 := by
    rw [variance_eq_expect_sq_sub_sq hB hφ, hBexp]
    have hB2 : expectVal (B.comp B) φ = 1 := by
      have hBBφ : (B.comp B) φ = φ := by
        ext i; fin_cases i <;> simp [B, σzLin]
      rw [expectVal, hBBφ, inner_self_eq_norm_sq_to_K, hφ]
      simp
    rw [hB2]
    norm_num
  have hAsd : 0 < stdDev A φ := by
    have : (stdDev A φ) ^ 2 = 49 / 625 := hAvar
    nlinarith [stdDev_nonneg A φ]
  have hBsd : 0 < stdDev B φ := by
    have : (stdDev B φ) ^ 2 = 576 / 625 := hBvar
    nlinarith [stdDev_nonneg B φ]
  have hcov : 2 * |qCov A B φ| = 336 / 625 := by
    have hqc : qCov A B φ = 168 / 625 := by
      change (qCorr A B φ).re = 168 / 625
      rw [hcorr]
      norm_num
    rw [hqc]
    norm_num
  exact ⟨A, B, φ, hA, hB, hφ, hcomm, hAsd, hBsd, hcov⟩

end QatlibQuantumInformation.Papers.StrongerUR25
