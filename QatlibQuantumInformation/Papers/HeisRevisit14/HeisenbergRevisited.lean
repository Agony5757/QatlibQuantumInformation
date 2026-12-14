module

public import QatlibQuantumInformation.Concepts.ObservableVariance.PureStateVariance
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
# Heisenberg Uncertainty Relation Revisited — Universality of Robertson's Relation (Fujikawa 2014)

Formalization of Kazuo Fujikawa, *Heisenberg Uncertainty Relation Revisited — Universality of
Robertson's relation* (`arXiv:1312.7530v2`, Int. J. Mod. Phys. A 29, 1450016 (2014)), covering:

* **Sec. 1 (Eqs. `1.5`–`1.17`)**: RMS measurement error `ε(A)` and disturbance `η(B)` with
  `ε(A) ≥ σ(M^out - A)` and `η(B) ≥ σ(B^out - B)`; the polarization identity (Eq. `1.9`)
  deducing the cross-expectation vanishing `⟨(M^out - A) B⟩ = ⟨B (M^out - A)⟩ = 0` (Eq. `1.8`)
  from universal unbiasedness; variance splitting `σ(M^out)² = σ(M^out - A)² + σ(A)²`
  (Eq. `1.10`); and the Arthurs–Kelly joint measurement relation `σ(M^out) σ(N^out) ≥ |⟨[A, B]⟩|`
  (Eq. `1.13`).
* **Sec. 2 (Eqs. `2.1`–`2.20`)**: unified derivation from Robertson's relation of the unbiased
  error–error relation (Eqs. `2.1`–`2.2`, `1.11`, `2.14`), the universally valid Ozawa
  error–disturbance relation (Eqs. `2.3`–`2.6`, `2.10`, `1.17`), Fujikawa's universally valid
  Heisenberg relation `ε̄(A) η̄(B) ≥ |⟨[A, B]⟩|` (Eqs. `2.7`, `2.11`, `2.17`–`2.18`), the
  comparison with the stronger modified Arthurs–Kelly relation (Eqs. `2.19`–`2.20`), and an
  explicit qubit spin witness (`A = σ_x, B = σ_y, |ψ⟩ = |+z⟩`) demonstrating failure of the
  naive error–disturbance relation (Eqs. `1.14`, `2.15`–`2.16`).
* **Sec. 3 (Eqs. `3.1`–`3.6`)**: algebraic inconsistency of precise measurement of `A` with
  unbiased measurement of `B` (Eqs. `3.3`–`3.5`) or unbiased disturbance of `B` (Eq. `3.6`)
  whenever `⟨[A, B]⟩ ≠ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.HeisRevisit14

open scoped ComplexOrder InnerProductSpace Matrix
open QatlibQuantumInformation.Concepts.ObservableVariance

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- RMS measurement error `ε(A) = ⟨(M^out - A)²⟩^{1/2} = ‖(M^out - A) Φ‖` (Eqs. 1.12, 1.15). -/
def rmsErr (M_out A : H →L[ℂ] H) (Φ : H) : ℝ :=
  ‖(M_out - A) Φ‖

/-- RMS measurement disturbance `η(B) = ⟨(B^out - B)²⟩^{1/2} = ‖(B^out - B) Φ‖` (Eq. 1.16). -/
def rmsDisturb (B_out B : H →L[ℂ] H) (Φ : H) : ℝ :=
  ‖(B_out - B) Φ‖

/-- Fujikawa's inaccuracy `ε̄(A) = ε(A) + σ(A)` (Eq. 2.18). -/
def inaccuracy (M_out A : H →L[ℂ] H) (Φ : H) : ℝ :=
  rmsErr M_out A Φ + stdDev A Φ

/-- Fujikawa's fluctuation `η̄(B) = η(B) + σ(B)` (Eq. 2.18). -/
def fluctuation (B_out B : H →L[ℂ] H) (Φ : H) : ℝ :=
  rmsDisturb B_out B Φ + stdDev B Φ

theorem rmsErr_nonneg (M_out A : H →L[ℂ] H) (Φ : H) : 0 ≤ rmsErr M_out A Φ :=
  norm_nonneg _

theorem rmsDisturb_nonneg (B_out B : H →L[ℂ] H) (Φ : H) : 0 ≤ rmsDisturb B_out B Φ :=
  norm_nonneg _

/-- Difference of symmetric operators is symmetric. -/
theorem sub_isSymmetric {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric) :
    ((A - B : H →L[ℂ] H) : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  change ⟪A x - B x, y⟫_ℂ = ⟪x, A y - B y⟫_ℂ
  rw [inner_sub_left, inner_sub_right, isSymmetric_inner hA x y, isSymmetric_inner hB x y]

private theorem inner_self_eq_ofReal_norm_sq (v : H) :
    ⟪v, v⟫_ℂ = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
  rw [inner_self_eq_norm_sq_to_K]
  norm_cast

/-- `ε(A)² = σ(M^out - A)² + ⟨M^out - A⟩²` for symmetric `M^out, A` and unit state `Φ`. -/
theorem rmsErr_sq_eq_variance_add_sq {M_out A : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    {Φ : H} (hΦ : ‖Φ‖ = 1) :
    (rmsErr M_out A Φ) ^ 2 = variance (M_out - A) Φ + (expectVal (M_out - A) Φ) ^ 2 := by
  have hMA := sub_isSymmetric hM hA
  have hvar := variance_eq_expect_sq_sub_sq hMA hΦ
  have hsq : expectVal ((M_out - A).comp (M_out - A)) Φ = (rmsErr M_out A Φ) ^ 2 := by
    unfold expectVal rmsErr
    have h1 : ⟪Φ, ((M_out - A).comp (M_out - A)) Φ⟫_ℂ = ⟪(M_out - A) Φ, (M_out - A) Φ⟫_ℂ :=
      (isSymmetric_inner hMA Φ ((M_out - A) Φ)).symm
    rw [h1, inner_self_eq_ofReal_norm_sq, Complex.ofReal_re]
  linarith

/-- Eqs. (1.12), (1.15), (2.9): `ε(A) ≥ σ(M^out - A)`. -/
theorem stdDev_sub_le_rmsErr {M_out A : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    {Φ : H} (hΦ : ‖Φ‖ = 1) :
    stdDev (M_out - A) Φ ≤ rmsErr M_out A Φ := by
  have hsq := rmsErr_sq_eq_variance_add_sq hM hA hΦ
  have hle : (stdDev (M_out - A) Φ) ^ 2 ≤ (rmsErr M_out A Φ) ^ 2 := by
    rw [← variance_eq_stdDev_sq]
    nlinarith [sq_nonneg (expectVal (M_out - A) Φ)]
  nlinarith [stdDev_nonneg (M_out - A) Φ, rmsErr_nonneg M_out A Φ]

/-- Eqs. (1.16), (2.9): `η(B) ≥ σ(B^out - B)`. -/
theorem stdDev_sub_le_rmsDisturb {B_out B : H →L[ℂ] H}
    (hBo : (B_out : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {Φ : H} (hΦ : ‖Φ‖ = 1) :
    stdDev (B_out - B) Φ ≤ rmsDisturb B_out B Φ :=
  stdDev_sub_le_rmsErr hBo hB hΦ

/-- When `⟨M^out - A⟩ = 0`, RMS error equals standard deviation: `ε(A) = σ(M^out - A)`. -/
theorem rmsErr_eq_stdDev_of_expect_zero {M_out A : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    {Φ : H} (hΦ : ‖Φ‖ = 1) (h0 : expectVal (M_out - A) Φ = 0) :
    rmsErr M_out A Φ = stdDev (M_out - A) Φ := by
  have hsq := rmsErr_sq_eq_variance_add_sq hM hA hΦ
  rw [h0, zero_pow (by decide : (2 : ℕ) ≠ 0), add_zero, variance_eq_stdDev_sq] at hsq
  exact (sq_eq_sq₀ (rmsErr_nonneg _ _ _) (stdDev_nonneg _ _)).mp hsq

/-- Eq. (1.9): complex polarization identity on a system subspace embedded via `ι : H_S →L[ℂ] H`
(modeling `ψ ↦ |ψ⟩ ⊗ |ξ⟩`). -/
theorem polarization_identity_eq1_9 {H_S : Type*} [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S]
    (ι : H_S →L[ℂ] H) (D : H →L[ℂ] H) (ψ ψ' : H_S) :
    ⟪ι ψ, D (ι ψ')⟫_ℂ =
      (1 / 4 : ℂ) *
        (⟪ι (ψ + ψ'), D (ι (ψ + ψ'))⟫_ℂ
         - ⟪ι (ψ - ψ'), D (ι (ψ - ψ'))⟫_ℂ
         - Complex.I * ⟪ι (ψ + Complex.I • ψ'), D (ι (ψ + Complex.I • ψ'))⟫_ℂ
         + Complex.I * ⟪ι (ψ - Complex.I • ψ'), D (ι (ψ - Complex.I • ψ'))⟫_ℂ) := by
  simp only [map_add, map_sub, map_smul, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, inner_smul_left, inner_smul_right,
    Complex.conj_I]
  ring_nf
  simp only [Complex.I_sq]
  ring

/-- Universal unbiasedness `∀ ψ, ⟨ι ψ, D (ι ψ)⟩ = 0` implies off-diagonal vanishing
`∀ ψ ψ', ⟨ι ψ, D (ι ψ')⟩ = 0` via Eq. (1.9). -/
theorem unbiased_offdiag_zero {H_S : Type*} [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S]
    (ι : H_S →L[ℂ] H) (D : H →L[ℂ] H)
    (hunb : ∀ ψ : H_S, ⟪ι ψ, D (ι ψ)⟫_ℂ = 0) (ψ ψ' : H_S) :
    ⟪ι ψ, D (ι ψ')⟫_ℂ = 0 := by
  rw [polarization_identity_eq1_9 ι D ψ ψ', hunb, hunb, hunb, hunb]
  ring

/-- Eq. (1.8) & Eq. (3.4): if `M^out - A` is unbiased for all system states `ι ψ` and the system
observable `B` preserves the embedded system subspace (`B (ι ψ) = ι (B_S ψ)`), then
`⟨(M^out - A) B⟩ = ⟨B (M^out - A)⟩ = 0` and `⟨[M^out - A, B]⟩ = 0`. -/
theorem unbiased_cross_eq1_8 {H_S : Type*} [NormedAddCommGroup H_S] [InnerProductSpace ℂ H_S]
    (ι : H_S →L[ℂ] H) {M_out A B : H →L[ℂ] H} (B_S : H_S → H_S)
    (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hB_sub : ∀ ψ : H_S, B (ι ψ) = ι (B_S ψ))
    (hunb : ∀ ψ : H_S, ⟪ι ψ, (M_out - A) (ι ψ)⟫_ℂ = 0) (ψ : H_S) :
    ⟪ι ψ, ((M_out - A).comp B) (ι ψ)⟫_ℂ = 0 ∧
    ⟪ι ψ, (B.comp (M_out - A)) (ι ψ)⟫_ℂ = 0 ∧
    ⟪ι ψ, commutator (M_out - A) B (ι ψ)⟫_ℂ = 0 := by
  have h1 : ⟪ι ψ, ((M_out - A).comp B) (ι ψ)⟫_ℂ = 0 := by
    change ⟪ι ψ, (M_out - A) (B (ι ψ))⟫_ℂ = 0
    rw [hB_sub ψ]
    exact unbiased_offdiag_zero ι (M_out - A) hunb ψ (B_S ψ)
  have h2 : ⟪ι ψ, (B.comp (M_out - A)) (ι ψ)⟫_ℂ = 0 := by
    change ⟪ι ψ, B ((M_out - A) (ι ψ))⟫_ℂ = 0
    rw [← isSymmetric_inner hB (ι ψ), hB_sub ψ]
    exact unbiased_offdiag_zero ι (M_out - A) hunb (B_S ψ) ψ
  have h3 : ⟪ι ψ, commutator (M_out - A) B (ι ψ)⟫_ℂ = 0 := by
    change ⟪ι ψ, ((M_out - A).comp B) (ι ψ) - (B.comp (M_out - A)) (ι ψ)⟫_ℂ = 0
    rw [inner_sub_right, h1, h2, sub_self]
  exact ⟨h1, h2, h3⟩

/-- Eq. (1.10): variance decomposition `σ(M^out)² = σ(M^out - A)² + σ(A)²` under unbiasedness
(`⟨M^out - A⟩ = 0` and `⟨(M^out - A) A⟩ = 0`). -/
theorem unbiased_variance_split_eq1_10 {M_out A : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    {Φ : H} (hΦ : ‖Φ‖ = 1)
    (hmean : expectVal (M_out - A) Φ = 0)
    (hcross : ⟪Φ, ((M_out - A).comp A) Φ⟫_ℂ = 0) :
    variance M_out Φ = variance (M_out - A) Φ + variance A Φ := by
  have hsplit : M_out = (M_out - A) + A := by abel
  have hMA := sub_isSymmetric hM hA
  have horth : ⟪centeredOp (M_out - A) Φ Φ, centeredOp A Φ Φ⟫_ℂ = 0 := by
    change qCorr (M_out - A) A Φ = 0
    rw [qCorr_eq_inner_comp_sub hMA hΦ, hmean, hcross]
    simp
  have hcent : centeredOp M_out Φ Φ = centeredOp (M_out - A) Φ Φ + centeredOp A Φ Φ := by
    conv_lhs => rw [hsplit]
    rw [centeredOp_add]
    rfl
  unfold variance
  rw [hcent]
  have hnorm : ((‖centeredOp (M_out - A) Φ Φ + centeredOp A Φ Φ‖ ^ 2 : ℝ) : ℂ) =
      ⟪centeredOp (M_out - A) Φ Φ + centeredOp A Φ Φ,
        centeredOp (M_out - A) Φ Φ + centeredOp A Φ Φ⟫_ℂ :=
    (inner_self_eq_ofReal_norm_sq _).symm
  rw [inner_add_left, inner_add_right, inner_add_right, horth,
    inner_self_eq_ofReal_norm_sq, inner_self_eq_ofReal_norm_sq] at hnorm
  have horth2 : ⟪centeredOp A Φ Φ, centeredOp (M_out - A) Φ Φ⟫_ℂ = 0 := by
    rw [← inner_conj_symm, horth, map_zero]
  rw [horth2, add_zero, zero_add, ← Complex.ofReal_add] at hnorm
  exact Complex.ofReal_injective hnorm

/-- Commutator identity underlying Eqs. (2.2) and (2.4):
whenever `[P, Q] = 0`, `[P - A, Q - B] = -[A, B] - [A, Q - B] - [P - A, B]`. -/
theorem commutator_diff_identity {P Q A B : H →L[ℂ] H}
    (hPQ : commutator P Q = 0) :
    commutator (P - A) (Q - B) =
      -commutator A B - commutator A (Q - B) - commutator (P - A) B := by
  ext x
  have hPQx : P (Q x) - Q (P x) = 0 := congrArg (fun T : H →L[ℂ] H => T x) hPQ
  change (P (Q x - B x) - A (Q x - B x)) - (Q (P x - A x) - B (P x - A x)) =
    -(A (B x) - B (A x)) - (A (Q x - B x) - (Q (A x) - B (A x))) -
      ((P (B x) - A (B x)) - B (P x - A x))
  simp only [map_sub]
  have hrew : (P (Q x) - P (B x) - (A (Q x) - A (B x))) -
      (Q (P x) - Q (A x) - (B (P x) - B (A x))) =
      (P (Q x) - Q (P x)) +
      (-(A (B x) - B (A x)) -
        (A (Q x) - A (B x) - (Q (A x) - B (A x))) -
        (P (B x) - A (B x) - (B (P x) - B (A x)))) := by
    abel
  rw [hrew, hPQx, zero_add]

/-- Eqs. (2.1)–(2.2), (1.11), (2.14): under commuting commuting apparatus outputs
`[M^out, N^out] = 0` and unbiasedness (`⟨[M^out - A, B]⟩ = ⟨[A, N^out - B]⟩ = 0`),
Robertson's relation yields `σ(M^out - A) σ(N^out - B) ≥ (1/2) |⟨[A, B]⟩|` and
`ε(A) ε(B) ≥ (1/2) |⟨[A, B]⟩|`. -/
theorem unbiased_error_error_eq2_2 {M_out N_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hN : (N_out : H →ₗ[ℂ] H).IsSymmetric)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hMN : commutator M_out N_out = 0)
    {Φ : H} (hΦ : ‖Φ‖ = 1)
    (huM : ⟪Φ, commutator (M_out - A) B Φ⟫_ℂ = 0)
    (huN : ⟪Φ, commutator A (N_out - B) Φ⟫_ℂ = 0) :
    (1 / 2 : ℝ) * ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤ stdDev (M_out - A) Φ * stdDev (N_out - B) Φ ∧
    (1 / 2 : ℝ) * ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤ rmsErr M_out A Φ * rmsErr N_out B Φ := by
  have hrob := heisenberg_robertson (sub_isSymmetric hM hA) (sub_isSymmetric hN hB) Φ
  have hcomm : ⟪Φ, commutator (M_out - A) (N_out - B) Φ⟫_ℂ = -⟪Φ, commutator A B Φ⟫_ℂ := by
    rw [commutator_diff_identity hMN]
    change ⟪Φ, -commutator A B Φ - commutator A (N_out - B) Φ - commutator (M_out - A) B Φ⟫_ℂ = _
    rw [inner_sub_right, inner_sub_right, inner_neg_right, huM, huN, sub_zero, sub_zero]
  rw [hcomm, norm_neg] at hrob
  refine ⟨hrob, ?_⟩
  have h1 := stdDev_sub_le_rmsErr hM hA hΦ
  have h2 := stdDev_sub_le_rmsErr hN hB hΦ
  exact hrob.trans (mul_le_mul h1 h2 (stdDev_nonneg _ _) (rmsErr_nonneg _ _ _))

/-- Algebraic core of Eq. (1.13): if `c ≥ 0`, `x y ≥ c / 2`, and `u v ≥ c / 2`,
then `(x² + u²) (y² + v²) ≥ c²`, avoiding any division-by-zero singularity. -/
theorem arthurs_kelly_algebra {x y u v c : ℝ} (hc : 0 ≤ c)
    (h1 : c / 2 ≤ x * y) (h2 : c / 2 ≤ u * v) :
    c ^ 2 ≤ (x ^ 2 + u ^ 2) * (y ^ 2 + v ^ 2) := by
  have hcs : (x * y + u * v) ^ 2 ≤ (x ^ 2 + u ^ 2) * (y ^ 2 + v ^ 2) := by
    nlinarith [sq_nonneg (x * v - u * y)]
  have hsum : c ≤ x * y + u * v := by linarith
  nlinarith [hsum, hcs]

/-- Eqs. (1.13) & (2.13): the Arthurs–Kelly joint measurement uncertainty relation
`σ(M^out) σ(N^out) ≥ |⟨[A, B]⟩|` for unbiased joint measurements. -/
theorem arthurs_kelly_eq1_13 {M_out N_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hN : (N_out : H →ₗ[ℂ] H).IsSymmetric)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hMN : commutator M_out N_out = 0)
    {Φ : H} (hΦ : ‖Φ‖ = 1)
    (hmeanM : expectVal (M_out - A) Φ = 0) (hcrossM : ⟪Φ, ((M_out - A).comp A) Φ⟫_ℂ = 0)
    (hmeanN : expectVal (N_out - B) Φ = 0) (hcrossN : ⟪Φ, ((N_out - B).comp B) Φ⟫_ℂ = 0)
    (huM : ⟪Φ, commutator (M_out - A) B Φ⟫_ℂ = 0)
    (huN : ⟪Φ, commutator A (N_out - B) Φ⟫_ℂ = 0) :
    ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤ stdDev M_out Φ * stdDev N_out Φ := by
  have hsplitM := unbiased_variance_split_eq1_10 hM hA hΦ hmeanM hcrossM
  have hsplitN := unbiased_variance_split_eq1_10 hN hB hΦ hmeanN hcrossN
  have hee := (unbiased_error_error_eq2_2 hM hN hA hB hMN hΦ huM huN).1
  have hrob := heisenberg_robertson hA hB Φ
  have hsq : ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ^ 2 ≤ variance M_out Φ * variance N_out Φ := by
    rw [hsplitM, hsplitN, variance_eq_stdDev_sq, variance_eq_stdDev_sq,
      variance_eq_stdDev_sq, variance_eq_stdDev_sq]
    exact arthurs_kelly_algebra (norm_nonneg _) (by linarith) (by linarith)
  rw [variance_eq_stdDev_sq, variance_eq_stdDev_sq, ← mul_pow] at hsq
  have hprod_nn : 0 ≤ stdDev M_out Φ * stdDev N_out Φ :=
    mul_nonneg (stdDev_nonneg _ _) (stdDev_nonneg _ _)
  by_contra hlt
  push Not at hlt
  nlinarith [norm_nonneg ⟪Φ, commutator A B Φ⟫_ℂ, hprod_nn]

/-- Eq. (2.4): triangle-inequality lower bound from Robertson's relation (2.3) when
`[M^out, B^out] = 0` (no unbiasedness required). -/
theorem robertson_triangle_eq2_4 {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hBo : (B_out : H →ₗ[ℂ] H).IsSymmetric)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) (Φ : H) :
    (1 / 2 : ℝ) *
      (‖⟪Φ, commutator A B Φ⟫_ℂ‖
       - ‖⟪Φ, commutator A (B_out - B) Φ⟫_ℂ‖
       - ‖⟪Φ, commutator (M_out - A) B Φ⟫_ℂ‖) ≤
      stdDev (M_out - A) Φ * stdDev (B_out - B) Φ := by
  have hrob := heisenberg_robertson (sub_isSymmetric hM hA) (sub_isSymmetric hBo hB) Φ
  have hid := congrArg (fun T : H →L[ℂ] H => ⟪Φ, T Φ⟫_ℂ)
    (commutator_diff_identity (A := A) (B := B) hMB)
  have hsum : ⟪Φ, commutator A B Φ⟫_ℂ =
      -(⟪Φ, commutator (M_out - A) (B_out - B) Φ⟫_ℂ +
        ⟪Φ, commutator A (B_out - B) Φ⟫_ℂ +
        ⟪Φ, commutator (M_out - A) B Φ⟫_ℂ) := by
    change ⟪Φ, commutator (M_out - A) (B_out - B) Φ⟫_ℂ =
      ⟪Φ, -commutator A B Φ - commutator A (B_out - B) Φ - commutator (M_out - A) B Φ⟫_ℂ at hid
    rw [inner_sub_right, inner_sub_right, inner_neg_right] at hid
    linear_combination hid
  have htri : ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤
      ‖⟪Φ, commutator (M_out - A) (B_out - B) Φ⟫_ℂ‖ +
      ‖⟪Φ, commutator A (B_out - B) Φ⟫_ℂ‖ +
      ‖⟪Φ, commutator (M_out - A) B Φ⟫_ℂ‖ := by
    rw [hsum, norm_neg]
    calc ‖⟪Φ, commutator (M_out - A) (B_out - B) Φ⟫_ℂ +
            ⟪Φ, commutator A (B_out - B) Φ⟫_ℂ +
            ⟪Φ, commutator (M_out - A) B Φ⟫_ℂ‖
        ≤ ‖⟪Φ, commutator (M_out - A) (B_out - B) Φ⟫_ℂ +
            ⟪Φ, commutator A (B_out - B) Φ⟫_ℂ‖ +
          ‖⟪Φ, commutator (M_out - A) B Φ⟫_ℂ‖ := norm_add_le _ _
      _ ≤ ‖⟪Φ, commutator (M_out - A) (B_out - B) Φ⟫_ℂ‖ +
          ‖⟪Φ, commutator A (B_out - B) Φ⟫_ℂ‖ +
          ‖⟪Φ, commutator (M_out - A) B Φ⟫_ℂ‖ := by
          linarith [norm_add_le ⟪Φ, commutator (M_out - A) (B_out - B) Φ⟫_ℂ
            ⟪Φ, commutator A (B_out - B) Φ⟫_ℂ]
  linarith

/-- Eq. (2.6): universally valid standard-deviation form of Ozawa's error–disturbance relation
derived purely from Robertson's relation. -/
theorem universal_ozawa_stdDev_eq2_6 {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hBo : (B_out : H →ₗ[ℂ] H).IsSymmetric)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) (Φ : H) :
    (1 / 2 : ℝ) * ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤
      stdDev (M_out - A) Φ * stdDev (B_out - B) Φ +
      stdDev (M_out - A) Φ * stdDev B Φ +
      stdDev A Φ * stdDev (B_out - B) Φ := by
  have h24 := robertson_triangle_eq2_4 hM hBo hA hB hMB Φ
  have h25a := heisenberg_robertson (sub_isSymmetric hM hA) hB Φ
  have h25b := heisenberg_robertson hA (sub_isSymmetric hBo hB) Φ
  linarith

/-- Eq. (2.7): universally valid factored standard-deviation uncertainty relation
`{σ(M^out - A) + σ(A)} {σ(B^out - B) + σ(B)} ≥ |⟨[A, B]⟩|`. -/
theorem universal_factored_stdDev_eq2_7 {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hBo : (B_out : H →ₗ[ℂ] H).IsSymmetric)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) (Φ : H) :
    ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤
      (stdDev (M_out - A) Φ + stdDev A Φ) * (stdDev (B_out - B) Φ + stdDev B Φ) := by
  have h26 := universal_ozawa_stdDev_eq2_6 hM hBo hA hB hMB Φ
  have hrob := heisenberg_robertson hA hB Φ
  linarith

/-- Eqs. (1.17) & (2.10): universally valid Ozawa error–disturbance relation
`ε(A) η(B) + σ(A) η(B) + ε(A) σ(B) ≥ (1/2) |⟨[A, B]⟩|`. -/
theorem universal_ozawa_eq2_10 {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hBo : (B_out : H →ₗ[ℂ] H).IsSymmetric)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) {Φ : H} (hΦ : ‖Φ‖ = 1) :
    (1 / 2 : ℝ) * ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤
      rmsErr M_out A Φ * rmsDisturb B_out B Φ +
      stdDev A Φ * rmsDisturb B_out B Φ +
      rmsErr M_out A Φ * stdDev B Φ := by
  have h26 := universal_ozawa_stdDev_eq2_6 hM hBo hA hB hMB Φ
  have hE := stdDev_sub_le_rmsErr hM hA hΦ
  have hD := stdDev_sub_le_rmsDisturb hBo hB hΦ
  have h1 : stdDev (M_out - A) Φ * stdDev (B_out - B) Φ ≤
      rmsErr M_out A Φ * rmsDisturb B_out B Φ :=
    mul_le_mul hE hD (stdDev_nonneg _ _) (rmsErr_nonneg _ _ _)
  have h2 : stdDev (M_out - A) Φ * stdDev B Φ ≤ rmsErr M_out A Φ * stdDev B Φ :=
    mul_le_mul_of_nonneg_right hE (stdDev_nonneg _ _)
  have h3 : stdDev A Φ * stdDev (B_out - B) Φ ≤ stdDev A Φ * rmsDisturb B_out B Φ :=
    mul_le_mul_of_nonneg_left hD (stdDev_nonneg _ _)
  linarith

/-- Eqs. (2.11) & (2.17)–(2.18): Fujikawa's universally valid Heisenberg uncertainty relation
`ε̄(A) η̄(B) = (ε(A) + σ(A)) (η(B) + σ(B)) ≥ |⟨[A, B]⟩|`. -/
theorem universal_heisenberg_fujikawa_eq2_11 {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hBo : (B_out : H →ₗ[ℂ] H).IsSymmetric)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) {Φ : H} (hΦ : ‖Φ‖ = 1) :
    ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤ inaccuracy M_out A Φ * fluctuation B_out B Φ := by
  have h210 := universal_ozawa_eq2_10 hM hBo hA hB hMB hΦ
  have hrob := heisenberg_robertson hA hB Φ
  unfold inaccuracy fluctuation
  linarith

/-- Eqs. (2.8) & (2.12): conditionally valid naive Heisenberg error–disturbance relation
under unbiased measurement and unbiased disturbance. -/
theorem conditional_naive_edr_eq2_12 {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hBo : (B_out : H →ₗ[ℂ] H).IsSymmetric)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) {Φ : H} (hΦ : ‖Φ‖ = 1)
    (huM : ⟪Φ, commutator (M_out - A) B Φ⟫_ℂ = 0)
    (huB : ⟪Φ, commutator A (B_out - B) Φ⟫_ℂ = 0) :
    (1 / 2 : ℝ) * ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤ stdDev (M_out - A) Φ * stdDev (B_out - B) Φ ∧
    (1 / 2 : ℝ) * ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤ rmsErr M_out A Φ * rmsDisturb B_out B Φ :=
  unbiased_error_error_eq2_2 hM hBo hA hB hMB hΦ huM huB

/-- Eq. (2.20): comparison between Fujikawa's universal relation (2.11) and the modified
Arthurs–Kelly relation (2.19):
`ε̄(A) η̄(B) ≥ √(ε(A)² + σ(A)²) √(η(B)² + σ(B)²)`, which equals `σ(M^out) σ(B^out)` under
unbiasedness. -/
theorem modified_ak_le_fujikawa_eq2_20 (M_out B_out A B : H →L[ℂ] H) (Φ : H) :
    Real.sqrt ((rmsErr M_out A Φ) ^ 2 + variance A Φ) *
      Real.sqrt ((rmsDisturb B_out B Φ) ^ 2 + variance B Φ) ≤
      inaccuracy M_out A Φ * fluctuation B_out B Φ := by
  have h1 : Real.sqrt ((rmsErr M_out A Φ) ^ 2 + variance A Φ) ≤ inaccuracy M_out A Φ := by
    unfold inaccuracy
    rw [variance_eq_stdDev_sq]
    have hnn : 0 ≤ rmsErr M_out A Φ + stdDev A Φ :=
      add_nonneg (rmsErr_nonneg _ _ _) (stdDev_nonneg _ _)
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    nlinarith [rmsErr_nonneg M_out A Φ, stdDev_nonneg A Φ]
  have h2 : Real.sqrt ((rmsDisturb B_out B Φ) ^ 2 + variance B Φ) ≤ fluctuation B_out B Φ := by
    unfold fluctuation
    rw [variance_eq_stdDev_sq]
    have hnn : 0 ≤ rmsDisturb B_out B Φ + stdDev B Φ :=
      add_nonneg (rmsDisturb_nonneg _ _ _) (stdDev_nonneg _ _)
    rw [← Real.sqrt_sq hnn]
    apply Real.sqrt_le_sqrt
    nlinarith [rmsDisturb_nonneg B_out B Φ, stdDev_nonneg B Φ]
  exact mul_le_mul h1 h2 (Real.sqrt_nonneg _)
    (add_nonneg (rmsErr_nonneg _ _ _) (stdDev_nonneg _ _))

/-- Eq. (2.19): conditional modified Arthurs–Kelly error–disturbance relation under unbiased
measurement and unbiased disturbance. -/
theorem modified_arthurs_kelly_eq2_19 {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hBo : (B_out : H →ₗ[ℂ] H).IsSymmetric)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) {Φ : H} (hΦ : ‖Φ‖ = 1)
    (hmeanM : expectVal (M_out - A) Φ = 0) (hcrossM : ⟪Φ, ((M_out - A).comp A) Φ⟫_ℂ = 0)
    (hmeanB : expectVal (B_out - B) Φ = 0) (hcrossB : ⟪Φ, ((B_out - B).comp B) Φ⟫_ℂ = 0)
    (huM : ⟪Φ, commutator (M_out - A) B Φ⟫_ℂ = 0)
    (huB : ⟪Φ, commutator A (B_out - B) Φ⟫_ℂ = 0) :
    ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤ stdDev M_out Φ * stdDev B_out Φ :=
  arthurs_kelly_eq1_13 hM hBo hA hB hMB hΦ hmeanM hcrossM hmeanB hcrossB huM huB

/-- Eq. (2.16) & Sec. 2 p. 7: for a precise measurement (`ε(A) = 0`), we have
`M^out Φ = A Φ`, `σ(M^out) = σ(A)`, and `ε(A) η(B) = 0` regardless of `|⟨[A, B]⟩|`. -/
theorem precise_measurement_properties_eq2_16 {M_out B_out A B : H →L[ℂ] H} {Φ : H}
    (hprec : rmsErr M_out A Φ = 0) :
    M_out Φ = A Φ ∧
    stdDev M_out Φ = stdDev A Φ ∧
    rmsErr M_out A Φ * rmsDisturb B_out B Φ = 0 := by
  have hsub : (M_out - A) Φ = 0 := norm_eq_zero.mp hprec
  have hMA : M_out Φ = A Φ := sub_eq_zero.mp hsub
  have hexp : expectVal M_out Φ = expectVal A Φ := by
    unfold expectVal; rw [hMA]
  have hstd : stdDev M_out Φ = stdDev A Φ := by
    unfold stdDev centeredOp
    change ‖M_out Φ - (expectVal M_out Φ : ℂ) • Φ‖ = ‖A Φ - (expectVal A Φ : ℂ) • Φ‖
    rw [hMA, hexp]
  exact ⟨hMA, hstd, by rw [hprec, zero_mul]⟩

/-- Sec. 1 (Erhart et al.) & Eq. (2.16) spin witness: for `A = σ_x`, `B = σ_y`, and `|+z⟩`
on `ℂ²`, a precise measurement `M^out = A` (with any bounded `B^out`) violates the naive
Heisenberg error–disturbance relation (1.14)/(2.15) since `ε(A) η(B) = 0 < 1 = (1/2) |⟨[σ_x, σ_y]⟩|`. -/
theorem spin_witness_violates_naive_edr :
    ∃ (A B M_out B_out : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (Φ : EuclideanSpace ℂ (Fin 2)),
      (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric ∧
      (B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric ∧
      ‖Φ‖ = 1 ∧
      rmsErr M_out A Φ * rmsDisturb B_out B Φ < (1 / 2 : ℝ) * ‖⟪Φ, commutator A B Φ⟫_ℂ‖ := by
  let σxLin : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![v 1, v 0]
      map_add' := fun u v => by ext i; fin_cases i <;> simp
      map_smul' := fun c v => by ext i; fin_cases i <;> simp }
  let σyLin : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) :=
    { toFun := fun v => WithLp.toLp 2 ![-Complex.I * v 1, Complex.I * v 0]
      map_add' := fun u v => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c v => by
        ext i; fin_cases i <;> simp <;> ring }
  let A : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := σxLin.toContinuousLinearMap
  let B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := σyLin.toContinuousLinearMap
  let Φ : EuclideanSpace ℂ (Fin 2) := WithLp.toLp 2 ![(1 : ℂ), 0]
  have hA : (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric := by
    intro x y
    simp [A, σxLin, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    ring
  have hB : (B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric := by
    intro x y
    simp [B, σyLin, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
      Complex.conj_I]
    ring
  have hΦ : ‖Φ‖ = 1 := by
    have hsq : ‖Φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [Φ, Fin.sum_univ_two]
    nlinarith [norm_nonneg Φ]
  have hcomm : ⟪Φ, commutator A B Φ⟫_ℂ = 2 * Complex.I := by
    change ⟪Φ, A (B Φ) - B (A Φ)⟫_ℂ = 2 * Complex.I
    simp [A, B, σxLin, σyLin, Φ, EuclideanSpace.inner_eq_star_dotProduct, dotProduct,
      Fin.sum_univ_two]
    ring
  refine ⟨A, B, A, B, Φ, hA, hB, hΦ, ?_⟩
  rw [hcomm]
  have hzero : rmsErr A A Φ = 0 := by simp [rmsErr]
  rw [hzero, zero_mul, norm_mul, Complex.norm_I]
  norm_num

/-- Sec. 3 Eqs. (3.2)–(3.5): algebraic inconsistency of precise measurement of `A` and unbiased
measurement of `B`. If `[M^out, N^out] = 0`, `ε(A) = 0` (precise measurement `M^out Φ = A Φ`),
and `⟨[A, N^out - B]⟩ = 0` (from Eq. 1.8 unbiasedness of `N^out`), then necessarily
`⟨[A, B]⟩ = 0`. -/
theorem precise_unbiased_joint_inconsistency_eq3_5 {M_out N_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    (hMN : commutator M_out N_out = 0) {Φ : H}
    (hprec : rmsErr M_out A Φ = 0)
    (hunbN : ⟪Φ, commutator A (N_out - B) Φ⟫_ℂ = 0) :
    ⟪Φ, commutator A B Φ⟫_ℂ = 0 := by
  have hMA : M_out Φ = A Φ := (precise_measurement_properties_eq2_16 (B_out := N_out) (B := B) hprec).1
  have h1 : ⟪Φ, commutator M_out N_out Φ⟫_ℂ = ⟪Φ, commutator A N_out Φ⟫_ℂ := by
    change ⟪Φ, M_out (N_out Φ) - N_out (M_out Φ)⟫_ℂ = ⟪Φ, A (N_out Φ) - N_out (A Φ)⟫_ℂ
    rw [inner_sub_right, inner_sub_right, hMA,
      ← isSymmetric_inner hM Φ (N_out Φ), ← isSymmetric_inner hA Φ (N_out Φ), hMA]
  have h0 : ⟪Φ, commutator M_out N_out Φ⟫_ℂ = 0 := by rw [hMN]; simp
  have h2 : ⟪Φ, commutator A N_out Φ⟫_ℂ =
      ⟪Φ, commutator A (N_out - B) Φ⟫_ℂ + ⟪Φ, commutator A B Φ⟫_ℂ := by
    have hsplit : commutator A N_out = commutator A (N_out - B) + commutator A B := by
      ext x
      change A (N_out x) - N_out (A x) =
        (A (N_out x - B x) - (N_out (A x) - B (A x))) + (A (B x) - B (A x))
      rw [map_sub]
      abel
    rw [hsplit]
    exact inner_add_right _ _ _
  rw [h0] at h1
  rw [hunbN, zero_add] at h2
  exact (h1.trans h2).symm

/-- Corollary of Eq. (3.5): whenever `⟨[A, B]⟩ ≠ 0`, no commuting symmetric operators
`(M^out, N^out)` can simultaneously realize precise measurement of `A` and unbiased
measurement of `B`. -/
theorem no_precise_and_unbiased_joint {M_out N_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    (hMN : commutator M_out N_out = 0) {Φ : H}
    (hneq : ⟪Φ, commutator A B Φ⟫_ℂ ≠ 0) :
    ¬ (rmsErr M_out A Φ = 0 ∧ ⟪Φ, commutator A (N_out - B) Φ⟫_ℂ = 0) :=
  fun ⟨hprec, hunb⟩ => hneq (precise_unbiased_joint_inconsistency_eq3_5 hM hA hMN hprec hunb)

/-- Sec. 3 Eq. (3.6): algebraic inconsistency of precise measurement of `A` and unbiased
disturbance of `B`. If `[M^out, B^out] = 0`, `ε(A) = 0`, and `⟨[A, B^out - B]⟩ = 0`, then
necessarily `⟨[A, B]⟩ = 0`. -/
theorem precise_unbiased_disturb_inconsistency_eq3_6 {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) {Φ : H}
    (hprec : rmsErr M_out A Φ = 0)
    (hunbB : ⟪Φ, commutator A (B_out - B) Φ⟫_ℂ = 0) :
    ⟪Φ, commutator A B Φ⟫_ℂ = 0 :=
  precise_unbiased_joint_inconsistency_eq3_5 hM hA hMB hprec hunbB

/-- Corollary of Eq. (3.6): whenever `⟨[A, B]⟩ ≠ 0`, precise measurement of `A` is
algebraically incompatible with unbiased disturbance of `B`. -/
theorem no_precise_and_unbiased_disturb {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) {Φ : H}
    (hneq : ⟪Φ, commutator A B Φ⟫_ℂ ≠ 0) :
    ¬ (rmsErr M_out A Φ = 0 ∧ ⟪Φ, commutator A (B_out - B) Φ⟫_ℂ = 0) :=
  fun ⟨hprec, hunb⟩ => hneq (precise_unbiased_disturb_inconsistency_eq3_6 hM hA hMB hprec hunb)

end QatlibQuantumInformation.Papers.HeisRevisit14
