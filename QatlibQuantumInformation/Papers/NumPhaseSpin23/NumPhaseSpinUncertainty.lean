module

public import QatlibQuantumInformation.Papers.QFIVariance22.QFIVarianceUR

/-!
# Number-phase uncertainty relations and bipartite entanglement detection in spin ensembles

Formalization of the core uncertainty relations of:
Giuseppe Vitagliano, Matteo Fadel, Iagoba Apellaniz, Matthias Kleinmann, Bernd Lücke,
Carsten Klempt, and Géza Tóth, "Number-phase uncertainty relations and bipartite entanglement
detection in spin ensembles", Quantum 7, 914 (2023), arXiv:2104.05663v3.

## Main results

- **Eq. (20)**: Heisenberg–Robertson `(∆A)²_ϱ(∆B)²_ϱ ≥ (1/4)⟨C⟩²_ϱ`, `C = i[A,B]`, for an arbitrary
  (mixed) state (`heisenberg_robertson_eq20`).
- **Eq. (21)**: for a fluctuating-particle-number ensemble `{p_k, ϱ_k}` with average `ϱ`,
  `(∆A)²(∆B)² ≥ (Σ_k p_k(∆A)²_k)(Σ_k p_k(∆B)²_k) ≥ (1/4)(Σ_k p_k|⟨C⟩_k|)² ≥ (1/4)⟨C⟩²`
  (`heisenberg_ensemble_eq21`); the middle step is the weighted Cauchy–Schwarz inequality (22)
  (`weighted_cs_sqrt_appendixA` of `QFIVariance22`).
- **Eqs. (23)–(24)**: the angular-momentum Heisenberg relations and their sum
  (`heisenberg_angular_eq23`, `heisenberg_angular_sum_eq24`).
- **Eq. (12) / Observation 1**: `[(∆J_z)² + 1/4] · [(∆J_x)² + (∆J_y)²] ≥ (1/4)(⟨J_x²⟩ + ⟨J_y²⟩)`
  (`number_phase_eq12`). The inequality is the product form that follows from Eq. (24) by adding
  `[(∆J_x)² + (∆J_y)²]/4` to both sides; the sum form `(∆J_z)² + (1/4)[(∆J_x)² + (∆J_y)²] ≥ ...`
  fails for spin `j ≥ 5/2` states polarized along `x`.
- **Eqs. (32), (35), (36), (13) / Observation 2**: for any decomposition (local hidden state model)
  and inferred variances bounded by Eq. (32), `[(∆inf J_z)² + 1/4](∆inf J_x)² + (∆inf J_y)²) ...`
  is lower bounded by `(Σ_λ p_λ L_λ)² / (4 M)` with `L_λ = ⟨J_x² + J_y²⟩_λ ≤ M`
  (`steering_chain_eq35`, `sqrt_sum_lower_bound_eq36`).
- **Eq. (40)**: the variance `[∆(A + gB)]²` is a quadratic polynomial in the gain `g` with optimal
  value `varA - covSym²/varB` (`genVar_add_smul_real`, `optimal_gain_eq40`).
- **Eqs. (52)–(54)**: linearization `αx² + βy² ≥ 2c√(αβ)` of `x²y² ≥ c²`
  (`linearize_eq52_eq53`, `linearized_eq54`).
- **Example**: the spin-`1/2` triple `J_l = σ_l/2` (`spinHalf`); the fully polarized state
  saturates Eq. (12) (`polarized_saturates_eq12`).

## Scope note

Observations 3–6 (entanglement criteria (18), (43), (47) for separable states of bipartite systems,
which need the separable-state machinery and Eq. (44) of Giovannetti et al.) are not formalized.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.NumPhaseSpin23

open QatlibQuantumInformation.Papers.GenMandelTamm96
open QatlibQuantumInformation.Papers.QFIVariance22
open scoped BigOperators ComplexOrder Matrix

variable {d : Type} [Fintype d] [DecidableEq d]

/-! ### Expectation values over decompositions -/

/-- Real expectation value `⟨A⟩_ϱ`. -/
def mean (ρ : MState d) (A : Matrix d d ℂ) : ℝ := (expC ρ A).re

/-- Second moment `⟨A²⟩_ϱ`. -/
def secondMoment (ρ : MState d) (A : Matrix d d ℂ) : ℝ := (expC ρ (A * A)).re

theorem expC_deco (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ) (X : Matrix d d ℂ) :
    expC ρ X = ∑ k, D.prob k * expC (D.state k) X := by
  rw [expC, ← D.mix, Matrix.sum_mul, Matrix.trace_sum]
  exact Finset.sum_congr rfl fun k _ => by
    rw [expC, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]

theorem mean_deco (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ) (X : Matrix d d ℂ) :
    mean ρ X = ∑ k, D.prob k * mean (D.state k) X := by
  rw [mean, expC_deco ρ D X]
  simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, mean]

theorem expC_neg (ρ : MState d) (A : Matrix d d ℂ) : expC ρ (-A) = -(expC ρ A) := by
  simp only [expC, Matrix.mul_neg, Matrix.trace_neg]

theorem mean_neg (ρ : MState d) (A : Matrix d d ℂ) : mean ρ (-A) = -(mean ρ A) := by
  simp only [mean, expC_neg, Complex.neg_re]

private theorem trace_cycle (ρ : MState d) (X Y : Matrix d d ℂ) :
    (ρ.m * (X * Y)).trace = (Y * ρ.m * X).trace := by
  rw [Matrix.trace_mul_comm ρ.m (X * Y), Matrix.mul_assoc, Matrix.trace_mul_comm (Y * ρ.m) X]

theorem secondMoment_nonneg (ρ : MState d) {A : Matrix d d ℂ} (hA : Aᴴ = A) :
    0 ≤ secondMoment ρ A := by
  rw [secondMoment, expC, trace_cycle ρ A A,
    show A * ρ.m * A = Aᴴ * ρ.m * A from by rw [hA]]
  exact rho_weighted_norm_nonneg ρ A

/-! ### Eqs. (20)–(22): Heisenberg–Robertson for fluctuating particle number -/

theorem commExp_of_comm {ρ : MState d} {A B C : Matrix d d ℂ}
    (h : A * B - B * A = Complex.I • C) : commExp ρ A B = -mean ρ C := by
  rw [commExp, h, smul_smul, Complex.I_mul_I, neg_one_smul, Matrix.mul_neg, Matrix.trace_neg,
    Complex.neg_re, mean, expC]

/-- **Eq. (20)**: Heisenberg–Robertson `(∆A)²_ϱ(∆B)²_ϱ ≥ (1/4)⟨C⟩²_ϱ` for any state. -/
theorem heisenberg_robertson_eq20 (ρ : MState d) {A B : Matrix d d ℂ} (hA : Aᴴ = A)
    (hB : Bᴴ = B) :
    (1 / 4 : ℝ) * commExp ρ A B ^ 2 ≤ genVar ρ A * genVar ρ B := by
  have h1 := improved_heisenberg_robertson_eq38 ρ hA hB
  have h2 := mul_le_mul_of_nonneg_left (qfi_le_four_var_eq8 ρ hB) (genVar_nonneg ρ hA)
  nlinarith

/-- **Eq. (21)**: chain of uncertainty relations for an ensemble `{p_k, ϱ_k}` with average `ϱ`
(fluctuating particle number):
`(∆A)²(∆B)² ≥ (Σ_k p_k(∆A)²_k)(Σ_k p_k(∆B)²_k) ≥ (1/4)(Σ_k p_k|⟨C⟩_k|)² ≥ (1/4)⟨C⟩²`,
using concavity of the variance, Eq. (22) and the triangle inequality. -/
theorem heisenberg_ensemble_eq21 (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (∑ k, D.prob k * genVar (D.state k) A) * (∑ k, D.prob k * genVar (D.state k) B) ≤
      genVar ρ A * genVar ρ B ∧
    (1 / 4 : ℝ) * (∑ k, D.prob k * |commExp (D.state k) A B|) ^ 2 ≤
      (∑ k, D.prob k * genVar (D.state k) A) * (∑ k, D.prob k * genVar (D.state k) B) ∧
    (1 / 4 : ℝ) * commExp ρ A B ^ 2 ≤
      (1 / 4 : ℝ) * (∑ k, D.prob k * |commExp (D.state k) A B|) ^ 2 := by
  have hAk : ∀ k, 0 ≤ genVar (D.state k) A := fun k => genVar_nonneg _ hA
  have hBk : ∀ k, 0 ≤ genVar (D.state k) B := fun k => genVar_nonneg _ hB
  refine ⟨mul_le_mul (genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix A hA)
    (genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix B hB)
    (Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (hBk k)) (genVar_nonneg ρ hA), ?_,
    ?_⟩
  · have hsqrt : ∀ k, |commExp (D.state k) A B| / 2 ≤
        Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) := by
      intro k
      have hle : (|commExp (D.state k) A B| / 2) ^ 2 ≤
          genVar (D.state k) A * genVar (D.state k) B := by
        rw [div_pow, sq_abs]
        have := heisenberg_robertson_eq20 (D.state k) hA hB
        nlinarith
      exact (Real.le_sqrt (div_nonneg (abs_nonneg _) (by norm_num))
        (mul_nonneg (hAk k) (hBk k))).mpr hle
    have hcs := weighted_cs_sqrt_appendixA D.prob (fun k => genVar (D.state k) A)
      (fun k => genVar (D.state k) B) D.prob_nonneg hAk hBk
    have h1 : (∑ k, D.prob k * (|commExp (D.state k) A B| / 2)) ≤
        ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) :=
      Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hsqrt k) (D.prob_nonneg k)
    have hsum : (∑ k, D.prob k * (|commExp (D.state k) A B| / 2)) =
        (∑ k, D.prob k * |commExp (D.state k) A B|) / 2 := by
      rw [Finset.sum_div]
      exact Finset.sum_congr rfl fun k _ => by ring
    rw [hsum] at h1
    have hnonneg : 0 ≤ (∑ k, D.prob k * |commExp (D.state k) A B|) / 2 :=
      div_nonneg (Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (abs_nonneg _))
        (by norm_num)
    have h2 := pow_le_pow_left₀ hnonneg h1 2
    rw [div_pow] at h2
    nlinarith
  · have hcomm : commExp ρ A B = ∑ k, D.prob k * commExp (D.state k) A B := by
      have h := mean_deco ρ D (Complex.I • (A * B - B * A))
      exact h
    have habs : ∀ k, |D.prob k * commExp (D.state k) A B| =
        D.prob k * |commExp (D.state k) A B| := by
      intro k
      rw [abs_mul, abs_of_nonneg (D.prob_nonneg k)]
    have htri := Finset.abs_sum_le_sum_abs (s := Finset.univ)
      (fun k => D.prob k * commExp (D.state k) A B)
    simp only [habs] at htri
    rw [← hcomm] at htri
    have hsq := sq_le_sq₀ (abs_nonneg _)
      (Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (abs_nonneg _)) |>.mpr htri
    have hsq' : commExp ρ A B ^ 2 ≤ (∑ k, D.prob k * |commExp (D.state k) A B|) ^ 2 := by
      rw [← sq_abs]
      exact hsq
    nlinarith

/-! ### Angular momentum: Eqs. (23), (24), (12) -/

/-- A triple of Hermitian operators with the angular-momentum commutation relations
`[J_z, J_x] = i J_y`, `[J_z, J_y] = -i J_x` (in units `ħ = 1`). -/
structure AngMomTriple (d : Type) [Fintype d] [DecidableEq d] where
  Jx : Matrix d d ℂ
  Jy : Matrix d d ℂ
  Jz : Matrix d d ℂ
  hx : Jxᴴ = Jx
  hy : Jyᴴ = Jy
  hz : Jzᴴ = Jz
  comm_zx : Jz * Jx - Jx * Jz = Complex.I • Jy
  comm_zy : Jz * Jy - Jy * Jz = -(Complex.I • Jx)

theorem commExp_zy (ρ : MState d) (J : AngMomTriple d) : commExp ρ J.Jz J.Jy = mean ρ J.Jx := by
  have h' : J.Jz * J.Jy - J.Jy * J.Jz = Complex.I • (-(J.Jx)) := by
    rw [J.comm_zy, ← smul_neg]
  rw [commExp_of_comm h', mean_neg, neg_neg]

/-- **Eq. (23)**: `(∆J_z)²(∆J_x)² ≥ (1/4)⟨J_y⟩²` and `(∆J_z)²(∆J_y)² ≥ (1/4)⟨J_x⟩²`. -/
theorem heisenberg_angular_eq23 (ρ : MState d) (J : AngMomTriple d) :
    (1 / 4 : ℝ) * mean ρ J.Jy ^ 2 ≤ genVar ρ J.Jz * genVar ρ J.Jx ∧
      (1 / 4 : ℝ) * mean ρ J.Jx ^ 2 ≤ genVar ρ J.Jz * genVar ρ J.Jy := by
  have h1 := heisenberg_robertson_eq20 ρ J.hz J.hx
  have h2 := heisenberg_robertson_eq20 ρ J.hz J.hy
  rw [commExp_of_comm J.comm_zx, neg_sq] at h1
  rw [commExp_zy ρ J] at h2
  exact ⟨h1, h2⟩

/-- **Eq. (24)**: `(∆J_z)²[(∆J_x)² + (∆J_y)²] ≥ (1/4)(⟨J_x⟩² + ⟨J_y⟩²)`. -/
theorem heisenberg_angular_sum_eq24 (ρ : MState d) (J : AngMomTriple d) :
    (1 / 4 : ℝ) * (mean ρ J.Jx ^ 2 + mean ρ J.Jy ^ 2) ≤
      genVar ρ J.Jz * (genVar ρ J.Jx + genVar ρ J.Jy) := by
  obtain ⟨h1, h2⟩ := heisenberg_angular_eq23 ρ J
  nlinarith

theorem genVar_add_mean_sq (ρ : MState d) {A : Matrix d d ℂ} (hA : Aᴴ = A) :
    genVar ρ A + mean ρ A ^ 2 = secondMoment ρ A := by
  rw [genVar_eq_expC ρ hA, mean, secondMoment]
  ring

/-- **Eq. (12) / Observation 1**: number-phase-like uncertainty relation
`[(∆J_z)² + 1/4] [(∆J_x)² + (∆J_y)²] ≥ (1/4)(⟨J_x²⟩ + ⟨J_y²⟩)`, valid for any state including
fluctuating particle number. -/
theorem number_phase_eq12 (ρ : MState d) (J : AngMomTriple d) :
    (genVar ρ J.Jz + 1 / 4) * (genVar ρ J.Jx + genVar ρ J.Jy) ≥
      (1 / 4 : ℝ) * (secondMoment ρ J.Jx + secondMoment ρ J.Jy) := by
  have h := heisenberg_angular_sum_eq24 ρ J
  have hx := genVar_add_mean_sq ρ J.hx
  have hy := genVar_add_mean_sq ρ J.hy
  nlinarith

/-! ### Eqs. (36), (35), (13): steering bound for local hidden state models -/

/-- **Eq. (36)** (division-free form): for `0 ≤ x_k ≤ M`,
`√M · Σ_k p_k √x_k ≥ Σ_k p_k x_k`. -/
theorem sqrt_sum_lower_bound_eq36 {ι : Type} [Fintype ι] (p x : ι → ℝ) (hp : ∀ k, 0 ≤ p k)
    (hx : ∀ k, 0 ≤ x k) {M : ℝ} (hmax : ∀ k, x k ≤ M) :
    Real.sqrt M * (∑ k, p k * Real.sqrt (x k)) ≥ ∑ k, p k * x k := by
  have h1 : Real.sqrt M * (∑ k, p k * Real.sqrt (x k)) =
      ∑ k, p k * (Real.sqrt M * Real.sqrt (x k)) := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => by ring
  rw [h1]
  refine Finset.sum_le_sum fun k _ => ?_
  have hk : Real.sqrt (x k) ≤ Real.sqrt M := Real.sqrt_le_sqrt (hmax k)
  have h2 : Real.sqrt (x k) * Real.sqrt (x k) ≤ Real.sqrt M * Real.sqrt (x k) :=
    mul_le_mul_of_nonneg_right hk (Real.sqrt_nonneg (x k))
  rw [Real.mul_self_sqrt (hx k)] at h2
  exact mul_le_mul_of_nonneg_left h2 (hp k)

/-- **Eqs. (32), (35), (13) / Observation 2**: let `{p_k, ϱ_k}` be a decomposition (a local hidden
state model) and let the inferred variances satisfy Eq. (32), i.e.
`(∆inf J_z)² ≥ Σ_k p_k (∆J_z)²_k` and `(∆inf J_x)² + (∆inf J_y)² ≥ Σ_k p_k [(∆J_x)²_k + (∆J_y)²_k]`.
If `⟨J_x² + J_y²⟩_k ≤ M` for all `k`, then
`[(∆inf J_z)² + 1/4] · [(∆inf J_x)² + (∆inf J_y)²] · 4M ≥ (Σ_k p_k ⟨J_x² + J_y²⟩_k)²`;
a state violating this is steerable. -/
theorem steering_chain_eq35 (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    (J : AngMomTriple d) {Iz Ixy : ℝ}
    (hIz : ∑ k, D.prob k * genVar (D.state k) J.Jz ≤ Iz)
    (hIxy : ∑ k, D.prob k * (genVar (D.state k) J.Jx + genVar (D.state k) J.Jy) ≤ Ixy)
    {M : ℝ} (hM : 0 ≤ M)
    (hmax : ∀ k, secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy ≤ M) :
    (Iz + 1 / 4) * Ixy * (4 * M) ≥
      (∑ k, D.prob k * (secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy)) ^ 2 := by
  have hv0 : ∀ k, 0 ≤ genVar (D.state k) J.Jz := fun k => genVar_nonneg _ J.hz
  have hW0 : ∀ k, 0 ≤ genVar (D.state k) J.Jx + genVar (D.state k) J.Jy :=
    fun k => add_nonneg (genVar_nonneg _ J.hx) (genVar_nonneg _ J.hy)
  have hL0 : ∀ k, 0 ≤ secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy :=
    fun k => add_nonneg (secondMoment_nonneg _ J.hx) (secondMoment_nonneg _ J.hy)
  have hS1 : 0 ≤ ∑ k, D.prob k * genVar (D.state k) J.Jz :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (hv0 k)
  have hS2 : 0 ≤ ∑ k, D.prob k * (genVar (D.state k) J.Jx + genVar (D.state k) J.Jy) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (hW0 k)
  have step1 : ((∑ k, D.prob k * genVar (D.state k) J.Jz) + 1 / 4) *
      (∑ k, D.prob k * (genVar (D.state k) J.Jx + genVar (D.state k) J.Jy)) ≤
      (Iz + 1 / 4) * Ixy :=
    mul_le_mul (by linarith) hIxy (by linarith) (by linarith)
  have hsumA : ∑ k, D.prob k * (4 * (genVar (D.state k) J.Jz + 1 / 4)) =
      4 * ((∑ k, D.prob k * genVar (D.state k) J.Jz) + 1 / 4) := by
    calc ∑ k, D.prob k * (4 * (genVar (D.state k) J.Jz + 1 / 4))
        = ∑ k, (4 * (D.prob k * genVar (D.state k) J.Jz) + D.prob k) :=
          Finset.sum_congr rfl fun k _ => by ring
      _ = 4 * (∑ k, D.prob k * genVar (D.state k) J.Jz) + ∑ k, D.prob k := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = 4 * ((∑ k, D.prob k * genVar (D.state k) J.Jz) + 1 / 4) := by
          rw [D.prob_sum]
          ring
  have hcsA := weighted_cs_sqrt_appendixA D.prob
    (fun k => 4 * (genVar (D.state k) J.Jz + 1 / 4))
    (fun k => genVar (D.state k) J.Jx + genVar (D.state k) J.Jy)
    D.prob_nonneg (fun k => mul_nonneg (by norm_num) (add_nonneg (hv0 k) (by norm_num))) hW0
  have hpt : ∀ k, Real.sqrt (secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy) ≤
      Real.sqrt (4 * (genVar (D.state k) J.Jz + 1 / 4) *
        (genVar (D.state k) J.Jx + genVar (D.state k) J.Jy)) := by
    intro k
    refine Real.sqrt_le_sqrt ?_
    have := number_phase_eq12 (D.state k) J
    nlinarith
  have hsum1 : (∑ k, D.prob k *
        Real.sqrt (secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy)) ≤
      ∑ k, D.prob k * Real.sqrt (4 * (genVar (D.state k) J.Jz + 1 / 4) *
        (genVar (D.state k) J.Jx + genVar (D.state k) J.Jy)) :=
    Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt k) (D.prob_nonneg k)
  have h36 := sqrt_sum_lower_bound_eq36 D.prob
    (fun k => secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy)
    D.prob_nonneg hL0 hmax
  have hsqM : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
  have hT1 : 0 ≤ ∑ k, D.prob k * Real.sqrt (4 * (genVar (D.state k) J.Jz + 1 / 4) *
      (genVar (D.state k) J.Jx + genVar (D.state k) J.Jy)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (Real.sqrt_nonneg _)
  have hLsum : 0 ≤ ∑ k, D.prob k *
      (secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (hL0 k)
  have hchain : (∑ k, D.prob k *
      (secondMoment (D.state k) J.Jx + secondMoment (D.state k) J.Jy)) ≤
      Real.sqrt M * (∑ k, D.prob k * Real.sqrt (4 * (genVar (D.state k) J.Jz + 1 / 4) *
        (genVar (D.state k) J.Jx + genVar (D.state k) J.Jy))) :=
    h36.trans (mul_le_mul_of_nonneg_left hsum1 hsqM)
  have hsq := sq_le_sq₀ hLsum (mul_nonneg hsqM hT1) |>.mpr hchain
  rw [mul_pow, Real.sq_sqrt hM] at hsq
  have hscaled := mul_le_mul_of_nonneg_left hcsA hM
  rw [hsumA] at hscaled
  have hstep := mul_le_mul_of_nonneg_left step1 (mul_nonneg (by norm_num : (0 : ℝ) ≤ 4) hM)
  nlinarith

/-- The average second moment `⟨J_x² + J_y²⟩_ϱ` of the decomposition (`L_{ϱ^a}` in Eq. (33)). -/
theorem secondMoment_deco (ρ : MState d) {ι : Type} [Fintype ι] (D : Deco d ι ρ)
    (A : Matrix d d ℂ) : secondMoment ρ A = ∑ k, D.prob k * secondMoment (D.state k) A := by
  rw [secondMoment, ← mean, mean_deco ρ D (A * A)]
  rfl

/-! ### Eq. (40): optimal gain -/

omit [DecidableEq d] in
private theorem add_smul_sq (A B : Matrix d d ℂ) (g : ℝ) :
    (A + ((g : ℝ) : ℂ) • B) * (A + ((g : ℝ) : ℂ) • B) =
      A * A + ((g : ℝ) : ℂ) • (A * B + B * A) + ((g ^ 2 : ℝ) : ℂ) • (B * B) := by
  have hg : (((g : ℝ) : ℂ) * ((g : ℝ) : ℂ)) = ((g ^ 2 : ℝ) : ℂ) := by
    rw [← pow_two, ← Complex.ofReal_pow]
  have h1 : (A + ((g : ℝ) : ℂ) • B) * A = A * A + ((g : ℝ) : ℂ) • (B * A) := by
    rw [Matrix.add_mul, Matrix.smul_mul]
  have h2 : (A + ((g : ℝ) : ℂ) • B) * B = A * B + ((g : ℝ) : ℂ) • (B * B) := by
    rw [Matrix.add_mul, Matrix.smul_mul]
  have h3 : (A + ((g : ℝ) : ℂ) • B) * (((g : ℝ) : ℂ) • B) =
      ((g : ℝ) : ℂ) • (A * B + ((g : ℝ) : ℂ) • (B * B)) := by
    rw [Matrix.mul_smul, h2]
  rw [Matrix.mul_add, h1, h3, smul_add, smul_add, smul_smul, hg]
  abel

/-- Symmetrized covariance `(1/2)⟨{A,B}⟩ - ⟨A⟩⟨B⟩`. -/
def covSym (ρ : MState d) (A B : Matrix d d ℂ) : ℝ :=
  (expC ρ (A * B + B * A)).re / 2 - mean ρ A * mean ρ B

/-- **Eq. (16)/(40)**: the variance of `A + gB` is quadratic in the real gain `g`:
`(∆(A + gB))² = (∆A)² + 2g·covSym + g²(∆B)²`. -/
theorem genVar_add_smul_real (ρ : MState d) {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B)
    (g : ℝ) :
    genVar ρ (A + ((g : ℝ) : ℂ) • B) =
      genVar ρ A + 2 * g * covSym ρ A B + g ^ 2 * genVar ρ B := by
  have hAB : (A + ((g : ℝ) : ℂ) • B)ᴴ = A + ((g : ℝ) : ℂ) • B := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA, hB,
      Complex.star_def, Complex.conj_ofReal]
  rw [genVar_eq_expC ρ hAB, genVar_eq_expC ρ hA, genVar_eq_expC ρ hB, add_smul_sq]
  simp only [expC_add, expC_smul, Complex.add_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, covSym, mean]
  ring

/-- **Eq. (40)**: for `b > 0`, the quadratic `a + 2gc + g²b` is minimized at `g = -c/b` with
minimal value `a - c²/b`. -/
theorem optimal_gain_eq40 {a b c g : ℝ} (hb : 0 < b) : a - c ^ 2 / b ≤ a + 2 * g * c + g ^ 2 * b := by
  refine le_of_mul_le_mul_left ?_ hb
  have hdiv : b * (c ^ 2 / b) = c ^ 2 := by field_simp
  nlinarith [sq_nonneg (b * g + c)]

/-- **Eq. (40)** for variances: for `(∆B)² > 0`, every gain satisfies
`(∆(A + gB))² ≥ (∆A)² - covSym²/(∆B)²`. -/
theorem variance_optimal_gain (ρ : MState d) {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B)
    {g : ℝ} (hvB : 0 < genVar ρ B) :
    genVar ρ A - covSym ρ A B ^ 2 / genVar ρ B ≤ genVar ρ (A + ((g : ℝ) : ℂ) • B) := by
  rw [genVar_add_smul_real ρ hA hB g]
  exact optimal_gain_eq40 hvB

/-! ### Eqs. (52)–(54): linearization -/

/-- **Eqs. (52)–(53)**: if `x²y² ≥ c²` (`x, y, c, α, β ≥ 0`) then `αx² + βy² ≥ 2c√(αβ)`. -/
theorem linearize_eq52_eq53 {x y c α β : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hc : 0 ≤ c)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : c ^ 2 ≤ x ^ 2 * y ^ 2) :
    2 * c * Real.sqrt (α * β) ≤ α * x ^ 2 + β * y ^ 2 := by
  have hxy : c ≤ x * y := by
    refine (sq_le_sq₀ hc (mul_nonneg hx hy)).mp ?_
    rw [mul_pow]
    exact h
  have hsqrt : Real.sqrt (α * β) = Real.sqrt α * Real.sqrt β := Real.sqrt_mul hα β
  have hxa : (x * Real.sqrt α) ^ 2 = x ^ 2 * α := by
    rw [sq]
    calc x * Real.sqrt α * (x * Real.sqrt α) = (x * x) * (Real.sqrt α * Real.sqrt α) := by ring
      _ = x ^ 2 * α := by rw [← sq, Real.mul_self_sqrt hα]
  have hyb : (y * Real.sqrt β) ^ 2 = y ^ 2 * β := by
    rw [sq]
    calc y * Real.sqrt β * (y * Real.sqrt β) = (y * y) * (Real.sqrt β * Real.sqrt β) := by ring
      _ = y ^ 2 * β := by rw [← sq, Real.mul_self_sqrt hβ]
  have hcross : 2 * (x * Real.sqrt α) * (y * Real.sqrt β) =
      2 * (x * y) * (Real.sqrt α * Real.sqrt β) := by ring
  have hsq := sq_nonneg (x * Real.sqrt α - y * Real.sqrt β)
  rw [sub_sq, hxa, hyb, hcross] at hsq
  have h2 : c * (Real.sqrt α * Real.sqrt β) ≤ (x * y) * (Real.sqrt α * Real.sqrt β) :=
    mul_le_mul_of_nonneg_right hxy (mul_nonneg (Real.sqrt_nonneg α) (Real.sqrt_nonneg β))
  rw [hsqrt]
  nlinarith

/-- **Eq. (54)**: the linearized form of Eq. (47): if `L ≤ 4(v_z + 1/4)W` then
`α(v_z + 1/4) + βW ≥ √(αβ)·√L`. -/
theorem linearized_eq54 {vz W L α β : ℝ} (hvz : 0 ≤ vz + 1 / 4) (hW : 0 ≤ W) (hL : 0 ≤ L)
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (h : L ≤ 4 * (vz + 1 / 4) * W) :
    Real.sqrt (α * β) * Real.sqrt L ≤ α * (vz + 1 / 4) + β * W := by
  have hc : (Real.sqrt L / 2) ^ 2 ≤ Real.sqrt (vz + 1 / 4) ^ 2 * Real.sqrt W ^ 2 := by
    rw [div_pow, Real.sq_sqrt hvz, Real.sq_sqrt hW, Real.sq_sqrt hL]
    nlinarith
  have h' := linearize_eq52_eq53 (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    (div_nonneg (Real.sqrt_nonneg _) (by norm_num)) hα hβ hc
  rw [Real.sq_sqrt hvz, Real.sq_sqrt hW] at h'
  nlinarith

/-! ### Example: spin 1/2 -/

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_mul_pauliX : pauliZ * pauliX = Complex.I • pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]

theorem pauliX_mul_pauliZ : pauliX * pauliZ = -(Complex.I • pauliY) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]

theorem pauliZ_mul_pauliY : pauliZ * pauliY = -(Complex.I • pauliX) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]

theorem pauliY_mul_pauliZ : pauliY * pauliZ = Complex.I • pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

private theorem smul_sq_pair (c : ℂ) (P Q : Matrix (Fin 2) (Fin 2) ℂ) :
    (c • P) * (c • Q) = (c * c) • (P * Q) := by
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]

/-- The spin-`1/2` angular momentum operators `J_l = σ_l/2`. -/
def spinHalf : AngMomTriple (Fin 2) where
  Jx := ((1 / 2 : ℝ) : ℂ) • pauliX
  Jy := ((1 / 2 : ℝ) : ℂ) • pauliY
  Jz := ((1 / 2 : ℝ) : ℂ) • pauliZ
  hx := by
    rw [Matrix.conjTranspose_smul, pauliX_herm, Complex.star_def, Complex.conj_ofReal]
  hy := by
    rw [Matrix.conjTranspose_smul, pauliY_herm, Complex.star_def, Complex.conj_ofReal]
  hz := by
    rw [Matrix.conjTranspose_smul, pauliZ_herm, Complex.star_def, Complex.conj_ofReal]
  comm_zx := by
    have h : pauliZ * pauliX - pauliX * pauliZ = (2 : ℂ) • (Complex.I • pauliY) := by
      rw [pauliZ_mul_pauliX, pauliX_mul_pauliZ, sub_neg_eq_add]
      simp [two_smul]
    show (((1 / 2 : ℝ) : ℂ) • pauliZ) * (((1 / 2 : ℝ) : ℂ) • pauliX) -
        (((1 / 2 : ℝ) : ℂ) • pauliX) * (((1 / 2 : ℝ) : ℂ) • pauliZ) =
      Complex.I • (((1 / 2 : ℝ) : ℂ) • pauliY)
    rw [smul_sq_pair, smul_sq_pair, ← smul_sub, h, smul_smul, smul_smul, smul_smul]
    congr 1
    push_cast
    ring
  comm_zy := by
    have h : pauliZ * pauliY - pauliY * pauliZ = (-2 : ℂ) • (Complex.I • pauliX) := by
      rw [pauliZ_mul_pauliY, pauliY_mul_pauliZ, sub_eq_add_neg]
      simp [two_smul]
    show (((1 / 2 : ℝ) : ℂ) • pauliZ) * (((1 / 2 : ℝ) : ℂ) • pauliY) -
        (((1 / 2 : ℝ) : ℂ) • pauliY) * (((1 / 2 : ℝ) : ℂ) • pauliZ) =
      -(Complex.I • (((1 / 2 : ℝ) : ℂ) • pauliX))
    rw [smul_sq_pair, smul_sq_pair, ← smul_sub, h, smul_smul, smul_smul, smul_smul, ← neg_smul]
    congr 1
    push_cast
    ring

theorem genVar_smul_real (ρ : MState d) {A : Matrix d d ℂ} (hA : Aᴴ = A) (c : ℝ) :
    genVar ρ (((c : ℝ) : ℂ) • A) = c ^ 2 * genVar ρ A := by
  have hA' : (((c : ℝ) : ℂ) • A)ᴴ = ((c : ℝ) : ℂ) • A := by
    rw [Matrix.conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal]
  have hsq : ((c : ℝ) : ℂ) • A * ((c : ℝ) : ℂ) • A = ((c ^ 2 : ℝ) : ℂ) • (A * A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, ← Complex.ofReal_pow]
  rw [genVar_eq_expC ρ hA', genVar_eq_expC ρ hA, hsq]
  simp only [expC_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

theorem secondMoment_smul_real (ρ : MState d) (c : ℝ) (A : Matrix d d ℂ) :
    secondMoment ρ (((c : ℝ) : ℂ) • A) = c ^ 2 * secondMoment ρ A := by
  have hs : ((c : ℝ) : ℂ) • A * ((c : ℝ) : ℂ) • A = ((c ^ 2 : ℝ) : ℂ) • (A * A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, ← Complex.ofReal_pow]
  rw [secondMoment, hs]
  simp only [expC_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    secondMoment]

/-- The fully polarized spin-`1/2` state (Bloch vector along `x`) saturates Eq. (12). -/
theorem polarized_saturates_eq12 :
    (genVar (blochState 1 0 0 (by norm_num)) spinHalf.Jz + 1 / 4) *
        (genVar (blochState 1 0 0 (by norm_num)) spinHalf.Jx +
          genVar (blochState 1 0 0 (by norm_num)) spinHalf.Jy) =
      (1 / 4 : ℝ) * (secondMoment (blochState 1 0 0 (by norm_num)) spinHalf.Jx +
        secondMoment (blochState 1 0 0 (by norm_num)) spinHalf.Jy) := by
  have hexp := blochState_exp_pauli 1 0 0 (by norm_num)
  have hX : genVar (blochState 1 0 0 (by norm_num)) pauliX = 0 := by
    rw [genVar_eq_expC _ pauliX_herm, pauliX_sq, expC_one, hexp.1]
    norm_num
  have hY : genVar (blochState 1 0 0 (by norm_num)) pauliY = 1 := by
    rw [genVar_eq_expC _ pauliY_herm, pauliY_sq, expC_one, hexp.2.1]
    norm_num
  have hZ : genVar (blochState 1 0 0 (by norm_num)) pauliZ = 1 := by
    rw [genVar_eq_expC _ pauliZ_herm, pauliZ_sq, expC_one, hexp.2.2]
    norm_num
  have hSX : secondMoment (blochState 1 0 0 (by norm_num)) pauliX = 1 := by
    rw [secondMoment, pauliX_sq, expC_one]
    norm_num
  have hSY : secondMoment (blochState 1 0 0 (by norm_num)) pauliY = 1 := by
    rw [secondMoment, pauliY_sq, expC_one]
    norm_num
  show (genVar _ (((1 / 2 : ℝ) : ℂ) • pauliZ) + 1 / 4) *
      (genVar _ (((1 / 2 : ℝ) : ℂ) • pauliX) + genVar _ (((1 / 2 : ℝ) : ℂ) • pauliY)) =
    (1 / 4 : ℝ) * (secondMoment _ (((1 / 2 : ℝ) : ℂ) • pauliX) +
      secondMoment _ (((1 / 2 : ℝ) : ℂ) • pauliY))
  rw [genVar_smul_real _ pauliZ_herm _, genVar_smul_real _ pauliX_herm _,
    genVar_smul_real _ pauliY_herm _,
    secondMoment_smul_real, secondMoment_smul_real, hX, hY, hZ, hSX, hSY]
  norm_num

end QatlibQuantumInformation.Papers.NumPhaseSpin23

end
