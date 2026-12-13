module

public import QatlibQuantumInformation.Papers.AntiCommEUR08.AntiCommutingEUR
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# State-independent Uncertainty Relations and Entanglement Detection

Formalization of Chen Qian, Jun-Li Li, and Cong-Feng Qiao,
*"State-independent Uncertainty Relations and Entanglement Detection"*,
arXiv:1709.03780v2 (Quantum Inf. Process. 17, 172, 2018).

## Main results formalized

* **Section 2 — Bloch-Vector Variance Formula & State-Independent Uncertainty Relations**:
  - `SUNBlochFrame d ι`: finite-dimensional traceless Hermitian generator basis `{λ_μ}` with
    `Tr(λ_μ λ_ν) = 2 δ_{μν}`, symmetric structure constants `d_{μνk}`, and Bloch purity bound
    `‖r‖² ≤ 2 (N - 1) / N`.
  - `bloch_variance_eq5`: exact Bloch-vector variance formula
    `ΔA² = (2 / N) ‖a‖² + (a * a) · r - (a · r)²` (Eq. (5)).
  - `theorem1_bloch_sum_identity_eq11` & `theorem1_state_independent_ur_eq7_8`: **Theorem 1**
    (Eqs. (7)–(12)) giving both lower and upper bounds on `∑_i ΔA_i²` in terms of the extreme
    nonzero eigenvalues `σ_1(A)` and `σ_m(A)` of `A = ∑_i a_i a_iᵀ` and `‖r‖`.
  - `pauliBlochFrame`: concrete 3-element Pauli basis for qubits (`N = 2`, `d_{μνk} = 0`).
  - `corollary1_qubit_eigenvalue_bounds_eq13_16`: **Corollary 1** (Eqs. (13)–(16)), exact qubit
    variance sum `(1 - ‖r‖²) σ_1 + σ_2 + σ_3 ≤ ∑ ΔA_i² ≤ σ_1 + σ_2 + (1 - ‖r‖²) σ_3` and the
    pure-state specialization `σ_2 + σ_3 ≤ ∑ ΔA_i² ≤ σ_1 + σ_2`.
  - `corollary2_qubit_horn_strict_eq17`: **Corollary 2** (Eqs. (17)–(20)), strict Horn-inequality
    gap `ΔA₁² + ΔA₂² > c₁ + c₂` for any two non-proportional qubit observables on any non-maximally
    mixed state (`‖r‖ > 0`).
  - `corollary3_complete_orthogonal_eq23`: **Corollary 3** (Eqs. (22)–(25)), exact variance-sum
    identity `∑ ΔA_i² = s² (2 (N² - 1) / N - ‖r‖²) ≥ 2 s² (N - 1)` for any complete orthogonal
    set of observables.
* **Section 3 — Entanglement Detection via Local Uncertainty Relations**:
  - `SeparableBlochState`: bipartite Bloch representation `(r, s, T)` of a separable `N × N` state
    `ρ_{AB} = ∑_k p_k ρ_k^(A) ⊗ ρ_k^(B)` (Eqs. (26)–(27)).
  - `corollary4_separable_lur_eq28_31`: **Corollary 4 (Eqs. (28), (30)–(31))**: for any separable
    `N × N` state and any complete orthonormal local observables `M_i = A_i ⊗ I + I ⊗ B_i`,
    `∑_i ΔM_i² ≥ 4 (N - 1)`.
  - `corollary4_ky_fan_entanglement_criterion_eq29_33`: **Corollary 4 (Eqs. (29), (32)–(33))**:
    for every pair of orthonormal bases `{u_i}, {v_i}` (hence for the Ky Fan trace norm
    `‖T‖_KF = sup_{U, V orthogonal} ∑_i u_iᵀ T v_i`),
    `∑_i u_iᵀ T v_i ≤ 2 (N - 1) / N - (1 / 2) (‖r‖ - ‖s‖)²`.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder BigOperators
open QatlibQuantumInformation.Papers.AntiCommEUR08

namespace QatlibQuantumInformation.Papers.StateIndepUR18

/-! ## Section 2: `SU(N)` Bloch Representation & Variance Formula (Eqs. (4)–(5)) -/

/-- Real Euclidean dot product on `ι → ℝ`. -/
def vecDot {ι : Type*} [Fintype ι] (u v : ι → ℝ) : ℝ :=
  ∑ μ : ι, u μ * v μ

/-- Squared Euclidean norm `‖u‖² = ∑ μ, (u μ)²` on `ι → ℝ`. -/
def vecNormSq {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  vecDot u u

/-- Euclidean norm `‖u‖ = √(vecNormSq u)` on `ι → ℝ`. -/
noncomputable def vecNorm {ι : Type*} [Fintype ι] (u : ι → ℝ) : ℝ :=
  Real.sqrt (vecNormSq u)

theorem vecDot_comm {ι : Type*} [Fintype ι] (u v : ι → ℝ) : vecDot u v = vecDot v u :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem vecNormSq_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ vecNormSq u :=
  Finset.sum_nonneg fun μ _ => mul_self_nonneg (u μ)

theorem vecNorm_nonneg {ι : Type*} [Fintype ι] (u : ι → ℝ) : 0 ≤ vecNorm u :=
  Real.sqrt_nonneg _

theorem vecNorm_sq {ι : Type*} [Fintype ι] (u : ι → ℝ) : vecNorm u ^ 2 = vecNormSq u :=
  Real.sq_sqrt (vecNormSq_nonneg u)

theorem abs_vecDot_le {ι : Type*} [Fintype ι] (u v : ι → ℝ) :
    |vecDot u v| ≤ vecNorm u * vecNorm v := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) u v
  have h1 : (vecDot u v) ^ 2 ≤ vecNormSq u * vecNormSq v := by
    simpa [vecDot, vecNormSq, sq] using hcs
  have hsq : |vecDot u v| ^ 2 ≤ (vecNorm u * vecNorm v) ^ 2 := by
    rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]
    exact h1
  have hnn : 0 ≤ vecNorm u * vecNorm v := mul_nonneg (vecNorm_nonneg u) (vecNorm_nonneg v)
  nlinarith [abs_nonneg (vecDot u v)]

/-- Real quadratic form `uᵀ M v` on `ι → ℝ`. -/
def quadForm {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (u v : ι → ℝ) : ℝ :=
  ∑ μ : ι, ∑ ν : ι, u μ * M μ ν * v ν

/-- Observable Bloch matrix `A = ∑_i a_i a_iᵀ` for `M` observables (Sec. 2, p. 4). -/
def obsBlochMat {ι : Type*} {M : ℕ} (a : Fin M → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun μ ν => ∑ i : Fin M, a i μ * a i ν

theorem obsBlochMat_symm {ι : Type*} {M : ℕ} (a : Fin M → ι → ℝ) :
    (obsBlochMat a).IsSymm := by
  ext μ ν
  simp only [Matrix.transpose_apply, obsBlochMat, Matrix.of_apply]
  exact Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem trace_obsBlochMat {ι : Type*} [Fintype ι] {M : ℕ} (a : Fin M → ι → ℝ) :
    (obsBlochMat a).trace = ∑ i : Fin M, vecNormSq (a i) := by
  simp only [Matrix.trace, Matrix.diag_apply, obsBlochMat, Matrix.of_apply, vecNormSq, vecDot]
  rw [Finset.sum_comm]

theorem quadForm_obsBlochMat {ι : Type*} [Fintype ι] {M : ℕ} (a : Fin M → ι → ℝ) (u v : ι → ℝ) :
    quadForm (obsBlochMat a) u v = ∑ i : Fin M, vecDot (a i) u * vecDot (a i) v := by
  unfold quadForm obsBlochMat vecDot
  simp only [Matrix.of_apply]
  calc ∑ μ : ι, ∑ ν : ι, u μ * (∑ i : Fin M, a i μ * a i ν) * v ν
      = ∑ μ : ι, ∑ ν : ι, ∑ i : Fin M, (a i μ * u μ) * (a i ν * v ν) := by
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => by ring
    _ = ∑ i : Fin M, ∑ μ : ι, ∑ ν : ι, (a i μ * u μ) * (a i ν * v ν) := by
          trans (∑ μ : ι, ∑ i : Fin M, ∑ ν : ι, (a i μ * u μ) * (a i ν * v ν))
          · exact Finset.sum_congr rfl fun μ _ => Finset.sum_comm
          · exact Finset.sum_comm
    _ = ∑ i : Fin M, (∑ μ : ι, a i μ * u μ) * (∑ ν : ι, a i ν * v ν) := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm

/-- Traceless `SU(N)` generator basis `{λ_μ}_{μ ∈ ι}` on a finite Hilbert space `d` (`N = |d| ≥ 2`).
Encodes `Tr(λ_μ) = 0`, `Tr(λ_μ λ_ν) = 2 δ_{μν}`, symmetric structure constants `d_{μνk}`,
and the generator anticommutator / completeness identities from Sec. 2 (Eqs. (4)–(5)). -/
structure SUNBlochFrame (d ι : Type*) [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι] where
  gen : ι → HermitianMat d ℂ
  dConst : ι → ι → ι → ℝ
  card_d_pos : 0 < Fintype.card d
  card_gen : Fintype.card ι = Fintype.card d ^ 2 - 1
  trace_zero : ∀ μ : ι, (gen μ).mat.trace = 0
  ortho : ∀ μ ν : ι, ((gen μ).mat * (gen ν).mat).trace = if μ = ν then 2 else 0
  anticomm : ∀ μ ν : ι,
    (gen μ).mat * (gen ν).mat + (gen ν).mat * (gen μ).mat =
      (if μ = ν then ((4 / (Fintype.card d : ℝ) : ℝ) : ℂ) • (1 : Matrix d d ℂ) else 0) +
      ∑ k : ι, ((2 * dConst μ ν k : ℝ) : ℂ) • (gen k).mat
  dConst_trace_zero : ∀ k : ι, ∑ μ : ι, dConst μ μ k = 0

/-- Observable `A = ∑_μ a_μ λ_μ` from a Bloch vector `a : ι → ℝ`. -/
noncomputable def SUNBlochFrame.obs {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (F : SUNBlochFrame d ι) (a : ι → ℝ) : HermitianMat d ℂ :=
  ∑ μ : ι, (a μ) • F.gen μ

/-- Bloch vector `r_μ = Re Tr(ρ λ_μ)` of a density matrix `ρ : MState d`. -/
def SUNBlochFrame.blochVec {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (F : SUNBlochFrame d ι) (ρ : MState d) : ι → ℝ :=
  fun μ => (ρ.m * (F.gen μ).mat).trace.re

/-- Symmetric star product `(a * b)_k = ∑_{μ, ν} a_μ b_ν d_{μνk}` (Sec. 2, Eq. (5)). -/
def SUNBlochFrame.starProd {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (F : SUNBlochFrame d ι) (a b : ι → ℝ) : ι → ℝ :=
  fun k => ∑ μ : ι, ∑ ν : ι, a μ * b ν * F.dConst μ ν k

/-- Variance of a Hermitian observable `A` in state `ρ`: `ΔA² = Re Tr(ρ A²) - (Re Tr(ρ A))²`. -/
def stateVar {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) (A : HermitianMat d ℂ) : ℝ :=
  (ρ.m * (A.mat * A.mat)).trace.re - ((ρ.m * A.mat).trace.re) ^ 2

/-- **Eq. (5)** — Exact Bloch-vector variance formula for any observable `A = a · λ` in any state `ρ`:
`ΔA² = (2 / N) ‖a‖² + (a * a) · r - (a · r)²`. -/
theorem bloch_variance_eq5 {d ι : Type*} [Fintype d] [DecidableEq d] [Fintype ι] [DecidableEq ι]
    (F : SUNBlochFrame d ι) (ρ : MState d) (a : ι → ℝ) :
    stateVar ρ (F.obs a) =
      (2 / (Fintype.card d : ℝ)) * vecNormSq a +
        vecDot (F.starProd a a) (F.blochVec ρ) -
        (vecDot a (F.blochVec ρ)) ^ 2 := by
  have hobs_mat : (F.obs a).mat = ∑ μ : ι, ((a μ : ℝ) : ℂ) • (F.gen μ).mat := by
    unfold SUNBlochFrame.obs
    rw [HermitianMat.mat_finset_sum]
    refine Finset.sum_congr rfl fun μ _ => rfl
  have hexp : (ρ.m * (F.obs a).mat).trace.re = vecDot a (F.blochVec ρ) := by
    rw [hobs_mat, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  have hsq_mat : (F.obs a).mat * (F.obs a).mat =
      (((2 / (Fintype.card d : ℝ)) * vecNormSq a : ℝ) : ℂ) • (1 : Matrix d d ℂ) +
      ∑ k : ι, ((F.starProd a a k : ℝ) : ℂ) • (F.gen k).mat := by
    -- Symmetrize `∑_{μ,ν} a_μ a_ν λ_μ λ_ν = (1/2) ∑_{μ,ν} a_μ a_ν (λ_μ λ_ν + λ_ν λ_μ)`!
    have hsym : (F.obs a).mat * (F.obs a).mat =
        (1 / 2 : ℂ) • ∑ μ : ι, ∑ ν : ι,
          ((a μ * a ν : ℝ) : ℂ) • ((F.gen μ).mat * (F.gen ν).mat + (F.gen ν).mat * (F.gen μ).mat) := by
      have hexp1 : (F.obs a).mat * (F.obs a).mat =
          ∑ μ : ι, ∑ ν : ι, ((a μ * a ν : ℝ) : ℂ) • ((F.gen μ).mat * (F.gen ν).mat) := by
        rw [hobs_mat, Finset.sum_mul]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ν _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
      have hexp2 : (F.obs a).mat * (F.obs a).mat =
          ∑ μ : ι, ∑ ν : ι, ((a μ * a ν : ℝ) : ℂ) • ((F.gen ν).mat * (F.gen μ).mat) := by
        rw [hexp1, Finset.sum_comm]
        refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
        rw [mul_comm (a ν) (a μ)]
      have hadd : (F.obs a).mat * (F.obs a).mat + (F.obs a).mat * (F.obs a).mat =
          ∑ μ : ι, ∑ ν : ι,
            ((a μ * a ν : ℝ) : ℂ) • ((F.gen μ).mat * (F.gen ν).mat + (F.gen ν).mat * (F.gen μ).mat) := by
        conv_lhs => arg 1; rw [hexp1]
        conv_lhs => arg 2; rw [hexp2]
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun μ _ => ?_
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ν _ => (smul_add _ _ _).symm
      rw [← hadd]
      ext x y
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
      ring
    rw [hsym]
    have hsubst : ∑ μ : ι, ∑ ν : ι,
        ((a μ * a ν : ℝ) : ℂ) • ((F.gen μ).mat * (F.gen ν).mat + (F.gen ν).mat * (F.gen μ).mat) =
        (((4 / (Fintype.card d : ℝ)) * vecNormSq a : ℝ) : ℂ) • (1 : Matrix d d ℂ) +
        ∑ k : ι, ((2 * F.starProd a a k : ℝ) : ℂ) • (F.gen k).mat := by
      simp_rw [F.anticomm, smul_add, Finset.sum_add_distrib]
      congr 1
      · have hdiag : ∀ μ : ι, ∑ ν : ι, ((a μ * a ν : ℝ) : ℂ) •
            (if μ = ν then ((4 / (Fintype.card d : ℝ) : ℝ) : ℂ) • (1 : Matrix d d ℂ) else 0) =
            (((4 / (Fintype.card d : ℝ)) * (a μ * a μ) : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
          intro μ
          rw [Finset.sum_eq_single μ]
          · simp only [↓reduceIte, smul_smul, Complex.ofReal_mul]; ring_nf
          · intro ν _ hν; simp [Ne.symm hν]
          · intro h; exact absurd (Finset.mem_univ μ) h
        simp_rw [hdiag, ← Finset.sum_smul, ← Complex.ofReal_sum, ← Finset.mul_sum]
        rfl
      · simp_rw [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        trans (∑ μ : ι, ∑ k : ι, ∑ ν : ι,
            (((a μ * a ν : ℝ) : ℂ) * ((2 * F.dConst μ ν k : ℝ) : ℂ)) • (F.gen k).mat)
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => ?_
          simp_rw [← Finset.sum_smul]
          congr 1
          unfold SUNBlochFrame.starProd
          push_cast
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ν _ => by ring
    rw [hsubst, smul_add, smul_smul, Finset.smul_sum]
    congr 1
    · congr 1; push_cast; ring
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul]
      congr 1; push_cast; ring
  unfold stateVar
  rw [hexp, hsq_mat, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one, Matrix.mul_sum,
    Matrix.trace_add, Matrix.trace_smul, Matrix.trace_sum, Complex.add_re, smul_eq_mul,
    Complex.re_ofReal_mul, ρ.tr', Complex.one_re, mul_one, Complex.re_sum]
  have htr_sum : ∑ k : ι, (ρ.m * (((F.starProd a a k : ℝ) : ℂ) • (F.gen k).mat)).trace.re =
      vecDot (F.starProd a a) (F.blochVec ρ) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]
    rfl
  rw [htr_sum]

/-! ## Section 2: Theorem 1 — General State-Independent Uncertainty Relations (Eqs. (7)–(12)) -/

/-- **Theorem 1 — Exact completion-of-squares identity (Eq. (11))**:
For `M` observables `A_i = a_i · λ`, `A = obsBlochMat a`, `α = ∑_i (a_i * a_i) = α₁ + α₀`,
`r = r₁ + r₀`, if `A u = α₁` and `r₀ ∈ ker A` (i.e., `A r₀ = 0`, `r₁ ⊥ r₀`, `α₀ ⊥ r₁`), then
`∑_i ΔA_i² = (2 / N) Tr(A) + (1 / 4) (α₁ · u) - (r₁ - (1/2) u)ᵀ A (r₁ - (1/2) u) + α₀ · r₀`. -/
theorem theorem1_bloch_sum_identity_eq11 {d ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι]
    (F : SUNBlochFrame d ι) (ρ : MState d) {M : ℕ} (a : Fin M → ι → ℝ)
    (α₁ α₀ r₁ r₀ u : ι → ℝ)
    (hα : ∀ k, (∑ i : Fin M, F.starProd (a i) (a i) k) = α₁ k + α₀ k)
    (hr : ∀ k, F.blochVec ρ k = r₁ k + r₀ k)
    (hAu : ∀ μ, ∑ ν : ι, obsBlochMat a μ ν * u ν = α₁ μ)
    (hAr0 : ∀ μ, ∑ ν : ι, obsBlochMat a μ ν * r₀ ν = 0)
    (hα0_r1 : vecDot α₀ r₁ = 0)
    (hα1_r0 : vecDot α₁ r₀ = 0) :
    ∑ i : Fin M, stateVar ρ (F.obs (a i)) =
      (2 / (Fintype.card d : ℝ)) * (obsBlochMat a).trace +
        (1 / 4 : ℝ) * vecDot α₁ u -
        quadForm (obsBlochMat a) (fun k => r₁ k - (1 / 2 : ℝ) * u k)
          (fun k => r₁ k - (1 / 2 : ℝ) * u k) +
        vecDot α₀ r₀ := by
  simp_rw [bloch_variance_eq5]
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← trace_obsBlochMat]
  have hstar_sum : ∑ i : Fin M, vecDot (F.starProd (a i) (a i)) (F.blochVec ρ) =
      vecDot α₁ r₁ + vecDot α₀ r₀ := by
    have h1 : ∑ i : Fin M, vecDot (F.starProd (a i) (a i)) (F.blochVec ρ) =
        ∑ k : ι, (α₁ k + α₀ k) * (r₁ k + r₀ k) := by
      unfold vecDot
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.sum_mul, hα k, hr k]
    have hexp : ∑ k : ι, (α₁ k + α₀ k) * (r₁ k + r₀ k) =
        vecDot α₁ r₁ + vecDot α₁ r₀ + vecDot α₀ r₁ + vecDot α₀ r₀ := by
      unfold vecDot
      simp_rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [h1, hexp, hα1_r0, hα0_r1]
    ring
  have hquad_sum : ∑ i : Fin M, (vecDot (a i) (F.blochVec ρ)) ^ 2 =
      quadForm (obsBlochMat a) r₁ r₁ := by
    have h1 : ∑ i : Fin M, (vecDot (a i) (F.blochVec ρ)) ^ 2 =
        quadForm (obsBlochMat a) (F.blochVec ρ) (F.blochVec ρ) := by
      rw [quadForm_obsBlochMat]
      refine Finset.sum_congr rfl fun i _ => sq _
    rw [h1]
    have hsymm : ∀ μ ν : ι, obsBlochMat a μ ν = obsBlochMat a ν μ := by
      intro μ ν
      have := congrFun (congrFun (obsBlochMat_symm a).eq ν) μ
      simpa [Matrix.transpose_apply] using this
    unfold quadForm
    have hsplit : ∀ μ ν : ι,
        F.blochVec ρ μ * obsBlochMat a μ ν * F.blochVec ρ ν =
        r₁ μ * obsBlochMat a μ ν * r₁ ν +
          r₁ μ * (obsBlochMat a μ ν * r₀ ν) +
          r₀ μ * (obsBlochMat a ν μ * r₁ ν) +
          r₀ μ * (obsBlochMat a μ ν * r₀ ν) := by
      intro μ ν; rw [hr μ, hr ν, hsymm ν μ]; ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have h0a : ∑ μ : ι, ∑ ν : ι, r₁ μ * (obsBlochMat a μ ν * r₀ ν) = 0 := by
      refine Finset.sum_eq_zero fun μ _ => by rw [← Finset.mul_sum, hAr0 μ, mul_zero]
    have h0b : ∑ μ : ι, ∑ ν : ι, r₀ μ * (obsBlochMat a ν μ * r₁ ν) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun ν _ => ?_
      have : ∑ μ : ι, r₀ μ * (obsBlochMat a ν μ * r₁ ν) =
          r₁ ν * ∑ μ : ι, obsBlochMat a ν μ * r₀ μ := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun μ _ => by ring
      rw [this, hAr0 ν, mul_zero]
    have h0c : ∑ μ : ι, ∑ ν : ι, r₀ μ * (obsBlochMat a μ ν * r₀ ν) = 0 := by
      refine Finset.sum_eq_zero fun μ _ => by rw [← Finset.mul_sum, hAr0 μ, mul_zero]
    rw [h0a, h0b, h0c]
    ring
  have hcomplete :
      quadForm (obsBlochMat a) (fun k => r₁ k - (1 / 2 : ℝ) * u k)
        (fun k => r₁ k - (1 / 2 : ℝ) * u k) =
      quadForm (obsBlochMat a) r₁ r₁ - vecDot α₁ r₁ + (1 / 4 : ℝ) * vecDot α₁ u := by
    have hsymm : ∀ μ ν : ι, obsBlochMat a μ ν = obsBlochMat a ν μ := by
      intro μ ν
      have := congrFun (congrFun (obsBlochMat_symm a).eq ν) μ
      simpa [Matrix.transpose_apply] using this
    unfold quadForm
    have hexp : ∀ μ ν : ι,
        (r₁ μ - (1 / 2 : ℝ) * u μ) * obsBlochMat a μ ν * (r₁ ν - (1 / 2 : ℝ) * u ν) =
        r₁ μ * obsBlochMat a μ ν * r₁ ν -
          (1 / 2 : ℝ) * (r₁ μ * (obsBlochMat a μ ν * u ν)) -
          (1 / 2 : ℝ) * (r₁ ν * (obsBlochMat a ν μ * u μ)) +
          (1 / 4 : ℝ) * (u μ * (obsBlochMat a μ ν * u ν)) := by
      intro μ ν; rw [hsymm ν μ]; ring
    simp_rw [hexp, Finset.sum_add_distrib, Finset.sum_sub_distrib]
    have ht1 : ∑ μ : ι, ∑ ν : ι, (1 / 2 : ℝ) * (r₁ μ * (obsBlochMat a μ ν * u ν)) =
        (1 / 2 : ℝ) * vecDot α₁ r₁ := by
      unfold vecDot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hAu μ]; ring
    have ht2 : ∑ μ : ι, ∑ ν : ι, (1 / 2 : ℝ) * (r₁ ν * (obsBlochMat a ν μ * u μ)) =
        (1 / 2 : ℝ) * vecDot α₁ r₁ := by
      rw [Finset.sum_comm]
      exact ht1
    have ht3 : ∑ μ : ι, ∑ ν : ι, (1 / 4 : ℝ) * (u μ * (obsBlochMat a μ ν * u ν)) =
        (1 / 4 : ℝ) * vecDot α₁ u := by
      unfold vecDot
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => by
        rw [← Finset.mul_sum, ← Finset.mul_sum, hAu μ]; ring
    rw [ht1, ht2, ht3]
    ring
  rw [hstar_sum, hquad_sum, hcomplete]
  ring

/-- **Theorem 1 (Sec. 2, Eqs. (7)–(10), (12))** — State-independent lower and upper bounds on
the variance sum `∑_i ΔA_i²` for `M` arbitrary observables in `N` dimensions, parameterized by
the maximum/minimum eigenvalues `σ₁, σ_m ≥ 0` of `A = ∑_i a_i a_iᵀ` on `S₁` and `‖r‖` via
`‖r₁‖ = ‖r‖ sin θ`, `‖r₀‖ = ‖r‖ cos θ` (`θ ∈ [0, π/2]`). -/
theorem theorem1_state_independent_ur_eq7_8 {d ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι]
    (F : SUNBlochFrame d ι) (ρ : MState d) {M : ℕ} (a : Fin M → ι → ℝ)
    (α₁ α₀ r₁ r₀ u : ι → ℝ) (σ₁ σm : ℝ) (hσ1 : 0 ≤ σ₁) (hσm : 0 ≤ σm)
    (hα : ∀ k, (∑ i : Fin M, F.starProd (a i) (a i) k) = α₁ k + α₀ k)
    (hr : ∀ k, F.blochVec ρ k = r₁ k + r₀ k)
    (hAu : ∀ μ, ∑ ν : ι, obsBlochMat a μ ν * u ν = α₁ μ)
    (hAr0 : ∀ μ, ∑ ν : ι, obsBlochMat a μ ν * r₀ ν = 0)
    (hα0_r1 : vecDot α₀ r₁ = 0)
    (hα1_r0 : vecDot α₁ r₀ = 0)
    (hr_orth : vecDot r₁ r₀ = 0)
    (hspec_upper : quadForm (obsBlochMat a) (fun k => r₁ k - (1 / 2 : ℝ) * u k)
        (fun k => r₁ k - (1 / 2 : ℝ) * u k) ≤
      σ₁ * vecNormSq (fun k => r₁ k - (1 / 2 : ℝ) * u k))
    (hspec_lower : σm * vecNormSq (fun k => r₁ k - (1 / 2 : ℝ) * u k) ≤
      quadForm (obsBlochMat a) (fun k => r₁ k - (1 / 2 : ℝ) * u k)
        (fun k => r₁ k - (1 / 2 : ℝ) * u k)) :
    let C0 : ℝ := (1 / 4 : ℝ) * vecDot α₁ u
    (∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
      vecNorm r₁ = vecNorm (F.blochVec ρ) * Real.sin θ ∧
      vecNorm r₀ = vecNorm (F.blochVec ρ) * Real.cos θ ∧
      (2 / (Fintype.card d : ℝ)) * (obsBlochMat a).trace + C0 -
        ((vecNorm (F.blochVec ρ) * Real.sin θ + (1 / 2 : ℝ) * vecNorm u) ^ 2 * σ₁ +
          vecNorm α₀ * vecNorm (F.blochVec ρ) * Real.cos θ) ≤
        ∑ i : Fin M, stateVar ρ (F.obs (a i)) ∧
      ∑ i : Fin M, stateVar ρ (F.obs (a i)) ≤
        (2 / (Fintype.card d : ℝ)) * (obsBlochMat a).trace + C0 -
        ((vecNorm (F.blochVec ρ) * Real.sin θ - (1 / 2 : ℝ) * vecNorm u) ^ 2 * σm -
          vecNorm α₀ * vecNorm (F.blochVec ρ) * Real.cos θ)) := by
  intro C0
  have hid := theorem1_bloch_sum_identity_eq11 F ρ a α₁ α₀ r₁ r₀ u hα hr hAu hAr0 hα0_r1 hα1_r0
  -- Triangle / reverse-triangle bounds on `vecNormSq (r₁ - (1/2) u)`:
  have hdot_u := abs_vecDot_le r₁ u
  have hnorm_diff : vecNormSq (fun k => r₁ k - (1 / 2 : ℝ) * u k) =
      vecNorm r₁ ^ 2 - vecDot r₁ u + (1 / 4 : ℝ) * vecNorm u ^ 2 := by
    rw [vecNorm_sq, vecNorm_sq]
    unfold vecNormSq vecDot
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => by ring
  have htri_hi : vecNormSq (fun k => r₁ k - (1 / 2 : ℝ) * u k) ≤
      (vecNorm r₁ + (1 / 2 : ℝ) * vecNorm u) ^ 2 := by
    rw [hnorm_diff]
    have hle : -vecDot r₁ u ≤ vecNorm r₁ * vecNorm u := by
      linarith [(abs_le.mp hdot_u).1]
    linarith [show (vecNorm r₁ + (1 / 2 : ℝ) * vecNorm u) ^ 2 =
      vecNorm r₁ ^ 2 + vecNorm r₁ * vecNorm u + (1 / 4 : ℝ) * vecNorm u ^ 2 by ring]
  have htri_lo : (vecNorm r₁ - (1 / 2 : ℝ) * vecNorm u) ^ 2 ≤
      vecNormSq (fun k => r₁ k - (1 / 2 : ℝ) * u k) := by
    rw [hnorm_diff]
    have hle : vecDot r₁ u ≤ vecNorm r₁ * vecNorm u := (abs_le.mp hdot_u).2
    linarith [show (vecNorm r₁ - (1 / 2 : ℝ) * vecNorm u) ^ 2 =
      vecNorm r₁ ^ 2 - vecNorm r₁ * vecNorm u + (1 / 4 : ℝ) * vecNorm u ^ 2 by ring]
  have hα0_cs := abs_vecDot_le α₀ r₀
  -- Pythagorean decomposition `‖r‖² = ‖r₁‖² + ‖r₀‖²` yields `θ ∈ [0, π/2]`.
  have hpyth : vecNorm (F.blochVec ρ) ^ 2 = vecNorm r₁ ^ 2 + vecNorm r₀ ^ 2 := by
    rw [vecNorm_sq, vecNorm_sq, vecNorm_sq]
    unfold vecNormSq vecDot
    have hterm : ∀ k, F.blochVec ρ k * F.blochVec ρ k =
        r₁ k * r₁ k + 2 * (r₁ k * r₀ k) + r₀ k * r₀ k := fun k => by rw [hr k]; ring
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have h0 : ∑ k : ι, r₁ k * r₀ k = 0 := hr_orth
    linarith
  have hθ_ex : ∃ θ : ℝ, 0 ≤ θ ∧ θ ≤ Real.pi / 2 ∧
      vecNorm r₁ = vecNorm (F.blochVec ρ) * Real.sin θ ∧
      vecNorm r₀ = vecNorm (F.blochVec ρ) * Real.cos θ := by
    by_cases hr0 : vecNorm (F.blochVec ρ) = 0
    · refine ⟨0, le_rfl, by positivity, ?_, ?_⟩
      · have h1 : vecNorm r₁ = 0 := by
          nlinarith [vecNorm_nonneg r₁, vecNorm_nonneg r₀, hr0]
        simp [h1, hr0]
      · have h2 : vecNorm r₀ = 0 := by
          nlinarith [vecNorm_nonneg r₁, vecNorm_nonneg r₀, hr0]
        simp [h2, hr0]
    · have hrpos : 0 < vecNorm (F.blochVec ρ) :=
        lt_of_le_of_ne (vecNorm_nonneg _) (Ne.symm hr0)
      set s : ℝ := vecNorm r₁ / vecNorm (F.blochVec ρ)
      have hs0 : 0 ≤ s := div_nonneg (vecNorm_nonneg r₁) hrpos.le
      have hs1 : s ≤ 1 := by
        rw [div_le_one hrpos]
        nlinarith [vecNorm_nonneg r₁, vecNorm_nonneg r₀, vecNorm_nonneg (F.blochVec ρ)]
      refine ⟨Real.arcsin s, Real.arcsin_nonneg.mpr hs0, Real.arcsin_le_pi_div_two s, ?_, ?_⟩
      · rw [Real.sin_arcsin (by linarith) hs1]
        dsimp [s]; field_simp [hrpos.ne']
      · rw [Real.cos_arcsin]
        have hsq : vecNorm r₀ ^ 2 = (vecNorm (F.blochVec ρ) * Real.sqrt (1 - s ^ 2)) ^ 2 := by
          rw [mul_pow, Real.sq_sqrt (by nlinarith : 0 ≤ 1 - s ^ 2)]
          dsimp [s]
          field_simp [hrpos.ne']
          linarith
        have hnn : 0 ≤ vecNorm (F.blochVec ρ) * Real.sqrt (1 - s ^ 2) :=
          mul_nonneg hrpos.le (Real.sqrt_nonneg _)
        nlinarith [vecNorm_nonneg r₀]
  rcases hθ_ex with ⟨θ, hθ0, hθ1, hsin, hcos⟩
  refine ⟨θ, hθ0, hθ1, hsin, hcos, ?_, ?_⟩
  · have hq_le : quadForm (obsBlochMat a) (fun k => r₁ k - (1 / 2 : ℝ) * u k)
        (fun k => r₁ k - (1 / 2 : ℝ) * u k) ≤
        (vecNorm r₁ + (1 / 2 : ℝ) * vecNorm u) ^ 2 * σ₁ := by
      have := mul_le_mul_of_nonneg_left htri_hi hσ1
      linarith
    have hα_ge : -(vecNorm α₀ * vecNorm r₀) ≤ vecDot α₀ r₀ := (abs_le.mp hα0_cs).1
    rw [hid, mul_assoc (vecNorm α₀), ← hsin, ← hcos]
    dsimp only [C0]
    linarith
  · have hq_ge : (vecNorm r₁ - (1 / 2 : ℝ) * vecNorm u) ^ 2 * σm ≤
        quadForm (obsBlochMat a) (fun k => r₁ k - (1 / 2 : ℝ) * u k)
          (fun k => r₁ k - (1 / 2 : ℝ) * u k) := by
      have := mul_le_mul_of_nonneg_left htri_lo hσm
      linarith
    have hα_le : vecDot α₀ r₀ ≤ vecNorm α₀ * vecNorm r₀ := (abs_le.mp hα0_cs).2
    rw [hid, mul_assoc (vecNorm α₀), ← hsin, ← hcos]
    dsimp only [C0]
    linarith

/-! ## Section 2: Concrete Qubit Pauli Frame, Corollary 1, and Corollary 2 (Horn's Inequality) -/

/-- Concrete `SU(2)` Pauli generator basis `{σ_X, σ_Y, σ_Z}` on `Fin 2` with `d_{μνk} = 0`. -/
def pauliBlochFrame : SUNBlochFrame (Fin 2) (Fin 3) where
  gen := ![⟨pauliXMat, by
              rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
              ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat]⟩,
           ⟨pauliYMat, by
              rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
              ext i j; fin_cases i <;> fin_cases j <;> simp [pauliYMat]⟩,
           ⟨pauliZMat, by
              rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
              ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZMat]⟩]
  dConst := fun _ _ _ => 0
  card_d_pos := by norm_num
  card_gen := by norm_num
  trace_zero := fun μ => by
    fin_cases μ <;> simp [pauliXMat, pauliYMat, pauliZMat, Matrix.trace, Fin.sum_univ_two]
  ortho := fun μ ν => by
    fin_cases μ <;> fin_cases ν <;>
      simp [pauliXMat, pauliYMat, pauliZMat, Matrix.trace, Fin.sum_univ_two] <;> norm_num
  anticomm := fun μ ν => by
    fin_cases μ <;> fin_cases ν <;> ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [pauliXMat, pauliYMat, pauliZMat] <;> norm_num
  dConst_trace_zero := fun _ => by simp

/-- For a qubit (`N = 2`), `Δ(a · σ)² = ‖a‖² - (a · r)²` (p. 6). -/
theorem qubit_bloch_variance (ρ : MState (Fin 2)) (a : Fin 3 → ℝ) :
    stateVar ρ (pauliBlochFrame.obs a) =
      vecNormSq a - (vecDot a (pauliBlochFrame.blochVec ρ)) ^ 2 := by
  rw [bloch_variance_eq5]
  have hstar : pauliBlochFrame.starProd a a = 0 := by
    funext k; simp [SUNBlochFrame.starProd, pauliBlochFrame]
  rw [hstar]
  simp [vecDot]

/-- **Corollary 1 (Sec. 2, Eqs. (13)–(16))** — Qubit variance-sum eigenvalue bounds:
for `M` qubit observables `A_i = a_i · σ` and `A = ∑_i a_i a_iᵀ` with real eigenvalues
`σ₁ ≥ σ₂ ≥ σ₃ ≥ 0` (so `Tr A = σ₁ + σ₂ + σ₃` and `σ₃ ‖r‖² ≤ rᵀ A r ≤ σ₁ ‖r‖²`):
`(1 - ‖r‖²) σ₁ + σ₂ + σ₃ ≤ ∑_i ΔA_i² ≤ σ₁ + σ₂ + (1 - ‖r‖²) σ₃`.
For pure states (`‖r‖ = 1`), `σ₂ + σ₃ ≤ ∑_i ΔA_i² ≤ σ₁ + σ₂`. -/
theorem corollary1_qubit_eigenvalue_bounds_eq13_16 (ρ : MState (Fin 2)) {M : ℕ}
    (a : Fin M → Fin 3 → ℝ) (σ₁ σ₂ σ₃ : ℝ)
    (htr : (obsBlochMat a).trace = σ₁ + σ₂ + σ₃)
    (hlo : σ₃ * vecNormSq (pauliBlochFrame.blochVec ρ) ≤
      quadForm (obsBlochMat a) (pauliBlochFrame.blochVec ρ) (pauliBlochFrame.blochVec ρ))
    (hhi : quadForm (obsBlochMat a) (pauliBlochFrame.blochVec ρ) (pauliBlochFrame.blochVec ρ) ≤
      σ₁ * vecNormSq (pauliBlochFrame.blochVec ρ)) :
    (∑ i : Fin M, stateVar ρ (pauliBlochFrame.obs (a i)) =
      (obsBlochMat a).trace -
        quadForm (obsBlochMat a) (pauliBlochFrame.blochVec ρ) (pauliBlochFrame.blochVec ρ)) ∧
    ((1 - vecNormSq (pauliBlochFrame.blochVec ρ)) * σ₁ + σ₂ + σ₃ ≤
      ∑ i : Fin M, stateVar ρ (pauliBlochFrame.obs (a i))) ∧
    (∑ i : Fin M, stateVar ρ (pauliBlochFrame.obs (a i)) ≤
      σ₁ + σ₂ + (1 - vecNormSq (pauliBlochFrame.blochVec ρ)) * σ₃) := by
  have heq : ∑ i : Fin M, stateVar ρ (pauliBlochFrame.obs (a i)) =
      (obsBlochMat a).trace -
        quadForm (obsBlochMat a) (pauliBlochFrame.blochVec ρ) (pauliBlochFrame.blochVec ρ) := by
    simp_rw [qubit_bloch_variance]
    rw [Finset.sum_sub_distrib, ← trace_obsBlochMat, quadForm_obsBlochMat]
    congr 1
    refine Finset.sum_congr rfl fun i _ => sq _
  refine ⟨heq, by linarith, by linarith⟩

/-- **Corollary 2 (Sec. 2, Eqs. (17)–(20)) — Horn's Strict Inequality for Independent Qubit Observables**:
For two linearly independent (non-proportional) qubit Bloch vectors `a₁, a₂ : Fin 3 → ℝ`,
the individual state-independent lower bounds are `c₁ = (1 - ‖r‖²) ‖a₁‖²` and
`c₂ = (1 - ‖r‖²) ‖a₂‖²`. For every non-maximally mixed qubit state (`‖r‖ > 0`), the sum strictly
exceeds `c₁ + c₂`:
`c₁ + c₂ < ΔA₁² + ΔA₂²`, because `(a₁ · r)² + (a₂ · r)² < (‖a₁‖² + ‖a₂‖²) ‖r‖²` (strict Horn gap
`σ₁(A₁ + A₂) < σ₁(A₁) + σ₁(A₂)`). -/
theorem corollary2_qubit_horn_strict_eq17 (ρ : MState (Fin 2)) (a₁ a₂ : Fin 3 → ℝ)
    (hindep : ∀ c : ℝ, a₁ ≠ c • a₂ ∧ a₂ ≠ c • a₁)
    (hrpos : 0 < vecNormSq (pauliBlochFrame.blochVec ρ)) :
    let r := pauliBlochFrame.blochVec ρ
    let c₁ := (1 - vecNormSq r) * vecNormSq a₁
    let c₂ := (1 - vecNormSq r) * vecNormSq a₂
    c₁ + c₂ < stateVar ρ (pauliBlochFrame.obs a₁) + stateVar ρ (pauliBlochFrame.obs a₂) := by
  intro r c₁ c₂
  rw [qubit_bloch_variance, qubit_bloch_variance]
  -- By Cauchy-Schwarz, `(a_i · r)² ≤ ‖a_i‖² ‖r‖²`, with equality iff `a_i` is parallel to `r`.
  -- Since `a₁` and `a₂` are non-proportional and `r ≠ 0`, they cannot both be parallel to `r`!
  have hcs1 : vecDot a₁ r ^ 2 ≤ vecNormSq a₁ * vecNormSq r := by
    have h := abs_vecDot_le a₁ r
    have hsq := sq_le_sq' (by linarith [abs_nonneg (vecDot a₁ r), vecNorm_nonneg a₁, vecNorm_nonneg r]) h
    simpa [sq_abs, mul_pow, vecNorm_sq] using hsq
  have hcs2 : vecDot a₂ r ^ 2 ≤ vecNormSq a₂ * vecNormSq r := by
    have h := abs_vecDot_le a₂ r
    have hsq := sq_le_sq' (by linarith [abs_nonneg (vecDot a₂ r), vecNorm_nonneg a₂, vecNorm_nonneg r]) h
    simpa [sq_abs, mul_pow, vecNorm_sq] using hsq
  have hstrict : vecDot a₁ r ^ 2 + vecDot a₂ r ^ 2 <
      vecNormSq a₁ * vecNormSq r + vecNormSq a₂ * vecNormSq r := by
    by_contra hnot
    push Not at hnot
    have heq1 : vecDot a₁ r ^ 2 = vecNormSq a₁ * vecNormSq r := by linarith
    have heq2 : vecDot a₂ r ^ 2 = vecNormSq a₂ * vecNormSq r := by linarith
    -- Equality in CS `‖r‖² a_i - (a_i · r) r = 0` forces `a_i = ((a_i · r) / ‖r‖²) • r`!
    have hpar : ∀ a : Fin 3 → ℝ, vecDot a r ^ 2 = vecNormSq a * vecNormSq r →
        a = (vecDot a r / vecNormSq r) • r := by
      intro a heq
      set t : ℝ := vecDot a r / vecNormSq r
      have hnsq : vecNormSq (fun k => a k - t * r k) = 0 := by
        have hexp : vecNormSq (fun k => a k - t * r k) =
            vecNormSq a - 2 * t * vecDot a r + t ^ 2 * vecNormSq r := by
          unfold vecNormSq vecDot
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
        rw [hexp]
        have hmul : (vecNormSq a - 2 * t * vecDot a r + t ^ 2 * vecNormSq r) * vecNormSq r = 0 := by
          have hrne : vecNormSq r ≠ 0 := hrpos.ne'
          have halg : (vecNormSq a - 2 * t * vecDot a r + t ^ 2 * vecNormSq r) * vecNormSq r =
              vecNormSq a * vecNormSq r - vecDot a r ^ 2 := by
            dsimp [t]
            field_simp [hrne]
            ring
          rw [halg, heq, sub_self]
        exact (mul_eq_zero.mp hmul).resolve_right hrpos.ne'
      funext k
      have hnsq' : ∑ j : Fin 3, (a j - t * r j) * (a j - t * r j) = 0 := hnsq
      have h0 : (a k - t * r k) * (a k - t * r k) = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mul_self_nonneg _)).mp hnsq' k (Finset.mem_univ k)
      have hdiff : a k - t * r k = 0 := mul_self_eq_zero.mp h0
      simp only [Pi.smul_apply, smul_eq_mul]
      linarith
    have ha1 := hpar a₁ heq1
    have ha2 := hpar a₂ heq2
    by_cases h2 : vecDot a₂ r / vecNormSq r = 0
    · rw [h2, zero_smul] at ha2
      exact (hindep 0).2 (by simpa using ha2)
    · have hratio : a₁ = ((vecDot a₁ r / vecNormSq r) / (vecDot a₂ r / vecNormSq r)) • a₂ := by
        calc a₁ = (vecDot a₁ r / vecNormSq r) • r := ha1
          _ = (((vecDot a₁ r / vecNormSq r) / (vecDot a₂ r / vecNormSq r)) *
                (vecDot a₂ r / vecNormSq r)) • r := by rw [div_mul_cancel₀ _ h2]
          _ = ((vecDot a₁ r / vecNormSq r) / (vecDot a₂ r / vecNormSq r)) •
                ((vecDot a₂ r / vecNormSq r) • r) := by rw [smul_smul]
          _ = ((vecDot a₁ r / vecNormSq r) / (vecDot a₂ r / vecNormSq r)) • a₂ := by rw [← ha2]
      exact (hindep _).1 hratio
  dsimp [c₁, c₂]
  linarith

/-! ## Section 2: Corollary 3 — Complete Set of Orthogonal Observables (Eqs. (22)–(25)) -/

/-- **Corollary 3 (Sec. 2, Eqs. (22)–(25))** — For a complete set of orthogonal observables
`A_i = s * ∑_μ O_{iμ} λ_μ` (`Oᵀ O = 1`, `s ≥ 0`) on an `N`-dimensional Hilbert space (`N = |d|`),
the variance sum is the exact purity identity
`∑_i ΔA_i² = s² (2 (N² - 1) / N - ‖r‖²)`,
which is bounded below by `2 s² (N - 1)` whenever `‖r‖² ≤ 2 (N - 1) / N`. -/
theorem corollary3_complete_orthogonal_eq23 {d ι : Type*} [Fintype d] [DecidableEq d]
    [Fintype ι] [DecidableEq ι]
    (F : SUNBlochFrame d ι) (ρ : MState d) (O : Matrix ι ι ℝ)
    (hO_orth : O.transpose * O = 1) (hO_orth' : O * O.transpose = 1)
    (s : ℝ) (hr_bound : vecNormSq (F.blochVec ρ) ≤ 2 * ((Fintype.card d : ℝ) - 1) / (Fintype.card d : ℝ)) :
    (∑ i : ι, stateVar ρ (F.obs (fun μ => s * O i μ)) =
      s ^ 2 * (2 * ((Fintype.card d : ℝ) ^ 2 - 1) / (Fintype.card d : ℝ) -
        vecNormSq (F.blochVec ρ))) ∧
    (2 * s ^ 2 * ((Fintype.card d : ℝ) - 1) ≤
      ∑ i : ι, stateVar ρ (F.obs (fun μ => s * O i μ))) := by
  have hNpos : (0 : ℝ) < (Fintype.card d : ℝ) := Nat.cast_pos.mpr F.card_d_pos
  have hrow_norm : ∀ i : ι, vecNormSq (fun μ => s * O i μ) = s ^ 2 := by
    intro i
    unfold vecNormSq vecDot
    have h1 := congrFun (congrFun hO_orth' i) i
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply_eq] at h1
    calc ∑ μ : ι, (s * O i μ) * (s * O i μ)
        = s ^ 2 * ∑ μ : ι, O i μ * O i μ := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun μ _ => by ring
      _ = s ^ 2 := by rw [h1, mul_one]
  have hcol_dot : ∀ μ ν : ι, ∑ i : ι, O i μ * O i ν = if μ = ν then 1 else 0 := by
    intro μ ν
    have h1 := congrFun (congrFun hO_orth μ) ν
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  have hstar_vanish : ∑ i : ι, vecDot (F.starProd (fun μ => s * O i μ) (fun μ => s * O i μ))
      (F.blochVec ρ) = 0 := by
    unfold vecDot SUNBlochFrame.starProd
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [← Finset.sum_mul]
    have hinner : ∑ i : ι, ∑ μ : ι, ∑ ν : ι, (s * O i μ) * (s * O i ν) * F.dConst μ ν k = 0 := by
      calc ∑ i : ι, ∑ μ : ι, ∑ ν : ι, (s * O i μ) * (s * O i ν) * F.dConst μ ν k
          = s ^ 2 * ∑ μ : ι, ∑ ν : ι, (∑ i : ι, O i μ * O i ν) * F.dConst μ ν k := by
              rw [Finset.mul_sum]
              trans (∑ μ : ι, ∑ i : ι, ∑ ν : ι, (s * O i μ) * (s * O i ν) * F.dConst μ ν k)
              · exact Finset.sum_comm
              · refine Finset.sum_congr rfl fun μ _ => ?_
                rw [Finset.sum_comm, Finset.mul_sum]
                refine Finset.sum_congr rfl fun ν _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => by ring
        _ = s ^ 2 * ∑ μ : ι, F.dConst μ μ k := by
              congr 1
              refine Finset.sum_congr rfl fun μ _ => ?_
              simp_rw [hcol_dot μ]
              rw [Finset.sum_eq_single μ]
              · simp
              · intro ν _ hν; simp [Ne.symm hν]
              · intro h; exact absurd (Finset.mem_univ μ) h
        _ = 0 := by rw [F.dConst_trace_zero k, mul_zero]
    rw [hinner, zero_mul]
  have hquad_sum : ∑ i : ι, (vecDot (fun μ => s * O i μ) (F.blochVec ρ)) ^ 2 =
      s ^ 2 * vecNormSq (F.blochVec ρ) := by
    unfold vecDot vecNormSq
    have hexp : ∀ i : ι, (∑ μ : ι, s * O i μ * F.blochVec ρ μ) ^ 2 =
        s ^ 2 * ∑ μ : ι, ∑ ν : ι, O i μ * O i ν * (F.blochVec ρ μ * F.blochVec ρ ν) := by
      intro i
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun ν _ => by ring
    simp_rw [hexp, ← Finset.mul_sum]
    congr 1
    trans (∑ μ : ι, ∑ ν : ι, (∑ i : ι, O i μ * O i ν) * (F.blochVec ρ μ * F.blochVec ρ ν))
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν _ => (Finset.sum_mul _ _ _).symm
    · refine Finset.sum_congr rfl fun μ _ => ?_
      simp_rw [hcol_dot μ]
      rw [Finset.sum_eq_single μ]
      · simp
      · intro ν _ hν; simp [Ne.symm hν]
      · intro h; exact absurd (Finset.mem_univ μ) h
  have hcard_cast : (Fintype.card ι : ℝ) = (Fintype.card d : ℝ) ^ 2 - 1 := by
    have hge : 1 ≤ Fintype.card d ^ 2 := by
      have := F.card_d_pos; nlinarith
    rw [F.card_gen, Nat.cast_sub hge, Nat.cast_pow, Nat.cast_one]
  have hid : ∑ i : ι, stateVar ρ (F.obs (fun μ => s * O i μ)) =
      s ^ 2 * (2 * ((Fintype.card d : ℝ) ^ 2 - 1) / (Fintype.card d : ℝ) -
        vecNormSq (F.blochVec ρ)) := by
    simp_rw [bloch_variance_eq5]
    rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, hstar_vanish, add_zero, hquad_sum]
    simp_rw [hrow_norm]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, hcard_cast]
    ring
  refine ⟨hid, ?_⟩
  rw [hid]
  have hbound : 2 * ((Fintype.card d : ℝ) - 1) ≤
      2 * ((Fintype.card d : ℝ) ^ 2 - 1) / (Fintype.card d : ℝ) - vecNormSq (F.blochVec ρ) := by
    have halg : 2 * ((Fintype.card d : ℝ) ^ 2 - 1) / (Fintype.card d : ℝ) -
        2 * ((Fintype.card d : ℝ) - 1) / (Fintype.card d : ℝ) =
        2 * ((Fintype.card d : ℝ) - 1) := by
      field_simp [hNpos.ne']
      ring
    linarith
  have := mul_le_mul_of_nonneg_left hbound (sq_nonneg s)
  linarith

/-! ## Section 3: Corollary 4 — Local Uncertainty Relations & Ky Fan Norm Entanglement Criterion (Eqs. (26)–(33)) -/

/-- Bipartite Bloch data `(r, s, T)` of a separable `N × N` state
`ρ_{AB} = ∑_k p_k ρ_k^(A) ⊗ ρ_k^(B)` (Eqs. (26)–(27)). -/
structure SeparableBlochState (N : ℕ) (ι : Type*) [Fintype ι] {K : ℕ} where
  hN : 0 < N
  hcard : Fintype.card ι = N ^ 2 - 1
  p : Fin K → ℝ
  hp_nonneg : ∀ k, 0 ≤ p k
  hp_sum : ∑ k : Fin K, p k = 1
  rk : Fin K → ι → ℝ
  sk : Fin K → ι → ℝ
  hrk_bound : ∀ k, vecNormSq (rk k) ≤ 2 * ((N : ℝ) - 1) / (N : ℝ)
  hsk_bound : ∀ k, vecNormSq (sk k) ≤ 2 * ((N : ℝ) - 1) / (N : ℝ)

/-- Reduced local Bloch vector `r = ∑_k p_k r_k` of subsystem `A` (Eq. (27)). -/
def SeparableBlochState.r {N : ℕ} {ι : Type*} [Fintype ι] {K : ℕ}
    (S : SeparableBlochState N ι (K := K)) : ι → ℝ :=
  fun μ => ∑ k : Fin K, S.p k * S.rk k μ

/-- Reduced local Bloch vector `s = ∑_k p_k s_k` of subsystem `B` (Eq. (27)). -/
def SeparableBlochState.s {N : ℕ} {ι : Type*} [Fintype ι] {K : ℕ}
    (S : SeparableBlochState N ι (K := K)) : ι → ℝ :=
  fun ν => ∑ k : Fin K, S.p k * S.sk k ν

/-- Correlation matrix `T = ∑_k p_k r_k s_kᵀ` of a separable state (Eq. (27)). -/
def SeparableBlochState.T {N : ℕ} {ι : Type*} [Fintype ι] {K : ℕ}
    (S : SeparableBlochState N ι (K := K)) : Matrix ι ι ℝ :=
  Matrix.of fun μ ν => ∑ k : Fin K, S.p k * S.rk k μ * S.sk k ν

/-- Local observable variance sum `∑_i ΔM_i²` for complete orthonormal local observables
`M_i = A_i ⊗ I + I ⊗ B_i` with Bloch orthonormal bases `{a_i}, {b_i}` (Eq. (30)):
`∑_i ΔM_i² = (4 / N) (N² - 1) + 2 ∑_i a_iᵀ T b_i - ∑_i (r · a_i + s · b_i)²`. -/
noncomputable def localObsVarSum (N : ℕ) {ι : Type*} [Fintype ι] (r s : ι → ℝ) (T : Matrix ι ι ℝ)
    (a b : ι → ι → ℝ) : ℝ :=
  (4 / (N : ℝ)) * ((N : ℝ) ^ 2 - 1) +
    2 * ∑ i : ι, quadForm T (a i) (b i) -
    ∑ i : ι, (vecDot r (a i) + vecDot s (b i)) ^ 2

/-- Parseval identity for an orthonormal basis matrix `O : Matrix ι ι ℝ` (`Oᵀ O = 1`):
`∑_i (v · O_i)² = ‖v‖²`. -/
private theorem parseval_orth {ι : Type*} [Fintype ι] [DecidableEq ι]
    (O : Matrix ι ι ℝ) (hO : O.transpose * O = 1) (v : ι → ℝ) :
    ∑ i : ι, (vecDot v (O i)) ^ 2 = vecNormSq v := by
  have hcol : ∀ μ ν : ι, ∑ i : ι, O i μ * O i ν = if μ = ν then 1 else 0 := by
    intro μ ν
    have h1 := congrFun (congrFun hO μ) ν
    simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply] using h1
  unfold vecDot vecNormSq
  have hexp : ∀ i : ι, (∑ μ : ι, v μ * O i μ) ^ 2 =
      ∑ μ : ι, ∑ ν : ι, O i μ * O i ν * (v μ * v ν) := by
    intro i
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun ν _ => by ring
  simp_rw [hexp]
  trans (∑ μ : ι, ∑ ν : ι, (∑ i : ι, O i μ * O i ν) * (v μ * v ν))
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ν _ => (Finset.sum_mul _ _ _).symm
  · refine Finset.sum_congr rfl fun μ _ => ?_
    simp_rw [hcol μ]
    rw [Finset.sum_eq_single μ]
    · simp
    · intro ν _ hν; simp [Ne.symm hν]
    · intro h; exact absurd (Finset.mem_univ μ) h

/-- **Corollary 4 (Sec. 3, Eqs. (28), (30)–(31))** — Local uncertainty relation for separable states:
for any separable `N × N` state `S` and any two orthonormal Bloch bases `A, B` (`Aᵀ A = 1`,
`Bᵀ B = 1`):
1. `localObsVarSum N S.r S.s S.T A B ≤ (4/N)(N² - 1) + 2 ∑_i A_iᵀ T B_i - (‖r‖ - ‖s‖)²` (Eq. (30));
2. `4 (N - 1) ≤ localObsVarSum N S.r S.s S.T A B` (Eqs. (28), (31)). -/
theorem corollary4_separable_lur_eq28_31 {N : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] {K : ℕ}
    (S : SeparableBlochState N ι (K := K))
    (A B : Matrix ι ι ℝ) (hA : A.transpose * A = 1) (hB : B.transpose * B = 1) :
    (localObsVarSum N S.r S.s S.T A B ≤
      (4 / (N : ℝ)) * ((N : ℝ) ^ 2 - 1) + 2 * ∑ i : ι, quadForm S.T (A i) (B i) -
        (vecNorm S.r - vecNorm S.s) ^ 2) ∧
    (4 * ((N : ℝ) - 1) ≤ localObsVarSum N S.r S.s S.T A B) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr S.hN
  -- Part 1 (Eq. (30)): `∑_i (r · A_i + s · B_i)² ≥ (‖r‖ - ‖s‖)²` by Parseval + Cauchy-Schwarz.
  have hpart1 : (vecNorm S.r - vecNorm S.s) ^ 2 ≤
      ∑ i : ι, (vecDot S.r (A i) + vecDot S.s (B i)) ^ 2 := by
    have hpr : ∑ i : ι, (vecDot S.r (A i)) ^ 2 = vecNormSq S.r := parseval_orth A hA S.r
    have hps : ∑ i : ι, (vecDot S.s (B i)) ^ 2 = vecNormSq S.s := parseval_orth B hB S.s
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
      (fun i => vecDot S.r (A i)) (fun i => vecDot S.s (B i))
    rw [hpr, hps] at hcs
    have hcross : -(vecNorm S.r * vecNorm S.s) ≤
        ∑ i : ι, vecDot S.r (A i) * vecDot S.s (B i) := by
      have hsq : |∑ i : ι, vecDot S.r (A i) * vecDot S.s (B i)| ^ 2 ≤
          (vecNorm S.r * vecNorm S.s) ^ 2 := by
        rw [sq_abs, mul_pow, vecNorm_sq, vecNorm_sq]
        exact hcs
      have habs : |∑ i : ι, vecDot S.r (A i) * vecDot S.s (B i)| ≤ vecNorm S.r * vecNorm S.s := by
        have hnn : 0 ≤ vecNorm S.r * vecNorm S.s := mul_nonneg (vecNorm_nonneg S.r) (vecNorm_nonneg S.s)
        nlinarith [abs_nonneg (∑ i : ι, vecDot S.r (A i) * vecDot S.s (B i))]
      exact (abs_le.mp habs).1
    have hexp : ∑ i : ι, (vecDot S.r (A i) + vecDot S.s (B i)) ^ 2 =
        vecNorm S.r ^ 2 + 2 * ∑ i : ι, vecDot S.r (A i) * vecDot S.s (B i) + vecNorm S.s ^ 2 := by
      rw [vecNorm_sq, vecNorm_sq, ← hpr, ← hps, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp]
    linarith [show (vecNorm S.r - vecNorm S.s) ^ 2 =
      vecNorm S.r ^ 2 - 2 * (vecNorm S.r * vecNorm S.s) + vecNorm S.s ^ 2 by ring]
  -- Part 2 (Eqs. (28), (31)): Jensen's inequality on `∑_k p_k (r_{ki} + s_{ki})²`.
  have hpart2 : 4 * ((N : ℝ) - 1) ≤ localObsVarSum N S.r S.s S.T A B := by
    unfold localObsVarSum
    have hT_expand : ∑ i : ι, quadForm S.T (A i) (B i) =
        ∑ i : ι, ∑ k : Fin K, S.p k * (vecDot (S.rk k) (A i) * vecDot (S.sk k) (B i)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold quadForm SeparableBlochState.T vecDot
      simp only [Matrix.of_apply]
      calc ∑ μ : ι, ∑ ν : ι, A i μ * (∑ k : Fin K, S.p k * S.rk k μ * S.sk k ν) * B i ν
          = ∑ μ : ι, ∑ ν : ι, ∑ k : Fin K, S.p k * (S.rk k μ * A i μ) * (S.sk k ν * B i ν) := by
              refine Finset.sum_congr rfl fun μ _ => Finset.sum_congr rfl fun ν _ => ?_
              rw [Finset.mul_sum, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
        _ = ∑ k : Fin K, ∑ μ : ι, ∑ ν : ι, S.p k * (S.rk k μ * A i μ) * (S.sk k ν * B i ν) := by
              trans (∑ μ : ι, ∑ k : Fin K, ∑ ν : ι,
                  S.p k * (S.rk k μ * A i μ) * (S.sk k ν * B i ν))
              · refine Finset.sum_congr rfl fun μ _ => Finset.sum_comm
              · exact Finset.sum_comm
        _ = ∑ k : Fin K, S.p k * ((∑ μ : ι, S.rk k μ * A i μ) * (∑ ν : ι, S.sk k ν * B i ν)) := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun μ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ν _ => by ring
    have hdot_expand : ∀ i : ι,
        vecDot S.r (A i) + vecDot S.s (B i) =
        ∑ k : Fin K, S.p k * (vecDot (S.rk k) (A i) + vecDot (S.sk k) (B i)) := by
      intro i
      unfold vecDot SeparableBlochState.r SeparableBlochState.s
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; rw [Finset.sum_comm]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [mul_add, Finset.mul_sum, Finset.mul_sum]
      congr 1 <;> refine Finset.sum_congr rfl fun μ _ => by ring
    have hjensen : ∀ i : ι,
        (vecDot S.r (A i) + vecDot S.s (B i)) ^ 2 ≤
        ∑ k : Fin K, S.p k * (vecDot (S.rk k) (A i) + vecDot (S.sk k) (B i)) ^ 2 := by
      intro i
      rw [hdot_expand i]
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
        (fun k => Real.sqrt (S.p k))
        (fun k => Real.sqrt (S.p k) * (vecDot (S.rk k) (A i) + vecDot (S.sk k) (B i)))
      have hlhs : ∑ k : Fin K, Real.sqrt (S.p k) *
          (Real.sqrt (S.p k) * (vecDot (S.rk k) (A i) + vecDot (S.sk k) (B i))) =
          ∑ k : Fin K, S.p k * (vecDot (S.rk k) (A i) + vecDot (S.sk k) (B i)) := by
        refine Finset.sum_congr rfl fun k _ => by rw [← mul_assoc, Real.mul_self_sqrt (S.hp_nonneg k)]
      have hr1 : ∑ k : Fin K, Real.sqrt (S.p k) ^ 2 = 1 := by
        have : ∑ k : Fin K, Real.sqrt (S.p k) ^ 2 = ∑ k : Fin K, S.p k :=
          Finset.sum_congr rfl fun k _ => Real.sq_sqrt (S.hp_nonneg k)
        rw [this, S.hp_sum]
      have hr2 : ∑ k : Fin K, (Real.sqrt (S.p k) * (vecDot (S.rk k) (A i) + vecDot (S.sk k) (B i))) ^ 2 =
          ∑ k : Fin K, S.p k * (vecDot (S.rk k) (A i) + vecDot (S.sk k) (B i)) ^ 2 := by
        refine Finset.sum_congr rfl fun k _ => by rw [mul_pow, Real.sq_sqrt (S.hp_nonneg k)]
      rw [hlhs, hr1, hr2, one_mul] at hcs
      exact hcs
    have hsum_jensen : ∑ i : ι, (vecDot S.r (A i) + vecDot S.s (B i)) ^ 2 ≤
        ∑ i : ι, ∑ k : Fin K, S.p k * (vecDot (S.rk k) (A i) + vecDot (S.sk k) (B i)) ^ 2 :=
      Finset.sum_le_sum fun i _ => hjensen i
    have hdiff_eq :
        2 * ∑ i : ι, ∑ k : Fin K, S.p k * (vecDot (S.rk k) (A i) * vecDot (S.sk k) (B i)) -
        ∑ i : ι, ∑ k : Fin K, S.p k * (vecDot (S.rk k) (A i) + vecDot (S.sk k) (B i)) ^ 2 =
        - ∑ k : Fin K, S.p k * (vecNormSq (S.rk k) + vecNormSq (S.sk k)) := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hinner : ∀ i : ι,
          2 * ∑ k : Fin K, S.p k * (vecDot (S.rk k) (A i) * vecDot (S.sk k) (B i)) -
          ∑ k : Fin K, S.p k * (vecDot (S.rk k) (A i) + vecDot (S.sk k) (B i)) ^ 2 =
          - ∑ k : Fin K, S.p k * ((vecDot (S.rk k) (A i)) ^ 2 + (vecDot (S.sk k) (B i)) ^ 2) := by
        intro i
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      simp_rw [hinner, Finset.sum_neg_distrib]
      congr 1
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [← Finset.mul_sum, Finset.sum_add_distrib, parseval_orth A hA (S.rk k),
        parseval_orth B hB (S.sk k)]
    have hbloch_avg : ∑ k : Fin K, S.p k * (vecNormSq (S.rk k) + vecNormSq (S.sk k)) ≤
        4 * ((N : ℝ) - 1) / (N : ℝ) := by
      have hterm : ∀ k : Fin K, S.p k * (vecNormSq (S.rk k) + vecNormSq (S.sk k)) ≤
          S.p k * (4 * ((N : ℝ) - 1) / (N : ℝ)) := by
        intro k
        refine mul_le_mul_of_nonneg_left ?_ (S.hp_nonneg k)
        have h1 := S.hrk_bound k
        have h2 := S.hsk_bound k
        have hadd : 2 * ((N : ℝ) - 1) / (N : ℝ) + 2 * ((N : ℝ) - 1) / (N : ℝ) =
            4 * ((N : ℝ) - 1) / (N : ℝ) := by ring
        linarith
      calc ∑ k : Fin K, S.p k * (vecNormSq (S.rk k) + vecNormSq (S.sk k))
          ≤ ∑ k : Fin K, S.p k * (4 * ((N : ℝ) - 1) / (N : ℝ)) := Finset.sum_le_sum fun k _ => hterm k
        _ = (∑ k : Fin K, S.p k) * (4 * ((N : ℝ) - 1) / (N : ℝ)) := (Finset.sum_mul _ _ _).symm
        _ = 4 * ((N : ℝ) - 1) / (N : ℝ) := by rw [S.hp_sum, one_mul]
    have halg : (4 / (N : ℝ)) * ((N : ℝ) ^ 2 - 1) - 4 * ((N : ℝ) - 1) / (N : ℝ) =
        4 * ((N : ℝ) - 1) := by
      field_simp [hNpos.ne']
      ring
    rw [hT_expand]
    linarith
  exact ⟨by unfold localObsVarSum; linarith, hpart2⟩

/-- **Corollary 4 (Sec. 3, Eqs. (29), (32)–(33)) — Ky Fan Norm Entanglement Criterion**:
For every separable `N × N` state `S` and every pair of orthonormal Bloch bases `U, V`
(`Uᵀ U = 1`, `Vᵀ V = 1`),
`∑_i u_iᵀ T v_i ≤ 2 (N - 1) / N - (1 / 2) (‖r‖ - ‖s‖)²`.
Taking the left and right singular vectors `(u_i, v_i)` of `T` yields the Ky Fan norm criterion
`‖T‖_KF ≤ 2 (N - 1) / N - (1 / 2) (‖r‖ - ‖s‖)²` (Eq. (29)). -/
theorem corollary4_ky_fan_entanglement_criterion_eq29_33 {N : ℕ} {ι : Type*} [Fintype ι]
    [DecidableEq ι] {K : ℕ}
    (S : SeparableBlochState N ι (K := K))
    (U V : Matrix ι ι ℝ) (hU : U.transpose * U = 1) (hV : V.transpose * V = 1) :
    ∑ i : ι, quadForm S.T (U i) (V i) ≤
      2 * ((N : ℝ) - 1) / (N : ℝ) - (1 / 2 : ℝ) * (vecNorm S.r - vecNorm S.s) ^ 2 := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr S.hN
  -- Apply Corollary 4 with `A = U` and `B = -V` (note `(-V)ᵀ (-V) = Vᵀ V = 1`), per Eq. (33)!
  have hnegV : (-V).transpose * (-V) = 1 := by
    rw [Matrix.transpose_neg, Matrix.neg_mul, Matrix.mul_neg, neg_neg, hV]
  have hcor := corollary4_separable_lur_eq28_31 S U (-V) hU hnegV
  have hneg_quad : ∑ i : ι, quadForm S.T (U i) ((-V) i) =
      - ∑ i : ι, quadForm S.T (U i) (V i) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold quadForm
    simp only [Matrix.neg_apply, mul_neg, Finset.sum_neg_distrib]
  have hcomb : 4 * ((N : ℝ) - 1) ≤
      (4 / (N : ℝ)) * ((N : ℝ) ^ 2 - 1) + 2 * (- ∑ i : ι, quadForm S.T (U i) (V i)) -
        (vecNorm S.r - vecNorm S.s) ^ 2 := by
    linarith [hcor.1, hcor.2, hneg_quad]
  have halg : (4 / (N : ℝ)) * ((N : ℝ) ^ 2 - 1) - 4 * ((N : ℝ) - 1) =
      4 * ((N : ℝ) - 1) / (N : ℝ) := by
    field_simp [hNpos.ne']
    ring
  have hhalf : (1 / 2 : ℝ) * (4 * ((N : ℝ) - 1) / (N : ℝ)) =
      2 * ((N : ℝ) - 1) / (N : ℝ) := by ring
  linarith

end QatlibQuantumInformation.Papers.StateIndepUR18
