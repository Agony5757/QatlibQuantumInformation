module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Quantum Uncertainty Relations for Thermodynamic Energy Flows and Quantum Batteries (arXiv:2406.11974v3)

This module formalizes the mathematical framework and analytical results of
*Quantum uncertainty relations for thermodynamic energy flows*,
arXiv:2406.11974v3 (2024):

- **Mixed-state Robertson–Schrödinger uncertainty relation (Eq. (8)) and sum-variance bounds
  (Appendix B, Eqs. (B.3)–(B.7))**:
  proved unconditionally for arbitrary finite-dimensional mixed states `ρ : MState d` and
  Hermitian observables `A, B`.
- **Thermodynamic energy flow operators from system–environment Hamiltonians (Sec. 3.1,
  Eqs. (11)–(13))**:
  work rate `Ẇ = Ḣ_S ⊗ I`, heat rate `Q̇ = (-i/ℏ)[H_S ⊗ I, V_SE]`, and internal energy rate
  `U̇ = Ẇ + Q̇`, together with Hermiticity and the Liouville–von Neumann expectation identity
  `Tr[(H_S ⊗ I)(-i/ℏ)[H_tot, ρ_SE]] = Tr[Q̇ ρ_SE]`.
- **Thermodynamic flow operators from Lindblad master equations (Sec. 3.2, Eqs. (14)–(15))**:
  dissipator `D[ρ]` and adjoint dissipator `D*[O]`, trace duality `Tr(O · D[ρ]) = Tr(D*[O] · ρ)`,
  Hermiticity preservation, and heat flow operator `Q̇ = D*[H_S]`.
- **Energy-flow uncertainty relations (Sec. 4, Eqs. (21), (22a)–(22b), (24a)–(24b))**:
  power–heat uncertainty relation Eq. (21) and internal-energy bounds Eqs. (22a)–(24b).
- **Two interacting driven spins example (Sec. 3.3.1 & 4.2.1, Eqs. (17)–(18), (25)–(27))**:
  exact evaluation of `Q̇ = -(2 f g / ℏ) σ_y ⊗ σ_z`, `Ẇ = ḟ σ_x ⊗ I`, anticommutator
  `{Q̇, Ẇ} = 0`, commutator `[Q̇, Ẇ] = (4 i f ḟ / ℏ) V_SE`, and the exact uncertainty bounds
  Eqs. (27a)–(27b).
- **Closed and open quantum batteries (Sec. 5.1–5.2, Eqs. (30)–(32), (38)–(41))**:
  battery energy `E_B = H₀`, closed battery power `P_B^c = (-i/ℏ)[H₀, V_S]`, open battery power
  splitting `P_B = P_B^c ⊗ I + P_B^o` and `P_B = P_B^c + D*[H₀]`, heat-dissipation relation
  `Q̇ = P_B^o + D*[V_S]` (Eq. (41)), and the battery energy–power uncertainty relation Eq. (32).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.ThermoFlowUR24

open scoped BigOperators Matrix ComplexOrder Kronecker
open Complex

section MixedStateRobertsonSchrodinger

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Mixed-state expectation value `⟨A⟩_ρ = Re Tr(ρ A)`. -/
def mExpect (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  ((ρ.m * A).trace).re

/-- Mixed-state centered observable `A₀ = A - ⟨A⟩_ρ I`. -/
def mCentered (ρ : MState d) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  A - (mExpect ρ A : ℂ) • (1 : Matrix d d ℂ)

/-- Mixed-state variance `σ_A² = Re Tr(ρ A²) - ⟨A⟩_ρ²`. -/
def mVar (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  ((ρ.m * (A * A)).trace).re - (mExpect ρ A) ^ 2

/-- Mixed-state standard deviation `σ_A = √(σ_A²)`. -/
def mStdDev (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  Real.sqrt (mVar ρ A)

/-- Symmetrized quantum covariance `cov(A, B) = (1/2) Re Tr(ρ {A, B}) - ⟨A⟩_ρ ⟨B⟩_ρ`. -/
def mCov (ρ : MState d) (A B : Matrix d d ℂ) : ℝ :=
  (1 / 2 : ℝ) * ((ρ.m * (A * B + B * A)).trace).re - mExpect ρ A * mExpect ρ B

/-- Commutator expectation `⟨[A, B]⟩_ρ = Tr(ρ (A B - B A))`. -/
def mCommExpect (ρ : MState d) (A B : Matrix d d ℂ) : ℂ :=
  (ρ.m * (A * B - B * A)).trace

/-- Auxiliary quantity `t_±(ρ, A, B) = √((1/4) ‖⟨[A, B]⟩‖² + cov(A, B)²) ± cov(A, B)`
(Eq. (23) of arXiv:2406.11974v3). -/
def tPlus (ρ : MState d) (A B : Matrix d d ℂ) : ℝ :=
  Real.sqrt ((1 / 4 : ℝ) * ‖mCommExpect ρ A B‖ ^ 2 + (mCov ρ A B) ^ 2) + mCov ρ A B

def tMinus (ρ : MState d) (A B : Matrix d d ℂ) : ℝ :=
  Real.sqrt ((1 / 4 : ℝ) * ‖mCommExpect ρ A B‖ ^ 2 + (mCov ρ A B) ^ 2) - mCov ρ A B

private def hsVec (X : Matrix d d ℂ) : EuclideanSpace ℂ (d × d) :=
  WithLp.toLp 2 fun p : d × d => X p.1 p.2

omit [DecidableEq d] in
private lemma hsVec_inner_eq_trace (X Y : Matrix d d ℂ) :
    inner ℂ (hsVec X) (hsVec Y) = (Xᴴ * Y).trace := by
  unfold hsVec
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [dotProduct, Pi.star_apply, Matrix.trace, Matrix.diag, Matrix.mul_apply,
    Matrix.conjTranspose_apply]
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma trace_state_herm_real (ρ : MState d) {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    (ρ.m * A).trace = (mExpect ρ A : ℂ) := by
  have hconj : star (ρ.m * A).trace = (ρ.m * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, ρ.Hermitian.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    rw [Complex.ofReal_im]
    linarith

private lemma trace_state_centered_mul (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (ρ.m * (mCentered ρ A * mCentered ρ B)).trace =
      (ρ.m * (A * B)).trace - (mExpect ρ A : ℂ) * (mExpect ρ B : ℂ) := by
  unfold mCentered
  set a : ℂ := (mExpect ρ A : ℂ)
  set b : ℂ := (mExpect ρ B : ℂ)
  have htrA : (ρ.m * A).trace = a := trace_state_herm_real ρ hA
  have htrB : (ρ.m * B).trace = b := trace_state_herm_real ρ hB
  have hmul :
      ρ.m * ((A - a • 1) * (B - b • 1)) =
        ρ.m * (A * B) - b • (ρ.m * A) - a • (ρ.m * B) + (a * b) • ρ.m := by
    ext i j
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
      smul_eq_mul]
    ring
  rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
    Matrix.trace_smul, Matrix.trace_smul, htrA, htrB, ρ.tr']
  simp only [smul_eq_mul, mul_one]
  ring

private lemma trace_state_centered_re_im (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ((ρ.m * (mCentered ρ A * mCentered ρ B)).trace).re = mCov ρ A B ∧
      2 * Complex.I * (((ρ.m * (mCentered ρ A * mCentered ρ B)).trace).im : ℂ) =
        mCommExpect ρ A B := by
  have hAB := trace_state_centered_mul ρ hA hB
  have hBA := trace_state_centered_mul ρ hB hA
  have hconj : star (ρ.m * (A * B)).trace = (ρ.m * (B * A)).trace := by
    calc star (ρ.m * (A * B)).trace
        = ((ρ.m * (A * B))ᴴ).trace := (Matrix.trace_conjTranspose _).symm
      _ = (B * A * ρ.m).trace := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq, ρ.Hermitian.eq]
      _ = (ρ.m * (B * A)).trace := Matrix.trace_mul_comm _ _
  have hre : ((ρ.m * (A * B + B * A)).trace).re = 2 * ((ρ.m * (A * B)).trace).re := by
    rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, ← hconj, Complex.star_def, Complex.conj_re]
    ring
  have him : (ρ.m * (A * B - B * A)).trace = 2 * Complex.I * (((ρ.m * (A * B)).trace).im : ℂ) := by
    rw [Matrix.mul_sub, Matrix.trace_sub, ← hconj]
    apply Complex.ext
    · simp
    · simp; ring
  constructor
  · rw [hAB, Complex.sub_re, ← Complex.ofReal_mul, Complex.ofReal_re]
    unfold mCov
    linarith [hre]
  · rw [hAB, Complex.sub_im, ← Complex.ofReal_mul, Complex.ofReal_im, sub_zero]
    exact him.symm

/-- **Mixed-state Robertson–Schrödinger uncertainty relation (Eq. (8) of arXiv:2406.11974v3)**:
for any finite-dimensional quantum state `ρ : MState d` and Hermitian observables `A, B`:
1. `0 ≤ mVar ρ A` and `0 ≤ mVar ρ B`,
2. `(1 / 4) ‖⟨[A, B]⟩_ρ‖² + cov(A, B)² ≤ σ_A² · σ_B²`. -/
theorem robertson_schrodinger_mixed (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    0 ≤ mVar ρ A ∧ 0 ≤ mVar ρ B ∧
      (1 / 4 : ℝ) * ‖mCommExpect ρ A B‖ ^ 2 + (mCov ρ A B) ^ 2 ≤ mVar ρ A * mVar ρ B := by
  let R : Matrix d d ℂ := ρ.M.sqrt.mat
  have hR_herm : Rᴴ = R := ρ.M.sqrt.2
  have hR_sq : R * R = ρ.m := HermitianMat.sqrt_sq ρ.nonneg
  have hA0H : (mCentered ρ A).IsHermitian := by
    unfold mCentered Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hA.eq]
    simp
  have hB0H : (mCentered ρ B).IsHermitian := by
    unfold mCentered Matrix.IsHermitian
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hB.eq]
    simp
  let X : Matrix d d ℂ := mCentered ρ A * R
  let Y : Matrix d d ℂ := mCentered ρ B * R
  have htr_prod : ∀ P Q : Matrix d d ℂ, P.IsHermitian →
      ((P * R)ᴴ * (Q * R)).trace = (ρ.m * (P * Q)).trace := by
    intro P Q hP
    calc
      ((P * R)ᴴ * (Q * R)).trace
        = ((R * P * Q) * R).trace := by
            rw [Matrix.conjTranspose_mul, hR_herm, hP.eq]
            simp only [Matrix.mul_assoc]
      _ = (R * (R * P * Q)).trace := Matrix.trace_mul_comm _ _
      _ = ((R * R) * (P * Q)).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ.m * (P * Q)).trace := by rw [hR_sq]
  have hXX : ((Xᴴ * X).trace).re = mVar ρ A := by
    rw [htr_prod _ _ hA0H, trace_state_centered_mul ρ hA hA, Complex.sub_re,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    unfold mVar; ring
  have hYY : ((Yᴴ * Y).trace).re = mVar ρ B := by
    rw [htr_prod _ _ hB0H, trace_state_centered_mul ρ hB hB, Complex.sub_re,
      ← Complex.ofReal_mul, Complex.ofReal_re]
    unfold mVar; ring
  have hXY : (Xᴴ * Y).trace = (ρ.m * (mCentered ρ A * mCentered ρ B)).trace :=
    htr_prod _ _ hA0H
  have hnormX : ‖hsVec X‖ ^ 2 = mVar ρ A := by
    have h1 : (‖hsVec X‖ ^ 2 : ℝ) = (inner ℂ (hsVec X) (hsVec X)).re := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    rw [h1, hsVec_inner_eq_trace, hXX]
  have hnormY : ‖hsVec Y‖ ^ 2 = mVar ρ B := by
    have h1 : (‖hsVec Y‖ ^ 2 : ℝ) = (inner ℂ (hsVec Y) (hsVec Y)).re := by
      rw [inner_self_eq_norm_sq_to_K]; simp [← Complex.ofReal_pow]
    rw [h1, hsVec_inner_eq_trace, hYY]
  have hcs := norm_inner_le_norm (𝕜 := ℂ) (hsVec X) (hsVec Y)
  rw [hsVec_inner_eq_trace, hXY] at hcs
  have hsq : ‖(ρ.m * (mCentered ρ A * mCentered ρ B)).trace‖ ^ 2 ≤
      ‖hsVec X‖ ^ 2 * ‖hsVec Y‖ ^ 2 := by
    have := mul_self_le_mul_self (norm_nonneg _) hcs
    nlinarith [norm_nonneg (hsVec X), norm_nonneg (hsVec Y)]
  have hreim := trace_state_centered_re_im ρ hA hB
  have hnorm_split :
      ‖(ρ.m * (mCentered ρ A * mCentered ρ B)).trace‖ ^ 2 =
        (mCov ρ A B) ^ 2 + (1 / 4 : ℝ) * ‖mCommExpect ρ A B‖ ^ 2 := by
    have h1 : ‖(ρ.m * (mCentered ρ A * mCentered ρ B)).trace‖ ^ 2 =
        (((ρ.m * (mCentered ρ A * mCentered ρ B)).trace).re) ^ 2 +
          (((ρ.m * (mCentered ρ A * mCentered ρ B)).trace).im) ^ 2 := by
      rw [Complex.sq_norm, Complex.normSq_apply]; ring
    have hcomm_norm : ‖mCommExpect ρ A B‖ =
        2 * |((ρ.m * (mCentered ρ A * mCentered ρ B)).trace).im| := by
      rw [← hreim.2, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
        Complex.norm_real, Real.norm_eq_abs]
    rw [h1, hreim.1, hcomm_norm, mul_pow, sq_abs]
    ring
  rw [hnorm_split, hnormX, hnormY] at hsq
  exact ⟨by rw [← hnormX]; positivity, by rw [← hnormY]; positivity, by linarith⟩

/-- **Appendix B (Eqs. (B.3)–(B.7) of arXiv:2406.11974v3)**:
for any two Hermitian observables `A, B` and mixed state `ρ : MState d`:
1. `σ_{A + B}² = σ_A² + σ_B² + 2 cov(A, B)` (Eq. (B.3)),
2. `0 ≤ tPlus ρ A B` and `0 ≤ tMinus ρ A B` (Eq. (B.6)),
3. `(σ_A - σ_B)² + 2 tPlus ρ A B ≤ σ_{A + B}² ≤ (σ_A + σ_B)² - 2 tMinus ρ A B` (Eq. (B.7)). -/
theorem appendixB_sum_variance_bounds (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    mVar ρ (A + B) = mVar ρ A + mVar ρ B + 2 * mCov ρ A B ∧
      0 ≤ tPlus ρ A B ∧ 0 ≤ tMinus ρ A B ∧
      (mStdDev ρ A - mStdDev ρ B) ^ 2 + 2 * tPlus ρ A B ≤ mVar ρ (A + B) ∧
      mVar ρ (A + B) ≤ (mStdDev ρ A + mStdDev ρ B) ^ 2 - 2 * tMinus ρ A B := by
  have hrs := robertson_schrodinger_mixed ρ hA hB
  have hsum_var : mVar ρ (A + B) = mVar ρ A + mVar ρ B + 2 * mCov ρ A B := by
    unfold mVar mCov mExpect
    have hmul : (A + B) * (A + B) = A * A + B * B + (A * B + B * A) := by
      simp only [Matrix.mul_add, Matrix.add_mul]; abel
    rw [hmul, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add, Matrix.mul_add,
      Matrix.trace_add, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re, Complex.add_re, Complex.add_re]
    ring
  have habs_le : |mCov ρ A B| ≤
      Real.sqrt ((1 / 4 : ℝ) * ‖mCommExpect ρ A B‖ ^ 2 + (mCov ρ A B) ^ 2) := by
    have h1 : (mCov ρ A B) ^ 2 ≤ (1 / 4 : ℝ) * ‖mCommExpect ρ A B‖ ^ 2 + (mCov ρ A B) ^ 2 :=
      le_add_of_nonneg_left (by positivity)
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq_eq_abs] at h2
  have htp_nn : 0 ≤ tPlus ρ A B := by
    unfold tPlus; linarith [(abs_le.mp habs_le).1]
  have htm_nn : 0 ≤ tMinus ρ A B := by
    unfold tMinus; linarith [(abs_le.mp habs_le).2]
  have hprod_le :
      Real.sqrt ((1 / 4 : ℝ) * ‖mCommExpect ρ A B‖ ^ 2 + (mCov ρ A B) ^ 2) ≤
        mStdDev ρ A * mStdDev ρ B := by
    unfold mStdDev
    rw [← Real.sqrt_mul hrs.1]
    exact Real.sqrt_le_sqrt hrs.2.2
  have hsqA : (mStdDev ρ A) ^ 2 = mVar ρ A := Real.sq_sqrt hrs.1
  have hsqB : (mStdDev ρ B) ^ 2 = mVar ρ B := Real.sq_sqrt hrs.2.1
  have hlo : (mStdDev ρ A - mStdDev ρ B) ^ 2 + 2 * tPlus ρ A B ≤ mVar ρ (A + B) := by
    unfold tPlus
    nlinarith [hsum_var, hsqA, hsqB, hprod_le]
  have hhi : mVar ρ (A + B) ≤ (mStdDev ρ A + mStdDev ρ B) ^ 2 - 2 * tMinus ρ A B := by
    unfold tMinus
    nlinarith [hsum_var, hsqA, hsqB, hprod_le]
  exact ⟨hsum_var, htp_nn, htm_nn, hlo, hhi⟩

end MixedStateRobertsonSchrodinger

section ThermodynamicFlowOperators

variable {dS dE : Type} [Fintype dS] [DecidableEq dS] [Fintype dE] [DecidableEq dE]

/-- System–environment work rate (power) operator `Ẇ = Ḣ_S ⊗ I_E` (Eq. (11a)). -/
def workFlowOp (H_S_dot : Matrix dS dS ℂ) : Matrix (dS × dE) (dS × dE) ℂ :=
  H_S_dot ⊗ₖ (1 : Matrix dE dE ℂ)

/-- System–environment heat flow operator `Q̇ = (-i / ℏ) [H_S ⊗ I_E, V_SE]` (Eq. (11b)). -/
def heatFlowOp (hbar : ℝ) (H_S : Matrix dS dS ℂ) (V_SE : Matrix (dS × dE) (dS × dE) ℂ) :
    Matrix (dS × dE) (dS × dE) ℂ :=
  ((-Complex.I / (hbar : ℂ))) •
    ((H_S ⊗ₖ (1 : Matrix dE dE ℂ)) * V_SE - V_SE * (H_S ⊗ₖ (1 : Matrix dE dE ℂ)))

/-- Internal energy rate operator `U̇ = Ẇ + Q̇` (Eq. (12)). -/
def internalEnergyFlowOp (hbar : ℝ) (H_S H_S_dot : Matrix dS dS ℂ)
    (V_SE : Matrix (dS × dE) (dS × dE) ℂ) : Matrix (dS × dE) (dS × dE) ℂ :=
  workFlowOp H_S_dot + heatFlowOp hbar H_S V_SE

/-- Hermiticity of `(-i / ℏ) [A, B]` whenever `A, B` are Hermitian and `ℏ ∈ ℝ`. -/
lemma negI_div_comm_isHermitian {d : Type} [Fintype d] [DecidableEq d] (hbar : ℝ)
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (((-Complex.I / (hbar : ℂ))) • (A * B - B * A)).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, hA.eq, hB.eq]
  have hstar : star (-Complex.I / (hbar : ℂ)) = Complex.I / (hbar : ℂ) := by
    simp
  rw [hstar]
  ext i j
  simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  ring

/-- Hermiticity of `Ẇ`, `Q̇`, and `U̇` (Sec. 3.1, Eqs. (11)–(12)). -/
theorem flowOps_isHermitian (hbar : ℝ) {H_S H_S_dot : Matrix dS dS ℂ}
    {V_SE : Matrix (dS × dE) (dS × dE) ℂ}
    (hHS : H_S.IsHermitian) (hHSdot : H_S_dot.IsHermitian) (hV : V_SE.IsHermitian) :
    (workFlowOp (dE := dE) H_S_dot).IsHermitian ∧
      (heatFlowOp hbar H_S V_SE).IsHermitian ∧
      (internalEnergyFlowOp hbar H_S H_S_dot V_SE).IsHermitian := by
  have hHS_kron : (H_S ⊗ₖ (1 : Matrix dE dE ℂ)).IsHermitian := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      star_mul', apply_ite star, star_one, star_zero]
    have h1 : star (H_S j₁ i₁) = H_S i₁ j₁ := by
      have := congrFun (congrFun hHS.eq i₁) j₁
      simpa [Matrix.conjTranspose_apply] using this
    by_cases h2 : j₂ = i₂
    · subst h2; simp [h1]
    · simp [h2, Ne.symm h2]
  have hW : (workFlowOp (dE := dE) H_S_dot).IsHermitian := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    simp only [workFlowOp, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
      star_mul', apply_ite star, star_one, star_zero]
    have h1 : star (H_S_dot j₁ i₁) = H_S_dot i₁ j₁ := by
      have := congrFun (congrFun hHSdot.eq i₁) j₁
      simpa [Matrix.conjTranspose_apply] using this
    by_cases h2 : j₂ = i₂
    · subst h2; simp [h1]
    · simp [h2, Ne.symm h2]
  have hQ : (heatFlowOp hbar H_S V_SE).IsHermitian :=
    negI_div_comm_isHermitian hbar hHS_kron hV
  exact ⟨hW, hQ, hW.add hQ⟩

/-- **Liouville–von Neumann heat-rate expectation identity (Eq. (13) of arXiv:2406.11974v3)**:
for `H_tot = H_S ⊗ I_E + V_SE + I_S ⊗ H_E`,
`Tr[(H_S ⊗ I_E) (-i/ℏ) [H_tot, ρ_SE]] = Tr[Q̇ ρ_SE]`. -/
theorem eq13_heatFlow_expectation_identity (hbar : ℝ)
    (H_S : Matrix dS dS ℂ) (H_E : Matrix dE dE ℂ)
    (V_SE ρ_SE : Matrix (dS × dE) (dS × dE) ℂ) :
    let H_tot := H_S ⊗ₖ (1 : Matrix dE dE ℂ) + V_SE + (1 : Matrix dS dS ℂ) ⊗ₖ H_E
    ((H_S ⊗ₖ (1 : Matrix dE dE ℂ)) * (((-Complex.I / (hbar : ℂ))) • (H_tot * ρ_SE - ρ_SE * H_tot))).trace =
      (heatFlowOp hbar H_S V_SE * ρ_SE).trace := by
  intro H_tot
  let HS1 : Matrix (dS × dE) (dS × dE) ℂ := H_S ⊗ₖ (1 : Matrix dE dE ℂ)
  let IHE : Matrix (dS × dE) (dS × dE) ℂ := (1 : Matrix dS dS ℂ) ⊗ₖ H_E
  have hcomm_HE : HS1 * IHE = IHE * HS1 := by
    simp only [HS1, IHE, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hcomm_tot : HS1 * H_tot - H_tot * HS1 = HS1 * V_SE - V_SE * HS1 := by
    have h1 : HS1 * (HS1 + V_SE + IHE) - (HS1 + V_SE + IHE) * HS1 =
        (HS1 * HS1 - HS1 * HS1) + (HS1 * V_SE - V_SE * HS1) + (HS1 * IHE - IHE * HS1) := by
      simp only [Matrix.mul_add, Matrix.add_mul]; abel
    rw [show H_tot = HS1 + V_SE + IHE from rfl, h1, hcomm_HE, sub_self, sub_self, zero_add, add_zero]
  have hcyc : (HS1 * (H_tot * ρ_SE - ρ_SE * H_tot)).trace =
      ((HS1 * H_tot - H_tot * HS1) * ρ_SE).trace := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub, Matrix.mul_assoc]
    congr 1
    calc
      (HS1 * (ρ_SE * H_tot)).trace
        = ((HS1 * ρ_SE) * H_tot).trace := by rw [Matrix.mul_assoc]
      _ = (H_tot * (HS1 * ρ_SE)).trace := Matrix.trace_mul_comm _ _
      _ = (H_tot * HS1 * ρ_SE).trace := by rw [Matrix.mul_assoc]
  unfold heatFlowOp
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, hcyc, hcomm_tot]

/-- **Lindblad dissipator `D[ρ]` and adjoint dissipator `D*[O]` (Eqs. (14b), (15c))**. -/
def lindbladDissipator {d : Type} [Fintype d] [DecidableEq d] {k : ℕ}
    (γ : Fin k → ℝ) (L : Fin k → Matrix d d ℂ) (ρ : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ i : Fin k, (γ i : ℂ) •
    (L i * ρ * (L i)ᴴ - ((1 / 2 : ℂ)) • ((L i)ᴴ * L i * ρ + ρ * (L i)ᴴ * L i))

def lindbladAdjointDissipator {d : Type} [Fintype d] [DecidableEq d] {k : ℕ}
    (γ : Fin k → ℝ) (L : Fin k → Matrix d d ℂ) (O : Matrix d d ℂ) : Matrix d d ℂ :=
  ∑ i : Fin k, (γ i : ℂ) •
    ((L i)ᴴ * O * L i - ((1 / 2 : ℂ)) • ((L i)ᴴ * L i * O + O * (L i)ᴴ * L i))

/-- **Eq. (15b)–(15c) trace duality and Hermiticity preservation**:
`Tr(O · D[ρ]) = Tr(D*[O] · ρ)` for all matrices `O, ρ`, and `D*[O]` is Hermitian whenever `O`
is Hermitian. -/
theorem lindblad_adjoint_duality_and_hermitian {d : Type} [Fintype d] [DecidableEq d] {k : ℕ}
    (γ : Fin k → ℝ) (L : Fin k → Matrix d d ℂ) (O ρ : Matrix d d ℂ) :
    (O * lindbladDissipator γ L ρ).trace = (lindbladAdjointDissipator γ L O * ρ).trace ∧
      (O.IsHermitian → (lindbladAdjointDissipator γ L O).IsHermitian) := by
  constructor
  · unfold lindbladDissipator lindbladAdjointDissipator
    rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.trace_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
    congr 1
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Matrix.trace_sub,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul,
      Matrix.mul_add, Matrix.add_mul, Matrix.trace_add, Matrix.trace_add]
    have h1 : (O * (L i * ρ * (L i)ᴴ)).trace = ((L i)ᴴ * O * L i * ρ).trace := by
      calc (O * (L i * ρ * (L i)ᴴ)).trace
          = ((O * L i * ρ) * (L i)ᴴ).trace := by simp only [Matrix.mul_assoc]
        _ = ((L i)ᴴ * (O * L i * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = ((L i)ᴴ * O * L i * ρ).trace := by simp only [Matrix.mul_assoc]
    have h2 : (O * ((L i)ᴴ * L i * ρ)).trace = (O * (L i)ᴴ * L i * ρ).trace := by
      simp only [Matrix.mul_assoc]
    have h3 : (O * (ρ * (L i)ᴴ * L i)).trace = ((L i)ᴴ * L i * O * ρ).trace := by
      calc (O * (ρ * (L i)ᴴ * L i)).trace
          = ((O * ρ) * ((L i)ᴴ * L i)).trace := by simp only [Matrix.mul_assoc]
        _ = (((L i)ᴴ * L i) * (O * ρ)).trace := Matrix.trace_mul_comm _ _
        _ = ((L i)ᴴ * L i * O * ρ).trace := by simp only [Matrix.mul_assoc]
    rw [h1, h2, h3, add_comm ((O * (L i)ᴴ * L i * ρ).trace)]
  · intro hO
    unfold lindbladAdjointDissipator Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_add, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, hO.eq]
    have hhalf : star (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
      simp
    rw [hhalf, Complex.star_def, Complex.conj_ofReal]
    congr 1
    simp only [Matrix.mul_assoc]
    congr 1
    congr 1
    rw [add_comm]

/-- **Section 4 energy-flow uncertainty relations (Eqs. (21), (22a)–(22b), (24a)–(24b))**:
given Hermitian internal energy `U`, work flow `W`, heat flow `Q`, and `U̇ = W + Q`:
1. Power–heat uncertainty relation Eq. (21): `(1/4) ‖⟨[Q, W]⟩‖² + cov(Q, W)² ≤ σ_Q² σ_W²`,
2. Internal energy–rate uncertainty relation Eq. (22a) & (22b):
   `(1/4) ‖⟨[U, U̇]⟩‖² + cov(U, U̇)² ≤ σ_U² σ_{U̇}² ≤ σ_U² ((σ_Q + σ_W)² - 2 t₋(Q, W))`,
3. `(U, Q)` and `(U, W)` uncertainty relations Eqs. (24a)–(24b). -/
theorem section4_energy_flow_uncertainty_relations {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) {U W Q : Matrix d d ℂ}
    (hU : U.IsHermitian) (hW : W.IsHermitian) (hQ : Q.IsHermitian) :
    let Udot := W + Q
    (1 / 4 : ℝ) * ‖mCommExpect ρ Q W‖ ^ 2 + (mCov ρ Q W) ^ 2 ≤ mVar ρ Q * mVar ρ W ∧
      (1 / 4 : ℝ) * ‖mCommExpect ρ U Udot‖ ^ 2 + (mCov ρ U Udot) ^ 2 ≤ mVar ρ U * mVar ρ Udot ∧
      (1 / 4 : ℝ) * ‖mCommExpect ρ U Udot‖ ^ 2 + (mCov ρ U Udot) ^ 2 ≤
        mVar ρ U * ((mStdDev ρ Q + mStdDev ρ W) ^ 2 - 2 * tMinus ρ Q W) ∧
      (1 / 4 : ℝ) * ‖mCommExpect ρ U Q‖ ^ 2 + (mCov ρ U Q) ^ 2 ≤ mVar ρ U * mVar ρ Q ∧
      (1 / 4 : ℝ) * ‖mCommExpect ρ U W‖ ^ 2 + (mCov ρ U W) ^ 2 ≤ mVar ρ U * mVar ρ W := by
  intro Udot
  have hQW := robertson_schrodinger_mixed ρ hQ hW
  have hUUdot := robertson_schrodinger_mixed ρ hU (hW.add hQ)
  have hUQ := robertson_schrodinger_mixed ρ hU hQ
  have hUW := robertson_schrodinger_mixed ρ hU hW
  have hB7 := appendixB_sum_variance_bounds ρ hQ hW
  have hcomm_add : W + Q = Q + W := add_comm W Q
  have hUdot_le : mVar ρ Udot ≤ (mStdDev ρ Q + mStdDev ρ W) ^ 2 - 2 * tMinus ρ Q W := by
    change mVar ρ (W + Q) ≤ _
    rw [hcomm_add]
    exact hB7.2.2.2.2
  refine ⟨hQW.2.2, hUUdot.2.2, ?_, hUQ.2.2, hUW.2.2⟩
  exact le_trans hUUdot.2.2 (mul_le_mul_of_nonneg_left hUdot_le hUUdot.1)

end ThermodynamicFlowOperators

section TwoInteractingSpinsExample

/-- Pauli matrices for the two-interacting-spins example (Sec. 3.3.1 & 4.2.1). -/
def σI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
def σX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def σY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def σZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- **Section 3.3.1 & 4.2.1 (Two interacting driven spins, Eqs. (17)–(18), (25)–(27))**:
with `H_S = f σ_x`, `Ḣ_S = ḟ σ_x`, `V_SE = g σ_z ⊗ σ_z` and `ℏ > 0`:
1. `Q̇ = -(2 f g / ℏ) σ_y ⊗ σ_z` (Eq. (18a)) and `Ẇ = ḟ σ_x ⊗ I` (Eq. (18b)),
2. Anticommutator `{Q̇, Ẇ} = 0` and commutator `[Q̇, Ẇ] = (4 i g f ḟ / ℏ) (σ_z ⊗ σ_z)`,
3. Exact power–heat flow uncertainty relations Eqs. (27a)–(27b) for every two-qubit state `ρ`:
   `σ_{Q̇}² σ_{Ẇ}² ≥ (2 g f ḟ / ℏ)² (⟨σ_z ⊗ σ_z⟩² + ⟨σ_y ⊗ σ_z⟩² ⟨σ_x ⊗ I⟩²)`. -/
theorem twoSpins_flow_operators_and_eq27 (hbar f fdot g : ℝ) (hhbar : hbar ≠ 0)
    (ρ : MState (Fin 2 × Fin 2)) :
    let HS : Matrix (Fin 2) (Fin 2) ℂ := (f : ℂ) • σX
    let HSdot : Matrix (Fin 2) (Fin 2) ℂ := (fdot : ℂ) • σX
    let VSE : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (g : ℂ) • (σZ ⊗ₖ σZ)
    let Q := heatFlowOp hbar HS VSE
    let W := workFlowOp (dE := Fin 2) HSdot
    Q = ((-(2 * f * g / hbar : ℝ) : ℂ)) • (σY ⊗ₖ σZ) ∧
      W = (fdot : ℂ) • (σX ⊗ₖ σI) ∧
      Q * W + W * Q = 0 ∧
      Q * W - W * Q = (((4 * g * f * fdot / hbar : ℝ) : ℂ) * Complex.I) • (σZ ⊗ₖ σZ) ∧
      (2 * g * f * fdot / hbar) ^ 2 *
          ((mExpect ρ (σZ ⊗ₖ σZ)) ^ 2 +
            (mExpect ρ (σY ⊗ₖ σZ)) ^ 2 * (mExpect ρ (σX ⊗ₖ σI)) ^ 2) ≤
        mVar ρ Q * mVar ρ W := by
  intro HS HSdot VSE Q W
  have hXZ : σX * σZ - σZ * σX = ((-2 : ℂ) * Complex.I) • σY := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [σX, σY, σZ]; try (ring_nf; simp [Complex.I_sq]))
  have hYX_anti : σY * σX + σX * σY = 0 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [σX, σY]
  have hYX_comm : σY * σX - σX * σY = ((-2 : ℂ) * Complex.I) • σZ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [σX, σY, σZ]; try ring)
  have hQ_eq : Q = ((-(2 * f * g / hbar : ℝ) : ℂ)) • (σY ⊗ₖ σZ) := by
    unfold Q heatFlowOp
    have h1 : (HS ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * VSE -
        VSE * (HS ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
        ((f : ℂ) * (g : ℂ)) • ((σX * σZ - σZ * σX) ⊗ₖ σZ) := by
      simp only [HS, VSE, Matrix.smul_kronecker, Matrix.smul_mul, Matrix.mul_smul,
        ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.kroneckerMap_apply, smul_eq_mul]
      ring
    rw [h1, hXZ, Matrix.smul_kronecker, smul_smul, smul_smul]
    congr 1
    have hhbarC : (hbar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hhbar
    push_cast
    field_simp [hhbarC]
    ring_nf
    simp [Complex.I_sq]
  have hW_eq : W = (fdot : ℂ) • (σX ⊗ₖ σI) := by
    unfold W workFlowOp
    have hI : (1 : Matrix (Fin 2) (Fin 2) ℂ) = σI := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σI]
    rw [hI, Matrix.smul_kronecker]
  have hanti : Q * W + W * Q = 0 := by
    rw [hQ_eq, hW_eq]
    have h1 : (σY ⊗ₖ σZ) * (σX ⊗ₖ σI) + (σX ⊗ₖ σI) * (σY ⊗ₖ σZ) =
        (σY * σX + σX * σY) ⊗ₖ σZ := by
      have hZI : σZ * σI = σZ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σZ, σI, Matrix.mul_apply, Fin.sum_univ_two]
      have hIZ : σI * σZ = σZ := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [σZ, σI, Matrix.mul_apply, Fin.sum_univ_two]
      simp only [← Matrix.mul_kronecker_mul, hZI, hIZ]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.add_apply, Matrix.kroneckerMap_apply]
      ring
    calc
      ((-(2 * f * g / hbar : ℝ) : ℂ)) • (σY ⊗ₖ σZ) * ((fdot : ℂ) • (σX ⊗ₖ σI)) +
          ((fdot : ℂ) • (σX ⊗ₖ σI)) * (((-(2 * f * g / hbar : ℝ) : ℂ)) • (σY ⊗ₖ σZ))
        = ((-(2 * f * g / hbar : ℝ) : ℂ) * (fdot : ℂ)) •
            ((σY ⊗ₖ σZ) * (σX ⊗ₖ σI) + (σX ⊗ₖ σI) * (σY ⊗ₖ σZ)) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add,
                mul_comm (fdot : ℂ)]
      _ = 0 := by rw [h1, hYX_anti]; ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩; simp
  have hcomm : Q * W - W * Q =
      (((4 * g * f * fdot / hbar : ℝ) : ℂ) * Complex.I) • (σZ ⊗ₖ σZ) := by
    rw [hQ_eq, hW_eq]
    have hZI : σZ * σI = σZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σZ, σI, Matrix.mul_apply, Fin.sum_univ_two]
    have hIZ : σI * σZ = σZ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [σZ, σI, Matrix.mul_apply, Fin.sum_univ_two]
    have h1 : (σY ⊗ₖ σZ) * (σX ⊗ₖ σI) - (σX ⊗ₖ σI) * (σY ⊗ₖ σZ) =
        (σY * σX - σX * σY) ⊗ₖ σZ := by
      simp only [← Matrix.mul_kronecker_mul, hZI, hIZ]
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      simp only [Matrix.sub_apply, Matrix.kroneckerMap_apply]
      ring
    calc
      ((-(2 * f * g / hbar : ℝ) : ℂ)) • (σY ⊗ₖ σZ) * ((fdot : ℂ) • (σX ⊗ₖ σI)) -
          ((fdot : ℂ) • (σX ⊗ₖ σI)) * (((-(2 * f * g / hbar : ℝ) : ℂ)) • (σY ⊗ₖ σZ))
        = ((-(2 * f * g / hbar : ℝ) : ℂ) * (fdot : ℂ)) •
            ((σY ⊗ₖ σZ) * (σX ⊗ₖ σI) - (σX ⊗ₖ σI) * (σY ⊗ₖ σZ)) := by
              simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_sub,
                mul_comm (fdot : ℂ)]
      _ = (((4 * g * f * fdot / hbar : ℝ) : ℂ) * Complex.I) • (σZ ⊗ₖ σZ) := by
            rw [h1, hYX_comm, Matrix.smul_kronecker, smul_smul]
            congr 1
            push_cast
            ring
  refine ⟨hQ_eq, hW_eq, hanti, hcomm, ?_⟩
  have hσXH : σX.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σX, Matrix.conjTranspose_apply]
  have hσZH : σZ.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σZ, Matrix.conjTranspose_apply]
  have hHSH : HS.IsHermitian := by
    unfold HS Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, hσXH.eq]; simp
  have hHSdotH : HSdot.IsHermitian := by
    unfold HSdot Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, hσXH.eq]; simp
  have hZZH : (σZ ⊗ₖ σZ).IsHermitian := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
      simp [σZ, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply]
  have hVSEH : VSE.IsHermitian := by
    unfold VSE Matrix.IsHermitian; rw [Matrix.conjTranspose_smul, hZZH.eq]; simp
  have hfl := flowOps_isHermitian hbar hHSH hHSdotH hVSEH
  have hrs := robertson_schrodinger_mixed ρ hfl.2.1 hfl.1
  have hcov_eq : mCov ρ Q W = (2 * g * f * fdot / hbar) *
      (mExpect ρ (σY ⊗ₖ σZ) * mExpect ρ (σX ⊗ₖ σI)) := by
    unfold mCov mExpect
    rw [hanti, Matrix.mul_zero, Matrix.trace_zero, Complex.zero_re, mul_zero, zero_sub, hQ_eq, hW_eq,
      Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul,
      smul_eq_mul, Complex.mul_re, Complex.mul_re]
    simp only [Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hcomm_norm : ‖mCommExpect ρ Q W‖ ^ 2 =
      (4 * g * f * fdot / hbar) ^ 2 * (mExpect ρ (σZ ⊗ₖ σZ)) ^ 2 := by
    unfold mCommExpect
    rw [hcomm, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_state_herm_real ρ hZZH,
      norm_mul, norm_mul, Complex.norm_real, Complex.norm_I, mul_one, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, sq_abs, sq_abs]
  rw [hcomm_norm, hcov_eq] at hrs
  have halg :
      (2 * g * f * fdot / hbar) ^ 2 *
          ((mExpect ρ (σZ ⊗ₖ σZ)) ^ 2 +
            (mExpect ρ (σY ⊗ₖ σZ)) ^ 2 * (mExpect ρ (σX ⊗ₖ σI)) ^ 2) =
        (1 / 4 : ℝ) * ((4 * g * f * fdot / hbar) ^ 2 * (mExpect ρ (σZ ⊗ₖ σZ)) ^ 2) +
          ((2 * g * f * fdot / hbar) *
            (mExpect ρ (σY ⊗ₖ σZ) * mExpect ρ (σX ⊗ₖ σI))) ^ 2 := by ring
  linarith [hrs.2.2, halg]

end TwoInteractingSpinsExample

section QuantumBatteries

variable {d dS dE : Type} [Fintype d] [DecidableEq d]
variable [Fintype dS] [DecidableEq dS] [Fintype dE] [DecidableEq dE]

/-- Closed quantum battery power operator `P_B^c = (-i / ℏ) [H₀, V_S]` (Eq. (31)). -/
def closedBatteryPowerOp (hbar : ℝ) (H₀ V_S : Matrix d d ℂ) : Matrix d d ℂ :=
  ((-Complex.I / (hbar : ℂ))) • (H₀ * V_S - V_S * H₀)

/-- Open quantum battery (system–environment) power operator `P_B = P_B^c ⊗ I + P_B^o`
where `P_B^o = (-i / ℏ) [H₀ ⊗ I, V_SE]` (Eqs. (38a)–(38c)). -/
def openBatteryPowerOpSE (hbar : ℝ) (H₀ V_S : Matrix dS dS ℂ)
    (V_SE : Matrix (dS × dE) (dS × dE) ℂ) : Matrix (dS × dE) (dS × dE) ℂ :=
  closedBatteryPowerOp hbar H₀ V_S ⊗ₖ (1 : Matrix dE dE ℂ) + heatFlowOp hbar H₀ V_SE

/-- Open quantum battery (Lindblad) power operator `P_B = P_B^c + D*[H₀]` (Eqs. (40c)–(40d)). -/
def openBatteryPowerOpLindblad {k : ℕ} (hbar : ℝ) (H₀ V_S : Matrix d d ℂ)
    (γ : Fin k → ℝ) (L : Fin k → Matrix d d ℂ) : Matrix d d ℂ :=
  closedBatteryPowerOp hbar H₀ V_S + lindbladAdjointDissipator γ L H₀

/-- **Closed quantum battery energy–power uncertainty relation (Eq. (32) of arXiv:2406.11974v3)**:
for Hermitian battery Hamiltonian `H₀` and charging potential `V_S`, `P_B^c` is Hermitian and
`(1 / 4) ‖⟨[H₀, P_B^c]⟩‖² + cov(H₀, P_B^c)² ≤ σ_{H₀}² · σ_{P_B^c}²`,
with `[H₀, P_B^c] = (-i / ℏ) [H₀, [H₀, V_S]]`. -/
theorem closed_battery_energy_power_ur (hbar : ℝ) (ρ : MState d) {H₀ V_S : Matrix d d ℂ}
    (hH₀ : H₀.IsHermitian) (hVS : V_S.IsHermitian) :
    let PB := closedBatteryPowerOp hbar H₀ V_S
    PB.IsHermitian ∧
      H₀ * PB - PB * H₀ = ((-Complex.I / (hbar : ℂ))) • (H₀ * (H₀ * V_S - V_S * H₀) -
        (H₀ * V_S - V_S * H₀) * H₀) ∧
      (1 / 4 : ℝ) * ‖mCommExpect ρ H₀ PB‖ ^ 2 + (mCov ρ H₀ PB) ^ 2 ≤ mVar ρ H₀ * mVar ρ PB := by
  intro PB
  have hPB : PB.IsHermitian := negI_div_comm_isHermitian hbar hH₀ hVS
  have hcomm : H₀ * PB - PB * H₀ = ((-Complex.I / (hbar : ℂ))) • (H₀ * (H₀ * V_S - V_S * H₀) -
      (H₀ * V_S - V_S * H₀) * H₀) := by
    unfold PB closedBatteryPowerOp
    rw [Matrix.mul_smul, Matrix.smul_mul, ← smul_sub]
  exact ⟨hPB, hcomm, (robertson_schrodinger_mixed ρ hH₀ hPB).2.2⟩

/-- **Open Lindblad quantum battery heat-dissipation relation (Eq. (41)) and energy–power
uncertainty relation (Sec. 5.2)**:
for `H_S = H₀ + V_S`, the Lindblad heat flow operator satisfies `D*[H_S] = P_B^o + D*[V_S]`,
`P_B = P_B^c + D*[H₀]` is Hermitian, and `(1/4) ‖⟨[H₀, P_B]⟩‖² + cov(H₀, P_B)² ≤ σ_{H₀}² σ_{P_B}²`. -/
theorem open_lindblad_battery_eq41_and_ur {k : ℕ} (hbar : ℝ) (ρ : MState d)
    {H₀ V_S : Matrix d d ℂ} (hH₀ : H₀.IsHermitian) (hVS : V_S.IsHermitian)
    (γ : Fin k → ℝ) (L : Fin k → Matrix d d ℂ) :
    let PB := openBatteryPowerOpLindblad hbar H₀ V_S γ L
    lindbladAdjointDissipator γ L (H₀ + V_S) =
        lindbladAdjointDissipator γ L H₀ + lindbladAdjointDissipator γ L V_S ∧
      PB.IsHermitian ∧
      (1 / 4 : ℝ) * ‖mCommExpect ρ H₀ PB‖ ^ 2 + (mCov ρ H₀ PB) ^ 2 ≤ mVar ρ H₀ * mVar ρ PB := by
  intro PB
  have hlin : lindbladAdjointDissipator γ L (H₀ + V_S) =
      lindbladAdjointDissipator γ L H₀ + lindbladAdjointDissipator γ L V_S := by
    unfold lindbladAdjointDissipator
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← smul_add]
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, smul_add]
    abel
  have hPBc : (closedBatteryPowerOp hbar H₀ V_S).IsHermitian :=
    negI_div_comm_isHermitian hbar hH₀ hVS
  have hPBo : (lindbladAdjointDissipator γ L H₀).IsHermitian :=
    (lindblad_adjoint_duality_and_hermitian γ L H₀ ρ.m).2 hH₀
  have hPB : PB.IsHermitian := hPBc.add hPBo
  exact ⟨hlin, hPB, (robertson_schrodinger_mixed ρ hH₀ hPB).2.2⟩

end QuantumBatteries

end QatlibQuantumInformation.Papers.ThermoFlowUR24
