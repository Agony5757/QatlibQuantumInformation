module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Uncertainty relation of mixed states by means of Wigner–Yanase–Dyson information (Li et al. 2009)

This module formalizes the mathematical framework and results of
D. Li, X. Li, F. Wang, H. Huang, X. Li, and L. C. Kwek,
*Uncertainty relation of mixed states by means of Wigner–Yanase–Dyson information*,
arXiv:0902.3729v1 (2009; Phys. Rev. A 79, 052106):

- Real powers `stateRpow ρ α` of a finite-dimensional density operator `ρ : MState d` via
  its spectral decomposition, together with the Wigner–Yanase–Dyson skew information
  `wydInfo ρ α X` (Eq. (5)), companion quantity `wydAntiInfo ρ α Y` (Eq. (6)),
  quantum uncertainty `wydUncertainty ρ α X` (`U_α`), and modified commutator expectation
  `lAlpha ρ α A B` (Eq. (7)).
- Spectral-basis representations Eqs. (A5), (A9), (A13), nonnegativity of `I_α` and `J_α`,
  variance domination `I_α(ρ, X) ≤ V(ρ, X)` (Sec. 2 (7)), pure-state equality (Sec. 2 (6)),
  and vanishing for commuting observables (Sec. 2 (8)).
- Explicit 2×2 counterexample from Section 2 (`λ₁ = 1/4, λ₂ = 3/4, α = 1/4`) disproving
  the naive generalization `I_α(ρ, A) J_α(ρ, B) ≥ (1/4) |Tr(ρ[A, B])|²` of Luo's Eq. (3).
- Conditional general uncertainty relations Eqs. (8)–(10) whenever all eigenvalue pairs satisfy
  `|λ_i^{|2α-1|} - λ_j^{|2α-1|}| ≤ |λ_i - λ_j|`, proved unconditionally for every qubit state
  (`d = Fin 2`, arbitrary `0 < α < 1`) and for arbitrary dimension at `α = 1/2` (recovering
  Luo's Eqs. (3)–(4)).
- **Refutation of the unconditional claim in Appendix A.4 (Eq. (A15)) and Eqs. (8), (10)** for
  `n ≥ 3`: an explicit qutrit counterexample (`ρ = diag(0, 1/100, 99/100)`, `α = 3/4`) where
  `I_α(ρ, A) J_α(ρ, B) = 10⁻⁴ < 81 / 10⁴ = (1/4) |l_α(ρ, A, B)|²`, locating the sign-magnitude
  error in Appendix A.4.
- Appendix B additivity of `I_α` and `J_α` on product states `ρ₁ ⊗ ρ₂` for local sums
  `A₁ ⊗ I + I ⊗ A₂` (Eqs. (B1)–(B3)).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.WYDInfoUR09

open scoped BigOperators Matrix ComplexOrder Kronecker
open Complex

section Definitions

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Eigenvalues of a finite-dimensional density matrix `ρ : MState d`. -/
def stateEig (ρ : MState d) : d → ℝ :=
  ρ.Hermitian.eigenvalues

/-- Eigenvector unitary matrix `U` diagonalizing `ρ : MState d`. -/
def stateU (ρ : MState d) : Matrix d d ℂ :=
  (ρ.Hermitian.eigenvectorUnitary : Matrix d d ℂ)

/-- Real power `ρ^α` defined via the spectral decomposition `U diag(λ_i^α) U†`.
Note that `(0 : ℝ) ^ (0 : ℝ) = 1`, so `stateRpow ρ 0 = 1` matches `Tr(ρ^0 [A, B]) = 0` at `α = 1/2`. -/
def stateRpow (ρ : MState d) (α : ℝ) : Matrix d d ℂ :=
  stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ α : ℝ) : ℂ)) * (stateU ρ)ᴴ

/-- Centered observable `X₀ = X - Tr(ρ X) I`. -/
def centeredObs (ρ : MState d) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  X - (ρ.m * X).trace • (1 : Matrix d d ℂ)

/-- Variance `V(ρ, X) = Re Tr(ρ X²) - (Re Tr(ρ X))²` (Eq. (2)). -/
def obsVar (ρ : MState d) (X : Matrix d d ℂ) : ℝ :=
  ((ρ.m * (X * X)).trace).re - (((ρ.m * X).trace).re) ^ 2

/-- Wigner–Yanase–Dyson skew information
`I_α(ρ, X) = Re Tr(ρ X²) - Re Tr(ρ^α X ρ^{1-α} X)` (Eq. (5)). -/
def wydInfo (ρ : MState d) (α : ℝ) (X : Matrix d d ℂ) : ℝ :=
  ((ρ.m * (X * X)).trace).re - ((stateRpow ρ α * X * stateRpow ρ (1 - α) * X).trace).re

/-- Companion Wigner–Yanase–Dyson quantity
`J_α(ρ, Y) = Re Tr(ρ Y₀²) + Re Tr(ρ^α Y₀ ρ^{1-α} Y₀)` (Eq. (6)). -/
def wydAntiInfo (ρ : MState d) (α : ℝ) (Y : Matrix d d ℂ) : ℝ :=
  ((ρ.m * (centeredObs ρ Y * centeredObs ρ Y)).trace).re +
    ((stateRpow ρ α * centeredObs ρ Y * stateRpow ρ (1 - α) * centeredObs ρ Y).trace).re

/-- Quantum uncertainty measure `U_α(ρ, X) = √(V(ρ, X)² - (V(ρ, X) - I_α(ρ, X))²)` (Sec. 2). -/
def wydUncertainty (ρ : MState d) (α : ℝ) (X : Matrix d d ℂ) : ℝ :=
  Real.sqrt (obsVar ρ X ^ 2 - (obsVar ρ X - wydInfo ρ α X) ^ 2)

/-- Modified commutator expectation `l_α(ρ, A, B) = Tr(ρ [A, B]) - Tr(ρ^{|2α-1|} [A, B])`
(Eq. (7) of arXiv:0902.3729v1). -/
def lAlpha (ρ : MState d) (α : ℝ) (A B : Matrix d d ℂ) : ℂ :=
  (ρ.m * (A * B - B * A)).trace - (stateRpow ρ |2 * α - 1| * (A * B - B * A)).trace

/-- Matrix of `X` transformed into the eigenbasis of `ρ`: `X̃ = U† X U`. -/
def eigenBasisMat (ρ : MState d) (X : Matrix d d ℂ) : Matrix d d ℂ :=
  (stateU ρ)ᴴ * X * stateU ρ

end Definitions

section SpectralIdentities

variable {d : Type} [Fintype d] [DecidableEq d]

lemma stateU_mul_conjTranspose (ρ : MState d) : stateU ρ * (stateU ρ)ᴴ = 1 := by
  exact Matrix.mem_unitaryGroup_iff.mp ρ.Hermitian.eigenvectorUnitary.2

lemma stateU_conjTranspose_mul (ρ : MState d) : (stateU ρ)ᴴ * stateU ρ = 1 := by
  exact Matrix.mem_unitaryGroup_iff'.mp ρ.Hermitian.eigenvectorUnitary.2

lemma stateEig_nonneg (ρ : MState d) (i : d) : 0 ≤ stateEig ρ i :=
  ρ.psd.eigenvalues_nonneg i

lemma stateEig_sum_eq_one (ρ : MState d) : ∑ i : d, stateEig ρ i = 1 := by
  have htr : ∑ i : d, ρ.M.H.eigenvalues i = ρ.M.trace := ρ.M.sum_eigenvalues_eq_trace
  rw [ρ.tr] at htr
  exact htr

lemma stateEig_le_one (ρ : MState d) (i : d) : stateEig ρ i ≤ 1 := by
  have hle : stateEig ρ i ≤ ∑ j : d, stateEig ρ j :=
    Finset.single_le_sum (fun j _ => stateEig_nonneg ρ j) (Finset.mem_univ i)
  linarith [stateEig_sum_eq_one ρ]

/-- Spectral decomposition `stateRpow ρ 1 = ρ.m`. -/
theorem stateRpow_one (ρ : MState d) : stateRpow ρ 1 = ρ.m := by
  unfold stateRpow stateU stateEig
  have hspec := ρ.Hermitian.spectral_theorem
  have hdiag :
      Matrix.diagonal (fun i => (((ρ.Hermitian.eigenvalues i) ^ (1 : ℝ) : ℝ) : ℂ)) =
        Matrix.diagonal (RCLike.ofReal ∘ ρ.Hermitian.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Real.rpow_one]
    · simp [hij]
  rw [hdiag]
  have hst : (ρ.Hermitian.eigenvectorUnitary : Matrix d d ℂ) *
      Matrix.diagonal (RCLike.ofReal ∘ ρ.Hermitian.eigenvalues) *
      (ρ.Hermitian.eigenvectorUnitary : Matrix d d ℂ)ᴴ = ρ.m := by
    simpa [Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hspec.symm
  exact hst

/-- Zeroth power `stateRpow ρ 0 = 1`. -/
theorem stateRpow_zero (ρ : MState d) : stateRpow ρ 0 = 1 := by
  unfold stateRpow
  have hdiag : Matrix.diagonal (fun i : d => (((stateEig ρ i) ^ (0 : ℝ) : ℝ) : ℂ)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdiag, Matrix.mul_one, stateU_mul_conjTranspose]

lemma eigenBasisMat_isHermitian (ρ : MState d) {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    (eigenBasisMat ρ X).IsHermitian := by
  unfold eigenBasisMat Matrix.IsHermitian
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    hX.eq, Matrix.mul_assoc]

lemma eigenBasisMat_symm (ρ : MState d) {X : Matrix d d ℂ} (hX : X.IsHermitian) (i j : d) :
    eigenBasisMat ρ X j i = star (eigenBasisMat ρ X i j) := by
  have hXh := eigenBasisMat_isHermitian ρ hX
  have := congrFun (congrFun hXh.eq j) i
  simpa [Matrix.conjTranspose_apply] using this.symm

/-- Trace formula `Tr(ρ^α X ρ^β Y)` in the eigenbasis of `ρ`. -/
theorem trace_stateRpow_mul_stateRpow_mul (ρ : MState d) (α β : ℝ) (X Y : Matrix d d ℂ) :
    (stateRpow ρ α * X * stateRpow ρ β * Y).trace =
      ∑ i : d, ∑ j : d,
        (((stateEig ρ i) ^ α * (stateEig ρ j) ^ β : ℝ) : ℂ) *
          (eigenBasisMat ρ X i j * eigenBasisMat ρ Y j i) := by
  unfold stateRpow eigenBasisMat
  let U := stateU ρ
  let Dα := Matrix.diagonal (fun i : d => (((stateEig ρ i) ^ α : ℝ) : ℂ))
  let Dβ := Matrix.diagonal (fun i : d => (((stateEig ρ i) ^ β : ℝ) : ℂ))
  have hcyc :
      (U * Dα * Uᴴ * X * (U * Dβ * Uᴴ) * Y).trace =
        (Dα * (Uᴴ * X * U) * Dβ * (Uᴴ * Y * U)).trace := by
    have h1 :
        U * Dα * Uᴴ * X * (U * Dβ * Uᴴ) * Y =
          U * (Dα * (Uᴴ * X * U) * Dβ * (Uᴴ * Y)) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Dα, Dβ, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    ∑ k : d, (∑ j : d, (∑ l : d, (if i = l then (((stateEig ρ i) ^ α : ℝ) : ℂ) else 0) *
          (Uᴴ * X * U) l j) * (if j = k then (((stateEig ρ j) ^ β : ℝ) : ℂ) else 0)) *
        (Uᴴ * Y * U) k i
      = ∑ k : d, (((((stateEig ρ i) ^ α : ℝ) : ℂ) * (Uᴴ * X * U) i k) *
          (((stateEig ρ k) ^ β : ℝ) : ℂ)) * (Uᴴ * Y * U) k i := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hli; simp [Ne.symm hli]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro j _ hjk; simp [hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    _ = ∑ j : d, (((stateEig ρ i) ^ α * (stateEig ρ j) ^ β : ℝ) : ℂ) *
          ((Uᴴ * X * U) i j * (Uᴴ * Y * U) j i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring

lemma trace_herm_mul_self_spectral (ρ : MState d) {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    ((ρ.m * (X * X)).trace).re =
      ∑ i : d, ∑ j : d, stateEig ρ i * ‖eigenBasisMat ρ X i j‖ ^ 2 := by
  have h1 : (ρ.m * (X * X)).trace = (stateRpow ρ 1 * X * stateRpow ρ 0 * X).trace := by
    rw [stateRpow_one, stateRpow_zero, Matrix.mul_one, Matrix.mul_assoc]
  rw [h1, trace_stateRpow_mul_stateRpow_mul]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eigenBasisMat_symm ρ hX i j, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
    Real.rpow_one, Real.rpow_zero, mul_one]
  norm_cast

lemma trace_rpow_herm_spectral (ρ : MState d) (α : ℝ) {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    ((stateRpow ρ α * X * stateRpow ρ (1 - α) * X).trace).re =
      ∑ i : d, ∑ j : d,
        (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) *
          ‖eigenBasisMat ρ X i j‖ ^ 2 := by
  rw [trace_stateRpow_mul_stateRpow_mul]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [eigenBasisMat_symm ρ hX i j, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  norm_cast

/-- Symmetrized double-sum representation of `I_α(ρ, X)` (Eq. (A5) of arXiv:0902.3729v1). -/
theorem wydInfo_spectral (ρ : MState d) {α : ℝ} {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    wydInfo ρ α X =
      (1 / 2 : ℝ) * ∑ i : d, ∑ j : d,
        (stateEig ρ i + stateEig ρ j -
          (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) -
          (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) *
          ‖eigenBasisMat ρ X i j‖ ^ 2 := by
  unfold wydInfo
  rw [trace_herm_mul_self_spectral ρ hX, trace_rpow_herm_spectral ρ α hX]
  have hnorm_sym : ∀ i j : d, ‖eigenBasisMat ρ X j i‖ ^ 2 = ‖eigenBasisMat ρ X i j‖ ^ 2 := by
    intro i j
    rw [eigenBasisMat_symm ρ hX i j, norm_star]
  have hswap1 :
      ∑ i : d, ∑ j : d, stateEig ρ j * ‖eigenBasisMat ρ X i j‖ ^ 2 =
        ∑ i : d, ∑ j : d, stateEig ρ i * ‖eigenBasisMat ρ X i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hnorm_sym j i]
  have hswap2 :
      ∑ i : d, ∑ j : d,
          (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α) *
            ‖eigenBasisMat ρ X i j‖ ^ 2 =
        ∑ i : d, ∑ j : d,
          (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) *
            ‖eigenBasisMat ρ X i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hnorm_sym j i]
  have hexp :
      ∑ i : d, ∑ j : d,
          (stateEig ρ i + stateEig ρ j -
            (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) -
            (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) *
            ‖eigenBasisMat ρ X i j‖ ^ 2 =
        (∑ i : d, ∑ j : d, stateEig ρ i * ‖eigenBasisMat ρ X i j‖ ^ 2) +
          (∑ i : d, ∑ j : d, stateEig ρ j * ‖eigenBasisMat ρ X i j‖ ^ 2) -
          (∑ i : d, ∑ j : d,
            (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) *
              ‖eigenBasisMat ρ X i j‖ ^ 2) -
          (∑ i : d, ∑ j : d,
            (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α) *
              ‖eigenBasisMat ρ X i j‖ ^ 2) := by
    simp_rw [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hexp, hswap1, hswap2]
  ring

/-- Helper: `x + y - x^α y^{1-α} - y^α x^{1-α} = (x^α - y^α)(x^{1-α} - y^{1-α}) ≥ 0`
for `x, y ≥ 0` and `0 < α < 1`. -/
lemma wyd_coeff_nonneg {x y α : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hα0 : 0 < α) (hα1 : α < 1) :
    0 ≤ x + y - x ^ α * y ^ (1 - α) - y ^ α * x ^ (1 - α) := by
  have hx1 : x ^ α * x ^ (1 - α) = x := by
    by_cases hx0 : x = 0
    · subst hx0; rw [Real.zero_rpow hα0.ne', zero_mul]
    · rw [← Real.rpow_add (lt_of_le_of_ne hx (Ne.symm hx0)), add_sub_cancel, Real.rpow_one]
  have hy1 : y ^ α * y ^ (1 - α) = y := by
    by_cases hy0 : y = 0
    · subst hy0; rw [Real.zero_rpow hα0.ne', zero_mul]
    · rw [← Real.rpow_add (lt_of_le_of_ne hy (Ne.symm hy0)), add_sub_cancel, Real.rpow_one]
  have hfac :
      x + y - x ^ α * y ^ (1 - α) - y ^ α * x ^ (1 - α) =
        (x ^ α - y ^ α) * (x ^ (1 - α) - y ^ (1 - α)) := by
    linarith [hx1, hy1]
  rw [hfac]
  rcases le_total x y with hxy | hyx
  · have h1 : x ^ α ≤ y ^ α := Real.rpow_le_rpow hx hxy hα0.le
    have h2 : x ^ (1 - α) ≤ y ^ (1 - α) := Real.rpow_le_rpow hx hxy (by linarith)
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h1) (sub_nonpos.mpr h2)
  · have h1 : y ^ α ≤ x ^ α := Real.rpow_le_rpow hy hyx hα0.le
    have h2 : y ^ (1 - α) ≤ x ^ (1 - α) := Real.rpow_le_rpow hy hyx (by linarith)
    exact mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)

/-- Nonnegativity of Wigner–Yanase–Dyson skew information `I_α(ρ, X) ≥ 0` for `0 < α < 1`. -/
theorem wydInfo_nonneg (ρ : MState d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {X : Matrix d d ℂ} (hX : X.IsHermitian) : 0 ≤ wydInfo ρ α X := by
  rw [wydInfo_spectral ρ hX]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  exact mul_nonneg (wyd_coeff_nonneg (stateEig_nonneg ρ i) (stateEig_nonneg ρ j) hα0 hα1)
    (sq_nonneg _)

private lemma trace_state_mul_herm_real (ρ : MState d) {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    (ρ.m * X).trace = (((ρ.m * X).trace).re : ℂ) := by
  have hconj : star (ρ.m * X).trace = (ρ.m * X).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hX.eq, ρ.Hermitian.eq,
      Matrix.trace_mul_comm]
  apply Complex.ext
  · rfl
  · have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    rw [Complex.ofReal_im]
    linarith

private lemma centeredObs_isHermitian (ρ : MState d) {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    (centeredObs ρ X).IsHermitian := by
  unfold centeredObs Matrix.IsHermitian
  rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_one, hX.eq,
    trace_state_mul_herm_real ρ hX]
  simp

private lemma eigenBasisMat_centeredObs_offdiag (ρ : MState d) (X : Matrix d d ℂ) {i j : d}
    (hij : i ≠ j) :
    eigenBasisMat ρ (centeredObs ρ X) i j = eigenBasisMat ρ X i j := by
  unfold eigenBasisMat centeredObs
  rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
    stateU_conjTranspose_mul]
  simp [hij]

/-- Shifting a Hermitian observable by a real scalar leaves `I_α(ρ, X)` invariant (Eq. (5)). -/
theorem wydInfo_centered (ρ : MState d) {α : ℝ} (hα0 : 0 < α) (_hα1 : α < 1)
    {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    wydInfo ρ α (centeredObs ρ X) = wydInfo ρ α X := by
  rw [wydInfo_spectral ρ (centeredObs_isHermitian ρ hX), wydInfo_spectral ρ hX]
  congr 1
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hij : i = j
  · subst hij
    have hdiag : (stateEig ρ i) ^ α * (stateEig ρ i) ^ (1 - α) = stateEig ρ i := by
      by_cases h0 : stateEig ρ i = 0
      · rw [h0, Real.zero_rpow hα0.ne', zero_mul]
      · rw [← Real.rpow_add (lt_of_le_of_ne (stateEig_nonneg ρ i) (Ne.symm h0)),
          add_sub_cancel, Real.rpow_one]
    have hzero : stateEig ρ i + stateEig ρ i -
        (stateEig ρ i) ^ α * (stateEig ρ i) ^ (1 - α) -
        (stateEig ρ i) ^ α * (stateEig ρ i) ^ (1 - α) = 0 := by linarith
    rw [hzero, zero_mul, zero_mul]
  · rw [eigenBasisMat_centeredObs_offdiag ρ X hij]

/-- Symmetrized double-sum representation of `J_α(ρ, Y)` (Eq. (A9) of arXiv:0902.3729v1). -/
theorem wydAntiInfo_spectral (ρ : MState d) {α : ℝ} {Y : Matrix d d ℂ} (hY : Y.IsHermitian) :
    wydAntiInfo ρ α Y =
      (1 / 2 : ℝ) * ∑ i : d, ∑ j : d,
        (stateEig ρ i + stateEig ρ j +
          (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) +
          (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) *
          ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2 := by
  have hY0 := centeredObs_isHermitian ρ hY
  unfold wydAntiInfo
  rw [trace_herm_mul_self_spectral ρ hY0, trace_rpow_herm_spectral ρ α hY0]
  have hnorm_sym : ∀ i j : d,
      ‖eigenBasisMat ρ (centeredObs ρ Y) j i‖ ^ 2 =
        ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2 := by
    intro i j
    rw [eigenBasisMat_symm ρ hY0 i j, norm_star]
  have hswap1 :
      ∑ i : d, ∑ j : d, stateEig ρ j * ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2 =
        ∑ i : d, ∑ j : d, stateEig ρ i * ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hnorm_sym j i]
  have hswap2 :
      ∑ i : d, ∑ j : d,
          (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α) *
            ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2 =
        ∑ i : d, ∑ j : d,
          (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) *
            ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [hnorm_sym j i]
  have hexp :
      ∑ i : d, ∑ j : d,
          (stateEig ρ i + stateEig ρ j +
            (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) +
            (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) *
            ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2 =
        (∑ i : d, ∑ j : d, stateEig ρ i * ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2) +
          (∑ i : d, ∑ j : d, stateEig ρ j * ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2) +
          (∑ i : d, ∑ j : d,
            (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) *
              ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2) +
          (∑ i : d, ∑ j : d,
            (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α) *
              ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2) := by
    simp_rw [add_mul, Finset.sum_add_distrib]
  rw [hexp, hswap1, hswap2]
  ring

/-- Nonnegativity of `J_α(ρ, Y)` (Sec. 2 / Eq. (A9)). -/
theorem wydAntiInfo_nonneg (ρ : MState d) (α : ℝ) {Y : Matrix d d ℂ} (hY : Y.IsHermitian) :
    0 ≤ wydAntiInfo ρ α Y := by
  rw [wydAntiInfo_spectral ρ hY]
  refine mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_)
  have hi := stateEig_nonneg ρ i
  have hj := stateEig_nonneg ρ j
  have h1 : 0 ≤ (stateEig ρ i) ^ α := Real.rpow_nonneg hi _
  have h2 : 0 ≤ (stateEig ρ j) ^ (1 - α) := Real.rpow_nonneg hj _
  have h3 : 0 ≤ (stateEig ρ j) ^ α := Real.rpow_nonneg hj _
  have h4 : 0 ≤ (stateEig ρ i) ^ (1 - α) := Real.rpow_nonneg hi _
  exact mul_nonneg (by nlinarith) (sq_nonneg _)

/-- Variance domination `I_α(ρ, X) ≤ V(ρ, X)` (Sec. 2 property (7)) and
`U_α(ρ, X) = √(I_α(ρ, X) J_α(ρ, X))` (Sec. 3). -/
theorem wydInfo_le_obsVar_and_uncertainty (ρ : MState d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {X : Matrix d d ℂ} (hX : X.IsHermitian) :
    wydInfo ρ α X ≤ obsVar ρ X ∧
      wydInfo ρ α X + wydAntiInfo ρ α X = 2 * obsVar ρ X ∧
      wydUncertainty ρ α X = Real.sqrt (wydInfo ρ α X * wydAntiInfo ρ α X) := by
  have htr_real := trace_state_mul_herm_real ρ hX
  have hvar_eq : obsVar ρ X = ((ρ.m * (centeredObs ρ X * centeredObs ρ X)).trace).re := by
    unfold obsVar centeredObs
    set c : ℂ := (ρ.m * X).trace
    have hmul :
        ρ.m * ((X - c • 1) * (X - c • 1)) =
          ρ.m * (X * X) - (2 * c) • (ρ.m * X) + (c * c) • ρ.m := by
      ext i j
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [hmul, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, ρ.tr']
    simp only [smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re]
    have hc_eq : (ρ.m * X).trace = (((ρ.m * X).trace).re : ℂ) := htr_real
    change (ρ.m * (X * X)).trace.re - ((ρ.m * X).trace.re) ^ 2 =
      (ρ.m * (X * X)).trace.re - (2 * (ρ.m * X).trace * (ρ.m * X).trace).re +
        ((ρ.m * X).trace * (ρ.m * X).trace).re
    rw [hc_eq]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.re_ofNat,
      Complex.im_ofNat]
    ring
  have hsum : wydInfo ρ α X + wydAntiInfo ρ α X = 2 * obsVar ρ X := by
    rw [← wydInfo_centered ρ hα0 hα1 hX]
    unfold wydInfo wydAntiInfo
    rw [hvar_eq]
    ring
  have hle : wydInfo ρ α X ≤ obsVar ρ X := by
    rw [← wydInfo_centered ρ hα0 hα1 hX]
    unfold wydInfo
    rw [hvar_eq, trace_rpow_herm_spectral ρ α (centeredObs_isHermitian ρ hX)]
    have hnn : 0 ≤ ∑ i : d, ∑ j : d,
        (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) *
          ‖eigenBasisMat ρ (centeredObs ρ X) i j‖ ^ 2 :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
        mul_nonneg (mul_nonneg (Real.rpow_nonneg (stateEig_nonneg ρ i) _)
          (Real.rpow_nonneg (stateEig_nonneg ρ j) _)) (sq_nonneg _)
    linarith
  have hU : wydUncertainty ρ α X = Real.sqrt (wydInfo ρ α X * wydAntiInfo ρ α X) := by
    unfold wydUncertainty
    congr 1
    have hJ : wydAntiInfo ρ α X = 2 * obsVar ρ X - wydInfo ρ α X := by linarith
    rw [hJ]
    ring
  exact ⟨hle, hsum, hU⟩

/-- Vanishing of `I_α(ρ, X)` when `X` commutes with `ρ` (Sec. 2 property (8)). -/
theorem wydInfo_eq_zero_of_commute (ρ : MState d) {α : ℝ} (hα0 : 0 < α) (_hα1 : α < 1)
    {X : Matrix d d ℂ} (hX : X.IsHermitian) (hcomm : ρ.m * X = X * ρ.m) :
    wydInfo ρ α X = 0 := by
  rw [wydInfo_spectral ρ hX]
  have hcomm_eig : ∀ i j : d,
      ((stateEig ρ i : ℂ) - (stateEig ρ j : ℂ)) * eigenBasisMat ρ X i j = 0 := by
    intro i j
    have hUcomm :
        (stateU ρ)ᴴ * (ρ.m * X) * stateU ρ = (stateU ρ)ᴴ * (X * ρ.m) * stateU ρ := by
      rw [hcomm]
    have hdiag : (stateU ρ)ᴴ * ρ.m * stateU ρ =
        Matrix.diagonal (fun k : d => ((stateEig ρ k : ℝ) : ℂ)) := by
      rw [← stateRpow_one ρ]
      unfold stateRpow
      calc
        (stateU ρ)ᴴ * (stateU ρ * Matrix.diagonal (fun k => (((stateEig ρ k) ^ (1 : ℝ) : ℝ) : ℂ)) *
            (stateU ρ)ᴴ) * stateU ρ
          = ((stateU ρ)ᴴ * stateU ρ) *
              Matrix.diagonal (fun k => (((stateEig ρ k) ^ (1 : ℝ) : ℝ) : ℂ)) *
              ((stateU ρ)ᴴ * stateU ρ) := by simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun k => ((stateEig ρ k : ℝ) : ℂ)) := by
              rw [stateU_conjTranspose_mul, Matrix.one_mul, Matrix.mul_one]
              ext a b
              by_cases hab : a = b
              · subst hab; simp [Real.rpow_one]
              · simp [hab]
    have hleft :
        (stateU ρ)ᴴ * (ρ.m * X) * stateU ρ =
          Matrix.diagonal (fun k : d => ((stateEig ρ k : ℝ) : ℂ)) * eigenBasisMat ρ X := by
      unfold eigenBasisMat
      rw [← hdiag]
      calc
        (stateU ρ)ᴴ * (ρ.m * X) * stateU ρ
          = (stateU ρ)ᴴ * ρ.m * (1 * X) * stateU ρ := by rw [Matrix.one_mul]; simp only [Matrix.mul_assoc]
        _ = (stateU ρ)ᴴ * ρ.m * ((stateU ρ * (stateU ρ)ᴴ) * X) * stateU ρ := by
              rw [stateU_mul_conjTranspose]
        _ = (stateU ρ)ᴴ * ρ.m * stateU ρ * ((stateU ρ)ᴴ * X * stateU ρ) := by
              simp only [Matrix.mul_assoc]
    have hright :
        (stateU ρ)ᴴ * (X * ρ.m) * stateU ρ =
          eigenBasisMat ρ X * Matrix.diagonal (fun k : d => ((stateEig ρ k : ℝ) : ℂ)) := by
      unfold eigenBasisMat
      rw [← hdiag]
      calc
        (stateU ρ)ᴴ * (X * ρ.m) * stateU ρ
          = (stateU ρ)ᴴ * (X * 1) * ρ.m * stateU ρ := by rw [Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (stateU ρ)ᴴ * (X * (stateU ρ * (stateU ρ)ᴴ)) * ρ.m * stateU ρ := by
              rw [stateU_mul_conjTranspose]
        _ = (stateU ρ)ᴴ * X * stateU ρ * ((stateU ρ)ᴴ * ρ.m * stateU ρ) := by
              simp only [Matrix.mul_assoc]
    rw [hleft, hright] at hUcomm
    have hij := congrFun (congrFun hUcomm i) j
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal] at hij
    linear_combination hij
  have hsum0 :
      ∑ i : d, ∑ j : d,
        (stateEig ρ i + stateEig ρ j -
          (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) -
          (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) *
          ‖eigenBasisMat ρ X i j‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
    by_cases hlam : stateEig ρ i = stateEig ρ j
    · rw [hlam]
      have hdiag : (stateEig ρ j) ^ α * (stateEig ρ j) ^ (1 - α) = stateEig ρ j := by
        by_cases h0 : stateEig ρ j = 0
        · rw [h0, Real.zero_rpow hα0.ne', zero_mul]
        · rw [← Real.rpow_add (lt_of_le_of_ne (stateEig_nonneg ρ j) (Ne.symm h0)),
            add_sub_cancel, Real.rpow_one]
      have hzero : stateEig ρ j + stateEig ρ j -
          (stateEig ρ j) ^ α * (stateEig ρ j) ^ (1 - α) -
          (stateEig ρ j) ^ α * (stateEig ρ j) ^ (1 - α) = 0 := by linarith
      rw [hzero, zero_mul]
    · have hne : ((stateEig ρ i : ℂ) - (stateEig ρ j : ℂ)) ≠ 0 := by
        intro h
        exact hlam (Complex.ofReal_injective (sub_eq_zero.mp h))
      have hXij : eigenBasisMat ρ X i j = 0 := (mul_eq_zero.mp (hcomm_eig i j)).resolve_left hne
      simp [hXij]
  rw [hsum0, mul_zero]

/-- Spectral formula for the commutator trace `Tr(ρ^p [A, B])` (Eqs. (A11)–(A12)). -/
lemma trace_stateRpow_comm_spectral (ρ : MState d) (p : ℝ)
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (stateRpow ρ p * (A * B - B * A)).trace =
      Complex.I * ((∑ i : d, ∑ j : d,
        ((stateEig ρ i) ^ p - (stateEig ρ j) ^ p) *
          (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i).im : ℝ) : ℂ) := by
  have h1 :
      (stateRpow ρ p * (A * B - B * A)).trace =
        (stateRpow ρ p * A * stateRpow ρ 0 * B).trace -
          (stateRpow ρ p * B * stateRpow ρ 0 * A).trace := by
    rw [Matrix.mul_sub, Matrix.trace_sub, stateRpow_zero, Matrix.mul_one, Matrix.mul_one,
      Matrix.mul_assoc, Matrix.mul_assoc]
  rw [h1, trace_stateRpow_mul_stateRpow_mul, trace_stateRpow_mul_stateRpow_mul]
  have hconj : ∀ i j : d,
      eigenBasisMat ρ B i j * eigenBasisMat ρ A j i =
        star (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i) := by
    intro i j
    rw [eigenBasisMat_symm ρ hA i j, eigenBasisMat_symm ρ hB j i, star_mul, mul_comm]
  have hswap :
      ∑ i : d, ∑ j : d,
          (((stateEig ρ i) ^ p * (stateEig ρ j) ^ (0 : ℝ) : ℝ) : ℂ) *
            (eigenBasisMat ρ B i j * eigenBasisMat ρ A j i) =
        ∑ i : d, ∑ j : d,
          (((stateEig ρ j) ^ p : ℝ) : ℂ) *
            (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.rpow_zero, mul_one, mul_comm (eigenBasisMat ρ B j i)]
  have hfirst :
      ∑ i : d, ∑ j : d,
          (((stateEig ρ i) ^ p * (stateEig ρ j) ^ (0 : ℝ) : ℝ) : ℂ) *
            (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i) =
        ∑ i : d, ∑ j : d,
          (((stateEig ρ i) ^ p : ℝ) : ℂ) *
            (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i) := by
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Real.rpow_zero, mul_one]
  rw [hfirst, hswap]
  have hdiff :
      (∑ i : d, ∑ j : d, (((stateEig ρ i) ^ p : ℝ) : ℂ) *
          (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i)) -
        (∑ i : d, ∑ j : d, (((stateEig ρ j) ^ p : ℝ) : ℂ) *
          (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i)) =
        ∑ i : d, ∑ j : d, ((((stateEig ρ i) ^ p - (stateEig ρ j) ^ p : ℝ) : ℂ)) *
          (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i) := by
    simp_rw [← Finset.sum_sub_distrib, ← sub_mul, Complex.ofReal_sub]
  rw [hdiff]
  have hre_zero :
      (∑ i : d, ∑ j : d,
        ((stateEig ρ i) ^ p - (stateEig ρ j) ^ p) *
          (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i).re) = 0 := by
    have hre_sym : ∀ i j : d,
        (eigenBasisMat ρ A j i * eigenBasisMat ρ B i j).re =
          (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i).re := by
      intro i j
      have h1' : eigenBasisMat ρ A j i * eigenBasisMat ρ B i j =
          star (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i) := by
        rw [mul_comm, hconj]
      rw [h1', Complex.star_def, Complex.conj_re]
    have hsw :
        ∑ i : d, ∑ j : d,
            ((stateEig ρ i) ^ p - (stateEig ρ j) ^ p) *
              (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i).re =
          -(∑ i : d, ∑ j : d,
            ((stateEig ρ i) ^ p - (stateEig ρ j) ^ p) *
              (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i).re) := by
      conv_lhs => rw [Finset.sum_comm]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hre_sym i j]
      ring
    linarith
  apply Complex.ext
  · simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, sub_zero, zero_sub]
    simpa using hre_zero
  · simp only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, zero_mul, one_mul, add_zero, zero_add]

/-- Spectral formula for `‖l_α(ρ, A, B)‖` (Eq. (A13) of arXiv:0902.3729v1). -/
theorem norm_lAlpha_spectral (ρ : MState d) (α : ℝ)
    {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖lAlpha ρ α A B‖ =
      abs (∑ i : d, ∑ j : d,
        ((stateEig ρ i - stateEig ρ j) -
          ((stateEig ρ i) ^ |2 * α - 1| - (stateEig ρ j) ^ |2 * α - 1|)) *
          (eigenBasisMat ρ A i j * eigenBasisMat ρ B j i).im) := by
  unfold lAlpha
  have h1 : (ρ.m * (A * B - B * A)).trace = (stateRpow ρ 1 * (A * B - B * A)).trace := by
    rw [stateRpow_one]
  rw [h1, trace_stateRpow_comm_spectral ρ 1 hA hB,
    trace_stateRpow_comm_spectral ρ |2 * α - 1| hA hB]
  rw [← mul_sub, norm_mul, Complex.norm_I, one_mul, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs]
  congr 1
  simp only [Real.rpow_one, ← Finset.sum_sub_distrib, ← sub_mul]

end SpectralIdentities

section UncertaintyRelations

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Core scalar inequality Eq. (A15) under the dominance condition
`|x^{|2α-1|} - y^{|2α-1|}| ≤ |x - y|` (which holds for all `0 ≤ x, y ≤ 1` with `x + y = 1`,
and at `α = 1/2` for all `x, y ≥ 0`). -/
theorem eqA15_scalar_of_dominance {x y α : ℝ} (hx0 : 0 ≤ x) (hy0 : 0 ≤ y)
    (hx1 : x ≤ 1) (hy1 : y ≤ 1) (hα0 : 0 < α) (hα1 : α < 1)
    (hdom : abs (x ^ |2 * α - 1| - y ^ |2 * α - 1|) ≤ |x - y|) :
    ((x - y) - (x ^ |2 * α - 1| - y ^ |2 * α - 1|)) ^ 2 ≤
      (x + y) ^ 2 - (x ^ α * y ^ (1 - α) + y ^ α * x ^ (1 - α)) ^ 2 := by
  suffices hge : ∀ β : ℝ, 1 / 2 ≤ β → β < 1 →
      abs (x ^ (2 * β - 1) - y ^ (2 * β - 1)) ≤ |x - y| →
      ((x - y) - (x ^ (2 * β - 1) - y ^ (2 * β - 1))) ^ 2 ≤
        (x + y) ^ 2 - (x ^ β * y ^ (1 - β) + y ^ β * x ^ (1 - β)) ^ 2 by
    by_cases hhalf : 1 / 2 ≤ α
    · have habs : |2 * α - 1| = 2 * α - 1 := abs_of_nonneg (by linarith)
      rw [habs] at hdom ⊢
      exact hge α hhalf hα1 hdom
    · have hβ_ge : 1 / 2 ≤ 1 - α := by linarith
      have hβ_lt : 1 - α < 1 := by linarith
      have habs : |2 * α - 1| = 2 * (1 - α) - 1 := by
        rw [abs_of_neg (by linarith)]; ring
      rw [habs] at hdom ⊢
      have hres := hge (1 - α) hβ_ge hβ_lt hdom
      have h1ma : 1 - (1 - α) = α := by ring
      rw [h1ma] at hres
      have hcomm :
          x ^ (1 - α) * y ^ α + y ^ (1 - α) * x ^ α =
            x ^ α * y ^ (1 - α) + y ^ α * x ^ (1 - α) := by ring
      rwa [hcomm] at hres
  intro β hβ0 hβ1 hdomβ
  have hid :
      (x + y) ^ 2 - (x ^ β * y ^ (1 - β) + y ^ β * x ^ (1 - β)) ^ 2 =
        (x - y) ^ 2 - (x ^ β * y ^ (1 - β) - y ^ β * x ^ (1 - β)) ^ 2 := by
    have hxy : (x ^ β * y ^ (1 - β)) * (y ^ β * x ^ (1 - β)) = x * y := by
      have hx_pow : x ^ β * x ^ (1 - β) = x := by
        by_cases hx0' : x = 0
        · subst hx0'; rw [Real.zero_rpow (by linarith : β ≠ 0), zero_mul]
        · rw [← Real.rpow_add (lt_of_le_of_ne hx0 (Ne.symm hx0')), add_sub_cancel, Real.rpow_one]
      have hy_pow : y ^ β * y ^ (1 - β) = y := by
        by_cases hy0' : y = 0
        · subst hy0'; rw [Real.zero_rpow (by linarith : β ≠ 0), zero_mul]
        · rw [← Real.rpow_add (lt_of_le_of_ne hy0 (Ne.symm hy0')), add_sub_cancel, Real.rpow_one]
      calc
        (x ^ β * y ^ (1 - β)) * (y ^ β * x ^ (1 - β))
          = (x ^ β * x ^ (1 - β)) * (y ^ β * y ^ (1 - β)) := by ring
        _ = x * y := by rw [hx_pow, hy_pow]
    nlinarith [hxy]
  rw [hid]
  have hfac :
      x ^ β * y ^ (1 - β) - y ^ β * x ^ (1 - β) =
        x ^ (1 - β) * y ^ (1 - β) * (x ^ (2 * β - 1) - y ^ (2 * β - 1)) := by
    by_cases hx0' : x = 0
    · subst hx0'
      rw [Real.zero_rpow (by linarith : β ≠ 0), Real.zero_rpow (by linarith : 1 - β ≠ 0)]
      ring
    · by_cases hy0' : y = 0
      · subst hy0'
        rw [Real.zero_rpow (by linarith : β ≠ 0), Real.zero_rpow (by linarith : 1 - β ≠ 0)]
        ring
      · have hxpos : 0 < x := lt_of_le_of_ne hx0 (Ne.symm hx0')
        have hypos : 0 < y := lt_of_le_of_ne hy0 (Ne.symm hy0')
        have hxβ : x ^ (1 - β) * x ^ (2 * β - 1) = x ^ β := by
          rw [← Real.rpow_add hxpos]; congr 1; ring
        have hyβ : y ^ (1 - β) * y ^ (2 * β - 1) = y ^ β := by
          rw [← Real.rpow_add hypos]; congr 1; ring
        linear_combination y ^ (1 - β) * hxβ.symm - x ^ (1 - β) * hyβ.symm
  have hcoeff_le : x ^ (1 - β) * y ^ (1 - β) ≤ 1 := by
    have h1 : x ^ (1 - β) ≤ 1 := Real.rpow_le_one hx0 hx1 (by linarith)
    have h2 : y ^ (1 - β) ≤ 1 := Real.rpow_le_one hy0 hy1 (by linarith)
    have h1n : 0 ≤ x ^ (1 - β) := Real.rpow_nonneg hx0 _
    have h2n : 0 ≤ y ^ (1 - β) := Real.rpow_nonneg hy0 _
    nlinarith
  have hcoeff_nn : 0 ≤ x ^ (1 - β) * y ^ (1 - β) :=
    mul_nonneg (Real.rpow_nonneg hx0 _) (Real.rpow_nonneg hy0 _)
  have hstep1 :
      (x ^ β * y ^ (1 - β) - y ^ β * x ^ (1 - β)) ^ 2 ≤
        (x ^ (2 * β - 1) - y ^ (2 * β - 1)) ^ 2 := by
    rw [hfac, mul_pow]
    have hc2 : (x ^ (1 - β) * y ^ (1 - β)) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg (x ^ (2 * β - 1) - y ^ (2 * β - 1))]
  set a : ℝ := x - y
  set b : ℝ := x ^ (2 * β - 1) - y ^ (2 * β - 1)
  have hsign : 0 ≤ a * b := by
    rcases le_total x y with hxy | hyx
    · have ha : a ≤ 0 := sub_nonpos.mpr hxy
      have hb : b ≤ 0 := sub_nonpos.mpr (Real.rpow_le_rpow hx0 hxy (by linarith))
      exact mul_nonneg_of_nonpos_of_nonpos ha hb
    · have ha : 0 ≤ a := sub_nonneg.mpr hyx
      have hb : 0 ≤ b := sub_nonneg.mpr (Real.rpow_le_rpow hy0 hyx (by linarith))
      exact mul_nonneg ha hb
  have hab_sq : b ^ 2 ≤ a * b := by
    have h1 : |b| * |b| ≤ |a| * |b| := mul_le_mul_of_nonneg_right hdomβ (abs_nonneg b)
    rw [← abs_mul, abs_of_nonneg (mul_self_nonneg b), ← abs_mul, abs_of_nonneg hsign, ← sq] at h1
    exact h1
  nlinarith

/-- **General WYD uncertainty relations (Eqs. (8)–(10) of arXiv:0902.3729v1)** under the
eigenvalue dominance condition `∀ i j, |λ_i^{|2α-1|} - λ_j^{|2α-1|}| ≤ |λ_i - λ_j|`. -/
theorem wyd_uncertainty_relations_of_dominance (ρ : MState d) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hdom : ∀ i j : d,
      abs ((stateEig ρ i) ^ |2 * α - 1| - (stateEig ρ j) ^ |2 * α - 1|) ≤
        |stateEig ρ i - stateEig ρ j|) :
    (1 / 4 : ℝ) * ‖lAlpha ρ α A B‖ ^ 2 ≤ wydInfo ρ α A * wydAntiInfo ρ α B ∧
      (1 / 4 : ℝ) * ‖lAlpha ρ α A B‖ ^ 2 ≤ wydInfo ρ α B * wydAntiInfo ρ α A ∧
      (1 / 4 : ℝ) * ‖lAlpha ρ α A B‖ ^ 2 ≤ wydUncertainty ρ α A * wydUncertainty ρ α B := by
  have hmain : ∀ X Y : Matrix d d ℂ, X.IsHermitian → Y.IsHermitian →
      (1 / 4 : ℝ) * ‖lAlpha ρ α X Y‖ ^ 2 ≤ wydInfo ρ α X * wydAntiInfo ρ α Y := by
    intro X Y hX hY
    have hI := wydInfo_spectral ρ (α := α) hX
    have hJ := wydAntiInfo_spectral ρ (α := α) hY
    have hl := norm_lAlpha_spectral ρ α hX hY
    let f : d × d → ℝ := fun p =>
      Real.sqrt ((stateEig ρ p.1 + stateEig ρ p.2 -
        (stateEig ρ p.1) ^ α * (stateEig ρ p.2) ^ (1 - α) -
        (stateEig ρ p.2) ^ α * (stateEig ρ p.1) ^ (1 - α)) *
        ‖eigenBasisMat ρ X p.1 p.2‖ ^ 2)
    let g : d × d → ℝ := fun p =>
      Real.sqrt ((stateEig ρ p.1 + stateEig ρ p.2 +
        (stateEig ρ p.1) ^ α * (stateEig ρ p.2) ^ (1 - α) +
        (stateEig ρ p.2) ^ α * (stateEig ρ p.1) ^ (1 - α)) *
        ‖eigenBasisMat ρ (centeredObs ρ Y) p.1 p.2‖ ^ 2)
    have hf_sq : ∀ p : d × d,
        f p ^ 2 = (stateEig ρ p.1 + stateEig ρ p.2 -
          (stateEig ρ p.1) ^ α * (stateEig ρ p.2) ^ (1 - α) -
          (stateEig ρ p.2) ^ α * (stateEig ρ p.1) ^ (1 - α)) *
          ‖eigenBasisMat ρ X p.1 p.2‖ ^ 2 := by
      intro p
      exact Real.sq_sqrt (mul_nonneg
        (wyd_coeff_nonneg (stateEig_nonneg ρ p.1) (stateEig_nonneg ρ p.2) hα0 hα1) (sq_nonneg _))
    have hg_sq : ∀ p : d × d,
        g p ^ 2 = (stateEig ρ p.1 + stateEig ρ p.2 +
          (stateEig ρ p.1) ^ α * (stateEig ρ p.2) ^ (1 - α) +
          (stateEig ρ p.2) ^ α * (stateEig ρ p.1) ^ (1 - α)) *
          ‖eigenBasisMat ρ (centeredObs ρ Y) p.1 p.2‖ ^ 2 := by
      intro p
      have hi := stateEig_nonneg ρ p.1
      have hj := stateEig_nonneg ρ p.2
      have h1 : 0 ≤ (stateEig ρ p.1) ^ α := Real.rpow_nonneg hi _
      have h2 : 0 ≤ (stateEig ρ p.2) ^ (1 - α) := Real.rpow_nonneg hj _
      have h3 : 0 ≤ (stateEig ρ p.2) ^ α := Real.rpow_nonneg hj _
      have h4 : 0 ≤ (stateEig ρ p.1) ^ (1 - α) := Real.rpow_nonneg hi _
      exact Real.sq_sqrt (mul_nonneg (by nlinarith) (sq_nonneg _))
    have hpoint : ∀ i j : d,
        abs (((stateEig ρ i - stateEig ρ j) -
            ((stateEig ρ i) ^ |2 * α - 1| - (stateEig ρ j) ^ |2 * α - 1|)) *
            (eigenBasisMat ρ X i j * eigenBasisMat ρ Y j i).im) ≤
          f (i, j) * g (i, j) := by
      intro i j
      by_cases hij : i = j
      · subst hij
        simp only [sub_self, zero_mul, abs_zero]
        exact mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      · have hoffY := eigenBasisMat_centeredObs_offdiag ρ Y hij
        have hnormY : ‖eigenBasisMat ρ Y j i‖ = ‖eigenBasisMat ρ Y i j‖ := by
          rw [eigenBasisMat_symm ρ hY i j, norm_star]
        have him_le :
            ((eigenBasisMat ρ X i j * eigenBasisMat ρ Y j i).im) ^ 2 ≤
              ‖eigenBasisMat ρ X i j‖ ^ 2 * ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2 := by
          have h1 : |(eigenBasisMat ρ X i j * eigenBasisMat ρ Y j i).im| ≤
              ‖eigenBasisMat ρ X i j * eigenBasisMat ρ Y j i‖ := Complex.abs_im_le_norm _
          rw [norm_mul, hnormY, ← hoffY] at h1
          have hsq := mul_self_le_mul_self (abs_nonneg _) h1
          nlinarith [sq_abs ((eigenBasisMat ρ X i j * eigenBasisMat ρ Y j i).im)]
        have hA15 := eqA15_scalar_of_dominance
          (stateEig_nonneg ρ i) (stateEig_nonneg ρ j)
          (stateEig_le_one ρ i) (stateEig_le_one ρ j) hα0 hα1 (hdom i j)
        have hprod_sq :
            (((stateEig ρ i - stateEig ρ j) -
                ((stateEig ρ i) ^ |2 * α - 1| - (stateEig ρ j) ^ |2 * α - 1|)) *
                (eigenBasisMat ρ X i j * eigenBasisMat ρ Y j i).im) ^ 2 ≤
              (f (i, j) * g (i, j)) ^ 2 := by
          rw [mul_pow, mul_pow, hf_sq (i, j), hg_sq (i, j)]
          have hdiff_sq :
              (stateEig ρ i + stateEig ρ j -
                (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) -
                (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) *
              (stateEig ρ i + stateEig ρ j +
                (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) +
                (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) =
              (stateEig ρ i + stateEig ρ j) ^ 2 -
                ((stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) +
                  (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) ^ 2 := by ring
          have hmul_le :
              ((stateEig ρ i - stateEig ρ j) -
                ((stateEig ρ i) ^ |2 * α - 1| - (stateEig ρ j) ^ |2 * α - 1|)) ^ 2 *
                ((eigenBasisMat ρ X i j * eigenBasisMat ρ Y j i).im) ^ 2 ≤
              ((stateEig ρ i + stateEig ρ j) ^ 2 -
                ((stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) +
                  (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) ^ 2) *
                (‖eigenBasisMat ρ X i j‖ ^ 2 * ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2) :=
            mul_le_mul hA15 him_le (sq_nonneg _) (le_trans (sq_nonneg _) hA15)
          linarith [hdiff_sq]
        have hfg_nn : 0 ≤ f (i, j) * g (i, j) :=
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
        nlinarith [sq_abs (((stateEig ρ i - stateEig ρ j) -
          ((stateEig ρ i) ^ |2 * α - 1| - (stateEig ρ j) ^ |2 * α - 1|)) *
          (eigenBasisMat ρ X i j * eigenBasisMat ρ Y j i).im)]
    have htri :
        ‖lAlpha ρ α X Y‖ ≤ ∑ p : d × d, f p * g p := by
      rw [hl, Fintype.sum_prod_type]
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      refine Finset.sum_le_sum fun i _ => ?_
      refine le_trans (Finset.abs_sum_le_sum_abs _ _) ?_
      exact Finset.sum_le_sum fun j _ => hpoint i j
    have hcs : (∑ p : d × d, f p * g p) ^ 2 ≤ (∑ p : d × d, f p ^ 2) * (∑ p : d × d, g p ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
    have hsum_f : ∑ p : d × d, f p ^ 2 = 2 * wydInfo ρ α X := by
      rw [hI, Fintype.sum_prod_type]
      have : ∀ i j, f (i, j) ^ 2 = (stateEig ρ i + stateEig ρ j -
          (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) -
          (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) *
          ‖eigenBasisMat ρ X i j‖ ^ 2 := fun i j => hf_sq (i, j)
      simp_rw [this]
      ring
    have hsum_g : ∑ p : d × d, g p ^ 2 = 2 * wydAntiInfo ρ α Y := by
      rw [hJ, Fintype.sum_prod_type]
      have : ∀ i j, g (i, j) ^ 2 = (stateEig ρ i + stateEig ρ j +
          (stateEig ρ i) ^ α * (stateEig ρ j) ^ (1 - α) +
          (stateEig ρ j) ^ α * (stateEig ρ i) ^ (1 - α)) *
          ‖eigenBasisMat ρ (centeredObs ρ Y) i j‖ ^ 2 := fun i j => hg_sq (i, j)
      simp_rw [this]
      ring
    have hsq_tri : ‖lAlpha ρ α X Y‖ ^ 2 ≤ (∑ p : d × d, f p * g p) ^ 2 := by
      have := mul_self_le_mul_self (norm_nonneg _) htri
      nlinarith
    rw [hsum_f, hsum_g] at hcs
    linarith
  have hAB := hmain A B hA hB
  have hBA := hmain B A hB hA
  have hcomm_sym : ‖lAlpha ρ α B A‖ = ‖lAlpha ρ α A B‖ := by
    have hneg : lAlpha ρ α B A = -lAlpha ρ α A B := by
      unfold lAlpha
      have h1 : B * A - A * B = -(A * B - B * A) := by abel
      rw [h1, Matrix.mul_neg, Matrix.mul_neg, Matrix.trace_neg, Matrix.trace_neg]
      ring
    rw [hneg, norm_neg]
  rw [hcomm_sym] at hBA
  refine ⟨hAB, hBA, ?_⟩
  have hUA := (wydInfo_le_obsVar_and_uncertainty ρ hα0 hα1 hA).2.2
  have hUB := (wydInfo_le_obsVar_and_uncertainty ρ hα0 hα1 hB).2.2
  rw [hUA, hUB, ← Real.sqrt_mul (mul_nonneg (wydInfo_nonneg ρ hα0 hα1 hA) (wydAntiInfo_nonneg ρ α hA))]
  have hprod_ge :
      ((1 / 4 : ℝ) * ‖lAlpha ρ α A B‖ ^ 2) ^ 2 ≤
        (wydInfo ρ α A * wydAntiInfo ρ α A) * (wydInfo ρ α B * wydAntiInfo ρ α B) := by
    have hmul := mul_le_mul hAB hBA (by positivity)
      (mul_nonneg (wydInfo_nonneg ρ hα0 hα1 hA) (wydAntiInfo_nonneg ρ α hB))
    linarith
  have hsqrt := Real.sqrt_le_sqrt hprod_ge
  rwa [Real.sqrt_sq (by positivity)] at hsqrt

/-- **Luo's skew-information uncertainty relations (Eqs. (3)–(4))** recovered at `α = 1/2`
unconditionally in arbitrary finite dimension `d`. -/
theorem luo_skew_ur_at_half (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (1 / 4 : ℝ) * ‖(ρ.m * (A * B - B * A)).trace‖ ^ 2 ≤
        wydInfo ρ (1 / 2) A * wydAntiInfo ρ (1 / 2) B ∧
      (1 / 4 : ℝ) * ‖(ρ.m * (A * B - B * A)).trace‖ ^ 2 ≤
        wydUncertainty ρ (1 / 2) A * wydUncertainty ρ (1 / 2) B := by
  have hl : lAlpha ρ (1 / 2) A B = (ρ.m * (A * B - B * A)).trace := by
    unfold lAlpha
    have h0 : |(2 : ℝ) * (1 / 2) - 1| = 0 := by norm_num
    rw [h0, stateRpow_zero, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_mul_comm A B,
      sub_self, sub_zero]
  have hdom : ∀ i j : d,
      abs ((stateEig ρ i) ^ |(2 : ℝ) * (1 / 2) - 1| -
          (stateEig ρ j) ^ |(2 : ℝ) * (1 / 2) - 1|) ≤
        |stateEig ρ i - stateEig ρ j| := by
    intro i j
    have h0 : |(2 : ℝ) * (1 / 2) - 1| = 0 := by norm_num
    rw [h0, Real.rpow_zero, Real.rpow_zero, sub_self, abs_zero]
    exact abs_nonneg _
  have hres := wyd_uncertainty_relations_of_dominance ρ (by norm_num) (by norm_num) hA hB hdom
  rw [hl] at hres
  exact ⟨hres.1, hres.2.2⟩

/-- Helper for qubits (`x + y = 1`): `|x^p - y^p| ≤ |x - y|` for all `x, y ≥ 0`, `x + y = 1`,
`0 ≤ p ≤ 1`. -/
lemma qubit_rpow_diff_le_diff {x y p : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hsum : x + y = 1)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    abs (x ^ p - y ^ p) ≤ |x - y| := by
  suffices hsym : ∀ a b : ℝ, 0 ≤ a → a ≤ b → a + b = 1 →
      b ^ p - a ^ p ≤ b - a by
    rcases le_total x y with hxy | hyx
    · have h1 : x ^ p ≤ y ^ p := Real.rpow_le_rpow hx hxy hp0
      rw [abs_of_nonpos (sub_nonpos.mpr h1), abs_of_nonpos (sub_nonpos.mpr hxy)]
      linarith [hsym x y hx hxy hsum]
    · have h1 : y ^ p ≤ x ^ p := Real.rpow_le_rpow hy hyx hp0
      rw [abs_of_nonneg (sub_nonneg.mpr h1), abs_of_nonneg (sub_nonneg.mpr hyx)]
      linarith [hsym y x hy hyx (by linarith)]
  intro a b ha hab h1
  by_cases hp0' : p = 0
  · subst hp0'; simp [hab]
  by_cases ha0 : a = 0
  · subst ha0
    have hb1 : b = 1 := by linarith
    subst hb1
    rw [Real.zero_rpow hp0', Real.one_rpow]
  have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
  by_cases ha_half : a = 1 / 2
  · have hb_half : b = 1 / 2 := by linarith
    rw [ha_half, hb_half]
    simp
  have ha_lt : a < 1 / 2 := lt_of_le_of_ne (by linarith) ha_half
  have hb_eq : b = 1 - a := by linarith
  rw [hb_eq]
  suffices hgoal : 0 ≤ a ^ p - (1 - a) ^ p + 1 - 2 * a by linarith
  let g : ℝ → ℝ := fun t => t ^ p - (1 - t) ^ p + 1 - 2 * t
  let g' : ℝ → ℝ := fun t => p * t ^ (p - 1) + p * (1 - t) ^ (p - 1) - 2
  have hg_cont : ContinuousOn g (Set.Icc 0 (1 / 2)) := by
    intro t _
    have h1 : ContinuousAt (fun s : ℝ => s ^ p) t :=
      Real.continuousAt_rpow_const t p (Or.inr hp0)
    have h2 : ContinuousAt (fun s : ℝ => (1 - s) ^ p) t :=
      (Real.continuousAt_rpow_const (1 - t) p (Or.inr hp0)).comp
        (continuousAt_const.sub continuousAt_id)
    exact ((((h1.sub h2).add continuousAt_const).sub
      (continuousAt_const.mul continuousAt_id))).continuousWithinAt
  have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 2), HasDerivAt g (g' t) t := by
    intro t ht
    have ht0 : t ≠ 0 := ne_of_gt ht.1
    have h1t0 : 1 - t ≠ 0 := by linarith [ht.2]
    have hd1 : HasDerivAt (fun s : ℝ => s ^ p) (p * t ^ (p - 1)) t :=
      Real.hasDerivAt_rpow_const (Or.inl ht0)
    have hd2 : HasDerivAt (fun s : ℝ => (1 - s) ^ p)
        (p * (1 - t) ^ (p - 1) * (-1)) t := by
      have hsub : HasDerivAt (fun s : ℝ => 1 - s) (-1) t := by
        simpa using (hasDerivAt_id t).const_sub (1 : ℝ)
      exact (Real.hasDerivAt_rpow_const (Or.inl h1t0)).comp t hsub
    have hd2t : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
    have htot := ((hd1.sub hd2).add (hasDerivAt_const t (1 : ℝ))).sub hd2t
    have hval : p * t ^ (p - 1) - p * (1 - t) ^ (p - 1) * -1 + 0 - 2 = g' t := by
      dsimp only [g']; ring
    rw [← hval]
    exact htot
  have hg'_anti : ∀ x₁ x₂ : ℝ, 0 < x₁ → x₁ < x₂ → x₂ < 1 / 2 → g' x₂ ≤ g' x₁ := by
    intro x₁ x₂ hx₁ hlt hx₂
    let φ : ℝ → ℝ := fun t => t ^ (p - 1)
    have hφ_deriv : ∀ t > 0, HasDerivAt φ ((p - 1) * t ^ (p - 2)) t := by
      intro t ht
      have h := Real.hasDerivAt_rpow_const (p := p - 1) (Or.inl ht.ne')
      have heq : p - 1 - 1 = p - 2 := by ring
      rwa [heq] at h
    have hφ_cont1 : ContinuousOn φ (Set.Icc x₁ x₂) := fun t ht =>
      (hφ_deriv t (lt_of_lt_of_le hx₁ ht.1)).continuousAt.continuousWithinAt
    have hφ_cont2 : ContinuousOn φ (Set.Icc (1 - x₂) (1 - x₁)) := fun t ht =>
      (hφ_deriv t (by linarith [ht.1, hx₂])).continuousAt.continuousWithinAt
    obtain ⟨c₁, hc₁, hmv1⟩ := exists_hasDerivAt_eq_slope φ (fun t => (p - 1) * t ^ (p - 2))
      hlt hφ_cont1 (fun t ht => hφ_deriv t (lt_trans hx₁ ht.1))
    obtain ⟨c₂, hc₂, hmv2⟩ := exists_hasDerivAt_eq_slope φ (fun t => (p - 1) * t ^ (p - 2))
      (by linarith : 1 - x₂ < 1 - x₁) hφ_cont2 (fun t ht => hφ_deriv t (by linarith [ht.1, hx₂]))
    have hlen : 0 < x₂ - x₁ := sub_pos.mpr hlt
    have h12 : (1 - x₁) - (1 - x₂) = x₂ - x₁ := by ring
    rw [h12] at hmv2
    have hc1_pos : 0 < c₁ := lt_trans hx₁ hc₁.1
    have hc_lt : c₁ < c₂ := by linarith [hc₁.2, hc₂.1, hx₂]
    have hpow_le : c₂ ^ (p - 2) ≤ c₁ ^ (p - 2) :=
      Real.rpow_le_rpow_of_nonpos hc1_pos hc_lt.le (by linarith)
    have hslope_le : (p - 1) * c₁ ^ (p - 2) ≤ (p - 1) * c₂ ^ (p - 2) :=
      mul_le_mul_of_nonpos_left hpow_le (by linarith)
    rw [hmv1, hmv2, div_le_div_iff_of_pos_right hlen] at hslope_le
    dsimp only [g', φ] at hslope_le ⊢
    have hpmul := mul_le_mul_of_nonneg_left hslope_le hp0
    linarith
  by_contra hneg
  push Not at hneg
  have hg0 : g 0 = 0 := by simp [g, Real.zero_rpow hp0']
  have hghalf : g (1 / 2) = 0 := by simp [g]; norm_num
  obtain ⟨c₁, hc₁, hmv1⟩ := exists_hasDerivAt_eq_slope g g' ha_pos
    (hg_cont.mono (Set.Icc_subset_Icc_right ha_lt.le))
    (fun t ht => hg_deriv t ⟨ht.1, lt_trans ht.2 ha_lt⟩)
  obtain ⟨c₂, hc₂, hmv2⟩ := exists_hasDerivAt_eq_slope g g' ha_lt
    (hg_cont.mono (Set.Icc_subset_Icc_left ha_pos.le))
    (fun t ht => hg_deriv t ⟨lt_trans ha_pos ht.1, ht.2⟩)
  have hc1_neg : g' c₁ < 0 := by
    rw [hmv1, hg0, sub_zero, sub_zero]
    exact div_neg_of_neg_of_pos hneg ha_pos
  have hc2_pos : 0 < g' c₂ := by
    rw [hmv2, hghalf, zero_sub]
    exact div_pos (neg_pos.mpr hneg) (sub_pos.mpr ha_lt)
  have hanti := hg'_anti c₁ c₂ hc₁.1 (lt_trans hc₁.2 hc₂.1) hc₂.2
  linarith

/-- **Unconditional qubit WYD uncertainty relations (Eqs. (8)–(10) of arXiv:0902.3729v1)**
for every 2-level quantum state `ρ : MState (Fin 2)` and arbitrary `0 < α < 1`. -/
theorem qubit_wyd_uncertainty_relations (ρ : MState (Fin 2)) {α : ℝ}
    (hα0 : 0 < α) (hα1 : α < 1) {A B : Matrix (Fin 2) (Fin 2) ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (1 / 4 : ℝ) * ‖lAlpha ρ α A B‖ ^ 2 ≤ wydInfo ρ α A * wydAntiInfo ρ α B ∧
      (1 / 4 : ℝ) * ‖lAlpha ρ α A B‖ ^ 2 ≤ wydInfo ρ α B * wydAntiInfo ρ α A ∧
      (1 / 4 : ℝ) * ‖lAlpha ρ α A B‖ ^ 2 ≤ wydUncertainty ρ α A * wydUncertainty ρ α B := by
  refine wyd_uncertainty_relations_of_dominance ρ hα0 hα1 hA hB ?_
  intro i j
  have hsum : stateEig ρ 0 + stateEig ρ 1 = 1 := by
    simpa [Fin.sum_univ_two] using stateEig_sum_eq_one ρ
  have hp0 : 0 ≤ |2 * α - 1| := abs_nonneg _
  have hp1 : |2 * α - 1| ≤ 1 := by rw [abs_le]; constructor <;> linarith
  fin_cases i <;> fin_cases j
  · simp
  · exact qubit_rpow_diff_le_diff (stateEig_nonneg ρ 0) (stateEig_nonneg ρ 1) hsum hp0 hp1
  · exact qubit_rpow_diff_le_diff (stateEig_nonneg ρ 1) (stateEig_nonneg ρ 0)
      (by rw [add_comm]; exact hsum) hp0 hp1
  · simp

end UncertaintyRelations

section Counterexamples

/-- Helper: diagonal `MState` built from a nonnegative probability vector `p : Fin n → ℝ`. -/
def diagMState {n : ℕ} (p : Fin n → ℝ) (hnn : ∀ i, 0 ≤ p i) (hsum : ∑ i : Fin n, p i = 1) :
    MState (Fin n) where
  M := (⟨Matrix.diagonal (fun i => (p i : ℂ)), by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]⟩ : HermitianMat (Fin n) ℂ)
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    change (Matrix.diagonal (fun i => (p i : ℂ))).PosSemidef
    rw [Matrix.posSemidef_diagonal_iff]
    intro i
    exact_mod_cast hnn i
  tr := by
    change ((Matrix.diagonal (fun i => (p i : ℂ))).trace).re = 1
    simp [Matrix.trace_diagonal, Complex.re_sum, hsum]

/-- Direct spectral formula for diagonal `MState`. -/
lemma stateRpow_diagMState {n : ℕ} (p : Fin n → ℝ) (hnn : ∀ i, 0 ≤ p i)
    (hsum : ∑ i : Fin n, p i = 1) {α : ℝ} (_hα : 0 < α) :
    stateRpow (diagMState p hnn hsum) α =
      Matrix.diagonal (fun i => (((p i) ^ α : ℝ) : ℂ)) := by
  let ρ := diagMState p hnn hsum
  have hspec : ρ.m * stateU ρ =
      stateU ρ * Matrix.diagonal (fun k => ((stateEig ρ k : ℝ) : ℂ)) := by
    rw [← stateRpow_one ρ]
    unfold stateRpow
    calc
      stateU ρ * Matrix.diagonal (fun k => (((stateEig ρ k) ^ (1 : ℝ) : ℝ) : ℂ)) *
          (stateU ρ)ᴴ * stateU ρ
        = stateU ρ * Matrix.diagonal (fun k => (((stateEig ρ k) ^ (1 : ℝ) : ℝ) : ℂ)) *
            ((stateU ρ)ᴴ * stateU ρ) := by simp only [Matrix.mul_assoc]
      _ = stateU ρ * Matrix.diagonal (fun k => ((stateEig ρ k : ℝ) : ℂ)) := by
            rw [stateU_conjTranspose_mul, Matrix.mul_one]
            congr 1; ext a b; by_cases hab : a = b <;> simp [hab, Real.rpow_one]
  have hcol : ∀ i k : Fin n,
      ((p i : ℂ) - (stateEig ρ k : ℂ)) * stateU ρ i k = 0 := by
    intro i k
    have hik := congrFun (congrFun hspec i) k
    have hdiag_m : ρ.m = Matrix.diagonal (fun j => (p j : ℂ)) := rfl
    rw [hdiag_m, Matrix.diagonal_mul, Matrix.mul_diagonal] at hik
    linear_combination hik
  have hpow_comm :
      Matrix.diagonal (fun i => (((p i) ^ α : ℝ) : ℂ)) * stateU ρ =
        stateU ρ * Matrix.diagonal (fun k => (((stateEig ρ k) ^ α : ℝ) : ℂ)) := by
    ext i k
    simp only [Matrix.diagonal_mul, Matrix.mul_diagonal]
    by_cases hpeq : p i = stateEig ρ k
    · rw [hpeq]; ring
    · have hne : ((p i : ℂ) - (stateEig ρ k : ℂ)) ≠ 0 := fun h =>
        hpeq (Complex.ofReal_injective (sub_eq_zero.mp h))
      have hu0 : stateU ρ i k = 0 := (mul_eq_zero.mp (hcol i k)).resolve_left hne
      simp [hu0]
  unfold stateRpow
  calc
    stateU ρ * Matrix.diagonal (fun k => (((stateEig ρ k) ^ α : ℝ) : ℂ)) * (stateU ρ)ᴴ
      = Matrix.diagonal (fun i => (((p i) ^ α : ℝ) : ℂ)) * stateU ρ * (stateU ρ)ᴴ := by
          rw [← hpow_comm]
    _ = Matrix.diagonal (fun i => (((p i) ^ α : ℝ) : ℂ)) * (stateU ρ * (stateU ρ)ᴴ) := by
          rw [Matrix.mul_assoc]
    _ = Matrix.diagonal (fun i => (((p i) ^ α : ℝ) : ℂ)) := by
          rw [stateU_mul_conjTranspose, Matrix.mul_one]

/-- **Section 2 counterexample of arXiv:0902.3729v1**:
for `ρ = diag(1/4, 3/4)`, `α = 1/4`, `A = [[0, 4+2i], [4-2i, 0]]`, `B = [[0, 1-5i], [1+5i, 0]]`,
`I_{1/4}(ρ, A) J_{1/4}(ρ, B) < (1/4) ‖Tr(ρ [A, B])‖²` (numerically `≈ 99.83 < 121`),
disproving the naive WYD extension of Luo's Eq. (3). -/
theorem section2_counterexample_luo_eq3 :
    let p : Fin 2 → ℝ := ![1 / 4, 3 / 4]
    let ρ : MState (Fin 2) := diagMState p
      (by intro i; fin_cases i <;> norm_num [p])
      (by simp [Fin.sum_univ_two, p]; norm_num)
    let A : Matrix (Fin 2) (Fin 2) ℂ := !![0, (4 : ℂ) + 2 * Complex.I; (4 : ℂ) - 2 * Complex.I, 0]
    let B : Matrix (Fin 2) (Fin 2) ℂ := !![0, (1 : ℂ) - 5 * Complex.I; (1 : ℂ) + 5 * Complex.I, 0]
    A.IsHermitian ∧ B.IsHermitian ∧
      wydInfo ρ (1 / 4) A * wydAntiInfo ρ (1 / 4) B <
        (1 / 4 : ℝ) * ‖(ρ.m * (A * B - B * A)).trace‖ ^ 2 := by
  intro p ρ A B
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [A, Matrix.conjTranspose_apply]; try ring)
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [B, Matrix.conjTranspose_apply]; try ring)
  refine ⟨hA, hB, ?_⟩
  have hρm : ρ.m = Matrix.diagonal (fun i => (p i : ℂ)) := rfl
  have hpow1 : stateRpow ρ (1 / 4) =
      Matrix.diagonal (fun i => (((p i) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) :=
    stateRpow_diagMState p _ _ (by norm_num)
  have hpow3 : stateRpow ρ (1 - 1 / 4) =
      Matrix.diagonal (fun i => (((p i) ^ (3 / 4 : ℝ) : ℝ) : ℂ)) := by
    have h34 : (1 : ℝ) - 1 / 4 = 3 / 4 := by norm_num
    rw [h34]
    exact stateRpow_diagMState p _ _ (by norm_num)
  have htrB : (ρ.m * B).trace = 0 := by
    rw [hρm]
    simp [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  have hB0 : centeredObs ρ B = B := by
    unfold centeredObs; rw [htrB, zero_smul, sub_zero]
  set s : ℝ := (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ) +
    (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ)
  have hI : wydInfo ρ (1 / 4) A = 20 * (1 - s) := by
    unfold wydInfo
    rw [hρm, hpow1, hpow3]
    simp only [p, A, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    norm_num [s]
    ring
  have hJ : wydAntiInfo ρ (1 / 4) B = 26 * (1 + s) := by
    unfold wydAntiInfo
    rw [hB0, hρm, hpow1, hpow3]
    simp only [p, B, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
    norm_num [s]
    ring
  have hrhs : (1 / 4 : ℝ) * ‖(ρ.m * (A * B - B * A)).trace‖ ^ 2 = 121 := by
    have htr : (ρ.m * (A * B - B * A)).trace = (-22 : ℂ) * Complex.I := by
      rw [hρm]
      simp only [p, A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.sub_apply, Matrix.diagonal_apply, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.of_apply, ↓reduceIte, zero_ne_one, one_ne_zero]
      ring_nf
      simp
      ring
    rw [htr, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hs_gt : (89 / 100 : ℝ) < s := by
    have h14 : (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ) = 1 / 4 := by
      rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num
    have ha : (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ) =
        (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) := by
      calc (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (3 / 4 : ℝ) ^ (3 / 4 : ℝ)
          = (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * ((3 : ℝ) * (1 / 4 : ℝ)) ^ (3 / 4 : ℝ) := by norm_num
        _ = (1 / 4 : ℝ) ^ (1 / 4 : ℝ) * ((3 : ℝ) ^ (3 / 4 : ℝ) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ)) := by
              rw [Real.mul_rpow (by norm_num) (by norm_num)]
        _ = ((1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ)) * (3 : ℝ) ^ (3 / 4 : ℝ) := by ring
        _ = (1 / 4 : ℝ) * (3 : ℝ) ^ (3 / 4 : ℝ) := by rw [h14]
    have hb : (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ) =
        (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) := by
      calc (3 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ)
          = ((3 : ℝ) * (1 / 4 : ℝ)) ^ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ) := by norm_num
        _ = ((3 : ℝ) ^ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (1 / 4 : ℝ)) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ) := by
              rw [Real.mul_rpow (by norm_num) (by norm_num)]
        _ = ((1 / 4 : ℝ) ^ (1 / 4 : ℝ) * (1 / 4 : ℝ) ^ (3 / 4 : ℝ)) * (3 : ℝ) ^ (1 / 4 : ℝ) := by ring
        _ = (1 / 4 : ℝ) * (3 : ℝ) ^ (1 / 4 : ℝ) := by rw [h14]
    have h3_14 : (131 / 100 : ℝ) < (3 : ℝ) ^ (1 / 4 : ℝ) := by
      have hpow : ((131 / 100 : ℝ) ^ (4 : ℕ)) < ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (1 / 4 : ℝ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg (by norm_num) _) hpow
    have h3_34 : (227 / 100 : ℝ) < (3 : ℝ) ^ (3 / 4 : ℝ) := by
      have hpow : ((227 / 100 : ℝ) ^ (4 : ℕ)) < ((3 : ℝ) ^ (3 / 4 : ℝ)) ^ (4 : ℕ) := by
        rw [← Real.rpow_natCast ((3 : ℝ) ^ (3 / 4 : ℝ)), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
        norm_num
      exact lt_of_pow_lt_pow_left₀ 4 (Real.rpow_nonneg (by norm_num) _) hpow
    dsimp only [s]
    linarith [ha, hb, h3_14, h3_34]
  rw [hI, hJ, hrhs]
  nlinarith

/-- **Refutation of the unconditional qutrit claim in Eq. (A15) and Eqs. (8), (10) of
arXiv:0902.3729v1**:
for the valid qutrit state `ρ = diag(0, 1/100, 99/100)`, `α = 3/4` (`|2α - 1| = 1/2`), and
Hermitian Pauli-block observables `A = σ_x ⊕ 0`, `B = σ_y ⊕ 0`, we have
`I_{3/4}(ρ, A) J_{3/4}(ρ, B) = 1 / 10000 < 81 / 10000 = (1/4) ‖l_{3/4}(ρ, A, B)‖²`,
and likewise `U_{3/4}(ρ, A) U_{3/4}(ρ, B) = 1 / 10000 < 81 / 10000`. -/
theorem qutrit_counterexample_eq8_and_eq10 :
    let p : Fin 3 → ℝ := ![0, 1 / 100, 99 / 100]
    let ρ : MState (Fin 3) := diagMState p
      (by intro i; fin_cases i <;> norm_num [p])
      (by simp [Fin.sum_univ_three, p]; norm_num)
    let A : Matrix (Fin 3) (Fin 3) ℂ :=
      !![0, 1, 0; 1, 0, 0; 0, 0, 0]
    let B : Matrix (Fin 3) (Fin 3) ℂ :=
      !![0, Complex.I, 0; -Complex.I, 0, 0; 0, 0, 0]
    A.IsHermitian ∧ B.IsHermitian ∧
      wydInfo ρ (3 / 4) A * wydAntiInfo ρ (3 / 4) B <
        (1 / 4 : ℝ) * ‖lAlpha ρ (3 / 4) A B‖ ^ 2 ∧
      wydUncertainty ρ (3 / 4) A * wydUncertainty ρ (3 / 4) B <
        (1 / 4 : ℝ) * ‖lAlpha ρ (3 / 4) A B‖ ^ 2 := by
  intro p ρ A B
  have hA : A.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.conjTranspose_apply]
  have hB : B.IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [B, Matrix.conjTranspose_apply]
  refine ⟨hA, hB, ?_⟩
  have hρm : ρ.m = Matrix.diagonal (fun i => (p i : ℂ)) := rfl
  have hpow34 : stateRpow ρ (3 / 4) =
      Matrix.diagonal (fun i => (((p i) ^ (3 / 4 : ℝ) : ℝ) : ℂ)) :=
    stateRpow_diagMState p _ _ (by norm_num)
  have hpow14 : stateRpow ρ (1 - 3 / 4) =
      Matrix.diagonal (fun i => (((p i) ^ (1 / 4 : ℝ) : ℝ) : ℂ)) := by
    have h14 : (1 : ℝ) - 3 / 4 = 1 / 4 := by norm_num
    rw [h14]
    exact stateRpow_diagMState p _ _ (by norm_num)
  have hpow12 : stateRpow ρ |(2 : ℝ) * (3 / 4) - 1| =
      Matrix.diagonal (fun i => (((p i) ^ (1 / 2 : ℝ) : ℝ) : ℂ)) := by
    have h12 : |(2 : ℝ) * (3 / 4) - 1| = 1 / 2 := by norm_num
    rw [h12]
    exact stateRpow_diagMState p _ _ (by norm_num)
  have htrA : (ρ.m * A).trace = 0 := by
    rw [hρm]
    simp [A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have htrB : (ρ.m * B).trace = 0 := by
    rw [hρm]
    simp [B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have hA0 : centeredObs ρ A = A := by unfold centeredObs; rw [htrA, zero_smul, sub_zero]
  have hB0 : centeredObs ρ B = B := by unfold centeredObs; rw [htrB, zero_smul, sub_zero]
  have h0_34 : (0 : ℝ) ^ (3 / 4 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have h0_12 : (0 : ℝ) ^ (1 / 2 : ℝ) = 0 := Real.zero_rpow (by norm_num)
  have h100_12 : (1 / 100 : ℝ) ^ (1 / 2 : ℝ) = 1 / 10 := by
    rw [← Real.sqrt_eq_rpow, show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have hIA : wydInfo ρ (3 / 4) A = 1 / 100 := by
    unfold wydInfo
    rw [hρm, hpow34, hpow14]
    simp [p, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, h0_34]
  have hJB : wydAntiInfo ρ (3 / 4) B = 1 / 100 := by
    unfold wydAntiInfo
    rw [hB0, hρm, hpow34, hpow14]
    simp [p, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, h0_34]
  have hJA : wydAntiInfo ρ (3 / 4) A = 1 / 100 := by
    unfold wydAntiInfo
    rw [hA0, hρm, hpow34, hpow14]
    simp [p, A, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, h0_34]
  have hIB : wydInfo ρ (3 / 4) B = 1 / 100 := by
    unfold wydInfo
    rw [hρm, hpow34, hpow14]
    simp [p, B, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_three, h0_34]
  have hl : lAlpha ρ (3 / 4) A B = (-9 / 50 : ℂ) * Complex.I := by
    unfold lAlpha
    rw [hρm, hpow12]
    simp only [p, A, B, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Matrix.sub_apply, Matrix.diagonal_apply, Fin.sum_univ_three, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.of_apply, ↓reduceIte, h0_12, h100_12]
    norm_num
    ring
  have hrhs : (1 / 4 : ℝ) * ‖lAlpha ρ (3 / 4) A B‖ ^ 2 = 81 / 10000 := by
    rw [hl, norm_mul, Complex.norm_I, mul_one]
    norm_num
  have hUA : wydUncertainty ρ (3 / 4) A = 1 / 100 := by
    rw [(wydInfo_le_obsVar_and_uncertainty ρ (by norm_num) (by norm_num) hA).2.2, hIA, hJA,
      ← sq, Real.sqrt_sq (by norm_num)]
  have hUB : wydUncertainty ρ (3 / 4) B = 1 / 100 := by
    rw [(wydInfo_le_obsVar_and_uncertainty ρ (by norm_num) (by norm_num) hB).2.2, hIB, hJB,
      ← sq, Real.sqrt_sq (by norm_num)]
  rw [hIA, hJB, hUA, hUB, hrhs]
  norm_num

end Counterexamples

section Additivity

variable {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- **Appendix B (Eqs. (B1)–(B3) of arXiv:0902.3729v1)**:
algebraic additivity of `I_α` and `J_α` on product states `ρ₁ ⊗ ρ₂` with real powers
`R₁ = ρ₁^α, S₁ = ρ₁^{1-α}`, `R₂ = ρ₂^α, S₂ = ρ₂^{1-α}` satisfying `R_k S_k = ρ_k` and
`Tr(ρ_k) = 1`, for local sum observables `L = B₁ ⊗ I₂ + I₁ ⊗ B₂`. -/
theorem appendixB_product_additivity
    (ρ₁ R₁ S₁ B₁ : Matrix d₁ d₁ ℂ) (ρ₂ R₂ S₂ B₂ : Matrix d₂ d₂ ℂ)
    (hRS1 : R₁ * S₁ = ρ₁) (hSR1 : S₁ * R₁ = ρ₁) (hRS2 : R₂ * S₂ = ρ₂) (hSR2 : S₂ * R₂ = ρ₂)
    (htr1 : ρ₁.trace = 1) (htr2 : ρ₂.trace = 1) :
    let ρ₁₂ := ρ₁ ⊗ₖ ρ₂
    let R₁₂ := R₁ ⊗ₖ R₂
    let S₁₂ := S₁ ⊗ₖ S₂
    let L := B₁ ⊗ₖ (1 : Matrix d₂ d₂ ℂ) + (1 : Matrix d₁ d₁ ℂ) ⊗ₖ B₂
    (R₁₂ * L * S₁₂ * L).trace =
      (R₁ * B₁ * S₁ * B₁).trace + 2 * (ρ₁ * B₁).trace * (ρ₂ * B₂).trace +
        (R₂ * B₂ * S₂ * B₂).trace ∧
    (ρ₁₂ * (L * L)).trace =
      (ρ₁ * (B₁ * B₁)).trace + 2 * (ρ₁ * B₁).trace * (ρ₂ * B₂).trace +
        (ρ₂ * (B₂ * B₂)).trace ∧
    (ρ₁₂ * L).trace = (ρ₁ * B₁).trace + (ρ₂ * B₂).trace ∧
    ((ρ₁₂ * (L * L)).trace - (R₁₂ * L * S₁₂ * L).trace) =
      ((ρ₁ * (B₁ * B₁)).trace - (R₁ * B₁ * S₁ * B₁).trace) +
        ((ρ₂ * (B₂ * B₂)).trace - (R₂ * B₂ * S₂ * B₂).trace) ∧
    ((ρ₁₂ * (L * L)).trace + (R₁₂ * L * S₁₂ * L).trace - 2 * (ρ₁₂ * L).trace ^ 2) =
      ((ρ₁ * (B₁ * B₁)).trace + (R₁ * B₁ * S₁ * B₁).trace - 2 * (ρ₁ * B₁).trace ^ 2) +
        ((ρ₂ * (B₂ * B₂)).trace + (R₂ * B₂ * S₂ * B₂).trace - 2 * (ρ₂ * B₂).trace ^ 2) := by
  intro ρ₁₂ R₁₂ S₁₂ L
  have hB1 : (R₁₂ * L * S₁₂ * L).trace =
      (R₁ * B₁ * S₁ * B₁).trace + 2 * (ρ₁ * B₁).trace * (ρ₂ * B₂).trace +
        (R₂ * B₂ * S₂ * B₂).trace := by
    have hexp :
        R₁₂ * L * S₁₂ * L =
          (R₁ * B₁ * S₁ * B₁) ⊗ₖ (R₂ * S₂) +
          (R₁ * B₁ * S₁) ⊗ₖ (R₂ * S₂ * B₂) +
          (R₁ * S₁ * B₁) ⊗ₖ (R₂ * B₂ * S₂) +
          (R₁ * S₁) ⊗ₖ (R₂ * B₂ * S₂ * B₂) := by
      simp only [R₁₂, S₁₂, L, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.mul_assoc]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker,
      Matrix.trace_kronecker, hRS1, hRS2, htr1, htr2]
    have hcyc1 : (R₁ * B₁ * S₁).trace = (ρ₁ * B₁).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc S₁, hSR1]
    have hcyc2 : (R₂ * B₂ * S₂).trace = (ρ₂ * B₂).trace := by
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc, ← Matrix.mul_assoc S₂, hSR2]
    rw [hcyc1, hcyc2]
    ring
  have hB2 : (ρ₁₂ * (L * L)).trace =
      (ρ₁ * (B₁ * B₁)).trace + 2 * (ρ₁ * B₁).trace * (ρ₂ * B₂).trace +
        (ρ₂ * (B₂ * B₂)).trace := by
    have hexp :
        ρ₁₂ * (L * L) =
          (ρ₁ * (B₁ * B₁)) ⊗ₖ ρ₂ +
          (ρ₁ * B₁) ⊗ₖ (ρ₂ * B₂) +
          (ρ₁ * B₁) ⊗ₖ (ρ₂ * B₂) +
          ρ₁ ⊗ₖ (ρ₂ * (B₂ * B₂)) := by
      simp only [ρ₁₂, L, Matrix.mul_add, Matrix.add_mul, ← Matrix.mul_kronecker_mul,
        Matrix.mul_one, Matrix.one_mul]
      abel
    rw [hexp, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Matrix.trace_kronecker, Matrix.trace_kronecker, Matrix.trace_kronecker, htr1, htr2]
    ring
  have hB3 : (ρ₁₂ * L).trace = (ρ₁ * B₁).trace + (ρ₂ * B₂).trace := by
    have hexp : ρ₁₂ * L = (ρ₁ * B₁) ⊗ₖ ρ₂ + ρ₁ ⊗ₖ (ρ₂ * B₂) := by
      simp only [ρ₁₂, L, Matrix.mul_add, ← Matrix.mul_kronecker_mul, Matrix.mul_one]
    rw [hexp, Matrix.trace_add, Matrix.trace_kronecker, Matrix.trace_kronecker, htr1, htr2]
    ring
  refine ⟨hB1, hB2, hB3, ?_, ?_⟩
  · rw [hB1, hB2]; ring
  · rw [hB1, hB2, hB3]; ring

end Additivity

end QatlibQuantumInformation.Papers.WYDInfoUR09
