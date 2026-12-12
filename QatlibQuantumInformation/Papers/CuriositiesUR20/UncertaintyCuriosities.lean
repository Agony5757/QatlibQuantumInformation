module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Hermitian
public import QatlibQuantumInformation.Concepts.ObservableVariance.PureStateVariance

@[expose] public section

/-!
# Uncertainty Relations: Curiosities and Inconsistencies (Urbanowski 2020)

This module formalizes the mathematical results, counterexamples, and boundary analyses of
K. Urbanowski,
*Uncertainty Relations: Curiosities and Inconsistencies*,
arXiv:2010.08339v1 (2020; Symmetry 12, 1640):

- **Section 3 (Finite-dimensional vanishing Robertson bounds, Eqs. (6)–(18))**:
  - Qubit Pauli operators `σ_x, σ_y, σ_z` acting on `EuclideanSpace ℂ (Fin 2)` using the shared
    `Concepts.ObservableVariance` API: self-adjointness, `[σ_x, σ_y] = 2 i σ_z`, Robertson bound
    `Δ_φ σ_x · Δ_φ σ_y ≥ |⟨σ_z⟩_φ|` (Eq. (9)), exact vanishing characterization
    `⟨φ, [σ_x, σ_y] φ⟩ = 0 ↔ ‖φ 0‖ = ‖φ 1‖`, explicit `|φ₁⟩` (Eq. (11)), a non-eigenstate
    witness where `Δ_φ σ_x > 0` and `Δ_φ σ_y > 0` yet the Robertson bound vanishes, and the
    state-independent sum-of-variances bound `Var_φ(σ_x) + Var_φ(σ_y) ≥ 1` (Sec. 6).
  - Qutrit Gell-Mann operators `λ_3, λ_4, λ_5` (Eq. (12)) on `EuclideanSpace ℂ (Fin 3)`:
    self-adjointness, `[λ_3, λ_4] = -i λ_5` (Eq. (13)), Robertson bound (Eq. (14)), exact
    vanishing characterization `⟨ψ, λ_5 ψ⟩ = 0 ↔ (star (ψ 0) * ψ 2).im = 0`, covering
    `|ψ₁⟩ = (1/√3)(1, 1, 1)` (Eqs. (16)–(17)), all real vectors, all `c = β a` (`β ∈ ℝ`, Eq. (18)),
    and the boundary case `a = 0 ∨ c = 0`.
- **Section 4 (Particle in a box, self-adjoint momentum extensions, Eqs. (22)–(40))**:
  - Standard box `[0, l]` (Sec. 4.1, Eqs. (23)–(27)): momentum eigenfunctions `u_n^ϑ` lie in
    `D(P_x^ϑ)` (`φ(l) = e^{iϑ} φ(0)`), whereas multiplication by `x` maps every `φ ∈ D(P_x^ϑ)`
    with `φ(0) ≠ 0` (including every `u_n^ϑ`) outside `D(P_x^ϑ)`.
  - Symmetric box `[-l/2, l/2]` (Sec. 4.2, Eqs. (30)–(31)): multiplication by `x` shifts the
    boundary phase by `π`, mapping `D(Π_x^ϑ)` into `D(Π_x^{ϑ + π})`, and removes every
    `φ ∈ D(Π_x^ϑ)` with `φ(-l/2) ≠ 0` (including every `u_n^ϑ`) from `D(Π_x^ϑ)`.
  - Modified constrained position operator boundary term (Eqs. (37)–(40)): exact characterization
    of the vanishing condition `(l / 2)(‖φ(-l/2)‖² + ‖φ(l/2)‖²) - 1 = 0` on `u_n^ϑ` and
    constant-modulus boundary states `|φ(±l/2)| = 1/√l`, versus nonvanishing when violated.
- **Section 5 (PT-symmetric quantum mechanics and Hamiltonian-dependent `CPT` inner product)**:
  - Finite-dimensional `2 × 2` PT-symmetric model with `P = σ_x` and `T` complex conjugation:
    `CPT`-observable condition `A† η = η A` for Hamiltonian-induced positive-definite metric
    `η = C P`, and an explicit pair of PT-symmetric Hamiltonians `H₁, H₂` with an operator `A`
    that is a valid `CPT`-observable (real expectations, satisfying the `η`-Robertson inequality)
    for `H₁` yet fails to be a `CPT`-observable for `H₂` (having non-real expectation value),
    establishing non-universality of uncertainty relations across PT-symmetric Hamiltonians.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.CuriositiesUR20

open scoped BigOperators ComplexOrder InnerProductSpace Matrix
open Complex
open QatlibQuantumInformation.Concepts.ObservableVariance

section FiniteDimensionalExamples

/-- Helper constructing a continuous linear operator on `EuclideanSpace ℂ (Fin n)` from a matrix. -/
def matCLM {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) :
    EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun v => WithLp.toLp 2 (M.mulVec v.ofLp)
      map_add' := fun x y => by
        ext i
        simp [Matrix.mulVec, dotProduct, mul_add, Finset.sum_add_distrib]
      map_smul' := fun c x => by
        ext i
        simp [Matrix.mulVec, dotProduct, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        ring }

lemma matCLM_apply {n : ℕ} (M : Matrix (Fin n) (Fin n) ℂ) (v : EuclideanSpace ℂ (Fin n))
    (i : Fin n) :
    (matCLM M v) i = ∑ j : Fin n, M i j * v j := rfl

lemma matCLM_comp {n : ℕ} (A B : Matrix (Fin n) (Fin n) ℂ) :
    (matCLM A).comp (matCLM B) = matCLM (A * B) := by
  ext v i
  simp only [ContinuousLinearMap.comp_apply, matCLM_apply, Matrix.mul_apply, Finset.mul_sum,
    Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
  ring

lemma matCLM_isSymmetric_of_isHermitian {n : ℕ} {M : Matrix (Fin n) (Fin n) ℂ}
    (hM : M.IsHermitian) :
    ((matCLM M : EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n)) :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)).IsSymmetric := by
  intro x y
  simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
    ContinuousLinearMap.coe_coe, matCLM_apply, star_sum, star_mul', Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hji : star (M j i) = M i j := by
    have := congrFun (congrFun hM.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hji]
  ring

/-- Pauli matrix `σ_x`. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli matrix `σ_y`. -/
def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli matrix `σ_z`. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Pauli operators acting on `EuclideanSpace ℂ (Fin 2)`. -/
def pauliX : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := matCLM pauliXMat
def pauliY : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := matCLM pauliYMat
def pauliZ : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2) := matCLM pauliZMat

lemma pauliX_isSymmetric : (pauliX.toLinearMap).IsSymmetric :=
  matCLM_isSymmetric_of_isHermitian (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.conjTranspose_apply])

lemma pauliY_isSymmetric : (pauliY.toLinearMap).IsSymmetric :=
  matCLM_isSymmetric_of_isHermitian (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliYMat, Matrix.conjTranspose_apply])

lemma pauliZ_isSymmetric : (pauliZ.toLinearMap).IsSymmetric :=
  matCLM_isSymmetric_of_isHermitian (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZMat, Matrix.conjTranspose_apply])

/-- Commutator identity `[σ_x, σ_y] = 2 i σ_z`. -/
theorem pauli_comm_xy :
    Concepts.ObservableVariance.commutator pauliX pauliY = (2 * Complex.I) • pauliZ := by
  ext v i
  fin_cases i <;>
    simp [Concepts.ObservableVariance.commutator, pauliX, pauliY, pauliZ, pauliXMat, pauliYMat,
      pauliZMat, matCLM_apply, Fin.sum_univ_two] <;> ring

/-- Exact expectation of `[σ_x, σ_y]` on any qubit vector `φ`, the Robertson bound Eq. (9),
and the exact vanishing criterion `⟨φ, [σ_x, σ_y] φ⟩ = 0 ↔ ‖φ 0‖ = ‖φ 1‖`. -/
theorem pauli_robertson_and_vanishing (φ : EuclideanSpace ℂ (Fin 2)) :
    ⟪φ, Concepts.ObservableVariance.commutator pauliX pauliY φ⟫_ℂ =
        (2 * Complex.I) * (((‖φ 0‖ ^ 2 - ‖φ 1‖ ^ 2 : ℝ) : ℂ)) ∧
      |‖φ 0‖ ^ 2 - ‖φ 1‖ ^ 2| ≤ stdDev pauliX φ * stdDev pauliY φ ∧
      (⟪φ, Concepts.ObservableVariance.commutator pauliX pauliY φ⟫_ℂ = 0 ↔ ‖φ 0‖ = ‖φ 1‖) := by
  have hcomm : ⟪φ, Concepts.ObservableVariance.commutator pauliX pauliY φ⟫_ℂ =
      (2 * Complex.I) * (((‖φ 0‖ ^ 2 - ‖φ 1‖ ^ 2 : ℝ) : ℂ)) := by
    rw [pauli_comm_xy]
    change ⟪φ, (2 * Complex.I) • pauliZ φ⟫_ℂ = _
    rw [inner_smul_right]
    congr 1
    simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
      pauliZ, pauliZMat, matCLM_apply, Fin.sum_univ_two, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, zero_mul, add_zero, zero_add, neg_mul]
    rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    push_cast
    ring
  have hrob := heisenberg_robertson pauliX_isSymmetric pauliY_isSymmetric φ
  rw [hcomm, norm_mul, norm_mul, Complex.norm_ofNat, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs] at hrob
  have hiff : ⟪φ, Concepts.ObservableVariance.commutator pauliX pauliY φ⟫_ℂ = 0 ↔ ‖φ 0‖ = ‖φ 1‖ := by
    rw [hcomm]
    have h2i : (2 * Complex.I : ℂ) ≠ 0 := by simp [Complex.I_ne_zero]
    rw [mul_eq_zero, or_iff_right h2i, Complex.ofReal_eq_zero, sub_eq_zero]
    constructor
    · intro h
      nlinarith [norm_nonneg (φ 0), norm_nonneg (φ 1)]
    · intro h; rw [h]
  exact ⟨hcomm, by linarith, hiff⟩

/-- **Non-eigenstate witness for Eq. (9) vanishing**:
for `|φ⟩ = (1/√2, (1 + i)/2)` (`‖φ‖ = 1`), neither `σ_x` nor `σ_y` has zero standard deviation
(`Δ_φ σ_x = 1/√2 > 0`, `Δ_φ σ_y = 1/√2 > 0`), yet `⟨φ, [σ_x, σ_y] φ⟩ = 0` so Robertson's
lower bound collapses to `0`. -/
theorem pauli_nontrivial_vanishing_witness :
    ∃ φ : EuclideanSpace ℂ (Fin 2),
      ‖φ‖ = 1 ∧
      ⟪φ, Concepts.ObservableVariance.commutator pauliX pauliY φ⟫_ℂ = 0 ∧
      0 < stdDev pauliX φ ∧
      0 < stdDev pauliY φ := by
  let φ : EuclideanSpace ℂ (Fin 2) :=
    WithLp.toLp 2 ![((1 / Real.sqrt 2 : ℝ) : ℂ), (((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I)]
  have hsq2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hnorm0 : ‖φ 0‖ ^ 2 = 1 / 2 := by
    simp only [φ, Matrix.cons_val_zero, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      one_pow, hsq2]
  have hnorm1 : ‖φ 1‖ ^ 2 = 1 / 2 := by
    have h1 : φ 1 = ((1 / 2 : ℝ) : ℂ) + ((1 / 2 : ℝ) : ℂ) * Complex.I := rfl
    rw [h1, Complex.sq_norm, Complex.normSq_apply]
    norm_num
  have hnorm : ‖φ‖ = 1 := by
    have hsq : ‖φ‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, hnorm0, hnorm1]
      norm_num
    nlinarith [norm_nonneg φ]
  have hcomm0 : ⟪φ, Concepts.ObservableVariance.commutator pauliX pauliY φ⟫_ℂ = 0 := by
    rw [(pauli_robertson_and_vanishing φ).1, hnorm0, hnorm1]
    simp
  have hx_sq : (pauliX.comp pauliX) = ContinuousLinearMap.id ℂ _ := by
    ext v i
    fin_cases i <;> simp [pauliX, pauliXMat, matCLM_apply, Fin.sum_univ_two]
  have hy_sq : (pauliY.comp pauliY) = ContinuousLinearMap.id ℂ _ := by
    ext v i
    fin_cases i <;>
      (simp [pauliY, pauliYMat, matCLM_apply, Fin.sum_univ_two]; ring_nf; simp [Complex.I_sq])
  have hexpX : expectVal pauliX φ = 1 / Real.sqrt 2 := by
    unfold expectVal
    have hinner : ⟪φ, pauliX φ⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, pauliX, pauliXMat, matCLM_apply,
        Fin.sum_univ_two, φ, map_ofNat]
      ring
    rw [hinner, Complex.ofReal_re]
  have hexpY : expectVal pauliY φ = 1 / Real.sqrt 2 := by
    unfold expectVal
    have hinner : ⟪φ, pauliY φ⟫_ℂ = ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, pauliY, pauliYMat, matCLM_apply,
        Fin.sum_univ_two, φ, map_ofNat]
      ring_nf
      simp [Complex.I_sq]
    rw [hinner, Complex.ofReal_re]
  have hvarX : variance pauliX φ = 1 / 2 := by
    rw [variance_eq_expect_sq_sub_sq pauliX_isSymmetric hnorm, hx_sq, hexpX]
    have hid : expectVal (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) φ = 1 := by
      unfold expectVal
      simp [inner_self_eq_norm_sq_to_K, hnorm]
    rw [hid, div_pow, one_pow, hsq2]
    norm_num
  have hvarY : variance pauliY φ = 1 / 2 := by
    rw [variance_eq_expect_sq_sub_sq pauliY_isSymmetric hnorm, hy_sq, hexpY]
    have hid : expectVal (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) φ = 1 := by
      unfold expectVal
      simp [inner_self_eq_norm_sq_to_K, hnorm]
    rw [hid, div_pow, one_pow, hsq2]
    norm_num
  refine ⟨φ, hnorm, hcomm0, ?_, ?_⟩
  · have hpos : 0 < stdDev pauliX φ ^ 2 := by rw [← variance_eq_stdDev_sq, hvarX]; norm_num
    nlinarith [stdDev_nonneg pauliX φ]
  · have hpos : 0 < stdDev pauliY φ ^ 2 := by rw [← variance_eq_stdDev_sq, hvarY]; norm_num
    nlinarith [stdDev_nonneg pauliY φ]

/-- State-independent sum-of-variances uncertainty relation for Pauli observables (Sec. 6):
for every unit qubit state `‖φ‖ = 1`, `Var_φ(σ_x) + Var_φ(σ_y) ≥ 1`, and
`Var_φ(σ_x) + Var_φ(σ_y) + Var_φ(σ_z) = 2`. -/
theorem pauli_sum_variance_lower_bound {φ : EuclideanSpace ℂ (Fin 2)} (hφ : ‖φ‖ = 1) :
    variance pauliX φ + variance pauliY φ + variance pauliZ φ = 2 ∧
      1 ≤ variance pauliX φ + variance pauliY φ := by
  have hx_sq : (pauliX.comp pauliX) = ContinuousLinearMap.id ℂ _ := by
    ext v i; fin_cases i <;> simp [pauliX, pauliXMat, matCLM_apply, Fin.sum_univ_two]
  have hy_sq : (pauliY.comp pauliY) = ContinuousLinearMap.id ℂ _ := by
    ext v i; fin_cases i <;>
      (simp [pauliY, pauliYMat, matCLM_apply, Fin.sum_univ_two]; ring_nf; simp [Complex.I_sq])
  have hz_sq : (pauliZ.comp pauliZ) = ContinuousLinearMap.id ℂ _ := by
    ext v i; fin_cases i <;> simp [pauliZ, pauliZMat, matCLM_apply, Fin.sum_univ_two]
  have hid : expectVal (ContinuousLinearMap.id ℂ (EuclideanSpace ℂ (Fin 2))) φ = 1 := by
    unfold expectVal
    simp [inner_self_eq_norm_sq_to_K, hφ]
  have hvx : variance pauliX φ = 1 - expectVal pauliX φ ^ 2 := by
    rw [variance_eq_expect_sq_sub_sq pauliX_isSymmetric hφ, hx_sq, hid]
  have hvy : variance pauliY φ = 1 - expectVal pauliY φ ^ 2 := by
    rw [variance_eq_expect_sq_sub_sq pauliY_isSymmetric hφ, hy_sq, hid]
  have hvz : variance pauliZ φ = 1 - expectVal pauliZ φ ^ 2 := by
    rw [variance_eq_expect_sq_sub_sq pauliZ_isSymmetric hφ, hz_sq, hid]
  have hbloch : expectVal pauliX φ ^ 2 + expectVal pauliY φ ^ 2 + expectVal pauliZ φ ^ 2 = 1 := by
    have hnorm_sq : ‖φ 0‖ ^ 2 + ‖φ 1‖ ^ 2 = 1 := by
      have := congrArg (· ^ 2) hφ
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at this
      simpa using this
    have hexX : expectVal pauliX φ = 2 * ((star (φ 0) * φ 1).re) := by
      unfold expectVal
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        pauliX, pauliXMat, matCLM_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero,
        Complex.add_re]
      have h1 : φ 1 * star (φ 0) = star (φ 0) * φ 1 := mul_comm _ _
      have h2 : φ 0 * star (φ 1) = star (star (φ 0) * φ 1) := by
        rw [star_mul, star_star, mul_comm]
      rw [h1, h2, Complex.star_def, Complex.conj_re]
      ring
    have hexY : expectVal pauliY φ = 2 * ((star (φ 0) * φ 1).im) := by
      unfold expectVal
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        pauliY, pauliYMat, matCLM_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, zero_add, add_zero, Complex.add_re]
      have h1 : -Complex.I * φ 1 * star (φ 0) = -Complex.I * (star (φ 0) * φ 1) := by ring
      have h2 : Complex.I * φ 0 * star (φ 1) = Complex.I * star (star (φ 0) * φ 1) := by
        rw [star_mul, star_star]; ring
      rw [h1, h2]
      simp
      ring
    have hexZ : expectVal pauliZ φ = ‖φ 0‖ ^ 2 - ‖φ 1‖ ^ 2 := by
      unfold expectVal
      simp only [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Pi.star_apply,
        pauliZ, pauliZMat, matCLM_apply, Fin.sum_univ_two, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, one_mul, zero_add, add_zero,
        neg_mul, Complex.add_re, Complex.neg_re]
      rw [Complex.star_def, Complex.mul_conj, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, Complex.ofReal_re, Complex.ofReal_re]
      ring
    have hprod_norm :
        ((star (φ 0) * φ 1).re) ^ 2 + ((star (φ 0) * φ 1).im) ^ 2 = ‖φ 0‖ ^ 2 * ‖φ 1‖ ^ 2 := by
      have h := Complex.sq_norm (star (φ 0) * φ 1)
      rw [norm_mul, norm_star, mul_pow, Complex.normSq_apply] at h
      linarith [h]
    rw [hexX, hexY, hexZ]
    nlinarith [hnorm_sq, hprod_norm]
  have hsum : variance pauliX φ + variance pauliY φ + variance pauliZ φ = 2 := by
    linarith [hvx, hvy, hvz, hbloch]
  have hvz_le : variance pauliZ φ ≤ 1 := by
    linarith [hvz, sq_nonneg (expectVal pauliZ φ)]
  exact ⟨hsum, by linarith⟩

/-- Gell-Mann matrices `λ₃, λ₄, λ₅` as specified in Eq. (12) of arXiv:2010.08339v1. -/
def gellMann3Mat : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, -1, 0; 0, 0, 0]
def gellMann4Mat : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 1; 0, 0, 0; 1, 0, 0]
def gellMann5Mat : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, Complex.I; 0, 0, 0; -Complex.I, 0, 0]

/-- Gell-Mann operators acting on `EuclideanSpace ℂ (Fin 3)`. -/
def gellMann3 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := matCLM gellMann3Mat
def gellMann4 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := matCLM gellMann4Mat
def gellMann5 : EuclideanSpace ℂ (Fin 3) →L[ℂ] EuclideanSpace ℂ (Fin 3) := matCLM gellMann5Mat

lemma gellMann3_isSymmetric : (gellMann3.toLinearMap).IsSymmetric :=
  matCLM_isSymmetric_of_isHermitian (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann3Mat, Matrix.conjTranspose_apply])

lemma gellMann4_isSymmetric : (gellMann4.toLinearMap).IsSymmetric :=
  matCLM_isSymmetric_of_isHermitian (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann4Mat, Matrix.conjTranspose_apply])

lemma gellMann5_isSymmetric : (gellMann5.toLinearMap).IsSymmetric :=
  matCLM_isSymmetric_of_isHermitian (by
    ext i j; fin_cases i <;> fin_cases j <;> simp [gellMann5Mat, Matrix.conjTranspose_apply])

/-- Commutator identity `[λ₃, λ₄] = -i λ₅` (Eq. (13) of arXiv:2010.08339v1). -/
theorem gellMann_comm_34 :
    Concepts.ObservableVariance.commutator gellMann3 gellMann4 = (-Complex.I) • gellMann5 := by
  ext v i
  fin_cases i <;>
    (simp [Concepts.ObservableVariance.commutator, gellMann3, gellMann4, gellMann5,
      gellMann3Mat, gellMann4Mat, gellMann5Mat, matCLM_apply, Fin.sum_univ_three]
     try (ring_nf; simp [Complex.I_sq]))

/-- **Gell-Mann Robertson bound and exact vanishing characterization (Eqs. (14)–(18))**:
- `Δ_ψ λ₃ · Δ_ψ λ₄ ≥ (1/2) |⟨λ₅⟩_ψ| = |(star (ψ 0) * ψ 2).im|`,
- `⟨ψ, λ₅ ψ⟩ = 0 ↔ (star (ψ 0) * ψ 2).im = 0`,
- In particular, `⟨ψ, λ₅ ψ⟩ = 0` for all real vectors (including `|ψ₁⟩ = (1/√3)(1,1,1)`,
  Eqs. (16)–(17)), for all `ψ 2 = (β : ℂ) * ψ 0` with `β ∈ ℝ` (Eq. (18)), and on the boundary
  `ψ 0 = 0 ∨ ψ 2 = 0`. -/
theorem gellMann_robertson_and_vanishing (ψ : EuclideanSpace ℂ (Fin 3)) :
    ⟪ψ, gellMann5 ψ⟫_ℂ = (((-2 * (star (ψ 0) * ψ 2).im : ℝ) : ℂ)) ∧
      |(star (ψ 0) * ψ 2).im| ≤ stdDev gellMann3 ψ * stdDev gellMann4 ψ ∧
      (⟪ψ, gellMann5 ψ⟫_ℂ = 0 ↔ (star (ψ 0) * ψ 2).im = 0) ∧
      ((∃ β : ℝ, ψ 2 = (β : ℂ) * ψ 0) → ⟪ψ, gellMann5 ψ⟫_ℂ = 0) ∧
      ((∀ i : Fin 3, (ψ i).im = 0) → ⟪ψ, gellMann5 ψ⟫_ℂ = 0) := by
  have hexp5 : ⟪ψ, gellMann5 ψ⟫_ℂ = (((-2 * (star (ψ 0) * ψ 2).im : ℝ) : ℂ)) := by
    have hinner : ⟪ψ, gellMann5 ψ⟫_ℂ =
        Complex.I * (star (ψ 0) * ψ 2) - Complex.I * star (star (ψ 0) * ψ 2) := by
      simp [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, gellMann5, gellMann5Mat,
        matCLM_apply, Fin.sum_univ_three]
      ring
    rw [hinner]
    apply Complex.ext
    · simp; ring
    · simp
  have hrob := heisenberg_robertson gellMann3_isSymmetric gellMann4_isSymmetric ψ
  rw [gellMann_comm_34] at hrob
  change (1 / 2 : ℝ) * ‖⟪ψ, (-Complex.I) • gellMann5 ψ⟫_ℂ‖ ≤ _ at hrob
  rw [inner_smul_right, hexp5, norm_mul, norm_neg, Complex.norm_I, one_mul,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at hrob
  have hiff : ⟪ψ, gellMann5 ψ⟫_ℂ = 0 ↔ (star (ψ 0) * ψ 2).im = 0 := by
    rw [hexp5, Complex.ofReal_eq_zero]
    constructor <;> intro h <;> linarith
  refine ⟨hexp5, by linarith, hiff, ?_, ?_⟩
  · rintro ⟨β, hβ⟩
    rw [hiff, hβ]
    have h1 : star (ψ 0) * ((β : ℂ) * ψ 0) = ((β * ‖ψ 0‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_left_comm, Complex.star_def, mul_comm (starRingEnd ℂ (ψ 0)), Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      push_cast
      ring
    rw [h1, Complex.ofReal_im]
  · intro hreal
    rw [hiff]
    simp [hreal 0, hreal 2]

end FiniteDimensionalExamples

section ParticleInBox

/-- Multiplication by position operator `(X φ)(x) = x · φ(x)`. -/
def posMul (φ : ℝ → ℂ) (x : ℝ) : ℂ :=
  (x : ℂ) * φ x

/-- Boundary condition defining the domain `D(P_x^ϑ)` of the self-adjoint momentum extension
on the standard box `[0, l]` (Eq. (23) of arXiv:2010.08339v1): `φ(l) = e^{iϑ} φ(0)`. -/
def inStdBoxMomentumDom (l ϑ : ℝ) (φ : ℝ → ℂ) : Prop :=
  φ l = Complex.exp (Complex.I * ϑ) * φ 0

/-- Boundary condition defining the domain `D(Π_x^ϑ)` of the self-adjoint momentum extension
on the symmetric box `[-l/2, l/2]` (Eq. (30) of arXiv:2010.08339v1):
`φ(l/2) = e^{iϑ} φ(-l/2)`. -/
def inSymBoxMomentumDom (l ϑ : ℝ) (φ : ℝ → ℂ) : Prop :=
  φ (l / 2) = Complex.exp (Complex.I * ϑ) * φ (-l / 2)

/-- Momentum eigenfunctions `u_n^ϑ(x) = (1/√l) exp(i (2πn + ϑ) x / l)` (Eqs. (24)–(25)). -/
def boxMomentumEigenfunc (l ϑ : ℝ) (n : ℤ) (x : ℝ) : ℂ :=
  ((1 / Real.sqrt l : ℝ) : ℂ) * Complex.exp (Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) * x / l : ℝ) : ℂ))

/-- Eigenfunctions `u_n^ϑ` lie in both `D(P_x^ϑ)` and `D(Π_x^ϑ)` and have constant modulus `1/√l`. -/
theorem boxMomentumEigenfunc_in_domains {l : ℝ} (hl : 0 < l) (ϑ : ℝ) (n : ℤ) :
    inStdBoxMomentumDom l ϑ (boxMomentumEigenfunc l ϑ n) ∧
      inSymBoxMomentumDom l ϑ (boxMomentumEigenfunc l ϑ n) ∧
      ∀ x : ℝ, ‖boxMomentumEigenfunc l ϑ n x‖ = 1 / Real.sqrt l := by
  have hl0 : l ≠ 0 := hl.ne'
  have hexp_2pin : Complex.exp (Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ)) = 1 := by
    have h : Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) = (n : ℂ) * (2 * Real.pi * Complex.I) := by
      push_cast; ring
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hstd : inStdBoxMomentumDom l ϑ (boxMomentumEigenfunc l ϑ n) := by
    unfold inStdBoxMomentumDom boxMomentumEigenfunc
    have harg :
        Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) * l / l : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) + Complex.I * (ϑ : ℂ) := by
      have : (2 * Real.pi * (n : ℝ) + ϑ) * l / l = 2 * Real.pi * (n : ℝ) + ϑ := by
        field_simp [hl0]
      rw [this]
      push_cast
      ring
    rw [harg, Complex.exp_add, hexp_2pin, one_mul]
    simp [mul_comm]
  have hsym : inSymBoxMomentumDom l ϑ (boxMomentumEigenfunc l ϑ n) := by
    unfold inSymBoxMomentumDom boxMomentumEigenfunc
    have harg :
        Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) * (l / 2) / l : ℝ) : ℂ) =
          Complex.I * ((2 * Real.pi * (n : ℝ) : ℝ) : ℂ) +
            Complex.I * (ϑ : ℂ) +
            Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) * (-l / 2) / l : ℝ) : ℂ) := by
      have hr :
          (2 * Real.pi * (n : ℝ) + ϑ) * (l / 2) / l =
            2 * Real.pi * (n : ℝ) + ϑ + (2 * Real.pi * (n : ℝ) + ϑ) * (-l / 2) / l := by
        field_simp [hl0]
        ring
      rw [hr]
      push_cast
      ring
    rw [harg, Complex.exp_add, Complex.exp_add, hexp_2pin, one_mul]
    ring
  have hmod : ∀ x : ℝ, ‖boxMomentumEigenfunc l ϑ n x‖ = 1 / Real.sqrt l := by
    intro x
    unfold boxMomentumEigenfunc
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      show Complex.I * (((2 * Real.pi * (n : ℝ) + ϑ) * x / l : ℝ) : ℂ) =
        (((2 * Real.pi * (n : ℝ) + ϑ) * x / l : ℝ) : ℂ) * Complex.I by ring,
      Complex.norm_exp_ofReal_mul_I, mul_one]
  exact ⟨hstd, hsym, hmod⟩

/-- **Section 4.1 (Standard box `[0, l]` domain escape)**:
for any `l > 0` and any `φ ∈ D(P_x^ϑ)` with `φ(0) ≠ 0` (in particular, every momentum
eigenfunction `u_n^ϑ`), the position operator `X` removes `φ` from `D(P_x^ϑ)`. -/
theorem stdBox_posMul_escapes_domain {l : ℝ} (hl : 0 < l) (ϑ : ℝ)
    {φ : ℝ → ℂ} (hdom : inStdBoxMomentumDom l ϑ φ) (hφ0 : φ 0 ≠ 0) :
    ¬ inStdBoxMomentumDom l ϑ (posMul φ) := by
  intro hX
  unfold inStdBoxMomentumDom at hdom hX
  unfold posMul at hX
  rw [hdom] at hX
  simp only [Complex.ofReal_zero, zero_mul, mul_zero] at hX
  have hlC : (l : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hl.ne'
  have hexp : Complex.exp (Complex.I * (ϑ : ℂ)) ≠ 0 := Complex.exp_ne_zero _
  have hprod : (l : ℂ) * (Complex.exp (Complex.I * (ϑ : ℂ)) * φ 0) = 0 := hX
  rcases mul_eq_zero.mp hprod with h1 | h2
  · exact hlC h1
  · rcases mul_eq_zero.mp h2 with h2a | h2b
    · exact hexp h2a
    · exact hφ0 h2b

/-- **Section 4.2 (Symmetric box `[-l/2, l/2]` phase shift by `π`, Eqs. (30)–(31))**:
for any `l > 0` and any `φ ∈ D(Π_x^ϑ)`, multiplication by `x` maps `φ` into the shifted
domain `D(Π_x^{ϑ + π})`, and removes `φ` from `D(Π_x^ϑ)` whenever `φ(-l/2) ≠ 0` (in particular
for every momentum eigenfunction `u_n^ϑ`). -/
theorem symBox_posMul_shifts_phase {l : ℝ} (hl : 0 < l) (ϑ : ℝ)
    {φ : ℝ → ℂ} (hdom : inSymBoxMomentumDom l ϑ φ) :
    inSymBoxMomentumDom l (ϑ + Real.pi) (posMul φ) ∧
      (φ (-l / 2) ≠ 0 → ¬ inSymBoxMomentumDom l ϑ (posMul φ)) := by
  unfold inSymBoxMomentumDom at hdom ⊢
  unfold posMul
  have hexp_pi : Complex.exp (Complex.I * ((ϑ + Real.pi : ℝ) : ℂ)) =
      -Complex.exp (Complex.I * (ϑ : ℂ)) := by
    rw [Complex.ofReal_add, mul_add, Complex.exp_add, mul_comm Complex.I (Real.pi : ℂ),
      Complex.exp_pi_mul_I]
    ring
  have hshift : ((l / 2 : ℝ) : ℂ) * φ (l / 2) =
      Complex.exp (Complex.I * ((ϑ + Real.pi : ℝ) : ℂ)) * (((-l / 2 : ℝ) : ℂ) * φ (-l / 2)) := by
    rw [hdom, hexp_pi]
    push_cast
    ring
  refine ⟨hshift, ?_⟩
  intro hne hstay
  rw [hdom] at hstay
  have hzero : (l : ℂ) * (Complex.exp (Complex.I * (ϑ : ℂ)) * φ (-l / 2)) = 0 := by
    have : ((l / 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (ϑ : ℂ)) * φ (-l / 2)) -
        Complex.exp (Complex.I * (ϑ : ℂ)) * (((-l / 2 : ℝ) : ℂ) * φ (-l / 2)) = 0 :=
      sub_eq_zero.mpr hstay
    push_cast at this
    linear_combination this
  rcases mul_eq_zero.mp hzero with hl0 | h2
  · exact Complex.ofReal_ne_zero.mpr hl.ne' hl0
  · rcases mul_eq_zero.mp h2 with hexp0 | hφ0
    · exact Complex.exp_ne_zero _ hexp0
    · exact hne hφ0

/-- Boundary correction factor `(l / 2)(‖φ(-l/2)‖² + ‖φ(l/2)‖²) - 1` appearing in the
modified position–momentum commutator Eq. (37) of arXiv:2010.08339v1. -/
def modifiedBoxCommutatorFactor (l : ℝ) (φ : ℝ → ℂ) : ℝ :=
  (l / 2) * (‖φ (-l / 2)‖ ^ 2 + ‖φ (l / 2)‖ ^ 2) - 1

/-- **Eqs. (37)–(39) of arXiv:2010.08339v1**:
the boundary correction factor vanishes on every momentum eigenfunction `u_n^ϑ` and on any
wavefunction satisfying `‖φ(-l/2)‖ = ‖φ(l/2)‖ = 1/√l`, and vanishes iff
`‖φ(-l/2)‖² + ‖φ(l/2)‖² = 2 / l`. -/
theorem modifiedBoxCommutatorFactor_characterization {l : ℝ} (hl : 0 < l) :
    (∀ ϑ : ℝ, ∀ n : ℤ, modifiedBoxCommutatorFactor l (boxMomentumEigenfunc l ϑ n) = 0) ∧
      (∀ φ : ℝ → ℂ, modifiedBoxCommutatorFactor l φ = 0 ↔
        ‖φ (-l / 2)‖ ^ 2 + ‖φ (l / 2)‖ ^ 2 = 2 / l) := by
  have hl0 : l ≠ 0 := hl.ne'
  have hsq : (Real.sqrt l) ^ 2 = l := Real.sq_sqrt hl.le
  constructor
  · intro ϑ n
    unfold modifiedBoxCommutatorFactor
    have hm := (boxMomentumEigenfunc_in_domains hl ϑ n).2.2
    rw [hm (-l / 2), hm (l / 2), div_pow, one_pow, hsq]
    field_simp [hl0]
    ring
  · intro φ
    unfold modifiedBoxCommutatorFactor
    constructor
    · intro h
      have h1 : (l / 2) * (‖φ (-l / 2)‖ ^ 2 + ‖φ (l / 2)‖ ^ 2) = 1 := sub_eq_zero.mp h
      rw [eq_div_iff hl0]
      linarith
    · intro h
      rw [h]
      field_simp [hl0]
      ring

end ParticleInBox

section PTSymmetricNonUniversality

/-- Two-dimensional parity matrix `P = σ_x` (`P² = I`, `P† = P`). -/
def parityMat2 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- `2 × 2` PT-symmetry condition `P * H.map star * P = H` (Eq. (41) with `P = σ_x` and `T`
componentwise complex conjugation). -/
def isPTSymmetric2 (H : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  parityMat2 * H.map (starRingEnd ℂ) * parityMat2 = H

/-- Metric pseudo-Hermiticity (`CPT`-observable) condition `A† η = η A` with respect to a
positive-definite metric `η = C P` induced by a PT-symmetric Hamiltonian (Sec. 5). -/
def isMetricObservable2 (η A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  Aᴴ * η = η * A

/-- `η`-inner-product expectation value `⟨ψ | η A | ψ⟩` for a `2`-vector `ψ`. -/
def metricExpect2 (η A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℂ) : ℂ :=
  dotProduct (star ψ) ((η * A).mulVec ψ)

/-- Any `η`-observable with Hermitian `η` has real `η`-expectation value on every vector `ψ`. -/
theorem metricExpect2_im_eq_zero_of_observable {η A : Matrix (Fin 2) (Fin 2) ℂ}
    (hη : η.IsHermitian) (hA : isMetricObservable2 η A) (ψ : Fin 2 → ℂ) :
    (metricExpect2 η A ψ).im = 0 := by
  have hηA : (η * A).IsHermitian := by
    unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_mul, hη.eq, hA]
  have hconj : star (metricExpect2 η A ψ) = metricExpect2 η A ψ := by
    unfold metricExpect2
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
      Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hji : star ((η * A) j i) = (η * A) i j := by
      have := congrFun (congrFun hηA.eq i) j
      simpa [Matrix.conjTranspose_apply] using this
    rw [hji]
    ring
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

/-- **Section 5 / Section 6 theorem (Hamiltonian-dependence of `CPT` observables in PT-symmetric
quantum mechanics)**:
There exist two PT-symmetric `2 × 2` Hamiltonians `H₁, H₂`, corresponding positive-definite
Hermitian `CPT` metrics `η₁, η₂` (with `H_k` being `η_k`-observable), an operator `A`, and a
state `ψ` such that:
1. `A` is an `η₁`-observable (hence has real `η₁`-expectation values on all states),
2. `A` is NOT an `η₂`-observable, and in fact `Im ⟨ψ | η₂ A | ψ⟩ ≠ 0`. -/
theorem pt_symmetric_observable_hamiltonian_dependent :
    ∃ (H₁ H₂ η₁ η₂ A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℂ),
      isPTSymmetric2 H₁ ∧ isPTSymmetric2 H₂ ∧
      η₁.IsHermitian ∧ η₂.IsHermitian ∧
      isMetricObservable2 η₁ H₁ ∧ isMetricObservable2 η₂ H₂ ∧
      isMetricObservable2 η₁ A ∧ ¬ isMetricObservable2 η₂ A ∧
      (metricExpect2 η₂ A ψ).im ≠ 0 := by
  let H₁ : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let H₂ : Matrix (Fin 2) (Fin 2) ℂ := !![Complex.I, 2; 2, -Complex.I]
  let η₁ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
  let η₂ : Matrix (Fin 2) (Fin 2) ℂ := !![2, -Complex.I; Complex.I, 2]
  let A : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let ψ : Fin 2 → ℂ := ![1, 1]
  refine ⟨H₁, H₂, η₁, η₂, A, ψ, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- isPTSymmetric2 H₁
    unfold isPTSymmetric2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [parityMat2, H₁, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  · -- isPTSymmetric2 H₂
    unfold isPTSymmetric2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [parityMat2, H₂, Matrix.mul_apply, Matrix.vecMul, dotProduct, Fin.sum_univ_two,
        map_ofNat]
  · -- η₁ Hermitian
    ext i j; fin_cases i <;> fin_cases j <;> simp [η₁, Matrix.conjTranspose_apply]
  · -- η₂ Hermitian
    ext i j; fin_cases i <;> fin_cases j <;> simp [η₂, Matrix.conjTranspose_apply]
  · -- H₁ is η₁-observable
    unfold isMetricObservable2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [η₁, H₁, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · -- H₂ is η₂-observable: H₂† η₂ = η₂ H₂
    unfold isMetricObservable2
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [η₂, H₂, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two, map_ofNat]
       ring_nf)
  · -- A is η₁-observable
    unfold isMetricObservable2
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [η₁, A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · -- A is NOT η₂-observable
    intro h
    unfold isMetricObservable2 at h
    have h01 := congrFun (congrFun h 0) 1
    simp [η₂, A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] at h01
    have him := congrArg Complex.im h01
    norm_num at him
  · -- Im ⟨ψ | η₂ A | ψ⟩ = 2 ≠ 0
    have hval : metricExpect2 η₂ A ψ = 2 * Complex.I := by
      simp [metricExpect2, η₂, A, ψ, dotProduct, Matrix.mulVec, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    rw [hval]
    norm_num

end PTSymmetricNonUniversality

end QatlibQuantumInformation.Papers.CuriositiesUR20
