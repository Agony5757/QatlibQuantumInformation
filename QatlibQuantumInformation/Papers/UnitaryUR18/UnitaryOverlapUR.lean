module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Strong unitary and overlap uncertainty relations (Bong–Tischler–Patel–Wollmann–Pryde–Hall 2018)

This module formalizes the mathematical theory of
K.-W. Bong, N. Tischler, R. B. Patel, S. Wollmann, G. J. Pryde, and M. J. W. Hall,
*Strong unitary and overlap uncertainty relations: theory and experiment*,
arXiv:1711.08112v3 (2018; Phys. Rev. Lett. 120, 230402), including its Supplemental Material:

- General `n`-operator Gram-matrix unitary uncertainty relation `G(ρ) ≥ 0`, `det G(ρ) ≥ 0`
  (Eq. (1), Eqs. (S.1)–(S.4)), physical phase invariance `G → K G K†` (Eqs. (S.18)–(S.19)),
  and Schur-complement ellipsoid inequality `u u† ≤ C` (Eq. (S.17)).
- Exact `n = 2` unitary uncertainty relation `Var U Var V ≥ |⟨U† V⟩ - ⟨U†⟩⟨V⟩|²`
  (Eq. (2), Eqs. (S.5)–(S.6)) and generalized Bargmann-invariant / geometric-phase form
  (Eqs. (4)–(5), (S.21)).
- Pure-state universal saturation in dimension `d ≤ n`, invertible qubit saturation
  characterization `det G(ρ) = 0 ↔ [U, V] = 0` for `n = 2` (Sec. I.C, Eqs. (S.11)–(S.13)),
  and formal counterexamples in both directions refuting the Supplemental Material Sec. I.C
  overgeneralization to higher `d` (`d = 3, n = 2`) and higher `n` (`d = 2, n = 3`).
- Tight state-independent qubit uncertainty relation (Sec. I.D, Eqs. (S.14)–(S.16)).
- Tight 3-state overlap uncertainty relation `T₁₂ + T₁₃ + T₂₃ - 2 √(T₁₂ T₁₃ T₂₃) ≤ 1`
  (Eq. (6), Eq. (S.29)), geodesic saturation characterization (Eqs. (S.30)–(S.32)), strict
  dominance over the trace-distance triangle inequality (Eq. (S.33)), and 4-state Bargmann
  and overlap uncertainty relations (Eqs. (S.22), (S.37)).
- Out-of-time-order correlator (OTOC) upper bound and commutator lower bound (Eqs. (10)–(12)).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.UnitaryUR18

open scoped BigOperators Matrix ComplexOrder
open Complex

section GramMatrixUUR

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Extend `n` operators `U₁, ..., Uₙ` by prepending `U₀ = I`. -/
def extOp {n : ℕ} (U : Fin n → Matrix d d ℂ) : Fin (n + 1) → Matrix d d ℂ :=
  Fin.cons (1 : Matrix d d ℂ) U

/-- Gram matrix `G_{jk}(ρ) = Tr(ρ U_j† U_k)` for `U₀ = I, U₁, ..., Uₙ` (Eq. (1), Eq. (S.3)). -/
def gramMat {n : ℕ} (ρ : MState d) (U : Fin n → Matrix d d ℂ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
  Matrix.of fun j k => (ρ.M.mat * (extOp U j)ᴴ * extOp U k).trace

/-- Pure-state Gram matrix `G_{jk}(ψ) = ⟨ψ_j | ψ_k⟩` for any `m` state vectors `ψ : Fin m → d → ℂ`. -/
def vecGramMat {m : ℕ} (ψ : Fin m → d → ℂ) : Matrix (Fin m) (Fin m) ℂ :=
  Matrix.of fun j k => ∑ x : d, star (ψ j x) * ψ k x

/-- Unitary variance `Var U := 1 - |⟨U⟩|²` (Eq. (2)). -/
def unitaryVar (ρ : MState d) (U : Matrix d d ℂ) : ℝ :=
  1 - ‖(ρ.M.mat * U).trace‖ ^ 2

/-- Expectation value `⟨A⟩_ρ = Tr(ρ A)`. -/
def expVal (ρ : MState d) (A : Matrix d d ℂ) : ℂ :=
  (ρ.M.mat * A).trace

private lemma expVal_conjTranspose (ρ : MState d) (A : Matrix d d ℂ) :
    expVal ρ Aᴴ = star (expVal ρ A) := by
  simp only [expVal]
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, ρ.M.H.eq, Matrix.trace_mul_comm]

private lemma state_trace_one (ρ : MState d) : (ρ.M.mat).trace = 1 := by
  simp

private lemma gramMat_quad {n : ℕ} (ρ : MState d) (U : Fin n → Matrix d d ℂ)
    (c : Fin (n + 1) → ℂ) :
    star c ⬝ᵥ (gramMat ρ U).mulVec c =
      (ρ.M.mat * (∑ j : Fin (n + 1), c j • extOp U j)ᴴ *
        (∑ k : Fin (n + 1), c k • extOp U k)).trace := by
  rw [Matrix.conjTranspose_sum, Matrix.mul_assoc, Matrix.sum_mul, Matrix.mul_sum, Matrix.trace_sum]
  simp only [dotProduct, Matrix.mulVec, gramMat, Matrix.of_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_smul, Matrix.trace_smul, Matrix.trace_smul, ← Matrix.mul_assoc]
  simp [smul_eq_mul, mul_comm]

/-- Operator Hilbert-Schmidt quadratic form for any density matrix `ρ` and matrix `X`:
`Tr(ρ X† X)` is real and nonnegative. -/
private lemma trace_state_mul_conjTranspose_mul_self_nonneg (ρ : MState d) (X : Matrix d d ℂ) :
    0 ≤ (ρ.M.mat * Xᴴ * X).trace := by
  let s : Matrix d d ℂ := ρ.M.sqrt.mat
  have hsH : s.IsHermitian := ρ.M.sqrt.H
  have hs2 : s * s = ρ.M.mat := HermitianMat.sqrt_sq ρ.pos.le
  have htr : (ρ.M.mat * Xᴴ * X).trace = ((X * s)ᴴ * (X * s)).trace := by
    calc
      (ρ.M.mat * Xᴴ * X).trace = (s * s * Xᴴ * X).trace := by rw [← hs2]
      _ = (s * (s * Xᴴ * X)).trace := by simp only [Matrix.mul_assoc]
      _ = ((s * Xᴴ * X) * s).trace := Matrix.trace_mul_comm _ _
      _ = (sᴴ * Xᴴ * (X * s)).trace := by rw [hsH.eq]; simp only [Matrix.mul_assoc]
      _ = ((X * s)ᴴ * (X * s)).trace := by rw [Matrix.conjTranspose_mul]
  rw [htr]
  have hpos : ((X * s)ᴴ * (X * s)).PosSemidef := Matrix.posSemidef_conjTranspose_mul_self (X * s)
  simpa [Matrix.trace] using Finset.sum_nonneg fun i _ => hpos.diag_nonneg

/-- **General Gram-matrix positivity (Eq. (1), Eq. (S.3))**:
for any density matrix `ρ` and any `n` operators `U₁, ..., Uₙ`, the `(n + 1) × (n + 1)` Gram
matrix `G_{jk}(ρ) = Tr(ρ U_j† U_k)` is positive semidefinite. -/
theorem gramMat_posSemidef {n : ℕ} (ρ : MState d) (U : Fin n → Matrix d d ℂ) :
    (gramMat ρ U).PosSemidef := by
  have hHerm : (gramMat ρ U).IsHermitian := by
    ext j k
    simp only [gramMat, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ρ.M.H.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun c => ?_⟩
  rw [gramMat_quad]
  exact trace_state_mul_conjTranspose_mul_self_nonneg ρ _

/-- **Unitary Uncertainty Relation (Eq. (1), Eq. (S.4))**:
`det G(ρ) ≥ 0` (real and nonnegative) for any density matrix `ρ` and any `n` operators. -/
theorem unitaryUR_det_nonneg {n : ℕ} (ρ : MState d) (U : Fin n → Matrix d d ℂ) :
    0 ≤ (gramMat ρ U).det :=
  (gramMat_posSemidef ρ U).det_nonneg

/-- **Physical phase invariance (Eqs. (S.18)–(S.19))**:
replacing `U_j` by `e^{i φ_j} U_j` conjugates `G(ρ)` by the diagonal unitary matrix
`K = diag(1, e^{-i φ_1}, ..., e^{-i φ_n})` and leaves `det G(ρ)` invariant. -/
theorem gramMat_phase_invariance {n : ℕ} (ρ : MState d) (U : Fin n → Matrix d d ℂ)
    (φ : Fin n → ℝ) :
    let U' : Fin n → Matrix d d ℂ := fun j => Complex.exp (Complex.I * (φ j : ℂ)) • U j
    let K : Matrix (Fin (n + 1)) (Fin (n + 1)) ℂ :=
      Matrix.diagonal (Fin.cons (1 : ℂ) fun j => Complex.exp (-Complex.I * (φ j : ℂ)))
    gramMat ρ U' = K * gramMat ρ U * Kᴴ ∧ (gramMat ρ U').det = (gramMat ρ U).det := by
  intro U' K
  let diagEntry : Fin (n + 1) → ℂ := Fin.cons (1 : ℂ) fun j => Complex.exp (-Complex.I * (φ j : ℂ))
  have hKdag : Kᴴ = Matrix.diagonal (star diagEntry) := by
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp [K, diagEntry, Matrix.conjTranspose_apply]
    · simp [K, diagEntry, Matrix.conjTranspose_apply, hjk, Ne.symm hjk]
  have hphase : ∀ j : Fin (n + 1), extOp U' j = star (diagEntry j) • extOp U j := by
    intro j
    cases j using Fin.cases with
    | zero => simp [extOp, diagEntry]
    | succ i =>
      simp only [extOp, diagEntry, Fin.cons_succ, U', Complex.star_def, ← Complex.exp_conj]
      congr 2
      simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hK : gramMat ρ U' = K * gramMat ρ U * Kᴴ := by
    rw [hKdag]
    ext j k
    change (ρ.M.mat * (extOp U' j)ᴴ * extOp U' k).trace =
      ((Matrix.diagonal diagEntry * gramMat ρ U) * Matrix.diagonal (star diagEntry)) j k
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [gramMat, Matrix.of_apply, Pi.star_apply]
    rw [hphase j, hphase k, Matrix.conjTranspose_smul, star_star, Matrix.mul_smul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul]
    simp [smul_eq_mul, mul_comm, mul_left_comm]
  have hKK : K * Kᴴ = 1 := by
    rw [hKdag]
    change Matrix.diagonal diagEntry * Matrix.diagonal (star diagEntry) = 1
    rw [Matrix.diagonal_mul_diagonal]
    ext j k
    simp only [Matrix.diagonal_apply, Matrix.one_apply, Pi.star_apply]
    split_ifs with hjk
    · subst hjk
      cases j using Fin.cases with
      | zero => simp [diagEntry]
      | succ i =>
        simp only [diagEntry, Fin.cons_succ, Complex.star_def, ← Complex.exp_conj,
          ← Complex.exp_add]
        have hzero : (-Complex.I * (φ i : ℂ)) + (starRingEnd ℂ) (-Complex.I * (φ i : ℂ)) = 0 := by
          simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
        rw [hzero, Complex.exp_zero]
    · rfl
  have hKdet : K.det * Kᴴ.det = 1 := by rw [← Matrix.det_mul, hKK, Matrix.det_one]
  refine ⟨hK, ?_⟩
  rw [hK, Matrix.det_mul, Matrix.det_mul]
  calc
    K.det * (gramMat ρ U).det * Kᴴ.det
      = (K.det * Kᴴ.det) * (gramMat ρ U).det := by ring
    _ = (gramMat ρ U).det := by rw [hKdet, one_mul]

/-- **Schur-complement matrix inequality `u u† ≤ C` (Eq. (S.17))**:
with `u_j = ⟨U_j⟩` and `C_{jk} = ⟨U_j† U_k⟩`, the `n × n` matrix `C - u u†` is positive
semidefinite. -/
theorem unitaryUR_schur_ellipsoid {n : ℕ} (ρ : MState d) (U : Fin n → Matrix d d ℂ) :
    (Matrix.of fun j k : Fin n =>
      expVal ρ ((U j)ᴴ * U k) - star (expVal ρ (U j)) * expVal ρ (U k)).PosSemidef := by
  let M : Matrix (Fin n) (Fin n) ℂ :=
    Matrix.of fun j k => expVal ρ ((U j)ᴴ * U k) - star (expVal ρ (U j)) * expVal ρ (U k)
  have hHerm : M.IsHermitian := by
    ext j k
    simp only [M, Matrix.conjTranspose_apply, Matrix.of_apply, star_sub, star_mul, star_star]
    have h := expVal_conjTranspose ρ ((U k)ᴴ * U j)
    have h' : star (expVal ρ ((U k)ᴴ * U j)) = expVal ρ ((U j)ᴴ * U k) := by
      simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h.symm
    rw [h']
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun c => ?_⟩
  let s : ℂ := ∑ k : Fin n, c k * expVal ρ (U k)
  let v : Fin (n + 1) → ℂ := Fin.cons (-s) c
  have hGpos := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (gramMat_posSemidef ρ U)).2 v
  have htr1 : (ρ.M.mat).trace = 1 := state_trace_one ρ
  have hquad : star v ⬝ᵥ (gramMat ρ U).mulVec v = star c ⬝ᵥ M.mulVec c := by
    have hL : star v ⬝ᵥ (gramMat ρ U).mulVec v =
        star (-s) * ((-s) + ∑ k : Fin n, expVal ρ (U k) * c k) +
          ∑ j : Fin n, star (c j) *
            (expVal ρ (U j)ᴴ * (-s) + ∑ k : Fin n, expVal ρ ((U j)ᴴ * U k) * c k) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_succ, Pi.star_apply, v, Fin.cons_zero,
        Fin.cons_succ, gramMat, extOp, Matrix.of_apply, Matrix.conjTranspose_one, Matrix.mul_one,
        htr1, one_mul, expVal, Matrix.mul_assoc]
    have hS1 : ∑ k : Fin n, expVal ρ (U k) * c k = s :=
      Finset.sum_congr rfl fun k _ => mul_comm _ _
    have hstar_s : ∑ j : Fin n, star (c j) * star (expVal ρ (U j)) = star s := by
      simp only [s, star_sum, star_mul]
      refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    have hS2 : ∑ j : Fin n, star (c j) * (expVal ρ (U j)ᴴ * (-s)) = -(star s * s) := by
      have hs : ∑ j : Fin n, star (c j) * expVal ρ (U j)ᴴ = star s := by
        rw [← hstar_s]
        refine Finset.sum_congr rfl fun j _ => by rw [expVal_conjTranspose]
      calc
        ∑ j : Fin n, star (c j) * (expVal ρ (U j)ᴴ * (-s))
          = (∑ j : Fin n, star (c j) * expVal ρ (U j)ᴴ) * (-s) := by
              rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun j _ => by ring
        _ = -(star s * s) := by rw [hs]; ring
    have hR : star c ⬝ᵥ M.mulVec c =
        (∑ j : Fin n, ∑ k : Fin n, star (c j) * (expVal ρ ((U j)ᴴ * U k) * c k)) -
          star s * s := by
      have hss : ∑ j : Fin n, ∑ k : Fin n,
          star (c j) * (star (expVal ρ (U j)) * expVal ρ (U k) * c k) = star s * s := by
        calc
          ∑ j : Fin n, ∑ k : Fin n,
              star (c j) * (star (expVal ρ (U j)) * expVal ρ (U k) * c k)
            = (∑ j : Fin n, star (c j) * star (expVal ρ (U j))) *
                (∑ k : Fin n, expVal ρ (U k) * c k) := by
                rw [Finset.sum_mul]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = star s * s := by rw [hstar_s, hS1]
      rw [← hss]
      simp only [dotProduct, Matrix.mulVec, M, Matrix.of_apply, Pi.star_apply, sub_mul, mul_sub,
        Finset.mul_sum, Finset.sum_sub_distrib]
    rw [hL, hR, hS1, neg_add_cancel, mul_zero, zero_add]
    have hsplit : ∑ j : Fin n, star (c j) *
        (expVal ρ (U j)ᴴ * (-s) + ∑ k : Fin n, expVal ρ ((U j)ᴴ * U k) * c k) =
        (∑ j : Fin n, star (c j) * (expVal ρ (U j)ᴴ * (-s))) +
          ∑ j : Fin n, ∑ k : Fin n, star (c j) * (expVal ρ ((U j)ᴴ * U k) * c k) := by
      simp only [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    rw [hsplit, hS2]
    ring
  rw [← hquad]
  exact hGpos

end GramMatrixUUR

section TwoUnitaryAndBargmann

variable {d : Type} [Fintype d] [DecidableEq d]

private lemma norm_expVal_le_one (ρ : MState d) {U : Matrix d d ℂ} (hU : Uᴴ * U = 1) :
    ‖expVal ρ U‖ ≤ 1 := by
  have hschur := (Matrix.posSemidef_iff_dotProduct_mulVec.mp
    (unitaryUR_schur_ellipsoid ρ ![U])).2 ![1]
  have htr1 : (ρ.M.mat).trace = 1 := state_trace_one ρ
  have hdiag : (0 : ℂ) ≤ (1 : ℂ) - star (expVal ρ U) * expVal ρ U := by
    simpa [dotProduct, Matrix.mulVec, expVal, hU, htr1] using hschur
  have hre : 0 ≤ ((1 : ℂ) - star (expVal ρ U) * expVal ρ U).re :=
    (Complex.le_def.mp hdiag).1
  have hmul : (star (expVal ρ U) * expVal ρ U).re = ‖expVal ρ U‖ ^ 2 := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hsq : ‖expVal ρ U‖ ^ 2 ≤ 1 := by
    simp only [Complex.sub_re, Complex.one_re, hmul] at hre
    linarith
  nlinarith [norm_nonneg (expVal ρ U)]

/-- Basic bounds `0 ≤ Var U ≤ 1` for a unitary operator `U` (Eq. (2)). -/
theorem unitaryVar_bounds (ρ : MState d) {U : Matrix d d ℂ} (hU : Uᴴ * U = 1) :
    0 ≤ unitaryVar ρ U ∧ unitaryVar ρ U ≤ 1 := by
  have hle := norm_expVal_le_one ρ hU
  have hnn : 0 ≤ ‖expVal ρ U‖ := norm_nonneg _
  refine ⟨?_, ?_⟩
  · unfold unitaryVar expVal at *; nlinarith
  · unfold unitaryVar; nlinarith [sq_nonneg ‖(ρ.M.mat * U).trace‖]

/-- **Exact `n = 2` Unitary Uncertainty Relation and Bargmann Form (Eqs. (2), (5), (S.5)–(S.6), (S.21))**:
for any density matrix `ρ` and any two unitary operators `U, V`:
1. `Var U * Var V ≥ |⟨U† V⟩ - ⟨U†⟩⟨V⟩|²`,
2. `1 - |⟨U⟩|² - |⟨V⟩|² - |⟨U† V⟩|² + 2 Re(⟨U⟩ ⟨U† V⟩ ⟨V†⟩) ≥ 0`. -/
theorem unitaryUR_two (ρ : MState d) {U V : Matrix d d ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ‖expVal ρ (Uᴴ * V) - expVal ρ Uᴴ * expVal ρ V‖ ^ 2 ≤ unitaryVar ρ U * unitaryVar ρ V ∧
    0 ≤ 1 - ‖expVal ρ U‖ ^ 2 - ‖expVal ρ V‖ ^ 2 - ‖expVal ρ (Uᴴ * V)‖ ^ 2 +
      2 * (expVal ρ U * expVal ρ (Uᴴ * V) * expVal ρ Vᴴ).re := by
  have hdet_nonneg := unitaryUR_det_nonneg ρ ![U, V]
  have htr1 : (ρ.M.mat).trace = 1 := state_trace_one ρ
  set u : ℂ := expVal ρ U
  set v : ℂ := expVal ρ V
  set w : ℂ := expVal ρ (Uᴴ * V)
  have hu' : expVal ρ Uᴴ = star u := expVal_conjTranspose ρ U
  have hv' : expVal ρ Vᴴ = star v := expVal_conjTranspose ρ V
  have hw' : expVal ρ (Vᴴ * U) = star w := by
    have h := expVal_conjTranspose ρ (Uᴴ * V)
    simpa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] using h
  have hGmat : gramMat ρ ![U, V] = !![1, u, v; star u, 1, w; star v, star w, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [gramMat, extOp, Matrix.mul_assoc, hU, hV]
    · rfl
    · rfl
    · exact hu'
    · rfl
    · exact hv'
    · exact hw'
  have hdet3 : (gramMat ρ ![U, V]).det =
      1 - u * star u - v * star v - w * star w + (u * w * star v + star u * star w * v) := by
    rw [hGmat]
    simp [Matrix.det_fin_three]
    ring
  have hre : 0 ≤ (1 - u * star u - v * star v - w * star w +
      (u * w * star v + star u * star w * v)).re := by
    rw [hdet3] at hdet_nonneg
    simpa using (Complex.le_def.mp hdet_nonneg).1
  have hns : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hB : (u * w * star v + star u * star w * v).re = 2 * (u * w * star v).re := by
    have hst : star u * star w * v = star (u * w * star v) := by
      simp only [star_mul, star_star]; ring
    rw [hst]
    simp; ring
  have hbar : 0 ≤ 1 - ‖u‖ ^ 2 - ‖v‖ ^ 2 - ‖w‖ ^ 2 + 2 * (u * w * star v).re := by
    simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hns, hB] at hre
    exact hre
  have hsub : ‖w - star u * v‖ ^ 2 =
      ‖w‖ ^ 2 + ‖u‖ ^ 2 * ‖v‖ ^ 2 - 2 * (u * w * star v).re := by
    rw [← hns (w - star u * v)]
    have h1 : (w - star u * v) * star (w - star u * v) =
        w * star w + (u * star u) * (v * star v) - (u * w * star v + star u * star w * v) := by
      simp only [star_sub, star_mul, star_star]; ring
    rw [h1, Complex.sub_re, Complex.add_re, hns w, hB]
    have hprod : ((u * star u) * (v * star v)).re = ‖u‖ ^ 2 * ‖v‖ ^ 2 := by
      have hu1 : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hv1 : v * star v = ((‖v‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hu1, hv1]; norm_cast
    rw [hprod]
  refine ⟨?_, ?_⟩
  · rw [hu']
    change ‖w - star u * v‖ ^ 2 ≤ (1 - ‖u‖ ^ 2) * (1 - ‖v‖ ^ 2)
    rw [hsub]; nlinarith
  · rw [hv']; exact hbar

/-- **Generalized Bargmann phase form (Eq. (5))**:
when `B = ⟨U⟩ ⟨U† V⟩ ⟨V†⟩ ≠ 0`,
`Re(B) / ‖B‖ ≥ (|⟨U⟩|² + |⟨V⟩|² + |⟨U† V⟩|² - 1) / (2 |⟨U⟩| |⟨U† V⟩| |⟨V†⟩|)`. -/
theorem unitaryUR_two_bargmann_cos (ρ : MState d) {U V : Matrix d d ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1)
    (hB : expVal ρ U * expVal ρ (Uᴴ * V) * expVal ρ Vᴴ ≠ 0) :
    (‖expVal ρ U‖ ^ 2 + ‖expVal ρ V‖ ^ 2 + ‖expVal ρ (Uᴴ * V)‖ ^ 2 - 1) /
      (2 * ‖expVal ρ U‖ * ‖expVal ρ (Uᴴ * V)‖ * ‖expVal ρ Vᴴ‖) ≤
      (expVal ρ U * expVal ρ (Uᴴ * V) * expVal ρ Vᴴ).re /
        ‖expVal ρ U * expVal ρ (Uᴴ * V) * expVal ρ Vᴴ‖ := by
  have h2 := (unitaryUR_two ρ hU hV).2
  set B : ℂ := expVal ρ U * expVal ρ (Uᴴ * V) * expVal ρ Vᴴ
  have hBpos : 0 < ‖B‖ := norm_pos_iff.mpr hB
  have hBnorm : ‖B‖ = ‖expVal ρ U‖ * ‖expVal ρ (Uᴴ * V)‖ * ‖expVal ρ Vᴴ‖ := by
    simp only [B, norm_mul]
  have hdenom_pos : 0 < 2 * ‖expVal ρ U‖ * ‖expVal ρ (Uᴴ * V)‖ * ‖expVal ρ Vᴴ‖ := by
    have : 2 * ‖expVal ρ U‖ * ‖expVal ρ (Uᴴ * V)‖ * ‖expVal ρ Vᴴ‖ = 2 * ‖B‖ := by
      rw [hBnorm]; ring
    linarith
  rw [div_le_div_iff₀ hdenom_pos hBpos, hBnorm]
  nlinarith

end TwoUnitaryAndBargmann

section SaturationAndErratum

/-- **Pure-state universal saturation in dimension `d ≤ n` (main text p. 2, Sec. I.C)**:
for any pure state `ψ` in a Hilbert space of dimension `d ≤ n` and any `n` operators
`U₁, ..., Uₙ`, the `n + 1` vectors `ψ, U₁ ψ, ..., Uₙ ψ` are linearly dependent, hence
`det G(ψ) = 0`. -/
theorem pureState_saturates_unitaryUR_of_card_le {d : Type} [Fintype d] [DecidableEq d]
    {n : ℕ} (hdn : Fintype.card d ≤ n) (ψ : d → ℂ) (U : Fin n → Matrix d d ℂ) :
    (vecGramMat fun j : Fin (n + 1) => (extOp U j).mulVec ψ).det = 0 := by
  let v : Fin (n + 1) → (d → ℂ) := fun j => (extOp U j).mulVec ψ
  have hlt : Module.finrank ℂ (d → ℂ) < Fintype.card (Fin (n + 1)) := by
    rw [Module.finrank_pi, Fintype.card_fin]
    omega
  have hnot : ¬ LinearIndependent ℂ v := fun hli =>
    not_le_of_gt hlt (by simpa using hli.fintype_card_le_finrank)
  rw [Fintype.not_linearIndependent_iff] at hnot
  rcases hnot with ⟨c, hsum, hc_ne⟩
  have hmul : (vecGramMat v).mulVec c = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, vecGramMat, Matrix.of_apply, Pi.zero_apply]
    calc
      ∑ k : Fin (n + 1), (∑ x : d, star (v j x) * v k x) * c k
        = ∑ x : d, star (v j x) * (∑ k : Fin (n + 1), c k * v k x) := by
          simp only [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun k _ => by ring
      _ = ∑ x : d, star (v j x) * 0 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          have hx := congrFun hsum x
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx
          rw [hx]
      _ = 0 := by simp
  have hne : c ≠ 0 := by
    intro h0
    rcases hc_ne with ⟨i, hi⟩
    exact hi (congrFun h0 i)
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hne, hmul⟩

/-- Linear dependence of `I, U₁, ..., Uₙ` implies `det G(ρ) = 0` for every state `ρ`. -/
theorem gramMat_det_eq_zero_of_linear_dep {d : Type} [Fintype d] [DecidableEq d]
    {n : ℕ} (ρ : MState d) (U : Fin n → Matrix d d ℂ)
    {c : Fin (n + 1) → ℂ} (hc : c ≠ 0) (hdep : ∑ k : Fin (n + 1), c k • extOp U k = 0) :
    (gramMat ρ U).det = 0 := by
  have hmul : (gramMat ρ U).mulVec c = 0 := by
    ext j
    simp only [Matrix.mulVec, dotProduct, gramMat, Matrix.of_apply, Pi.zero_apply]
    calc
      ∑ k : Fin (n + 1), (ρ.M.mat * (extOp U j)ᴴ * extOp U k).trace * c k
        = (ρ.M.mat * (extOp U j)ᴴ * (∑ k : Fin (n + 1), c k • extOp U k)).trace := by
          rw [Matrix.mul_sum, Matrix.trace_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Matrix.mul_smul, Matrix.trace_smul]
          simp [smul_eq_mul, mul_comm]
      _ = 0 := by rw [hdep, Matrix.mul_zero, Matrix.trace_zero]
  exact Matrix.exists_mulVec_eq_zero_iff.mp ⟨c, hc, hmul⟩

private lemma twoByTwo_comm_linear_dep (U V : Matrix (Fin 2) (Fin 2) ℂ) (hcomm : U * V = V * U) :
    ∃ c : Fin 3 → ℂ, c ≠ 0 ∧ ∑ k : Fin 3, c k • extOp ![U, V] k = 0 := by
  have h00 : U 0 0 * V 0 0 + U 0 1 * V 1 0 = V 0 0 * U 0 0 + V 0 1 * U 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 0) 0
  have h01 : U 0 0 * V 0 1 + U 0 1 * V 1 1 = V 0 0 * U 0 1 + V 0 1 * U 1 1 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 0) 1
  have h10 : U 1 0 * V 0 0 + U 1 1 * V 1 0 = V 1 0 * U 0 0 + V 1 1 * U 1 0 := by
    simpa [Matrix.mul_apply, Fin.sum_univ_two] using congrFun (congrFun hcomm 1) 0
  have hmk : ∀ (α β γ : ℂ),
      (α + β * U 0 0 + γ * V 0 0 = 0) → (β * U 0 1 + γ * V 0 1 = 0) →
      (β * U 1 0 + γ * V 1 0 = 0) → (α + β * U 1 1 + γ * V 1 1 = 0) →
      ∑ k : Fin 3, ![α, β, γ] k • extOp ![U, V] k = 0 := by
    intro α β γ e00 e01 e10 e11
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Fin.sum_univ_three, extOp]
    · linear_combination e00
    · linear_combination e01
    · linear_combination e10
    · linear_combination e11
  by_cases hu01 : U 0 1 ≠ 0
  · refine ⟨![V 0 0 - (V 0 1 / U 0 1) * U 0 0, V 0 1 / U 0 1, -1],
      fun h => (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)) (by simpa using congrFun h 2),
      hmk _ _ _ (by ring) (by field_simp [hu01]; ring)
        (by field_simp [hu01]; linear_combination -h00)
        (by field_simp [hu01]; linear_combination -h01)⟩
  · push Not at hu01
    by_cases hu10 : U 1 0 ≠ 0
    · refine ⟨![V 0 0 - (V 1 0 / U 1 0) * U 0 0, V 1 0 / U 1 0, -1],
        fun h => (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)) (by simpa using congrFun h 2),
        hmk _ _ _ (by ring) (by field_simp [hu10]; linear_combination h00)
          (by field_simp [hu10]; ring)
          (by field_simp [hu10]; linear_combination h10)⟩
    · push Not at hu10
      by_cases hdiag : U 0 0 = U 1 1
      · refine ⟨![-U 0 0, 1, 0],
          fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa using congrFun h 1),
          hmk _ _ _ (by ring) (by rw [hu01]; ring) (by rw [hu10]; ring) (by rw [hdiag]; ring)⟩
      · have hne : U 0 0 - U 1 1 ≠ 0 := sub_ne_zero.mpr hdiag
        have hv01 : V 0 1 = 0 := by
          have hmul : (U 0 0 - U 1 1) * V 0 1 = 0 := by
            linear_combination h01 + (V 0 0 - V 1 1) * hu01
          exact (mul_eq_zero.mp hmul).resolve_left hne
        have hv10 : V 1 0 = 0 := by
          have hmul : (U 0 0 - U 1 1) * V 1 0 = 0 := by
            linear_combination -h10 + (V 0 0 - V 1 1) * hu10
          exact (mul_eq_zero.mp hmul).resolve_left hne
        refine ⟨![V 0 0 - ((V 0 0 - V 1 1) / (U 0 0 - U 1 1)) * U 0 0,
            (V 0 0 - V 1 1) / (U 0 0 - U 1 1), -1],
          fun h => (neg_ne_zero.mpr (one_ne_zero : (1 : ℂ) ≠ 0)) (by simpa using congrFun h 2),
          hmk _ _ _ (by ring) (by rw [hu01, hv01]; ring) (by rw [hu10, hv10]; ring)
            (by field_simp [hne]; ring)⟩

/-- **Qubit mixed-state saturation characterization for `n = 2` (Sec. I.C, Eqs. (S.11)–(S.13))**:
an invertible (positive-definite) qubit density matrix `ρ` saturates the `n = 2` unitary
uncertainty relation `det G(ρ) = 0` if and only if `[U, V] = 0`. -/
theorem qubit_invertible_saturates_n2_iff_commute (ρ : MState (Fin 2))
    (hpos : ρ.M.mat.PosDef) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    (gramMat ρ ![U, V]).det = 0 ↔ U * V = V * U := by
  constructor
  · intro hdet
    rcases Matrix.exists_mulVec_eq_zero_iff.mpr hdet with ⟨c, hc_ne, hmul⟩
    let X : Matrix (Fin 2) (Fin 2) ℂ := ∑ k : Fin 3, c k • extOp ![U, V] k
    have htr : (ρ.M.mat * Xᴴ * X).trace = 0 := by
      have hq : star c ⬝ᵥ (gramMat ρ ![U, V]).mulVec c = 0 := by rw [hmul]; simp
      rw [← gramMat_quad ρ ![U, V] c]
      exact hq
    have hXzero : X = 0 := by
      have htr2 : (X * ρ.M.mat * Xᴴ).trace = 0 := by
        calc
          (X * ρ.M.mat * Xᴴ).trace = (X * (ρ.M.mat * Xᴴ)).trace := by simp only [Matrix.mul_assoc]
          _ = (ρ.M.mat * Xᴴ * X).trace := Matrix.trace_mul_comm _ _
          _ = 0 := htr
      have hnn : ∀ i : Fin 2, 0 ≤ star (Xᴴ.col i) ⬝ᵥ ρ.M.mat.mulVec (Xᴴ.col i) := fun i =>
        (Matrix.posSemidef_iff_dotProduct_mulVec.mp hpos.posSemidef).2 (Xᴴ.col i)
      have hsum : ∑ i : Fin 2, star (Xᴴ.col i) ⬝ᵥ ρ.M.mat.mulVec (Xᴴ.col i) = 0 := by
        have heq : ∑ i : Fin 2, star (Xᴴ.col i) ⬝ᵥ ρ.M.mat.mulVec (Xᴴ.col i) =
            (X * ρ.M.mat * Xᴴ).trace := by
          simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, dotProduct, Matrix.mulVec,
            Matrix.col_apply, Matrix.conjTranspose_apply, Pi.star_apply, star_star, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          simp only [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring
        rw [heq, htr2]
      have hre_sum : ∑ i : Fin 2, (star (Xᴴ.col i) ⬝ᵥ ρ.M.mat.mulVec (Xᴴ.col i)).re = 0 := by
        simpa using congrArg Complex.re hsum
      have hdiag : ∀ i : Fin 2, star (Xᴴ.col i) ⬝ᵥ ρ.M.mat.mulVec (Xᴴ.col i) = 0 := fun i =>
        Complex.ext
          ((Finset.sum_eq_zero_iff_of_nonneg (fun j _ => (Complex.le_def.mp (hnn j)).1)).mp
            hre_sum i (Finset.mem_univ i))
          (Complex.le_def.mp (hnn i)).2.symm
      ext i j
      have hcol : Xᴴ.col i = 0 := by
        by_contra hne
        have hgt := (Matrix.posDef_iff_dotProduct_mulVec.mp hpos).2 hne
        rw [hdiag i] at hgt
        exact lt_irrefl 0 hgt
      have hij := congrFun hcol j
      simp only [Matrix.col_apply, Matrix.conjTranspose_apply, Pi.zero_apply] at hij
      exact star_eq_zero.mp hij
    have hlin : c 0 • (1 : Matrix (Fin 2) (Fin 2) ℂ) + c 1 • U + c 2 • V = 0 := by
      simpa [X, Fin.sum_univ_three, extOp, add_assoc] using hXzero
    by_cases h1 : c 1 ≠ 0
    · have hcomm : c 1 • (U * V - V * U) = 0 := by
        have hL := congrArg (fun M => M * V - V * M) hlin
        simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
          Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, sub_zero] at hL
        have : c 0 • (V - V) + c 1 • (U * V - V * U) + c 2 • (V * V - V * V) = 0 := by
          simpa [smul_sub, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hL
        simpa using this
      exact sub_eq_zero.mp ((smul_eq_zero.mp hcomm).resolve_left h1)
    · push Not at h1
      by_cases h2 : c 2 ≠ 0
      · have hcomm : c 2 • (V * U - U * V) = 0 := by
          have hL := congrArg (fun M => M * U - U * M) hlin
          simp only [add_mul, mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
            Matrix.mul_one, Matrix.zero_mul, Matrix.mul_zero, sub_zero] at hL
          have : c 0 • (U - U) + c 1 • (U * U - U * U) + c 2 • (V * U - U * V) = 0 := by
            simpa [smul_sub, sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using hL
          simpa using this
        exact (sub_eq_zero.mp ((smul_eq_zero.mp hcomm).resolve_left h2)).symm
      · push Not at h2
        rw [h1, h2, zero_smul, zero_smul, add_zero, add_zero] at hlin
        have h0 : c 0 = 0 := by simpa using congrFun (congrFun hlin 0) 0
        exfalso
        apply hc_ne
        ext k; fin_cases k <;> assumption
  · intro hcomm
    rcases twoByTwo_comm_linear_dep U V hcomm with ⟨c, hc, hsum⟩
    exact gramMat_det_eq_zero_of_linear_dep ρ ![U, V] hc hsum

/-- **Erratum witness (Supplemental Material Sec. I.C, p. 2/5 — commuting non-saturating in `d = 3, n = 2`)**:
for the maximally mixed invertible qutrit state `ρ = I / 3` and commuting diagonal unitaries
`U = diag(1, 1, -1)`, `V = diag(1, -1, 1)`, we have `[U, V] = 0` yet `det G(ρ) = 16 / 27 ≠ 0`,
refuting the Supplemental Material Sec. I.C claim that an invertible state in higher dimension
saturates the UUR whenever all `U_j` commute. -/
theorem erratum_secIC_higher_dim_commuting_nonsaturating :
    let U : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, 1, -1]
    let V : Matrix (Fin 3) (Fin 3) ℂ := Matrix.diagonal ![1, -1, 1]
    let ρ : MState (Fin 3) := MState.uniform
    Uᴴ * U = 1 ∧ Vᴴ * V = 1 ∧ U * V = V * U ∧ (gramMat ρ ![U, V]).det = (16 / 27 : ℂ) := by
  intro U V ρ
  have hU : Uᴴ * U = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, Matrix.mul_apply, Fin.sum_univ_three]
  have hV : Vᴴ * V = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [V, Matrix.mul_apply, Fin.sum_univ_three]
  have hcomm : U * V = V * U := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [U, V, Matrix.mul_apply, Fin.sum_univ_three]
  have hρmat : ρ.M.mat = ((1 / 3 : ℂ)) • (1 : Matrix (Fin 3) (Fin 3) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ρ, MState.uniform, HermitianMat.diagonal]
  have htr : ∀ A : Matrix (Fin 3) (Fin 3) ℂ,
      (ρ.M.mat * A).trace = (1 / 3 : ℂ) * (A 0 0 + A 1 1 + A 2 2) := by
    intro A
    rw [hρmat, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul]
    simp [Matrix.trace, Matrix.diag, Fin.sum_univ_three, smul_eq_mul]
  have hG : gramMat ρ ![U, V] =
      !![(1 : ℂ), (1 / 3 : ℂ), (1 / 3 : ℂ);
         (1 / 3 : ℂ), (1 : ℂ), (-1 / 3 : ℂ);
         (1 / 3 : ℂ), (-1 / 3 : ℂ), (1 : ℂ)] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp only [gramMat, extOp, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one,
        Matrix.mul_assoc]
       rw [htr]
       simp [U, V, Matrix.mul_apply, Fin.sum_univ_three]
       try norm_num)
  have hdet : (gramMat ρ ![U, V]).det = (16 / 27 : ℂ) := by
    rw [hG]
    simp [Matrix.det_fin_three]
    norm_num
  exact ⟨hU, hV, hcomm, hdet⟩

/-- **Erratum witness (Supplemental Material Sec. I.C, p. 2/5 — non-commuting saturating in `d = 2, n = 3`)**:
for the maximally mixed invertible qubit state `ρ = I / 2` and `n = 3` unitaries
`U₁ = σ_x`, `U₂ = σ_y`, `U₃ = (σ_x + σ_y) / √2`, we have `[U₁, U₂] ≠ 0` yet `det G(ρ) = 0`,
refuting the converse direction of the Supplemental Material Sec. I.C overgeneralization for `n ≥ 3`. -/
theorem erratum_secIC_n3_noncommuting_saturating :
    let σx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
    let σy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
    let U3 : Matrix (Fin 2) (Fin 2) ℂ := ((Real.sqrt 2 : ℂ)⁻¹) • (σx + σy)
    let ρ : MState (Fin 2) := MState.uniform
    σxᴴ * σx = 1 ∧ σyᴴ * σy = 1 ∧ U3ᴴ * U3 = 1 ∧ σx * σy ≠ σy * σx ∧
      (gramMat ρ ![σx, σy, U3]).det = 0 := by
  intro σx σy U3 ρ
  have hs2 : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    norm_cast; exact Real.sq_sqrt (by positivity)
  have hsqrt_ne : (Real.sqrt 2 : ℂ) ≠ 0 := by positivity
  have h1 : σxᴴ * σx = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σx, Matrix.mul_apply, Fin.sum_univ_two]
  have h2 : σyᴴ * σy = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [σy, Matrix.mul_apply, Fin.sum_univ_two]
  have h3 : U3ᴴ * U3 = 1 := by
    have hinv_sq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
      rw [inv_pow, hs2]; norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U3, σx, σy, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · have hI := Complex.I_sq
      linear_combination 2 * hinv_sq - ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * hI
    · have hI := Complex.I_sq
      linear_combination 2 * hinv_sq - ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 * hI
  have hnc : σx * σy ≠ σy * σx := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [σx, σy, Matrix.mul_apply, Fin.sum_univ_two] at h00
    have him := congrArg Complex.im h00
    norm_num at him
  have hdep : (gramMat ρ ![σx, σy, U3]).det = 0 := by
    let c : Fin 4 → ℂ := ![0, 1, 1, -(Real.sqrt 2 : ℂ)]
    have hc : c ≠ 0 := fun h => (one_ne_zero : (1 : ℂ) ≠ 0) (by simpa [c] using congrFun h 1)
    have hsum : ∑ k : Fin 4, c k • extOp ![σx, σy, U3] k = 0 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [Fin.sum_univ_four, c, extOp, U3, σx, σy] <;>
        field_simp [hsqrt_ne] <;> ring
    exact gramMat_det_eq_zero_of_linear_dep ρ ![σx, σy, U3] hc hsum
  exact ⟨h1, h2, h3, hnc, hdep⟩

end SaturationAndErratum

section StateIndependentQubitUR

/-- **Tight state-independent qubit uncertainty relation (Sec. I.D, Eqs. (S.14)–(S.16))**:
for unit Bloch directions `a, b ∈ ℝ³` and any qubit Bloch vector `r` (`‖r‖ ≤ 1`),
`A = a · σ` and `B = b · σ` satisfy Eq. (S.15) (with equality iff `‖r‖ = 1`) and the tight
state-independent variance bound Eq. (S.16). -/
theorem qubit_state_independent_ur (a b r : Fin 3 → ℝ)
    (ha : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1)
    (hb : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1)
    (hr : r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 ≤ 1) :
    let adotr := a 0 * r 0 + a 1 * r 1 + a 2 * r 2
    let bdotr := b 0 * r 0 + b 1 * r 1 + b 2 * r 2
    let adotb := a 0 * b 0 + a 1 * b 1 + a 2 * b 2
    let crossr := (a 1 * b 2 - a 2 * b 1) * r 0 + (a 2 * b 0 - a 0 * b 2) * r 1 +
      (a 0 * b 1 - a 1 * b 0) * r 2
    let varA := 1 - adotr ^ 2
    let varB := 1 - bdotr ^ 2
    adotr ^ 2 + bdotr ^ 2 - 2 * adotb * adotr * bdotr + crossr ^ 2 ≤ 1 - adotb ^ 2 ∧
    1 + adotb ^ 2 ≤ varA + varB + 2 * |adotb| * Real.sqrt (1 - varA) * Real.sqrt (1 - varB) := by
  intro adotr bdotr adotb crossr varA varB
  have hcross_sq :
      (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 + (a 0 * b 1 - a 1 * b 0) ^ 2 =
      1 - adotb ^ 2 := by
    have h1 : (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
        (a 0 * b 1 - a 1 * b 0) ^ 2 =
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) - adotb ^ 2 := by
      simp only [adotb]; ring
    rw [ha, hb] at h1
    linarith
  have hdet3 :
      (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) * (1 - adotb ^ 2) -
        (adotr ^ 2 + bdotr ^ 2 - 2 * adotb * adotr * bdotr) = crossr ^ 2 := by
    have h1 :
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) *
          (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) -
        adotb ^ 2 * (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2) -
        (b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2) * adotr ^ 2 -
        (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) * bdotr ^ 2 +
        2 * adotb * adotr * bdotr = crossr ^ 2 := by
      simp only [adotr, bdotr, adotb, crossr]; ring
    rw [ha, hb] at h1
    linarith
  have hcs : adotb ^ 2 ≤ 1 := by
    have : 0 ≤ (a 1 * b 2 - a 2 * b 1) ^ 2 + (a 2 * b 0 - a 0 * b 2) ^ 2 +
        (a 0 * b 1 - a 1 * b 0) ^ 2 := by positivity
    linarith
  have hS15 : adotr ^ 2 + bdotr ^ 2 - 2 * adotb * adotr * bdotr + crossr ^ 2 ≤ 1 - adotb ^ 2 := by
    have : 0 ≤ (1 - (r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2)) * (1 - adotb ^ 2) :=
      mul_nonneg (by linarith) (by linarith)
    linarith
  have hS16 :
      1 + adotb ^ 2 ≤ varA + varB + 2 * |adotb| * Real.sqrt (1 - varA) * Real.sqrt (1 - varB) := by
    have hsA : Real.sqrt (1 - varA) = |adotr| := by
      have : 1 - varA = adotr ^ 2 := by simp [varA]
      rw [this, Real.sqrt_sq_eq_abs]
    have hsB : Real.sqrt (1 - varB) = |bdotr| := by
      have : 1 - varB = bdotr ^ 2 := by simp [varB]
      rw [this, Real.sqrt_sq_eq_abs]
    rw [hsA, hsB]
    have habs : adotb * adotr * bdotr ≤ |adotb| * |adotr| * |bdotr| := by
      rw [← abs_mul, ← abs_mul]
      exact le_abs_self _
    have hcr : 0 ≤ crossr ^ 2 := sq_nonneg _
    simp only [varA, varB]
    nlinarith
  exact ⟨hS15, hS16⟩

end StateIndependentQubitUR

section OverlapUncertaintyRelations

variable {d : Type} [Fintype d]

/-- Inner product `⟨φ | ψ⟩ = ∑_x φ_x* ψ_x`. -/
def vecInner (φ ψ : d → ℂ) : ℂ :=
  ∑ x : d, star (φ x) * ψ x

/-- Transition probability `T(φ, ψ) = |⟨φ | ψ⟩|²`. -/
def transProb (φ ψ : d → ℂ) : ℝ :=
  ‖vecInner φ ψ‖ ^ 2

private lemma vecInner_conj (φ ψ : d → ℂ) : vecInner ψ φ = star (vecInner φ ψ) := by
  simp only [vecInner, star_sum, star_mul, star_star]

/-- Positivity of the pure-state Gram matrix `vecGramMat ψ`. -/
theorem vecGramMat_posSemidef {m : ℕ} (ψ : Fin m → d → ℂ) :
    (vecGramMat ψ).PosSemidef := by
  have hHerm : (vecGramMat ψ).IsHermitian := by
    ext j k
    simp only [vecGramMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul,
      star_star]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨hHerm, fun c => ?_⟩
  have hquad : star c ⬝ᵥ (vecGramMat ψ).mulVec c =
      ∑ x : d, star (∑ k : Fin m, c k * ψ k x) * (∑ k : Fin m, c k * ψ k x) := by
    calc
      star c ⬝ᵥ (vecGramMat ψ).mulVec c
        = ∑ j : Fin m, ∑ k : Fin m, ∑ x : d,
            star (c j) * (star (ψ j x) * ψ k x) * c k := by
          simp only [dotProduct, Matrix.mulVec, vecGramMat, Matrix.of_apply, Pi.star_apply,
            Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
            Finset.sum_congr rfl fun x _ => by ring
      _ = ∑ x : d, ∑ j : Fin m, ∑ k : Fin m,
            star (c j * ψ j x) * (c k * ψ k x) := by
          rw [Finset.sum_comm]
          calc
            ∑ k : Fin m, ∑ j : Fin m, ∑ x : d,
                star (c j) * (star (ψ j x) * ψ k x) * c k
              = ∑ k : Fin m, ∑ x : d, ∑ j : Fin m,
                  star (c j * ψ j x) * (c k * ψ k x) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun j _ => by
                  rw [star_mul]; ring
            _ = ∑ x : d, ∑ k : Fin m, ∑ j : Fin m,
                  star (c j * ψ j x) * (c k * ψ k x) := Finset.sum_comm
            _ = ∑ x : d, ∑ j : Fin m, ∑ k : Fin m,
                  star (c j * ψ j x) * (c k * ψ k x) :=
                Finset.sum_congr rfl fun x _ => Finset.sum_comm
      _ = ∑ x : d, star (∑ k : Fin m, c k * ψ k x) * (∑ k : Fin m, c k * ψ k x) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [star_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun j _ => by rw [Finset.mul_sum]
  rw [hquad]
  refine Finset.sum_nonneg fun x _ => ?_
  have hmul : star (∑ k : Fin m, c k * ψ k x) * (∑ k : Fin m, c k * ψ k x) =
      ((‖∑ k : Fin m, c k * ψ k x‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  rw [hmul]
  exact Complex.le_def.mpr ⟨by rw [Complex.zero_re, Complex.ofReal_re]; exact sq_nonneg _,
    by rw [Complex.zero_im, Complex.ofReal_im]⟩

/-- **Tight 3-state Overlap Uncertainty Relation (Eq. (6), Eq. (S.29))**:
for any three unit vectors `ψ₁, ψ₂, ψ₃`,
`T₁₂ + T₁₃ + T₂₃ - 2 √(T₁₂ T₁₃ T₂₃) ≤ 1`. -/
theorem overlap_uncertainty_relation_3 (ψ₁ ψ₂ ψ₃ : d → ℂ)
    (h1 : vecInner ψ₁ ψ₁ = 1) (h2 : vecInner ψ₂ ψ₂ = 1) (h3 : vecInner ψ₃ ψ₃ = 1) :
    transProb ψ₁ ψ₂ + transProb ψ₁ ψ₃ + transProb ψ₂ ψ₃ -
      2 * Real.sqrt (transProb ψ₁ ψ₂ * transProb ψ₁ ψ₃ * transProb ψ₂ ψ₃) ≤ 1 := by
  have hdet_nn : 0 ≤ (vecGramMat ![ψ₁, ψ₂, ψ₃]).det :=
    (vecGramMat_posSemidef ![ψ₁, ψ₂, ψ₃]).det_nonneg
  set z12 : ℂ := vecInner ψ₁ ψ₂
  set z13 : ℂ := vecInner ψ₁ ψ₃
  set z23 : ℂ := vecInner ψ₂ ψ₃
  have hG3 : vecGramMat ![ψ₁, ψ₂, ψ₃] =
      !![1, z12, z13; star z12, 1, z23; star z13, star z23, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [vecGramMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact h1
    · rfl
    · rfl
    · exact vecInner_conj ψ₁ ψ₂
    · exact h2
    · rfl
    · exact vecInner_conj ψ₁ ψ₃
    · exact vecInner_conj ψ₂ ψ₃
    · exact h3
  have hdet_eq : (vecGramMat ![ψ₁, ψ₂, ψ₃]).det =
      1 - z12 * star z12 - z13 * star z13 - z23 * star z23 +
        (z12 * z23 * star z13 + star (z12 * z23 * star z13)) := by
    rw [hG3]
    simp [Matrix.det_fin_three, star_mul]
    ring
  rw [hdet_eq] at hdet_nn
  have hre : 0 ≤ (1 - z12 * star z12 - z13 * star z13 - z23 * star z23 +
      (z12 * z23 * star z13 + star (z12 * z23 * star z13))).re := by
    simpa using (Complex.le_def.mp hdet_nn).1
  have hns : ∀ z : ℂ, (z * star z).re = ‖z‖ ^ 2 := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    norm_cast
  have hB : (z12 * z23 * star z13 + star (z12 * z23 * star z13)).re =
      2 * (z12 * z23 * star z13).re := by
    simp; ring
  have hre_le : (z12 * z23 * star z13).re ≤ ‖z12‖ * ‖z23‖ * ‖z13‖ := by
    calc
      (z12 * z23 * star z13).re ≤ ‖z12 * z23 * star z13‖ := Complex.re_le_norm _
      _ = ‖z12‖ * ‖z23‖ * ‖z13‖ := by simp
  have hsqrt : Real.sqrt (transProb ψ₁ ψ₂ * transProb ψ₁ ψ₃ * transProb ψ₂ ψ₃) =
      ‖z12‖ * ‖z23‖ * ‖z13‖ := by
    have hprod : transProb ψ₁ ψ₂ * transProb ψ₁ ψ₃ * transProb ψ₂ ψ₃ =
        (‖z12‖ * ‖z23‖ * ‖z13‖) ^ 2 := by
      simp only [transProb, z12, z13, z23]; ring
    rw [hprod, Real.sqrt_sq (by positivity)]
  rw [hsqrt]
  simp only [Complex.add_re, Complex.sub_re, Complex.one_re, hns, hB] at hre
  change ‖z12‖ ^ 2 + ‖z13‖ ^ 2 + ‖z23‖ ^ 2 - 2 * (‖z12‖ * ‖z23‖ * ‖z13‖) ≤ 1
  linarith

/-- **Geodesic saturation of the 3-state OUR (Sec. II.A, Eqs. (S.30)–(S.32))**:
for angles `θ₁₂, θ₁₃, θ₂₃ ∈ [0, π/2]`,
`cos² θ₁₂ + cos² θ₁₃ + cos² θ₂₃ - 2 cos θ₁₂ cos θ₁₃ cos θ₂₃ = 1`
if and only if one angle is the sum of the other two (`θ₂₃ = θ₁₂ + θ₁₃ ∨ θ₁₂ = θ₁₃ + θ₂₃ ∨ θ₁₃ = θ₁₂ + θ₂₃`). -/
theorem overlap_ur_3_geodesic_saturation {θ₁₂ θ₁₃ θ₂₃ : ℝ}
    (h12 : θ₁₂ ∈ Set.Icc 0 (Real.pi / 2))
    (h13 : θ₁₃ ∈ Set.Icc 0 (Real.pi / 2))
    (h23 : θ₂₃ ∈ Set.Icc 0 (Real.pi / 2)) :
    Real.cos θ₁₂ ^ 2 + Real.cos θ₁₃ ^ 2 + Real.cos θ₂₃ ^ 2 -
        2 * Real.cos θ₁₂ * Real.cos θ₁₃ * Real.cos θ₂₃ = 1 ↔
      θ₂₃ = θ₁₂ + θ₁₃ ∨ θ₁₂ = θ₁₃ + θ₂₃ ∨ θ₁₃ = θ₁₂ + θ₂₃ := by
  have hfact :
      Real.cos θ₁₂ ^ 2 + Real.cos θ₁₃ ^ 2 + Real.cos θ₂₃ ^ 2 -
        2 * Real.cos θ₁₂ * Real.cos θ₁₃ * Real.cos θ₂₃ - 1 =
      (Real.cos θ₂₃ - Real.cos (θ₁₂ + θ₁₃)) * (Real.cos θ₂₃ - Real.cos (θ₁₂ - θ₁₃)) := by
    rw [Real.cos_add, Real.cos_sub]
    have s12 := Real.sin_sq_add_cos_sq θ₁₂
    have s13 := Real.sin_sq_add_cos_sq θ₁₃
    nlinarith
  have hcos_eq : ∀ {a b : ℝ}, a ∈ Set.Icc 0 Real.pi → b ∈ Set.Icc 0 Real.pi →
      (Real.cos a = Real.cos b ↔ a = b) := fun ha hb =>
    ⟨fun h => Real.injOn_cos ha hb h, fun h => by rw [h]⟩
  have h23_pi : θ₂₃ ∈ Set.Icc 0 Real.pi := ⟨h23.1, by linarith [h23.2, Real.pi_pos]⟩
  have hadd_pi : θ₁₂ + θ₁₃ ∈ Set.Icc 0 Real.pi :=
    ⟨by linarith [h12.1, h13.1], by linarith [h12.2, h13.2]⟩
  have habs_pi : |θ₁₂ - θ₁₃| ∈ Set.Icc 0 Real.pi :=
    ⟨abs_nonneg _, abs_le.mpr ⟨by linarith [h12.1, h13.2, Real.pi_pos],
      by linarith [h12.2, h13.1, Real.pi_pos]⟩⟩
  calc
    Real.cos θ₁₂ ^ 2 + Real.cos θ₁₃ ^ 2 + Real.cos θ₂₃ ^ 2 -
        2 * Real.cos θ₁₂ * Real.cos θ₁₃ * Real.cos θ₂₃ = 1
      ↔ (Real.cos θ₂₃ - Real.cos (θ₁₂ + θ₁₃)) * (Real.cos θ₂₃ - Real.cos (θ₁₂ - θ₁₃)) = 0 := by
          rw [← sub_eq_zero, hfact]
    _ ↔ Real.cos θ₂₃ = Real.cos (θ₁₂ + θ₁₃) ∨ Real.cos θ₂₃ = Real.cos |θ₁₂ - θ₁₃| := by
          rw [mul_eq_zero, sub_eq_zero, sub_eq_zero, Real.cos_abs]
    _ ↔ θ₂₃ = θ₁₂ + θ₁₃ ∨ θ₂₃ = |θ₁₂ - θ₁₃| := by
          rw [hcos_eq h23_pi hadd_pi, hcos_eq h23_pi habs_pi]
    _ ↔ θ₂₃ = θ₁₂ + θ₁₃ ∨ θ₁₂ = θ₁₃ + θ₂₃ ∨ θ₁₃ = θ₁₂ + θ₂₃ := by
          constructor
          · rintro (h | h)
            · exact Or.inl h
            · rcases le_total θ₁₃ θ₁₂ with hle | hle
              · rw [abs_of_nonneg (by linarith)] at h; exact Or.inr (Or.inl (by linarith))
              · rw [abs_of_nonpos (by linarith)] at h; exact Or.inr (Or.inr (by linarith))
          · rintro (h | h | h)
            · exact Or.inl h
            · exact Or.inr (by rw [h, add_sub_cancel_left, abs_of_nonneg h23.1])
            · exact Or.inr (by rw [h, sub_add_cancel_left, abs_neg, abs_of_nonneg h23.1])

/-- **Strict dominance of the 3-state OUR over the trace-distance triangle inequality
(Sec. II.A, Eq. (S.33))**: the triple `(T₁₂, T₁₃, T₂₃) = (0, 3/4, 3/4)` (angles `(π/2, π/6, π/6)`)
satisfies `√(1 - T₁₂) ≤ √(1 - T₁₃) + √(1 - T₂₃)` (`1 ≤ 1/2 + 1/2`) yet strictly violates the
3-state OUR (`0 + 3/4 + 3/4 - 0 = 3/2 > 1`). -/
theorem overlap_ur_strictly_stronger_than_trace_distance :
    let T12 : ℝ := 0
    let T13 : ℝ := 3 / 4
    let T23 : ℝ := 3 / 4
    Real.sqrt (1 - T12) ≤ Real.sqrt (1 - T13) + Real.sqrt (1 - T23) ∧
      1 < T12 + T13 + T23 - 2 * Real.sqrt (T12 * T13 * T23) := by
  intro T12 T13 T23
  refine ⟨?_, ?_⟩
  · have hq : Real.sqrt (1 - 3 / 4 : ℝ) = 1 / 2 := by
      have : (1 - 3 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
      rw [this, Real.sqrt_sq (by norm_num)]
    simp only [T12, T13, T23, sub_zero, Real.sqrt_one, hq]
    norm_num
  · simp only [T12, T13, T23, zero_mul, Real.sqrt_zero]
    norm_num

/-- **4-state Bargmann and Overlap Uncertainty Relations (Eqs. (S.22) and (S.37))**:
for any four unit vectors `ψ₁, ψ₂, ψ₃, ψ₄`, `det G(ψ₁, ψ₂, ψ₃, ψ₄) ≥ 0` expands to the
4-state Bargmann inequality Eq. (S.22) and implies the 4-state overlap uncertainty relation
Eq. (S.37). -/
theorem overlap_uncertainty_relation_4 (ψ₁ ψ₂ ψ₃ ψ₄ : d → ℂ)
    (h1 : vecInner ψ₁ ψ₁ = 1) (h2 : vecInner ψ₂ ψ₂ = 1)
    (h3 : vecInner ψ₃ ψ₃ = 1) (h4 : vecInner ψ₄ ψ₄ = 1) :
    let T12 := transProb ψ₁ ψ₂
    let T13 := transProb ψ₁ ψ₃
    let T14 := transProb ψ₁ ψ₄
    let T23 := transProb ψ₂ ψ₃
    let T24 := transProb ψ₂ ψ₄
    let T34 := transProb ψ₃ ψ₄
    1 ≤ (1 - T12) * (1 - T34) / 2 + (1 - T13) * (1 - T24) / 2 + (1 - T14) * (1 - T23) / 2 +
      Real.sqrt (T12 * T23 * T13) + Real.sqrt (T12 * T24 * T14) +
      Real.sqrt (T13 * T34 * T14) + Real.sqrt (T23 * T34 * T24) +
      Real.sqrt (T12 * T23 * T34 * T14) + Real.sqrt (T12 * T13 * T24 * T34) +
      Real.sqrt (T13 * T14 * T23 * T24) := by
  intro T12 T13 T14 T23 T24 T34
  have hdet_nn : 0 ≤ (vecGramMat ![ψ₁, ψ₂, ψ₃, ψ₄]).det :=
    (vecGramMat_posSemidef ![ψ₁, ψ₂, ψ₃, ψ₄]).det_nonneg
  set z12 : ℂ := vecInner ψ₁ ψ₂
  set z13 : ℂ := vecInner ψ₁ ψ₃
  set z14 : ℂ := vecInner ψ₁ ψ₄
  set z23 : ℂ := vecInner ψ₂ ψ₃
  set z24 : ℂ := vecInner ψ₂ ψ₄
  set z34 : ℂ := vecInner ψ₃ ψ₄
  have hG4 : vecGramMat ![ψ₁, ψ₂, ψ₃, ψ₄] =
      !![1, z12, z13, z14;
         star z12, 1, z23, z24;
         star z13, star z23, 1, z34;
         star z14, star z24, star z34, 1] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [vecGramMat, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one]
    · exact h1
    · rfl
    · rfl
    · rfl
    · exact vecInner_conj ψ₁ ψ₂
    · exact h2
    · rfl
    · rfl
    · exact vecInner_conj ψ₁ ψ₃
    · exact vecInner_conj ψ₂ ψ₃
    · exact h3
    · rfl
    · exact vecInner_conj ψ₁ ψ₄
    · exact vecInner_conj ψ₂ ψ₄
    · exact vecInner_conj ψ₃ ψ₄
    · exact h4
  have hdet4 : (vecGramMat ![ψ₁, ψ₂, ψ₃, ψ₄]).det =
      ((1 - z12 * star z12) * (1 - z34 * star z34) +
       (1 - z13 * star z13) * (1 - z24 * star z24) +
       (1 - z14 * star z14) * (1 - z23 * star z23) - 2) +
      (z12 * z23 * star z13 + star (z12 * z23 * star z13)) +
      (z12 * z24 * star z14 + star (z12 * z24 * star z14)) +
      (z13 * z34 * star z14 + star (z13 * z34 * star z14)) +
      (z23 * z34 * star z24 + star (z23 * z34 * star z24)) -
      (z12 * z23 * z34 * star z14 + star (z12 * z23 * z34 * star z14)) -
      (z12 * z24 * star z34 * star z13 + star (z12 * z24 * star z34 * star z13)) -
      (z13 * star z23 * z24 * star z14 + star (z13 * star z23 * z24 * star z14)) := by
    rw [hG4, Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
      Matrix.det_fin_three, Matrix.submatrix_apply, Matrix.of_apply,
      Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.cons_val_fin_one]
    simp only [Fin.succAbove, Fin.lt_def, star_mul, star_star]
    norm_num
    ring
  rw [hdet4] at hdet_nn
  have hre : 0 ≤ (((1 - z12 * star z12) * (1 - z34 * star z34) +
       (1 - z13 * star z13) * (1 - z24 * star z24) +
       (1 - z14 * star z14) * (1 - z23 * star z23) - 2) +
      (z12 * z23 * star z13 + star (z12 * z23 * star z13)) +
      (z12 * z24 * star z14 + star (z12 * z24 * star z14)) +
      (z13 * z34 * star z14 + star (z13 * z34 * star z14)) +
      (z23 * z34 * star z24 + star (z23 * z34 * star z24)) -
      (z12 * z23 * z34 * star z14 + star (z12 * z23 * z34 * star z14)) -
      (z12 * z24 * star z34 * star z13 + star (z12 * z24 * star z34 * star z13)) -
      (z13 * star z23 * z24 * star z14 + star (z13 * star z23 * z24 * star z14))).re := by
    simpa using (Complex.le_def.mp hdet_nn).1
  have hns : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z => by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre_pair : ∀ w : ℂ, (w + star w).re = 2 * w.re := fun w => by
    simp; ring
  have hprod_re : ∀ a b : ℝ, ((1 - (a : ℂ)) * (1 - (b : ℂ))).re = (1 - a) * (1 - b) :=
    fun a b => by simp
  simp only [hns, Complex.add_re, Complex.sub_re, hprod_re, hre_pair] at hre
  have h2re : (2 : ℂ).re = 2 := rfl
  rw [h2re] at hre
  have h3a : (z12 * z23 * star z13).re ≤ Real.sqrt (T12 * T23 * T13) := by
    have hs : Real.sqrt (T12 * T23 * T13) = ‖z12‖ * ‖z23‖ * ‖z13‖ := by
      have : T12 * T23 * T13 = (‖z12‖ * ‖z23‖ * ‖z13‖) ^ 2 := by
        simp only [T12, T23, T13, transProb, z12, z23, z13]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hs]; calc (z12 * z23 * star z13).re ≤ ‖z12 * z23 * star z13‖ := Complex.re_le_norm _
      _ = ‖z12‖ * ‖z23‖ * ‖z13‖ := by simp
  have h3b : (z12 * z24 * star z14).re ≤ Real.sqrt (T12 * T24 * T14) := by
    have hs : Real.sqrt (T12 * T24 * T14) = ‖z12‖ * ‖z24‖ * ‖z14‖ := by
      have : T12 * T24 * T14 = (‖z12‖ * ‖z24‖ * ‖z14‖) ^ 2 := by
        simp only [T12, T24, T14, transProb, z12, z24, z14]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hs]; calc (z12 * z24 * star z14).re ≤ ‖z12 * z24 * star z14‖ := Complex.re_le_norm _
      _ = ‖z12‖ * ‖z24‖ * ‖z14‖ := by simp
  have h3c : (z13 * z34 * star z14).re ≤ Real.sqrt (T13 * T34 * T14) := by
    have hs : Real.sqrt (T13 * T34 * T14) = ‖z13‖ * ‖z34‖ * ‖z14‖ := by
      have : T13 * T34 * T14 = (‖z13‖ * ‖z34‖ * ‖z14‖) ^ 2 := by
        simp only [T13, T34, T14, transProb, z13, z34, z14]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hs]; calc (z13 * z34 * star z14).re ≤ ‖z13 * z34 * star z14‖ := Complex.re_le_norm _
      _ = ‖z13‖ * ‖z34‖ * ‖z14‖ := by simp
  have h3d : (z23 * z34 * star z24).re ≤ Real.sqrt (T23 * T34 * T24) := by
    have hs : Real.sqrt (T23 * T34 * T24) = ‖z23‖ * ‖z34‖ * ‖z24‖ := by
      have : T23 * T34 * T24 = (‖z23‖ * ‖z34‖ * ‖z24‖) ^ 2 := by
        simp only [T23, T34, T24, transProb, z23, z34, z24]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hs]; calc (z23 * z34 * star z24).re ≤ ‖z23 * z34 * star z24‖ := Complex.re_le_norm _
      _ = ‖z23‖ * ‖z34‖ * ‖z24‖ := by simp
  have h4a : -(z12 * z23 * z34 * star z14).re ≤ Real.sqrt (T12 * T23 * T34 * T14) := by
    have hs : Real.sqrt (T12 * T23 * T34 * T14) = ‖z12‖ * ‖z23‖ * ‖z34‖ * ‖z14‖ := by
      have : T12 * T23 * T34 * T14 = (‖z12‖ * ‖z23‖ * ‖z34‖ * ‖z14‖) ^ 2 := by
        simp only [T12, T23, T34, T14, transProb, z12, z23, z34, z14]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hs]
    calc -(z12 * z23 * z34 * star z14).re ≤ |(z12 * z23 * z34 * star z14).re| := neg_le_abs _
      _ ≤ ‖z12 * z23 * z34 * star z14‖ := Complex.abs_re_le_norm _
      _ = ‖z12‖ * ‖z23‖ * ‖z34‖ * ‖z14‖ := by simp
  have h4b : -(z12 * z24 * star z34 * star z13).re ≤ Real.sqrt (T12 * T13 * T24 * T34) := by
    have hs : Real.sqrt (T12 * T13 * T24 * T34) = ‖z12‖ * ‖z24‖ * ‖z34‖ * ‖z13‖ := by
      have : T12 * T13 * T24 * T34 = (‖z12‖ * ‖z24‖ * ‖z34‖ * ‖z13‖) ^ 2 := by
        simp only [T12, T13, T24, T34, transProb, z12, z13, z24, z34]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hs]
    calc -(z12 * z24 * star z34 * star z13).re ≤ |(z12 * z24 * star z34 * star z13).re| := neg_le_abs _
      _ ≤ ‖z12 * z24 * star z34 * star z13‖ := Complex.abs_re_le_norm _
      _ = ‖z12‖ * ‖z24‖ * ‖z34‖ * ‖z13‖ := by simp
  have h4c : -(z13 * star z23 * z24 * star z14).re ≤ Real.sqrt (T13 * T14 * T23 * T24) := by
    have hs : Real.sqrt (T13 * T14 * T23 * T24) = ‖z13‖ * ‖z23‖ * ‖z24‖ * ‖z14‖ := by
      have : T13 * T14 * T23 * T24 = (‖z13‖ * ‖z23‖ * ‖z24‖ * ‖z14‖) ^ 2 := by
        simp only [T13, T14, T23, T24, transProb, z13, z14, z23, z24]; ring
      rw [this, Real.sqrt_sq (by positivity)]
    rw [hs]
    calc -(z13 * star z23 * z24 * star z14).re ≤ |(z13 * star z23 * z24 * star z14).re| := neg_le_abs _
      _ ≤ ‖z13 * star z23 * z24 * star z14‖ := Complex.abs_re_le_norm _
      _ = ‖z13‖ * ‖z23‖ * ‖z24‖ * ‖z14‖ := by simp
  have hT12 : T12 = ‖z12‖ ^ 2 := rfl
  have hT13 : T13 = ‖z13‖ ^ 2 := rfl
  have hT14 : T14 = ‖z14‖ ^ 2 := rfl
  have hT23 : T23 = ‖z23‖ ^ 2 := rfl
  have hT24 : T24 = ‖z24‖ ^ 2 := rfl
  have hT34 : T34 = ‖z34‖ ^ 2 := rfl
  rw [← hT12, ← hT13, ← hT14, ← hT23, ← hT24, ← hT34] at hre
  linarith

end OverlapUncertaintyRelations

section OTOCBounds

variable {d : Type} [Fintype d] [DecidableEq d]

/-- **Cosine bound for unitary expectation overlap (Eq. (10))**:
`|⟨U† V⟩| ≤ |⟨U⟩||⟨V⟩| + √(1 - |⟨U⟩|²) √(1 - |⟨V⟩|²) = cos(arccos|⟨U⟩| - arccos|⟨V⟩|)`. -/
theorem unitary_overlap_cos_bound (ρ : MState d) {U V : Matrix d d ℂ}
    (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ‖expVal ρ (Uᴴ * V)‖ ≤
      ‖expVal ρ U‖ * ‖expVal ρ V‖ +
        Real.sqrt (1 - ‖expVal ρ U‖ ^ 2) * Real.sqrt (1 - ‖expVal ρ V‖ ^ 2) ∧
    ‖expVal ρ U‖ * ‖expVal ρ V‖ +
        Real.sqrt (1 - ‖expVal ρ U‖ ^ 2) * Real.sqrt (1 - ‖expVal ρ V‖ ^ 2) =
      Real.cos (Real.arccos ‖expVal ρ U‖ - Real.arccos ‖expVal ρ V‖) := by
  have hUle := norm_expVal_le_one ρ hU
  have hVle := norm_expVal_le_one ρ hV
  have hUnn : 0 ≤ ‖expVal ρ U‖ := norm_nonneg _
  have hVnn : 0 ≤ ‖expVal ρ V‖ := norm_nonneg _
  have h2 := (unitaryUR_two ρ hU hV).1
  have hrev : ‖expVal ρ (Uᴴ * V)‖ - ‖expVal ρ U‖ * ‖expVal ρ V‖ ≤
      ‖expVal ρ (Uᴴ * V) - expVal ρ Uᴴ * expVal ρ V‖ := by
    have htr := norm_sub_norm_le (expVal ρ (Uᴴ * V)) (expVal ρ Uᴴ * expVal ρ V)
    have hmul : ‖expVal ρ Uᴴ * expVal ρ V‖ = ‖expVal ρ U‖ * ‖expVal ρ V‖ := by
      rw [expVal_conjTranspose, norm_mul, norm_star]
    linarith
  have h1 : ‖expVal ρ (Uᴴ * V)‖ ≤
      ‖expVal ρ U‖ * ‖expVal ρ V‖ +
        Real.sqrt (1 - ‖expVal ρ U‖ ^ 2) * Real.sqrt (1 - ‖expVal ρ V‖ ^ 2) := by
    by_cases hle : ‖expVal ρ (Uᴴ * V)‖ ≤ ‖expVal ρ U‖ * ‖expVal ρ V‖
    · linarith [mul_nonneg (Real.sqrt_nonneg (1 - ‖expVal ρ U‖ ^ 2))
        (Real.sqrt_nonneg (1 - ‖expVal ρ V‖ ^ 2))]
    · push Not at hle
      have hsq : (‖expVal ρ (Uᴴ * V)‖ - ‖expVal ρ U‖ * ‖expVal ρ V‖) ^ 2 ≤
          (Real.sqrt (1 - ‖expVal ρ U‖ ^ 2) * Real.sqrt (1 - ‖expVal ρ V‖ ^ 2)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by nlinarith), Real.sq_sqrt (by nlinarith)]
        have hsq1 : (‖expVal ρ (Uᴴ * V)‖ - ‖expVal ρ U‖ * ‖expVal ρ V‖) ^ 2 ≤
            ‖expVal ρ (Uᴴ * V) - expVal ρ Uᴴ * expVal ρ V‖ ^ 2 :=
          pow_le_pow_left₀ (by linarith) hrev 2
        simpa [unitaryVar, expVal] using hsq1.trans h2
      have hlin : ‖expVal ρ (Uᴴ * V)‖ - ‖expVal ρ U‖ * ‖expVal ρ V‖ ≤
          Real.sqrt (1 - ‖expVal ρ U‖ ^ 2) * Real.sqrt (1 - ‖expVal ρ V‖ ^ 2) := by
        nlinarith [mul_nonneg (Real.sqrt_nonneg (1 - ‖expVal ρ U‖ ^ 2))
          (Real.sqrt_nonneg (1 - ‖expVal ρ V‖ ^ 2))]
      linarith
  have hcos : ‖expVal ρ U‖ * ‖expVal ρ V‖ +
      Real.sqrt (1 - ‖expVal ρ U‖ ^ 2) * Real.sqrt (1 - ‖expVal ρ V‖ ^ 2) =
      Real.cos (Real.arccos ‖expVal ρ U‖ - Real.arccos ‖expVal ρ V‖) := by
    rw [Real.cos_sub, Real.cos_arccos (by linarith) hUle, Real.cos_arccos (by linarith) hVle,
      Real.sin_arccos, Real.sin_arccos]
  exact ⟨h1, hcos⟩

/-- **OTOC upper bound and commutator lower bound (Eqs. (11)–(12))**:
for any density matrix `ρ` and any two unitaries `V, W`, letting `F = ⟨W† V† W V⟩`:
1. `|F| ≤ cos(arccos|⟨V W⟩| - arccos|⟨W V⟩|)` (Eq. (11)),
2. `⟨[V, W]† [V, W]⟩.re = 2 (1 - Re F) ≥ 4 sin²((arccos|⟨V W⟩| - arccos|⟨W V⟩|) / 2)` (Eq. (12)). -/
theorem otoc_upper_bound_and_commutator_lower_bound (ρ : MState d) {V W : Matrix d d ℂ}
    (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    let F := expVal ρ (Wᴴ * Vᴴ * W * V)
    let θVW := Real.arccos ‖expVal ρ (V * W)‖
    let θWV := Real.arccos ‖expVal ρ (W * V)‖
    ‖F‖ ≤ Real.cos (θVW - θWV) ∧
    (expVal ρ ((V * W - W * V)ᴴ * (V * W - W * V))).re = 2 * (1 - F.re) ∧
    4 * Real.sin ((θVW - θWV) / 2) ^ 2 ≤
      (expVal ρ ((V * W - W * V)ᴴ * (V * W - W * V))).re := by
  intro F θVW θWV
  have hWV : (W * V)ᴴ * (W * V) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Wᴴ W V, hW,
      Matrix.one_mul, hV]
  have hVW : (V * W)ᴴ * (V * W) = 1 := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Vᴴ V W, hV,
      Matrix.one_mul, hW]
  have h10 := unitary_overlap_cos_bound ρ hVW hWV
  have hF_eq : expVal ρ ((V * W)ᴴ * (W * V)) = F := by
    simp only [F, expVal, Matrix.conjTranspose_mul, Matrix.mul_assoc]
  have hEq11 : ‖F‖ ≤ Real.cos (θVW - θWV) := by
    rw [← hF_eq]
    exact h10.1.trans_eq h10.2
  have htr1 : (ρ.M.mat).trace = 1 := state_trace_one ρ
  have hcomm_eq : (expVal ρ ((V * W - W * V)ᴴ * (V * W - W * V))).re = 2 * (1 - F.re) := by
    have hexp : (V * W - W * V)ᴴ * (V * W - W * V) =
        ((2 : ℂ) • (1 : Matrix d d ℂ)) - Wᴴ * Vᴴ * W * V - Vᴴ * Wᴴ * V * W := by
      rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        hVW, hWV, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
      rw [show (2 : ℂ) • (1 : Matrix d d ℂ) = (1 : Matrix d d ℂ) + 1 by
        rw [two_smul]]
      abel
    have hFconj : expVal ρ (Vᴴ * Wᴴ * V * W) = star F := by
      have h := expVal_conjTranspose ρ (Wᴴ * Vᴴ * W * V)
      simpa [F, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc] using h
    rw [hexp]
    simp only [expVal, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
      htr1, smul_eq_mul, mul_one]
    change ((2 : ℂ) - F - expVal ρ (Vᴴ * Wᴴ * V * W)).re = 2 * (1 - F.re)
    rw [hFconj]
    simp; ring
  have hEq12 : 4 * Real.sin ((θVW - θWV) / 2) ^ 2 ≤
      (expVal ρ ((V * W - W * V)ᴴ * (V * W - W * V))).re := by
    rw [hcomm_eq]
    have hcos_half : Real.cos (θVW - θWV) = 1 - 2 * Real.sin ((θVW - θWV) / 2) ^ 2 := by
      have h2 := Real.cos_two_mul' ((θVW - θWV) / 2)
      have hsq := Real.sin_sq_add_cos_sq ((θVW - θWV) / 2)
      have harg : 2 * ((θVW - θWV) / 2) = θVW - θWV := by ring
      rw [harg] at h2
      linarith
    have hreF : F.re ≤ ‖F‖ := Complex.re_le_norm F
    linarith
  exact ⟨hEq11, hcomm_eq, hEq12⟩

end OTOCBounds

end QatlibQuantumInformation.Papers.UnitaryUR18
