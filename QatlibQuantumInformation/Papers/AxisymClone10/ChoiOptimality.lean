module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry

/-!
# Global CPTP Optimality via Choi–Jamiołkowski Block Diagonalization (Section V)

Formalization of Section V (Eqs. (19)–(25)) of K. Bartkiewicz and A. Miranowicz,
"Optimal cloning of qubits given by an arbitrary axisymmetric distribution on the Bloch sphere",
*Phys. Rev. A* **82**, 042330 (2010), arXiv:1007.0780v3.

We define the symmetric phase-independent `8 × 8` Choi matrix `χ` (Eq. (21)), the averaged
fidelity operator `R(a₁, a₂)` (Eq. (19)), and the orthogonal basis-change matrix `U` mapping
both `χ` and `R` into `2 ⊕ 2 ⊕ 1 ⊕ 1 ⊕ 1 ⊕ 1` block-diagonal form (Eq. (22)). We prove:
1. Exact block diagonalization of `χ` and `R`, and the block trace identity Eq. (23) `F = Tr(χ R)`.
2. Exact 4-point phase-averaging derivation of `R(cos θ, P₂(cos θ))` from `(1/2) ρᵀ ⊗ (ρ ⊗ I + I ⊗ ρ)`.
3. Global CPTP optimality over all symmetric phase-independent Choi matrices: for every valid
   Bloch moment pair `(a₁, a₂)` (`a₁ ∈ [-1, 1]`, `(3 a₁² - 1)/2 ≤ a₂ ≤ 1`) and every valid CPTP
   `χ`, there exist angles `(α_+, α_-)` such that `Tr(χ R) ≤ avgFidelity a₁ a₂ α_+ α_-`, attained
   with equality by the extremal rank-one-block Choi matrix Eq. (25).
4. Confirmed erratum witness in printed Eq. (25) (arXiv:1007.0780v3, line 752), where entry `(6, 5)`
   (1-indexed `(7, 6)`) is misprinted as `sin² α_+ / 2` instead of `sin² α_- / 2`, breaking
   Hermiticity whenever `sin² α_+ ≠ sin² α_-`.
-/

@[expose] public section

namespace QatlibQuantumInformation.Papers.AxisymClone10

open scoped Matrix BigOperators

/-! ### Phase-Independent Symmetric Choi Matrix (Eq. (21)) and Block Basis (Eq. (22)) -/

/-- Parameters of a symmetric phase-independent `1 → 2` qubit Choi matrix (Eq. (21) of
arXiv:1007.0780v3) in the computational basis `{|000⟩, |001⟩, ..., |111⟩}`. -/
structure AxisymChoiParams where
  /-- Diagonal entry `(0, 0)` corresponding to `|000⟩⟨000|`. -/
  η₁ : ℝ
  /-- Diagonal entries `(1, 1)` and `(2, 2)` corresponding to `|001⟩⟨001|, |010⟩⟨010|`. -/
  η₂ : ℝ
  /-- Off-diagonal clone-exchange entries `(1, 2)` and `(2, 1)`. -/
  η₃ : ℝ
  /-- Diagonal entry `(3, 3)` corresponding to `|011⟩⟨011|`. -/
  η₄ : ℝ
  /-- Diagonal entry `(7, 7)` corresponding to `|111⟩⟨111|`. -/
  ξ₁ : ℝ
  /-- Diagonal entries `(5, 5)` and `(6, 6)` corresponding to `|101⟩⟨101|, |110⟩⟨110|`. -/
  ξ₂ : ℝ
  /-- Off-diagonal clone-exchange entries `(5, 6)` and `(6, 5)`. -/
  ξ₃ : ℝ
  /-- Diagonal entry `(4, 4)` corresponding to `|100⟩⟨100|`. -/
  ξ₄ : ℝ
  /-- Cross entries `(0, 5), (0, 6), (5, 0), (6, 0)`. -/
  ζ₁ : ℝ
  /-- Cross entries `(1, 7), (2, 7), (7, 1), (7, 2)`. -/
  ζ₂ : ℝ

/-- Complete positivity (Sylvester block-PSD criterion) and trace preservation
(`Tr_out χ = I₂`) for a symmetric phase-independent Choi matrix Eq. (21). -/
structure IsAxisymCPTP (p : AxisymChoiParams) : Prop where
  /-- Trace-preserving condition for input `|0⟩`: `η₁ + 2 η₂ + η₄ = 1`. -/
  tp_zero : p.η₁ + 2 * p.η₂ + p.η₄ = 1
  /-- Trace-preserving condition for input `|1⟩`: `ξ₁ + 2 ξ₂ + ξ₄ = 1`. -/
  tp_one : p.ξ₁ + 2 * p.ξ₂ + p.ξ₄ = 1
  /-- Nonnegativity of `η₁ = ⟨000|χ|000⟩`. -/
  η₁_nonneg : 0 ≤ p.η₁
  /-- Nonnegativity of `ξ₁ = ⟨111|χ|111⟩`. -/
  ξ₁_nonneg : 0 ≤ p.ξ₁
  /-- Nonnegativity of `η₄ = ⟨011|χ|011⟩`. -/
  η₄_nonneg : 0 ≤ p.η₄
  /-- Nonnegativity of `ξ₄ = ⟨100|χ|100⟩`. -/
  ξ₄_nonneg : 0 ≤ p.ξ₄
  /-- Nonnegativity of the `|0⟩|Ψ_+⟩` diagonal entry `η₂ + η₃`. -/
  η_sym_nonneg : 0 ≤ p.η₂ + p.η₃
  /-- Nonnegativity of the `|0⟩|Ψ_-⟩` diagonal entry `η₂ - η₃`. -/
  η_antisym_nonneg : 0 ≤ p.η₂ - p.η₃
  /-- Nonnegativity of the `|1⟩|Ψ_+⟩` diagonal entry `ξ₂ + ξ₃`. -/
  ξ_sym_nonneg : 0 ≤ p.ξ₂ + p.ξ₃
  /-- Nonnegativity of the `|1⟩|Ψ_-⟩` diagonal entry `ξ₂ - ξ₃`. -/
  ξ_antisym_nonneg : 0 ≤ p.ξ₂ - p.ξ₃
  /-- Determinant nonnegativity of the `2 × 2` block `χ₁`: `(√2 ζ₁)² ≤ η₁ (ξ₂ + ξ₃)`. -/
  det_block1 : 2 * p.ζ₁ ^ 2 ≤ p.η₁ * (p.ξ₂ + p.ξ₃)
  /-- Determinant nonnegativity of the `2 × 2` block `χ₂`: `(√2 ζ₂)² ≤ ξ₁ (η₂ + η₃)`. -/
  det_block2 : 2 * p.ζ₂ ^ 2 ≤ p.ξ₁ * (p.η₂ + p.η₃)

/-- Symmetric phase-independent `8 × 8` Choi matrix `χ` from Eq. (21) of arXiv:1007.0780v3. -/
def axisymChoi (p : AxisymChoiParams) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => p.η₁
    | 0, 5 | 0, 6 | 5, 0 | 6, 0 => p.ζ₁
    | 1, 1 | 2, 2 => p.η₂
    | 1, 2 | 2, 1 => p.η₃
    | 1, 7 | 2, 7 | 7, 1 | 7, 2 => p.ζ₂
    | 3, 3 => p.η₄
    | 4, 4 => p.ξ₄
    | 5, 5 | 6, 6 => p.ξ₂
    | 5, 6 | 6, 5 => p.ξ₃
    | 7, 7 => p.ξ₁
    | _, _ => 0

/-- Orthogonal change-of-basis matrix `U` whose columns are
`{|000⟩, |1⟩|Ψ_+⟩, |111⟩, |0⟩|Ψ_+⟩, |1⟩|Ψ_-⟩, |0⟩|Ψ_-⟩, |011⟩, |100⟩}` (Section V). -/
noncomputable def blockBasisU : Matrix (Fin 8) (Fin 8) ℝ :=
  let s : ℝ := 1 / Real.sqrt 2
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => 1
    | 5, 1 | 6, 1 => s
    | 7, 2 => 1
    | 1, 3 | 2, 3 => s
    | 5, 4 => s
    | 6, 4 => -s
    | 1, 5 => s
    | 2, 5 => -s
    | 3, 6 => 1
    | 4, 7 => 1
    | _, _ => 0

/-- Block-diagonal form `χ₁ ⊕ χ₂ ⊕ χ₃ ⊕ χ₄ ⊕ χ₅ ⊕ χ₆` of Eq. (22) in the `blockBasisU` basis. -/
noncomputable def blockDiagChoi (p : AxisymChoiParams) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => p.η₁
    | 0, 1 | 1, 0 => Real.sqrt 2 * p.ζ₁
    | 1, 1 => p.ξ₂ + p.ξ₃
    | 2, 2 => p.ξ₁
    | 2, 3 | 3, 2 => Real.sqrt 2 * p.ζ₂
    | 3, 3 => p.η₂ + p.η₃
    | 4, 4 => p.ξ₂ - p.ξ₃
    | 5, 5 => p.η₂ - p.η₃
    | 6, 6 => p.η₄
    | 7, 7 => p.ξ₄
    | _, _ => 0

/-- Averaged fidelity target operator `R(a₁, a₂)` from Eq. (19) of arXiv:1007.0780v3
in the computational basis `{|000⟩, ..., |111⟩}`. -/
noncomputable def fidelityTargetOp (a₁ a₂ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => (4 + 6 * a₁ + 2 * a₂) / 12
    | 7, 7 => (4 - 6 * a₁ + 2 * a₂) / 12
    | 1, 1 | 2, 2 => (3 + 3 * a₁) / 12
    | 5, 5 | 6, 6 => (3 - 3 * a₁) / 12
    | 3, 3 | 4, 4 => (2 - 2 * a₂) / 12
    | 0, 5 | 0, 6 | 5, 0 | 6, 0 | 1, 7 | 2, 7 | 7, 1 | 7, 2 => (1 - a₂) / 12
    | _, _ => 0

/-- Block-diagonal form `R₁ ⊕ R₂ ⊕ R₃ ⊕ R₄ ⊕ R₅ ⊕ R₆` of `R(a₁, a₂)` in the `blockBasisU` basis. -/
noncomputable def blockDiagFidelityOp (a₁ a₂ : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    match i.1, j.1 with
    | 0, 0 => (4 + 6 * a₁ + 2 * a₂) / 12
    | 0, 1 | 1, 0 => Real.sqrt 2 * (1 - a₂) / 12
    | 1, 1 => (3 - 3 * a₁) / 12
    | 2, 2 => (4 - 6 * a₁ + 2 * a₂) / 12
    | 2, 3 | 3, 2 => Real.sqrt 2 * (1 - a₂) / 12
    | 3, 3 => (3 + 3 * a₁) / 12
    | 4, 4 => (3 - 3 * a₁) / 12
    | 5, 5 => (3 + 3 * a₁) / 12
    | 6, 6 => (2 - 2 * a₂) / 12
    | 7, 7 => (2 - 2 * a₂) / 12
    | _, _ => 0

private theorem inv_sqrt_two_mul_self : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  calc
    (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / Real.sqrt 2 ^ 2 := by ring
    _ = 1 / 2 := by rw [h2]

private theorem inv_sqrt_two_mul_self' : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := by
  simpa [one_div] using inv_sqrt_two_mul_self

private theorem two_mul_inv_sqrt_two : (2 : ℝ) * (1 / Real.sqrt 2) = Real.sqrt 2 := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  field_simp [hs]
  linarith [h2]

private theorem val_fin8_0 : (0 : Fin 8).1 = 0 := rfl
private theorem val_fin8_1 : (1 : Fin 8).1 = 1 := rfl
private theorem val_fin8_2 : (2 : Fin 8).1 = 2 := rfl
private theorem val_fin8_3 : (3 : Fin 8).1 = 3 := rfl
private theorem val_fin8_4 : (4 : Fin 8).1 = 4 := rfl
private theorem val_fin8_5 : (5 : Fin 8).1 = 5 := rfl
private theorem val_fin8_6 : (6 : Fin 8).1 = 6 := rfl
private theorem val_fin8_7 : (7 : Fin 8).1 = 7 := rfl

private theorem mul_blockBasisU_apply (M : Matrix (Fin 8) (Fin 8) ℝ) (i j : Fin 8) :
    (M * blockBasisU) i j =
      match j.1 with
      | 0 => M i 0
      | 1 => (M i 5 + M i 6) * (1 / Real.sqrt 2)
      | 2 => M i 7
      | 3 => (M i 1 + M i 2) * (1 / Real.sqrt 2)
      | 4 => (M i 5 - M i 6) * (1 / Real.sqrt 2)
      | 5 => (M i 1 - M i 2) * (1 / Real.sqrt 2)
      | 6 => M i 3
      | 7 => M i 4
      | _ => 0 := by
  fin_cases j <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, blockBasisU, Matrix.of_apply,
      val_fin8_0, val_fin8_1, val_fin8_2, val_fin8_3, val_fin8_4, val_fin8_5,
      val_fin8_6, val_fin8_7]; ring)

private theorem blockBasisU_mul_apply (N : Matrix (Fin 8) (Fin 8) ℝ) (i j : Fin 8) :
    (blockBasisU * N) i j =
      match i.1 with
      | 0 => N 0 j
      | 1 => (N 3 j + N 5 j) * (1 / Real.sqrt 2)
      | 2 => (N 3 j - N 5 j) * (1 / Real.sqrt 2)
      | 3 => N 6 j
      | 4 => N 7 j
      | 5 => (N 1 j + N 4 j) * (1 / Real.sqrt 2)
      | 6 => (N 1 j - N 4 j) * (1 / Real.sqrt 2)
      | 7 => N 2 j
      | _ => 0 := by
  fin_cases i <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, blockBasisU, Matrix.of_apply,
      val_fin8_0, val_fin8_1, val_fin8_2, val_fin8_3, val_fin8_4, val_fin8_5,
      val_fin8_6, val_fin8_7]; ring)

/-- The change-of-basis matrix `blockBasisU` is orthogonal (`Uᵀ U = I` and `U Uᵀ = I`). -/
theorem blockBasisU_orthogonal :
    blockBasisUᵀ * blockBasisU = 1 ∧ blockBasisU * blockBasisUᵀ = 1 := by
  have hsq : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 1 / 2 := inv_sqrt_two_mul_self'
  constructor
  · ext i j
    rw [mul_blockBasisU_apply]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.transpose_apply, Matrix.one_apply, blockBasisU, Matrix.of_apply] <;>
      (try norm_num) <;>
      nlinarith only [hsq]
  · ext i j
    rw [blockBasisU_mul_apply]
    fin_cases i <;> fin_cases j <;>
      dsimp only [Matrix.transpose_apply, Matrix.one_apply, blockBasisU, Matrix.of_apply] <;>
      (try norm_num) <;>
      nlinarith only [hsq]

private theorem axisymChoi_mul_blockBasisU_lo (p : AxisymChoiParams) (i : Fin 8) (hi : i.1 < 4) :
    ∀ j : Fin 8, (axisymChoi p * blockBasisU) i j = (blockBasisU * blockDiagChoi p) i j := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  intro j
  rw [mul_blockBasisU_apply, blockBasisU_mul_apply]
  fin_cases i
  all_goals try (dsimp only at hi; omega)
  all_goals
    fin_cases j <;>
      simp only [axisymChoi, blockDiagChoi, Matrix.of_apply,
        val_fin8_0, val_fin8_1, val_fin8_2, val_fin8_3, val_fin8_4, val_fin8_5,
        val_fin8_6, val_fin8_7] <;>
      first | ring1 | (field_simp [hs]; (try rw [h2]); ring1)

private theorem axisymChoi_mul_blockBasisU_hi (p : AxisymChoiParams) (i : Fin 8) (hi : 4 ≤ i.1) :
    ∀ j : Fin 8, (axisymChoi p * blockBasisU) i j = (blockBasisU * blockDiagChoi p) i j := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  intro j
  rw [mul_blockBasisU_apply, blockBasisU_mul_apply]
  fin_cases i
  all_goals try (dsimp only at hi; omega)
  all_goals
    fin_cases j <;>
      simp only [axisymChoi, blockDiagChoi, Matrix.of_apply,
        val_fin8_0, val_fin8_1, val_fin8_2, val_fin8_3, val_fin8_4, val_fin8_5,
        val_fin8_6, val_fin8_7] <;>
      first | ring1 | (field_simp [hs]; (try rw [h2]); ring1)

private theorem axisymChoi_mul_blockBasisU (p : AxisymChoiParams) :
    axisymChoi p * blockBasisU = blockBasisU * blockDiagChoi p := by
  ext i j
  by_cases hi : i.1 < 4
  · exact axisymChoi_mul_blockBasisU_lo p i hi j
  · exact axisymChoi_mul_blockBasisU_hi p i (by omega) j

/-- Block diagonalization Eq. (22) of the Choi matrix: `Uᵀ χ U = χ₁ ⊕ χ₂ ⊕ χ₃ ⊕ χ₄ ⊕ χ₅ ⊕ χ₆`. -/
theorem axisymChoi_block_diag (p : AxisymChoiParams) :
    blockBasisUᵀ * axisymChoi p * blockBasisU = blockDiagChoi p := by
  rw [Matrix.mul_assoc, axisymChoi_mul_blockBasisU, ← Matrix.mul_assoc,
    blockBasisU_orthogonal.1, one_mul]

private theorem fidelityTargetOp_mul_blockBasisU (a₁ a₂ : ℝ) :
    fidelityTargetOp a₁ a₂ * blockBasisU = blockBasisU * blockDiagFidelityOp a₁ a₂ := by
  have hs : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  ext i j
  rw [mul_blockBasisU_apply, blockBasisU_mul_apply]
  fin_cases i <;> fin_cases j <;>
    simp only [fidelityTargetOp, blockDiagFidelityOp, Matrix.of_apply,
      val_fin8_0, val_fin8_1, val_fin8_2, val_fin8_3, val_fin8_4, val_fin8_5,
      val_fin8_6, val_fin8_7] <;>
    first | ring1 | (field_simp [hs]; (try rw [h2]); ring1)

/-- Block diagonalization Eq. (22) of the fidelity target operator:
`Uᵀ R(a₁, a₂) U = R₁ ⊕ R₂ ⊕ R₃ ⊕ R₄ ⊕ R₅ ⊕ R₆`. -/
theorem fidelityTargetOp_block_diag (a₁ a₂ : ℝ) :
    blockBasisUᵀ * fidelityTargetOp a₁ a₂ * blockBasisU = blockDiagFidelityOp a₁ a₂ := by
  rw [Matrix.mul_assoc, fidelityTargetOp_mul_blockBasisU, ← Matrix.mul_assoc,
    blockBasisU_orthogonal.1, one_mul]

/-! ### Phase-Averaging Derivation of `fidelityTargetOp` from Eq. (19) -/

/-- Single-qubit Bloch density matrix `ρ(θ, φ) = |ψ(θ, φ)⟩⟨ψ(θ, φ)|`. -/
noncomputable def blochDensity (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => blochState θ φ i * star (blochState θ φ j)

/-- Pointwise integrand `(1/2) ρ(θ, φ)ᵀ ⊗ (ρ(θ, φ) ⊗ I + I ⊗ ρ(θ, φ))` of Eq. (19)
on `Fin 8` indexed by `4 a + 2 b + c`. -/
noncomputable def pointwiseFidelityOp (θ φ : ℝ) : Matrix (Fin 8) (Fin 8) ℂ :=
  let ρ := blochDensity θ φ
  Matrix.of fun i j =>
    let a : Fin 2 := ⟨i.1 / 4, by omega⟩
    let b : Fin 2 := ⟨(i.1 / 2) % 2, by omega⟩
    let c : Fin 2 := ⟨i.1 % 2, by omega⟩
    let a' : Fin 2 := ⟨j.1 / 4, by omega⟩
    let b' : Fin 2 := ⟨(j.1 / 2) % 2, by omega⟩
    let c' : Fin 2 := ⟨j.1 % 2, by omega⟩
    (1 / 2 : ℂ) * ρ a' a *
      (ρ b b' * (if c = c' then 1 else 0) + (if b = b' then 1 else 0) * ρ c c')

private theorem blochDensity_eval (θ φ : ℝ) (z : ℂ)
    (hz : Complex.exp (Complex.I * (φ : ℂ)) = z)
    (hzc : (starRingEnd ℂ) z = z⁻¹) (hz_mul : z * z⁻¹ = 1) (i j : Fin 2) :
    blochDensity θ φ i j =
      match i, j with
      | 0, 0 => ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ)
      | 0, 1 => ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) * z⁻¹
      | 1, 0 => ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ) * z
      | 1, 1 => ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
  fin_cases i <;> fin_cases j <;>
    simp only [blochDensity, blochState, Matrix.of_apply, Complex.star_def, map_mul,
      Complex.conj_ofReal, hz, hzc, Complex.ofReal_pow, Complex.ofReal_mul]
  · ring
  · ring
  · ring
  · calc
      z * (Real.sin (θ / 2) : ℂ) * (z⁻¹ * (Real.sin (θ / 2) : ℂ))
          = (z * z⁻¹) * (Real.sin (θ / 2) : ℂ) ^ 2 := by ring
      _ = (Real.sin (θ / 2) : ℂ) ^ 2 := by rw [hz_mul, one_mul]

private noncomputable def blochProdPhaseAvgVal (θ : ℝ) (a' a b b' : Fin 2) : ℂ :=
  match a'.1, a.1, b.1, b'.1 with
  | 0, 0, 0, 0 => (((1 + Real.cos θ) ^ 2 / 4 : ℝ) : ℂ)
  | 0, 0, 1, 1 | 1, 1, 0, 0 | 0, 1, 1, 0 | 1, 0, 0, 1 => (((1 - Real.cos θ ^ 2) / 4 : ℝ) : ℂ)
  | 1, 1, 1, 1 => (((1 - Real.cos θ) ^ 2 / 4 : ℝ) : ℂ)
  | _, _, _, _ => 0

private theorem blochDensity_prod_phase_avg (θ : ℝ) (a' a b b' : Fin 2) :
    (1 / 4 : ℂ) *
      (blochDensity θ 0 a' a * blochDensity θ 0 b b' +
       blochDensity θ (Real.pi / 2) a' a * blochDensity θ (Real.pi / 2) b b' +
       blochDensity θ Real.pi a' a * blochDensity θ Real.pi b b' +
       blochDensity θ (3 * Real.pi / 2) a' a * blochDensity θ (3 * Real.pi / 2) b b') =
      blochProdPhaseAvgVal θ a' a b b' := by
  have he0 : Complex.exp (Complex.I * ((0 : ℝ) : ℂ)) = 1 := by simp
  have he1 : Complex.exp (Complex.I * ((Real.pi / 2 : ℝ) : ℂ)) = Complex.I := by
    rw [show Complex.I * ((Real.pi / 2 : ℝ) : ℂ) = (Real.pi / 2 : ℂ) * Complex.I by
      push_cast; ring]
    exact Complex.exp_pi_div_two_mul_I
  have he2 : Complex.exp (Complex.I * ((Real.pi : ℝ) : ℂ)) = -1 := by
    rw [mul_comm]; exact Complex.exp_pi_mul_I
  have he3 : Complex.exp (Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ)) = -Complex.I := by
    have harg : Complex.I * ((3 * Real.pi / 2 : ℝ) : ℂ) =
        Complex.I * ((Real.pi : ℝ) : ℂ) + Complex.I * ((Real.pi / 2 : ℝ) : ℂ) := by
      push_cast; ring
    rw [harg, Complex.exp_add, he2, he1]; ring
  have hI_inv : Complex.I⁻¹ = -Complex.I := Complex.inv_I
  have hnI_inv : (-Complex.I)⁻¹ = Complex.I := by rw [inv_neg, hI_inv, neg_neg]
  have hd0 := blochDensity_eval θ 0 1 he0 (by simp) (by simp)
  have hd1 := blochDensity_eval θ (Real.pi / 2) Complex.I he1 (by rw [hI_inv]; simp) (by simp)
  have hd2 := blochDensity_eval θ Real.pi (-1) he2 (by simp) (by simp)
  have hd3 := blochDensity_eval θ (3 * Real.pi / 2) (-Complex.I) he3
    (by rw [hnI_inv]; simp) (by simp)
  have hcos_half : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h; linarith
  have hsin_half : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
    nlinarith [Real.cos_sq_add_sin_sq (θ / 2), hcos_half]
  have hsc : (Real.cos (θ / 2) * Real.sin (θ / 2)) ^ 2 = (1 - Real.cos θ ^ 2) / 4 := by
    calc
      (Real.cos (θ / 2) * Real.sin (θ / 2)) ^ 2 = Real.cos (θ / 2) ^ 2 * Real.sin (θ / 2) ^ 2 := by
        ring
      _ = (1 + Real.cos θ) / 2 * ((1 - Real.cos θ) / 2) := by rw [hcos_half, hsin_half]
      _ = (1 - Real.cos θ ^ 2) / 4 := by ring
  have hcc : (Real.cos (θ / 2) : ℂ) ^ 2 = (1 + (Real.cos θ : ℂ)) / 2 := by
    have h : ((Real.cos (θ / 2) ^ 2 : ℝ) : ℂ) = (((1 + Real.cos θ) / 2 : ℝ) : ℂ) := by
      exact_mod_cast hcos_half
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_one,
      Complex.ofReal_ofNat] using h
  have hss : (Real.sin (θ / 2) : ℂ) ^ 2 = (1 - (Real.cos θ : ℂ)) / 2 := by
    have h : ((Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) = (((1 - Real.cos θ) / 2 : ℝ) : ℂ) := by
      exact_mod_cast hsin_half
    simpa only [Complex.ofReal_pow, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_ofNat] using h
  set cs : ℂ := ((Real.cos (θ / 2) * Real.sin (θ / 2) : ℝ) : ℂ)
  have hcs2 : cs ^ 2 = (1 - (Real.cos θ : ℂ) ^ 2) / 4 := by
    have h : (((Real.cos (θ / 2) * Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ) =
        (((1 - Real.cos θ ^ 2) / 4 : ℝ) : ℂ) := by exact_mod_cast hsc
    simpa only [cs, Complex.ofReal_div, Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_ofNat] using h
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  fin_cases a' <;> fin_cases a <;> fin_cases b <;> fin_cases b' <;>
    simp only [hd0, hd1, hd2, hd3, blochProdPhaseAvgVal, hI_inv, hnI_inv, inv_one, inv_neg,
      Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one,
      Complex.ofReal_pow, Complex.ofReal_ofNat, hcc, hss] <;>
    first
    | ring1
    | (ring_nf; simp only [hI2, hcs2]; ring1)

/-- Exact 4-point azimuthal phase average of the Eq. (19) integrand equals
`fidelityTargetOp (cos θ) ((3 cos² θ - 1) / 2)` (since `ρᵀ ⊗ ρ` has Fourier harmonics
at most `e^{±2iφ}`, the discrete average over `φ ∈ {0, π/2, π, 3π/2}` coincides with
`(1 / 2π) ∫_0^{2π} dφ`). -/
theorem pointwiseFidelityOp_phase_avg (θ : ℝ) :
    ((1 / 4 : ℂ) •
      (pointwiseFidelityOp θ 0 + pointwiseFidelityOp θ (Real.pi / 2) +
       pointwiseFidelityOp θ Real.pi + pointwiseFidelityOp θ (3 * Real.pi / 2))) =
      (fidelityTargetOp (Real.cos θ) ((3 * Real.cos θ ^ 2 - 1) / 2)).map Complex.ofReal := by
  ext i j
  have hlin :
      ((1 / 4 : ℂ) •
        (pointwiseFidelityOp θ 0 + pointwiseFidelityOp θ (Real.pi / 2) +
         pointwiseFidelityOp θ Real.pi + pointwiseFidelityOp θ (3 * Real.pi / 2))) i j =
      (1 / 2 : ℂ) *
        (blochProdPhaseAvgVal θ ⟨j.1 / 4, by omega⟩ ⟨i.1 / 4, by omega⟩
            ⟨(i.1 / 2) % 2, by omega⟩ ⟨(j.1 / 2) % 2, by omega⟩ *
          (if (⟨i.1 % 2, by omega⟩ : Fin 2) = ⟨j.1 % 2, by omega⟩ then 1 else 0) +
         (if (⟨(i.1 / 2) % 2, by omega⟩ : Fin 2) = ⟨(j.1 / 2) % 2, by omega⟩ then 1 else 0) *
          blochProdPhaseAvgVal θ ⟨j.1 / 4, by omega⟩ ⟨i.1 / 4, by omega⟩
            ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩) := by
    rw [← blochDensity_prod_phase_avg θ ⟨j.1 / 4, by omega⟩ ⟨i.1 / 4, by omega⟩
          ⟨(i.1 / 2) % 2, by omega⟩ ⟨(j.1 / 2) % 2, by omega⟩,
        ← blochDensity_prod_phase_avg θ ⟨j.1 / 4, by omega⟩ ⟨i.1 / 4, by omega⟩
          ⟨i.1 % 2, by omega⟩ ⟨j.1 % 2, by omega⟩]
    simp only [Matrix.smul_apply, Matrix.add_apply, pointwiseFidelityOp, Matrix.of_apply,
      smul_eq_mul]
    ring
  rw [hlin]
  fin_cases i <;> fin_cases j <;>
    dsimp only [Matrix.map_apply, blochProdPhaseAvgVal, fidelityTargetOp, Matrix.of_apply] <;>
    simp only [Fin.mk.injEq, Complex.ofReal_div, Complex.ofReal_add,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_one, Complex.ofReal_pow,
      Complex.ofReal_ofNat, Complex.ofReal_zero] <;>
    norm_num <;>
    ring

/-! ### Block Trace Formula Eq. (23) and Extremal Choi Matrix Eq. (25) -/

private theorem choi_mul_R_diag (p : AxisymChoiParams) (a₁ a₂ : ℝ) (i : Fin 8) :
    (axisymChoi p * fidelityTargetOp a₁ a₂) i i =
      match i.1 with
      | 0 => p.η₁ * ((4 + 6 * a₁ + 2 * a₂) / 12) + 2 * p.ζ₁ * ((1 - a₂) / 12)
      | 1 | 2 => p.η₂ * ((3 + 3 * a₁) / 12) + p.ζ₂ * ((1 - a₂) / 12)
      | 3 => p.η₄ * ((2 - 2 * a₂) / 12)
      | 4 => p.ξ₄ * ((2 - 2 * a₂) / 12)
      | 5 | 6 => p.ξ₂ * ((3 - 3 * a₁) / 12) + p.ζ₁ * ((1 - a₂) / 12)
      | 7 => p.ξ₁ * ((4 - 6 * a₁ + 2 * a₂) / 12) + 2 * p.ζ₂ * ((1 - a₂) / 12)
      | _ => 0 := by
  fin_cases i <;>
    (simp only [Matrix.mul_apply, Fin.sum_univ_eight, axisymChoi, fidelityTargetOp,
      Matrix.of_apply, val_fin8_0, val_fin8_1, val_fin8_2, val_fin8_3, val_fin8_4,
      val_fin8_5, val_fin8_6, val_fin8_7]; ring)

/-- Exact trace identity Eq. (23) for `F = Tr(χ R)` in terms of the symmetric Choi parameters
and the Bloch moments `(a₁, a₂)`: the antisymmetric parameters `η₃, ξ₃` cancel identically
from the diagonal terms, leaving only `η₁, η₂, η₄, ξ₁, ξ₂, ξ₄, ζ₁, ζ₂`. -/
theorem choi_fidelity_trace_eq (p : AxisymChoiParams) (a₁ a₂ : ℝ) :
    Matrix.trace (axisymChoi p * fidelityTargetOp a₁ a₂) =
      p.η₁ * ((4 + 6 * a₁ + 2 * a₂) / 12) +
      (2 * p.η₂) * ((3 + 3 * a₁) / 12) +
      p.η₄ * ((2 - 2 * a₂) / 12) +
      p.ξ₁ * ((4 - 6 * a₁ + 2 * a₂) / 12) +
      (2 * p.ξ₂) * ((3 - 3 * a₁) / 12) +
      p.ξ₄ * ((2 - 2 * a₂) / 12) +
      (p.ζ₁ + p.ζ₂) * ((4 - 4 * a₂) / 12) := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_eight, choi_mul_R_diag,
    val_fin8_0, val_fin8_1, val_fin8_2, val_fin8_3, val_fin8_4, val_fin8_5,
    val_fin8_6, val_fin8_7]
  ring

/-- Corrected extremal Choi parameters Eq. (25) induced by cloning angles `(α_+, α_-)`. -/
noncomputable def extremalChoiParams (αp αm : ℝ) : AxisymChoiParams where
  η₁ := Real.cos αp ^ 2
  η₂ := Real.sin αp ^ 2 / 2
  η₃ := Real.sin αp ^ 2 / 2
  η₄ := 0
  ξ₁ := Real.cos αm ^ 2
  ξ₂ := Real.sin αm ^ 2 / 2
  ξ₃ := Real.sin αm ^ 2 / 2
  ξ₄ := 0
  ζ₁ := Real.sin αm * Real.cos αp / Real.sqrt 2
  ζ₂ := Real.cos αm * Real.sin αp / Real.sqrt 2

/-- Corrected extremal `8 × 8` Choi matrix Eq. (25) of arXiv:1007.0780v3 (with entry `(6, 5)`
corrected from the misprinted `sin² α_+ / 2` to `sin² α_- / 2`). -/
noncomputable def extremalChoi (αp αm : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  axisymChoi (extremalChoiParams αp αm)

/-- The extremal Choi matrix Eq. (25) is a valid symmetric phase-independent CPTP map. -/
theorem extremalChoi_is_cptp (αp αm : ℝ) : IsAxisymCPTP (extremalChoiParams αp αm) where
  tp_zero := by
    dsimp [extremalChoiParams]
    linarith [Real.cos_sq_add_sin_sq αp]
  tp_one := by
    dsimp [extremalChoiParams]
    linarith [Real.cos_sq_add_sin_sq αm]
  η₁_nonneg := sq_nonneg _
  ξ₁_nonneg := sq_nonneg _
  η₄_nonneg := le_rfl
  ξ₄_nonneg := le_rfl
  η_sym_nonneg := by dsimp [extremalChoiParams]; positivity
  η_antisym_nonneg := by dsimp [extremalChoiParams]; linarith
  ξ_sym_nonneg := by dsimp [extremalChoiParams]; positivity
  ξ_antisym_nonneg := by dsimp [extremalChoiParams]; linarith
  det_block1 := by
    dsimp [extremalChoiParams]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hmul : 2 * (Real.sin αm * Real.cos αp / Real.sqrt 2) ^ 2 =
        Real.cos αp ^ 2 * Real.sin αm ^ 2 := by
      rw [div_pow, h2]; ring
    linarith
  det_block2 := by
    dsimp [extremalChoiParams]
    have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hmul : 2 * (Real.cos αm * Real.sin αp / Real.sqrt 2) ^ 2 =
        Real.cos αm ^ 2 * Real.sin αp ^ 2 := by
      rw [div_pow, h2]; ring
    linarith

/-- The extremal Choi matrix Eq. (25) achieves the exact average single-copy fidelity
`avgFidelity a₁ a₂ α_+ α_-` of Eq. (9) / Eq. (10). -/
theorem extremalChoi_fidelity_eq_avgFidelity (a₁ a₂ αp αm : ℝ) :
    Matrix.trace (extremalChoi αp αm * fidelityTargetOp a₁ a₂) = avgFidelity a₁ a₂ αp αm := by
  unfold extremalChoi
  rw [choi_fidelity_trace_eq]
  dsimp [extremalChoiParams]
  unfold avgFidelity xPlus xMinus
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have h2s : (4 - 4 * a₂) / 12 / Real.sqrt 2 = Real.sqrt 2 * (1 - a₂) / 6 := by
    field_simp [hs_ne]; rw [h2]; ring
  have hcp : Real.cos (2 * αp) = 2 * Real.cos αp ^ 2 - 1 := Real.cos_two_mul αp
  have hcm : Real.cos (2 * αm) = 2 * Real.cos αm ^ 2 - 1 := Real.cos_two_mul αm
  have hsp : Real.sin αp ^ 2 = 1 - Real.cos αp ^ 2 := by linarith [Real.cos_sq_add_sin_sq αp]
  have hsm : Real.sin αm ^ 2 = 1 - Real.cos αm ^ 2 := by linarith [Real.cos_sq_add_sin_sq αm]
  have hsin_add : Real.sin (αp + αm) = Real.sin αp * Real.cos αm + Real.cos αp * Real.sin αm :=
    Real.sin_add αp αm
  have hcross :
      (Real.sin αm * Real.cos αp / Real.sqrt 2 + Real.cos αm * Real.sin αp / Real.sqrt 2) *
          ((4 - 4 * a₂) / 12) =
        Real.sqrt 2 * (1 - a₂) / 6 * Real.sin (αp + αm) := by
    rw [hsin_add]
    calc
      (Real.sin αm * Real.cos αp / Real.sqrt 2 + Real.cos αm * Real.sin αp / Real.sqrt 2) *
          ((4 - 4 * a₂) / 12)
          = (Real.sin αp * Real.cos αm + Real.cos αp * Real.sin αm) *
              ((4 - 4 * a₂) / 12 / Real.sqrt 2) := by ring
      _ = Real.sqrt 2 * (1 - a₂) / 6 * (Real.sin αp * Real.cos αm + Real.cos αp * Real.sin αm) := by
            rw [h2s]; ring
  rw [hcross, hcp, hcm, hsp, hsm]
  ring

/-- Extremality condition `χ_i² = (Tr χ_i) χ_i` (rank `≤ 1`) for the two `2 × 2` blocks of
Eq. (24)–(25). -/
theorem extremalChoi_blocks_rank_one (αp αm : ℝ) :
    let χ₁ : Matrix (Fin 2) (Fin 2) ℝ :=
      !![Real.cos αp ^ 2, Real.cos αp * Real.sin αm;
         Real.cos αp * Real.sin αm, Real.sin αm ^ 2]
    let χ₂ : Matrix (Fin 2) (Fin 2) ℝ :=
      !![Real.cos αm ^ 2, Real.cos αm * Real.sin αp;
         Real.cos αm * Real.sin αp, Real.sin αp ^ 2]
    χ₁ * χ₁ = (Real.cos αp ^ 2 + Real.sin αm ^ 2) • χ₁ ∧
      χ₂ * χ₂ = (Real.cos αm ^ 2 + Real.sin αp ^ 2) • χ₂ := by
  constructor <;>
    (ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> ring)

/-! ### Global CPTP Optimality Theorem (Section V) -/

private theorem avgFidelity_zero_pi_div_two (a₁ a₂ : ℝ) :
    avgFidelity a₁ a₂ 0 (Real.pi / 2) =
      (4 + 6 * a₁ + 2 * a₂) / 12 + (3 - 3 * a₁) / 12 + Real.sqrt 2 * (1 - a₂) / 6 := by
  unfold avgFidelity xPlus xMinus
  rw [show (2 * (0 : ℝ)) = 0 by ring, show (2 * (Real.pi / 2)) = Real.pi by ring,
    zero_add, Real.cos_zero, Real.cos_pi, Real.sin_pi_div_two]
  ring

private theorem avgFidelity_pi_div_two_zero (a₁ a₂ : ℝ) :
    avgFidelity a₁ a₂ (Real.pi / 2) 0 =
      (4 - 6 * a₁ + 2 * a₂) / 12 + (3 + 3 * a₁) / 12 + Real.sqrt 2 * (1 - a₂) / 6 := by
  unfold avgFidelity xPlus xMinus
  rw [show (2 * (0 : ℝ)) = 0 by ring, show (2 * (Real.pi / 2)) = Real.pi by ring,
    add_zero, Real.cos_zero, Real.cos_pi, Real.sin_pi_div_two]
  ring

private theorem choi_quad_upper_bound (a₁ a₂ : ℝ) (ha₂_hi : a₂ ≤ 1)
    (p : AxisymChoiParams) (hp : IsAxisymCPTP p) :
    Matrix.trace (axisymChoi p * fidelityTargetOp a₁ a₂) ≤
      2 * ((2 - 2 * a₂) / 12) +
        ((1 + 3 * a₁ + 2 * a₂) / 12) * ((p.η₁ + 2 * p.η₂) + p.η₁) +
        ((1 - 3 * a₁ + 2 * a₂) / 12) * ((p.ξ₁ + 2 * p.ξ₂) + p.ξ₁) +
        (Real.sqrt 2 * (1 - a₂) / 6) *
          (Real.sqrt (p.η₁ * (2 * p.ξ₂)) + Real.sqrt (p.ξ₁ * (2 * p.η₂))) := by
  have h1a₂ : 0 ≤ 1 - a₂ := by linarith only [ha₂_hi]
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hu : 0 ≤ p.η₁ := hp.η₁_nonneg
  have hp' : 0 ≤ p.ξ₁ := hp.ξ₁_nonneg
  have hη₄ : p.η₄ = 1 - (p.η₁ + 2 * p.η₂) := by linarith only [hp.tp_zero]
  have hξ₄ : p.ξ₄ = 1 - (p.ξ₁ + 2 * p.ξ₂) := by linarith only [hp.tp_one]
  have hζ₁_bound : Real.sqrt 2 * p.ζ₁ ≤ Real.sqrt (p.η₁ * (2 * p.ξ₂)) := by
    have hsq : (Real.sqrt 2 * p.ζ₁) ^ 2 ≤ p.η₁ * (2 * p.ξ₂) := by
      have h1 : (Real.sqrt 2 * p.ζ₁) ^ 2 = 2 * p.ζ₁ ^ 2 := by rw [mul_pow, h2]
      have h2' : p.ξ₂ + p.ξ₃ ≤ 2 * p.ξ₂ := by linarith only [hp.ξ_antisym_nonneg]
      rw [h1]
      exact le_trans hp.det_block1 (mul_le_mul_of_nonneg_left h2' hu)
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hsq)
  have hζ₂_bound : Real.sqrt 2 * p.ζ₂ ≤ Real.sqrt (p.ξ₁ * (2 * p.η₂)) := by
    have hsq : (Real.sqrt 2 * p.ζ₂) ^ 2 ≤ p.ξ₁ * (2 * p.η₂) := by
      have h1 : (Real.sqrt 2 * p.ζ₂) ^ 2 = 2 * p.ζ₂ ^ 2 := by rw [mul_pow, h2]
      have h2' : p.η₂ + p.η₃ ≤ 2 * p.η₂ := by linarith only [hp.η_antisym_nonneg]
      rw [h1]
      exact le_trans hp.det_block2 (mul_le_mul_of_nonneg_left h2' hp')
    exact le_trans (le_abs_self _) (Real.abs_le_sqrt hsq)
  rw [choi_fidelity_trace_eq]
  have hcross : (p.ζ₁ + p.ζ₂) * ((4 - 4 * a₂) / 12) ≤
      (Real.sqrt 2 * (1 - a₂) / 6) *
        (Real.sqrt (p.η₁ * (2 * p.ξ₂)) + Real.sqrt (p.ξ₁ * (2 * p.η₂))) := by
    have hcoeff : (4 - 4 * a₂) / 12 = (Real.sqrt 2 * (1 - a₂) / 6) * Real.sqrt 2 := by
      have : Real.sqrt 2 * Real.sqrt 2 = 2 := by nlinarith only [h2]
      calc
        (4 - 4 * a₂) / 12 = (1 - a₂) / 6 * 2 := by ring
        _ = (1 - a₂) / 6 * (Real.sqrt 2 * Real.sqrt 2) := by rw [this]
        _ = (Real.sqrt 2 * (1 - a₂) / 6) * Real.sqrt 2 := by ring
    rw [hcoeff]
    have hnonneg : 0 ≤ Real.sqrt 2 * (1 - a₂) / 6 := by positivity
    have hsum : Real.sqrt 2 * p.ζ₁ + Real.sqrt 2 * p.ζ₂ ≤
        Real.sqrt (p.η₁ * (2 * p.ξ₂)) + Real.sqrt (p.ξ₁ * (2 * p.η₂)) :=
      add_le_add hζ₁_bound hζ₂_bound
    have hmul := mul_le_mul_of_nonneg_left hsum hnonneg
    linarith only [hmul]
  have hdiag :
      p.η₁ * ((4 + 6 * a₁ + 2 * a₂) / 12) +
        (2 * p.η₂) * ((3 + 3 * a₁) / 12) +
        p.η₄ * ((2 - 2 * a₂) / 12) +
        p.ξ₁ * ((4 - 6 * a₁ + 2 * a₂) / 12) +
        (2 * p.ξ₂) * ((3 - 3 * a₁) / 12) +
        p.ξ₄ * ((2 - 2 * a₂) / 12) =
      2 * ((2 - 2 * a₂) / 12) +
        ((1 + 3 * a₁ + 2 * a₂) / 12) * ((p.η₁ + 2 * p.η₂) + p.η₁) +
        ((1 - 3 * a₁ + 2 * a₂) / 12) * ((p.ξ₁ + 2 * p.ξ₂) + p.ξ₁) := by
    rw [hη₄, hξ₄]; ring
  linarith only [hcross, hdiag]

private theorem quad_form_le_pcc_branch (a₁ a₂ x y c_p s_p c_m s_m : ℝ)
    (ha₁_hi : a₁ ≤ 1) (ha₂_lo : (3 * a₁ ^ 2 - 1) / 2 ≤ a₂) (ha₂_hi : a₂ ≤ 1)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hy0 : 0 ≤ y) (hy1 : y ≤ 1)
    (hcp0 : 0 ≤ c_p) (hsp0 : 0 ≤ s_p) (hcm0 : 0 ≤ c_m) (hsm0 : 0 ≤ s_m)
    (hcp_sq : c_p ^ 2 + s_p ^ 2 = 1) (hcm_sq : c_m ^ 2 + s_m ^ 2 = 1)
    (hLp : 0 ≤ 1 + 3 * a₁ + 2 * a₂) (hLm : 1 - 3 * a₁ + 2 * a₂ < 0) :
    let R5 := (2 - 2 * a₂) / 12
    let Lp := 1 + 3 * a₁ + 2 * a₂
    let Lm := 1 - 3 * a₁ + 2 * a₂
    let A := (Lp / 12) * (1 + c_p ^ 2)
    let B := (Lm / 12) * (1 + c_m ^ 2)
    let C := (Real.sqrt 2 * (1 - a₂) / 6) * (c_p * s_m + c_m * s_p)
    2 * R5 + A * x ^ 2 + C * (x * y) + B * y ^ 2 ≤ avgFidelity a₁ a₂ 0 (Real.pi / 2) := by
  intro R5 Lp Lm A B C
  rw [avgFidelity_zero_pi_div_two]
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_gt1 : 1 < Real.sqrt 2 := by nlinarith only [h2, hs2_pos]
  have hs2_lt2 : Real.sqrt 2 < 2 := by nlinarith only [h2, hs2_pos]
  have h1a₂ : 0 ≤ 1 - a₂ := by linarith only [ha₂_hi]
  have hC0 : 0 ≤ C := by dsimp [C]; positivity
  have hcs_le : c_p * s_m + c_m * s_p ≤ 1 := by
    have hsq : (c_p * s_m + c_m * s_p) ^ 2 ≤ 1 := by
      nlinarith only [sq_nonneg (c_p * c_m - s_p * s_m), hcp_sq, hcm_sq]
    nlinarith only [hsq, sq_nonneg (c_p * s_m + c_m * s_p - 1)]
  have hC_max : C ≤ Real.sqrt 2 * (1 - a₂) / 6 :=
    mul_le_of_le_one_right (by positivity) hcs_le
  have hA0 : 0 ≤ A := by dsimp [A]; positivity
  have hA_max : A ≤ Lp / 6 := by
    dsimp [A]
    have hcp2 : c_p ^ 2 ≤ 1 := by nlinarith only [hcp_sq, sq_nonneg s_p]
    nlinarith only [hLp, hcp2]
  have hB_max : B ≤ Lm / 12 := by
    dsimp [B]
    nlinarith only [hLm, sq_nonneg c_m]
  have hkey : 0 ≤ Real.sqrt 2 * (1 - a₂) / 6 + 2 * (Lm / 12) := by
    have hpoly : 6 * (Real.sqrt 2 * (1 - a₂) / 6 + 2 * (Lm / 12)) =
        (2 - Real.sqrt 2) * a₂ - 3 * a₁ + 1 + Real.sqrt 2 := by
      dsimp [Lm]; ring
    have hge : (2 - Real.sqrt 2) * ((3 * a₁ ^ 2 - 1) / 2) - 3 * a₁ + 1 + Real.sqrt 2 ≤
        (2 - Real.sqrt 2) * a₂ - 3 * a₁ + 1 + Real.sqrt 2 := by
      nlinarith only [ha₂_lo, hs2_lt2]
    have hfac : (2 - Real.sqrt 2) * ((3 * a₁ ^ 2 - 1) / 2) - 3 * a₁ + 1 + Real.sqrt 2 =
        (3 / 2) * (2 - Real.sqrt 2) * (1 - a₁) ^ 2 + 3 * (Real.sqrt 2 - 1) * (1 - a₁) := by
      ring
    have hnonneg : 0 ≤ (3 / 2) * (2 - Real.sqrt 2) * (1 - a₁) ^ 2 +
        3 * (Real.sqrt 2 - 1) * (1 - a₁) := by
      have h1 : 0 ≤ 1 - a₁ := by linarith only [ha₁_hi]
      have h2' : 0 ≤ 2 - Real.sqrt 2 := by linarith only [hs2_lt2]
      have h3 : 0 ≤ Real.sqrt 2 - 1 := by linarith only [hs2_gt1]
      positivity
    linarith only [hpoly, hge, hfac, hnonneg]
  have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
  have hxy : x * y ≤ y := by nlinarith only [hx1, hy0]
  have h1 : A * x ^ 2 ≤ Lp / 6 := by nlinarith only [hA0, hA_max, hx2]
  have h2' : C * (x * y) ≤ (Real.sqrt 2 * (1 - a₂) / 6) * y := by
    nlinarith only [hC0, hC_max, hxy, hy0]
  have h3 : B * y ^ 2 ≤ (Lm / 12) * y ^ 2 := by nlinarith only [hB_max, sq_nonneg y]
  have hstep2 : (Real.sqrt 2 * (1 - a₂) / 6) * y + (Lm / 12) * y ^ 2 ≤
      (Real.sqrt 2 * (1 - a₂) / 6) + (Lm / 12) := by
    have hdiff : ((Real.sqrt 2 * (1 - a₂) / 6) + (Lm / 12)) -
        ((Real.sqrt 2 * (1 - a₂) / 6) * y + (Lm / 12) * y ^ 2) =
        (1 - y) * ((Real.sqrt 2 * (1 - a₂) / 6) + (Lm / 12) * (1 + y)) := by ring
    have hfac : 0 ≤ (Real.sqrt 2 * (1 - a₂) / 6) + (Lm / 12) * (1 + y) := by
      nlinarith only [hkey, hLm, hy1]
    have h1y : 0 ≤ 1 - y := by linarith only [hy1]
    nlinarith only [hdiff, hfac, h1y]
  have hrhs : 2 * R5 + Lp / 6 + Real.sqrt 2 * (1 - a₂) / 6 + Lm / 12 =
      (4 + 6 * a₁ + 2 * a₂) / 12 + (3 - 3 * a₁) / 12 + Real.sqrt 2 * (1 - a₂) / 6 := by
    dsimp [R5, Lp, Lm]; ring
  linarith only [h1, h2', h3, hstep2, hrhs]

/-- **Global CPTP Optimality Theorem (Section V of arXiv:1007.0780v3)**:
For every valid axisymmetric Bloch moment pair `(a₁, a₂)` (`-1 ≤ a₁ ≤ 1`,
`(3 a₁² - 1) / 2 ≤ a₂ ≤ 1`) and every symmetric phase-independent CPTP Choi matrix `χ`
satisfying `IsAxisymCPTP`, there exist cloning angles `(α_+, α_-)` such that
`Tr(χ R(a₁, a₂)) ≤ avgFidelity a₁ a₂ α_+ α_- = Tr(extremalChoi α_+ α_- · R(a₁, a₂))`. -/
theorem choi_fidelity_le_optimal_isometry (a₁ a₂ : ℝ)
    (ha₁_lo : -1 ≤ a₁) (ha₁_hi : a₁ ≤ 1)
    (ha₂_lo : (3 * a₁ ^ 2 - 1) / 2 ≤ a₂) (ha₂_hi : a₂ ≤ 1)
    (p : AxisymChoiParams) (hp : IsAxisymCPTP p) :
    ∃ αp αm : ℝ, Matrix.trace (axisymChoi p * fidelityTargetOp a₁ a₂) ≤ avgFidelity a₁ a₂ αp αm := by
  set u : ℝ := p.η₁
  set v : ℝ := 2 * p.η₂
  set p' : ℝ := p.ξ₁
  set q : ℝ := 2 * p.ξ₂
  have hu : 0 ≤ u := hp.η₁_nonneg
  have hv : 0 ≤ v := by dsimp [v]; linarith only [hp.η_sym_nonneg, hp.η_antisym_nonneg]
  have hp' : 0 ≤ p' := hp.ξ₁_nonneg
  have hq : 0 ≤ q := by dsimp [q]; linarith only [hp.ξ_sym_nonneg, hp.ξ_antisym_nonneg]
  set S : ℝ := u + v
  set T : ℝ := p' + q
  have hS_nonneg : 0 ≤ S := by dsimp [S]; linarith only [hu, hv]
  have hT_nonneg : 0 ≤ T := by dsimp [T]; linarith only [hp', hq]
  have hS_le : S ≤ 1 := by dsimp [S, u, v]; linarith only [hp.tp_zero, hp.η₄_nonneg]
  have hT_le : T ≤ 1 := by dsimp [T, p', q]; linarith only [hp.tp_one, hp.ξ₄_nonneg]
  set c_p : ℝ := if 0 < S then Real.sqrt (u / S) else 1
  set s_p : ℝ := if 0 < S then Real.sqrt (v / S) else 0
  set c_m : ℝ := if 0 < T then Real.sqrt (p' / T) else 1
  set s_m : ℝ := if 0 < T then Real.sqrt (q / T) else 0
  have hcp0 : 0 ≤ c_p := by dsimp [c_p]; split_ifs <;> positivity
  have hsp0 : 0 ≤ s_p := by dsimp [s_p]; split_ifs <;> positivity
  have hcm0 : 0 ≤ c_m := by dsimp [c_m]; split_ifs <;> positivity
  have hsm0 : 0 ≤ s_m := by dsimp [s_m]; split_ifs <;> positivity
  have hcp_sq : c_p ^ 2 + s_p ^ 2 = 1 := by
    dsimp [c_p, s_p]
    split_ifs with hS
    · rw [Real.sq_sqrt (div_nonneg hu (le_of_lt hS)),
        Real.sq_sqrt (div_nonneg hv (le_of_lt hS)), ← add_div]
      exact div_self (ne_of_gt hS)
    · norm_num
  have hcm_sq : c_m ^ 2 + s_m ^ 2 = 1 := by
    dsimp [c_m, s_m]
    split_ifs with hT
    · rw [Real.sq_sqrt (div_nonneg hp' (le_of_lt hT)),
        Real.sq_sqrt (div_nonneg hq (le_of_lt hT)), ← add_div]
      exact div_self (ne_of_gt hT)
    · norm_num
  have hu_eq : u = S * c_p ^ 2 := by
    dsimp [c_p]
    split_ifs with hS
    · rw [Real.sq_sqrt (div_nonneg hu (le_of_lt hS)), mul_div_cancel₀ _ (ne_of_gt hS)]
    · have hS0 : S = 0 := le_antisymm (not_lt.mp hS) hS_nonneg
      have hu0 : u = 0 := by dsimp [S] at hS0; linarith only [hS0, hu, hv]
      rw [hS0, hu0]; ring
  have hv_eq : v = S * s_p ^ 2 := by
    dsimp [s_p]
    split_ifs with hS
    · rw [Real.sq_sqrt (div_nonneg hv (le_of_lt hS)), mul_div_cancel₀ _ (ne_of_gt hS)]
    · have hS0 : S = 0 := le_antisymm (not_lt.mp hS) hS_nonneg
      have hv0 : v = 0 := by dsimp [S] at hS0; linarith only [hS0, hu, hv]
      rw [hS0, hv0]; ring
  have hp'_eq : p' = T * c_m ^ 2 := by
    dsimp [c_m]
    split_ifs with hT
    · rw [Real.sq_sqrt (div_nonneg hp' (le_of_lt hT)), mul_div_cancel₀ _ (ne_of_gt hT)]
    · have hT0 : T = 0 := le_antisymm (not_lt.mp hT) hT_nonneg
      have hp'0 : p' = 0 := by dsimp [T] at hT0; linarith only [hT0, hp', hq]
      rw [hT0, hp'0]; ring
  have hq_eq : q = T * s_m ^ 2 := by
    dsimp [s_m]
    split_ifs with hT
    · rw [Real.sq_sqrt (div_nonneg hq (le_of_lt hT)), mul_div_cancel₀ _ (ne_of_gt hT)]
    · have hT0 : T = 0 := le_antisymm (not_lt.mp hT) hT_nonneg
      have hq0 : q = 0 := by dsimp [T] at hT0; linarith only [hT0, hp', hq]
      rw [hT0, hq0]; ring
  set x : ℝ := Real.sqrt S
  set y : ℝ := Real.sqrt T
  have hx0 : 0 ≤ x := Real.sqrt_nonneg _
  have hy0 : 0 ≤ y := Real.sqrt_nonneg _
  have hx1 : x ≤ 1 := by simpa [x] using Real.sqrt_le_sqrt hS_le
  have hy1 : y ≤ 1 := by simpa [y] using Real.sqrt_le_sqrt hT_le
  have hx_sq : x ^ 2 = S := Real.sq_sqrt hS_nonneg
  have hy_sq : y ^ 2 = T := Real.sq_sqrt hT_nonneg
  have huq_eq : Real.sqrt (u * q) = x * y * (c_p * s_m) := by
    rw [hu_eq, hq_eq, show S * c_p ^ 2 * (T * s_m ^ 2) = (x * y * (c_p * s_m)) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, hx_sq, hy_sq]; ring]
    exact Real.sqrt_sq (by positivity)
  have hpv_eq : Real.sqrt (p' * v) = x * y * (c_m * s_p) := by
    rw [hp'_eq, hv_eq, show T * c_m ^ 2 * (S * s_p ^ 2) = (x * y * (c_m * s_p)) ^ 2 by
      rw [mul_pow, mul_pow, mul_pow, hx_sq, hy_sq]; ring]
    exact Real.sqrt_sq (by positivity)
  set R5 : ℝ := (2 - 2 * a₂) / 12
  set Lp : ℝ := 1 + 3 * a₁ + 2 * a₂
  set Lm : ℝ := 1 - 3 * a₁ + 2 * a₂
  set A : ℝ := (Lp / 12) * (1 + c_p ^ 2)
  set B : ℝ := (Lm / 12) * (1 + c_m ^ 2)
  set C : ℝ := (Real.sqrt 2 * (1 - a₂) / 6) * (c_p * s_m + c_m * s_p)
  have hquad_bound :
      Matrix.trace (axisymChoi p * fidelityTargetOp a₁ a₂) ≤
        2 * R5 + A * x ^ 2 + C * (x * y) + B * y ^ 2 := by
    have hbase :
        Matrix.trace (axisymChoi p * fidelityTargetOp a₁ a₂) ≤
          2 * R5 + (Lp / 12) * (S + u) + (Lm / 12) * (T + p') +
            (Real.sqrt 2 * (1 - a₂) / 6) * (Real.sqrt (u * q) + Real.sqrt (p' * v)) :=
      choi_quad_upper_bound a₁ a₂ ha₂_hi p hp
    refine le_trans hbase (le_of_eq ?_)
    rw [huq_eq, hpv_eq, hu_eq, hp'_eq, ← hx_sq, ← hy_sq]
    dsimp [R5, Lp, Lm, A, B, C]
    ring
  have hLp_add_Lm : 0 ≤ Lp + Lm := by
    dsimp [Lp, Lm]; nlinarith only [ha₂_lo, sq_nonneg a₁]
  by_cases hLp : 0 ≤ Lp
  · by_cases hLm : 0 ≤ Lm
    · -- Case 1: `Lp ≥ 0` and `Lm ≥ 0`.
      have h1a₂ : 0 ≤ 1 - a₂ := by linarith only [ha₂_hi]
      have hA0 : 0 ≤ A := by dsimp [A]; positivity
      have hB0 : 0 ≤ B := by dsimp [B]; positivity
      have hC0 : 0 ≤ C := by dsimp [C]; positivity
      have hsp_le : s_p ≤ 1 := by nlinarith only [hcp_sq, sq_nonneg c_p, hsp0]
      have hsm_le : s_m ≤ 1 := by nlinarith only [hcm_sq, sq_nonneg c_m, hsm0]
      refine ⟨Real.arcsin s_p, Real.arcsin s_m, ?_⟩
      have hsin_p : Real.sin (Real.arcsin s_p) = s_p := Real.sin_arcsin (by linarith only [hsp0]) hsp_le
      have hsin_m : Real.sin (Real.arcsin s_m) = s_m := Real.sin_arcsin (by linarith only [hsm0]) hsm_le
      have hcos_p : Real.cos (Real.arcsin s_p) = c_p := by
        rw [Real.cos_arcsin, show 1 - s_p ^ 2 = c_p ^ 2 by linarith only [hcp_sq]]
        exact Real.sqrt_sq hcp0
      have hcos_m : Real.cos (Real.arcsin s_m) = c_m := by
        rw [Real.cos_arcsin, show 1 - s_m ^ 2 = c_m ^ 2 by linarith only [hcm_sq]]
        exact Real.sqrt_sq hcm0
      have hval : avgFidelity a₁ a₂ (Real.arcsin s_p) (Real.arcsin s_m) = 2 * R5 + A + C + B := by
        unfold avgFidelity xPlus xMinus
        rw [Real.cos_two_mul, Real.cos_two_mul, Real.sin_add, hsin_p, hsin_m, hcos_p, hcos_m]
        dsimp [R5, Lp, Lm, A, B, C]
        ring
      rw [hval]
      have hx2 : x ^ 2 ≤ 1 := by nlinarith only [hx0, hx1]
      have hy2 : y ^ 2 ≤ 1 := by nlinarith only [hy0, hy1]
      have hxy : x * y ≤ 1 := by nlinarith only [hx0, hx1, hy0, hy1]
      have h1 : A * x ^ 2 ≤ A := by nlinarith only [hA0, hx2]
      have h2' : C * (x * y) ≤ C := by nlinarith only [hC0, hxy]
      have h3 : B * y ^ 2 ≤ B := by nlinarith only [hB0, hy2]
      linarith only [hquad_bound, h1, h2', h3]
    · -- Case 2: `Lm < 0`, `Lp ≥ 0` -> north-hemisphere PCC `(0, π/2)`.
      have hLm' : Lm < 0 := not_le.mp hLm
      refine ⟨0, Real.pi / 2, le_trans hquad_bound ?_⟩
      exact quad_form_le_pcc_branch a₁ a₂ x y c_p s_p c_m s_m
        ha₁_hi ha₂_lo ha₂_hi hx0 hx1 hy0 hy1 hcp0 hsp0 hcm0 hsm0 hcp_sq hcm_sq hLp hLm'
  · -- Case 3: `Lp < 0`, `Lm ≥ 0` -> south-hemisphere PCC `(π/2, 0)` by symmetry `a₁ ↦ -a₁`.
    have hLp' : Lp < 0 := not_le.mp hLp
    have hLm : 0 ≤ Lm := by linarith only [hLp_add_Lm, hLp']
    refine ⟨Real.pi / 2, 0, le_trans hquad_bound ?_⟩
    have hbranch := quad_form_le_pcc_branch (-a₁) a₂ y x c_m s_m c_p s_p
      (by linarith only [ha₁_lo]) (by nlinarith only [ha₂_lo]) ha₂_hi
      hy0 hy1 hx0 hx1 hcm0 hsm0 hcp0 hsp0 hcm_sq hcp_sq
      (by dsimp [Lm] at hLm; linarith only [hLm])
      (by dsimp [Lp] at hLp'; linarith only [hLp'])
    have hsym : avgFidelity (-a₁) a₂ 0 (Real.pi / 2) = avgFidelity a₁ a₂ (Real.pi / 2) 0 := by
      rw [avgFidelity_zero_pi_div_two, avgFidelity_pi_div_two_zero]; ring
    rw [hsym] at hbranch
    refine le_trans (le_of_eq ?_) hbranch
    dsimp only [R5, Lp, Lm, A, B, C]
    ring

/-- Combined global CPTP upper bound in the interior regime `|Γ| ≤ 1`:
no symmetric phase-independent CPTP cloner can exceed the closed-form optimal fidelity
Eq. (10)–(13) attained by `extremalChoi (optimalAlphaPlus a₁ a₂) (optimalAlphaMinus a₁ a₂)`. -/
theorem choi_fidelity_le_interior_optimal (a₁ a₂ : ℝ)
    (ha₁_lo : -1 ≤ a₁) (ha₁_hi : a₁ ≤ 1)
    (ha₂_lo : (3 * a₁ ^ 2 - 1) / 2 ≤ a₂) (ha₂_hi : a₂ ≤ 1)
    (hx_pos : 0 < xPlus a₁ a₂ * xMinus a₁ a₂)
    (h12a : 0 ≤ 1 + 2 * a₂)
    (hdisc_pos : 0 < omegaDisc a₁ a₂)
    (hG : |gammaParam a₁ a₂| ≤ 1)
    (p : AxisymChoiParams) (hp : IsAxisymCPTP p) :
    Matrix.trace (axisymChoi p * fidelityTargetOp a₁ a₂) ≤
      Matrix.trace (extremalChoi (optimalAlphaPlus a₁ a₂) (optimalAlphaMinus a₁ a₂) *
        fidelityTargetOp a₁ a₂) := by
  obtain ⟨αp, αm, hle⟩ := choi_fidelity_le_optimal_isometry a₁ a₂ ha₁_lo ha₁_hi ha₂_lo ha₂_hi p hp
  have hopt := avgFidelity_optimal_interior a₁ a₂ hx_pos h12a ha₂_hi hdisc_pos hG
  rw [extremalChoi_fidelity_eq_avgFidelity, hopt.2]
  exact le_trans hle (hopt.1 αp αm)

/-! ### Confirmed Erratum in Printed Eq. (25) (Line 752 of arXiv:1007.0780v3) -/

/-- Literal printed Eq. (25) of arXiv:1007.0780v3 (lines 741–756), which misprints entry
`(6, 5)` (1-indexed `(7, 6)`) as `sin² α_+ / 2` instead of `sin² α_- / 2`. -/
noncomputable def printedEq25Choi (αp αm : ℝ) : Matrix (Fin 8) (Fin 8) ℝ :=
  Matrix.of fun i j =>
    if i.1 = 6 ∧ j.1 = 5 then Real.sin αp ^ 2 / 2 else extremalChoi αp αm i j

/-- Confirmed erratum witness for printed Eq. (25) of arXiv:1007.0780v3:
at `α_+ = 0, α_- = π / 2`, entry `(6, 5)` equals `0` whereas entry `(5, 6)` equals `1 / 2`,
so the printed matrix is not symmetric/Hermitian and cannot be a valid Choi matrix. -/
theorem erratum_eq25_non_hermitian :
    printedEq25Choi 0 (Real.pi / 2) 6 5 = 0 ∧
      printedEq25Choi 0 (Real.pi / 2) 5 6 = 1 / 2 ∧
      printedEq25Choi 0 (Real.pi / 2) ≠ (printedEq25Choi 0 (Real.pi / 2))ᵀ := by
  have h65 : printedEq25Choi 0 (Real.pi / 2) 6 5 = 0 := by
    simp [printedEq25Choi]
  have h56 : printedEq25Choi 0 (Real.pi / 2) 5 6 = 1 / 2 := by
    simp [printedEq25Choi, extremalChoi, axisymChoi, extremalChoiParams]
  refine ⟨h65, h56, fun h => ?_⟩
  have hEq : printedEq25Choi 0 (Real.pi / 2) 6 5 = printedEq25Choi 0 (Real.pi / 2) 5 6 := by
    simpa [Matrix.transpose_apply] using congr_fun (congr_fun h 6) 5
  linarith

end QatlibQuantumInformation.Papers.AxisymClone10
