module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Gaussian geometric discord: covariance matrices in standard form

Formalization of the algebraic backbone of Gerardo Adesso, Davide Girolami, *Gaussian geometric
discord*, `arXiv:1110.2532v1` (Int. J. Quantum Inf. 9, 1773 (2011)). No Gaussian-state
infrastructure is available, so the covariance matrices are explicit real matrices and the
hypotheses of the standard form (Eq. (9)) are carried explicitly.

## Main results
1. `stdForm_det`, `margA_det`, `margB_det`, `crossAB_det`: the symplectic invariants of Eq. (9),
   `det Σ_AB = (ab − c²)(ab − d²)`, `det α = a²`, `det β = b²`, `det γ = cd`.
2. `schurComplement_eq_posterior`: at `θ = 0` the posterior covariance `α − γ(β + σ_B)⁻¹γᵀ` of
   Eq. (6) is `diag(a − c²/(b + mλ), a − d²/(b + m/λ))`.
3. `posteriorSum_det`, `statePosterior_det`: the two determinants entering the overlap formula
   Eq. (8) when `θ = 0`.
4. `ggdDist0_eq`: Eq. (8) evaluated at `θ = 0` equals the integrand of Eq. (11).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.GaussGeomQD11

open scoped BigOperators
open Matrix

/-- Eq. (9): two-mode covariance matrix in standard form, in the ordering `(x_A, p_A, x_B, p_B)`. -/
def stdForm (a b c d : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![a, 0, c, 0;
      0, a, 0, d;
      c, 0, b, 0;
      0, d, 0, b]

/-- Eq. (10): seed state of the Gaussian POVM, a rotated squeezed thermal state with "temperature"
`m` and squeezing `lam`. -/
def seed (m lam θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![m * lam * Real.cos θ ^ 2 + (m / lam) * Real.sin θ ^ 2, -(m * (lam ^ 2 - 1) / lam) * Real.cos θ * Real.sin θ;
     -(m * (lam ^ 2 - 1) / lam) * Real.cos θ * Real.sin θ, (m / lam) * Real.cos θ ^ 2 + m * lam * Real.sin θ ^ 2]

/-- Direct sum `s₁ ⊕ s₂` of two single-mode covariance matrices, in the ordering `(A, B)`. -/
def directSum (s₁ s₂ : Matrix (Fin 2) (Fin 2) ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![s₁ 0 0, s₁ 0 1, 0, 0;
      s₁ 1 0, s₁ 1 1, 0, 0;
      0, 0, s₂ 0 0, s₂ 0 1;
      0, 0, s₂ 1 0, s₂ 1 1]

/-- Admissible parameters of a seed state (Eq. (10)): `m ≥ 1`, `lam > 0`, arbitrary angle. -/
structure GpovmParam where
  m : ℝ
  lam : ℝ
  θ : ℝ
  hm : 1 ≤ m
  hlam : 0 < lam

instance : Nonempty GpovmParam := ⟨⟨1, 1, 0, le_rfl, one_pos⟩⟩

/-- Marginal covariance `α` of Eq. (9). -/
def margA (a : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![a, a]

/-- Marginal covariance `β` of Eq. (9). -/
def margB (b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![b, b]

/-- Correlation block `γ` of Eq. (9). -/
def crossAB (c d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := diagonal ![c, d]

theorem margA_det (a : ℝ) : (margA a).det = a ^ 2 := by simp [margA, Matrix.det_diagonal, pow_two]

theorem margB_det (b : ℝ) : (margB b).det = b ^ 2 := by simp [margB, Matrix.det_diagonal, pow_two]

theorem crossAB_det (c d : ℝ) : (crossAB c d).det = c * d := by
  simp [crossAB, Matrix.det_diagonal]

/-- Reordering `(x_A, x_B, p_A, p_B) ≃ (x_A, p_A, x_B, p_B)`: `inl i ↦ 2i`, `inr i ↦ 2i + 1`. -/
def ggqSplit : Fin 2 ⊕ Fin 2 ≃ Fin 4 where
  toFun := Sum.elim (fun i => if i = 0 then 0 else 2) (fun i => if i = 0 then 1 else 3)
  invFun j := if j.val % 2 = 0 then Sum.inl (if j.val / 2 = 0 then 0 else 1)
    else Sum.inr (if j.val / 2 = 0 then 0 else 1)
  left_inv := by rintro (i | i) <;> fin_cases i <;> simp
  right_inv := by intro j; fin_cases j <;> simp

@[simp] theorem ggqSplit_inl_zero : ggqSplit (Sum.inl 0) = 0 := rfl

@[simp] theorem ggqSplit_inl_one : ggqSplit (Sum.inl 1) = 2 := rfl

@[simp] theorem ggqSplit_inr_zero : ggqSplit (Sum.inr 0) = 1 := rfl

@[simp] theorem ggqSplit_inr_one : ggqSplit (Sum.inr 1) = 3 := rfl

/-- In the reordered basis the standard form splits into the two blocks
`[[a, c], [c, b]]` and `[[a, d], [d, b]]`. -/
theorem stdForm_submatrix (a b c d : ℝ) :
    (stdForm a b c d).submatrix ggqSplit ggqSplit =
      Matrix.fromBlocks !![a, c; c, b] 0 0 !![a, d; d, b] := by
  ext i j
  cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, stdForm]

/-- Eq. (9): `det Σ_AB = (ab − c²)(ab − d²)`. -/
theorem stdForm_det (a b c d : ℝ) :
    (stdForm a b c d).det = (a * b - c ^ 2) * (a * b - d ^ 2) := by
  rw [← Matrix.det_submatrix_equiv_self ggqSplit (stdForm a b c d), stdForm_submatrix,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  ring

/-- At `θ = 0` the seed state is diagonal: `diag(mλ, m/λ)`. -/
theorem seed_zero (m lam : ℝ) : seed m lam 0 = diagonal ![m * lam, m / lam] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [seed]

/-- Posterior covariance of Eq. (6) at `θ = 0`. -/
def posterior (a b c d m lam : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  diagonal ![a - c ^ 2 / (b + m * lam), a - d ^ 2 / (b + m / lam)]

/-- Eq. (6) at `θ = 0`: `σ_A = α − γ(β + σ_B)⁻¹γᵀ` is the Schur complement. -/
theorem schurComplement_eq_posterior (a b c d m lam : ℝ) (h₁ : b + m * lam ≠ 0)
    (h₂ : b + m / lam ≠ 0) :
    margA a - crossAB c d * (margB b + seed m lam 0)⁻¹ * (crossAB c d)ᵀ =
      posterior a b c d m lam := by
  have hb : margB b + seed m lam 0 = diagonal ![b + m * lam, b + m / lam] := by
    rw [seed_zero]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [margB]
  have hinv : (diagonal ![(b + m * lam)⁻¹, (b + m / lam)⁻¹]) * diagonal ![b + m * lam, b + m / lam]
      = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, h₁, h₂]
  rw [hb, Matrix.inv_eq_left_inv hinv]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [margA, crossAB, posterior, Matrix.sub_apply, div_eq_mul_inv, mul_comm, pow_two] <;> ring

/-- The direct sum of the posterior covariance and the seed state, at `θ = 0`. -/
theorem directSum_posterior_seed (a b c d m lam : ℝ) :
    directSum (posterior a b c d m lam) (seed m lam 0) =
      diagonal ![a - c ^ 2 / (b + m * lam), a - d ^ 2 / (b + m / lam), m * lam, m / lam] := by
  rw [seed_zero]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [directSum, posterior]

/-- `A = a(b + λm) − c²` of Eq. (11). -/
def ggdA (a b c m lam : ℝ) : ℝ := a * (b + lam * m) - c ^ 2

/-- `B = a(bλ + m) − d²λ` of Eq. (11). -/
def ggdB (a b d m lam : ℝ) : ℝ := a * (b * lam + m) - d ^ 2 * lam

/-- Integrand of Eq. (11). -/
def ggdF (a b c d m lam : ℝ) : ℝ :=
  1 / Real.sqrt (m ^ 2 * ggdA a b c m lam * ggdB a b d m lam / ((b * lam + m) * (b + lam * m)))
    - 4 / Real.sqrt (ggdA a b c m lam * ggdB a b d m lam / lam)
    + 1 / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2))

/-- `det(σ_A ⊕ σ_B)` at `θ = 0`, Eq. (8). -/
theorem posteriorSum_det (a b c d m lam : ℝ) (hlam : lam ≠ 0) (h₁ : b + m * lam ≠ 0)
    (h₃ : b * lam + m ≠ 0) :
    (directSum (posterior a b c d m lam) (seed m lam 0)).det =
      m ^ 2 * ggdA a b c m lam * ggdB a b d m lam / ((b * lam + m) * (b + lam * m)) := by
  rw [directSum_posterior_seed, Matrix.det_diagonal, Fin.prod_univ_four]
  simp
  unfold ggdA ggdB
  have h₃' : m + b * lam ≠ 0 := fun h => h₃ (by linarith [h])
  field_simp

/-- In the reordered basis `Σ + σ_A ⊕ σ_B` (at `θ = 0`) is block diagonal. -/
theorem statePosterior_submatrix (a b c d m lam : ℝ) :
    (stdForm a b c d + directSum (posterior a b c d m lam) (seed m lam 0)).submatrix
        ggqSplit ggqSplit =
      Matrix.fromBlocks
        !![2 * a - c ^ 2 / (b + m * lam), c; c, b + m * lam] 0 0
        !![2 * a - d ^ 2 / (b + m / lam), d; d, b + m / lam] := by
  ext i j
  cases i <;> cases j <;> rename_i i j <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.submatrix_apply, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.add_apply, stdForm,
      directSum_posterior_seed] <;> ring

/-- `det(Σ + σ_A ⊕ σ_B)` at `θ = 0`, Eq. (8). -/
theorem statePosterior_det (a b c d m lam : ℝ) (hlam : lam ≠ 0) (h₁ : b + m * lam ≠ 0)
    (h₃ : b * lam + m ≠ 0) :
    (stdForm a b c d + directSum (posterior a b c d m lam) (seed m lam 0)).det =
      4 * ggdA a b c m lam * ggdB a b d m lam / lam := by
  rw [← Matrix.det_submatrix_equiv_self ggqSplit _, statePosterior_submatrix,
    Matrix.det_fromBlocks_zero₂₁, Matrix.det_fin_two_of, Matrix.det_fin_two_of]
  unfold ggdA ggdB
  field_simp
  ring

/-- `det[(Σ + σ_A ⊕ σ_B)/2]` at `θ = 0`, Eq. (8). -/
theorem halfStatePosterior_det (a b c d m lam : ℝ) (hlam : lam ≠ 0) (h₁ : b + m * lam ≠ 0)
    (h₃ : b * lam + m ≠ 0) :
    ((2⁻¹ : ℝ) • (stdForm a b c d + directSum (posterior a b c d m lam) (seed m lam 0))).det =
      ggdA a b c m lam * ggdB a b d m lam / (4 * lam) := by
  rw [Matrix.det_smul, statePosterior_det _ _ _ _ _ _ hlam h₁ h₃, Fintype.card_fin]
  field_simp
  ring

/-- Eq. (8) evaluated on the seed state with `θ = 0`. -/
def ggdDist0 (a b c d m lam : ℝ) : ℝ :=
  1 / Real.sqrt (stdForm a b c d).det
    + 1 / Real.sqrt (directSum (posterior a b c d m lam) (seed m lam 0)).det
    - 2 / Real.sqrt ((2⁻¹ : ℝ) • (stdForm a b c d +
      directSum (posterior a b c d m lam) (seed m lam 0))).det

/-- Eq. (8) at `θ = 0` reduces to the integrand of Eq. (11) (on the physical domain, where all
radicands are positive). -/
theorem ggdDist0_eq (a b c d m lam : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2)
    (hQ : 0 < a * b - d ^ 2) (hm : 0 < m) (hlam : 0 < lam) :
    ggdDist0 a b c d m lam = ggdF a b c d m lam := by
  have halm : 0 < a * (lam * m) := mul_pos ha (mul_pos hlam hm)
  have hA : 0 < ggdA a b c m lam := by
    rw [ggdA]; nlinarith
  have hB : 0 < ggdB a b d m lam := by
    rw [ggdB]; nlinarith [mul_pos hlam hQ, mul_pos ha hm]
  have h₁ : b + m * lam ≠ 0 := ne_of_gt (by positivity)
  have hZ : 0 ≤ ggdA a b c m lam * ggdB a b d m lam / lam := by positivity
  have h₃ : b * lam + m ≠ 0 := ne_of_gt (by positivity)
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    have h := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at h
    exact h
  rw [ggdDist0, ggdF, stdForm_det, posteriorSum_det _ _ _ _ _ _ hlam.ne' h₁ h₃,
    halfStatePosterior_det _ _ _ _ _ _ hlam.ne' h₁ h₃, show ggdA a b c m lam * ggdB a b d m lam / (4 * lam)
      = (ggdA a b c m lam * ggdB a b d m lam / lam) / 4 from by ring,
    Real.sqrt_div hZ, h4]
  ring
