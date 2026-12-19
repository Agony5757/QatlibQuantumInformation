module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import QatlibQuantumInformation.Papers.DiscordRobust09.ChannelDynamics
public import QatlibQuantumInformation.Papers.DiscordRobust09.DephasingDiscordAndRobustness
public import QatlibQuantumInformation.Papers.XStateDiscord11.RealXStateTheorem

@[expose] public section

/-!
# The matrix `Q_ρ = R_ρ η R_ρᵀ` and the equation `det(Q_ρ − qη) = 0`

Formalization of the correlation-matrix construction and Examples 1 and 3 of Sixia Yu, Chengjie
Zhang, Qing Chen, C. H. Oh, *Tight bounds for the quantum discord*, `arXiv:1102.1301v2`
(left column of p. 2, Examples 1 and 3 on p. 3).

## Main results
1. `corr4_xState` and `qMat_xState`: for a real `X`-state `ρ_X` the correlation matrix
   `[R]_{μν} = ⟨σ_μ ⊗ σ_ν⟩` has `R₀₃ = ρ₀₀ + ρ₁₁ - ρ₂₂ - ρ₃₃`, `R₃₀ = ρ₀₀ - ρ₁₁ + ρ₂₂ - ρ₃₃`,
   `R₁₁ = 2(ρ₀₃ + ρ₁₂)`, `R₂₂ = 2(ρ₁₂ - ρ₀₃)`, `R₃₃ = ρ₀₀ - ρ₁₁ - ρ₂₂ + ρ₃₃`, and
   `Q_ρ = R η Rᵀ`.
2. `det_qMat_xState`: for a real `X`-state the four solutions of `det(Q_ρ − qη) = 0` are
   `s₁², s₂²` and `4(√(ρ₀₀ρ₃₃) ± √(ρ₁₁ρ₂₂))²` (Example 3).
3. `qMat_bellDiag` and `det_qMat_bellDiag`: for a Bell-diagonal state `ρ_BS` one has
   `Q_ρ = diag(1, -c₁², -c₂², -c₃²)` and the solutions of `det(Q_ρ − qη) = 0` are
   `1, c₁², c₂², c₃²` with `c_i² ≤ 1`, so `q₂(ρ_BS) = max c_i²` (Example 1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.TightQDBound11

open scoped BigOperators ComplexOrder Matrix Kronecker

open QatlibQuantumInformation.Papers.DiscordRobust09 QatlibQuantumInformation.Papers.XStateDiscord11

/-! ## Pauli correlations, `η` and `Q_ρ` -/

/-- Pauli operators with the identity in position `0`. -/
def pauli4 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![1, 0], ![0, 1]]
  | 1 => pauliX
  | 2 => pauliY
  | 3 => pauliZ

/-- `η = diag(1, -1, -1, -1)`. -/
def eta4 : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal ![1, -1, -1, -1]

/-- Correlation matrix `[R_ρ]_{μν} = ⟨σ_μ ⊗ σ_ν⟩_ρ` (p. 2, left column). -/
def corr4 (ρ : MState (Fin 2 × Fin 2)) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun μ ν => ((pauli4 μ ⊗ₖ pauli4 ν) * ρ.m).trace.re

/-- `Q_ρ = R_ρ η R_ρᵀ` (two-qubit case, p. 2, left column). -/
def qMat (ρ : MState (Fin 2 × Fin 2)) : Matrix (Fin 4) (Fin 4) ℝ :=
  corr4 ρ * eta4 * (corr4 ρ)ᵀ

/-- Correlation matrix of a real `X`-state with entries `a = ρ₀₀`, `b = ρ₁₁`, `c = ρ₂₂`,
`d = ρ₃₃`, `r = ρ₀₃`, `s = ρ₁₂` (all real), in the notation of Example 3:
`[R]₃₀ = x = ⟨σ_z ⊗ 1⟩ = a + b - c - d`, `[R]₀₃ = y = ⟨1 ⊗ σ_z⟩ = a - b + c - d`,
`[R]₁₁ = s₁ = ⟨σ_x ⊗ σ_x⟩ = 2(r + s)`, `[R]₂₂ = s₂ = ⟨σ_y ⊗ σ_y⟩ = 2(s - r)`,
`[R]₃₃ = s₃ = ⟨σ_z ⊗ σ_z⟩ = a - b - c + d`. -/
def xCorr (a b c d r s : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  ![![1, 0, 0, a - b + c - d],
    ![0, 2 * (r + s), 0, 0],
    ![0, 0, 2 * (s - r), 0],
    ![a + b - c - d, 0, 0, a - b - c + d]]

set_option maxHeartbeats 1600000 in
/-- The correlation matrix of a real `X`-state. -/
theorem corr4_xState (a b c d r s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (htr : a + b + c + d = 1) (hr : r ^ 2 ≤ a * d) (hs : s ^ 2 ≤ b * c) :
    corr4 (xStateMState a b c d r s ha hb hc hd htr hr hs) = xCorr a b c d r s := by
  have hm : ∀ p q, (xStateMState a b c d r s ha hb hc hd htr hr hs).m p q =
      (xStateMat a b c d r s : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) p q := fun p q => rfl
  ext μ ν
  show (((pauli4 μ ⊗ₖ pauli4 ν) * (xStateMState a b c d r s ha hb hc hd htr hr hs).m).trace).re =
    xCorr a b c d r s μ ν
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [ Matrix.kroneckerMap_apply,
    pauli4, pauliX,
    pauliY, pauliZ,
    hm, xStateMat,
    xCorr, Fintype.sum_prod_type,
    Fin.sum_univ_two,
    Fin.isValue,
    Complex.ofReal_re,
    Complex.ofReal_im,
    Complex.mul_re,
    Complex.mul_im,
    Complex.add_re,
    zero_add,
    add_zero,
    mul_zero]
  fin_cases μ <;> fin_cases ν <;>
    (norm_num [Complex.I_re, Complex.I_im, Complex.neg_re, Complex.neg_im]; try linarith)

/-- `Q_ρ` of a real `X`-state. -/
theorem qMat_xState (a b c d r s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (htr : a + b + c + d = 1) (hr : r ^ 2 ≤ a * d) (hs : s ^ 2 ≤ b * c) :
    qMat (xStateMState a b c d r s ha hb hc hd htr hr hs) =
      xCorr a b c d r s * eta4 * (xCorr a b c d r s)ᵀ := by
  rw [qMat, corr4_xState a b c d r s ha hb hc hd htr hr hs]

/-! ## A sparse `4 × 4` determinant -/

/-- Determinant of a `4 × 4` matrix whose only off-diagonal entries may sit in the `(0, 3)` and
`(3, 0)` positions. -/
lemma det_fin_four_sparse {R : Type} [CommRing R] (A : Matrix (Fin 4) (Fin 4) R)
    (h10 : A 1 0 = 0) (h12 : A 1 2 = 0) (h13 : A 1 3 = 0)
    (h20 : A 2 0 = 0) (h23 : A 2 3 = 0) :
    A.det = A 1 1 * A 2 2 * (A 0 0 * A 3 3 - A 0 3 * A 3 0) := by
  have hB10 : (A.submatrix (Fin.succAbove 1) (Fin.succAbove 1)) 1 0 = 0 := h20
  have hB12 : (A.submatrix (Fin.succAbove 1) (Fin.succAbove 1)) 1 2 = 0 := h23
  have hB11 : (A.submatrix (Fin.succAbove 1) (Fin.succAbove 1)) 1 1 = A 2 2 := rfl
  have hB00 : (A.submatrix (Fin.succAbove 1) (Fin.succAbove 1)).submatrix
      (Fin.succAbove 1) (Fin.succAbove 1) 0 0 = A 0 0 := rfl
  have hB03 : (A.submatrix (Fin.succAbove 1) (Fin.succAbove 1)).submatrix
      (Fin.succAbove 1) (Fin.succAbove 1) 0 1 = A 0 3 := rfl
  have hB30 : (A.submatrix (Fin.succAbove 1) (Fin.succAbove 1)).submatrix
      (Fin.succAbove 1) (Fin.succAbove 1) 1 0 = A 3 0 := rfl
  have hB33 : (A.submatrix (Fin.succAbove 1) (Fin.succAbove 1)).submatrix
      (Fin.succAbove 1) (Fin.succAbove 1) 1 1 = A 3 3 := rfl
  simp only [ Matrix.det_succ_row A 1,
    Fin.sum_univ_four,
    h10, h12,
    h13, mul_zero,
    zero_mul,
    add_zero,
    zero_add,
    Fin.isValue]
  simp only [ Matrix.det_succ_row (A.submatrix (Fin.succAbove 1) (Fin.succAbove 1)) 1,
    Fin.sum_univ_three,
    hB10, hB12,
    mul_zero,
    zero_mul,
    add_zero,
    zero_add,
    Fin.isValue]
  rw [Matrix.det_fin_two, hB11, hB00, hB03, hB30, hB33]
  norm_num
  ring

/-- The two nontrivial solutions `4(√(ad) ± √(bc))²` of Example 3. -/
def qPlus (a b c d : ℝ) : ℝ := 4 * (Real.sqrt (a * d) + Real.sqrt (b * c)) ^ 2

def qMinus (a b c d : ℝ) : ℝ := 4 * (Real.sqrt (a * d) - Real.sqrt (b * c)) ^ 2

lemma qPlus_add_qMinus {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    qPlus a b c d + qMinus a b c d = 8 * (a * d + b * c) := by
  have h1 : Real.sqrt (a * d) ^ 2 = a * d := Real.sq_sqrt (mul_nonneg ha hd)
  have h2 : Real.sqrt (b * c) ^ 2 = b * c := Real.sq_sqrt (mul_nonneg hb hc)
  unfold qPlus qMinus
  linear_combination 8 * h1 + 8 * h2

lemma qPlus_mul_qMinus {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    qPlus a b c d * qMinus a b c d = 16 * (a * d - b * c) ^ 2 := by
  have h1 : Real.sqrt (a * d) ^ 2 = a * d := Real.sq_sqrt (mul_nonneg ha hd)
  have h2 : Real.sqrt (b * c) ^ 2 = b * c := Real.sq_sqrt (mul_nonneg hb hc)
  unfold qPlus qMinus
  linear_combination
    16 * (Real.sqrt (a * d) ^ 2 - Real.sqrt (b * c) ^ 2 + (a * d - b * c)) * h1 -
    16 * (Real.sqrt (a * d) ^ 2 - Real.sqrt (b * c) ^ 2 + (a * d - b * c)) * h2

/-- The characteristic block of `Q_ρ − qη` for a real `X`-state factors as `-(q - q₊)(q - q₋)`. -/
lemma xState_block_factor {a b c d : ℝ} (htr : a + b + c + d = 1) (q : ℝ) :
    (1 - (a - b + c - d) ^ 2 - q) * ((a + b - c - d) ^ 2 - (a - b - c + d) ^ 2 + q) -
        ((a + b - c - d) - (a - b + c - d) * (a - b - c + d)) *
          ((a + b - c - d) - (a - b + c - d) * (a - b - c + d)) =
      -(q ^ 2 - 8 * (a * d + b * c) * q + 16 * (a * d - b * c) ^ 2) := by
  have e1 : 1 - (a - b + c - d) = 2 * (b + d) := by linarith
  have e2 : 1 + (a - b + c - d) = 2 * (a + c) := by linarith
  have hA : 1 - (a - b + c - d) ^ 2 = 4 * (b + d) * (a + c) := by
    have h : 1 - (a - b + c - d) ^ 2 =
        (1 - (a - b + c - d)) * (1 + (a - b + c - d)) := by ring
    rw [h, e1, e2]
    ring
  have hB : (a + b - c - d) ^ 2 - (a - b - c + d) ^ 2 = 4 * (b - d) * (a - c) := by ring
  have hC : (a + b - c - d) - (a - b + c - d) * (a - b - c + d) = 4 * (a * b - c * d) := by
    linear_combination -(a + b - c - d) * htr
  have hD : (b + d) * (a - c) - (a + c) * (b - d) = 2 * (a * d - b * c) := by ring
  have hE : 4 * (b + d) * (a + c) * (4 * (b - d) * (a - c)) -
      (4 * (a * b - c * d)) * (4 * (a * b - c * d)) =
      -4 * ((b + d) * (a - c) - (a + c) * (b - d)) *
        ((b + d) * (a - c) - (a + c) * (b - d)) := by ring
  have hexp : (1 - (a - b + c - d) ^ 2 - q) * ((a + b - c - d) ^ 2 - (a - b - c + d) ^ 2 + q) -
      ((a + b - c - d) - (a - b + c - d) * (a - b - c + d)) *
        ((a + b - c - d) - (a - b + c - d) * (a - b - c + d)) =
      -q ^ 2 + q * ((1 - (a - b + c - d) ^ 2) - ((a + b - c - d) ^ 2 - (a - b - c + d) ^ 2)) +
        ((1 - (a - b + c - d) ^ 2) * ((a + b - c - d) ^ 2 - (a - b - c + d) ^ 2) -
          ((a + b - c - d) - (a - b + c - d) * (a - b - c + d)) *
            ((a + b - c - d) - (a - b + c - d) * (a - b - c + d))) := by ring
  rw [hexp, hA, hB, hC, hE, hD]
  ring

/-- **Example 3**. For a real `X`-state the characteristic equation reads
`det(Q_ρ − qη) = -(q - s₁²)(q - s₂²)(q - q₊)(q - q₋)` with
`q± = 4(√(ρ₀₀ρ₃₃) ± √(ρ₁₁ρ₂₂))²`, `s₁ = 2(ρ₀₃ + ρ₁₂)`, `s₂ = 2(ρ₁₂ - ρ₀₃)`. -/
theorem det_qMat_xState (a b c d r s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (htr : a + b + c + d = 1) (hr : r ^ 2 ≤ a * d) (hs : s ^ 2 ≤ b * c) (q : ℝ) :
    (qMat (xStateMState a b c d r s ha hb hc hd htr hr hs) - q • eta4).det =
      -(q - (2 * (r + s)) ^ 2) * (q - (2 * (s - r)) ^ 2) * (q - qPlus a b c d) *
        (q - qMinus a b c d) := by
  rw [qMat_xState a b c d r s ha hb hc hd htr hr hs]
  have hB : xCorr a b c d r s * eta4 * (xCorr a b c d r s)ᵀ - q • eta4 =
      ![![1 - (a - b + c - d) ^ 2 - q, 0, 0,
          (a + b - c - d) - (a - b + c - d) * (a - b - c + d)],
        ![0, q - (2 * (r + s)) ^ 2, 0, 0],
        ![0, 0, q - (2 * (s - r)) ^ 2, 0],
        ![(a + b - c - d) - (a - b + c - d) * (a - b - c + d), 0, 0,
          (a + b - c - d) ^ 2 - (a - b - c + d) ^ 2 + q]] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ xCorr,
        eta4,
        Matrix.mul_apply,
        Fin.sum_univ_four,
        Matrix.transpose_apply,
        Matrix.sub_apply,
        Matrix.smul_apply,
        Matrix.diagonal_apply,
        Fin.isValue,
        Fin.reduceEq,
        Matrix.cons_val_zero,
        Matrix.cons_val_one] <;> ring
  rw [hB, det_fin_four_sparse _ (by simp) (by simp) (by simp) (by simp) (by simp)]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  rw [xState_block_factor htr q]
  have hs := qPlus_add_qMinus ha hb hc hd
  have hp := qPlus_mul_qMinus ha hb hc hd
  linear_combination -(q - (2 * (r + s)) ^ 2) * (q - (2 * (s - r)) ^ 2) * q * hs +
    (q - (2 * (r + s)) ^ 2) * (q - (2 * (s - r)) ^ 2) * hp

/-- The solutions of `det(Q_ρ − qη) = 0` for a real `X`-state are exactly
`s₁², s₂², q₊, q₋` (Example 3). -/
theorem det_qMat_xState_eq_zero_iff (a b c d r s : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hd : 0 ≤ d) (htr : a + b + c + d = 1) (hr : r ^ 2 ≤ a * d) (hs : s ^ 2 ≤ b * c) (q : ℝ) :
    (qMat (xStateMState a b c d r s ha hb hc hd htr hr hs) - q • eta4).det = 0 ↔
      q = (2 * (r + s)) ^ 2 ∨ q = (2 * (s - r)) ^ 2 ∨ q = qPlus a b c d ∨ q = qMinus a b c d := by
  rw [det_qMat_xState a b c d r s ha hb hc hd htr hr hs]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (sub_eq_zero.mp (neg_eq_zero.mp h))
        · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
    · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h)))
  · rintro (rfl | rfl | rfl | rfl) <;> ring

/-! ## Bell-diagonal states (Example 1) -/

/-- For a Bell-diagonal state `ρ_BS = (1/4)∑ c_μ σ_μ ⊗ σ_μ` the correlation matrix is
`diag(1, c₁, c₂, c₃)` and `Q_ρ = diag(1, -c₁², -c₂², -c₃²)`. -/
theorem qMat_bellDiag (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    qMat (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) = Matrix.diagonal ![1, -c₁ ^ 2, -c₂ ^ 2, -c₃ ^ 2] := by
  have hc3 : 0 ≤ 1 + c₃ := by linarith
  have hm3 : 0 ≤ 1 - c₃ := by linarith
  have hu : |c₁ - c₂| ≤ 1 + c₃ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hv : |c₁ + c₂| ≤ 1 - c₃ := abs_le.mpr ⟨by linarith, by linarith⟩
  have hu2 : (c₁ - c₂) ^ 2 ≤ (1 + c₃) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hu 2
  have hv2 : (c₁ + c₂) ^ 2 ≤ (1 - c₃) ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hv 2
  have h16 : (0 : ℝ) ≤ 4 ^ 2 := by norm_num
  have h4 : (4 : ℝ) ^ 2 = 16 := by norm_num
  have hr : ((c₁ - c₂) / 4 : ℝ) ^ 2 ≤ ((1 + c₃) / 4) * ((1 + c₃) / 4) := by
    have h1' : ((1 + c₃) / 4 : ℝ) * ((1 + c₃) / 4) = (1 + c₃) ^ 2 / 16 := by ring
    rw [div_pow, h1', h4]
    have h := div_le_div_of_nonneg_right hu2 h16
    rw [h4] at h
    exact h
  have hs : ((c₁ + c₂) / 4 : ℝ) ^ 2 ≤ ((1 - c₃) / 4) * ((1 - c₃) / 4) := by
    have h1' : ((1 - c₃) / 4 : ℝ) * ((1 - c₃) / 4) = (1 - c₃) ^ 2 / 16 := by ring
    rw [div_pow, h1', h4]
    have h := div_le_div_of_nonneg_right hv2 h16
    rw [h4] at h
    exact h
  have ha : 0 ≤ (1 + c₃) / 4 := by linarith
  have hb : 0 ≤ (1 - c₃) / 4 := by linarith
  have htr : (1 + c₃) / 4 + (1 - c₃) / 4 + (1 - c₃) / 4 + (1 + c₃) / 4 = 1 := by ring
  have hm : (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3).m =
      xStateMat ((1 + c₃) / 4) ((1 - c₃) / 4) ((1 - c₃) / 4) ((1 + c₃) / 4)
        ((c₁ - c₂) / 4) ((c₁ + c₂) / 4) := bellDiagState_m c₁ c₂ c₃ h0 h1 h2 h3
  have hcorr : corr4 (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) =
      corr4 (xStateMState ((1 + c₃) / 4) ((1 - c₃) / 4) ((1 - c₃) / 4) ((1 + c₃) / 4)
        ((c₁ - c₂) / 4) ((c₁ + c₂) / 4) ha hb hb ha htr hr hs) := by
    unfold corr4
    rw [hm, xStateMState_m]
  rw [qMat, hcorr, corr4_xState ((1 + c₃) / 4) ((1 - c₃) / 4) ((1 - c₃) / 4) ((1 + c₃) / 4)
    ((c₁ - c₂) / 4) ((c₁ + c₂) / 4) ha hb hb ha htr hr hs]
  have hR : xCorr ((1 + c₃) / 4) ((1 - c₃) / 4) ((1 - c₃) / 4) ((1 + c₃) / 4)
      ((c₁ - c₂) / 4) ((c₁ + c₂) / 4) = Matrix.diagonal ![1, c₁, c₂, c₃] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ xCorr,
        Matrix.cons_val_zero,
        Matrix.cons_val_one,
        Matrix.cons_val_two,
        Matrix.cons_val_three,
        Matrix.head_cons,
        Matrix.tail_cons] <;> ring
  rw [hR, show eta4 = Matrix.diagonal ![1, -1, -1, -1] from rfl, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [ Matrix.cons_val_zero,
      Matrix.cons_val_one,
      Matrix.cons_val_two,
      Matrix.cons_val_three,
      Matrix.head_cons,
      Matrix.tail_cons,
      Fin.isValue,
      Fin.reduceEq] <;> ring

/-- For a Bell-diagonal state `det(Q_ρ − qη) = (1 - q)(q - c₁²)(q - c₂²)(q - c₃²)` (Example 1). -/
theorem det_qMat_bellDiag (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) (q : ℝ) :
    (qMat (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) - q • eta4).det =
      (1 - q) * (q - c₁ ^ 2) * (q - c₂ ^ 2) * (q - c₃ ^ 2) := by
  rw [qMat_bellDiag c₁ c₂ c₃ h0 h1 h2 h3, show eta4 = Matrix.diagonal ![1, -1, -1, -1] from rfl,
    ← Matrix.diagonal_smul]
  have hd : Matrix.diagonal ![1, -c₁ ^ 2, -c₂ ^ 2, -c₃ ^ 2] -
      Matrix.diagonal (q • ![1, -1, -1, -1] : Fin 4 → ℝ) =
      Matrix.diagonal (![1, -c₁ ^ 2, -c₂ ^ 2, -c₃ ^ 2] - q • ![1, -1, -1, -1]) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [ Matrix.cons_val_zero,
        Matrix.cons_val_one,
        Matrix.cons_val_two,
        Matrix.cons_val_three,
        Matrix.head_cons,
        Matrix.tail_cons,
        Fin.isValue,
        Fin.reduceEq]
  rw [hd, Matrix.det_diagonal, Fin.prod_univ_four]
  simp [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons]
  ring

/-- The solutions of `det(Q_ρ − qη) = 0` for a Bell-diagonal state are exactly
`1, c₁², c₂², c₃²`, each `c_i² ≤ 1`; hence `q₂(ρ_BS) = max c_i²` (Example 1). -/
theorem det_qMat_bellDiag_eq_zero_iff (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) (q : ℝ) :
    (qMat (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) - q • eta4).det = 0 ↔
      q = 1 ∨ q = c₁ ^ 2 ∨ q = c₂ ^ 2 ∨ q = c₃ ^ 2 := by
  rw [det_qMat_bellDiag c₁ c₂ c₃ h0 h1 h2 h3]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with h | h
    · rcases mul_eq_zero.mp h with h | h
      · rcases mul_eq_zero.mp h with h | h
        · exact Or.inl (sub_eq_zero.mp h).symm
        · exact Or.inr (Or.inl (sub_eq_zero.mp h))
      · exact Or.inr (Or.inr (Or.inl (sub_eq_zero.mp h)))
    · exact Or.inr (Or.inr (Or.inr (sub_eq_zero.mp h)))
  · rintro (rfl | rfl | rfl | rfl) <;> ring

/-- Every Bell coefficient obeys `|c_i| ≤ 1`, so `c_i² ≤ 1` and `1` is the largest solution of
`det(Q_ρ − qη) = 0`; the second largest one is `q₂(ρ_BS) = max c_i²` (Example 1). -/
lemma bellCoeff_sq_le_one (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    c₁ ^ 2 ≤ 1 ∧ c₂ ^ 2 ≤ 1 ∧ c₃ ^ 2 ≤ 1 := by
  have h1' : |c₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h2' : |c₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have h3' : |c₃| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have e1 : |c₁| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg c₁) h1' 2
  have e2 : |c₂| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg c₂) h2' 2
  have e3 : |c₃| ^ 2 ≤ 1 ^ 2 := pow_le_pow_left₀ (abs_nonneg c₃) h3' 2
  rw [sq_abs, one_pow] at e1 e2 e3
  exact ⟨e1, e2, e3⟩

end QatlibQuantumInformation.Papers.TightQDBound11
