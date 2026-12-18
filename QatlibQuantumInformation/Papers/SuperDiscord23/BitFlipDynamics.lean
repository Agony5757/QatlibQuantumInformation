module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import QatlibQuantumInformation.Papers.SuperDiscord23.BoundsAndExamples

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Bit-flip channel dynamics, Werner difference `T(c, γ)`, and erratum `e006`

Section 3 formalization and errata audit for Jianming Zhou, Xiaoli Hu, and Naihuan Jing,
*On super quantum discord for high-dimensional bipartite state*, arXiv:2312.13664v2.

Main results:
1. **Bit-flip / phase-damping Kraus channel and repaired Theorem 3.1 (`c006`, `s008`)**:
   Defines the Kraus operators `E₀ = √γ P₀₁ + (I - P₀₁)`, `E₁ = √(1 - γ) σ₁` (Eq. (3.1)),
   proves Kraus completeness `E₀† E₀ + E₁† E₁ = I` (Eq. (3.2)), exact channel action
   `(c₁, c₂, c₃) ↦ (c₁, (2γ - 1) c₂, (2γ - 1) c₃)` (Eq. (3.5)), positivity preservation,
   exact local-unitary invariance of `I_bit`, `weakClassicalCorr`, `superQuantumDiscord`, and
   `specialSuperDiscord` at `γ = 0`, and repaired Theorem 3.1 / Eq. (3.7).
2. **Werner difference `T(c, γ)` repair (`c007`, `s009`)**:
   Proves `specialSuperDiscord d x ρ - specialSuperDiscord d x (ε ρ) = (4 / D²) wernerDifference c γ`
   (and exact `superQuantumDiscord 0 x ρ - superQuantumDiscord 0 x (ε ρ) = wernerDifference c γ` at `D = 2`),
   symmetry `T(c, 1 - γ) = T(c, γ)`, endpoints `T(c, 0) = T(c, 1) = 0`, exact repaired derivative
   `∂T/∂γ = c log₂((1 + 3c - 4γc) / (1 - c + 4γc))`, strict increase on `[0, 1/2]`, strict
   decrease on `[1/2, 1]` for every `0 < c ≤ 1`, and global nonnegativity `0 ≤ T(c, γ)` on `[0, 1]²`
   (delivering a valid proof of `SD(ρ) ≥ SD(ε(ρ))`).
3. **Confirmed erratum `e006` (`c007`)**:
   - Eq. (3.10)'s printed denominator `1 - c + 2(2γ - 1)c` equals `-2 < 0` at `c = 1, γ = 0`;
   - For EVERY `0 < c ≤ 1`, `T(c, γ)` is strictly decreasing on `[1/2, 1]` (`deriv < 0` on `(1/2, 1)`
     and `T(c, 1) < T(c, 1/2)`), refuting the paper's `∂T/∂γ ≥ 0` and strict increase on `[0, 1]`;
   - **Example 3 (`c₁ = 0.2, c₂ = 0.35, c₃ = 0.1, γ = 0.9, d = 2`) is refuted**: for EVERY real
     weak-measurement strength `x : ℝ` (including `x = 4`), `0 < superQuantumDiscord 0 x ρ - superQuantumDiscord 0 x (ε ρ)`
     (whereas the paper reports `SD(ρ) - SD(ρ̃) = -0.0180 ≤ 0`).
-/

namespace QatlibQuantumInformation.Papers.SuperDiscord23

noncomputable section

open BigOperators ComplexOrder Matrix Filter Topology
open scoped RealInnerProductSpace InnerProductSpace Kronecker ENNReal NNReal

open QatlibQuantumInformation.Papers.DiscordUpper12

/-! ## Section 5a: Bit-flip channel (Eqs. (3.1)–(3.7)) and repaired Theorem 3.1 (`c006`, `s008`) -/

/-- First Kraus operator `E₀ = √γ P₀₁ + (I - P₀₁)` of the embedded channel (Eq. (3.1)). -/
def bitFlipE0 (d : ℕ) (γ : ℝ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  ((Real.sqrt γ : ℝ) : ℂ) • embProj01 d + embProjComp d

/-- Second Kraus operator `E₁ = √(1 - γ) σ₁` of the embedded channel (Eq. (3.1)). -/
def bitFlipE1 (d : ℕ) (γ : ℝ) : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ :=
  ((Real.sqrt (1 - γ) : ℝ) : ℂ) • embSigma1 d

/-- Local bit-flip channel action `(E₀ ⊗ I) M (E₀† ⊗ I) + (E₁ ⊗ I) M (E₁† ⊗ I)` on subsystem `A`. -/
def bitFlipChannelMat (d : ℕ) (γ : ℝ)
    (M : Matrix (Fin (d + 2) × Fin (d + 2)) (Fin (d + 2) × Fin (d + 2)) ℂ) :
    Matrix (Fin (d + 2) × Fin (d + 2)) (Fin (d + 2) × Fin (d + 2)) ℂ :=
  (bitFlipE0 d γ ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ)) * M *
      (bitFlipE0 d γ ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ))ᴴ +
    (bitFlipE1 d γ ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ)) * M *
      (bitFlipE1 d γ ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ))ᴴ

private lemma embProj_mul_rules (d : ℕ) :
    embProj01 d * embProj01 d = embProj01 d ∧
      embProjComp d * embProjComp d = embProjComp d ∧
      embProj01 d * embProjComp d = 0 ∧
      embProjComp d * embProj01 d = 0 ∧
      embProj01 d * embSigma1 d = embSigma1 d ∧ embSigma1 d * embProj01 d = embSigma1 d ∧
      embProj01 d * embSigma2 d = embSigma2 d ∧ embSigma2 d * embProj01 d = embSigma2 d ∧
      embProj01 d * embSigma3 d = embSigma3 d ∧ embSigma3 d * embProj01 d = embSigma3 d ∧
      embProjComp d * embSigma1 d = 0 ∧ embSigma1 d * embProjComp d = 0 ∧
      embProjComp d * embSigma2 d = 0 ∧ embSigma2 d * embProjComp d = 0 ∧
      embProjComp d * embSigma3 d = 0 ∧ embSigma3 d * embProjComp d = 0 := by
  have h01 : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
    intro h; have := congrArg Fin.val h; simp at this
  have h10 := h01.symm
  have hp2 : embProj01 d * embProj01 d = embProj01 d := by
    unfold embProj01; simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  have hs1L : embProj01 d * embSigma1 d = embSigma1 d := by
    unfold embProj01 embSigma1; simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  have hs1R : embSigma1 d * embProj01 d = embSigma1 d := by
    unfold embProj01 embSigma1; simp [Matrix.add_mul, Matrix.mul_add, h01, h10, add_comm]
  have hs2L : embProj01 d * embSigma2 d = embSigma2 d := by
    unfold embProj01 embSigma2; simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  have hs2R : embSigma2 d * embProj01 d = embSigma2 d := by
    unfold embProj01 embSigma2; simp [Matrix.add_mul, Matrix.mul_add, h01, h10, add_comm]
  have hs3L : embProj01 d * embSigma3 d = embSigma3 d := by
    unfold embProj01 embSigma3; simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  have hs3R : embSigma3 d * embProj01 d = embSigma3 d := by
    unfold embProj01 embSigma3; simp [Matrix.add_mul, Matrix.mul_add, h01, h10]
  refine ⟨hp2, ?_, ?_, ?_, hs1L, hs1R, hs2L, hs2R, hs3L, hs3R, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold embProjComp; simp [Matrix.sub_mul, Matrix.mul_sub, hp2]
  · unfold embProjComp; simp [Matrix.mul_sub, hp2]
  · unfold embProjComp; simp [Matrix.sub_mul, hp2]
  · unfold embProjComp; simp [Matrix.sub_mul, hs1L]
  · unfold embProjComp; simp [Matrix.mul_sub, hs1R]
  · unfold embProjComp; simp [Matrix.sub_mul, hs2L]
  · unfold embProjComp; simp [Matrix.mul_sub, hs2R]
  · unfold embProjComp; simp [Matrix.sub_mul, hs3L]
  · unfold embProjComp; simp [Matrix.mul_sub, hs3R]

private lemma bitFlip_hermitian (d : ℕ) (γ : ℝ) :
    (bitFlipE0 d γ)ᴴ = bitFlipE0 d γ ∧ (bitFlipE1 d γ)ᴴ = bitFlipE1 d γ := by
  have hp : (embProj01 d)ᴴ = embProj01 d := by
    ext a b; rw [Matrix.conjTranspose_apply]; unfold embProj01
    simp only [Matrix.add_apply, Matrix.single_apply]
    by_cases h0 : (0 : Fin (d + 2)) = b ∧ (0 : Fin (d + 2)) = a
    · rcases h0 with ⟨rfl, rfl⟩; simp
    · by_cases h1 : (1 : Fin (d + 2)) = b ∧ (1 : Fin (d + 2)) = a
      · rcases h1 with ⟨rfl, rfl⟩; simp
      · have h0' : ¬((0 : Fin (d + 2)) = a ∧ (0 : Fin (d + 2)) = b) := fun h => h0 ⟨h.2, h.1⟩
        have h1' : ¬((1 : Fin (d + 2)) = a ∧ (1 : Fin (d + 2)) = b) := fun h => h1 ⟨h.2, h.1⟩
        simp [h0, h1, h0', h1']
  have hc : (embProjComp d)ᴴ = embProjComp d := by
    unfold embProjComp; rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hp]
  have hs1 : (embSigma1 d)ᴴ = embSigma1 d := by
    ext a b; rw [Matrix.conjTranspose_apply]; unfold embSigma1
    simp only [Matrix.add_apply, Matrix.single_apply]
    by_cases h01 : (0 : Fin (d + 2)) = b ∧ (1 : Fin (d + 2)) = a
    · rcases h01 with ⟨rfl, rfl⟩; simp [add_comm]
    · by_cases h10 : (1 : Fin (d + 2)) = b ∧ (0 : Fin (d + 2)) = a
      · rcases h10 with ⟨rfl, rfl⟩; simp [add_comm]
      · have h01' : ¬((0 : Fin (d + 2)) = a ∧ (1 : Fin (d + 2)) = b) := fun h => h10 ⟨h.2, h.1⟩
        have h10' : ¬((1 : Fin (d + 2)) = a ∧ (0 : Fin (d + 2)) = b) := fun h => h01 ⟨h.2, h.1⟩
        simp [h01, h10, h01', h10']
  refine ⟨?_, ?_⟩
  · unfold bitFlipE0
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hp, hc]
    simp
  · unfold bitFlipE1
    rw [Matrix.conjTranspose_smul, hs1]
    simp

/-- Eq. (3.2) Kraus completeness and Eq. (3.3)/(3.5) exact channel action on `I, σ₁, σ₂, σ₃`
and on `diagCorrMat d c₁ c₂ c₃`. -/
theorem bitFlipKraus_complete_and_action (d : ℕ) (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ((bitFlipE0 d γ)ᴴ * bitFlipE0 d γ + (bitFlipE1 d γ)ᴴ * bitFlipE1 d γ = 1) ∧
    (∀ c₁ c₂ c₃ : ℝ,
      bitFlipChannelMat d γ (diagCorrMat d c₁ c₂ c₃) =
        diagCorrMat d c₁ ((2 * γ - 1) * c₂) ((2 * γ - 1) * c₃)) := by
  obtain ⟨hH0, hH1⟩ := bitFlip_hermitian d γ
  obtain ⟨s11, _, _, s12, s21, _, _, s31, s13, _, _⟩ := embSigma_algebra d
  obtain ⟨pp, cc, pc, cp, p1, p1R, p2, p2R, p3, p3R, c1, c1R, c2, c2R, c3, c3R⟩ := embProj_mul_rules d
  have hsqγ : (((Real.sqrt γ : ℝ) : ℂ) * ((Real.sqrt γ : ℝ) : ℂ)) = (γ : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt hγ0]
  have hsq1γ : (((Real.sqrt (1 - γ) : ℝ) : ℂ) * ((Real.sqrt (1 - γ) : ℝ) : ℂ)) = ((1 - γ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by linarith)]
  have hsumP : embProj01 d + embProjComp d = 1 := by unfold embProjComp; abel
  have hcomp : (bitFlipE0 d γ)ᴴ * bitFlipE0 d γ + (bitFlipE1 d γ)ᴴ * bitFlipE1 d γ = 1 := by
    rw [hH0, hH1]
    unfold bitFlipE0 bitFlipE1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      pp, cc, pc, cp, s11, smul_smul, hsqγ, hsq1γ, add_zero, smul_zero]
    rw [← hsumP]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hact1 : bitFlipE0 d γ * 1 * (bitFlipE0 d γ)ᴴ + bitFlipE1 d γ * 1 * (bitFlipE1 d γ)ᴴ = 1 := by
    simpa [Matrix.mul_one, hH0, hH1] using hcomp
  have hactS1 : bitFlipE0 d γ * embSigma1 d * (bitFlipE0 d γ)ᴴ +
      bitFlipE1 d γ * embSigma1 d * (bitFlipE1 d γ)ᴴ = embSigma1 d := by
    rw [hH0, hH1]
    unfold bitFlipE0 bitFlipE1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      p1, p1R, c1, c1R, s11, smul_smul, hsqγ, hsq1γ, add_zero, smul_zero]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub, Complex.ofReal_one]
    ring
  have hS1S2S1 : embSigma1 d * embSigma2 d * embSigma1 d = -embSigma2 d := by
    rw [s12, Matrix.smul_mul, s31, smul_smul, Complex.I_mul_I, neg_one_smul]
  have hS1S3S1 : embSigma1 d * embSigma3 d * embSigma1 d = -embSigma3 d := by
    rw [s13, Matrix.neg_mul, Matrix.smul_mul, s21, smul_neg, neg_neg, smul_smul,
      Complex.I_mul_I, neg_one_smul]
  have hactS2 : bitFlipE0 d γ * embSigma2 d * (bitFlipE0 d γ)ᴴ +
      bitFlipE1 d γ * embSigma2 d * (bitFlipE1 d γ)ᴴ = ((2 * γ - 1 : ℝ) : ℂ) • embSigma2 d := by
    rw [hH0, hH1]
    unfold bitFlipE0 bitFlipE1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      p2, p2R, c2, c2R, hS1S2S1, smul_smul, hsqγ, hsq1γ, add_zero, smul_zero, smul_neg]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  have hactS3 : bitFlipE0 d γ * embSigma3 d * (bitFlipE0 d γ)ᴴ +
      bitFlipE1 d γ * embSigma3 d * (bitFlipE1 d γ)ᴴ = ((2 * γ - 1 : ℝ) : ℂ) • embSigma3 d := by
    rw [hH0, hH1]
    unfold bitFlipE0 bitFlipE1
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
      p3, p3R, c3, c3R, hS1S3S1, smul_smul, hsqγ, hsq1γ, add_zero, smul_zero, smul_neg]
    ext a b
    simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul,
      Complex.ofReal_sub, Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_one]
    ring
  refine ⟨hcomp, fun c₁ c₂ c₃ => ?_⟩
  have hkron : ∀ X Y : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ,
      bitFlipChannelMat d γ (X ⊗ₖ Y) =
        (bitFlipE0 d γ * X * (bitFlipE0 d γ)ᴴ + bitFlipE1 d γ * X * (bitFlipE1 d γ)ᴴ) ⊗ₖ Y := by
    intro X Y
    unfold bitFlipChannelMat
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one,
      ← Matrix.add_kronecker]
  have hlin_add : ∀ A B, bitFlipChannelMat d γ (A + B) =
      bitFlipChannelMat d γ A + bitFlipChannelMat d γ B := by
    intro A B; unfold bitFlipChannelMat
    simp only [Matrix.mul_add, Matrix.add_mul]; abel
  have hlin_smul : ∀ (a : ℂ) A, bitFlipChannelMat d γ (a • A) = a • bitFlipChannelMat d γ A := by
    intro a A; unfold bitFlipChannelMat
    simp only [Matrix.mul_smul, Matrix.smul_mul, smul_add]
  have hdiag_expand : ∀ a₁ a₂ a₃ : ℝ,
      diagCorrMat d a₁ a₂ a₃ =
        (((d + 2 : ℝ) ^ 2)⁻¹ : ℂ) •
          ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ) +
            (a₁ : ℂ) • (embSigma1 d ⊗ₖ embSigma1 d) +
            (a₂ : ℂ) • (embSigma2 d ⊗ₖ embSigma2 d) +
            (a₃ : ℂ) • (embSigma3 d ⊗ₖ embSigma3 d)) := by
    intro a₁ a₂ a₃
    unfold diagCorrMat corrMat3x3
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    have h12 : (1 : Fin 3) ≠ 2 := by decide
    simp only [Fin.sum_univ_three, h01, h01.symm, h02, h02.symm, h12, h12.symm, ↓reduceIte,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Complex.ofReal_zero, zero_smul, add_zero, zero_add, add_assoc]
  rw [hdiag_expand c₁ c₂ c₃, hdiag_expand c₁ ((2 * γ - 1) * c₂) ((2 * γ - 1) * c₃)]
  rw [hlin_smul, hlin_add, hlin_add, hlin_add, hlin_smul, hlin_smul, hlin_smul,
    hkron, hkron, hkron, hkron, hact1, hactS1, hactS2, hactS3]
  simp only [Matrix.smul_kronecker, smul_smul, Complex.ofReal_mul]
  congr 1
  have hcomm2 : (c₂ : ℂ) * ((2 * γ - 1 : ℝ) : ℂ) = ((2 * γ - 1 : ℝ) : ℂ) * (c₂ : ℂ) := mul_comm _ _
  have hcomm3 : (c₃ : ℂ) * ((2 * γ - 1 : ℝ) : ℂ) = ((2 * γ - 1 : ℝ) : ℂ) * (c₃ : ℂ) := mul_comm _ _
  rw [hcomm2, hcomm3]

/-- Positivity preservation of the bit-flip channel on three-term states (`0 ≤ γ ≤ 1`). -/
theorem bitFlip_preserves_threeTerm_pos {c₁ c₂ c₃ γ : ℝ}
    (h0 : 0 ≤ 1 + c₁ - c₂ + c₃) (h1 : 0 ≤ 1 - c₁ + c₂ + c₃)
    (h2 : 0 ≤ 1 + c₁ + c₂ - c₃) (h3 : 0 ≤ 1 - c₁ - c₂ - c₃)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    0 ≤ 1 + c₁ - (2 * γ - 1) * c₂ + (2 * γ - 1) * c₃ ∧
      0 ≤ 1 - c₁ + (2 * γ - 1) * c₂ + (2 * γ - 1) * c₃ ∧
      0 ≤ 1 + c₁ + (2 * γ - 1) * c₂ - (2 * γ - 1) * c₃ ∧
      0 ≤ 1 - c₁ - (2 * γ - 1) * c₂ - (2 * γ - 1) * c₃ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have : 1 + c₁ - (2 * γ - 1) * c₂ + (2 * γ - 1) * c₃ =
        γ * (1 + c₁ - c₂ + c₃) + (1 - γ) * (1 + c₁ + c₂ - c₃) := by ring
    rw [this]; nlinarith
  · have : 1 - c₁ + (2 * γ - 1) * c₂ + (2 * γ - 1) * c₃ =
        γ * (1 - c₁ + c₂ + c₃) + (1 - γ) * (1 - c₁ - c₂ - c₃) := by ring
    rw [this]; nlinarith
  · have : 1 + c₁ + (2 * γ - 1) * c₂ - (2 * γ - 1) * c₃ =
        γ * (1 + c₁ + c₂ - c₃) + (1 - γ) * (1 + c₁ - c₂ + c₃) := by ring
    rw [this]; nlinarith
  · have : 1 - c₁ - (2 * γ - 1) * c₂ - (2 * γ - 1) * c₃ =
        γ * (1 - c₁ - c₂ - c₃) + (1 - γ) * (1 - c₁ + c₂ + c₃) := by ring
    rw [this]; nlinarith

/-- Output state `ε_γ(threeTermState d c₁ c₂ c₃)` after the bit-flip channel (Eq. (3.5)). -/
def bitFlipThreeTermState (d : ℕ) (c₁ c₂ c₃ γ : ℝ)
    (h0 : 0 ≤ 1 + c₁ - c₂ + c₃) (h1 : 0 ≤ 1 - c₁ + c₂ + c₃)
    (h2 : 0 ≤ 1 + c₁ + c₂ - c₃) (h3 : 0 ≤ 1 - c₁ - c₂ - c₃)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) : MState (Fin (d + 2) × Fin (d + 2)) :=
  let hp := bitFlip_preserves_threeTerm_pos h0 h1 h2 h3 hγ0 hγ1
  threeTermState d c₁ ((2 * γ - 1) * c₂) ((2 * γ - 1) * c₃) hp.1 hp.2.1 hp.2.2.1 hp.2.2.2

/-- Exact `γ = 0` local-unitary invariance (`c006`): at `γ = 0`, the bit-flip channel acts by the
local unitary `U_X ⊗ I` (`U_X = su2Embed d 0 1 0 0`), leaving `I_bit`, `weakClassicalCorr`,
`superQuantumDiscord`, and `specialSuperDiscord` strictly unchanged! -/
theorem bitFlip_gamma_zero_invariance (d : ℕ) (c₁ c₂ c₃ x : ℝ)
    (h0 : 0 ≤ 1 + c₁ - c₂ + c₃) (h1 : 0 ≤ 1 - c₁ + c₂ + c₃)
    (h2 : 0 ≤ 1 + c₁ + c₂ - c₃) (h3 : 0 ≤ 1 - c₁ - c₂ - c₃) :
    let ρ := threeTermState d c₁ c₂ c₃ h0 h1 h2 h3
    let ρ₀ := bitFlipThreeTermState d c₁ c₂ c₃ 0 h0 h1 h2 h3 le_rfl (by norm_num)
    I_bit ρ₀ = I_bit ρ ∧
      weakClassicalCorr d x ρ₀ = weakClassicalCorr d x ρ ∧
      superQuantumDiscord d x ρ₀ = superQuantumDiscord d x ρ ∧
      specialSuperDiscord d x ρ₀ = specialSuperDiscord d x ρ := by
  dsimp only
  let ρ := threeTermState d c₁ c₂ c₃ h0 h1 h2 h3
  let ρ₀ := bitFlipThreeTermState d c₁ c₂ c₃ 0 h0 h1 h2 h3 le_rfl (by norm_num)
  let UX : Matrix.unitaryGroup (Fin (d + 2)) ℂ := su2Embed d 0 1 0 0 (by norm_num)
  have hUX_conj : ρ₀ = ρ.uConj (kronUnitary UX 1) := by
    apply MState.ext_m
    have hρm : ρ.m = diagCorrMat d c₁ c₂ c₃ := threeTermState_m d c₁ c₂ c₃ h0 h1 h2 h3
    have hρ0m : ρ₀.m = diagCorrMat d c₁ (-c₂) (-c₃) := by
      have h := threeTermState_m d c₁ ((2 * (0 : ℝ) - 1) * c₂) ((2 * (0 : ℝ) - 1) * c₃)
        (bitFlip_preserves_threeTerm_pos h0 h1 h2 h3 le_rfl (by norm_num)).1
        (bitFlip_preserves_threeTerm_pos h0 h1 h2 h3 le_rfl (by norm_num)).2.1
        (bitFlip_preserves_threeTerm_pos h0 h1 h2 h3 le_rfl (by norm_num)).2.2.1
        (bitFlip_preserves_threeTerm_pos h0 h1 h2 h3 le_rfl (by norm_num)).2.2.2
      simpa [ρ₀, bitFlipThreeTermState] using h
    rw [hρ0m]
    change diagCorrMat d c₁ (-c₂) (-c₃) =
      (UX.val ⊗ₖ (1 : Matrix _ _ ℂ)) * ρ.m * (UX.val ⊗ₖ (1 : Matrix _ _ ℂ))ᴴ
    rw [hρm]
    have hUX_eq : UX.val = Complex.I • embSigma1 d + embProjComp d := by
      simp [UX, su2Embed, su2EmbedMat]
    have hUX1 : UX.val * UX.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UX.property
    have hUX_H : UX.valᴴ = -(Complex.I • embSigma1 d) + embProjComp d := by
      have hH := (bitFlip_hermitian d 0)
      rw [hUX_eq, Matrix.conjTranspose_add, Matrix.conjTranspose_smul]
      have hs1H : (embSigma1 d)ᴴ = embSigma1 d := by simpa [bitFlipE1] using hH.2
      have hcH : (embProjComp d)ᴴ = embProjComp d := by simpa [bitFlipE0] using hH.1
      rw [hs1H, hcH]; simp
    have hU_s1 : UX.val * embSigma1 d * UX.valᴴ = embSigma1 d := by
      obtain ⟨s11, _, _, _, _, _, _, _, _, _, _⟩ := embSigma_algebra d
      obtain ⟨_, _, pc, _, p1, _, _, _, _, _, c1, _, _, _, _, _⟩ := embProj_mul_rules d
      rw [hUX_H, hUX_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
        s11, p1, pc, c1, smul_zero, add_zero, smul_smul, Complex.I_mul_I,
        neg_one_smul, neg_neg]
    have hU_s2 : UX.val * embSigma2 d * UX.valᴴ = -embSigma2 d := by
      obtain ⟨_, _, _, s12, _, _, _, s31, _, _, _⟩ := embSigma_algebra d
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, c2, _, _, c3R⟩ := embProj_mul_rules d
      rw [hUX_H, hUX_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
        Matrix.neg_mul, s12, s31, c2, c3R, neg_zero, add_zero, smul_neg, smul_smul,
        Complex.I_mul_I, neg_one_smul, neg_neg]
    have hU_s3 : UX.val * embSigma3 d * UX.valᴴ = -embSigma3 d := by
      obtain ⟨_, _, _, _, s21, _, _, _, s13, _, _⟩ := embSigma_algebra d
      obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, c2R, c3, _⟩ := embProj_mul_rules d
      rw [hUX_H, hUX_eq]
      simp only [Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, Matrix.mul_neg,
        s13, s21, c3, c2R, add_zero, smul_neg, neg_neg, smul_smul, Complex.I_mul_I, neg_one_smul]
    have hdiag_expand : ∀ a₁ a₂ a₃ : ℝ,
        diagCorrMat d a₁ a₂ a₃ =
          (((d + 2 : ℝ) ^ 2)⁻¹ : ℂ) •
            ((1 : Matrix _ _ ℂ) ⊗ₖ (1 : Matrix _ _ ℂ) +
              (a₁ : ℂ) • (embSigma1 d ⊗ₖ embSigma1 d) +
              (a₂ : ℂ) • (embSigma2 d ⊗ₖ embSigma2 d) +
              (a₃ : ℂ) • (embSigma3 d ⊗ₖ embSigma3 d)) := by
      intro a₁ a₂ a₃
      unfold diagCorrMat corrMat3x3
      have h01 : (0 : Fin 3) ≠ 1 := by decide
      have h02 : (0 : Fin 3) ≠ 2 := by decide
      have h12 : (1 : Fin 3) ≠ 2 := by decide
      simp only [Fin.sum_univ_three, h01, h01.symm, h02, h02.symm, h12, h12.symm, ↓reduceIte,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Complex.ofReal_zero, zero_smul, add_zero, zero_add, add_assoc]
    have hneg_kron : ∀ A B : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ,
        (-A) ⊗ₖ B = -(A ⊗ₖ B) := by
      intro A B; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [Matrix.kroneckerMap_apply]
    rw [hdiag_expand c₁ (-c₂) (-c₃), hdiag_expand c₁ c₂ c₃]
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, Matrix.mul_smul, Matrix.smul_mul]
    congr 1
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one, hUX1, hU_s1, hU_s2, hU_s3,
      hneg_kron, smul_neg, Complex.ofReal_neg, neg_smul]
  have hI_eq : I_bit ρ₀ = I_bit ρ := by
    have hlu := quantumDiscord_localUnitary ρ UX 1
    dsimp only at hlu
    rw [← hUX_conj] at hlu
    unfold I_bit qMutualInfo
    rw [hlu.1, hlu.2.1, hlu.2.2.1]
    have hSR : Sᵥₙ (ρ.traceRight.uConj UX) = Sᵥₙ ρ.traceRight :=
      congrArg Hₛ (MState.uConj_spectrum_eq _ _)
    have hSL : Sᵥₙ (ρ.traceLeft.uConj 1) = Sᵥₙ ρ.traceLeft :=
      congrArg Hₛ (MState.uConj_spectrum_eq _ _)
    rw [hSR, hSL]
  have hW_eq : weakClassicalCorr d x ρ₀ = weakClassicalCorr d x ρ := by
    -- Conjugating ρ by UX ⊗ 1 maps qcState ρ₀.SWAP (rotWeakPOVM d x V) = qcState ρ.SWAP (rotWeakPOVM d x (UX⁻¹ * V))!
    have hqc_eq : ∀ (τ : MState (Fin (d + 2) × Fin (d + 2)))
        (U V : Matrix.unitaryGroup (Fin (d + 2)) ℂ),
        qcState (τ.uConj (kronUnitary U 1)).SWAP (rotWeakPOVM d x V) =
          qcState τ.SWAP (rotWeakPOVM d x (star U * V)) := by
      intro τ U V
      apply MState.ext_m
      ext ⟨b₁, i₁⟩ ⟨b₂, i₂⟩
      rw [qcState_m_apply, qcState_m_apply]
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceIte, unnormPostMat_apply]
        change ∑ a₁, ∑ a₂,
            ((U.val ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ)) * τ.m *
                (U.val ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ))ᴴ) (a₁, b₁) (a₂, b₂) *
              (V.val * (embWeakOp d x i₁ * embWeakOp d x i₁) * V.valᴴ) a₂ a₁ =
          ∑ a₁, ∑ a₂,
            τ.m (a₁, b₁) (a₂, b₂) *
              ((U.valᴴ * V.val) * (embWeakOp d x i₁ * embWeakOp d x i₁) * (U.valᴴ * V.val)ᴴ) a₂ a₁
        have hEntry : ∀ a₁ a₂ : Fin (d + 2),
            ((U.val ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ)) * τ.m *
                (U.val ⊗ₖ (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ))ᴴ) (a₁, b₁) (a₂, b₂) =
            ∑ c₁, ∑ c₂, U.val a₁ c₁ * τ.m (c₁, b₁) (c₂, b₂) * U.valᴴ c₂ a₂ := by
          intro a₁ a₂
          simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
            Matrix.one_apply, Fintype.sum_prod_type]
          trans ∑ c₂, (∑ c₁, U.val a₁ c₁ * τ.m (c₁, b₁) (c₂, b₂)) * star (U.val a₂ c₂)
          · refine Finset.sum_congr rfl fun c₂ _ => ?_
            rw [Finset.sum_eq_single b₂]
            · simp only [↓reduceIte, mul_one]
              congr 1
              refine Finset.sum_congr rfl fun c₁ _ => ?_
              rw [Finset.sum_eq_single b₁]
              · simp
              · intro d₁ _ hd; simp [Ne.symm hd]
              · simp
            · intro d₂ _ hd; simp [Ne.symm hd]
            · simp
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c₁ _ => ?_
            rw [Finset.sum_mul]
        simp_rw [hEntry]
        set E := V.val * (embWeakOp d x i₁ * embWeakOp d x i₁) * V.valᴴ
        have hRHS_entry : ∀ c₁ c₂ : Fin (d + 2),
            ((U.valᴴ * V.val) * (embWeakOp d x i₁ * embWeakOp d x i₁) * (U.valᴴ * V.val)ᴴ) c₂ c₁ =
            ∑ a₁, ∑ a₂, U.valᴴ c₂ a₂ * E a₂ a₁ * U.val a₁ c₁ := by
          intro c₁ c₂
          have hEeq : (U.valᴴ * V.val) * (embWeakOp d x i₁ * embWeakOp d x i₁) * (U.valᴴ * V.val)ᴴ =
              U.valᴴ * E * U.val := by
            rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]
            simp only [E, Matrix.mul_assoc]
          rw [hEeq]
          simp only [Matrix.mul_apply, Finset.sum_mul]
        simp_rw [hRHS_entry, Finset.sum_mul, Finset.mul_sum]
        have hswap : ∀ f : Fin (d + 2) → Fin (d + 2) → Fin (d + 2) → Fin (d + 2) → ℂ,
            (∑ a₁, ∑ a₂, ∑ c₁, ∑ c₂, f a₁ a₂ c₁ c₂) = ∑ c₁, ∑ c₂, ∑ a₁, ∑ a₂, f a₁ a₂ c₁ c₂ := by
          intro f
          have h1 : (∑ a₁, ∑ a₂, ∑ c₁, ∑ c₂, f a₁ a₂ c₁ c₂) =
              ∑ c₁, ∑ a₁, ∑ a₂, ∑ c₂, f a₁ a₂ c₁ c₂ := by
            trans ∑ a₁, ∑ c₁, ∑ a₂, ∑ c₂, f a₁ a₂ c₁ c₂
            · exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
          rw [h1]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          trans ∑ a₁, ∑ c₂, ∑ a₂, f a₁ a₂ c₁ c₂
          · exact Finset.sum_congr rfl fun a₁ _ => Finset.sum_comm
          · exact Finset.sum_comm
        rw [hswap]
        refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun c₂ _ =>
          Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      · simp [hi]
    have hbdd : ∀ σ : MState (Fin (d + 2) × Fin (d + 2)),
        BddAbove (Set.range fun V : Matrix.unitaryGroup (Fin (d + 2)) ℂ =>
          I_bit (qcState σ.SWAP (rotWeakPOVM d x V))) := by
      intro σ
      refine ⟨J_bit σ.SWAP, ?_⟩
      rintro _ ⟨V, rfl⟩
      unfold I_bit J_bit
      have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
      exact div_le_div_of_nonneg_right
        (qMutualInfo_qcState_le_classicalCorr σ.SWAP (rotWeakPOVM d x V)) hlog2.le
    have hle1 : weakClassicalCorr d x ρ₀ ≤ weakClassicalCorr d x ρ := by
      unfold weakClassicalCorr
      refine ciSup_le fun V => ?_
      rw [hUX_conj, hqc_eq ρ UX V]
      exact le_ciSup (hbdd ρ) (star UX * V)
    have hle2 : weakClassicalCorr d x ρ ≤ weakClassicalCorr d x ρ₀ := by
      unfold weakClassicalCorr
      refine ciSup_le fun V => ?_
      have hback : ρ = ρ₀.uConj (kronUnitary (star UX) 1) := by
        rw [hUX_conj]
        apply MState.ext_m
        change ρ.m = ((UX.valᴴ ⊗ₖ (1 : Matrix _ _ ℂ)) *
          ((UX.val ⊗ₖ (1 : Matrix _ _ ℂ)) * ρ.m * (UX.val ⊗ₖ (1 : Matrix _ _ ℂ))ᴴ) *
          (UX.valᴴ ⊗ₖ (1 : Matrix _ _ ℂ))ᴴ)
        have h1 : UX.valᴴ * UX.val = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UX.property
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
          Matrix.conjTranspose_one, Matrix.conjTranspose_conjTranspose,
          ← Matrix.mul_assoc (UX.valᴴ ⊗ₖ 1), ← Matrix.mul_assoc (UX.valᴴ ⊗ₖ 1),
          ← Matrix.mul_kronecker_mul, h1, Matrix.one_mul, Matrix.one_kronecker_one, Matrix.one_mul,
          Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, h1, Matrix.one_mul, Matrix.one_kronecker_one,
          Matrix.mul_one]
      rw [hback, hqc_eq ρ₀ (star UX) V]
      exact le_ciSup (hbdd ρ₀) (star (star UX) * V)
    exact le_antisymm hle1 hle2
  have hSD_eq : superQuantumDiscord d x ρ₀ = superQuantumDiscord d x ρ := by
    unfold superQuantumDiscord; rw [hI_eq, hW_eq]
  have hSp_eq : specialSuperDiscord d x ρ₀ = specialSuperDiscord d x ρ := by
    unfold specialSuperDiscord
    have hρm := threeTermState_m d c₁ c₂ c₃ h0 h1 h2 h3
    have hρ0m : ρ₀.m = diagCorrMat d c₁ (-c₂) (-c₃) := by
      have h := threeTermState_m d c₁ ((2 * (0 : ℝ) - 1) * c₂) ((2 * (0 : ℝ) - 1) * c₃)
        (bitFlip_preserves_threeTerm_pos h0 h1 h2 h3 le_rfl (by norm_num)).1
        (bitFlip_preserves_threeTerm_pos h0 h1 h2 h3 le_rfl (by norm_num)).2.1
        (bitFlip_preserves_threeTerm_pos h0 h1 h2 h3 le_rfl (by norm_num)).2.2.1
        (bitFlip_preserves_threeTerm_pos h0 h1 h2 h3 le_rfl (by norm_num)).2.2.2
      simpa [ρ₀, bitFlipThreeTermState] using h
    rw [(theorem21_repaired_exact d c₁ (-c₂) (-c₃) ρ₀ hρ0m).1 x,
      (theorem21_repaired_exact d c₁ c₂ c₃ ρ hρm).1 x, hI_eq, abs_neg, abs_neg]
  exact ⟨hI_eq, hW_eq, hSD_eq, hSp_eq⟩

/-- Repaired Theorem 3.1 (`c006` / `s008`, correcting `e003`'s `2 / D` to `2 / D²`):
for `ρ̃ = bitFlipThreeTermState d c₁ c₂ c₃ γ` (`0 ≤ γ ≤ 1`) and
`c̄ = max |c₁| (max |(2γ - 1) c₂| |(2γ - 1) c₃|)`:
1. `specialWeakClassicalCorr d x ρ̃ = (2 / D²) * paperH (c̄ * |Real.tanh x|)`,
2. `superQuantumDiscord d x ρ̃ ≤ I_bit ρ̃ - (2 / D²) * paperH (c̄ * |Real.tanh x|)`,
3. Exact `I_bit ρ̃` from the bit-flip eigenvalues (repaired Eq. (3.7)). -/
theorem theorem31_repaired (d : ℕ) (c₁ c₂ c₃ γ x : ℝ)
    (h0 : 0 ≤ 1 + c₁ - c₂ + c₃) (h1 : 0 ≤ 1 - c₁ + c₂ + c₃)
    (h2 : 0 ≤ 1 + c₁ + c₂ - c₃) (h3 : 0 ≤ 1 - c₁ - c₂ - c₃)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let ρOut := bitFlipThreeTermState d c₁ c₂ c₃ γ h0 h1 h2 h3 hγ0 hγ1
    let cbar := max |c₁| (max |(2 * γ - 1) * c₂| |(2 * γ - 1) * c₃|)
    specialWeakClassicalCorr d x ρOut = (2 / (d + 2 : ℝ) ^ 2) * paperH (cbar * |Real.tanh x|) ∧
      superQuantumDiscord d x ρOut ≤ I_bit ρOut - (2 / (d + 2 : ℝ) ^ 2) * paperH (cbar * |Real.tanh x|) ∧
      I_bit ρOut = -(Real.negMulLog (1 + c₁ - (2 * γ - 1) * c₂ + (2 * γ - 1) * c₃) +
          Real.negMulLog (1 - c₁ + (2 * γ - 1) * c₂ + (2 * γ - 1) * c₃) +
          Real.negMulLog (1 + c₁ + (2 * γ - 1) * c₂ - (2 * γ - 1) * c₃) +
          Real.negMulLog (1 - c₁ - (2 * γ - 1) * c₂ - (2 * γ - 1) * c₃)) /
        ((d + 2 : ℝ) ^ 2 * Real.log 2) := by
  dsimp only
  let hp := bitFlip_preserves_threeTerm_pos h0 h1 h2 h3 hγ0 hγ1
  have hm := threeTermState_m d c₁ ((2 * γ - 1) * c₂) ((2 * γ - 1) * c₃)
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2
  have h21 := theorem21_repaired_exact d c₁ ((2 * γ - 1) * c₂) ((2 * γ - 1) * c₃) _ hm
  have hI := (threeTermState_entropy_and_I_bit d c₁ ((2 * γ - 1) * c₂) ((2 * γ - 1) * c₃)
    hp.1 hp.2.1 hp.2.2.1 hp.2.2.2).2
  exact ⟨h21.1 x, h21.2.1 x, hI⟩

/-! ## Section 5b: Werner difference `T(c, γ)` repair (`c007`, `s009`) and erratum `e006` -/

/-- Exact relation between the Werner super-discord difference under bit-flip noise and
`wernerDifference c γ`:
`specialSuperDiscord d x ρ - specialSuperDiscord d x (ε_γ ρ) = (4 / D²) * wernerDifference c γ`
(independent of `x`, and at `D = 2`, `superQuantumDiscord 0 x ρ - superQuantumDiscord 0 x (ε_γ ρ) = wernerDifference c γ`). -/
theorem werner_bitFlip_superDiscord_diff (d : ℕ) (c γ x : ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    let ρ := threeTermState d (-c) (-c) (-c) (by linarith) (by linarith) (by linarith) (by linarith)
    let ρOut := bitFlipThreeTermState d (-c) (-c) (-c) γ (by linarith) (by linarith) (by linarith) (by linarith) hγ0 hγ1
    specialSuperDiscord d x ρ - specialSuperDiscord d x ρOut =
      (4 / (d + 2 : ℝ) ^ 2) * wernerDifference c γ := by
  dsimp only
  let ρ := threeTermState d (-c) (-c) (-c) (by linarith) (by linarith) (by linarith) (by linarith)
  let ρOut := bitFlipThreeTermState d (-c) (-c) (-c) γ (by linarith) (by linarith) (by linarith) (by linarith) hγ0 hγ1
  have h31 := theorem31_repaired d (-c) (-c) (-c) γ x (by linarith) (by linarith) (by linarith) (by linarith) hγ0 hγ1
  have hEx1 := example1_repaired_and_vanishing c hc0 hc1 x
  have hcbar : max |-c| (max |(2 * γ - 1) * -c| |(2 * γ - 1) * -c|) = c := by
    have h1 : |-c| = c := by rw [abs_neg, abs_of_nonneg hc0]
    have h2 : |(2 * γ - 1) * -c| ≤ c := by
      rw [abs_mul, h1]
      have habs : |2 * γ - 1| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      nlinarith
    rw [h1, max_self, max_eq_left h2]
  have hSp_tilde : specialSuperDiscord d x ρOut = I_bit ρOut - (2 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x|) := by
    unfold specialSuperDiscord
    rw [h31.1, hcbar]
  rw [hEx1.2.1 d, hSp_tilde]
  have hI0 := hEx1.1 d
  have hI1 := h31.2.2
  have ha0 : 1 + -c - (2 * γ - 1) * -c + (2 * γ - 1) * -c = 1 - c := by ring
  have ha1 : 1 - -c + (2 * γ - 1) * -c + (2 * γ - 1) * -c = 1 + 3 * c - 4 * γ * c := by ring
  have ha2 : 1 + -c + (2 * γ - 1) * -c - (2 * γ - 1) * -c = 1 - c := by ring
  have ha3 : 1 - -c - (2 * γ - 1) * -c - (2 * γ - 1) * -c = 1 - c + 4 * γ * c := by ring
  rw [ha0, ha1, ha2, ha3] at hI1
  have hnm : ∀ y : ℝ, -Real.negMulLog y / Real.log 2 = y * Real.logb 2 y := by
    intro y; unfold Real.negMulLog Real.logb; ring
  have hD2 : ((d + 2 : ℝ) ^ 2) ≠ 0 := by positivity
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  rw [hI0, hI1]
  unfold wernerDifference Real.negMulLog Real.logb
  field_simp [hD2, hlog2]
  ring

/-- Symmetry and endpoint vanishing of `wernerDifference c`:
`T(c, 1 - γ) = T(c, γ)` and `T(c, 0) = T(c, 1) = 0`. -/
theorem wernerDifference_symm_and_endpoints (c γ : ℝ) :
    wernerDifference c (1 - γ) = wernerDifference c γ ∧
      wernerDifference c 0 = 0 ∧ wernerDifference c 1 = 0 := by
  refine ⟨?_, ?_, ?_⟩
  · unfold wernerDifference
    have h1 : 1 - c + 4 * (1 - γ) * c = 1 + 3 * c - 4 * γ * c := by ring
    have h2 : 1 + 3 * c - 4 * (1 - γ) * c = 1 - c + 4 * γ * c := by ring
    rw [h1, h2]; ring
  · unfold wernerDifference; ring_nf
  · unfold wernerDifference
    have h1 : 1 - c + 4 * 1 * c = 1 + 3 * c := by ring
    have h2 : 1 + 3 * c - 4 * 1 * c = 1 - c := by ring
    rw [h1, h2]; ring

/-- Exact repaired derivative of `wernerDifference c` (`s009`, correcting Eq. (3.10)):
for `0 < c ≤ 1` and `0 < γ < 1`,
`HasDerivAt (wernerDifference c) (c * Real.logb 2 ((1 + 3 * c - 4 * γ * c) / (1 - c + 4 * γ * c))) γ`. -/
theorem wernerDifference_hasDerivAt {c γ : ℝ} (hc0 : 0 < c) (hc1 : c ≤ 1)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    HasDerivAt (wernerDifference c)
      (c * Real.logb 2 ((1 + 3 * c - 4 * γ * c) / (1 - c + 4 * γ * c))) γ := by
  have hp1 : 0 < 1 - c + 4 * γ * c := by nlinarith
  have hp2 : 0 < 1 + 3 * c - 4 * γ * c := by nlinarith
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hmul_log_deriv : ∀ {f : ℝ → ℝ} {f' : ℝ}, HasDerivAt f f' γ → f γ ≠ 0 →
      HasDerivAt (fun t => f t * Real.log (f t)) (f' * (Real.log (f γ) + 1)) γ := by
    intro f f' hf hne
    have hlog := hf.log hne
    have hprod := hf.mul hlog
    convert hprod using 1
    field_simp [hne]
  have hf1 : HasDerivAt (fun t => 1 - c + 4 * t * c) (4 * c) γ := by
    have h := (((hasDerivAt_id' γ).const_mul 4).mul_const c).const_add (1 - c)
    simpa [mul_one] using h
  have hf2 : HasDerivAt (fun t => 1 + 3 * c - 4 * t * c) (-(4 * c)) γ := by
    have h := (((hasDerivAt_id' γ).const_mul 4).mul_const c).const_sub (1 + 3 * c)
    simpa [mul_one] using h
  have hd1 := hmul_log_deriv hf1 hp1.ne'
  have hd2 := hmul_log_deriv hf2 hp2.ne'
  have hrew : wernerDifference c = fun t =>
      ((1 - c) * Real.logb 2 (1 - c) + (1 + 3 * c) * Real.logb 2 (1 + 3 * c) -
        ((1 - c + 4 * t * c) * Real.log (1 - c + 4 * t * c) +
          (1 + 3 * c - 4 * t * c) * Real.log (1 + 3 * c - 4 * t * c)) / Real.log 2) / 4 := by
    funext t; unfold wernerDifference Real.logb; ring
  rw [hrew]
  have hcomb := ((hasDerivAt_const γ
    ((1 - c) * Real.logb 2 (1 - c) + (1 + 3 * c) * Real.logb 2 (1 + 3 * c))).sub
    ((hd1.add hd2).div_const (Real.log 2))).div_const 4
  convert hcomb using 1
  unfold Real.logb
  rw [Real.log_div hp2.ne' hp1.ne']
  field_simp [hlog2]
  ring

/-- Complete repaired monotonicity and global nonnegativity of `wernerDifference c` (`c007`, `s009`):
1. For every `0 < c ≤ 1`, `wernerDifference c` is **strictly increasing on `[0, 1/2]`** and
   **strictly decreasing on `[1/2, 1]`** (symmetric around `γ = 1/2`);
2. For EVERY `0 ≤ c ≤ 1` and `0 ≤ γ ≤ 1`, `0 ≤ wernerDifference c γ`, yielding a repaired proof
   of `specialSuperDiscord d x ρ ≥ specialSuperDiscord d x (ε_γ ρ)`. -/
theorem wernerDifference_monotonicity_and_nonneg :
    (∀ c : ℝ, 0 < c → c ≤ 1 →
      StrictMonoOn (wernerDifference c) (Set.Icc 0 (1 / 2)) ∧
        StrictAntiOn (wernerDifference c) (Set.Icc (1 / 2) 1)) ∧
    (∀ c γ : ℝ, 0 ≤ c → c ≤ 1 → 0 ≤ γ → γ ≤ 1 → 0 ≤ wernerDifference c γ) := by
  have hcont : ∀ c : ℝ, Continuous (wernerDifference c) := by
    intro c
    have hrew : wernerDifference c = fun t =>
        ((1 - c) * Real.logb 2 (1 - c) + (1 + 3 * c) * Real.logb 2 (1 + 3 * c) +
          (Real.negMulLog (1 - c + 4 * t * c) + Real.negMulLog (1 + 3 * c - 4 * t * c)) / Real.log 2) / 4 := by
      funext t; unfold wernerDifference Real.negMulLog Real.logb; ring
    rw [hrew]
    have hc1 : Continuous (fun t : ℝ => 1 - c + 4 * t * c) :=
      continuous_const.add ((continuous_const.mul continuous_id).mul continuous_const)
    have hc2 : Continuous (fun t : ℝ => 1 + 3 * c - 4 * t * c) :=
      continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)
    exact (continuous_const.add
      (((Real.continuous_negMulLog.comp hc1).add (Real.continuous_negMulLog.comp hc2)).div_const _)).div_const 4
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmono_anti : ∀ c : ℝ, 0 < c → c ≤ 1 →
      StrictMonoOn (wernerDifference c) (Set.Icc 0 (1 / 2)) ∧
        StrictAntiOn (wernerDifference c) (Set.Icc (1 / 2) 1) := by
    intro c hc0 hc1
    refine ⟨?_, ?_⟩
    · refine strictMonoOn_of_deriv_pos (convex_Icc 0 (1 / 2)) (hcont c).continuousOn fun γ hγ => ?_
      rw [interior_Icc] at hγ
      rw [(wernerDifference_hasDerivAt hc0 hc1 hγ.1 (by linarith [hγ.2])).deriv]
      have hp1 : 0 < 1 - c + 4 * γ * c := by nlinarith [hγ.1, hγ.2]
      have hgt : 1 < (1 + 3 * c - 4 * γ * c) / (1 - c + 4 * γ * c) :=
        (one_lt_div hp1).mpr (by nlinarith [hγ.2])
      unfold Real.logb
      exact mul_pos hc0 (div_pos (Real.log_pos hgt) hlog2)
    · refine strictAntiOn_of_deriv_neg (convex_Icc (1 / 2) 1) (hcont c).continuousOn fun γ hγ => ?_
      rw [interior_Icc] at hγ
      rw [(wernerDifference_hasDerivAt hc0 hc1 (by linarith [hγ.1]) hγ.2).deriv]
      have hp1 : 0 < 1 - c + 4 * γ * c := by nlinarith [hγ.1, hγ.2]
      have hp2 : 0 < 1 + 3 * c - 4 * γ * c := by nlinarith [hγ.1, hγ.2]
      have hlt : (1 + 3 * c - 4 * γ * c) / (1 - c + 4 * γ * c) < 1 :=
        (div_lt_one hp1).mpr (by nlinarith [hγ.1])
      have hdivpos : 0 < (1 + 3 * c - 4 * γ * c) / (1 - c + 4 * γ * c) := div_pos hp2 hp1
      unfold Real.logb
      exact mul_neg_of_pos_of_neg hc0 (div_neg_of_neg_of_pos (Real.log_neg hdivpos hlt) hlog2)
  refine ⟨hmono_anti, fun c γ hc0 hc1 hγ0 hγ1 => ?_⟩
  by_cases hcz : c = 0
  · subst hcz; rw [erratum_wernerDifference_zero]
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hcz)
    obtain ⟨hm, ha⟩ := hmono_anti c hcpos hc1
    rcases le_total γ (1 / 2) with hle | hge
    · rw [← (wernerDifference_symm_and_endpoints c 0).2.1]
      exact hm.monotoneOn ⟨le_rfl, by norm_num⟩ ⟨hγ0, hle⟩ hγ0
    · rw [← (wernerDifference_symm_and_endpoints c 1).2.2]
      exact ha.antitoneOn ⟨hge, hγ1⟩ ⟨by norm_num, le_rfl⟩ hγ1

/-- Confirmed erratum `e006` (part 1 — Eq. (3.10) printed denominator & universal failure of
monotonicity on `[0, 1]`):
1. Eq. (3.10)'s printed denominator `1 - c + 2(2γ - 1)c` equals `-2 < 0` at `c = 1, γ = 0`;
2. For EVERY `0 < c ≤ 1`, `wernerDifference c 1 < wernerDifference c (1 / 2)`,
   `¬MonotoneOn (wernerDifference c) (Set.Icc 0 1)`, and `deriv (wernerDifference c) γ < 0` for
   all `1 / 2 < γ < 1` (refuting the paper's `∂T/∂γ ≥ 0` and strict increase on `[0, 1]` for every
   nonzero `c`, extending `e002`). -/
theorem erratum_e006_eq310_and_werner_decrease :
    ((1 : ℝ) - 1 + 2 * (2 * 0 - 1) * 1 = -2) ∧
    (∀ c : ℝ, 0 < c → c ≤ 1 →
      wernerDifference c 1 < wernerDifference c (1 / 2) ∧
        ¬MonotoneOn (wernerDifference c) (Set.Icc 0 1) ∧
        (∀ γ : ℝ, 1 / 2 < γ → γ < 1 → deriv (wernerDifference c) γ < 0)) := by
  refine ⟨by norm_num, fun c hc0 hc1 => ?_⟩
  have hanti := (wernerDifference_monotonicity_and_nonneg.1 c hc0 hc1).2
  have hlt : wernerDifference c 1 < wernerDifference c (1 / 2) :=
    hanti ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
  have hnotmono : ¬MonotoneOn (wernerDifference c) (Set.Icc 0 1) := by
    intro hmono
    have hle := hmono ⟨by norm_num, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num : (1 / 2 : ℝ) ≤ 1)
    linarith
  have hderiv : ∀ γ : ℝ, 1 / 2 < γ → γ < 1 → deriv (wernerDifference c) γ < 0 := by
    intro γ hγ1 hγ2
    rw [(wernerDifference_hasDerivAt hc0 hc1 (by linarith) hγ2).deriv]
    have hp1 : 0 < 1 - c + 4 * γ * c := by nlinarith
    have hp2 : 0 < 1 + 3 * c - 4 * γ * c := by nlinarith
    have hlt1 : (1 + 3 * c - 4 * γ * c) / (1 - c + 4 * γ * c) < 1 :=
      (div_lt_one hp1).mpr (by nlinarith)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    unfold Real.logb
    exact mul_neg_of_pos_of_neg hc0 (div_neg_of_neg_of_pos (Real.log_neg (div_pos hp2 hp1) hlt1) hlog2)
  exact ⟨hlt, hnotmono, hderiv⟩

/-- Elementary two-sided MVT bounds on `Real.log ((1 + u) / (1 - u))` for `0 ≤ u < 1`:
`2 (u + u³ / 3) ≤ log ((1 + u) / (1 - u)) ≤ 2 (u + u³ / 3 + u⁵ / (5 (1 - u²)))`. -/
private lemma log_one_add_div_one_sub_bounds {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u < 1) :
    2 * (u + u ^ 3 / 3) ≤ Real.log ((1 + u) / (1 - u)) ∧
      Real.log ((1 + u) / (1 - u)) ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) := by
  have hlog_deriv : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasDerivAt (fun s => Real.log ((1 + s) / (1 - s))) (2 / (1 - t ^ 2)) t := by
    intro t ht0 ht1
    have h1p : (1 + t : ℝ) ≠ 0 := by linarith
    have h1m : (1 - t : ℝ) ≠ 0 := by linarith
    have h1mt2 : (1 - t ^ 2 : ℝ) ≠ 0 := by nlinarith
    have hdiv_ne : (1 + t) / (1 - t) ≠ 0 := div_ne_zero h1p h1m
    have hnum : HasDerivAt (fun s => 1 + s) 1 t :=
      (hasDerivAt_id' t).const_add (1 : ℝ)
    have hden : HasDerivAt (fun s => 1 - s) (-1) t :=
      (hasDerivAt_id' t).const_sub (1 : ℝ)
    have hq := (hnum.div hden h1m).log hdiv_ne
    convert hq using 1
    dsimp only [Pi.div_apply]
    field_simp [h1p, h1m, h1mt2]
    ring
  have hpoly_deriv : ∀ t : ℝ,
      HasDerivAt (fun s => 2 * (s + s ^ 3 / 3)) (2 * (1 + t ^ 2)) t := by
    intro t
    have h3 : HasDerivAt (fun s : ℝ => s ^ 3 / 3) (t ^ 2) t := by
      convert ((hasDerivAt_pow 3 t).div_const 3) using 1; ring
    simpa using ((hasDerivAt_id t).add h3).const_mul 2
  have hrem_deriv : ∀ t : ℝ, 0 ≤ t → t < 1 →
      HasDerivAt (fun s => s ^ 5 / (5 * (1 - s ^ 2)))
        (t ^ 4 * (5 - 3 * t ^ 2) / (5 * (1 - t ^ 2) ^ 2)) t := by
    intro t ht0 ht1
    have hden_ne : 5 * (1 - t ^ 2) ≠ 0 := by nlinarith
    have hn : HasDerivAt (fun s : ℝ => s ^ 5) (5 * t ^ 4) t := by
      simpa using hasDerivAt_pow 5 t
    have hd : HasDerivAt (fun s : ℝ => 5 * (1 - s ^ 2)) (-(10 * t)) t := by
      have hsq : HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := by
        simpa using hasDerivAt_pow 2 t
      convert ((hasDerivAt_const t (1 : ℝ)).sub hsq).const_mul 5 using 1; ring
    convert hn.div hd hden_ne using 1
    field_simp [hden_ne]
    ring
  refine ⟨?_, ?_⟩
  · let g : ℝ → ℝ := fun s => Real.log ((1 + s) / (1 - s)) - 2 * (s + s ^ 3 / 3)
    have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u, HasDerivAt g (2 * t ^ 4 / (1 - t ^ 2)) t := by
      intro t ht
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
      have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht1]
      convert (hlog_deriv t ht.1 ht1).sub (hpoly_deriv t) using 1
      field_simp [h1mt2]; ring
    have hmono : MonotoneOn g (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht_mem := interior_subset ht
      rw [(hg_deriv t ht_mem).deriv]
      have ht1 : t < 1 := lt_of_le_of_lt ht_mem.2 hu1
      have hden : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht1]
      positivity
    have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0] at hle
    dsimp only [g] at hle
    linarith
  · let h : ℝ → ℝ := fun s =>
      2 * (s + s ^ 3 / 3 + s ^ 5 / (5 * (1 - s ^ 2))) - Real.log ((1 + s) / (1 - s))
    have hh_deriv : ∀ t ∈ Set.Icc (0 : ℝ) u,
        HasDerivAt h (4 * t ^ 6 / (5 * (1 - t ^ 2) ^ 2)) t := by
      intro t ht
      have ht1 : t < 1 := lt_of_le_of_lt ht.2 hu1
      have h1mt2 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht1]
      have hleft : HasDerivAt (fun s => 2 * (s + s ^ 3 / 3 + s ^ 5 / (5 * (1 - s ^ 2))))
          (2 * (1 + t ^ 2) + 2 * (t ^ 4 * (5 - 3 * t ^ 2) / (5 * (1 - t ^ 2) ^ 2))) t := by
        have hsum := (hpoly_deriv t).add ((hrem_deriv t ht.1 ht1).const_mul 2)
        refine hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
        dsimp only [Pi.add_apply]; ring
      convert hleft.sub (hlog_deriv t ht.1 ht1) using 1
      field_simp [h1mt2]; ring
    have hmono : MonotoneOn h (Set.Icc 0 u) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 u)
        (fun t ht => (hh_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => (hh_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
        (fun t ht => ?_)
      have ht_mem := interior_subset ht
      rw [(hh_deriv t ht_mem).deriv]
      have ht1 : t < 1 := lt_of_le_of_lt ht_mem.2 hu1
      have h1m : 0 < 1 - t ^ 2 := by nlinarith [ht_mem.1, ht1]
      positivity
    have hle := hmono ⟨le_rfl, hu0⟩ ⟨hu0, le_rfl⟩ hu0
    have hh0 : h 0 = 0 := by simp [h]
    rw [hh0] at hle
    dsimp only [h] at hle
    linarith

/-- Helper: `u ↦ paperH (a * u) - paperH (b * u)` is nondecreasing on `[0, 1]` whenever `0 ≤ b ≤ a < 1`. -/
private lemma paperH_diff_le_at_one {a b u : ℝ} (hb0 : 0 ≤ b) (hba : b ≤ a) (ha1 : a < 1)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1) :
    paperH (a * u) - paperH (b * u) ≤ paperH a - paperH b := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hH_deriv : ∀ {k t : ℝ}, 0 ≤ k → k < 1 → 0 ≤ t → t ≤ 1 →
      HasDerivAt (fun s => paperH (k * s))
        (k * Real.log ((1 + k * t) / (1 - k * t)) / Real.log 2) t := by
    intro k t hk0 hk1 ht0 ht1
    have h1p : 0 < 1 + k * t := by nlinarith
    have h1m : 0 < 1 - k * t := by nlinarith
    have hf1 : HasDerivAt (fun s => 1 + k * s) k t := by
      have h := ((hasDerivAt_id t).const_mul k).const_add (1 : ℝ)
      simpa [mul_one] using h
    have hf2 : HasDerivAt (fun s => 1 - k * s) (-k) t := by
      have h := ((hasDerivAt_id t).const_mul k).const_sub (1 : ℝ)
      simpa [mul_one] using h
    have hd1 : HasDerivAt (fun s => (1 + k * s) * Real.log (1 + k * s))
        (k * (Real.log (1 + k * t) + 1)) t := by
      convert hf1.mul (hf1.log h1p.ne') using 1; field_simp [h1p.ne']
    have hd2 : HasDerivAt (fun s => (1 - k * s) * Real.log (1 - k * s))
        ((-k) * (Real.log (1 - k * t) + 1)) t := by
      convert hf2.mul (hf2.log h1m.ne') using 1; field_simp [h1m.ne']; ring
    have hrew : (fun s => paperH (k * s)) =
        fun s => ((1 + k * s) * Real.log (1 + k * s) + (1 - k * s) * Real.log (1 - k * s)) / Real.log 2 := by
      funext s; unfold paperH Real.negMulLog; ring
    rw [hrew]
    convert (hd1.add hd2).div_const (Real.log 2) using 1
    rw [Real.log_div h1p.ne' h1m.ne']; ring
  let g : ℝ → ℝ := fun s => paperH (a * s) - paperH (b * s)
  have hg_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt g ((a * Real.log ((1 + a * t) / (1 - a * t)) -
        b * Real.log ((1 + b * t) / (1 - b * t))) / Real.log 2) t := by
    intro t ht
    convert (hH_deriv (le_trans hb0 hba) ha1 ht.1 ht.2).sub
      (hH_deriv hb0 (lt_of_le_of_lt hba ha1) ht.1 ht.2) using 1
    ring
  have hmono : MonotoneOn g (Set.Icc 0 1) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc 0 1)
      (fun t ht => (hg_deriv t ht).continuousAt.continuousWithinAt)
      (fun t ht => (hg_deriv t (interior_subset ht)).differentiableAt.differentiableWithinAt)
      (fun t ht => ?_)
    have ht_mem := interior_subset ht
    rw [(hg_deriv t ht_mem).deriv]
    have h1pa : 0 < 1 + a * t := by nlinarith [ht_mem.1, ht_mem.2]
    have h1ma : 0 < 1 - a * t := by nlinarith [ht_mem.1, ht_mem.2]
    have h1pb : 0 < 1 + b * t := by nlinarith [ht_mem.1, ht_mem.2]
    have h1mb : 0 < 1 - b * t := by nlinarith [ht_mem.1, ht_mem.2]
    have hqb_ge1 : 1 ≤ (1 + b * t) / (1 - b * t) := (one_le_div h1mb).mpr (by nlinarith [ht_mem.1])
    have hq_le : (1 + b * t) / (1 - b * t) ≤ (1 + a * t) / (1 - a * t) := by
      rw [div_le_div_iff₀ h1mb h1ma]; nlinarith [ht_mem.1]
    have hlog_b_nonneg : 0 ≤ Real.log ((1 + b * t) / (1 - b * t)) := Real.log_nonneg hqb_ge1
    have hlog_le : Real.log ((1 + b * t) / (1 - b * t)) ≤ Real.log ((1 + a * t) / (1 - a * t)) :=
      Real.log_le_log (div_pos h1pb h1mb) hq_le
    have hnum : 0 ≤ a * Real.log ((1 + a * t) / (1 - a * t)) -
        b * Real.log ((1 + b * t) / (1 - b * t)) := by nlinarith
    exact div_nonneg hnum hlog2.le
  have hle := hmono ⟨hu0, hu1⟩ ⟨by norm_num, le_rfl⟩ hu1
  simpa [g] using hle

/-- Confirmed erratum `e006` (part 2 — **Refutation of Example 3**, Sec. 3 p. 13):
at Example 3's exact two-qubit state (`d = 0`, `D = 2`, `c₁ = 0.2 = 1/5`, `c₂ = 0.35 = 7/20`,
`c₃ = 0.1 = 1/10`) and bit-flip channel parameter `γ = 0.9 = 9/10`, for **EVERY** real
weak-measurement strength `x : ℝ` (including `x = 4`),
`0 < superQuantumDiscord 0 x ρ - superQuantumDiscord 0 x ρ̃`!
This refutes the paper's printed numerical value `SD(ρ) - SD(ρ̃) = -0.0180` and its claim
`SD(ρ) ≤ SD(ρ̃)` that the channel increases super quantum discord on Example 3. -/
theorem erratum_e006_example3_positive_diff (x : ℝ) :
    let ρ : MState (Fin 2 × Fin 2) := threeTermState 0 (1 / 5) (7 / 20) (1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let ρOut : MState (Fin 2 × Fin 2) := bitFlipThreeTermState 0 (1 / 5) (7 / 20) (1 / 10) (9 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    0 < superQuantumDiscord 0 x ρ - superQuantumDiscord 0 x ρOut := by
  dsimp only
  let ρ : MState (Fin 2 × Fin 2) := threeTermState 0 (1 / 5) (7 / 20) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let ρOut : MState (Fin 2 × Fin 2) := bitFlipThreeTermState 0 (1 / 5) (7 / 20) (1 / 10) (9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Express exact SD(ρ) - SD(ρOut) at d = 0 (D = 2) using superQuantumDiscord_eq_special_dim2!
  have hSD0 : superQuantumDiscord 0 x ρ =
      I_bit ρ - (1 / 2 : ℝ) * paperH ((7 / 20 : ℝ) * |Real.tanh x|) := by
    rw [(superQuantumDiscord_eq_special_dim2 x ρ).2]
    unfold specialSuperDiscord
    have hm := threeTermState_m 0 (1 / 5) (7 / 20) (1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [(theorem21_repaired_exact 0 (1 / 5) (7 / 20) (1 / 10) ρ hm).1 x]
    norm_num
  have hSD1 : superQuantumDiscord 0 x ρOut =
      I_bit ρOut - (1 / 2 : ℝ) * paperH ((7 / 25 : ℝ) * |Real.tanh x|) := by
    rw [(superQuantumDiscord_eq_special_dim2 x ρOut).2]
    unfold specialSuperDiscord
    have h31 := theorem31_repaired 0 (1 / 5) (7 / 20) (1 / 10) (9 / 10) x
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    rw [h31.1]
    norm_num
  have htx1 : |Real.tanh x| ≤ 1 := abs_le.mpr
    ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩
  have hH_bound : paperH ((7 / 20 : ℝ) * |Real.tanh x|) - paperH ((7 / 25 : ℝ) * |Real.tanh x|) ≤
      paperH (7 / 20) - paperH (7 / 25) :=
    paperH_diff_le_at_one (by norm_num) (by norm_num) (by norm_num) (abs_nonneg _) htx1
  -- So it suffices to show 0 < 4 * Real.log 2 * ((I_bit ρ - I_bit ρOut) - (1/2) * (paperH (7/20) - paperH (7/25)))!
  have hI0 : I_bit ρ =
      ((19 / 20 : ℝ) * Real.log (19 / 20) + (5 / 4 : ℝ) * Real.log (5 / 4) +
        (29 / 20 : ℝ) * Real.log (29 / 20) + (7 / 20 : ℝ) * Real.log (7 / 20)) / (4 * Real.log 2) := by
    have h := (threeTermState_entropy_and_I_bit 0 (1 / 5) (7 / 20) (1 / 10)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    rw [h]; unfold Real.negMulLog; norm_num; ring
  have hI1 : I_bit ρOut =
      ((29 / 25 : ℝ) * Real.log (29 / 25) + (7 / 5 : ℝ) * Real.log (7 / 5) +
        (11 / 25 : ℝ) * Real.log (11 / 25)) / (4 * Real.log 2) := by
    have h := (theorem31_repaired 0 (1 / 5) (7 / 20) (1 / 10) (9 / 10) x
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2.2
    rw [h]; unfold Real.negMulLog; norm_num; ring
  have hH_eval : ∀ r : ℝ, paperH r =
      ((1 + r) * Real.log (1 + r) + (1 - r) * Real.log (1 - r)) / Real.log 2 := by
    intro r; unfold paperH Real.negMulLog; ring
  -- Evaluate rational bounds for all 11 logs via log_one_add_div_one_sub_bounds!
  have hlog_gt1 : ∀ {p q : ℝ}, 0 < q → q < p →
      let u : ℝ := (p - q) / (p + q)
      2 * (u + u ^ 3 / 3) ≤ Real.log (p / q) ∧
        Real.log (p / q) ≤ 2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2))) := by
    intro p q hq hqp
    dsimp only
    have hu0 : 0 ≤ (p - q) / (p + q) := div_nonneg (by linarith) (by linarith)
    have hu1 : (p - q) / (p + q) < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hrat : (1 + (p - q) / (p + q)) / (1 - (p - q) / (p + q)) = p / q := by
      have hpq : p + q ≠ 0 := by linarith
      field_simp [hpq, hq.ne']; ring
    rw [← hrat]
    exact log_one_add_div_one_sub_bounds hu0 hu1
  have hlog_lt1 : ∀ {p q : ℝ}, 0 < p → p < q →
      let u : ℝ := (q - p) / (q + p);
      -(2 * (u + u ^ 3 / 3 + u ^ 5 / (5 * (1 - u ^ 2)))) ≤ Real.log (p / q) ∧
        Real.log (p / q) ≤ -(2 * (u + u ^ 3 / 3)) := by
    intro p q hp hpq
    dsimp only
    have hb := hlog_gt1 hp hpq
    dsimp only at hb
    have hneg : Real.log (p / q) = -Real.log (q / p) := by
      rw [Real.log_div hp.ne' (by linarith), Real.log_div (by linarith) hp.ne']; ring
    rw [hneg]
    exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  -- Need lower bounds on: log(19/20), log(5/4), log(29/20), log(7/20), log(32/25), log(18/25)
  -- Need upper bounds on: log(29/25), log(7/5), log(11/25), log(27/20), log(13/20)
  have hb_19_20 := (hlog_lt1 (p := 19) (q := 20) (by norm_num) (by norm_num)).1
  have hb_5_4 := (hlog_gt1 (p := 5) (q := 4) (by norm_num) (by norm_num)).1
  have hb_29_20 := (hlog_gt1 (p := 29) (q := 20) (by norm_num) (by norm_num)).1
  have hb_7_20 := (hlog_lt1 (p := 7) (q := 20) (by norm_num) (by norm_num)).1
  have hb_32_25 := (hlog_gt1 (p := 32) (q := 25) (by norm_num) (by norm_num)).1
  have hb_18_25 := (hlog_lt1 (p := 18) (q := 25) (by norm_num) (by norm_num)).1
  have hb_29_25 := (hlog_gt1 (p := 29) (q := 25) (by norm_num) (by norm_num)).2
  have hb_7_5 := (hlog_gt1 (p := 7) (q := 5) (by norm_num) (by norm_num)).2
  have hb_11_25 := (hlog_lt1 (p := 11) (q := 25) (by norm_num) (by norm_num)).2
  have hb_27_20 := (hlog_gt1 (p := 27) (q := 20) (by norm_num) (by norm_num)).2
  have hb_13_20 := (hlog_lt1 (p := 13) (q := 20) (by norm_num) (by norm_num)).2
  norm_num at hb_19_20 hb_5_4 hb_29_20 hb_7_20 hb_32_25 hb_18_25 hb_29_25 hb_7_5 hb_11_25 hb_27_20 hb_13_20
  have hnum_pos :
      0 < ((19 / 20 : ℝ) * Real.log (19 / 20) + (5 / 4 : ℝ) * Real.log (5 / 4) +
          (29 / 20 : ℝ) * Real.log (29 / 20) + (7 / 20 : ℝ) * Real.log (7 / 20)) -
        ((29 / 25 : ℝ) * Real.log (29 / 25) + (7 / 5 : ℝ) * Real.log (7 / 5) +
          (11 / 25 : ℝ) * Real.log (11 / 25)) -
        2 * (((27 / 20 : ℝ) * Real.log (27 / 20) + (13 / 20 : ℝ) * Real.log (13 / 20)) -
          ((32 / 25 : ℝ) * Real.log (32 / 25) + (18 / 25 : ℝ) * Real.log (18 / 25))) := by
    linarith
  have hstatic_pos : 0 < (I_bit ρ - I_bit ρOut) - (1 / 2 : ℝ) * (paperH (7 / 20) - paperH (7 / 25)) := by
    rw [hI0, hI1, hH_eval (7 / 20), hH_eval (7 / 25)]
    have h1 : (1 : ℝ) + 7 / 20 = 27 / 20 := by norm_num
    have h2 : (1 : ℝ) - 7 / 20 = 13 / 20 := by norm_num
    have h3 : (1 : ℝ) + 7 / 25 = 32 / 25 := by norm_num
    have h4 : (1 : ℝ) - 7 / 25 = 18 / 25 := by norm_num
    rw [h1, h2, h3, h4]
    have hdiv_pos : 0 < (((19 / 20 : ℝ) * Real.log (19 / 20) + (5 / 4 : ℝ) * Real.log (5 / 4) +
          (29 / 20 : ℝ) * Real.log (29 / 20) + (7 / 20 : ℝ) * Real.log (7 / 20)) -
        ((29 / 25 : ℝ) * Real.log (29 / 25) + (7 / 5 : ℝ) * Real.log (7 / 5) +
          (11 / 25 : ℝ) * Real.log (11 / 25)) -
        2 * (((27 / 20 : ℝ) * Real.log (27 / 20) + (13 / 20 : ℝ) * Real.log (13 / 20)) -
          ((32 / 25 : ℝ) * Real.log (32 / 25) + (18 / 25 : ℝ) * Real.log (18 / 25)))) /
        (4 * Real.log 2) := div_pos hnum_pos (by positivity)
    convert hdiv_pos using 1
    field_simp [hlog2.ne']
    ring
  rw [hSD0, hSD1]
  linarith [hH_bound, hstatic_pos]

end

end QatlibQuantumInformation.Papers.SuperDiscord23
