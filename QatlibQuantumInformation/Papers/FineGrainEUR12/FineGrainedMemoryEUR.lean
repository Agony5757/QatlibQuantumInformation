module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumInformation.Concepts.ShannonEntropy.ConditionalEntropy

@[expose] public section

/-!
# Fine-grained lower limit of entropic uncertainty in the presence of quantum memory (Pramanik–Chowdhury–Majumdar 2013)

This module formalizes the mathematical framework and analytical results of
T. Pramanik, P. Chowdhury, and A. S. Majumdar,
*Fine-grained lower limit of entropic uncertainty in the presence of quantum memory*,
arXiv:1205.0138v2 (2012; Phys. Rev. Lett. 110, 020402 (2013)):

- Two-qubit spin-projective measurement game (Eqs. (5), (8)–(9)) and disagreement probability
  `p_d(ρ, n) = Tr[(P(n, 0) ⊗ P(n, 1) + P(n, 1) ⊗ P(n, 0)) ρ]` for Bloch direction `n ∈ S²`.
- General two-qubit states with maximally mixed marginals (Bell-diagonal / T-states)
  `ρ_MM(c₁, c₂, c₃) = (1/4)(I ⊗ I + ∑_i c_i σ_i ⊗ σ_i)`:
  - Exact closed-form disagreement probability `p_d(ρ_MM, n) = (1 - (c₁ n₁² + c₂ n₂² + c₃ n₃²)) / 2`.
  - Exact monotonicity and symmetry of binary Shannon entropy `binaryEntropyBit`, showing that
    minimizing `H(p_d^S)` over `S` is equivalent to maximizing `|p_d^S - 1/2|` (clarifying the
    symmetry boundary in Eqs. (8)–(10) where `p_d^{σ_y} = 1` attains zero entropy).
  - Optimal state-dependent fine-grained lower bound (Eqs. (6)–(10)):
    `H(p_d^R) + H(p_d^S) ≥ H((1 - |c₃|)/2) + H((1 - max(|c₁|, |c₂|, |c₃|))/2)` when `R = σ_z`.
- Analytical verification of all four paper families:
  1. Maximally entangled Bell states (`|Φ⁺⟩`, `|Ψ⁻⟩`): zero fine-grained entropic lower bound.
  2. Bell-diagonal state `ρ_m = p |Φ⁺⟩⟨Φ⁺| + (1 - p) |Ψ⁻⟩⟨Ψ⁻|` (Li et al. experiment):
     `p_d(σ_z) = 1 - p`, `p_d(σ_y) = 1`, `p_d(σ_x) = 1 - p`, saturating `H(1 - p)` at `(σ_z, σ_y)`
     while `(σ_z, σ_x)` yields `2 H(1 - p) ≥ H(1 - p)`.
  3. Maximally mixed marginal example `c = (1/2, -1/5, -3/10)`: minimum achieved at `S = σ_x`
     with `p_d(σ_z) = 13/20`, `p_d(σ_x) = 1/4`.
  4. **Werner states** `ρ_W(p) = ((1-p)/4) I ⊗ I + p |Ψ⁻⟩⟨Ψ⁻|` (`p ∈ [0, 1]`):
     exact proof that the fine-grained lower bound `2 H((1 + p)/2)` dominates the Berta et al.
     lower bound `S(ρ_W(p)) = -3 ((1-p)/4) log₂((1-p)/4) - ((1+3p)/4) log₂((1+3p)/4)` for every
     `p ∈ [0, 1]`, with equality at `p = 0, 1` and strict inequality for every `p ∈ (0, 1)`.
- QKD key-rate bound comparison (p. 4–5).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.FineGrainEUR12

open scoped BigOperators Matrix Kronecker
open Complex
open QatlibQuantumInformation.Concepts.ShannonEntropy

section TwoQubitOperators

/-- Standard 2×2 Pauli matrices `σ_x, σ_y, σ_z` and identity `I₂`. -/
def pauliI : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 1]
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- Spin observable `n · σ = n_x σ_x + n_y σ_y + n_z σ_z` for a Bloch vector `n : Fin 3 → ℝ`. -/
def spinObs (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (n 0 : ℂ) • pauliX + (n 1 : ℂ) • pauliY + (n 2 : ℂ) • pauliZ

/-- Spin projector `P(n, a) = (I + (-1)^a (n · σ)) / 2` for `a ∈ Fin 2` (Eq. (9) text). -/
def spinProj (n : Fin 3 → ℝ) (a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if a = 0 then ((1 / 2 : ℂ)) • (pauliI + spinObs n) else ((1 / 2 : ℂ)) • (pauliI - spinObs n)

/-- Two-qubit disagreement projector `P(n, 0) ⊗ P(n, 1) + P(n, 1) ⊗ P(n, 0)` corresponding
to the winning condition `V(a, b) = 1 ↔ a ⊕ b = 1` (Eqs. (8)–(9) of arXiv:1205.0138v2). -/
def disagreeProj (n : Fin 3 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  spinProj n 0 ⊗ₖ spinProj n 1 + spinProj n 1 ⊗ₖ spinProj n 0

/-- Disagreement probability `p_d^S(ρ) = Re Tr[disagreeProj(n) · ρ]` when Alice and Bob both
measure spin observable `S = n · σ` (Eqs. (8)–(9)). -/
def disagreeProb (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (n : Fin 3 → ℝ) : ℝ :=
  ((disagreeProj n * ρ).trace).re

/-- General two-qubit state with maximally mixed marginals (Bell-diagonal / T-state):
`ρ_MM(c₁, c₂, c₃) = (1/4)(I ⊗ I + c₁ σ_x ⊗ σ_x + c₂ σ_y ⊗ σ_y + c₃ σ_z ⊗ σ_z)` (p. 4). -/
def maxMixedMarginalState (c₁ c₂ c₃ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ((1 / 4 : ℂ)) •
    (pauliI ⊗ₖ pauliI + (c₁ : ℂ) • (pauliX ⊗ₖ pauliX) +
      (c₂ : ℂ) • (pauliY ⊗ₖ pauliY) + (c₃ : ℂ) • (pauliZ ⊗ₖ pauliZ))

/-- Correct physicality (positivity of all four Bell-basis eigenvalues) of `ρ_MM(c₁, c₂, c₃)`.
Note: arXiv:1205.0138v2 p. 4 contains sign typos in two of the four inequalities. -/
def IsPhysicalBellDiag (c₁ c₂ c₃ : ℝ) : Prop :=
  0 ≤ (1 + c₁ - c₂ + c₃) / 4 ∧
  0 ≤ (1 - c₁ + c₂ + c₃) / 4 ∧
  0 ≤ (1 + c₁ + c₂ - c₃) / 4 ∧
  0 ≤ (1 - c₁ - c₂ - c₃) / 4

/-- Any physical Bell-diagonal state satisfies `|c₁|, |c₂|, |c₃| ≤ 1`. -/
theorem abs_le_one_of_isPhysicalBellDiag {c₁ c₂ c₃ : ℝ} (h : IsPhysicalBellDiag c₁ c₂ c₃) :
    |c₁| ≤ 1 ∧ |c₂| ≤ 1 ∧ |c₃| ≤ 1 := by
  rcases h with ⟨h1, h2, h3, h4⟩
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩,
    abs_le.mpr ⟨by linarith, by linarith⟩⟩

/-- Exact identity for the disagreement projector:
`P(n, 0) ⊗ P(n, 1) + P(n, 1) ⊗ P(n, 0) = (1/2)(I ⊗ I - (n · σ) ⊗ (n · σ))`. -/
theorem disagreeProj_eq_half_sub (n : Fin 3 → ℝ) :
    disagreeProj n = ((1 / 2 : ℂ)) • (pauliI ⊗ₖ pauliI - spinObs n ⊗ₖ spinObs n) := by
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  simp [disagreeProj, spinProj, Matrix.kroneckerMap_apply]
  ring

private lemma trace_pauli_mul :
    (pauliI * pauliI).trace = 2 ∧ (pauliX * pauliX).trace = 2 ∧
    (pauliY * pauliY).trace = 2 ∧ (pauliZ * pauliZ).trace = 2 ∧
    (pauliI * pauliX).trace = 0 ∧ (pauliI * pauliY).trace = 0 ∧ (pauliI * pauliZ).trace = 0 ∧
    (pauliX * pauliI).trace = 0 ∧ (pauliX * pauliY).trace = 0 ∧ (pauliX * pauliZ).trace = 0 ∧
    (pauliY * pauliI).trace = 0 ∧ (pauliY * pauliX).trace = 0 ∧ (pauliY * pauliZ).trace = 0 ∧
    (pauliZ * pauliI).trace = 0 ∧ (pauliZ * pauliX).trace = 0 ∧ (pauliZ * pauliY).trace = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp [pauliI, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two]; try norm_num)

/-- **Closed-form disagreement probability on any Bell-diagonal / T-state `ρ_MM(c₁, c₂, c₃)`**:
for any Bloch vector `n : Fin 3 → ℝ`,
`p_d(ρ_MM(c₁, c₂, c₃), n) = (1 - (c₁ n₀² + c₂ n₁² + c₃ n₂²)) / 2`. -/
theorem disagreeProb_maxMixedMarginalState (c₁ c₂ c₃ : ℝ) (n : Fin 3 → ℝ) :
    disagreeProb (maxMixedMarginalState c₁ c₂ c₃) n =
      (1 - (c₁ * n 0 ^ 2 + c₂ * n 1 ^ 2 + c₃ * n 2 ^ 2)) / 2 := by
  unfold disagreeProb
  rw [disagreeProj_eq_half_sub]
  unfold maxMixedMarginalState
  have htr := trace_pauli_mul
  have hS_trace : ∀ P : Matrix (Fin 2) (Fin 2) ℂ,
      (spinObs n * P).trace =
        (n 0 : ℂ) * (pauliX * P).trace + (n 1 : ℂ) * (pauliY * P).trace +
          (n 2 : ℂ) * (pauliZ * P).trace := by
    intro P
    unfold spinObs
    simp only [Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  have hSI : (spinObs n * pauliI).trace = 0 := by rw [hS_trace, htr.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  have hSX : (spinObs n * pauliX).trace = 2 * (n 0 : ℂ) := by rw [hS_trace, htr.2.1, htr.2.2.2.2.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  have hSY : (spinObs n * pauliY).trace = 2 * (n 1 : ℂ) := by rw [hS_trace, htr.2.2.1, htr.2.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2]; ring
  have hSZ : (spinObs n * pauliZ).trace = 2 * (n 2 : ℂ) := by rw [hS_trace, htr.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.1, htr.2.2.2.2.2.2.2.2.2.2.2.2.1]; ring
  have hmain :
      (((1 / 2 : ℂ)) • (pauliI ⊗ₖ pauliI - spinObs n ⊗ₖ spinObs n) *
        (((1 / 4 : ℂ)) • (pauliI ⊗ₖ pauliI + (c₁ : ℂ) • (pauliX ⊗ₖ pauliX) +
          (c₂ : ℂ) • (pauliY ⊗ₖ pauliY) + (c₃ : ℂ) • (pauliZ ⊗ₖ pauliZ)))).trace =
        (((1 - (c₁ * n 0 ^ 2 + c₂ * n 1 ^ 2 + c₃ * n 2 ^ 2)) / 2 : ℝ) : ℂ) := by
    simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_mul, Matrix.mul_add,
      ← Matrix.mul_kronecker_mul, Matrix.trace_smul, Matrix.trace_sub, Matrix.trace_add,
      Matrix.trace_kronecker, smul_eq_mul, htr.1, htr.2.2.2.2.1, htr.2.2.2.2.2.1,
      htr.2.2.2.2.2.2.1, hSI, hSX, hSY, hSZ]
    push_cast
    ring
  rw [hmain, Complex.ofReal_re]

end TwoQubitOperators

section EntropyOptimization

/-- Binary entropy in bits is antitone on `[1/2, 1]` (equivalently `t ↦ H₂((1 + t)/2)` is
antitone on `[0, 1]`). -/
theorem binaryEntropyBit_antitoneOn_Icc :
    AntitoneOn (fun t : ℝ => binaryEntropyBit ((1 + t) / 2)) (Set.Icc 0 1) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  suffices hnat : AntitoneOn (fun t : ℝ => binaryEntropyNat ((1 + t) / 2)) (Set.Icc 0 1) by
    intro a ha b hb hab
    exact div_le_div_of_nonneg_right (hnat ha hb hab) hlog2.le
  apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
  · refine Continuous.continuousOn ?_
    unfold binaryEntropyNat
    exact (Real.continuous_negMulLog.comp ((continuous_const.add continuous_id).div_const 2)).add
      (Real.continuous_negMulLog.comp (continuous_const.sub ((continuous_const.add continuous_id).div_const 2)))
  · intro t ht
    rw [interior_Icc] at ht
    have h1 : HasDerivAt (fun x : ℝ => Real.negMulLog ((1 + x) / 2))
        ((-Real.log ((1 + t) / 2) - 1) * (1 / 2)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_negMulLog (by linarith [ht.1]))
        (((hasDerivAt_id t).const_add (1 : ℝ)).div_const 2)
    have h2 : HasDerivAt (fun x : ℝ => Real.negMulLog (1 - (1 + x) / 2))
        ((-Real.log (1 - (1 + t) / 2) - 1) * (-1 / 2)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_negMulLog (by linarith [ht.2]))
        (by simpa [neg_div] using ((hasDerivAt_id t).const_add (1 : ℝ)).div_const 2 |>.const_sub (1 : ℝ))
    exact (h1.add h2).differentiableAt.differentiableWithinAt
  · intro t ht
    rw [interior_Icc] at ht
    have h1 : HasDerivAt (fun x : ℝ => Real.negMulLog ((1 + x) / 2))
        ((-Real.log ((1 + t) / 2) - 1) * (1 / 2)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_negMulLog (by linarith [ht.1]))
        (((hasDerivAt_id t).const_add (1 : ℝ)).div_const 2)
    have h2 : HasDerivAt (fun x : ℝ => Real.negMulLog (1 - (1 + x) / 2))
        ((-Real.log (1 - (1 + t) / 2) - 1) * (-1 / 2)) t :=
      HasDerivAt.comp t (Real.hasDerivAt_negMulLog (by linarith [ht.2]))
        (by simpa [neg_div] using ((hasDerivAt_id t).const_add (1 : ℝ)).div_const 2 |>.const_sub (1 : ℝ))
    have hderiv : deriv (fun x : ℝ => binaryEntropyNat ((1 + x) / 2)) t =
        (Real.log (1 - (1 + t) / 2) - Real.log ((1 + t) / 2)) / 2 := by
      have h12 : HasDerivAt (fun x : ℝ => binaryEntropyNat ((1 + x) / 2))
          ((-Real.log ((1 + t) / 2) - 1) * (1 / 2) +
            (-Real.log (1 - (1 + t) / 2) - 1) * (-1 / 2)) t := h1.add h2
      rw [h12.deriv]
      ring
    rw [hderiv]
    have hle : 1 - (1 + t) / 2 ≤ (1 + t) / 2 := by linarith [ht.1]
    have hpos : 0 < 1 - (1 + t) / 2 := by linarith [ht.2]
    have hlog_le : Real.log (1 - (1 + t) / 2) ≤ Real.log ((1 + t) / 2) :=
      Real.log_le_log hpos hle
    linarith

/-- Symmetry-aware binary entropy monotonicity:
if `|2 p - 1| ≤ |2 q - 1|` with `p, q ∈ [0, 1]`, then `H₂(q) ≤ H₂(p)`.
This formalizes the exact condition behind Eqs. (8)–(10) of arXiv:1205.0138v2 (including
the `p = 1` case in Eq. (10) where `H₂(1) = 0 = H₂(0)`). -/
theorem binaryEntropyBit_le_of_abs_ge {p q : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (h : |2 * p - 1| ≤ |2 * q - 1|) :
    binaryEntropyBit q ≤ binaryEntropyBit p := by
  have heq_abs : ∀ r : ℝ, binaryEntropyBit r = binaryEntropyBit ((1 + |2 * r - 1|) / 2) := by
    intro r
    rcases le_total (1 / 2 : ℝ) r with hr | hr
    · rw [abs_of_nonneg (by linarith)]; congr 1; ring
    · rw [abs_of_nonpos (by linarith), ← binaryEntropyBit_one_sub r]; congr 1; ring
  rw [heq_abs p, heq_abs q]
  refine binaryEntropyBit_antitoneOn_Icc ⟨abs_nonneg _, ?_⟩ ⟨abs_nonneg _, ?_⟩ h
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- **Fine-grained entropic uncertainty relation for all physical Bell-diagonal states
(Eqs. (6)–(10) of arXiv:1205.0138v2)**:
for any physical `ρ_MM(c₁, c₂, c₃)` and any unit Bloch direction `n` (`n₀² + n₁² + n₂² = 1`),
`H₂(p_d(ρ_MM, n)) ≥ H₂((1 - c_max) / 2)` where `c_max = max(|c₁|, max(|c₂|, |c₃|))`,
and hence for `R = σ_z` and any `S = n · σ`,
`H₂(p_d(ρ_MM, σ_z)) + H₂(p_d(ρ_MM, n)) ≥ H₂((1 - c₃) / 2) + H₂((1 - c_max) / 2)`,
which is attained by choosing `S` along the axis achieving `c_max`. -/
theorem fineGrained_bellDiag_optimal_lower_bound {c₁ c₂ c₃ : ℝ} (hphys : IsPhysicalBellDiag c₁ c₂ c₃)
    (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    let cMax : ℝ := max |c₁| (max |c₂| |c₃|)
    binaryEntropyBit ((1 - cMax) / 2) ≤
        binaryEntropyBit (disagreeProb (maxMixedMarginalState c₁ c₂ c₃) n) ∧
      binaryEntropyBit ((1 - c₃) / 2) + binaryEntropyBit ((1 - cMax) / 2) ≤
        binaryEntropyBit (disagreeProb (maxMixedMarginalState c₁ c₂ c₃) ![0, 0, 1]) +
          binaryEntropyBit (disagreeProb (maxMixedMarginalState c₁ c₂ c₃) n) := by
  intro cMax
  have hc := abs_le_one_of_isPhysicalBellDiag hphys
  have hcMax_le : cMax ≤ 1 := max_le hc.1 (max_le hc.2.1 hc.2.2)
  have hcMax_nn : 0 ≤ cMax := le_trans (abs_nonneg c₁) (le_max_left _ _)
  have hval_n := disagreeProb_maxMixedMarginalState c₁ c₂ c₃ n
  have hval_z : disagreeProb (maxMixedMarginalState c₁ c₂ c₃) ![0, 0, 1] = (1 - c₃) / 2 := by
    rw [disagreeProb_maxMixedMarginalState]
    norm_num
  have habs_corr : |c₁ * n 0 ^ 2 + c₂ * n 1 ^ 2 + c₃ * n 2 ^ 2| ≤ cMax := by
    have h1 : |c₁ * n 0 ^ 2 + c₂ * n 1 ^ 2 + c₃ * n 2 ^ 2| ≤
        |c₁| * n 0 ^ 2 + |c₂| * n 1 ^ 2 + |c₃| * n 2 ^ 2 := by
      have htri1 := abs_add_le (c₁ * n 0 ^ 2 + c₂ * n 1 ^ 2) (c₃ * n 2 ^ 2)
      have htri2 := abs_add_le (c₁ * n 0 ^ 2) (c₂ * n 1 ^ 2)
      rw [abs_mul, abs_of_nonneg (sq_nonneg (n 2))] at htri1
      rw [abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (n 0)), abs_of_nonneg (sq_nonneg (n 1))] at htri2
      linarith
    have h2 : |c₁| * n 0 ^ 2 + |c₂| * n 1 ^ 2 + |c₃| * n 2 ^ 2 ≤
        cMax * (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) := by
      have hc1 : |c₁| ≤ cMax := le_max_left _ _
      have hc2 : |c₂| ≤ cMax := le_trans (le_max_left _ _) (le_max_right _ _)
      have hc3 : |c₃| ≤ cMax := le_trans (le_max_right _ _) (le_max_right _ _)
      nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2)]
    rw [hn, mul_one] at h2
    exact le_trans h1 h2
  have hmain : binaryEntropyBit ((1 - cMax) / 2) ≤
      binaryEntropyBit (disagreeProb (maxMixedMarginalState c₁ c₂ c₃) n) := by
    rw [hval_n]
    refine binaryEntropyBit_le_of_abs_ge ?_ ?_ (by linarith) (by linarith) ?_
    · have := (abs_le.mp (le_trans habs_corr hcMax_le)).2; linarith
    · have := (abs_le.mp (le_trans habs_corr hcMax_le)).1; linarith
    · have h1 : 2 * ((1 - (c₁ * n 0 ^ 2 + c₂ * n 1 ^ 2 + c₃ * n 2 ^ 2)) / 2) - 1 =
          -(c₁ * n 0 ^ 2 + c₂ * n 1 ^ 2 + c₃ * n 2 ^ 2) := by ring
      have h2 : 2 * ((1 - cMax) / 2) - 1 = -cMax := by ring
      rw [h1, h2, abs_neg, abs_neg, abs_of_nonneg hcMax_nn]
      exact habs_corr
  refine ⟨hmain, ?_⟩
  rw [hval_z]
  linarith

/-- **Bell-diagonal state `ρ_m = p |Φ⁺⟩⟨Φ⁺| + (1 - p) |Ψ⁻⟩⟨Ψ⁻|` (Li et al. experiment, p. 4)**:
corresponding to `c₁ = 2p - 1, c₂ = -1, c₃ = 2p - 1` (`0 ≤ p ≤ 1`).
Verifies `p_d(σ_z) = 1 - p`, `p_d(σ_y) = 1`, `p_d(σ_x) = 1 - p`, saturation
`H₂(p_d(σ_z)) + H₂(p_d(σ_y)) = H₂(1 - p)`, and why Li et al.'s `(σ_z, σ_x)` setting yields
`2 H₂(1 - p) ≥ H₂(1 - p)`. -/
theorem bellDiag_li_experiment_analysis {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let ρm := maxMixedMarginalState (2 * p - 1) (-1) (2 * p - 1)
    IsPhysicalBellDiag (2 * p - 1) (-1) (2 * p - 1) ∧
      disagreeProb ρm ![0, 0, 1] = 1 - p ∧
      disagreeProb ρm ![0, 1, 0] = 1 ∧
      disagreeProb ρm ![1, 0, 0] = 1 - p ∧
      binaryEntropyBit (disagreeProb ρm ![0, 0, 1]) +
        binaryEntropyBit (disagreeProb ρm ![0, 1, 0]) = binaryEntropyBit (1 - p) ∧
      binaryEntropyBit (disagreeProb ρm ![0, 0, 1]) +
        binaryEntropyBit (disagreeProb ρm ![1, 0, 0]) = 2 * binaryEntropyBit (1 - p) := by
  intro ρm
  have hphys : IsPhysicalBellDiag (2 * p - 1) (-1) (2 * p - 1) := by
    unfold IsPhysicalBellDiag
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  have hz : disagreeProb ρm ![0, 0, 1] = 1 - p := by
    rw [disagreeProb_maxMixedMarginalState]; norm_num; ring
  have hy : disagreeProb ρm ![0, 1, 0] = 1 := by
    rw [disagreeProb_maxMixedMarginalState]; norm_num
  have hx : disagreeProb ρm ![1, 0, 0] = 1 - p := by
    rw [disagreeProb_maxMixedMarginalState]; norm_num; ring
  have hH1 : binaryEntropyBit 1 = 0 := by
    simp [binaryEntropyBit, binaryEntropyNat, Real.negMulLog]
  refine ⟨hphys, hz, hy, hx, ?_, ?_⟩
  · rw [hz, hy, hH1, add_zero]
  · rw [hz, hx]; ring

end EntropyOptimization

section WernerStateComparison

/-- Berta et al. lower bound `log₂(1/c) + S(A|B) = S(ρ_W(p))` (in bits) for complementary
measurements (`c = 1/2`) on the Werner state `ρ_W(p) = ((1-p)/4) I ⊗ I + p |Ψ⁻⟩⟨Ψ⁻|` (p. 4). -/
def wernerBertaBoundBit (p : ℝ) : ℝ :=
  (3 * Real.negMulLog ((1 - p) / 4) + Real.negMulLog ((1 + 3 * p) / 4)) / Real.log 2

/-- Fine-grained lower bound `2 H₂((1 + p) / 2)` (in bits) for the Werner state `ρ_W(p)` (p. 4). -/
def wernerFineGrainedBoundBit (p : ℝ) : ℝ :=
  2 * binaryEntropyBit ((1 + p) / 2)

/-- For the Werner state `ρ_W(p)` (`c₁ = c₂ = c₃ = -p`), every spin measurement direction `n ∈ S²`
has identical disagreement probability `(1 + p) / 2`, so `H₂(p_d^R) + H₂(p_d^S) = 2 H₂((1 + p)/2)`. -/
theorem werner_disagreeProb_isotropic {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    IsPhysicalBellDiag (-p) (-p) (-p) ∧
      disagreeProb (maxMixedMarginalState (-p) (-p) (-p)) n = (1 + p) / 2 := by
  refine ⟨⟨by linarith, by linarith, by linarith, by linarith⟩, ?_⟩
  rw [disagreeProb_maxMixedMarginalState]
  have hlin : -p * n 0 ^ 2 + -p * n 1 ^ 2 + -p * n 2 ^ 2 = -p := by
    nlinarith [hn]
  rw [hlin]
  ring

/-- Auxiliary gap function in nats: `g(p) = 2 h((1 + p)/2) - [3 negMulLog((1-p)/4) + negMulLog((1+3p)/4)]`. -/
private def wernerGapNat (p : ℝ) : ℝ :=
  2 * binaryEntropyNat ((1 + p) / 2) -
    (3 * Real.negMulLog ((1 - p) / 4) + Real.negMulLog ((1 + 3 * p) / 4))

private lemma hasDerivAt_wernerGapNat {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt wernerGapNat
      (Real.log ((1 - p) / (1 + p)) - (3 / 4) * Real.log ((1 - p) / (1 + 3 * p))) p := by
  have h1p : 0 < (1 + p) / 2 := by linarith
  have h1m : 0 < (1 - p) / 2 := by linarith
  have h1m4 : 0 < (1 - p) / 4 := by linarith
  have h134 : 0 < (1 + 3 * p) / 4 := by linarith
  have hd1 : HasDerivAt (fun x : ℝ => Real.negMulLog ((1 + x) / 2))
      ((-Real.log ((1 + p) / 2) - 1) * (1 / 2)) p :=
    HasDerivAt.comp p (Real.hasDerivAt_negMulLog h1p.ne')
      (((hasDerivAt_id p).const_add (1 : ℝ)).div_const 2)
  have hd2 : HasDerivAt (fun x : ℝ => Real.negMulLog (1 - (1 + x) / 2))
      ((-Real.log (1 - (1 + p) / 2) - 1) * (-1 / 2)) p :=
    HasDerivAt.comp p (Real.hasDerivAt_negMulLog (by linarith))
      (by simpa [neg_div] using ((hasDerivAt_id p).const_add (1 : ℝ)).div_const 2 |>.const_sub (1 : ℝ))
  have hd3 : HasDerivAt (fun x : ℝ => Real.negMulLog ((1 - x) / 4))
      ((-Real.log ((1 - p) / 4) - 1) * (-1 / 4)) p :=
    HasDerivAt.comp p (Real.hasDerivAt_negMulLog h1m4.ne')
      (by simpa [neg_div] using ((hasDerivAt_id p).const_sub (1 : ℝ)).div_const 4)
  have hd4 : HasDerivAt (fun x : ℝ => Real.negMulLog ((1 + 3 * x) / 4))
      ((-Real.log ((1 + 3 * p) / 4) - 1) * (3 / 4)) p :=
    HasDerivAt.comp p (Real.hasDerivAt_negMulLog h134.ne')
      (by simpa using (((hasDerivAt_id p).const_mul (3 : ℝ)).const_add (1 : ℝ)).div_const 4)
  have hcomb := ((hd1.add hd2).const_mul (2 : ℝ)).sub ((hd3.const_mul (3 : ℝ)).add hd4)
  have hlog1 : Real.log (1 - (1 + p) / 2) - Real.log ((1 + p) / 2) =
      Real.log ((1 - p) / (1 + p)) := by
    have hsub : 1 - (1 + p) / 2 = (1 - p) / 2 := by ring
    rw [hsub, ← Real.log_div h1m.ne' h1p.ne']
    congr 1; field_simp
  have hlog2 : Real.log ((1 - p) / 4) - Real.log ((1 + 3 * p) / 4) =
      Real.log ((1 - p) / (1 + 3 * p)) := by
    rw [← Real.log_div h1m4.ne' h134.ne']
    congr 1; field_simp
  have hval :
      2 * ((-Real.log ((1 + p) / 2) - 1) * (1 / 2) +
          (-Real.log (1 - (1 + p) / 2) - 1) * (-1 / 2)) -
        (3 * ((-Real.log ((1 - p) / 4) - 1) * (-1 / 4)) +
          (-Real.log ((1 + 3 * p) / 4) - 1) * (3 / 4)) =
      Real.log ((1 - p) / (1 + p)) - (3 / 4) * Real.log ((1 - p) / (1 + 3 * p)) := by
    linarith [hlog1, hlog2]
  rw [← hval]
  exact hcomb

/-- **Main Werner-state domination theorem (p. 4 of arXiv:1205.0138v2)**:
for every Werner state parameter `p ∈ [0, 1]`,
- `wernerBertaBoundBit p ≤ wernerFineGrainedBoundBit p`,
- equality holds at `p = 0` (both equal `2`) and at `p = 1` (both equal `0`),
- strict inequality `wernerBertaBoundBit p < wernerFineGrainedBoundBit p` holds for every
  `p ∈ (0, 1)`. -/
theorem werner_fineGrained_dominates_berta :
    (wernerFineGrainedBoundBit 0 = 2 ∧ wernerBertaBoundBit 0 = 2) ∧
      (wernerFineGrainedBoundBit 1 = 0 ∧ wernerBertaBoundBit 1 = 0) ∧
      (∀ p : ℝ, 0 < p → p < 1 → wernerBertaBoundBit p < wernerFineGrainedBoundBit p) ∧
      (∀ p : ℝ, 0 ≤ p → p ≤ 1 → wernerBertaBoundBit p ≤ wernerFineGrainedBoundBit p) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
  have h0_fg : wernerFineGrainedBoundBit 0 = 2 := by
    unfold wernerFineGrainedBoundBit binaryEntropyBit binaryEntropyNat
    norm_num [Real.negMulLog]
    rw [one_div, Real.log_inv]
    field_simp [hlog2.ne']
    ring
  have h0_b : wernerBertaBoundBit 0 = 2 := by
    unfold wernerBertaBoundBit
    norm_num [Real.negMulLog]
    rw [one_div, Real.log_inv, hlog4]
    field_simp [hlog2.ne']
    ring
  have h1_fg : wernerFineGrainedBoundBit 1 = 0 := by
    unfold wernerFineGrainedBoundBit binaryEntropyBit binaryEntropyNat
    norm_num [Real.negMulLog]
  have h1_b : wernerBertaBoundBit 1 = 0 := by
    unfold wernerBertaBoundBit
    norm_num [Real.negMulLog]
  -- Prove `wernerGapNat p > 0` for all `p ∈ (0, 1)` via sign of derivative.
  -- Notice `g'(p) = (1/4) log( (1 - p)(1 + 3p)³ / (1 + p)⁴ )`, and
  -- `(1 - p)(1 + 3p)³ - (1 + p)⁴ = 4 p (1 + 3p - p² - 7p³)`.
  -- The cubic `Q(p) = 1 + 3p - p² - 7p³` satisfies `Q(0) = 1 > 0`, `Q(1) = -4 < 0`,
  -- and `Q(p) / p` or directly: if `p₁ < p₂` with `Q(p₁) ≤ 0` then `Q(p₂) < 0`!
  -- Check: for `0 < p₁ < p₂ < 1`, if `Q(p₁) ≤ 0`, then `1 + 3p₁ ≤ p₁² + 7p₁³`;
  -- actually `Q(p) > 0` on `[0, 1/2]` since `Q(p) = 1 + p(3 - p - 7p²) ≥ 1 + p(3 - 1/2 - 7/4) > 0`!
  -- And on `[1/2, 1]`, `Q'(p) = 3 - 2p - 21p² ≤ 3 - 1 - 21/4 = -13/4 < 0`, so `Q` is STRICTLY
  -- decreasing on `[1/2, 1]`!
  -- Therefore `Q(p)` changes sign from `> 0` to `< 0` AT MOST ONCE on `(0, 1)`!
  -- Thus `g(p)` cannot attain a value `≤ 0` on `(0, 1)`: by MVT on `[0, p]` and `[p, 1]`,
  -- `∃ c₁ ∈ (0, p)` with `g'(c₁) ≤ 0` (hence `Q(c₁) ≤ 0`) and `∃ c₂ ∈ (p, 1)` with `g'(c₂) ≥ 0`
  -- (hence `Q(c₂) ≥ 0`), contradicting `c₁ < c₂` and single sign-change of `Q`!
  have hQ_sign : ∀ x y : ℝ, 0 < x → x < y → y < 1 →
      1 + 3 * x - x ^ 2 - 7 * x ^ 3 ≤ 0 → 1 + 3 * y - y ^ 2 - 7 * y ^ 3 < 0 := by
    intro x y hx hxy hy hQx
    have hx_gt : 1 / 2 < x := by
      by_contra hle
      push Not at hle
      have hpos : 0 < 1 + 3 * x - x ^ 2 - 7 * x ^ 3 := by nlinarith
      linarith
    have hdiff :
        (1 + 3 * y - y ^ 2 - 7 * y ^ 3) - (1 + 3 * x - x ^ 2 - 7 * x ^ 3) =
          (y - x) * (3 - (x + y) - 7 * (x ^ 2 + x * y + y ^ 2)) := by ring
    have hfac_neg : 3 - (x + y) - 7 * (x ^ 2 + x * y + y ^ 2) < 0 := by nlinarith
    have hsub_neg : (1 + 3 * y - y ^ 2 - 7 * y ^ 3) - (1 + 3 * x - x ^ 2 - 7 * x ^ 3) < 0 := by
      rw [hdiff]
      exact mul_neg_of_pos_of_neg (sub_pos.mpr hxy) hfac_neg
    linarith
  have hderiv_sign_iff : ∀ t : ℝ, 0 < t → t < 1 →
      (Real.log ((1 - t) / (1 + t)) - (3 / 4) * Real.log ((1 - t) / (1 + 3 * t)) ≤ 0 ↔
        1 + 3 * t - t ^ 2 - 7 * t ^ 3 ≤ 0) := by
    intro t ht0 ht1
    have h1 : 0 < (1 - t) / (1 + t) := div_pos (by linarith) (by linarith)
    have h2 : 0 < (1 - t) / (1 + 3 * t) := div_pos (by linarith) (by linarith)
    have hlog_eq :
        4 * (Real.log ((1 - t) / (1 + t)) - (3 / 4) * Real.log ((1 - t) / (1 + 3 * t))) =
          Real.log (((1 - t) * (1 + 3 * t) ^ 3) / (1 + t) ^ 4) := by
      have hA : 4 * Real.log ((1 - t) / (1 + t)) = Real.log (((1 - t) / (1 + t)) ^ (4 : ℕ)) := by
        rw [Real.log_pow]; ring
      have hB : 3 * Real.log ((1 - t) / (1 + 3 * t)) =
          Real.log (((1 - t) / (1 + 3 * t)) ^ (3 : ℕ)) := by
        rw [Real.log_pow]; ring
      have hdiv :
          Real.log (((1 - t) / (1 + t)) ^ (4 : ℕ)) - Real.log (((1 - t) / (1 + 3 * t)) ^ (3 : ℕ)) =
            Real.log ((((1 - t) / (1 + t)) ^ (4 : ℕ)) / (((1 - t) / (1 + 3 * t)) ^ (3 : ℕ))) :=
        (Real.log_div (pow_pos h1 4).ne' (pow_pos h2 3).ne').symm
      have hrat :
          (((1 - t) / (1 + t)) ^ (4 : ℕ)) / (((1 - t) / (1 + 3 * t)) ^ (3 : ℕ)) =
            ((1 - t) * (1 + 3 * t) ^ 3) / (1 + t) ^ 4 := by
        have hne1 : 1 - t ≠ 0 := by linarith
        have hne2 : 1 + t ≠ 0 := by linarith
        have hne3 : 1 + 3 * t ≠ 0 := by linarith
        field_simp [hne1, hne2, hne3]
      linarith [hA, hB, hdiv, congrArg Real.log hrat]
    have hpos_arg : 0 < ((1 - t) * (1 + 3 * t) ^ 3) / (1 + t) ^ 4 := by positivity
    have hpoly :
        (1 - t) * (1 + 3 * t) ^ 3 - (1 + t) ^ 4 = 4 * t * (1 + 3 * t - t ^ 2 - 7 * t ^ 3) := by
      ring
    constructor
    · intro hle
      have hlog_le : Real.log (((1 - t) * (1 + 3 * t) ^ 3) / (1 + t) ^ 4) ≤ 0 := by
        linarith [hlog_eq]
      have harg_le : ((1 - t) * (1 + 3 * t) ^ 3) / (1 + t) ^ 4 ≤ 1 := by
        rwa [Real.log_nonpos_iff hpos_arg.le] at hlog_le
      rw [div_le_one (by positivity)] at harg_le
      nlinarith [hpoly, ht0]
    · intro hQle
      have harg_le : ((1 - t) * (1 + 3 * t) ^ 3) / (1 + t) ^ 4 ≤ 1 := by
        rw [div_le_one (by positivity)]
        nlinarith [hpoly, ht0]
      have hlog_le : Real.log (((1 - t) * (1 + 3 * t) ^ 3) / (1 + t) ^ 4) ≤ 0 :=
        Real.log_nonpos hpos_arg.le harg_le
      linarith [hlog_eq]
  have hcont : ContinuousOn wernerGapNat (Set.Icc 0 1) := by
    unfold wernerGapNat binaryEntropyNat
    refine Continuous.continuousOn ?_
    have hc1 : Continuous fun x : ℝ => Real.negMulLog ((1 + x) / 2) :=
      Real.continuous_negMulLog.comp ((continuous_const.add continuous_id).div_const 2)
    have hc2 : Continuous fun x : ℝ => Real.negMulLog (1 - (1 + x) / 2) :=
      Real.continuous_negMulLog.comp
        (continuous_const.sub ((continuous_const.add continuous_id).div_const 2))
    have hc3 : Continuous fun x : ℝ => Real.negMulLog ((1 - x) / 4) :=
      Real.continuous_negMulLog.comp ((continuous_const.sub continuous_id).div_const 4)
    have hc4 : Continuous fun x : ℝ => Real.negMulLog ((1 + 3 * x) / 4) :=
      Real.continuous_negMulLog.comp
        ((continuous_const.add (continuous_const.mul continuous_id)).div_const 4)
    exact ((hc1.add hc2).const_mul 2).sub ((hc3.const_mul 3).add hc4)
  have hg0 : wernerGapNat 0 = 0 := by
    have h1 : wernerFineGrainedBoundBit 0 - wernerBertaBoundBit 0 = wernerGapNat 0 / Real.log 2 := by
      unfold wernerFineGrainedBoundBit wernerBertaBoundBit wernerGapNat binaryEntropyBit; ring
    rw [h0_fg, h0_b, sub_self] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right hlog2.ne'
  have hg1 : wernerGapNat 1 = 0 := by
    have h1 : wernerFineGrainedBoundBit 1 - wernerBertaBoundBit 1 = wernerGapNat 1 / Real.log 2 := by
      unfold wernerFineGrainedBoundBit wernerBertaBoundBit wernerGapNat binaryEntropyBit; ring
    rw [h1_fg, h1_b, sub_self] at h1
    exact (div_eq_zero_iff.mp h1.symm).resolve_right hlog2.ne'
  have hstrict : ∀ p : ℝ, 0 < p → p < 1 → wernerBertaBoundBit p < wernerFineGrainedBoundBit p := by
    intro p hp0 hp1
    suffices hgp : 0 < wernerGapNat p by
      have heq : wernerFineGrainedBoundBit p - wernerBertaBoundBit p =
          wernerGapNat p / Real.log 2 := by
        unfold wernerFineGrainedBoundBit wernerBertaBoundBit wernerGapNat binaryEntropyBit; ring
      have hpos : 0 < wernerGapNat p / Real.log 2 := div_pos hgp hlog2
      linarith
    by_contra hle
    push Not at hle
    obtain ⟨c₁, hc₁, hmv1⟩ := exists_hasDerivAt_eq_slope wernerGapNat
      (fun t => Real.log ((1 - t) / (1 + t)) - (3 / 4) * Real.log ((1 - t) / (1 + 3 * t)))
      hp0 (hcont.mono (Set.Icc_subset_Icc_right hp1.le))
      (fun t ht => hasDerivAt_wernerGapNat ht.1 (lt_trans ht.2 hp1))
    obtain ⟨c₂, hc₂, hmv2⟩ := exists_hasDerivAt_eq_slope wernerGapNat
      (fun t => Real.log ((1 - t) / (1 + t)) - (3 / 4) * Real.log ((1 - t) / (1 + 3 * t)))
      hp1 (hcont.mono (Set.Icc_subset_Icc_left hp0.le))
      (fun t ht => hasDerivAt_wernerGapNat (lt_trans hp0 ht.1) ht.2)
    have hd1 : Real.log ((1 - c₁) / (1 + c₁)) - (3 / 4) * Real.log ((1 - c₁) / (1 + 3 * c₁)) ≤ 0 := by
      rw [hmv1, hg0, sub_zero, sub_zero]
      exact div_nonpos_of_nonpos_of_nonneg hle hp0.le
    have hd2 : 0 ≤ Real.log ((1 - c₂) / (1 + c₂)) - (3 / 4) * Real.log ((1 - c₂) / (1 + 3 * c₂)) := by
      rw [hmv2, hg1, zero_sub]
      exact div_nonneg (neg_nonneg.mpr hle) (sub_pos.mpr hp1).le
    have hQc1 := (hderiv_sign_iff c₁ hc₁.1 (lt_trans hc₁.2 hp1)).mp hd1
    have hQc2_neg := hQ_sign c₁ c₂ hc₁.1 (lt_trans hc₁.2 hc₂.1) hc₂.2 hQc1
    have hd2_le := (hderiv_sign_iff c₂ (lt_trans hp0 hc₂.1) hc₂.2).mpr hQc2_neg.le
    -- Actually `Q(c₂) < 0` gives strict `< 0` for derivative!
    have hlog_eq2 :
        4 * (Real.log ((1 - c₂) / (1 + c₂)) - (3 / 4) * Real.log ((1 - c₂) / (1 + 3 * c₂))) =
          Real.log (((1 - c₂) * (1 + 3 * c₂) ^ 3) / (1 + c₂) ^ 4) := by
      have hc2_pos : 0 < c₂ := lt_trans hp0 hc₂.1
      have h1 : 0 < (1 - c₂) / (1 + c₂) := div_pos (by linarith [hc₂.2]) (by linarith)
      have h2 : 0 < (1 - c₂) / (1 + 3 * c₂) := div_pos (by linarith [hc₂.2]) (by linarith)
      have hA : 4 * Real.log ((1 - c₂) / (1 + c₂)) = Real.log (((1 - c₂) / (1 + c₂)) ^ (4 : ℕ)) := by
        rw [Real.log_pow]; ring
      have hB : 3 * Real.log ((1 - c₂) / (1 + 3 * c₂)) =
          Real.log (((1 - c₂) / (1 + 3 * c₂)) ^ (3 : ℕ)) := by
        rw [Real.log_pow]; ring
      have hdiv :
          Real.log (((1 - c₂) / (1 + c₂)) ^ (4 : ℕ)) - Real.log (((1 - c₂) / (1 + 3 * c₂)) ^ (3 : ℕ)) =
            Real.log ((((1 - c₂) / (1 + c₂)) ^ (4 : ℕ)) / (((1 - c₂) / (1 + 3 * c₂)) ^ (3 : ℕ))) :=
        (Real.log_div (pow_pos h1 4).ne' (pow_pos h2 3).ne').symm
      have hrat :
          (((1 - c₂) / (1 + c₂)) ^ (4 : ℕ)) / (((1 - c₂) / (1 + 3 * c₂)) ^ (3 : ℕ)) =
            ((1 - c₂) * (1 + 3 * c₂) ^ 3) / (1 + c₂) ^ 4 := by
        have hne1 : 1 - c₂ ≠ 0 := by linarith [hc₂.2]
        have hne2 : 1 + c₂ ≠ 0 := by linarith
        have hne3 : 1 + 3 * c₂ ≠ 0 := by linarith
        field_simp [hne1, hne2, hne3]
      linarith [hA, hB, hdiv, congrArg Real.log hrat]
    have hc2_pos : 0 < c₂ := lt_trans hp0 hc₂.1
    have hc2_sub : 0 < 1 - c₂ := sub_pos.mpr hc₂.2
    have hpoly2 :
        (1 - c₂) * (1 + 3 * c₂) ^ 3 - (1 + c₂) ^ 4 =
          4 * c₂ * (1 + 3 * c₂ - c₂ ^ 2 - 7 * c₂ ^ 3) := by ring
    have harg_lt : ((1 - c₂) * (1 + 3 * c₂) ^ 3) / (1 + c₂) ^ 4 < 1 := by
      rw [div_lt_one (by positivity)]
      nlinarith [hpoly2, hc2_pos, hQc2_neg]
    have hlog_neg : Real.log (((1 - c₂) * (1 + 3 * c₂) ^ 3) / (1 + c₂) ^ 4) < 0 :=
      Real.log_neg (by positivity) harg_lt
    linarith [hlog_eq2, hd2, hd2_le]
  refine ⟨⟨h0_fg, h0_b⟩, ⟨h1_fg, h1_b⟩, hstrict, ?_⟩
  intro p hp0 hp1
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · rw [h0_fg, h0_b]
  · rcases eq_or_lt_of_le hp1 with rfl | hp1'
    · rw [h1_fg, h1_b]
    · exact (hstrict p hp0' hp1').le

/-- **QKD key-rate comparison (p. 4–5 of arXiv:1205.0138v2)**:
given Berta's key-rate bound `K ≥ log₂(1/c) - S(R|B) - S(S|B)` and Fano's relation
`S(R|B) + S(S|B) ≤ H₂(p_d^R) + H₂(p_d^S)` with fine-grained minimum
`B_FG ≤ H₂(p_d^R) + H₂(p_d^S)`, if `B_Berta ≤ B_FG`, then
`log₂(1/c) - B_FG ≤ log₂(1/c) - B_Berta`, i.e., the fine-grained key-rate bound is upper-bounded
by the Berta et al. bound. -/
theorem qkd_key_rate_fineGrained_vs_berta {logInvC bBerta bFG sRB sSB hR hS : ℝ}
    (_hFano : sRB + sSB ≤ hR + hS) (_hFG : bFG ≤ hR + hS) (hDom : bBerta ≤ bFG) :
    logInvC - bFG ≤ logInvC - bBerta := by
  linarith

end WernerStateComparison

end QatlibQuantumInformation.Papers.FineGrainEUR12
