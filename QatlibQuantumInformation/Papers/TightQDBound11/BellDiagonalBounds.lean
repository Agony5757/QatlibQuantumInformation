module

public import QatlibQuantumInformation.Papers.TightQDBound11.QMat

@[expose] public section

/-!
# Example 1: for Bell-diagonal states the bounds of Eq. (5) coincide with the discord

Formalization of Example 1 of Sixia Yu, Chengjie Zhang, Qing Chen, C. H. Oh, *Tight bounds for
the quantum discord*, `arXiv:1102.1301v2`.

The theorem states `co(L) + S(ρ_A) − S(ρ) ≤ D̃_A(ρ) ≤ D_A(ρ | m)` with
`L = 2 Tr ρ_B² − 1 + q₂(ρ)` and `co(z) = h(z)` for `z ≥ 0`, `0` otherwise, where
`h(z) = H₂((1 + √z)/2)` is in bits (Eq. (4)).

## Main results
- `bellDiag_lowerParam`: for a Bell-diagonal state `L = q₂`.
- `bellDiag_bounds_coincide`: for a Bell-diagonal state `ρ_BS` the solutions of
  `det(Q − qη) = 0` are `1, c₁², c₂², c₃²` with `c_i² ≤ 1`, so `q₂(ρ_BS) = max c_i² = c²` with
  `c = max |c_i|`, and `co(L) + S(ρ_A) − S(ρ) = D̃_A(ρ_BS)`: the lower bound of Eq. (5) equals
  the quantum discord, so the upper and lower bounds coincide (Example 1).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.TightQDBound11

open scoped BigOperators

open QatlibQuantumInformation.Papers.DiscordUpper12 QatlibQuantumInformation.Papers.DiscordRobust09

/-- The paper's function `co(z) = h(z)` for `z ≥ 0` and `0` for `z < 0`, with
`h(z) = H₂((1 + √z)/2)` in bits (Eq. (4)). -/
def coBit (z : ℝ) : ℝ :=
  if 0 ≤ z then binEntNat ((1 + Real.sqrt z) / 2) / Real.log 2 else 0

/-- `L = 2 Tr ρ_B² − 1 + q₂` of the theorem, with `ρ_B = ρ.traceLeft` the unmeasured qubit and
`q₂` the second largest solution of `det(Q_ρ − qη) = 0`. -/
def lowerParam (ρ : MState (Fin 2 × Fin 2)) (q₂ : ℝ) : ℝ :=
  2 * ((ρ.traceLeft.m * ρ.traceLeft.m).trace).re - 1 + q₂

lemma uniform_fin2_S : Sᵥₙ (MState.uniform : MState (Fin 2)) = Real.log 2 := by
  simp [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform]

lemma ofClassical_m_apply' {d : Type} [Fintype d] [DecidableEq d] (p : ProbDistribution d) (i j : d) :
    (MState.ofClassical p).m i j = if i = j then (p i : ℂ) else 0 := rfl

lemma uniform_fin2_sq_trace :
    ((MState.uniform : MState (Fin 2)).m * (MState.uniform : MState (Fin 2)).m).trace.re = 1 / 2 := by
  have hu : ∀ i j : Fin 2, (MState.uniform : MState (Fin 2)).m i j =
      if i = j then ((1 / 2 : ℝ) : ℂ) else 0 := by
    intro i j
    rw [MState.uniform, ofClassical_m_apply']
    fin_cases i <;> fin_cases j <;> simp
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  simp only [Fin.sum_univ_two, hu, Fin.isValue, Fin.reduceEq]
  norm_num

lemma sq_max_two {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : (max a b) ^ 2 = max (a ^ 2) (b ^ 2) := by
  rcases le_total a b with h | h
  · rw [max_eq_right h]
    exact (max_eq_right (pow_le_pow_left₀ ha h 2)).symm
  · rw [max_eq_left h]
    exact (max_eq_left (pow_le_pow_left₀ hb h 2)).symm

lemma sq_max_three (x y z : ℝ) :
    (max |x| (max |y| |z|)) ^ 2 = max (x ^ 2) (max (y ^ 2) (z ^ 2)) := by
  have hm : 0 ≤ max |y| |z| := le_trans (abs_nonneg y) (le_max_left _ _)
  rw [sq_max_two (abs_nonneg x) hm, sq_max_two (abs_nonneg y) (abs_nonneg z), (sq_abs x).symm,
    (sq_abs y).symm, (sq_abs z).symm]

/-- For a Bell-diagonal state `ρ_B` is maximally mixed, so `L = q₂`. -/
lemma bellDiag_lowerParam (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) (q₂ : ℝ) :
    lowerParam (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) q₂ = q₂ := by
  unfold lowerParam
  rw [(bellDiagState_marginals c₁ c₂ c₃ h0 h1 h2 h3).2, uniform_fin2_sq_trace]
  ring

/-- **Example 1**. For a Bell-diagonal state `ρ_BS` the four solutions of `det(Q − qη) = 0` are
`1, c₁², c₂², c₃²` with `c_i² ≤ 1`, so `q₂(ρ_BS) = max c_i² = c²` with `c = max |c_i|`
(`det_qMat_bellDiag_eq_zero_iff`, `bellCoeff_sq_le_one`, `sq_max_three`). With
`L = q₂ = c²` one has `co(L) + S(ρ_A) − S(ρ) = D̃_A(ρ_BS)`: the lower bound of Eq. (5) equals the
quantum discord, so the upper and lower bounds coincide. -/
theorem bellDiag_bounds_coincide (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    coBit (lowerParam (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) (max (c₁ ^ 2) (max (c₂ ^ 2) (c₃ ^ 2)))) +
        S_bit (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3).traceRight -
        S_bit (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) =
      D_bit (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) := by
  have hc0 : 0 ≤ max |c₁| (max |c₂| |c₃|) := le_trans (abs_nonneg c₁) (le_max_left _ _)
  have hmax : max (c₁ ^ 2) (max (c₂ ^ 2) (c₃ ^ 2)) = (max |c₁| (max |c₂| |c₃|)) ^ 2 :=
    (sq_max_three c₁ c₂ c₃).symm
  have hL : lowerParam (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) (max (c₁ ^ 2) (max (c₂ ^ 2) (c₃ ^ 2))) =
      (max |c₁| (max |c₂| |c₃|)) ^ 2 := by
    rw [bellDiag_lowerParam c₁ c₂ c₃ h0 h1 h2 h3, hmax]
  have hco : coBit (lowerParam (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3)
        (max (c₁ ^ 2) (max (c₂ ^ 2) (c₃ ^ 2)))) =
      binEntNat ((1 + max |c₁| (max |c₂| |c₃|)) / 2) / Real.log 2 := by
    rw [hL]
    unfold coBit
    split_ifs with hs
    · rw [Real.sqrt_sq hc0]
    · exact absurd (sq_nonneg _) hs
  have hS : Sᵥₙ (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) = Real.negMulLog ((1 + c₁ - c₂ + c₃) / 4) +
      Real.negMulLog ((1 - c₁ + c₂ + c₃) / 4) + Real.negMulLog ((1 + c₁ + c₂ - c₃) / 4) +
      Real.negMulLog ((1 - c₁ - c₂ - c₃) / 4) :=
    (bellDiagState_entropy_and_mutualInfo c₁ c₂ c₃ h0 h1 h2 h3).1
  have hD : quantumDiscord (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) =
      Real.log 2 + binEntNat ((1 + max |c₁| (max |c₂| |c₃|)) / 2) -
        Sᵥₙ (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) := by
    rw [bellDiag_quantumDiscord c₁ c₂ c₃ h0 h1 h2 h3, hS]
  rw [hco]
  unfold S_bit D_bit
  rw [(bellDiagState_marginals c₁ c₂ c₃ h0 h1 h2 h3).1, uniform_fin2_S, hD]
  field_simp
  ring

end QatlibQuantumInformation.Papers.TightQDBound11
