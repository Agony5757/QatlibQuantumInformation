module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# The equality boundary in *Geometric Discord for Multi-qubit Systems*

This module checks the real analytic expression displayed in Eqs. (18)--(20) of
arXiv:2104.12344v5. It does not assume a formalization of the preceding
sequential-measurement optimization. The source's sudden-change regime includes
`max {|c₁|, |c₂|} = |c₃|`. At that boundary its threshold is zero and the third
correlation remains dominant for every `0 ≤ γ ≤ 1`. A strict inequality gives a
positive internal threshold, whose squared phase parameter is exactly `|c₃| / m`.
-/

namespace QatlibQuantumInformation.Papers.MultipartiteGD21

noncomputable section

/-- The explicit evolved geometric-discord expression in Eqs. (18)--(20). -/
def displayedEvolvedDiscord (N : ℕ) (c₁ c₂ c₃ γ : ℝ) : ℝ :=
  (γ ^ 2 * (c₁ ^ 2 + c₂ ^ 2) + c₃ ^ 2 -
    max (max ((γ * c₁) ^ 2) ((γ * c₂) ^ 2)) (c₃ ^ 2)) / 2 ^ N

/-- The source's candidate sudden-change time, with `m = max {|c₁|, |c₂|}`. -/
def suddenChangeTime (τ c₁ c₂ c₃ : ℝ) : ℝ :=
  -(τ / 2) * Real.log (|c₃| / max |c₁| |c₂|)

/-- The phase-noise parameter `γ = exp (-t / τ)`. -/
def phaseParameter (τ t : ℝ) : ℝ := Real.exp (-t / τ)

/-- When the third squared correlation dominates, Eqs. (18)--(20) reduce to the
source's monotonically decaying expression. -/
theorem displayedEvolvedDiscord_of_third_dominant (N : ℕ) (c₁ c₂ c₃ γ : ℝ)
    (h : max (max ((γ * c₁) ^ 2) ((γ * c₂) ^ 2)) (c₃ ^ 2) = c₃ ^ 2) :
    displayedEvolvedDiscord N c₁ c₂ c₃ γ = γ ^ 2 * (c₁ ^ 2 + c₂ ^ 2) / 2 ^ N := by
  simp only [displayedEvolvedDiscord, h]
  ring

/-- At the equality boundary `c₁ = c₃ = 1`, `c₂ = 0`, the source's candidate
sudden-change time is zero for every decay-rate parameter `τ`. -/
theorem erratum_sudden_change_equality_time (τ : ℝ) :
    suddenChangeTime τ 1 0 1 = 0 := by
  norm_num [suddenChangeTime]

/-- At the same equality boundary there is no positive internal crossover: the
third correlation dominates throughout `0 ≤ γ ≤ 1`, and the displayed expression
is exactly `γ² / 2^N`. -/
theorem erratum_sudden_change_equality_formula (N : ℕ) {γ : ℝ}
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    displayedEvolvedDiscord N 1 0 1 γ = γ ^ 2 / 2 ^ N := by
  have hγ_sq : γ ^ 2 ≤ 1 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hγ₁) (by linarith : 0 ≤ 1 + γ)]
  have hmax : max ((γ * 1) ^ 2) ((γ * 0) ^ 2) ≤ (1 : ℝ) ^ 2 := by
    simp only [mul_one, mul_zero, one_pow]
    exact max_le hγ_sq (by norm_num)
  have h : max (max ((γ * 1) ^ 2) ((γ * 0) ^ 2)) ((1 : ℝ) ^ 2) = 1 ^ 2 :=
    max_eq_right hmax
  rw [displayedEvolvedDiscord_of_third_dominant N 1 0 1 γ h]
  ring

/-- The strict form of the source's second regime has a positive switching time. -/
theorem suddenChangeTime_pos_of_strict {τ c₁ c₂ c₃ : ℝ}
    (hτ : 0 < τ) (hc₃ : 0 < |c₃|)
    (hstrict : |c₃| < max |c₁| |c₂|) : 0 < suddenChangeTime τ c₁ c₂ c₃ := by
  have hm : 0 < max |c₁| |c₂| := lt_trans hc₃ hstrict
  have hratio : |c₃| / max |c₁| |c₂| < 1 := (div_lt_one hm).mpr hstrict
  have hlog : Real.log (|c₃| / max |c₁| |c₂|) < 0 :=
    Real.log_neg (div_pos hc₃ hm) hratio
  exact mul_pos_of_neg_of_neg (by linarith) hlog

/-- At the strict threshold, the squared phase parameter is exactly the ratio
`|c₃| / max {|c₁|, |c₂|}`. This is the algebraic switching condition needed for
the repaired positive-time statement. -/
theorem phaseParameter_sq_at_suddenChangeTime {τ c₁ c₂ c₃ : ℝ}
    (hτ : 0 < τ) (hc₃ : 0 < |c₃|)
    (hstrict : |c₃| < max |c₁| |c₂|) :
    phaseParameter τ (suddenChangeTime τ c₁ c₂ c₃) ^ 2 =
      |c₃| / max |c₁| |c₂| := by
  have hm : 0 < max |c₁| |c₂| := lt_trans hc₃ hstrict
  have hexponent :
      -suddenChangeTime τ c₁ c₂ c₃ / τ + -suddenChangeTime τ c₁ c₂ c₃ / τ =
        Real.log (|c₃| / max |c₁| |c₂|) := by
    unfold suddenChangeTime
    field_simp [hτ.ne']
    ring
  rw [phaseParameter, pow_two, ← Real.exp_add, hexponent,
    Real.exp_log (div_pos hc₃ hm)]

end

end QatlibQuantumInformation.Papers.MultipartiteGD21
