module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Algebraic boundary checks for *On super quantum discord for high-dimensional bipartite state*

The weak-measurement condition (1.2)(i) in arXiv:2312.13664v2 states
`P_i(x)^2 = I`. Already at the coefficient level this fails for nonzero `x`;
the valid completeness relation is the sum of the two squared coefficients.
Separately, the Werner difference in Eq. (3.9) is identically zero at `c = 0`,
so the paper's subsequent strict-monotonicity assertion cannot include that
endpoint.
-/

namespace QatlibQuantumInformation.Papers.SuperDiscord23

noncomputable section

/-- A coefficient `sqrt ((1 + s tanh x) / 2)` in the two-outcome weak
measurement. The intended signs are `s = -1` and `s = 1`. -/
def weakCoefficient (s x : ℝ) : ℝ := Real.sqrt ((1 + s * Real.tanh x) / 2)

/-- The valid completeness relation for the two weak-measurement coefficients. -/
theorem weakCoefficient_completeness_repair (x : ℝ) :
    weakCoefficient (-1) x ^ 2 + weakCoefficient 1 x ^ 2 = 1 := by
  have hminus : 0 ≤ (1 + (-1) * Real.tanh x) / 2 := by
    linarith [Real.tanh_lt_one x]
  have hplus : 0 ≤ (1 + 1 * Real.tanh x) / 2 := by
    linarith [Real.neg_one_lt_tanh x]
  rw [weakCoefficient, weakCoefficient, Real.sq_sqrt hminus, Real.sq_sqrt hplus]
  ring

/-- At `x = 1`, the first squared weak-measurement coefficient is strictly below
one, contradicting condition (1.2)(i) read as `P_i(x)^2 = I`. -/
theorem erratum_weakCoefficient_square_ne_one :
    weakCoefficient (-1) 1 ^ 2 ≠ 1 := by
  have htanh : 0 < Real.tanh 1 := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hsinh : 0 < Real.sinh 1 := by
      rw [← Real.sinh_zero]
      exact Real.sinh_strictMono (by norm_num)
    exact div_pos hsinh (Real.cosh_pos 1)
  have hnonneg : 0 ≤ (1 + (-1) * Real.tanh 1) / 2 := by
    linarith [Real.tanh_lt_one 1]
  rw [weakCoefficient, Real.sq_sqrt hnonneg]
  linarith

/-- The difference `T(c,γ)` displayed in Eq. (3.9), with logarithms base two. -/
def wernerDifference (c γ : ℝ) : ℝ :=
  ((1 - c) * Real.logb 2 (1 - c) + (1 + 3 * c) * Real.logb 2 (1 + 3 * c) -
    (1 - c + 4 * γ * c) * Real.logb 2 (1 - c + 4 * γ * c) -
    (1 + 3 * c - 4 * γ * c) * Real.logb 2 (1 + 3 * c - 4 * γ * c)) / 4

/-- At the Werner parameter endpoint `c = 0`, Eq. (3.9) is constant in `γ`. -/
theorem erratum_wernerDifference_zero (γ : ℝ) : wernerDifference 0 γ = 0 := by
  norm_num [wernerDifference]

/-- The source's strict-monotonicity assertion in `γ` is false at `c = 0`. -/
theorem erratum_wernerDifference_not_strictMono :
    ¬StrictMono (wernerDifference 0) := by
  intro hmono
  have hlt := hmono (show (0 : ℝ) < 1 by norm_num)
  rw [erratum_wernerDifference_zero, erratum_wernerDifference_zero] at hlt
  exact lt_irrefl _ hlt

end

end QatlibQuantumInformation.Papers.SuperDiscord23
