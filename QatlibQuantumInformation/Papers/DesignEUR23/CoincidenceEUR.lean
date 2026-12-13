module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import QatlibQuantumInformation.Papers.RenyiEUR06.RenyiEntropies

/-!
# Entropic uncertainty relations from quantum designs: coincidence indices and the bound `Q_α`

Formalization of the finite-dimensional entropy bounds of
Z. Zhao, H. Huang, and Y. Wu,
*Entropic uncertainty relations and entanglement detection from quantum designs*,
arXiv:2312.09765v1 (2023), Secs. II–III and Appendices A–B.

## Main results

- `ic`, `PxL`, `Qbound`: the `a`-th order information completeness (coincidence index)
  `I_a(P) = ∑_i p_i^a`, the boundary distribution `P_x^L` (Eq. 9) of length `L = n + 1`, and the
  lower-bound function `Q_α(L, c_a)` (Eq. 12), parametrized by the large entry `p`.
- `logRatio_mono`, `log_ratio_le`, `Qbound_le_renyiEntropy_PxL`: **(B4)–(B5)**, the inequality
  `H_α(P_x^L[p]) ≥ Q_α(L, c_a(p))` for `p ∈ [1/L, 1]` and `α ≥ a > 1`, proved in full from the
  monotonicity of `x ↦ log(1 + M x^α)/log(1 + M^a x^a)` on `[0, 1]`.
- `Qbound_jensen`, `avg_renyi_ge_Qbound`: **Theorem 2 (13)** — the average Rényi `α`-entropy of
  any family of length-`L` distributions is at least `Q_α(L, c̄_a)` for `c̄_a` the average
  `a`-th order IC — derived from Theorem 1 and the convexity (B3) of `Q_α` in `c_a`, both taken
  as explicit assumptions (`ExtremeLowerBound`, `QboundConvex`), by Jensen's inequality.

## Scope note

Theorem 1 (11), the extremal property of `P_x^L` and `P_y` at fixed `I_a`, and the convexity of
`Q_α` in `c_a` (Eqs. B1–B3) are assumptions of the results that use them: the paper proves
Theorem 1 by Lagrange multipliers followed by a monotonicity argument in the integer counts
`N`, `N_t` treated as continuous variables, which is not a complete proof. The `t`-design
information-completeness bound (7), the state-independent bounds (Eqs. 16–18), the comparison
`q₂ ≥ q_Ras ≥ q_Ket` (Appendix C) and the entanglement criteria (Theorems 3–4) are outside this
module.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.DesignEUR23

open scoped BigOperators
open Set
open QatlibQuantumInformation.Papers.RenyiEUR06 (renyiEntropy)

/-! ### Coincidence indices and the boundary distribution `P_x^L` -/

/-- `a`-th order information completeness (coincidence index) `I_a(P) = ∑_i p_i^a`. -/
def ic (a : ℝ) {L : ℕ} (P : Fin L → ℝ) : ℝ := ∑ i, P i ^ a

/-- **Eq. (9)**: the length-`(n + 1)` distribution `P_x^L` with one entry `p` and `n` equal
entries `p_s = (1 − p)/n` (so `L = n + 1`). -/
def PxL {n : ℕ} (p : ℝ) : Fin (n + 1) → ℝ :=
  Fin.cons p (fun _ => (1 - p) / (n : ℝ))

theorem PxL_nonneg {n : ℕ} {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    ∀ i, 0 ≤ PxL (n := n) p i := by
  intro i
  cases i using Fin.cases with
  | zero => exact hp0
  | succ => exact div_nonneg (sub_nonneg.mpr hp1) (by positivity)

theorem PxL_sum {n : ℕ} (p : ℝ) : ∑ i, PxL (n := n) p i = p + n * ((1 - p) / (n : ℝ)) := by
  rw [PxL, Fin.sum_univ_succ]
  simp

/-- For `n ≥ 1`, `P_x^L[p]` is a probability distribution. -/
theorem PxL_isProb {n : ℕ} (hn : 0 < n) (p : ℝ) :
    ∑ i, PxL (n := n) p i = 1 := by
  have h : n * ((1 - p) / (n : ℝ)) = 1 - p := by
    field_simp
  rw [PxL_sum, h]
  ring

/-- `I_a(P_x^L[p]) = p^a + n p_s^a` with `p_s = (1 − p)/n`. -/
theorem ic_PxL {n : ℕ} (a : ℝ) (p : ℝ) :
    ic a (PxL (n := n) p) = p ^ a + n * ((1 - p) / (n : ℝ)) ^ a := by
  unfold ic PxL
  rw [Fin.sum_univ_succ]
  simp

/-- The Rényi entropy is `H_α(P) = log(I_α(P))/(1 − α)`. -/
theorem renyiEntropy_eq_ic {L : ℕ} (α : ℝ) (P : Fin L → ℝ) :
    renyiEntropy α P = (1 / (1 - α)) * Real.log (ic α P) := rfl

/-- Rényi entropy of the boundary distribution `P_x^L[p]`. -/
theorem renyiEntropy_PxL {n : ℕ} (α : ℝ) (p : ℝ) :
    renyiEntropy α (PxL (n := n) p) =
      (1 / (1 - α)) * Real.log (p ^ α + n * ((1 - p) / (n : ℝ)) ^ α) := by
  rw [renyiEntropy_eq_ic, ic_PxL]

/-! ### (B5): monotonicity of `x ↦ log(1 + M x^α) / log(1 + M^a x^a)` on `[0, 1]` -/

/-- The function `T(v) = log(1 + v) (1 + v) / v`. -/
def softplusRatio (v : ℝ) : ℝ := Real.log (1 + v) * (1 + v) / v

theorem softplusRatio_hasDerivAt {v : ℝ} (hv : 0 < v) :
    HasDerivAt softplusRatio ((v - Real.log (1 + v)) / v ^ 2) v := by
  have h1 : HasDerivAt (fun v : ℝ => 1 + v) 1 v := by
    convert (hasDerivAt_const v 1).add (hasDerivAt_id v) using 1
    · funext y
      rfl
    · ring
  have hne : (1 : ℝ) + v ≠ 0 := by linarith
  have h2 : HasDerivAt (fun v => Real.log (1 + v)) (1 / (1 + v)) v := h1.log hne
  have hn : HasDerivAt (fun v => Real.log (1 + v) * (1 + v)) (1 / (1 + v) * (1 + v) + Real.log (1 + v) * 1) v :=
    h2.mul h1
  have hdiv := hn.div (hasDerivAt_id v) hv.ne'
  simp only [id_eq] at hdiv
  unfold softplusRatio
  refine hdiv.congr_deriv ?_
  field_simp
  try ring

/-- `T` is nondecreasing on `(0, ∞)`. -/
theorem softplusRatio_mono : MonotoneOn softplusRatio (Ioi 0) := by
  apply monotoneOn_of_deriv_nonneg (convex_Ioi 0)
  · intro v hv
    have hv0 : 0 < v := hv
    have h1 : ContinuousAt (fun v : ℝ => 1 + v) v := continuousAt_const.add continuousAt_id
    have h2 : ContinuousAt (fun v => Real.log (1 + v)) v := h1.log (by linarith)
    exact ((h2.mul h1).div continuousAt_id hv0.ne').continuousWithinAt
  · intro v hv
    rw [interior_Ioi] at hv
    exact (softplusRatio_hasDerivAt hv).differentiableAt.differentiableWithinAt
  · intro v hv
    rw [interior_Ioi] at hv
    have hv0 : 0 < v := hv
    rw [(softplusRatio_hasDerivAt hv0).deriv]
    exact div_nonneg
      (sub_nonneg.mpr (by linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + v by linarith)]))
      (sq_nonneg _)

/-- The ratio `R(x) = log(1 + M x^α) / log(1 + M^a x^a)`. -/
def logRatio (M a α x : ℝ) : ℝ := Real.log (1 + M * x ^ α) / Real.log (1 + M ^ a * x ^ a)

theorem logRatio_continuousAt {M a α x : ℝ} (hM : 0 < M) (hx : 0 < x) :
    ContinuousAt (logRatio M a α) x := by
  have hrα : ContinuousAt (fun x : ℝ => x ^ α) x := Real.continuousAt_rpow_const x α (Or.inl hx.ne')
  have hra : ContinuousAt (fun x : ℝ => x ^ a) x := Real.continuousAt_rpow_const x a (Or.inl hx.ne')
  have hN : ContinuousAt (fun x => 1 + M * x ^ α) x := continuousAt_const.add (continuousAt_const.mul hrα)
  have hD : ContinuousAt (fun x => 1 + M ^ a * x ^ a) x := continuousAt_const.add (continuousAt_const.mul hra)
  have hNpos : (0 : ℝ) < 1 + M * x ^ α := by positivity
  have hDpos : (0 : ℝ) < 1 + M ^ a * x ^ a := by positivity
  have hDgt : (1 : ℝ) < 1 + M ^ a * x ^ a := by linarith [show (0 : ℝ) < M ^ a * x ^ a by positivity]
  unfold logRatio
  exact (hN.log hNpos.ne').div (hD.log hDpos.ne') (Real.log_pos hDgt).ne'

theorem logRatio_hasDerivAt {M a α x : ℝ} (hM : 0 < M) (hx : 0 < x) :
    HasDerivAt (logRatio M a α)
      ((M * (α * x ^ (α - 1)) / (1 + M * x ^ α) * Real.log (1 + M ^ a * x ^ a) -
        Real.log (1 + M * x ^ α) * (M ^ a * (a * x ^ (a - 1)) / (1 + M ^ a * x ^ a))) /
        Real.log (1 + M ^ a * x ^ a) ^ 2) x := by
  have hn : HasDerivAt (fun x => 1 + M * x ^ α) (M * (α * x ^ (α - 1))) x := by
    convert (hasDerivAt_const x 1).add
      ((hasDerivAt_const x M).mul (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))) using 1
    ring
  have hd : HasDerivAt (fun x => 1 + M ^ a * x ^ a) (M ^ a * (a * x ^ (a - 1))) x := by
    convert (hasDerivAt_const x 1).add
      ((hasDerivAt_const x (M ^ a)).mul (Real.hasDerivAt_rpow_const (Or.inl hx.ne'))) using 1
    ring
  unfold logRatio
  have hDpos : (0 : ℝ) < 1 + M ^ a * x ^ a := by positivity
  have hDgt : (1 : ℝ) < 1 + M ^ a * x ^ a := by linarith [show (0 : ℝ) < M ^ a * x ^ a by positivity]
  exact (hn.log (by positivity)).div (hd.log hDpos.ne') (Real.log_pos hDgt).ne'

/-- The numerator of the derivative of `R` is nonnegative. -/
theorem logRatio_deriv_nonneg {M a α x : ℝ} (hM : 1 ≤ M) (ha : 1 ≤ a) (hα : a ≤ α) (hx0 : 0 < x)
    (hx1 : x ≤ 1) :
    0 ≤ M * (α * x ^ (α - 1)) / (1 + M * x ^ α) * Real.log (1 + M ^ a * x ^ a) -
      Real.log (1 + M * x ^ α) * (M ^ a * (a * x ^ (a - 1)) / (1 + M ^ a * x ^ a)) := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have hU : 0 < M ^ a * x ^ a := by positivity
  have hV : 0 < M * x ^ α := by positivity
  have hxpow : x ^ α ≤ x ^ a := Real.rpow_le_rpow_of_exponent_ge' hx0.le hx1 (zero_le_one.trans ha) hα
  have hMa : M ≤ M ^ a := by
    have h := Real.rpow_le_rpow_of_exponent_le hM ha
    rwa [Real.rpow_one] at h
  have hUV : M * x ^ α ≤ M ^ a * x ^ a :=
    mul_le_mul hMa hxpow (Real.rpow_nonneg hx0.le α) (Real.rpow_nonneg hM0.le a)
  have hT : softplusRatio (M * x ^ α) ≤ softplusRatio (M ^ a * x ^ a) :=
    softplusRatio_mono (mem_Ioi.mpr hV) (mem_Ioi.mpr hU) hUV
  have hTV : 0 ≤ softplusRatio (M * x ^ α) := by
    unfold softplusRatio
    exact div_nonneg (mul_nonneg (Real.log_nonneg (by linarith)) (by linarith)) hV.le
  have hTU : Real.log (1 + M ^ a * x ^ a) * (1 + M ^ a * x ^ a) =
      M ^ a * x ^ a * softplusRatio (M ^ a * x ^ a) := by
    unfold softplusRatio
    field_simp
  have hTV' : Real.log (1 + M * x ^ α) * (1 + M * x ^ α) =
      M * x ^ α * softplusRatio (M * x ^ α) := by
    unfold softplusRatio
    field_simp
  have hM1 : M * M ^ a = M ^ (a + 1) := by rw [Real.rpow_add hM0, Real.rpow_one]; ring
  have hM2 : M ^ a * M = M ^ (a + 1) := by rw [Real.rpow_add hM0, Real.rpow_one]
  have hx1' : x ^ (α - 1) * x ^ a = x ^ (a + α - 1) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hx2' : x ^ (a - 1) * x ^ α = x ^ (a + α - 1) := by
    rw [← Real.rpow_add hx0]; congr 1; ring
  have hAU : M * (α * x ^ (α - 1)) * (M ^ a * x ^ a) = α * (M ^ (a + 1) * x ^ (a + α - 1)) := by
    rw [show M * (α * x ^ (α - 1)) * (M ^ a * x ^ a) = α * ((M * M ^ a) * (x ^ (α - 1) * x ^ a)) by ring]
    rw [hM1, hx1']
  have hBV : M ^ a * (a * x ^ (a - 1)) * (M * x ^ α) = a * (M ^ (a + 1) * x ^ (a + α - 1)) := by
    rw [show M ^ a * (a * x ^ (a - 1)) * (M * x ^ α) = a * ((M ^ a * M) * (x ^ (a - 1) * x ^ α)) by ring]
    rw [hM2, hx2']
  have hC : 0 ≤ M ^ (a + 1) * x ^ (a + α - 1) := by positivity
  have hmain : M * (α * x ^ (α - 1)) * (Real.log (1 + M ^ a * x ^ a) * (1 + M ^ a * x ^ a)) ≥
      M ^ a * (a * x ^ (a - 1)) * (Real.log (1 + M * x ^ α) * (1 + M * x ^ α)) := by
    rw [hTU, hTV']
    have h1 : 0 ≤ a * (M ^ (a + 1) * x ^ (a + α - 1)) *
        (softplusRatio (M ^ a * x ^ a) - softplusRatio (M * x ^ α)) :=
      mul_nonneg (mul_nonneg (zero_le_one.trans ha) hC) (sub_nonneg.mpr hT)
    have h2 : 0 ≤ (α - a) * (M ^ (a + 1) * x ^ (a + α - 1)) * softplusRatio (M ^ a * x ^ a) :=
      mul_nonneg (mul_nonneg (sub_nonneg.mpr hα) hC) (hTV.trans hT)
    have hL : M * (α * x ^ (α - 1)) * (M ^ a * x ^ a * softplusRatio (M ^ a * x ^ a)) =
        α * (M ^ (a + 1) * x ^ (a + α - 1)) * softplusRatio (M ^ a * x ^ a) := by
      rw [show M * (α * x ^ (α - 1)) * (M ^ a * x ^ a * softplusRatio (M ^ a * x ^ a)) =
        (M * (α * x ^ (α - 1)) * (M ^ a * x ^ a)) * softplusRatio (M ^ a * x ^ a) by ring, hAU]
    have hR : M ^ a * (a * x ^ (a - 1)) * (M * x ^ α * softplusRatio (M * x ^ α)) =
        a * (M ^ (a + 1) * x ^ (a + α - 1)) * softplusRatio (M * x ^ α) := by
      rw [show M ^ a * (a * x ^ (a - 1)) * (M * x ^ α * softplusRatio (M * x ^ α)) =
        (M ^ a * (a * x ^ (a - 1)) * (M * x ^ α)) * softplusRatio (M * x ^ α) by ring, hBV]
    rw [hL, hR]
    nlinarith
  have hEq : (M * (α * x ^ (α - 1)) / (1 + M * x ^ α) * Real.log (1 + M ^ a * x ^ a) -
      Real.log (1 + M * x ^ α) * (M ^ a * (a * x ^ (a - 1)) / (1 + M ^ a * x ^ a))) *
      ((1 + M * x ^ α) * (1 + M ^ a * x ^ a)) =
      M * (α * x ^ (α - 1)) * (Real.log (1 + M ^ a * x ^ a) * (1 + M ^ a * x ^ a)) -
      M ^ a * (a * x ^ (a - 1)) * (Real.log (1 + M * x ^ α) * (1 + M * x ^ α)) := by
    field_simp
  exact nonneg_of_mul_nonneg_left (by rw [hEq]; exact sub_nonneg.mpr hmain) (by positivity)

/-- `R` is nondecreasing on `(0, 1]`. -/
theorem logRatio_mono {M a α : ℝ} (hM : 1 ≤ M) (ha : 1 ≤ a) (hα : a ≤ α) :
    MonotoneOn (logRatio M a α) (Ioc 0 1) := by
  have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
  apply monotoneOn_of_deriv_nonneg (convex_Ioc 0 1)
  · intro x hx
    have hx0 : 0 < x := hx.1
    exact (logRatio_continuousAt hM0 hx0).continuousWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    exact (logRatio_hasDerivAt hM0 (mem_Ioo.mp hx).1).differentiableAt.differentiableWithinAt
  · intro x hx
    rw [interior_Ioc] at hx
    rw [(logRatio_hasDerivAt hM0 (mem_Ioo.mp hx).1).deriv]
    exact div_nonneg (logRatio_deriv_nonneg hM ha hα (mem_Ioo.mp hx).1 (mem_Ioo.mp hx).2.le) (sq_nonneg _)

/-- **(B5)**: for `M ≥ 1`, `x ∈ [0, 1]` and `α ≥ a > 0`,
`log(1 + M x^α) / log(1 + M) ≤ log(1 + M^a x^a) / log(1 + M^a)`. -/
theorem log_ratio_le {M a α x : ℝ} (hM : 1 ≤ M) (ha : 1 ≤ a) (hα : a ≤ α) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) :
    Real.log (1 + M * x ^ α) * Real.log (1 + M ^ a) ≤
      Real.log (1 + M ^ a * x ^ a) * Real.log (1 + M) := by
  rcases hx0.eq_or_lt with rfl | hx
  · have hα0 : α ≠ 0 := by
      have h : (0 : ℝ) < α := lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one ha) hα
      exact h.ne'
    have ha0 : a ≠ 0 := by linarith
    simp [Real.zero_rpow hα0, Real.zero_rpow ha0]
  · have hmono := logRatio_mono hM ha hα (mem_Ioc.mpr ⟨hx, hx1⟩)
      (mem_Ioc.mpr ⟨zero_lt_one, le_refl 1⟩) hx1
    have hM0 : 0 < M := lt_of_lt_of_le zero_lt_one hM
    have hlog : 0 < Real.log (1 + M ^ a) :=
      Real.log_pos (by linarith [show (0 : ℝ) < M ^ a by positivity])
    have hlogx : 0 < Real.log (1 + M ^ a * x ^ a) :=
      Real.log_pos (by linarith [show (0 : ℝ) < M ^ a * x ^ a by positivity])
    have h1 : logRatio M a α 1 = Real.log (1 + M) / Real.log (1 + M ^ a) := by
      simp [logRatio]
    rw [h1] at hmono
    unfold logRatio at hmono
    rw [div_le_div_iff₀ hlogx hlog] at hmono
    convert hmono using 1
    ring

/-! ### (B4) and Theorem 2 -/

/-- **Eq. (12)**: the lower-bound function `Q_α(L, c_a)` with `L = n + 1`, parametrized by the
large entry `p ∈ [1/L, 1]` of `P_x^L`. -/
def Qbound (α a : ℝ) (n : ℕ) (p : ℝ) : ℝ :=
  Real.log (p ^ α) / (1 - α) +
    Real.log ((n : ℝ) + 1) / ((1 - α) * Real.log (1 + (n : ℝ) ^ a)) *
      Real.log (1 + (n : ℝ) ^ a * ((1 - p) / ((n : ℝ) * p)) ^ a)

/-- **(B4)**: `H_α(P_x^L[p]) ≥ Q_α(L, c_a(p))` for `p ∈ [1/L, 1]` and `α ≥ a > 1`. -/
theorem Qbound_le_renyiEntropy_PxL {n : ℕ} (hn : 0 < n) {a α p : ℝ} (ha : 1 < a) (hα : a ≤ α)
    (hp0 : (1 : ℝ) / ((n : ℝ) + 1) ≤ p) (hp1 : p ≤ 1) :
    Qbound α a n p ≤ renyiEntropy α (PxL (n := n) p) := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast hn
  have hn1 : (1 : ℝ) ≤ n := by
    have : (1 : ℕ) ≤ n := by omega
    exact_mod_cast this
  have hnp : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hp : 0 < p := lt_of_lt_of_le (div_pos zero_lt_one hnp) hp0
  have hx0 : 0 ≤ (1 - p) / (n * p) := div_nonneg (sub_nonneg.mpr hp1) (by positivity)
  have hx1 : (1 - p) / (n * p) ≤ 1 := by
    apply (div_le_one (by positivity)).mpr
    have h1 : ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) = 1 := by field_simp
    have hmul := mul_le_mul_of_nonneg_left hp0 hnp.le
    rw [h1] at hmul
    nlinarith
  have hle := log_ratio_le hn1 ha.le hα hx0 hx1
  have hloga : 0 < Real.log (1 + (n : ℝ) ^ a) :=
    Real.log_pos (by linarith [show (0 : ℝ) < (n : ℝ) ^ a by positivity])
  have hpow : 0 < p ^ α := by positivity
  have hnpow : (n : ℝ) ^ α ≠ 0 := by
    intro h
    have hpos : 0 < (n : ℝ) ^ α := by positivity
    linarith
  have hEq1 : p ^ α + n * ((1 - p) / (n : ℝ)) ^ α =
      p ^ α * (1 + (n : ℝ) * ((1 - p) / (n * p)) ^ α) := by
    rw [Real.div_rpow (sub_nonneg.mpr hp1) (by positivity) α,
      Real.div_rpow (sub_nonneg.mpr hp1) (by positivity) α,
      Real.mul_rpow (by positivity) (by positivity)]
    field_simp
  rw [renyiEntropy_PxL, Qbound, hEq1, Real.log_mul hpow.ne'
    (show (1 : ℝ) + (n : ℝ) * ((1 - p) / ((n : ℝ) * p)) ^ α ≠ 0 by positivity)]
  have hα_gt : (1 : ℝ) < α := lt_of_lt_of_le ha hα
  have hαsub : 0 < α - 1 := sub_pos.mpr hα_gt
  have hden : 0 < (α - 1) * Real.log (1 + (n : ℝ) ^ a) := mul_pos hαsub hloga
  have hle' : Real.log (1 + (n : ℝ) * ((1 - p) / ((n : ℝ) * p)) ^ α) / (α - 1) ≤
      Real.log ((n : ℝ) + 1) / ((α - 1) * Real.log (1 + (n : ℝ) ^ a)) *
        Real.log (1 + (n : ℝ) ^ a * ((1 - p) / ((n : ℝ) * p)) ^ a) := by
    rw [show (n : ℝ) + 1 = 1 + (n : ℝ) by ring]
    have h1 := div_le_div_of_nonneg_right hle hden.le
    refine le_trans (le_of_eq ?_) (h1.trans (le_of_eq ?_))
    · field_simp
    · field_simp
  have h1a : 1 - α = -(α - 1) := by ring
  have h2 : Real.log ((n : ℝ) + 1) / ((1 - α) * Real.log (1 + (n : ℝ) ^ a)) *
      Real.log (1 + (n : ℝ) ^ a * ((1 - p) / ((n : ℝ) * p)) ^ a) ≤
      Real.log (1 + (n : ℝ) * ((1 - p) / ((n : ℝ) * p)) ^ α) / (1 - α) := by
    have hneg := neg_le_neg hle'
    refine le_trans (le_of_eq ?_) (hneg.trans (le_of_eq ?_))
    · rw [h1a]; field_simp
    · rw [h1a]; field_simp
  have hrhs : (1 : ℝ) / (1 - α) * (Real.log (p ^ α) + Real.log (1 + (n : ℝ) * ((1 - p) / ((n : ℝ) * p)) ^ α)) =
      Real.log (p ^ α) / (1 - α) + Real.log (1 + (n : ℝ) * ((1 - p) / ((n : ℝ) * p)) ^ α) / (1 - α) := by
    ring
  linarith

/-- **Theorem 1 (11)** for `α ≥ a`, taken as an assumption: every length-`L` distribution is
bounded below by the boundary distribution `P_x^L` with the same `a`-th order IC. -/
def ExtremeLowerBound (α a : ℝ) (n : ℕ) : Prop :=
  ∀ P : Fin (n + 1) → ℝ, (∀ i, 0 ≤ P i) → (∑ i, P i = 1) →
    ∃ p, (1 : ℝ) / ((n : ℝ) + 1) ≤ p ∧ p ≤ 1 ∧ ic a (PxL (n := n) p) = ic a P ∧
      renyiEntropy α (PxL (n := n) p) ≤ renyiEntropy α P

/-- **(B3)**: convexity of `Q_α` in `c_a` on `[L^{1−a}, 1]`, taken as an assumption and expressed
through the parametrization `p ↦ c_a(p) = I_a(P_x^L[p])`. -/
def QboundConvex (α a : ℝ) (n : ℕ) : Prop :=
  ∀ p₁ p₂ t : ℝ, (1 : ℝ) / ((n : ℝ) + 1) ≤ p₁ → p₁ ≤ 1 → (1 : ℝ) / ((n : ℝ) + 1) ≤ p₂ → p₂ ≤ 1 →
    0 ≤ t → t ≤ 1 →
    ∃ p, (1 : ℝ) / ((n : ℝ) + 1) ≤ p ∧ p ≤ 1 ∧
      ic a (PxL (n := n) p) = t * ic a (PxL (n := n) p₁) + (1 - t) * ic a (PxL (n := n) p₂) ∧
      Qbound α a n p ≤ t * Qbound α a n p₁ + (1 - t) * Qbound α a n p₂

/-- Jensen's inequality for `Q_α` in `c_a`, derived from the two-point convexity (B3). -/
theorem Qbound_jensen {Θ : ℕ} (hΘ : 0 < Θ) {α a : ℝ} {n : ℕ} (hconv : QboundConvex α a n)
    (p : Fin Θ → ℝ) (hp : ∀ θ, (1 : ℝ) / ((n : ℝ) + 1) ≤ p θ ∧ p θ ≤ 1) :
    ∃ pbar, (1 : ℝ) / ((n : ℝ) + 1) ≤ pbar ∧ pbar ≤ 1 ∧
      ic a (PxL (n := n) pbar) = (1 / (Θ : ℝ)) * ∑ θ, ic a (PxL (n := n) (p θ)) ∧
      Qbound α a n pbar ≤ (1 / (Θ : ℝ)) * ∑ θ, Qbound α a n (p θ) := by
  revert p hp
  refine Nat.le_induction (m := 1) ?_ ?_ Θ hΘ
  · intro p hp
    exact ⟨p 0, (hp 0).1, (hp 0).2, by simp, by simp⟩
  · intro m hm ih p hp
    have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
    have ht : 0 ≤ (m : ℝ) / (m + 1) := by positivity
    have ht1 : (m : ℝ) / (m + 1) ≤ 1 := by
      apply (div_le_one (by positivity)).mpr
      linarith
    obtain ⟨p₀, hp₀0, hp₀1, hc₀, hQ₀⟩ :=
      ih (fun i => p (Fin.castSucc i)) (fun i => hp (Fin.castSucc i))
    obtain ⟨pbar, hpbar0, hpbar1, hc, hQ⟩ :=
      hconv p₀ (p (Fin.last m)) ((m : ℝ) / (m + 1)) hp₀0 hp₀1 (hp (Fin.last m)).1 (hp (Fin.last m)).2 ht ht1
    refine ⟨pbar, hpbar0, hpbar1, ?_, ?_⟩
    · rw [Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_one]
      have htarget : (1 / ((m : ℝ) + 1)) * (∑ i : Fin m, ic a (PxL (n := n) (p (Fin.castSucc i))) +
          ic a (PxL (n := n) (p (Fin.last m)))) =
          ((m : ℝ) / (m + 1)) * ic a (PxL (n := n) p₀) + (1 - (m : ℝ) / (m + 1)) * ic a (PxL (n := n) (p (Fin.last m))) := by
        rw [hc₀]
        field_simp
        ring
      rw [htarget]
      exact hc
    · rw [Fin.sum_univ_castSucc, Nat.cast_add, Nat.cast_one]
      have hmul := mul_le_mul_of_nonneg_left hQ₀ ht
      have htarget : (1 / ((m : ℝ) + 1)) * (∑ i : Fin m, Qbound α a n (p (Fin.castSucc i)) +
          Qbound α a n (p (Fin.last m))) =
          ((m : ℝ) / (m + 1)) * ((1 / (m : ℝ)) * ∑ i : Fin m, Qbound α a n (p (Fin.castSucc i))) +
            (1 - (m : ℝ) / (m + 1)) * Qbound α a n (p (Fin.last m)) := by
        field_simp
        ring
      rw [htarget]
      exact hQ.trans (add_le_add hmul (le_refl _))

/-- **Theorem 2 (13)**: for `α ≥ a > 1`, the average Rényi `α`-entropy over any `Θ` length-`L`
probability distributions is at least `Q_α(L, c̄_a)` with `c̄_a` the average `a`-th order IC,
given Theorem 1 and the convexity (B3). -/
theorem avg_renyi_ge_Qbound {Θ : ℕ} (hΘ : 0 < Θ) {n : ℕ} (hn : 0 < n) {a α : ℝ} (ha : 1 < a)
    (hα : a ≤ α) (P : Fin Θ → Fin (n + 1) → ℝ) (hP0 : ∀ θ i, 0 ≤ P θ i)
    (hP1 : ∀ θ, ∑ i, P θ i = 1) (hthm1 : ExtremeLowerBound α a n)
    (hconv : QboundConvex α a n) :
    ∃ pbar, (1 : ℝ) / ((n : ℝ) + 1) ≤ pbar ∧ pbar ≤ 1 ∧
      ic a (PxL (n := n) pbar) = (1 / (Θ : ℝ)) * ∑ θ, ic a (P θ) ∧
      Qbound α a n pbar ≤ (1 / (Θ : ℝ)) * ∑ θ, renyiEntropy α (P θ) := by
  choose p hp0 hp1 hic hH using fun θ => hthm1 (P θ) (hP0 θ) (hP1 θ)
  have hB4 : ∀ θ, Qbound α a n (p θ) ≤ renyiEntropy α (P θ) := fun θ =>
    (Qbound_le_renyiEntropy_PxL hn ha hα (hp0 θ) (hp1 θ)).trans (hH θ)
  obtain ⟨pbar, hpbar0, hpbar1, hc, hQ⟩ := Qbound_jensen hΘ hconv p (fun θ => ⟨hp0 θ, hp1 θ⟩)
  refine ⟨pbar, hpbar0, hpbar1, ?_, ?_⟩
  · rw [hc]
    congr 1
    exact Finset.sum_congr rfl fun θ _ => hic θ
  · exact hQ.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun θ _ => hB4 θ) (by positivity))

end QatlibQuantumInformation.Papers.DesignEUR23
