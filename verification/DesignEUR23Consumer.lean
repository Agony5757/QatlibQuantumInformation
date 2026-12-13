module

public import QatlibQuantumInformation.Papers.DesignEUR23.CoincidenceEUR

open QatlibQuantumInformation.Papers.DesignEUR23
open QatlibQuantumInformation.Papers.RenyiEUR06 (renyiEntropy)

namespace DesignEUR23Consumer

/-- Consumer check: (B5) log-ratio monotonicity, (B4) `Q_α ≤ H_α(P_x^L)`, and Theorem 2 (13). -/
example {M a α x : ℝ} (hM : 1 ≤ M) (ha : 1 ≤ a) (hα : a ≤ α) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    Real.log (1 + M * x ^ α) * Real.log (1 + M ^ a) ≤
      Real.log (1 + M ^ a * x ^ a) * Real.log (1 + M) :=
  log_ratio_le hM ha hα hx0 hx1

example {n : ℕ} (hn : 0 < n) {a α p : ℝ} (ha : 1 < a) (hα : a ≤ α)
    (hp0 : (1 : ℝ) / ((n : ℝ) + 1) ≤ p) (hp1 : p ≤ 1) :
    Qbound α a n p ≤ renyiEntropy α (PxL (n := n) p) :=
  Qbound_le_renyiEntropy_PxL hn ha hα hp0 hp1

example {Θ : ℕ} (hΘ : 0 < Θ) {n : ℕ} (hn : 0 < n) {a α : ℝ} (ha : 1 < a) (hα : a ≤ α)
    (P : Fin Θ → Fin (n + 1) → ℝ) (hP0 : ∀ θ i, 0 ≤ P θ i) (hP1 : ∀ θ, ∑ i, P θ i = 1)
    (hthm1 : ExtremeLowerBound α a n) (hconv : QboundConvex α a n) :
    ∃ pbar, (1 : ℝ) / ((n : ℝ) + 1) ≤ pbar ∧ pbar ≤ 1 ∧
      ic a (PxL (n := n) pbar) = (1 / (Θ : ℝ)) * ∑ θ, ic a (P θ) ∧
      Qbound α a n pbar ≤ (1 / (Θ : ℝ)) * ∑ θ, renyiEntropy α (P θ) :=
  avg_renyi_ge_Qbound hΘ hn ha hα P hP0 hP1 hthm1 hconv

end DesignEUR23Consumer
