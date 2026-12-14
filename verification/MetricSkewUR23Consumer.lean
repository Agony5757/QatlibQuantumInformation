module

public import QatlibQuantumInformation.Papers.MetricSkewUR23.MetricSkewUR

open scoped Matrix
open QatlibQuantumInformation.Papers.MetricSkewUR23

namespace MetricSkewUR23Consumer

/-- Consumer check: Theorem 1 (Eq. 15), Ren et al. dominance (Eq. 24), Corollary 3 (Eq. 20),
and Theorem 2 / Corollary 5 (Eqs. 29, 36). -/
example {d : Type} [Fintype d] [DecidableEq d] (K : MetricSkewKernel) (ρ : MState d)
    {N : ℕ} (hN : 3 ≤ N) (A : Fin N → Matrix d d ℂ) :
    (1 / (N : ℝ)) *
      (metricSkewInfo K ρ (∑ i : Fin N, A i) +
        (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo K ρ (A p.1 - A p.2))) ^ 2) ≤
    ∑ i : Fin N, metricSkewInfo K ρ (A i) :=
  (theorem1_tighter_than_ren_eq24 K ρ (by omega) A).trans
    (theorem1_metric_skew_ur_eq15 K ρ (by omega) A)

/-- Consumer check: WYD specialization (Eq. 11 & Corollary 1) and QFI SLD specialization
(Eq. 14 & Corollary 2). -/
example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : Matrix d d ℂ) :
    metricSkewInfo (wydKernel α hα0 hα1) ρ A =
      -(1 / 2 : ℝ) *
        (((stateRpow ρ α * Aᴴ - Aᴴ * stateRpow ρ α) *
          (stateRpow ρ (1 - α) * A - A * stateRpow ρ (1 - α))).trace).re :=
  metricSkewInfo_wyd_eq_trace ρ hα0 hα1 A

end MetricSkewUR23Consumer
