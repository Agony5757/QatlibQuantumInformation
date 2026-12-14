module

public import QatlibQuantumInformation.Papers.SmoothEUR11.SmoothEntropyUR

open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Papers.SmoothEUR11

namespace SmoothEUR11Consumer

/-- Consumer check: core pure-state `ε = 0` Theorem 1 (Eqs. 6–7) and memoryless POVM Rényi
`(∞, 1/2)` uncertainty relation (p. 2). -/
example {dA X Z : Type} [Fintype dA] [DecidableEq dA] [Fintype X] [DecidableEq X]
    [Fintype Z] [DecidableEq Z] (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c) (ρ : MState dA)
    {x₀ : X} (hp₀ : 0 < (M.measure ρ x₀ : ℝ)) :
    qBound c ≤ -Real.logb 2 (M.measure ρ x₀ : ℝ) +
      2 * Real.logb 2 (∑ z : Z, Real.sqrt (N.measure ρ z : ℝ)) :=
  memoryless_renyi_inf_half_eq_p2 M N hc hMN ρ hp₀

/-- Consumer check: general mixed-state `ε`-smooth Theorem 1 (Eq. 4) and BB84 key length
bound (Eqs. 12–14). -/
example (F : SmoothEntropyFramework)
    {dA dB dC X Z : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) (M : POVM X dA) (N : POVM Z dA)
    (hMN : overlapBound M N c)
    (ρAB : HermitianMat (dA × dB) ℂ) (ρZC : HermitianMat (Z × dC) ℂ) :
    qBound c ≤ F.smoothHmin ε (postMeasCQ M ρAB) + F.smoothHmax ε ρZC :=
  theorem1_smooth_mixed_eq4 F hε hc M N hMN ρAB ρZC

end SmoothEUR11Consumer
