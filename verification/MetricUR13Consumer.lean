module

public import QatlibQuantumInformation.Papers.MetricUR13.MetricUncertaintyLocking

open QatlibQuantumInformation.Papers.MetricUR13

namespace MetricUR13Consumer

/-- Consumer check: Fuchs–van de Graaf Eq. (2). -/
example {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    1 - clFidelity p q ≤ tvDist p q ∧
    tvDist p q ≤ Real.sqrt (1 - (clFidelity p q) ^ 2) :=
  tvDist_between_fidelity hp hq

/-- Consumer check: Mixed-state remark and Proposition 2.2 (Metric UR → Entropic UR). -/
example {dA dB t : ℕ}
    {U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ} {ε : ℝ}
    (hε1 : ε ≤ 1) (hUR : SatisfiesMetricUR U ε)
    (ψ : PureBipartite dA dB)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : IsDensityMat ρ) :
    ((1 : ℝ) / t) * ∑ k : Fin t, tvDist (margMeasDistA_mat (U k) ρ) (unifDist dA) ≤ ε ∧
    (1 - ε) * Real.logb 2 dA - binEntropy ε ≤
      ((1 : ℝ) / t) * ∑ k : Fin t, shannonEntropy (jointMeasDist (U k) ψ) :=
  ⟨metricUR_mixed_states hUR hρ, metricUR_implies_entropicUR_prop2_2 hε1 hUR ψ⟩

/-- Consumer check: Low-distortion `ℓ₁(ℓ₂)` embedding Eqs. (6)–(8). -/
example {dA dB t : ℕ}
    {U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ} {ε : ℝ}
    (hUR : SatisfiesMetricUR U ε) (ψ : PureBipartite dA dB) :
    let Φ : (Fin t × Fin dA) × Fin dB → ℂ :=
      fun ⟨⟨k, a⟩, b⟩ => ((1 / Real.sqrt t : ℝ) : ℂ) * Matrix.mulVec (U k).val ψ.vec (a, b)
    (1 - ε) * Real.sqrt (t * dA) ≤ l1l2Norm Φ ∧ l1l2Norm Φ ≤ Real.sqrt (t * dA) :=
  metricUR_l1l2_embedding_bounds_eq7_eq8 hUR ψ

/-- Consumer check: Theorem 3.3 (Metric UR → Locking) composed with Proposition 3.2
(Locking → Accessible Information Bound `I(X; I) ≤ ε n + h₂(ε)`). -/
example {n dB t : ℕ} {ι : Type*} [Fintype ι]
    {U : Fin t → Matrix.unitaryGroup (Fin (2 ^ n) × Fin dB) ℂ} {ε ℓ : ℝ}
    (hε1 : ε ≤ 1) (hUR : SatisfiesMetricUR U ε)
    (hgap : ε < (2 : ℝ) ^ (ℓ - (n : ℝ)))
    {M : ι → Matrix (Fin (2 ^ n) × Fin dB) (Fin (2 ^ n) × Fin dB) ℂ} (hM : IsPOVM M) :
    IsLockingScheme n t (metricURLockingEncoding U) ℓ
      ((2 * ε) / ((2 : ℝ) ^ (ℓ - (n : ℝ)) - ε)) ∧
    shannonEntropy (unifDist (2 ^ n)) -
      ∑ i : ι, outcomeProb (metricURLockingEncoding U) (unifDist (2 ^ n)) (M i) *
        shannonEntropy (posteriorMsgDist (metricURLockingEncoding U) (unifDist (2 ^ n)) (M i)) ≤
      ε * (n : ℝ) + binEntropy ε :=
  ⟨metricUR_implies_minEntropy_locking_thm3_3 hUR hgap,
   locking_implies_accessible_info_bound_prop3_2 hε1
     (metricUR_implies_uniform_locking_thm3_3 hUR) hM⟩

end MetricUR13Consumer
