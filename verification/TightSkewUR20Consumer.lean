module

public import QatlibQuantumInformation.Papers.TightSkewUR20.TightSkewUR

@[expose] public section

open QatlibQuantumInformation.Papers.TightSkewUR20

section ConsumerCheck

example {d : Type*} [Fintype d] [DecidableEq d] {n : ℕ} (hn : 2 ≤ n) (ρ : MState d)
    (M : Fin n → Matrix d d ℂ) :
    lb1 ρ M ≤ ∑ i : Fin n, skewInfo ρ (M i) :=
  theorem1_tight_skew_sum_ur hn ρ M

example {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) (M₀ M₁ : Matrix d d ℂ) :
    skewInfo ρ M₀ + skewInfo ρ M₁ = (1 / 2 : ℝ) * (skewInfo ρ (M₀ + M₁) + skewInfo ρ (M₀ - M₁)) ∧
      (1 / 2 : ℝ) * max (skewInfo ρ (M₀ + M₁)) (skewInfo ρ (M₀ - M₁)) ≤
        skewInfo ρ M₀ + skewInfo ρ M₁ :=
  theorem1_two_obs_equality ρ M₀ M₁

example {d : Type*} [Fintype d] [DecidableEq d] {N k : ℕ} (hN : 3 ≤ N) (ρ : MState d)
    (K : Fin N → Fin k → Matrix d d ℂ) (π : Fin N → Equiv.Perm (Fin k)) :
    (1 / ((N : ℝ) - 2)) *
        ((∑ p ∈ orderedPairs N, ∑ i : Fin k, skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i))) -
          (1 / ((N : ℝ) - 1) ^ 2) *
            ∑ i : Fin k, (∑ p ∈ orderedPairs N,
              Real.sqrt (skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i)))) ^ 2) ≤
      ∑ t : Fin N, channelSkewInfo ρ (K t) :=
  theorem3_channels_skew_ur hN ρ K π

example {d : Type*} [Fintype d] [DecidableEq d] {N k : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (K : Fin N → Fin k → Matrix d d ℂ) (π : Fin N → Equiv.Perm (Fin k)) :
    (1 / (N : ℝ)) * (∑ i : Fin k, skewInfo ρ (∑ t : Fin N, K t (π t i))) +
        (2 / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) *
          ∑ i : Fin k, (∑ p ∈ orderedPairs N,
            Real.sqrt (skewInfo ρ (K p.1 (π p.1 i) - K p.2 (π p.2 i)))) ^ 2 ≤
      ∑ t : Fin N, channelSkewInfo ρ (K t) :=
  theorem4_channels_tight_skew_ur hN ρ K π

example {d : Type*} [Fintype d] [DecidableEq d] {k : ℕ} (ρ : MState d)
    (K₁ K₂ : Fin k → Matrix d d ℂ) (π₁ π₂ : Equiv.Perm (Fin k)) :
    channelSkewInfo ρ K₁ + channelSkewInfo ρ K₂ =
        (1 / 2 : ℝ) * ∑ i : Fin k,
          (skewInfo ρ (K₁ (π₁ i) + K₂ (π₂ i)) + skewInfo ρ (K₁ (π₁ i) - K₂ (π₂ i))) ∧
      max ((1 / 2 : ℝ) * ∑ i : Fin k, skewInfo ρ (K₁ (π₁ i) + K₂ (π₂ i)))
          ((1 / 2 : ℝ) * ∑ i : Fin k, skewInfo ρ (K₁ (π₁ i) - K₂ (π₂ i))) ≤
        channelSkewInfo ρ K₁ + channelSkewInfo ρ K₂ :=
  theorem4_two_channels_equality ρ K₁ K₂ π₁ π₂

end ConsumerCheck
