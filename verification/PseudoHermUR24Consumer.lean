module

public import QatlibQuantumInformation.Papers.PseudoHermUR24.PseudoHermitianUR

@[expose] public section

open QatlibQuantumInformation.Papers.PseudoHermUR24
open scoped ComplexOrder

section ConsumerCheck

example {d : Type} [Fintype d] [DecidableEq d] {η ρ A B : Matrix d d ℂ}
    (hη : η.PosSemidef) (hρ : ρ.PosSemidef) (hnorm : (ρ * η).trace = 1)
    (hA : IsPseudoHermitian η A) (hB : IsPseudoHermitian η B) :
    0 ≤ etaVar η ρ A ∧
      0 ≤ etaVar η ρ B ∧
      ‖etaExpect η ρ (A * B) - etaExpect η ρ A * etaExpect η ρ B‖ ^ 2 ≤
        etaVar η ρ A * etaVar η ρ B :=
  pseudoHermitian_uncertainty_relation hη hρ hnorm hA hB

example :
    etaPos3.PosSemidef ∧
      IsPseudoHermitian etaPos3 obsAPos3 ∧
      IsPseudoHermitian etaPos3 obsBPos3 :=
  eq5_positive_metric_system

example :
    IsPseudoHermitian etaIndef3 obsAIndef3 ∧
      IsPseudoHermitian etaIndef3 obsBIndef3 ∧
      (let ρ₁ := ketBra ![1, 1, 1]
       (ρ₁ * etaIndef3).trace = 1 ∧
       etaVar etaIndef3 ρ₁ obsAIndef3 * etaVar etaIndef3 ρ₁ obsBIndef3 <
         ‖etaExpect etaIndef3 ρ₁ (obsAIndef3 * obsBIndef3) -
           etaExpect etaIndef3 ρ₁ obsAIndef3 * etaExpect etaIndef3 ρ₁ obsBIndef3‖ ^ 2) ∧
      (let ρ₂ := ketBra ![((1 / Real.sqrt 2 : ℝ) : ℂ), ((1 / Real.sqrt 2 : ℝ) : ℂ), 0]
       (ρ₂ * etaIndef3).trace = 1 ∧
       etaVar etaIndef3 ρ₂ obsAIndef3 < 0) :=
  eq6_indefinite_metric_violation_and_negative_variance

end ConsumerCheck
