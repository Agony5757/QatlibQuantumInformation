module

public import QatlibQuantumInformation.Papers.TimeEnergyEUR19.EntropicEnergyTimeUR

@[expose] public section

set_option autoImplicit false

open QatlibQuantumInformation.Papers.TimeEnergyEUR19
open scoped HermitianMat MState

section ConsumerCheck

example {dA E T : Type} [Fintype dA] [DecidableEq dA] [Fintype E] [DecidableEq E]
    [Fintype T] [DecidableEq T] [Nonempty T] {α : ℝ} (hα : 0 < α)
    (spec : HamiltonianSpec dA E) (times : T → ℝ) (ρ : MState dA) :
    (⨅ σ : MState dA,
        SandwichedRelRentropy α
          (clockState spec times ProbDistribution.uniform ρ)
          (MState.uniform ⊗ᴹ σ)) ≤
      renyiAsymmetry α spec ρ :=
  renyi_energy_time_uncertainty_uniform hα spec times ρ

example {dA E T : Type} [Fintype dA] [DecidableEq dA] [Fintype E] [DecidableEq E]
    [Fintype T] [DecidableEq T]
    (spec : HamiltonianSpec dA E) (times : T → ℝ) (p : ProbDistribution T) (ρ : MState dA) :
    qConditionalEnt (clockState spec times p ρ) + relEntAsymmetry spec ρ =
      Sᵥₙ (MState.ofClassical p) +
        (qRelativeEnt (clockState spec times p ρ).traceLeft (dephase spec ρ)).toReal :=
  vonNeumann_energy_time_exact_identity spec times p ρ

example {dA E : Type} [Fintype dA] [DecidableEq dA] [Fintype E] [DecidableEq E]
    (spec : HamiltonianSpec dA E) (times : Fin 2 → ℝ) (ρ : MState dA)
    (hLt : relEntAsymmetry spec ρ < Real.log 2) :
    0 < qConditionalEnt (clockState spec times ProbDistribution.uniform ρ) :=
  no_orthogonalization_below_one_bit spec times ρ hLt

example :
    relEntAsymmetry (spinHalfSpec 1 one_ne_zero) (spinHalfState (Real.pi / 2)) = Real.log 2 :=
  spinHalf_theta_pi_div_two_asymmetry 1 one_ne_zero

end ConsumerCheck
