module

public import QatlibQuantumInformation.Papers.UnitaryUR18.UnitaryOverlapUR

@[expose] public section

open QatlibQuantumInformation.Papers.UnitaryUR18
open scoped Matrix ComplexOrder

section ConsumerCheck

example {d : Type} [Fintype d] [DecidableEq d] {n : ℕ}
    (ρ : MState d) (U : Fin n → Matrix d d ℂ) :
    0 ≤ (gramMat ρ U).det :=
  unitaryUR_det_nonneg ρ U

example {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) {U V : Matrix d d ℂ} (hU : Uᴴ * U = 1) (hV : Vᴴ * V = 1) :
    ‖expVal ρ (Uᴴ * V) - expVal ρ Uᴴ * expVal ρ V‖ ^ 2 ≤ unitaryVar ρ U * unitaryVar ρ V :=
  (unitaryUR_two ρ hU hV).1

example {d : Type} [Fintype d] (ψ₁ ψ₂ ψ₃ : d → ℂ)
    (h1 : vecInner ψ₁ ψ₁ = 1) (h2 : vecInner ψ₂ ψ₂ = 1) (h3 : vecInner ψ₃ ψ₃ = 1) :
    transProb ψ₁ ψ₂ + transProb ψ₁ ψ₃ + transProb ψ₂ ψ₃ -
      2 * Real.sqrt (transProb ψ₁ ψ₂ * transProb ψ₁ ψ₃ * transProb ψ₂ ψ₃) ≤ 1 :=
  overlap_uncertainty_relation_3 ψ₁ ψ₂ ψ₃ h1 h2 h3

example {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) {V W : Matrix d d ℂ} (hV : Vᴴ * V = 1) (hW : Wᴴ * W = 1) :
    ‖expVal ρ (Wᴴ * Vᴴ * W * V)‖ ≤
      Real.cos (Real.arccos ‖expVal ρ (V * W)‖ - Real.arccos ‖expVal ρ (W * V)‖) :=
  (otoc_upper_bound_and_commutator_lower_bound ρ hV hW).1

end ConsumerCheck
