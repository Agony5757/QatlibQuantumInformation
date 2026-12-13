module

public import QatlibQuantumInformation.Papers.StateIndepUR18.StateIndependentUR

@[expose] public section

open QatlibQuantumInformation.Papers.StateIndepUR18

namespace StateIndepUR18Consumer

theorem consumer_qubit_and_separable_criterion {N K : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
    (ρ : MState (Fin 2)) (a₁ a₂ : Fin 3 → ℝ)
    (hindep : ∀ c : ℝ, a₁ ≠ c • a₂ ∧ a₂ ≠ c • a₁)
    (hrpos : 0 < vecNormSq (pauliBlochFrame.blochVec ρ))
    (S : SeparableBlochState N ι (K := K))
    (U V : Matrix ι ι ℝ) (hU : U.transpose * U = 1) (hV : V.transpose * V = 1) :
    ((1 - vecNormSq (pauliBlochFrame.blochVec ρ)) * vecNormSq a₁ +
      (1 - vecNormSq (pauliBlochFrame.blochVec ρ)) * vecNormSq a₂ <
      stateVar ρ (pauliBlochFrame.obs a₁) + stateVar ρ (pauliBlochFrame.obs a₂)) ∧
    (4 * ((N : ℝ) - 1) ≤ localObsVarSum N S.r S.s S.T U V) ∧
    (∑ i : ι, quadForm S.T (U i) (V i) ≤
      2 * ((N : ℝ) - 1) / (N : ℝ) - (1 / 2 : ℝ) * (vecNorm S.r - vecNorm S.s) ^ 2) :=
  ⟨corollary2_qubit_horn_strict_eq17 ρ a₁ a₂ hindep hrpos,
   (corollary4_separable_lur_eq28_31 S U V hU hV).2,
   corollary4_ky_fan_entanglement_criterion_eq29_33 S U V hU hV⟩

end StateIndepUR18Consumer
