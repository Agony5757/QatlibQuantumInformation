module

public import QatlibQuantumInformation.Papers.GenSchwarzUR26.GeneralizedSchwarzUR

@[expose] public section

open QatlibQuantumInformation.Papers.GenSchwarzUR26

namespace GenSchwarzUR26Consumer

theorem consumer_theorem1_and_theorem2 {d : Type*} [Fintype d]
    (ψ : EuclideanSpace ℂ (Fin 2)) (hψ : ‖ψ‖ = 1) (X Y : HermitianMat (Fin 2) ℂ)
    (hX : 0 < stdDevPure ψ X) (hY : 0 < stdDevPure ψ Y)
    (φ : EuclideanSpace ℂ d) (A₁ A₂ A₃ : HermitianMat d ℂ)
    (h1 : 0 < stdDevPure φ A₁) (h2 : 0 < stdDevPure φ A₂) (h3 : 0 < stdDevPure φ A₃)
    (h12 : pearsonCoeff φ A₁ A₂ = 1) (h23 : pearsonCoeff φ A₂ A₃ = 1) :
    covPure ψ X Y ≠ 0 ∧
    0 ≤ (corrMat3 φ A₁ A₂ A₃).det ∧
    pearsonCoeff φ A₁ A₃ = 1 :=
  ⟨theorem1_qubit_no_uncorrelated_non_eigenstate ψ hψ X Y hX hY,
   (det_corrMat3_eq_and_nonneg φ A₁ A₂ A₃ h1 h2 h3).2,
   corollary2_intelligent_transitivity φ A₁ A₂ A₃ h1 h2 h3 h12 h23⟩

end GenSchwarzUR26Consumer
