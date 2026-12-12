module

public import QatlibQuantumInformation.Papers.SumURMUS26.MinimumUncertaintyStates

@[expose] public section

open scoped InnerProductSpace
open QatlibQuantumInformation.Concepts.ObservableVariance
open QatlibQuantumInformation.Papers.SumURMUS26

section ConsumerCheck

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

example {A B : H →L[ℂ] H} (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {ψ : H} (hψ : ‖ψ‖ = 1) {s : ℝ} (hs : s ^ 2 = 1)
    (hmus : variance A ψ + variance B ψ = 2 * s * (qCorr A B ψ).im) :
    variance A ψ = variance B ψ ∧
      stdDev A ψ = stdDev B ψ ∧
      (qCorr A B ψ).re = 0 ∧
      stdDev A ψ * stdDev B ψ = (1 / 2 : ℝ) * ‖⟪ψ, commutator A B ψ⟫_ℂ‖ ∧
      ∀ ψ_perp : H, ⟪ψ, ψ_perp⟫_ℂ = 0 →
        ‖⟪ψ_perp, A ψ + ((s : ℂ) * Complex.I) • B ψ⟫_ℂ‖ ^ 2 = 0 :=
  sum_ur_mus_implies_product_mus hA hB hψ hs hmus

example {X₁ X₂ : H →L[ℂ] H} (h1 : (X₁ : H →ₗ[ℂ] H).IsSymmetric) (h2 : (X₂ : H →ₗ[ℂ] H).IsSymmetric)
    (hccr : ∀ v : H, commutator X₁ X₂ v = ((1 / 2 : ℂ) * Complex.I) • v)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    (1 / 2 : ℝ) ≤ variance X₁ ψ + variance X₂ ψ ∧
      (1 / 4 : ℝ) ≤ stdDev X₁ ψ * stdDev X₂ ψ ∧
      (variance X₁ ψ + variance X₂ ψ = 1 / 2 ↔ variance X₁ ψ = 1 / 4 ∧ variance X₂ ψ = 1 / 4) :=
  quadrature_mus_and_squeezing_equivalence h1 h2 hccr hψ

example {ℏ : ℝ} (hℏ : ℏ ≠ 0) (a b x : ℝ) :
    deriv (deriv (gaussianPsiL ℏ a b)) x -
        (2 * Complex.I * (b : ℂ) / (ℏ : ℂ)) * deriv (gaussianPsiL ℏ a b) x -
        ((((x - a : ℝ) : ℂ) ^ 2 + (b : ℂ) ^ 2 - (ℏ : ℂ)) / (ℏ : ℂ) ^ 2) * gaussianPsiL ℏ a b x = 0 :=
  schrodinger_lhs_gaussian_solution hℏ a b x

example (ℏ μ δ : ℝ) (C : ℂ) (x : ℝ) :
    ‖eq36Wavefunction ℏ μ δ C x‖ = ‖C‖ :=
  eq36_const_modulus_nonnormalizable ℏ μ δ C x

end ConsumerCheck
