module

public import QatlibQuantumInformation.Papers.CuriositiesUR20.UncertaintyCuriosities

@[expose] public section

open QatlibQuantumInformation.Papers.CuriositiesUR20
open QatlibQuantumInformation.Concepts.ObservableVariance

section ConsumerCheck

example (φ : EuclideanSpace ℂ (Fin 2)) :
    |‖φ 0‖ ^ 2 - ‖φ 1‖ ^ 2| ≤ stdDev pauliX φ * stdDev pauliY φ :=
  (pauli_robertson_and_vanishing φ).2.1

example {φ : EuclideanSpace ℂ (Fin 2)} (hφ : ‖φ‖ = 1) :
    1 ≤ variance pauliX φ + variance pauliY φ :=
  (pauli_sum_variance_lower_bound hφ).2

example (ψ : EuclideanSpace ℂ (Fin 3)) :
    |(star (ψ 0) * ψ 2).im| ≤ stdDev gellMann3 ψ * stdDev gellMann4 ψ :=
  (gellMann_robertson_and_vanishing ψ).2.1

example {l : ℝ} (hl : 0 < l) (ϑ : ℝ) (n : ℤ) :
    ¬ inStdBoxMomentumDom l ϑ (posMul (boxMomentumEigenfunc l ϑ n)) := by
  have hdom := (boxMomentumEigenfunc_in_domains hl ϑ n).1
  have hne : boxMomentumEigenfunc l ϑ n 0 ≠ 0 := by
    have hm := (boxMomentumEigenfunc_in_domains hl ϑ n).2.2 0
    intro h0
    rw [h0, norm_zero] at hm
    have hpos : (0 : ℝ) < 1 / Real.sqrt l := by positivity
    linarith
  exact stdBox_posMul_escapes_domain hl ϑ hdom hne

example :
    ∃ (H₁ H₂ η₁ η₂ A : Matrix (Fin 2) (Fin 2) ℂ) (ψ : Fin 2 → ℂ),
      isPTSymmetric2 H₁ ∧ isPTSymmetric2 H₂ ∧
      η₁.IsHermitian ∧ η₂.IsHermitian ∧
      isMetricObservable2 η₁ H₁ ∧ isMetricObservable2 η₂ H₂ ∧
      isMetricObservable2 η₁ A ∧ ¬ isMetricObservable2 η₂ A ∧
      (metricExpect2 η₂ A ψ).im ≠ 0 :=
  pt_symmetric_observable_hamiltonian_dependent

end ConsumerCheck
