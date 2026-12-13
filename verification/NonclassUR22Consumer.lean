module

public import QatlibQuantumInformation.Papers.NonclassUR22.NonclassUR

open scoped BigOperators
open QatlibQuantumInformation.Papers.NonclassUR22
open QatlibQuantumInformation.Papers.UnsharpJM03

namespace NonclassUR22Consumer

/-- Consumer check: Eq. (12) preparation-noncontextual bound for finite ontic models,
maximal qubit violation `√2`, and impossibility of a noncontextual model for qubit theory. -/
example {Ont : Type} [Fintype Ont] (ξX ξZ : Ont → ℝ)
    (hξX : ∀ o, 0 ≤ ξX o ∧ ξX o ≤ 1) (hξZ : ∀ o, 0 ≤ ξZ o ∧ ξZ o ≤ 1)
    (μ : Fin 4 → Ont → ℝ) (hμ0 : ∀ k o, 0 ≤ μ k o) (hμ1 : ∀ k, ∑ o, μ k o = 1)
    (hX : ∀ k, onticExp ξX (μ k) = signX k * onticExp ξX (μ 0))
    (hZ : ∀ k, onticExp ξZ (μ k) = signZ k * onticExp ξZ (μ 0))
    (hnc : ∀ o, μ 0 o + μ 2 o = μ 1 o + μ 3 o) :
    |onticExp ξX (μ 0)| + |onticExp ξZ (μ 0)| ≤ 1 :=
  noncontextual_bound_eq12 ξX ξZ hξX hξZ μ hμ0 hμ1 hX hZ hnc

example :
    |qubitExp (orbitState violationVec 0) pauliX| +
        |qubitExp (orbitState violationVec 0) pauliZ| = Real.sqrt 2 ∧
    ¬ ∃ (Ont : Type) (_ : Fintype Ont) (ξX ξZ : Ont → ℝ) (μ : Fin 4 → Ont → ℝ),
      (∀ o, 0 ≤ ξX o ∧ ξX o ≤ 1) ∧ (∀ o, 0 ≤ ξZ o ∧ ξZ o ≤ 1) ∧
      (∀ k o, 0 ≤ μ k o) ∧ (∀ k, ∑ o, μ k o = 1) ∧
      (∀ o, μ 0 o + μ 2 o = μ 1 o + μ 3 o) ∧
      (∀ k, onticExp ξX (μ k) = qubitExp (orbitState violationVec k) pauliX) ∧
      (∀ k, onticExp ξZ (μ k) = qubitExp (orbitState violationVec k) pauliZ) :=
  ⟨qubit_violation, qubit_theory_no_noncontextual_model⟩

end NonclassUR22Consumer
