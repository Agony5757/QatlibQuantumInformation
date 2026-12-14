module

public import QatlibQuantumInformation.Papers.SchrodingerUR30.SchrodingerUR

open scoped InnerProductSpace
open QatlibQuantumInformation.Concepts.ObservableVariance
open QatlibQuantumInformation.Papers.SchrodingerUR30

namespace SchrodingerUR30Consumer

/-- Consumer check: Schrödinger's complete relation (Eq. 9), canonical determinant form
(Eq. 6†), and phase-space rotation invariance (Annotation p. 2). -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H}
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) (θ : ℝ) :
    (symmCov A B φ) ^ 2 + ‖⟪φ, halfCommutator A B φ⟫_ℂ‖ ^ 2 ≤ variance A φ * variance B φ ∧
    (1 / 4 : ℝ) * ‖⟪φ, commutator A B φ⟫_ℂ‖ ^ 2 ≤ Matrix.det (covMatrix A B φ) ∧
    Matrix.det (covMatrix (phaseSpaceRotA θ A B) (phaseSpaceRotB θ A B) φ) =
      Matrix.det (covMatrix A B φ) :=
  ⟨schrodinger_uncertainty_eq9 hA hB hφ,
   schrodinger_canonical_det_eq6dag hA hB hφ,
   covMatrix_det_phaseSpaceRot_invariant θ hA hB hφ⟩

/-- Consumer check: free-particle minimal position spread (Eq. 13) and relativistic spread
identity (Eq. 16). -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {h t m : ℝ} (hh : 0 < h) (ht : 0 < t) (hm : 0 < m)
    {q₀ p₀ : H →L[ℂ] H}
    (hq : (q₀ : H →ₗ[ℂ] H).IsSymmetric) (hp : (p₀ : H →ₗ[ℂ] H).IsSymmetric)
    (hcc : CanonicalConjugate h q₀ p₀) {φ : H} (hφ : ‖φ‖ = 1)
    (hsat : stdDev q₀ φ * stdDev p₀ φ = h / (4 * Real.pi)) (hqpos : 0 < variance q₀ φ) :
    Real.sqrt (h * t / (2 * Real.pi * m)) ≤ stdDev (freePosition q₀ p₀ t m) φ :=
  (freePosition_min_spread_eq13 hh ht hm hq hp hcc hφ hsat hqpos).1

end SchrodingerUR30Consumer
