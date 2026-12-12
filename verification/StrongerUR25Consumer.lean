module

import QatlibQuantumInformation.Concepts.ObservableVariance.PureStateVariance
import QatlibQuantumInformation.Papers.StrongerUR25.WeakPoint

open scoped InnerProductSpace
open QatlibQuantumInformation.Concepts.ObservableVariance
open QatlibQuantumInformation.Papers.StrongerUR25

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ φ_perp : H} (horth : ⟪φ, φ_perp⟫_ℂ = 0) (hperp : ‖φ_perp‖ = 1) :
    (Complex.I * ⟪φ, commutator A B φ⟫_ℂ).re +
        ‖⟪φ, (A + Complex.I • B) φ_perp⟫_ℂ‖ ^ 2 ≤
      variance A φ + variance B φ := by
  simpa using maccone_pati_first_ineq hA hB horth hperp 1 (by norm_num)

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    {φ : H} (hφ : ‖φ‖ = 1) :
    (1 / 2 : ℝ) * ‖⟪aharonovVaidmanVec (A + B) φ, (A + B) φ⟫_ℂ‖ ^ 2 ≤
      variance A φ + variance B φ :=
  maccone_pati_second_ineq hA hB hφ

example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H} {φ : H} {b : ℝ} (hφ : ‖φ‖ = 1) (heig : B φ = (b : ℂ) • φ) :
    stdDev (A + B) φ = stdDev A φ :=
  (eigenstate_second_ineq_collapse hφ heig).1

example :
    ∃ (A B : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (φ : EuclideanSpace ℂ (Fin 2)),
      (A : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric ∧
      (B : EuclideanSpace ℂ (Fin 2) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2)).IsSymmetric ∧
      ‖φ‖ = 1 ∧
      ⟪φ, commutator A B φ⟫_ℂ = 0 ∧
      0 < stdDev A φ ∧ 0 < stdDev B φ ∧
      2 * |qCov A B φ| = 336 / 625 :=
  qubit_zero_commutator_nontrivial_witness
