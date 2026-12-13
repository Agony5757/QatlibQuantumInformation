module

import QatlibQuantumInformation.Papers.MultiMeasEUR15.MultipleMeasurementEUR

open QatlibQuantumInformation.Papers.MultiMeasEUR15

section MultiMeasEUR15Consumer

variable {d dA dB : Type} [Fintype d] [DecidableEq d]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

example [Nonempty d] {N : ℕ} (hN : 0 < N) (Us : Fin N → 𝐔[d]) (ρ : MState d) :
    -Real.log (cyclicDeutschBound hN Us) ≤ ∑ m : Fin N, minEntMeasNat (Us m) ρ ∧
    -Real.log (cyclicDeutschBound hN Us) / Real.log 2 ≤ ∑ m : Fin N, minEntMeasBits (Us m) ρ ∧
    -Real.log (cyclicDeutschBound hN Us) ≤ ∑ m : Fin N, shannonMeasNat (Us m) ρ :=
  theorem1_minEntropy_multi_eur_eq4 hN Us ρ

example [Nonempty d] {N : ℕ} (hN : 0 < N) (Us : Fin N → 𝐔[d])
    (α : Fin N → ℝ) (hα : ∀ m, 0 < α m) (hα1 : ∀ m, α m ≠ 1) (ρ : MState d) :
    -Real.log (cyclicDeutschBound hN Us) ≤ ∑ m : Fin N, renyiMeasNat (α m) (Us m) ρ :=
  theorem1_renyi_multi_eur hN Us α hα hα1 ρ

example [Nonempty d] {n : ℕ} (Us : Fin (n + 1) → 𝐔[d]) (ρ : MState d) :
    -Real.log (multiOverlapBound Us) + (n : ℝ) * Sᵥₙ ρ ≤
      ∑ m : Fin (n + 1), shannonMeasNat (Us m) ρ ∧
    (-Real.log (multiOverlapBound Us) + (n : ℝ) * Sᵥₙ ρ) / Real.log 2 ≤
      ∑ m : Fin (n + 1), shannonMeasBits (Us m) ρ :=
  theorem2_multi_shannon_eur_eq7 Us ρ

example [Nonempty d] (U V W : 𝐔[d]) (ρ : MState d) :
    -Real.log (threeOverlapBound U V W) + 2 * Sᵥₙ ρ ≤
      shannonMeasNat U ρ + shannonMeasNat V ρ + shannonMeasNat W ρ ∧
    (-Real.log (threeOverlapBound U V W) + 2 * Sᵥₙ ρ) / Real.log 2 ≤
      shannonMeasBits U ρ + shannonMeasBits V ρ + shannonMeasBits W ρ :=
  theorem4_three_meas_eur_eqB1 U V W ρ

example [Nonempty d] (U V W : 𝐔[d]) (ρ : MState d) :
    2 * Sᵥₙ ρ - Real.log (coupledThreeOverlap U V W) ≤
      shannonMeasNat U ρ + shannonMeasNat V ρ + 2 * shannonMeasNat W ρ ∧
    (2 * Sᵥₙ ρ - Real.log (coupledThreeOverlap U V W)) / Real.log 2 ≤
      shannonMeasBits U ρ + shannonMeasBits V ρ + 2 * shannonMeasBits W ρ :=
  corollary1_three_meas_eur_eq13 U V W ρ

example [Nonempty dA] {n : ℕ} (Us : Fin (n + 1) → 𝐔[dA]) (ρ : MState (dA × dB)) :
    -Real.log (multiOverlapBound Us) + (n : ℝ) * qConditionalEnt ρ ≤
      ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) ρ) ∧
    (-Real.log (multiOverlapBound Us) + (n : ℝ) * qConditionalEnt ρ) / Real.log 2 ≤
      ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) ρ) / Real.log 2 :=
  theorem3_memory_multi_eur_eq19 Us ρ

example [Nonempty dA] {n : ℕ} (Us : Fin (n + 1) → 𝐔[dA]) (ψ : Ket (dA × dB)) :
    -Real.log (multiOverlapBound Us) + qConditionalEnt (MState.pure ψ) ≤
      ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) (MState.pure ψ)) ∧
    (-Real.log (multiOverlapBound Us) + qConditionalEnt (MState.pure ψ)) / Real.log 2 ≤
      ∑ m : Fin (n + 1), qConditionalEnt (pinchLeft (Us m) (MState.pure ψ)) / Real.log 2 :=
  corollary2_pure_bipartite_eur_eq21 Us ψ

end MultiMeasEUR15Consumer
