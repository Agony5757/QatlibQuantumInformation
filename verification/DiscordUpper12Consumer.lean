module

import QatlibQuantumInformation.Papers.DiscordUpper12.QuantumDiscord
import QatlibQuantumInformation.Papers.DiscordUpper12.UpperBoundSaturation

open QatlibQuantumInformation.Papers.DiscordUpper12

-- Sec. II: Basic bounds, Koashi-Winter relation, and discord upper bound D(A|B) <= S(B)
example {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB)) :
    0 ≤ quantumDiscord ρ ∧ quantumDiscord ρ ≤ Sᵥₙ ρ.traceLeft :=
  ⟨(quantumDiscord_nonneg ρ).2.2.2, quantumDiscord_le_entropy_measured ρ⟩

example {dA dB dC : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] [Nonempty dA] [Nonempty dB] [Nonempty dC]
    (ψ : Ket (dA × dB × dC)) :
    let ρAB := (MState.pure ψ).assoc'.traceRight
    let ρAC := ((MState.pure ψ).relabel (swapMidRight dA dB dC)).traceRight
    (EoF ρAB : ℝ) + classicalCorr ρAC = Sᵥₙ (MState.pure ψ).traceRight :=
  (koashi_winter ψ).1

-- Sec. III.B: Lemma 2, Theorem 1 (sufficiency & full equivalence), and Theorem 3
example {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB)) :
    (quantumDiscord ρ = Sᵥₙ ρ.traceLeft ↔ Sᵥₙ ρ.traceRight - Sᵥₙ ρ.traceLeft = Sᵥₙ ρ) ∧
      (quantumDiscord ρ = Sᵥₙ ρ.traceLeft ↔ (EoF ρ : ℝ) = Sᵥₙ ρ.traceLeft) :=
  lemma2_saturation_equiv ρ

example {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB)) (h : IsTrappedPureRight ρ) :
    quantumDiscord ρ = Sᵥₙ ρ.traceLeft :=
  (theorem1_sufficiency ρ h).1

example {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Nonempty dA] [Nonempty dB] (hAL : ArakiLiebEqualityStructure dA dB)
    (ρ : MState (dA × dB)) :
    quantumDiscord ρ = Sᵥₙ ρ.traceLeft ↔ IsTrappedPureRight ρ :=
  (theorem1_iff_of_araki_lieb_structure hAL ρ).2

example {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB)) (h : IsTrappedPureLeft ρ) :
    quantumDiscord ρ = Sᵥₙ ρ.traceRight ∧
      quantumDiscord ρ.SWAP = Sᵥₙ ρ.traceRight ∧
      (EoF ρ : ℝ) = Sᵥₙ ρ.traceRight := by
  have hall := theorem3_all_equals_of_trapped ρ h
  exact ⟨hall.1, hall.2.1, hall.2.2.1⟩

-- Sec. III.B: Explicit 2x4 state satisfying Eqs. (22)-(24)
example :
    S_bit example2x4State = 1 ∧
      S_bit example2x4State.traceRight = 1 ∧
      S_bit example2x4State.traceLeft = 2 ∧
      D_bit example2x4State = 1 ∧
      D_bit example2x4State.SWAP = 1 ∧
      EoF_bit example2x4State = 1 :=
  example2x4_entropies_and_correlations

-- Sec. III.C: Repaired strict bound Eq. (25) for mixed two-qubit states with mixed marginals
example (ρ : MState (Fin 2 × Fin 2)) (hρ : 0 < Sᵥₙ ρ)
    (hA : 0 < Sᵥₙ ρ.traceRight) (hB : 0 < Sᵥₙ ρ.traceLeft) :
    quantumDiscord ρ < Sᵥₙ ρ.traceLeft ∧ quantumDiscord ρ.SWAP < Sᵥₙ ρ.traceRight :=
  two_qubit_both_marginals_mixed_strict ρ hρ hA hB

-- Confirmed source errata witnesses (e001: Eq. (2) post-state norm; e002: Eq. (25) two-qubit claim)
example :
    let ρ : MState (Fin 2 × Fin 2) := MState.uniform
    let E0 : HermitianMat (Fin 2) ℂ :=
      ⟨Matrix.single 0 0 (1 : ℂ), by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
        ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    (unnormPostMat ρ E0).trace = (1 / 2 : ℂ) ∧ (unnormPostMat ρ E0).trace ≠ 1 :=
  erratum_eq2_unnormalized_post_state

example :
    |Sᵥₙ twoQubitCounterexample.traceRight - Sᵥₙ twoQubitCounterexample.traceLeft| =
      Sᵥₙ twoQubitCounterexample ∧
    quantumDiscord twoQubitCounterexample = Sᵥₙ twoQubitCounterexample.traceLeft :=
  ⟨erratum_eq25_mixed_two_qubit_counterexample.2.2.1,
    erratum_eq25_mixed_two_qubit_counterexample.2.2.2⟩
