module

public import QatlibQuantumInformation.Papers.ChannelCohUR24.ChannelCoherenceUR

@[expose] public section

set_option autoImplicit false

open QatlibQuantumInformation.Papers.ChannelCohUR24

section ConsumerCheck

example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (x z : Ket d) :
    ketProb ρ x + ketProb ρ z ≤ 1 + Real.sqrt (ketOverlap x z) ∧
      |ketProb ρ x - ketProb ρ z| ≤ Real.sqrt (1 - ketOverlap x z) :=
  lemma1_mixed ρ x z

example (Φ : CPTPMap (Fin 2) (Fin 2)) (x z : Ket (Fin 2)) (hc : (1 / 2 : ℝ) ≤ ketOverlap x z) :
    binEnt (Real.sqrt (ketOverlap x z)) - 2 * Sᵥₙ (choiState Φ) + 2 * Real.log 2 ≤
      channelRelEntCoherence Φ x + channelRelEntCoherence Φ z :=
  theorem1_channel_relEnt_coherence_UR Φ x z hc

example (M : 𝐔[Fin 2]) (x z : Ket (Fin 2)) :
    4 * Real.sqrt (ketOverlap x z * (1 - ketOverlap x z)) + 2 ≤
      unitaryChannelL1Coherence M x + unitaryChannelL1Coherence M z :=
  theorem2_unitary_channel_l1_coherence_UR M x z

example (α : ℝ) :
    4 ≤ unitaryChannelL1Coherence (ryUnitary α) (compKet 0) +
      unitaryChannelL1Coherence (ryUnitary α) plusKet :=
  (example4_ry_unitary_l1_coherence α).2.2.2

end ConsumerCheck
