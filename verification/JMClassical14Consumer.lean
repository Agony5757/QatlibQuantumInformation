module

public import QatlibQuantumInformation.Papers.JMClassical14.JMClassicality

open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Papers.JMClassical14

namespace JMClassical14Consumer

/-- Consumer check: Observation 1 (joint measurability ↔ unsteerability for all states) and
Observation 2 (coexistence does not imply joint measurability). -/
example {ι X d : Type} [Fintype X] [Fintype d] [DecidableEq d] [Nonempty d] [Nonempty ι]
    (A : ι → POVM X d) :
    JointlyMeasurable A ↔
      ∀ (dB : Type) [Fintype dB] [DecidableEq dB] (ρ : MState (d × dB)), Unsteerable ρ A :=
  observation1_jm_iff_unsteerable A

example :
    ∃ (A₁ : POVM (Fin 3) (Fin 3)) (A₂ : POVM (Fin 2) (Fin 3)),
      CoexistentPair A₁ A₂ ∧ ¬ JointlyMeasurablePair A₁ A₂ :=
  observation2_coexistent_not_jm

/-- Consumer check: Eq. (9) white-noise transfer identity between state and POVM. -/
example {X dA dB : Type*} [Fintype X] [Fintype dA] [Fintype dB]
    [DecidableEq dA] [DecidableEq dB] [Nonempty dA]
    (ρ : MState (dA × dB)) (A : POVM X dA) (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (x : X) :
    aliceSteeredOp (whiteNoiseState ρ lam h0 h1) (A.mats x) =
      aliceSteeredOp ρ ((whiteNoisePOVM A lam h0 h1).mats x) :=
  eq9_noise_transfer ρ A lam h0 h1 x

end JMClassical14Consumer
