module

import QatlibQuantumInformation.Papers.UnivMemEUR13.UniversalMemoryEUR

set_option autoImplicit false

open QatlibQuantumInformation.Papers.UnivMemEUR13

section ConsumerChecks

variable {d dA dB X Z : Type}
variable [Fintype d] [DecidableEq d] [Nonempty d]
variable [Fintype dA] [DecidableEq dA] [Nonempty dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype X] [DecidableEq X] [Nonempty X]
variable [Fintype Z] [DecidableEq Z] [Nonempty Z]

/-- Consumer check: Lemma 1 (Eqs. (6), (8), (9)) in bits. -/
example (ρ : MState d) (Λ₁ : POVM X d) (Λ₂ : POVM Z d)
    (h1 : ∀ x : X, (Λ₁.mats x).trace ≤ 1) (h2 : ∀ z : Z, (Λ₂.mats z).trace ≤ 1) :
    2 * QatlibQuantumInformation.Papers.DiscordUpper12.S_bit ρ ≤
      shannonBits (Λ₁.measure ρ) + shannonBits (Λ₂.measure ρ) :=
  lemma1_nondegenerate_bits_eq9 ρ Λ₁ Λ₂ h1 h2

/-- Consumer check: Post-measurement conditional entropy identity (Eq. (11)). -/
example (ρ : MState (dA × dB)) (Λ : POVM X dA) :
    measCondEntropyNat ρ Λ = shannonNat (Λ.measure ρ.traceRight) - povmHolevoA ρ Λ :=
  measCondEntropyNat_eq_shannon_sub_holevo_eq11 ρ Λ

/-- Consumer check: Theorem 1 (Eq. (10)) universal memory-assisted EUR in bits. -/
example (ρ : MState (dA × dB)) (Λ₁ : POVM X dA) (Λ₂ : POVM Z dA)
    (h1 : ∀ x : X, (Λ₁.mats x).trace ≤ 1) (h2 : ∀ z : Z, (Λ₂.mats z).trace ≤ 1) :
    2 * qCondEntropyBits ρ + 2 * quantumDiscordABits ρ ≤
      measCondEntropyBits ρ Λ₁ + measCondEntropyBits ρ Λ₂ :=
  theorem1_universal_memory_eur_bits_eq10 ρ Λ₁ Λ₂ h1 h2

/-- Consumer check: Two-qubit Werner state strict dominance over Berta et al. (Sec. 2.1.1). -/
example : werner2BertaBound (1 / 2) < werner2UnivBound (1 / 2) :=
  werner2_univBound_gt_bertaBound (by norm_num) (by norm_num)

/-- Consumer check: Two-qutrit Werner state strict dominance over Pati et al. (Sec. 2.1.2). -/
example (f : ℝ) : werner3PatiBound f < werner3UnivBound f :=
  (werner3_univBound_gt_patiBound f).2

end ConsumerChecks
