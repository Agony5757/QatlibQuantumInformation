module

import QatlibQuantumInformation.Papers.QubitIncompNL25.QubitIncompNonlocality

set_option autoImplicit false

open QatlibQuantumInformation.Papers.QubitIncompNL25

section ConsumerChecks

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Consumer check: Proposition C.1 (Separable map ↔ Jointly measurable). -/
example {nx na : ℕ} (hnx : 0 < nx) (M : POVMCollection d nx na) :
    IsSeparableMap M ↔ IsJointlyMeasurable M :=
  isSeparableMap_iff_jointlyMeasurable hnx M

/-- Consumer check: Necessity of incompatibility for multipartite Bell nonlocality. -/
example {N nx na : ℕ} (M : POVMCollection d nx na) (hJM : IsJointlyMeasurable M)
    (ρ : MState (Fin N → d)) :
    IsBellLocal (quantumBehavior M ρ) :=
  jointlyMeasurable_implies_bellLocal M hJM ρ

/-- Consumer check: Theorem 3 (Qubit incompatibility → Multipartite Bell nonlocality). -/
example {nx na : ℕ} (hnx : 0 < nx) (M : POVMCollection (Fin 2) nx na)
    (hIncomp : ¬ IsJointlyMeasurable M)
    {MapType : Type*} (B : ChannelClassificationBridge MapType)
    (hQubitDichotomy : ∀ Φ, B.IsPos Φ → B.IsLEA Φ → B.IsCP Φ ∨ B.IsCP (B.transposeMap Φ))
    (hWitnessBridge : ¬ IsSeparableMap M →
      (∀ (N : ℕ) (ρ : MState (Fin N → Fin 2)), IsBellLocal (quantumBehavior M ρ)) →
      ∃ Φ : MapType, B.IsPos Φ ∧ ¬ B.IsCP Φ ∧ B.IsLEA Φ) :
    ∃ (N : ℕ) (ρ : MState (Fin N → Fin 2)), ¬ IsBellLocal (quantumBehavior M ρ) :=
  theorem3_qubit_incompat_implies_multipartite_nonlocality hnx M hIncomp B hQubitDichotomy
    hWitnessBridge

/-- Consumer check: Visibility monotonicity `η_JM(M) ≤ η_{k+1}^Bell(M) ≤ η_k^Bell(M)`. -/
example [Nonempty d] (k : ℕ) {nx na : ℕ} (hnx : 0 < nx) (M : POVMCollection d nx na) :
    ηJM M ≤ ηBell (k + 1) M ∧ ηBell (k + 1) M ≤ ηBell k M :=
  ⟨ηJM_le_ηBell (k + 1) M, ηBell_antitone k hnx M⟩

/-- Consumer check: Appendix F exact two-party Pauli `X, Z` CHSH threshold `η_2^Bell(P) = 2^(-1/4)`. -/
example :
    (∀ ρ : MState (Fin 2 × Fin 2), |(ρ.m * pauliCHSHOp).trace.re| ≤ 2 * Real.sqrt 2) ∧
    (∃ ρ : MState (Fin 2 × Fin 2), (ρ.m * pauliCHSHOp).trace.re = 2 * Real.sqrt 2) ∧
    (∀ η : ℝ, 0 ≤ η →
      (2 < η ^ 2 * (2 * Real.sqrt 2) ↔ 1 / Real.sqrt (Real.sqrt 2) < η)) :=
  pauli_chsh_threshold_appF

end ConsumerChecks
