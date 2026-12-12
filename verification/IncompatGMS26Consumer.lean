module

public import QatlibQuantumInformation.Papers.IncompatGMS26.IncompatibilityGMS

@[expose] public section

open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Papers.IncompatGMS26

namespace IncompatGMS26Consumer

/-- Consumer exercising End Matter Lemmas 1–4, Theorem 1 (general, GHZ, and W states),
Theorem 2 (noisy Pauli `X, Y` incompatibility, Eqs. (14)–(16) PSD decomposition, and universal
non-GMS including extra local measurements), and Theorem 3 (Eq. (11) ↔ non-GMS for all states). -/
theorem consumer_incompat_gms_summary :
    (¬ JointlyMeasurablePair noisyPauliX noisyPauliY ∧ ¬ JointlyMeasurable noisyPauliFamily) ∧
    AdmitsEq10Decomp noisyPauliFamily noisyPauliFamily ∧
    (∀ (dC : Type) [Fintype dC] [DecidableEq dC] (ρ : MState ((Fin 2 × Fin 2) × dC)),
      IsTwoSidedNonGMS (fun x y a b =>
        leftSteerOp ρ (((noisyPauliFamily x).mats a).kronecker ((noisyPauliFamily y).mats b)).mat)) :=
  ⟨theorem2_noisyPauli_incompatible, theorem2_admits_eq10, fun _ _ _ ρ => theorem2_noisyPauli_no_gms ρ⟩

theorem consumer_ghz_w_steer_noisy_pauli :
    (¬ IsOneSidedNonGMS (fun x a => steerMap (ghzState 2) ((noisyPauliFamily x).mats a).mat)) ∧
    (¬ IsOneSidedNonGMS (fun x a => steerMap (wState 2) ((noisyPauliFamily x).mats a).mat)) :=
  ⟨(theorem1_ghz (by omega) noisyPauliFamily).mp theorem2_noisyPauli_incompatible.2,
   (theorem1_w_state (by omega) noisyPauliFamily).mp theorem2_noisyPauli_incompatible.2⟩

theorem consumer_theorem3_equiv {X Y OutA OutB dA dB : Type}
    [Fintype X] [Fintype Y] [Fintype OutA] [Fintype OutB]
    [Fintype dA] [Fintype dB] [DecidableEq dA] [DecidableEq dB]
    [Nonempty dA] [Nonempty dB]
    (A : X → POVM OutA dA) (B : Y → POVM OutB dB) :
    AdmitsEq11Decomp A B ↔
      ∀ (dC : Type) [Fintype dC] [DecidableEq dC] (ρ : MState ((dA × dB) × dC)),
        IsTwoSidedNonGMS (fun x y a b =>
          leftSteerOp ρ (((A x).mats a).kronecker ((B y).mats b)).mat) :=
  theorem3_two_sided_di_iff A B

end IncompatGMS26Consumer
