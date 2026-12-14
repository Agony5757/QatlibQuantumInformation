module

public import QatlibQuantumInformation.Papers.DIIncomp21.DIIncompatibility

open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Papers.DIIncomp21

namespace DIIncomp21Consumer

/-- Consumer check: Sec. II IR definition ↔ SDP equivalence (Eqs. 2–3), Sec. III–IV MMM DI
relaxation soundness (Eqs. 4–9), and App. E AMM special case (Eq. E1). -/
example {X A dA dB ι : Type} [Fintype X] [DecidableEq X] [Fintype A] [DecidableEq A]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype ι] [DecidableEq ι]
    (ρAB : MState (dA × dB)) (S_ops : ι → Matrix (dA × dB) (dA × dB) ℂ)
    {i₀ : ι} (hI : S_ops i₀ = 1) (E : X → POVM A dA) {t : ℝ} (ht : 0 ≤ t)
    (hAch : IRDefAchievable E t) :
    Nonempty (DIFixedIRFeasible (X := X) (A := A) i₀ t) := by
  obtain ⟨S⟩ := (ir_def_iff_sdp_eq3 E ht).mp hAch
  exact ⟨ir_sdp_induces_di_feasible ρAB S_ops hI E S⟩

/-- Consumer check: Sec. VI & App. C Slater feasibility and GMIR DI relaxation soundness. -/
example {A dA dB ι : Type} [Fintype A] [DecidableEq A]
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype ι] [DecidableEq ι]
    (hA : 0 < Fintype.card A) (ρAB : MState (dA × dB))
    (S_ops : ι → Matrix (dA × dB) (dA × dB) ℂ) {i₀ : ι} (hI : S_ops i₀ = 1)
    (E : Fin 3 → POVM A dA) :
    Nonempty (DIGMIRFixedFeasible (A := A) i₀ (3 * ((Fintype.card A : ℝ) ^ 3) - 1)) :=
  ⟨gmir_sdp_induces_di_feasible ρAB S_ops hI E (gmir_sdp_slater_feasible hA E)⟩

end DIIncomp21Consumer
