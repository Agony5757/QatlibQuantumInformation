module

public import QatlibQuantumInformation.Papers.WYDInfoUR09.WYDUncertainty

@[expose] public section

open QatlibQuantumInformation.Papers.WYDInfoUR09

section ConsumerCheck

example (ρ : MState (Fin 2)) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {A B : Matrix (Fin 2) (Fin 2) ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (1 / 4 : ℝ) * ‖lAlpha ρ α A B‖ ^ 2 ≤ wydInfo ρ α A * wydAntiInfo ρ α B ∧
      (1 / 4 : ℝ) * ‖lAlpha ρ α A B‖ ^ 2 ≤ wydInfo ρ α B * wydAntiInfo ρ α A ∧
      (1 / 4 : ℝ) * ‖lAlpha ρ α A B‖ ^ 2 ≤ wydUncertainty ρ α A * wydUncertainty ρ α B :=
  qubit_wyd_uncertainty_relations ρ hα0 hα1 hA hB

example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (1 / 4 : ℝ) * ‖(ρ.m * (A * B - B * A)).trace‖ ^ 2 ≤
        wydInfo ρ (1 / 2) A * wydAntiInfo ρ (1 / 2) B ∧
      (1 / 4 : ℝ) * ‖(ρ.m * (A * B - B * A)).trace‖ ^ 2 ≤
        wydUncertainty ρ (1 / 2) A * wydUncertainty ρ (1 / 2) B :=
  luo_skew_ur_at_half ρ hA hB

example :
    ∃ (ρ : MState (Fin 2)) (A B : Matrix (Fin 2) (Fin 2) ℂ),
      A.IsHermitian ∧ B.IsHermitian ∧
      wydInfo ρ (1 / 4) A * wydAntiInfo ρ (1 / 4) B <
        (1 / 4 : ℝ) * ‖(ρ.m * (A * B - B * A)).trace‖ ^ 2 :=
  ⟨_, _, _, section2_counterexample_luo_eq3⟩

example :
    ∃ (ρ : MState (Fin 3)) (A B : Matrix (Fin 3) (Fin 3) ℂ),
      A.IsHermitian ∧ B.IsHermitian ∧
      wydInfo ρ (3 / 4) A * wydAntiInfo ρ (3 / 4) B <
        (1 / 4 : ℝ) * ‖lAlpha ρ (3 / 4) A B‖ ^ 2 ∧
      wydUncertainty ρ (3 / 4) A * wydUncertainty ρ (3 / 4) B <
        (1 / 4 : ℝ) * ‖lAlpha ρ (3 / 4) A B‖ ^ 2 :=
  ⟨_, _, _, qutrit_counterexample_eq8_and_eq10⟩

end ConsumerCheck
