module

public import QatlibQuantumInformation.Papers.FourObsUR25.FourObservableUR

open QatlibQuantumInformation.Papers.FourObsUR25

namespace FourObsUR25Consumer

/-- Consumer check: four-observable sum uncertainty relation (Eq. 11), Robertson specialization
(Eq. 14), and three-observable specialization (Eq. 3). -/
example {d : Type*} [Fintype d] [DecidableEq d] (ν : MState d)
    {H₁ H₂ H₃ H₄ : Matrix d d ℂ}
    (h1 : H₁.IsHermitian) (h2 : H₂.IsHermitian) (h3 : H₃.IsHermitian) (h4 : H₄.IsHermitian) :
    (1 / Real.sqrt 3) *
      (‖expVal ν (comm H₁ H₂) - expVal ν (comm H₃ H₄)‖ +
       ‖expVal ν (comm H₁ H₃) + expVal ν (comm H₂ H₄)‖ +
       ‖expVal ν (comm H₁ H₄) - expVal ν (comm H₂ H₃)‖) ≤
      obsVar ν H₁ + obsVar ν H₂ + obsVar ν H₃ + obsVar ν H₄ ∧
    (1 / 2 : ℝ) * ‖expVal ν (comm H₁ H₂)‖ ≤ Real.sqrt (obsVar ν H₁) * Real.sqrt (obsVar ν H₂) :=
  ⟨four_obs_uncertainty_eq11 ν h1 h2 h3 h4,
   robertson_from_four_obs_eq14 ν h1 h2⟩

/-- Consumer check: non-commuting tightness witness for `1 / √3` and Eq. (17) erratum/strict `k₄`. -/
example (l₁ l₂ : ℝ) :
    let H₁ : Matrix (Fin 2) (Fin 2) ℂ := !![(l₁ : ℂ), 0; 0, (l₂ : ℂ)]
    let H₂ := tightObs (2 * Real.pi / 3)
    let H₃ := tightObs (4 * Real.pi / 3)
    let H₄ := tightObs (2 * Real.pi)
    (1 / Real.sqrt 3) *
      (‖expVal ket0State (comm H₁ H₂) - expVal ket0State (comm H₃ H₄)‖ +
       ‖expVal ket0State (comm H₁ H₃) + expVal ket0State (comm H₂ H₄)‖ +
       ‖expVal ket0State (comm H₁ H₄) - expVal ket0State (comm H₂ H₃)‖) =
      obsVar ket0State H₁ + obsVar ket0State H₂ + obsVar ket0State H₃ + obsVar ket0State H₄ :=
  eq11_tightness_witness l₁ l₂

end FourObsUR25Consumer
