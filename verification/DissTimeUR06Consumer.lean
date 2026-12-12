module

public import QatlibQuantumInformation.Papers.DissTimeUR06.DissipativeTimeEnergyUR

namespace DissTimeUR06Consumer

open QatlibQuantumInformation.Papers.DissTimeUR06

section
variable {d : Type*} [Fintype d] [DecidableEq d]

-- Generalized Schrödinger and Heisenberg-Robertson uncertainty relations (Eqs. 14–18).
example (ρ : MState d) (F G : HermitianMat d ℂ) :
    cov ρ F G ^ 2 + commExp ρ F G ^ 2 ≤ cov ρ F F * cov ρ G G :=
  generalized_schrodinger_ur ρ F G

example (ρ : MState d) (F G : HermitianMat d ℂ) (hc : corrC ρ F G ≠ 0) :
    corrC ρ F G ^ 2 ≤ 1 / (1 + corrR ρ F G ^ 2 / corrC ρ F G ^ 2) ∧
    1 / (1 + corrR ρ F G ^ 2 / corrC ρ F G ^ 2) ≤ 1 - corrR ρ F G ^ 2 ∧
    1 - corrR ρ F G ^ 2 ≤ 1 :=
  schrodinger_sharper_chain ρ F G hc

-- Exact rate equation and exact time-energy uncertainty relation (Eqs. 13, 22, 27–31, 44).
example (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ)
    (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hF : 0 < stdDev ρ F) (hH : 0 < stdDev ρ H) :
    (hbar / 2) / (charTime hbar kB tau ρ H M F * stdDev ρ H) =
      |corrC ρ F H + dimlessRatio hbar kB tau ρ H M * corrR ρ F M| :=
  exact_time_energy_ur hbar kB tau ρ H M F hh hkB htau hF hH

example (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ)
    (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau) (hH : 0 < stdDev ρ H) :
    (hbar / 2) ^ 2 / (charTime hbar kB tau ρ H M F ^ 2 * cov ρ H H) ≤
      1 + dimlessRatio hbar kB tau ρ H M ^ 2 +
        2 * dimlessRatio hbar kB tau ρ H M * corrC ρ M H :=
  sharpest_time_energy_ur_eq27 hbar kB tau ρ H M F hh hkB htau hH

example (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ)
    (hrate : obsRate hbar kB tau ρ H M F ≠ 0) :
    tauUD hbar kB tau ρ H M ≤ charTime hbar kB tau ρ H M F :=
  tauUD_le_charTime hbar kB tau ρ H M F hrate

-- Entropy operator linked to Qatlib Sᵥₙ and projector rate bounds (Eqs. 32–38, 57–62).
example (kB : ℝ) (ρ : MState d) :
    expect ρ (entropyOp kB ρ) = kB * Sᵥₙ ρ :=
  expect_entropyOp kB ρ

example (hbar kB tau : ℝ) (ρ : MState d) (H M P : HermitianMat d ℂ)
    (hP : P.mat * P.mat = P.mat) :
    |obsRate hbar kB tau ρ H M P| ≤
      Real.sqrt (expect ρ P * (1 - expect ρ P)) / tauUD hbar kB tau ρ H M ∧
    |obsRate hbar kB tau ρ H M P| ≤ 1 / (2 * tauUD hbar kB tau ρ H M) :=
  projector_rate_bounds hbar kB tau ρ H M P hP

-- SEA time-energy / time-Massieu and time-energy / time-entropy uncertainty relations (Eqs. 76–77).
example (hbar kB tau theta : ℝ) (ρ : MState d) (H H' F : HermitianMat d ℂ)
    (hth : theta ≠ 0) (hcomm : Commute H'.mat H.mat)
    (horth : cov ρ (seaMassieuOp kB theta ρ H') H' = 0)
    (hrate : obsRate hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F ≠ 0) :
    1 ≤ (charTime hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F * stdDev ρ H / (hbar / 2)) ^ 2 +
      (charTime hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F *
        stdDev ρ (entropyOp kB ρ) / (kB * tau)) ^ 2 :=
  sea_time_energy_entropy_ur hbar kB tau theta ρ H H' F hth hcomm horth hrate

end

end DissTimeUR06Consumer
