module

public import QatlibQuantumInformation.Papers.NumRadiusUR16.NumericalRadiusUR

open scoped Matrix
open QatlibQuantumInformation.Papers.NumRadiusUR16

namespace NumRadiusUR16Consumer

/-- Consumer check: Lemma 2.1, Eq. (2.1), and Lemma A1 (`w(E₁)` & `w(E₂)`). -/
example {d : ℕ} (hd : 0 < d) {x : Fin d → ℂ} (hx : vecNormSq x = 1)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (a b c : ℂ) :
    pureStdDev x A = opNorm (comm A (projOf x)) ∧
    opNorm (comm A (projOf x)) = numRadius (comm A (projOf x)) ∧
    numRadius (matE1 a b c) = Real.sqrt (‖b‖ ^ 2 + (‖a‖ + ‖c‖) ^ 2) / 2 ∧
    numRadius (matE2 a c) = (‖a‖ + ‖c‖) / 2 :=
  ⟨(lemma2_1_stdDev_eq_opNorm_eq_numRadius hd hx hA).1,
   (lemma2_1_stdDev_eq_opNorm_eq_numRadius hd hx hA).2,
   lemmaA1_E1_numRadius a b c,
   lemmaA1_E2_numRadius a c⟩

/-- Consumer check: Theorem 3.1 (Eqs. 3.1–3.2), Theorem 4.1 (Eqs. 4.1–4.2),
Theorem 4.3 (Eq. 4.7), and Theorem 2.2 (Eqs. 2.4–2.5). -/
example {d n : ℕ} (hn : 1 ≤ n) {ρ A B C D : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hC : C.IsHermitian) (hD : D.IsHermitian)
    {As : Fin (2 * n) → Matrix (Fin d) (Fin d) ℂ} (hAs : ∀ j, (As j).IsHermitian) :
    ‖mixedCov ρ A B‖ ≤ mixedStdDev ρ A * mixedStdDev ρ B ∧
    (1 / 4 : ℝ) * (mixedVar ρ C * ‖mixedCov ρ A B‖ ^ 2 + mixedVar ρ A * ‖mixedCov ρ B C‖ ^ 2) +
      (1 / 2 : ℝ) * ‖mixedCov ρ A B * mixedCov ρ B C * mixedCov ρ A C‖ ≤
      mixedVar ρ A * mixedVar ρ B * mixedVar ρ C ∧
    (1 / 2 : ℝ) * ‖mixedCov ρ B C‖ *
      (‖mixedCov ρ A D‖ + mixedStdDev ρ A * mixedStdDev ρ D) ≤
      mixedStdDev ρ A * mixedStdDev ρ B * mixedStdDev ρ C * mixedStdDev ρ D ∧
    (1 / 2 : ℝ) *
      (∏ j : Fin (n - 1),
        ‖mixedCov ρ (As ⟨2 * j.val + 1, by omega⟩) (As ⟨2 * j.val + 2, by omega⟩)‖) *
      (‖mixedCov ρ (As ⟨0, by omega⟩) (As ⟨2 * n - 1, by omega⟩)‖ +
        mixedStdDev ρ (As ⟨0, by omega⟩) * mixedStdDev ρ (As ⟨2 * n - 1, by omega⟩)) ≤
      ∏ j : Fin (2 * n), mixedStdDev ρ (As j) :=
  ⟨theorem3_1_schrodinger_eq3_1 hρ hA hB,
   theorem4_1_three_obs_eq4_1 hρ hA hB hC,
   theorem4_3_four_obs_eq4_7 hρ hA hB hC hD,
   theorem2_2_even_eq2_4 hn hρ hAs⟩

/-- Consumer check: Example 4.2 Pauli bounds (Eqs. 1.6, 4.3, 4.5, 4.6) & tightness. -/
example {r₁ r₂ r₃ : ℝ} (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) :
    (8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3) * |r₁ * r₂ * r₃| ^ ((3 : ℝ) / 2) ≤
      (1 - r₁ ^ 2) * (1 - r₂ ^ 2) * (1 - r₃ ^ 2) :=
  let h := example4_2_pauli_bounds_eq4_6 hr
  h.2.1.trans h.2.2

end NumRadiusUR16Consumer
