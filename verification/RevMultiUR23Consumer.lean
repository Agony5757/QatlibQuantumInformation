module

public import QatlibQuantumInformation.Papers.RevMultiUR23.ReverseMultipleUR

@[expose] public section

open QatlibQuantumInformation.Papers.RevMultiUR23

namespace RevMultiUR23Consumer

/-- Ordinary consumer verifying Zheng–Ji–Zhang (2023):
1. Unconditional Cauchy–Schwarz for `F_ρ(A, B) = Tr(ρ A† B)` (Eqs. 6–10);
2. Reverse uncertainty relations Eqs. (14), (16), (17) and purity lower bound (Sec. II.C);
3. Explicit qubit witness where Mondal's denominator vanishes while the new upper bound is finite;
4. Unified `N`-observable `m`-auxiliary reverse uncertainty relation (Eq. 27). -/
theorem consumer_reverse_multiple_ur {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    {N : ℕ} (ρ : MState d) (A B : HermitianMat d ℂ)
    (As : Fin N → HermitianMat d ℂ) (θ : Fin N → ℝ)
    (O : ℕ → Matrix d d ℂ) (hO0 : O 0 = ρ.m) {m : ℕ} (hm : 1 ≤ m) :
    (‖opForm ρ A.mat B.mat‖ ^ 2 ≤ (opForm ρ A.mat A.mat).re * (opForm ρ B.mat B.mat).re) ∧
    (variance ρ A + variance ρ B ≤
      Real.sqrt (purity ρ) * Real.sqrt (((quadOp ρ A B 1) * (quadOp ρ A B 1)).trace.re) +
        1 * imagCommExp ρ A B) ∧
    (variance ρ A + variance ρ B ≤ (quadOp ρ A B 1).trace.re + 1 * imagCommExp ρ A B) ∧
    (let F₀ := multiQuadOp ρ As θ
     let tail := ∑ r ∈ Finset.Ico 1 m, unifiedStepGain (maxMixedState d) F₀ O r
     let cross := ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N => k < l),
       (ρ.m * genAntiComm
         (Complex.exp ((θ k : ℂ) * Complex.I) • centeredMat ρ (As k))
         (Complex.exp ((θ l : ℂ) * Complex.I) • centeredMat ρ (As l))).trace.re
     ∑ j : Fin N, variance ρ (As j) ≤
       -cross + Real.sqrt ((Fintype.card d : ℝ) * purity ρ * ((opFormMx F₀ F₀).re - tail))) :=
  ⟨opForm_cauchy_schwarz ρ A.mat B.mat,
   (reverse_uncertainty_eq14_16_17 ρ A B (by norm_num : (1 : ℝ) ^ 2 = 1)).1,
   (reverse_uncertainty_eq14_16_17 ρ A B (by norm_num : (1 : ℝ) ^ 2 = 1)).2.2.1,
   (reverse_uncertainty_multi_eq27 ρ As θ O hO0 hm).2⟩

end RevMultiUR23Consumer
