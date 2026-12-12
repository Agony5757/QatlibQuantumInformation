module

public import QatlibQuantumInformation.Papers.InfDimWSU25.InfiniteDimWSU

@[expose] public section

set_option autoImplicit false

open QatlibQuantumInformation.Papers.InfDimWSU25
open scoped InnerProductSpace

noncomputable section

/-- Ordinary downstream consumer calling Lemma 2.1, Theorem 2.2 (order reversal), and Theorem 3.1
(infinite-dimensional classical Cramér–Rao inequality). -/
theorem consumer_pseudoInv_and_classical_cr {D L2 : Type*}
    [AddCommGroup D] [Module ℝ D] [NormedAddCommGroup L2] [InnerProductSpace ℝ L2]
    (M : ClassicalScoreModel D L2) (f : L2) :
    M.fisherForm.InPseudoInvDom (M.estimatorDiff f) ∧
      M.fisherForm.pseudoInv (M.estimatorDiff f) (M.estimatorDiff f) ≤ M.variance f :=
  M.theorem3_1_classical_cramer_rao f

/-- Ordinary downstream consumer calling Theorem 4.1 (quantum Cramér–Rao inequalities),
Lemma 5.1, Lemma 5.3 (nonnegativity of WSU measurement error), Theorem 5.5 (soundness), and
Theorem 5.6 (strengthened infinite-dimensional WSU error–error uncertainty relation). -/
theorem consumer_quantum_wsu {D L2h LRLD L2M : Type*}
    [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup L2h] [InnerProductSpace ℝ L2h] [CompleteSpace L2h]
    [NormedAddCommGroup LRLD] [InnerProductSpace ℂ LRLD] [CompleteSpace LRLD]
    [NormedAddCommGroup L2M] [InnerProductSpace ℝ L2M] [CompleteSpace L2M]
    (Q : QuantumEstimationModel D L2h LRLD)
    (P : QuantumEstimationModel.POVMContraction L2M L2h) (A B : L2h)
    (hdense : ∀ L : L2h, ⟪L, Q.oneS⟫_ℝ = 0 → ∀ ε > 0, ∃ ξ : D, ‖Q.sldMap ξ - L‖ < ε)
    (hA : (Q.povmFisherForm P).InPseudoInvDom (Q.obsDiff A))
    (hB : (Q.povmFisherForm P).InPseudoInvDom (Q.obsDiff B))
    (hcomplexRLD : ∀ c : ℂ,
      (⟪Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B),
        Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B)⟫_ℂ).re ≤
        (Q.povmFisherForm P).pseudoInv (Q.obsDiff A) (Q.obsDiff A) +
          ‖c‖ ^ 2 * (Q.povmFisherForm P).pseudoInv (Q.obsDiff B) (Q.obsDiff B) +
          2 * c.re * (Q.povmFisherForm P).pseudoInv (Q.obsDiff A) (Q.obsDiff B)) :
    0 ≤ Q.wsuError P A ∧
      ((Q.povmFisherForm P).pseudoInv (Q.obsDiff A) (Q.obsDiff B) - Q.sldCov A B) ^ 2 +
        (1 / 4 : ℝ) * (Q.commExpect A B) ^ 2 ≤ Q.wsuError P A * Q.wsuError P B :=
  ⟨(Q.lemma5_3_wsu_error_nonneg hdense P A hA).2,
    (Q.theorem5_6_strengthened_wsu_uncertainty P A B hA hB hcomplexRLD).1⟩

end
