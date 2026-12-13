module

public import QatlibQuantumInformation.Papers.QFIVariance22.QFIVarianceUR

open scoped Matrix
open QatlibQuantumInformation.Papers.GenMandelTamm96
open QatlibQuantumInformation.Papers.QFIVariance22

namespace QFIVariance22Consumer

/-- Consumer check: Eq. (8), Eqs. (13)–(14), Eq. (24), Eq. (23), Eq. (38), the uniqueness of the
SLD second moment and Observation 2. -/
example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) {c : ℝ} (hc : c ≠ 0) (N : Matrix d d ℂ)
    (hlyapN : ((1 / 2 : ℝ) : ℂ) • (ρ.m * N + N * ρ.m) = unitaryTangent ρ B)
    (hcond : unitaryTangent ρ B =
      ((1 / 2 : ℝ) : ℂ) • (ρ.m * ((c : ℝ) : ℂ) • A + ((c : ℝ) : ℂ) • A * ρ.m)) :
    qfi ρ B ≤ 4 * genVar ρ B ∧
    qfi ρ B = genVar ρ (sldOp ρ (unitaryTangent ρ B)) ∧
    (ρ.m * sldOp ρ (unitaryTangent ρ B)).trace = 0 ∧
    (ρ.m * (sldOp ρ (unitaryTangent ρ B) * sldOp ρ (unitaryTangent ρ B))).trace =
      (ρ.m * (N * N)).trace ∧
    rsBound ρ A B = Real.sqrt (((expC ρ (A * B + B * A)).re - 2 * (expC ρ A).re * (expC ρ B).re) ^ 2 +
      commExp ρ A B ^ 2) ∧
    (1 / 4 : ℝ) * rsBound ρ A B ^ 2 ≤ genVar ρ A * genVar ρ B ∧
    rsBound ρ A B ≤ 2 * Real.sqrt (genVar ρ A * genVar ρ B) ∧
    commExp ρ A B ^ 2 ≤ genVar ρ A * qfi ρ B ∧
    qfi ρ B = c ^ 2 * genVar ρ A ∧
    commExp ρ A B ^ 2 = genVar ρ A * qfi ρ B :=
  ⟨qfi_le_four_var_eq8 ρ hB, qfi_eq_var_sld_eq13 ρ hB, sld_mean_zero_eq14 ρ B,
   sld_second_moment_unique ρ _ (unitaryTangent_hasSupport ρ B) hlyapN,
   rsBound_eq_eq24 ρ hA hB, robertson_schrodinger_eq23 ρ hA hB, rsBound_le_two_sqrt ρ hA hB,
   improved_heisenberg_robertson_eq38 ρ hA hB,
   (obs2_sufficient_condition_eq51 ρ hA hB hc hcond).1,
   (obs2_sufficient_condition_eq51 ρ hA hB hc hcond).2.2⟩

/-- Consumer check: Eq. (31), Appendix A, Eqs. (57)–(58), Eq. (64), Eq. (63), Eqs. (99)–(101). -/
example {d : Type} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι] (ρ : MState d)
    (D : Deco d ι ρ) {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) {α β : ℝ}
    (hα : 0 ≤ α) (hβ : 0 ≤ β) (a : ι → ℝ) (ha : ∀ k, 0 ≤ a k) :
    ∑ k, D.prob k * genVar (D.state k) A ≤ genVar ρ A ∧
    (∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * a k)) ^ 2 ≤
      (∑ k, D.prob k * genVar (D.state k) A) * (∑ k, D.prob k * a k) ∧
    (1 / 4 : ℝ) * (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 ≤ genVar ρ A * genVar ρ B ∧
    ∑ k, (trivialDeco ρ).prob k * rsBound ((trivialDeco ρ).state k) A B = rsBound ρ A B ∧
    Real.sqrt (α * β) * (∑ k, D.prob k * rsBound (D.state k) A B) ≤ α * genVar ρ A + β * genVar ρ B :=
  ⟨genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix A hA,
   weighted_cs_sqrt_appendixA D.prob (fun k => genVar (D.state k) A) a D.prob_nonneg
     (fun k => genVar_nonneg (D.state k) hA) ha,
   concave_roof_bound_eq57_eq58 ρ D hA hB, concave_roof_ge_robertson_eq64 ρ,
   (weighted_sum_eq99_eq101 ρ hA hB hα hβ D).2.2⟩

/-- Consumer check: Eqs. (62), (63) + vertical-line decomposition, Eq. (65), and the Bloch
expectation/variance identities. -/
example (r₀ r₁ r₂ α : ℝ) (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1)
    (hpure : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 = 1) :
    genVar (blochState r₀ r₁ r₂ hr) pauliX = 1 - r₀ ^ 2 ∧
    expC (blochState r₀ r₁ r₂ hr) (Bmat α) = ((Real.cos α * r₀ + Real.sin α * r₁ : ℝ) : ℂ) ∧
    rsBound (blochState r₀ r₁ r₂ hr) pauliX (Bmat α) ^ 2 =
      4 * genVar (blochState r₀ r₁ r₂ hr) pauliX * genVar (blochState r₀ r₁ r₂ hr) (Bmat α) ∧
    (∃ (ι : Type) (_ : Fintype ι) (D : Deco (Fin 2) ι (blochState r₀ r₁ r₂ hr)),
      (1 / 4 : ℝ) * (∑ k, D.prob k * rsBound (D.state k) pauliX (Bmat α)) ^ 2 =
        genVar (blochState r₀ r₁ r₂ hr) pauliX * genVar (blochState r₀ r₁ r₂ hr) (Bmat α)) ∧
    genVar (blochState 0 0 0 (by norm_num)) pauliX *
        genVar (blochState 0 0 0 (by norm_num)) (Bmat (Real.pi / 2)) = 1 ∧
    rsBound (blochState 0 0 0 (by norm_num)) pauliX (Bmat (Real.pi / 2)) = 0 ∧
    (∃ (ι : Type) (_ : Fintype ι) (D : Deco (Fin 2) ι (blochState 0 0 0 (by norm_num))),
      ∑ k, D.prob k * rsBound (D.state k) pauliX (Bmat (Real.pi / 2)) = 2) := by
  obtain ⟨ι, hι, D, hD⟩ := qubit_concave_roof_eq58 hr α
  refine And.intro (blochState_var_pauliX r₀ r₁ r₂ hr) ?_
  refine And.intro (blochState_exp_B r₀ r₁ r₂ hr α) ?_
  refine And.intro (pure_qubit_saturates_eq62 hr hpure α) ?_
  refine And.intro ⟨ι, hι, D, hD⟩ ?_
  exact completely_mixed_separates_eq65

end QFIVariance22Consumer
