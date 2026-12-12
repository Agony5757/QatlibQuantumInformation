module

public import QatlibQuantumInformation.Papers.StabilizerEUR12.StabilizerEUR

@[expose] public section

open QatlibQuantumInformation.Papers.AntiCommEUR08
open QatlibQuantumInformation.Papers.StabilizerEUR12

namespace StabilizerEUR12Consumer

theorem consumer_stabilizer_and_tsallis_and_graph {n : ℕ} {d : Type} [Fintype d] [DecidableEq d]
    {L : ℕ} (S T : StabilizerGroup n) (hne : (S.support \ T.support).Nonempty)
    (Γ : AntiCommFamily d L) (hL : 0 < L) (ρ : MState d) (m : ℕ)
    (y : Fin (2 * m) → ZMod 2) (yOdd : Fin (2 * m + 1) → ZMod 2)
    (AOdd : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (ZMod 2)) :
    (((L : ℝ) - 1) / (L : ℝ) * ((1 - (2 : ℝ) ^ (1 - (4 : ℝ))) / ((4 : ℝ) - 1)) ≤
      (1 / (L : ℝ)) * ∑ k : Fin L, tsallisOfSq 4 (bias Γ ρ k ^ 2)) ∧
    ((1 / 2 : ℝ) * tsallisOfSq 4 0 ≤
      (1 / (((S.support \ T.support) ∪ (T.support \ S.support)).card : ℝ)) *
        ∑ p ∈ (S.support \ T.support) ∪ (T.support \ S.support),
          tsallisOfSq 4 ((((stabState S).m * pauliStrMat p).trace.re) ^ 2)) ∧
    |graphOverlap (2 * m) y (completeGraphAdj (2 * m))| = (1 / 2 : ℝ) ^ m ∧
    |graphOverlap (2 * m + 1) yOdd AOdd| ≠ (2 : ℝ) ^ (-((2 * m + 1 : ℕ) : ℝ) / 2) :=
  ⟨theorem6_tsallis_eur Γ hL (Or.inr (by norm_num)) ρ,
   (theorem10_stabilizing_operators_eur_eq19 S T hne (tsallisOfSq 4)
      ((lemma7_tsallis_concavity_eq13_16 4).1 (Or.inr (by norm_num)))
      (tsallisOfSq_zero_nonneg (by norm_num)) (tsallisOfSq_one (by norm_num))).1 (stabState S),
   appendixB_complete_graph_even_eqB6 m y,
   appendixB_odd_never_maximally_strong m yOdd AOdd⟩

end StabilizerEUR12Consumer
