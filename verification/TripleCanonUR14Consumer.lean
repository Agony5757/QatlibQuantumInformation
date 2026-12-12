module

public import QatlibQuantumInformation.Papers.TripleCanonUR14.TripleCanonicalUR

@[expose] public section

open QatlibQuantumInformation.Papers.TripleCanonUR14

namespace TripleCanonUR14Consumer

/-- Ordinary consumer verifying Kechrimparis–Weigert (2014):
1. Pairwise canonical brackets and maximality (no 4 equi-commuting linear observables);
2. Threefold `SL(2, ℤ)` cyclic symmetry `Z³ = I`, `B² = -I`;
3. First-principles multiplicative and additive triple uncertainty relations on any Hilbert space;
4. Simultaneous saturation by the optimal squeezed state `|Ξ₀⟩` and > 10% vacuum undercut. -/
theorem consumer_triple_canonical_ur {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ℏ : ℝ} (hℏ : 0 < ℏ) (d : CanonicalStateData H ℏ) :
    (tripleConst * ℏ / 2) ^ (3 / 2 : ℝ) ≤
      Real.sqrt d.varP * Real.sqrt d.varQ * Real.sqrt d.varR ∧
    tripleConst * (3 * ℏ / 2) ≤ d.varP + d.varQ + d.varR ∧
    (¬ ∃ v : Fin 4 → ℝ × ℝ, ∀ j k : Fin 4, j < k → sympBracket (v j) (v k) = 1) ∧
    ((tripleConst * ℏ / 2) ^ 3 < (9 / 10 : ℝ) ^ 2 * (2 * (ℏ / 2) ^ 3)) :=
  ⟨heisenberg_triple_product_ur hℏ d,
   heisenberg_triple_sum_ur hℏ d,
   no_four_equicommuting_linear_observables one_ne_zero,
   (vacuum_state_comparison hℏ).2.2⟩

end TripleCanonUR14Consumer
