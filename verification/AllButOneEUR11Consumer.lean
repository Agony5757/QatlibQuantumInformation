module

public import QatlibQuantumInformation.Papers.AllButOneEUR11.AllButOneEUR

open scoped BigOperators RealInnerProductSpace
open QatlibQuantumInformation.Papers.AllButOneEUR11

namespace AllButOneEUR11Consumer

/-- Consumer check: Theorem 7 (subset probability bound) and Corollary 8 (good event). -/
example {m : ℕ} (hm : 0 < m) {d X : Type*} [Fintype d] [DecidableEq d] [DecidableEq X]
    (B : Fin m → X → d → ℂ)
    (horth : ∀ j x y, star (B j x) ⬝ᵥ B j y = if x = y then 1 else 0)
    {c M_L : ℝ} (hc : 0 ≤ c) (hML : 0 ≤ M_L)
    (hover : ∀ j k : Fin m, j ≠ k → ∀ x y, ‖star (B j x) ⬝ᵥ B k y‖ ≤ c)
    (L : Fin m → Finset X)
    (hsize : ∀ j k : Fin m, j ≠ k → Real.sqrt ((L j).card * (L k).card) ≤ M_L)
    (ρ : MState d) :
    ∑ j : Fin m, ∑ x ∈ L j, ⟪ketBra (B j x), ρ.M⟫ ≤ 1 + c * ((m : ℝ) - 1) * M_L :=
  theorem7_subset_prob_bound hm B horth hc hML hover L hsize ρ

/-- Consumer check: Theorem 9 independent virtual guess construction (zero & inflation cases). -/
example {m : ℕ} (hm : 0 < m) (PJ e : Fin m → ℝ) (hPJ0 : ∀ j, 0 ≤ PJ j)
    (hPJ1 : ∑ j : Fin m, PJ j = 1) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1)
    {α bound : ℝ} (hα : 0 < α) (hαle : α ≤ (2 * (m : ℝ) - 1) * bound) (hb : 0 ≤ bound)
    (hsum : ∑ j : Fin m, e j = (m : ℝ) - 1 - α) :
    ∑ j : Fin m, (e j + (α / (1 + α)) * (1 - e j)) = (m : ℝ) - 1 :=
  (theorem9_inflation_case hm PJ hPJ0 hPJ1 e he0 he1 hα hαle hb hsum).2.1

end AllButOneEUR11Consumer
