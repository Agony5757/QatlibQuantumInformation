module

public import QatlibQuantumInformation.Papers.StrongSchrod16.StrongerSchrodingerUR

@[expose] public section

open QatlibQuantumInformation.Papers.TripleCanonUR14
open QatlibQuantumInformation.Papers.StrongSchrod16

namespace StrongSchrod16Consumer

theorem consumer_stronger_schrodinger_two {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b ψ_perp : H) (hperp : ‖ψ_perp‖ = 1) :
    ∃ α : ℝ,
      2 * ‖inner ℂ a b‖ + ‖inner ℂ (a - Complex.exp (-Complex.I * (α : ℂ)) • b) ψ_perp‖ ^ 2 ≤
        ‖a‖ ^ 2 + ‖b‖ ^ 2 := by
  obtain ⟨α, _, hsum, _, _⟩ := eq9_eq17_stronger_schrodinger_sum a b ψ_perp hperp
  exact ⟨α, hsum⟩

theorem consumer_stronger_triple_canonical {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {ℏ : ℝ} (d : CanonicalStateData H ℏ) (ψ_perp : H)
    (hperp : ‖ψ_perp‖ = 1) :
    Real.sqrt 3 * ℏ +
      (2 / 3) * ‖inner ℂ (d.centeredQ + omega3 • d.centeredP +
        (omega3 * omega3) • d.centeredR) ψ_perp‖ ^ 2 ≤
      d.varQ + d.varP + d.varR :=
  eq24_stronger_than_triple_canonical_ur d ψ_perp hperp

theorem consumer_symmetrized_three {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (a b c : H) :
    (2 * Real.sqrt 3 / 3) * (|(inner ℂ a b).im| + |(inner ℂ b c).im| + |(inner ℂ c a).im|) ≤
      ‖a‖ ^ 2 + ‖b‖ ^ 2 + ‖c‖ ^ 2 :=
  eq26_symmetrized_three_observable_ur a b c

end StrongSchrod16Consumer
