module

public import QatlibQuantumInformation.Papers.GPTEUR20.GPTEntropicUR

@[expose] public section

set_option autoImplicit false

open QatlibQuantumInformation.Papers.GPTEUR20
open QatlibQuantumInformation.Concepts.ShannonEntropy
open scoped InnerProductSpace

noncomputable section

/-- Ordinary downstream consumer invoking Theorem 3.2.1 / Theorem 3.3.1 (PUR implies MUR)
and the combined Landau–Pollak entropic PUR/MUR in any weakly self-dual GPT. -/
theorem consumer_gpt_pur_implies_mur {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : WeaklySelfDualGPT V}
    {X Y Xhat Yhat : Type*} [Fintype X] [Fintype Y] [Fintype Xhat] [Fintype Yhat]
    [Nonempty X] [Nonempty Y] [DecidableEq Xhat] [DecidableEq Yhat]
    (A : GPTMeasurement G X) (B : GPTMeasurement G Y)
    (M : GPTMeasurement G (Xhat × Yhat))
    (haddA : ∀ xhat, ∑ yhat : Yhat, M.effect (xhat, yhat) ∈ G.effectCone)
    (haddB : ∀ yhat, ∑ xhat : Xhat, M.effect (xhat, yhat) ∈ G.effectCone)
    {γ : ℝ}
    (hLP : ∀ ω ∈ G.stateSpace, ∀ x y, A.prob ω x + B.prob ω y ≤ γ) :
    (∀ ω ∈ G.stateSpace, -2 * Real.log (γ / 2) ≤
      shannonEntropyNat (A.prob ω) + shannonEntropyNat (B.prob ω)) ∧
    (-2 * Real.log (γ / 2) ≤
      gptEntropicNoiseNat A (M.marginalLeft haddA) +
        gptEntropicNoiseNat B (M.marginalRight haddB)) :=
  landau_pollak_gpt_entropic_pur_and_mur A B M haddA haddB hLP

/-- Ordinary downstream consumer exercising regular polygon theories `Ω_4` (gbit square, Eq. (3.3.19)),
`Ω_8` (octagon, Eq. (3.3.20)), `Ω_5` (self-dual pentagon), and `Ω_∞` (disc, Eq. (3.3.21)). -/
theorem consumer_regular_polygons :
    (⟪polyPureEffectEven 4 0 + polyPureEffectEven 4 (-1), polyPureState 4 (-1)⟫_ℝ =
      1 + polyRadius 4 ^ 2 / Real.sqrt 2) ∧
    (⟪polyPureEffectEven 8 0 + polyPureEffectEven 8 (-2), polyPureState 8 (-1)⟫_ℝ =
      1 + 1 / Real.sqrt 2) ∧
    (⟪polyPureEffectOdd 5 0, polyPureState 5 0⟫_ℝ = 1) ∧
    (⟪discPureEffect 0 + discPureEffect (-(Real.pi / 2)), discPureState (-(Real.pi / 4))⟫_ℝ =
      1 + 1 / Real.sqrt 2) := by
  have h4 := (eq3_3_19_mod8_eq4_gamma 0 0).2
  have h8 := (eq3_3_20_mod8_eq0_gamma (m := 1) le_rfl 0).2.1
  have h5 := (poly_odd_selfDual_eigenstate (n := 5) (by decide) 0).2
  have hinf := (eq3_3_21_disc_gamma 0).2
  exact ⟨by simpa using h4, by simpa using h8, h5, by simpa using hinf⟩

end
