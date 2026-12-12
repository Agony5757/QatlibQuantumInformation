module

public import QatlibQuantumInformation.Papers.DirectTestMUR15.DirectMeasurementUR

@[expose] public section

open QatlibQuantumInformation.Papers.DirectTestMUR15

section DirectTestMUR15Consumer

/-- Ordinary consumer verifying Eqs. (5)–(6) direct Lüders error/disturbance identities,
Wasserstein 2-distance lower bound, qubit state-independent error-distance relations, and
Branciard's circle strengthening from Busch–Stevens (2015). -/
theorem consumer_direct_lueders_and_qubit_metric
    {d K L : Type} [Fintype d] [DecidableEq d] [Fintype K] [Fintype L]
    (ρ : MState d) (a : K → ℝ) (A : SharpPVM d K) (c : L → ℝ) (C : DiscretePOVM d L)
    (hcomm : ∀ k l, (A.effect k).mat * (C.effect l).mat = (C.effect l).mat * (A.effect k).mat)
    (va vc : BlochVec) (hva : blochNormSq va = 1) (hvc : blochNormSq vc ≤ 1)
    {dZ dX : ℝ} (hcirc : (dZ - 1) ^ 2 + (dX - 1) ^ 2 ≤ 1) :
    IsCoupling (povmProb ρ A.toDiscretePOVM) (povmProb ρ C) (luedersJointProb ρ A C) ∧
    (2 * (1 - blochDot va vc) ≤ 2 * blochNorm (va - vc)) ∧
    (2 - Real.sqrt 2 ≤ dZ + dX) :=
  ⟨(commuting_rms_ge_wasserstein ρ a A c C hcomm).1,
   (qubit_error_distance_relations va vc hva hvc).2.1,
   branciard_circle_implies_linear_bound hcirc⟩

/-- Ordinary consumer verifying the Supplement 3-qubit Lund–Wiseman unitary circuit and the
exact equivalence between weak-valued reconstruction and the strong (`γ = 1`) direct test. -/
theorem consumer_lund_wiseman_circuit (γ γ' θ : ℝ) (α β : ℂ)
    (hγ : γ ^ 2 + γ' ^ 2 = 1) (hψ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    lundWisemanCircuit ∈ Matrix.unitaryGroup ThreeQubit ℂ ∧
    (γ = 1 →
      4 * (lwOutcomeProb γ γ' θ α β false true false + lwOutcomeProb γ γ' θ α β false true true) +
      4 * (lwOutcomeProb γ γ' θ α β true false false + lwOutcomeProb γ γ' θ α β true false true) =
        2 * (Real.cos θ - Real.sin θ) ^ 2) :=
  ⟨lundWisemanCircuit_mem_unitaryGroup,
   (supplement_weak_vs_strong_disturbance γ γ' θ α β hγ hψ).2.1⟩

end DirectTestMUR15Consumer

end
