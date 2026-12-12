module

public import QatlibQuantumInformation.Papers.MultiQMAEUR23.MultipartiteQMAEUR

@[expose] public section

set_option autoImplicit false

open QatlibQuantumInformation.Papers.MultiQMAEUR23

/-- Downstream consumer verifying Zhang–Fei (2023) multipartite QMA-EURs:
Lemma 1 (`U_SCB`), Theorems 1–3, MUB tightness comparison, and Sec. III Pauli specializations
(including the Eq. (26) erratum `e001`). -/
noncomputable def multiQMAEUR23Consumer : Prop :=
  (∀ {m n : ℕ} {dA : Type} [Fintype dA] [DecidableEq dA]
      {dB : Fin n → Type} [∀ t, Fintype (dB t)] [∀ t, DecidableEq (dB t)]
      {dM : Fin m → Type} [∀ i, Fintype (dM i)] [∀ i, DecidableEq (dM i)]
      (S : MultipartiteScenario m n dA dB dM), 2 ≤ m →
      (∀ i j : Fin m, i < j → S.owner i = S.owner j →
        -Real.log (S.c i j) + qConditionalEnt (S.ρAB (S.owner i)) ≤
          qConditionalEnt (S.ρMB i) + qConditionalEnt (S.ρMB j)) →
      (∀ i j : Fin m, i < j → S.owner i ≠ S.owner j →
        -Real.log (S.c i j) ≤ qConditionalEnt (S.ρMB i) + qConditionalEnt (S.ρMB j)) →
      (∀ i j : Fin m, i < j →
        -Real.log (S.c i j) + Sᵥₙ S.ρA ≤
          Sᵥₙ (S.ρMB i).traceRight + Sᵥₙ (S.ρMB j).traceRight) →
      uSCB S + max 0 (deltaMN S) ≤ totalCondEntropy S) ∧
  (∀ {m n : ℕ} {dA : Type} [Fintype dA] [DecidableEq dA] [Nonempty dA]
      {dB : Fin n → Type} [∀ t, Fintype (dB t)] [∀ t, DecidableEq (dB t)]
      {dM : Fin m → Type} [∀ i, Fintype (dM i)] [∀ i, DecidableEq (dM i)]
      (S : MultipartiteScenario m n dA dB dM), 2 ≤ m →
      (∀ p ∈ orderedPairs m, S.c p.1 p.2 = (1 : ℝ) / (Fintype.card dA : ℝ)) →
      deltaPrimeMN S ((1 : ℝ) / (Fintype.card dA : ℝ)) ≤ deltaMN S) ∧
  (∀ {m n : ℕ} {dA : Type} [Fintype dA] [DecidableEq dA]
      {dB : Fin n → Type} [∀ t, Fintype (dB t)] [∀ t, DecidableEq (dB t)]
      {dM : Fin m → Type} [∀ i, Fintype (dM i)] [∀ i, DecidableEq (dM i)]
      (S : MultipartiteScenario m n dA dB dM) {U : ℝ},
      uSCB S ≤ totalCondEntropy S → U ≤ totalMeasEntropy S →
      uSCB S + max 0 (U - uSCB S - totalHolevo S) ≤ totalCondEntropy S)

theorem multiQMAEUR23Consumer_holds : multiQMAEUR23Consumer := by
  refine ⟨?_, ?_, ?_⟩
  · intro m n dA _ _ dB _ _ dM _ _ S hm hSame hDiff hBerta
    exact theorem1_multipartite_QMA_EUR S hm hSame hDiff hBerta
  · intro m n dA _ _ _ dB _ _ dM _ _ S hm hc
    exact (mub_deltaPrime_sub_delta_le_zero S hm hc).2
  · intro m n dA _ _ dB _ _ dM _ _ S U hSCB hU
    exact theorem3_uniform_QMA_EUR S hSCB hU

#check @lemma1_uSCB
#check @theorem1_multipartite_QMA_EUR
#check @theorem2_multipartite_QMA_EUR
#check @theorem3_uniform_QMA_EUR
#check @secIIIA_one_memory_pauli
#check @secIIIB_two_memory_pauli_and_erratum
#check @secIIIC_three_memory_pauli
