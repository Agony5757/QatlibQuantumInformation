module

public import QatlibQuantumInformation.Papers.BiasedEUR23.BiasedSamplingEUR

@[expose] public section

open QatlibQuantumInformation.Papers.BiasedEUR23

section ConsumerCheck

example {n : ℕ} (b : Fin n → Fin 2) {Q : ℝ} (hQ : 0 ≤ Q) :
    ((hammingBall b Q).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * hHat Q) :=
  hammingBall_card_le b hQ

example {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) (i j : Fin 4) :
    (inner2 (biasedBellVec b j) (bellVec i)) ^ 2 = bellTransitionProb b i j :=
  biasedBell_overlap_sq hb1 hb2 i j

example {N : ℕ} (PT : Finset (Fin N) → ℝ) (δ ε0 : ℝ)
    (hbin : ∀ x : Fin N → Fin 2,
      ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin N) =>
        ¬|subsetRelWeight t x - subsetRelWeight tᶜ x| ≤ δ), PT t ≤ ε0)
    (q : Fin N → Fin 4) :
    ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin N) =>
      ¬|subsetRelCount13 t q - subsetRelCount13 tᶜ q| ≤ δ), PT t ≤ ε0 :=
  lemma4_sampling_reduction PT δ ε0 hbin q

example (m : ℕ) {p ν : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hν : p ≤ ν) :
    binomTail m p ((m : ℝ) * ν) ≤ Real.exp (-2 * (m : ℝ) * (ν - p) ^ 2) :=
  binomTail_le_hoeffding m hp0 hp1 hν

example {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (q : Fin m → Fin 2) (i j : Fin m → Fin 4) (l : Fin n → Fin 4)
    {ν δ : ℝ}
    (hq : count13 j = countOnes q)
    (hdist : (hammingDist i j : ℝ) ≤ (m : ℝ) * ν)
    (hclose : |(count13 l : ℝ) / (n : ℝ) - (count13 i : ℝ) / (m : ℝ)| ≤ δ) :
    (count13 l : ℝ) / (n : ℝ) ≤ relWeight q + ν + δ :=
  eq28_weight_transfer hm hn q i j l hq hdist hclose

example {m : ℕ} (hm : 0 < m) {b ε : ℝ} (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    let ν_printed := 4 * b ^ 2 + Real.sqrt (Real.log (1 / (2 * ε)) / (m : ℝ))
    Real.exp (-2 * (m : ℝ) * (ν_printed - 4 * b ^ 2) ^ 2) = 4 * ε ^ 2 :=
  eq16_nu_printed_hoeffding_value hm hε0 hε_half

example {qx : ℝ} (hq1 : qx < 1 / 2) :
    asympRateBiased 0 qx = asympRateStandard 0 qx :=
  asympRateBiased_zero_bias hq1

end ConsumerCheck
