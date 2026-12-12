module

public import QatlibQuantumInformation.Papers.FineGrainEUR12.FineGrainedMemoryEUR

@[expose] public section

open QatlibQuantumInformation.Papers.FineGrainEUR12
open QatlibQuantumInformation.Concepts.ShannonEntropy

section ConsumerCheck

example {c₁ c₂ c₃ : ℝ} (hphys : IsPhysicalBellDiag c₁ c₂ c₃)
    (n : Fin 3 → ℝ) (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    binaryEntropyBit ((1 - c₃) / 2) + binaryEntropyBit ((1 - max |c₁| (max |c₂| |c₃|)) / 2) ≤
      binaryEntropyBit (disagreeProb (maxMixedMarginalState c₁ c₂ c₃) ![0, 0, 1]) +
        binaryEntropyBit (disagreeProb (maxMixedMarginalState c₁ c₂ c₃) n) :=
  (fineGrained_bellDiag_optimal_lower_bound hphys n hn).2

example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    binaryEntropyBit (disagreeProb (maxMixedMarginalState (2 * p - 1) (-1) (2 * p - 1)) ![0, 0, 1]) +
      binaryEntropyBit (disagreeProb (maxMixedMarginalState (2 * p - 1) (-1) (2 * p - 1)) ![0, 1, 0]) =
        binaryEntropyBit (1 - p) :=
  (bellDiag_li_experiment_analysis hp0 hp1).2.2.2.2.1

example {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    wernerBertaBoundBit p < wernerFineGrainedBoundBit p :=
  werner_fineGrained_dominates_berta.2.2.1 p hp0 hp1

end ConsumerCheck
