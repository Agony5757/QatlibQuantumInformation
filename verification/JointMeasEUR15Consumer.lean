module

import QatlibQuantumInformation.Concepts.POVM.JointMeasurability
import QatlibQuantumInformation.Concepts.ShannonEntropy.ConditionalEntropy
import QatlibQuantumInformation.Papers.JointMeasEUR15.EntropicSteering
import QatlibQuantumInformation.Papers.JointMeasEUR15.QubitUnsharpExample

open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Concepts.ShannonEntropy
open QatlibQuantumInformation.Papers.JointMeasEUR15

example {dB Y₁ Y₂ : Type} [Fintype dB] [Fintype Y₁] [Fintype Y₂] [DecidableEq dB]
    (ρ : MState (Fin 2 × dB)) (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB)
    (hjm : JointlyMeasurablePair B₁ B₂) :
    1 ≤ condEntropyBit (bipartiteJointProb ρ sharpX B₁) +
        condEntropyBit (bipartiteJointProb ρ sharpZ B₂) :=
  qubit_entropic_steering_of_jointly_measurable ρ B₁ B₂ hjm

example :
    JointlyMeasurablePair (unsharpX (1 / 2) (by norm_num) (by norm_num))
      (unsharpZ (1 / 2) (by norm_num) (by norm_num)) := by
  rw [qubit_unsharp_xz_jointly_measurable_iff]
  rw [le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

example :
    ¬ JointlyMeasurablePair sharpX sharpZ := by
  change ¬ JointlyMeasurablePair (unsharpX 1 (by norm_num) (by norm_num))
    (unsharpZ 1 (by norm_num) (by norm_num))
  rw [qubit_unsharp_xz_jointly_measurable_iff]
  rw [not_le, div_lt_one (Real.sqrt_pos.mpr (by norm_num))]
  have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  nlinarith [Real.sqrt_nonneg 2]

example :
    condEntropyBit (bipartiteJointProb singletState sharpX
      (unsharpX (1 / 2) (by norm_num) (by norm_num))) +
    condEntropyBit (bipartiteJointProb singletState sharpZ
      (unsharpZ (1 / 2) (by norm_num) (by norm_num))) =
      2 * binaryEntropyBit (3 / 4) := by
  rw [singlet_cond_entropy_sum_eq (η := 1 / 2) (by norm_num) (by norm_num)]
  congr 2
  norm_num

example {dB Y₁ Y₂ : Type} [Fintype dB] [Fintype Y₁] [Fintype Y₂] [DecidableEq dB]
    (ρ : MState (Fin 2 × dB)) (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB)
    (hjm : JointlyMeasurablePair B₁ B₂) :
    1 - (condEntropyBit (bipartiteJointProb ρ sharpX B₁) +
         condEntropyBit (bipartiteJointProb ρ sharpZ B₂)) ≤ 0 :=
  qkd_key_bound_nonpos_of_jointly_measurable ρ sharpX sharpZ B₁ B₂ qubit_sharp_xz_eur hjm
