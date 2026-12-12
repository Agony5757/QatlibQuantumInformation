module

public import QatlibQuantumInformation.Papers.AsympEUR15.MajorizationEUR

@[expose] public section

open scoped Matrix
open Filter
open QatlibQuantumInformation.Papers.AsympEUR15
open QatlibQuantumInformation.Concepts.ShannonEntropy

section ConsumerCheck

example {m : ℕ} {x y : Fin m → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i) (hmaj : Majorizes x y) :
    shannonEntropyNat y ≤ shannonEntropyNat x :=
  shannonEntropyNat_schur_concave hx0 hy0 hmaj

example {K : ℕ} {z : Fin (K + 1) → ℝ} {r : Fin K → ℝ}
    (hz0 : ∀ i, 0 ≤ z i) (hr0 : ∀ j, 0 ≤ r j)
    (hmaj : Majorizes z (Fin.cons 1 r)) :
    shannonEntropyNat r ≤ shannonEntropyNat z :=
  theorem3_direct_sum_entropy_bound hz0 hr0 hmaj

example {N : ℕ} (hN : 4 ≤ N)
    {Q : Fin N → ℝ} (hQ0 : ∀ i, 0 ≤ Q i) (hQsum : ∑ i, Q i = 1)
    (hfirst : (1 / 4 : ℝ) ≤ Q ⟨0, by omega⟩) :
    shannonEntropyNat Q ≤
      (3 / 4 : ℝ) * Real.log ((N : ℝ) - 1) +
        (1 / 4 : ℝ) * Real.log 4 + (3 / 4 : ℝ) * Real.log (4 / 3) :=
  proposition12_tensor_majorization_ceiling hN hQ0 hQsum hfirst

example {N : ℕ} (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ) (hU : Uᴴ * U = 1) :
    ∃ i j : Fin N, (1 : ℝ) / (N : ℝ) ≤ ‖U i j‖ ^ 2 :=
  unitary_max_entry_sq_ge_inv hN U hU

example {c c2 : ℝ} (hc2 : 0 < c2) (hcc2 : c2 ≤ c) (hc1 : c ≤ 1) :
    boundMU c ≤ boundCP c c2 :=
  boundMU_le_boundCP hc2 hcc2 hc1

example {L : ℕ} (hL : 2 ≤ L) (C3 : ℝ) (M : ℕ → ℝ)
    (hupper : ∀ᶠ N : ℕ in atTop, M N ≤ (((L : ℝ) - 1) / (L : ℝ)) * Real.log (N : ℝ))
    (hlower : ∀ᶠ N : ℕ in atTop, (((L : ℝ) - 1) / (L : ℝ)) * Real.log (N : ℝ) - C3 ≤ M N) :
    Tendsto (fun N : ℕ => M N / Real.log (N : ℝ)) atTop (nhds (1 - 1 / (L : ℝ))) :=
  corollary18_wehner_winter_limit hL C3 M hupper hlower

end ConsumerCheck
