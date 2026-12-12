module

public import QatlibQuantumInformation.Papers.MargSurgJM20.MarginalSurgeryJM

@[expose] public section

open QatlibQuantumInformation.Papers.MargSurgJM20
open QatlibQuantumInformation.Concepts.POVM

namespace MargSurgJM20Consumer

noncomputable section

/-- Trine spin POVMs (`N = 3`) realize Specker's scenario on a single qubit for
`η ∈ (2/3, √3 - 1]` (Example 6 & Corollary 8). -/
example :
    let ηMin := 1 / ((3 : ℝ) * Real.sin (Real.pi / (2 * 3)))
    let ηMax := 1 / (((3 : ℝ) - 2) * Real.sin (Real.pi / (2 * 3)) + Real.sin (Real.pi / 3))
    (0 < ηMin ∧ ηMin < ηMax ∧ ηMax ≤ 1) ∧
    ∀ η : ℝ, (hη0 : 0 ≤ η) → (hη1 : η ≤ 1) → ηMin < η → η ≤ ηMax →
      ¬ JointlyMeasurable (planarSymPOVM 3 η hη0 hη1) ∧
      ∀ miss : Fin 3,
        JointlyMeasurable (fun r : Fin (3 - 1) =>
          planarSymPOVM 3 η hη0 hη1 (omitIdx miss r)) :=
  corollary8_N_specker_realization (N := 3) (by omega)

/-- `5`-cycle compatibility scenario on a single qubit (Section III.A). -/
example :
    let ηLo := 1 / (Real.sin (Real.pi / 5) + Real.cos (Real.pi / 5))
    let ηHi := 1 / (Real.sin (Real.pi / (2 * 5)) + Real.cos (Real.pi / (2 * 5)))
    (0 < ηLo ∧ ηLo < ηHi ∧ ηHi ≤ 1) ∧
    ∀ η : ℝ, (hη0 : 0 ≤ η) → (hη1 : η ≤ 1) → ηLo < η → η ≤ ηHi →
      ∀ j k : Fin 5, j ≠ k →
        (JointlyMeasurablePair (planarSymPOVM 5 η hη0 hη1 j) (planarSymPOVM 5 η hη0 hη1 k) ↔
          (j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 ∨ (j.1 = 0 ∧ k.1 = 5 - 1) ∨ (k.1 = 0 ∧ j.1 = 5 - 1))) :=
  ncycle_planar_symmetric_realization (N := 5) (by omega)

/-- Exact planar symmetric threshold for `N = 4` (Theorem 5). -/
example {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    JointlyMeasurable (planarSymPOVM 4 η hη0 hη1) ↔
      η ≤ 1 / ((4 : ℝ) * Real.sin (Real.pi / (2 * 4))) :=
  theorem5_planar_symmetric_iff (N := 4) (by omega) hη0 hη1

/-- General sufficient condition for biased binary qubit POVMs (Theorem 8). -/
example {N : ℕ} (hN : 1 ≤ N) (b : Fin N → ℝ) (a : Fin N → Bloch3)
    (hb0 : ∀ k, 0 ≤ b k) (hmono : Monotone b)
    (hvalid : ∀ k, blochNorm (a k) ≤ 1 - |b k|)
    (hcond : blochNorm (a ⟨0, by omega⟩ + a ⟨N - 1, by omega⟩) +
      ∑ p : Fin (N - 1), blochNorm (a ⟨p.1, by omega⟩ - a ⟨p.1 + 1, by omega⟩) ≤
      2 * (1 - b ⟨N - 1, by omega⟩)) :
    JointlyMeasurable (fun k : Fin N => binaryQubitPOVM (b k) (a k) (hvalid k)) :=
  theorem8_general_sufficient hN b a hb0 hmono hvalid hcond

end

end MargSurgJM20Consumer
