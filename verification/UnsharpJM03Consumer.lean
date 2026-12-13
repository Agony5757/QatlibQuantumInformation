module

import QatlibQuantumInformation.Papers.UnsharpJM03.UnsharpJointMeas

open QatlibQuantumInformation.Papers.UnsharpJM03
open scoped ComplexOrder

/-- Ordinary consumer verifying all main exported theorems of Busch & Shilladay (2003). -/
example (s : SchemeParams) (r : Fin 3 → ℝ) (hr : r3Norm r ≤ 1) :
    (s.schemeEffect 1 1).PosSemidef ∧
    s.N1 ^ 2 + s.N2 ^ 2 = (1 - s.A ^ 2) * (1 - s.B ^ 2) ∧
    (1 - s.A ^ 2) ≤ 1 - (s.A * r 2) ^ 2 := by
  have hpsd := s.schemeEffect_posSemidef 1 1 (by norm_num) (by norm_num)
  have hid := (s.contrast_identity_eq9).1
  have hvar := s.marginal1_variance_decomp_eq10 r hr
  refine ⟨hpsd, hid, ?_⟩
  simpa [hvar.1] using hvar.2.2

example (s : SchemeParams) :
    s.N1 ^ 2 + s.N2 ^ 2 + s.A ^ 2 ≤ 1 ∧
    s.N1 ^ 2 + s.N2 ^ 2 + s.B ^ 2 ≤ 1 := by
  have h := s.contrast_unsharpness_payoff_eq11_13
  exact ⟨h.1, h.2.1⟩

example (a b : Fin 3 → ℝ) (horth : r3Dot a b = 0) :
    UnbiasedQubitJM a b ↔ r3NormSq a + r3NormSq b ≤ 1 :=
  orthogonal_qubit_jointlyMeasurable_iff_eq14 a b horth

example (a b : Fin 3 → ℝ)
    (h : r3Norm (fun k => a k + b k) / 2 + r3Norm (fun k => a k - b k) / 2 ≤ 1) :
    UnbiasedQubitJM a b :=
  (unbiased_qubit_jointlyMeasurable_iff a b).mpr h
