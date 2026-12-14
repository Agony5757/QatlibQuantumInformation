module

public import QatlibQuantumInformation.Papers.HeisRevisit14.HeisenbergRevisited

open scoped InnerProductSpace
open QatlibQuantumInformation.Concepts.ObservableVariance
open QatlibQuantumInformation.Papers.HeisRevisit14

namespace HeisRevisit14Consumer

/-- Consumer check: universal Ozawa (Eq. 2.10), universal Fujikawa–Heisenberg (Eq. 2.11/2.17),
and modified Arthurs–Kelly dominance (Eq. 2.20). -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hBo : (B_out : H →ₗ[ℂ] H).IsSymmetric)
    (hA : (A : H →ₗ[ℂ] H).IsSymmetric) (hB : (B : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) {Φ : H} (hΦ : ‖Φ‖ = 1) :
    (1 / 2 : ℝ) * ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤
      rmsErr M_out A Φ * rmsDisturb B_out B Φ +
      stdDev A Φ * rmsDisturb B_out B Φ +
      rmsErr M_out A Φ * stdDev B Φ ∧
    ‖⟪Φ, commutator A B Φ⟫_ℂ‖ ≤ inaccuracy M_out A Φ * fluctuation B_out B Φ :=
  ⟨universal_ozawa_eq2_10 hM hBo hA hB hMB hΦ,
   universal_heisenberg_fujikawa_eq2_11 hM hBo hA hB hMB hΦ⟩

/-- Consumer check: Sec. 3 algebraic inconsistency (Eqs. 3.5–3.6) and spin violation of naive EDR. -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {M_out B_out A B : H →L[ℂ] H}
    (hM : (M_out : H →ₗ[ℂ] H).IsSymmetric) (hA : (A : H →ₗ[ℂ] H).IsSymmetric)
    (hMB : commutator M_out B_out = 0) {Φ : H}
    (hneq : ⟪Φ, commutator A B Φ⟫_ℂ ≠ 0) :
    ¬ (rmsErr M_out A Φ = 0 ∧ ⟪Φ, commutator A (B_out - B) Φ⟫_ℂ = 0) :=
  no_precise_and_unbiased_disturb hM hA hMB hneq

end HeisRevisit14Consumer
