module

public import QatlibQuantumInformation.Papers.MaligrandaUR25.MaligrandaUR

open scoped InnerProductSpace
open QatlibQuantumInformation.Concepts.ObservableVariance
open QatlibQuantumInformation.Papers.MaligrandaUR25

namespace MaligrandaUR25Consumer

/-- Consumer check: Maligranda inequality (Eq. 5) and covariance/commutator relations (14), (21). -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {A B : H →L[ℂ] H}
    (hAsym : (A : H →ₗ[ℂ] H).IsSymmetric) (hBsym : (B : H →ₗ[ℂ] H).IsSymmetric)
    {ψ : H} (hψ : ‖ψ‖ = 1) (hA : stdDev A ψ ≠ 0) (hB : stdDev B ψ ≠ 0) :
    max (L1 A B ψ 1) (L1 A B ψ (-1)) ≤ variance A ψ + variance B ψ ∧
    variance A ψ + variance B ψ ≤ min (U1 A B ψ 1) (U1 A B ψ (-1)) ∧
    L3 A B ψ 1 ≤ variance A ψ + variance B ψ ∧
    variance A ψ + variance B ψ ≤ U3 A B ψ 1 :=
  let h1 := combined_bounds_eq25
    (cov_bounds_eq14 A B ψ (by norm_num) hA hB)
    (cov_bounds_eq14 A B ψ (by norm_num) hA hB)
  let h3 := comm_bounds_eq21 hAsym hBsym hψ (by norm_num) hA hB
  ⟨h1.1, h1.2, h3.1, h3.2⟩

/-- Consumer check: orthogonal-state relations (18), (23) and multi-observable Kato relation (35). -/
example {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (ψ ψPerp : H) (horth : ⟪ψPerp, ψ⟫_ℂ = 0) (hu : ‖ψPerp‖ ≤ 1)
    (hA : stdDev A ψ ≠ 0) (hB : stdDev B ψ ≠ 0) :
    L2 A B ψ ψPerp 1 ≤ variance A ψ + variance B ψ ∧
    variance A ψ + variance B ψ ≤ U4 A B ψ ψPerp 1 :=
  ⟨(cov_orth_bounds_eq18 A B ψ ψPerp (by norm_num) horth hu hA hB).1,
   (comm_orth_bounds_eq23 A B ψ ψPerp (by norm_num) horth hu hA hB).2⟩

end MaligrandaUR25Consumer
