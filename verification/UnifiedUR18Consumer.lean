module

import QatlibQuantumInformation.Papers.UnifiedUR18.UnifiedUncertainty

open Matrix QatlibQuantumInformation.Papers.UnifiedUR18
open scoped ComplexOrder

/-- Ordinary consumer verifying the main exported theorems of Zheng et al. (2018). -/
example {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : Matrix d d ℂ) (hB : 0 < secondMoment ρ B) :
    ‖expVal ρ (genComm A B)‖ ^ 2 / 4 + ‖expVal ρ (genAntiComm A B)‖ ^ 2 / 4 ≤
      secondMoment ρ A * secondMoment ρ B := by
  have heq := unified_uncertainty_equality_eq4 ρ A B hB
  linarith [heq.1, heq.2]

example {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : Matrix d d ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B) :
    ‖expVal ρ (A * B - B * A)‖ ^ 2 / 4 +
      ‖expVal ρ (centeredOp ρ A * centeredOp ρ B + centeredOp ρ B * centeredOp ρ A)‖ ^ 2 / 4 ≤
      opVar ρ A * opVar ρ B :=
  schrodinger_from_unified_eq1 ρ A B hA hB

example {d : Type} [Fintype d] [DecidableEq d] {N r : ℕ}
    (ρ : MState d) (As : Fin N → Matrix d d ℂ) (Os : Fin r → Matrix d d ℂ)
    (horth : IsRhoOrthogonal ρ Os)
    (hspan : ∀ m : Fin N, ∃ c : Fin r → ℂ,
      secondMoment ρ (As m - ∑ k : Fin r, c k • Os k) = 0) :
    (gramMat ρ As).PosSemidef ∧
    (gramMat ρ As - ∑ k : Fin r, infoMat ρ As (Os k)).PosSemidef ∧
    gramMat ρ As = ∑ k : Fin r, infoMat ρ As (Os k) :=
  ⟨gramMat_posSemidef_eq5 ρ As,
   bessel_gramMat_sub_sum_posSemidef ρ As Os horth,
   gramMat_eq_sum_infoMat_eq9 ρ As Os horth hspan⟩
