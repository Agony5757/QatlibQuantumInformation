module

import QatlibQuantumInformation.Papers.StatePolyUR24.StatePolynomialUR

set_option autoImplicit false

open QatlibQuantumInformation.Papers.StatePolyUR24
open scoped ComplexOrder

section ConsumerChecks

variable {n k : ℕ} {G : CommSignGraph n} {d : Type}
variable [Fintype d] [DecidableEq d]

/-- Consumer check: Eq. (4) variance-sum identity & Eq. (5) Lovász theta bound. -/
example (R : HermUnitaryRealization G d) (ρ : MState d) :
    ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 ≤ lovaszTheta G ∧
      (n : ℝ) - lovaszTheta G ≤ ∑ i : Fin n, opVar ρ (R.A i) :=
  sq_sum_le_lovaszTheta_eq5 R ρ

/-- Consumer check: Eq. (17) monotonic Lovász-type SDP hierarchy `β ≤ ϑ_{k+2} ≤ ϑ_{k+1} ≤ ⋯ ≤ ϑ_1 = ϑ`. -/
example (R : HermUnitaryRealization G d) (ρ : MState d) :
    ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 ≤ lovaszThetaLevel G (k + 1) ∧
      lovaszThetaLevel G (k + 1) ≤ lovaszThetaLevel G k ∧
      lovaszThetaLevel G 0 = lovaszTheta G :=
  ⟨sq_sum_le_lovaszThetaLevel R ρ, lovaszThetaLevel_antitone G k, lovaszThetaLevel_zero_eq_lovaszTheta G⟩

/-- Consumer check: Eq. (22) complex-to-real PSD embedding equivalence. -/
example {α : Type*} [Fintype α] [DecidableEq α] (M : Matrix α α ℂ) :
    M.PosSemidef ↔ (realBlockMat M).PosSemidef :=
  complex_psd_iff_realBlock_psd M

/-- Consumer check: Eq. (23) odd-cycle inequality & Tables I–II pentagon strict separation. -/
example :
    (∀ {d' : Type} [Fintype d'] [DecidableEq d']
      (R : HermUnitaryRealization pentagonGraph d') (ρ : MState d'),
        ∑ i : Fin 5, (expVal ρ (R.A i)) ^ 2 ≤ 2) ∧
      (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 ≤ lovaszTheta pentagonGraph :=
  pentagon_strict_separation_table1_2

end ConsumerChecks
