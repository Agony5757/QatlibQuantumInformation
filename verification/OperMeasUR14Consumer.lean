module

import QatlibQuantumInformation.Papers.OperMeasUR14.OperationalMeasUR

set_option autoImplicit false

open QatlibQuantumInformation.Papers.OperMeasUR14

section ConsumerChecks

variable {d : Type} [Fintype d] [DecidableEq d] [Nonempty d]

/-- Consumer check: MUB values `c₁(X, Z) = (1/√2)(1 - 1/|d|)` and `c₂(X; Z) = 1`. -/
example (ϕ ϑ : OrthoBasis d)
    (hmub : ∀ x z : d, overlapSq ϕ ϑ x z = 1 / (Fintype.card d : ℝ)) :
    c1Compat ϕ ϑ = (1 / Real.sqrt 2) * (1 - 1 / (Fintype.card d : ℝ)) ∧
      c1CompatHarm ϕ ϑ = c1Compat ϕ ϑ ∧
      c2Compat ϕ ϑ = 1 :=
  mub_compat_values ϕ ϑ hmub

/-- Consumer check: Corrected unconditional harmonic-mean Choi lower bound. -/
example (ϕ ϑ : OrthoBasis d) (Λ : POVM d d) :
    ∃ x₀ : d,
      Real.sqrt 2 * rCompatHarm ϕ ϑ ≤
        1 - ∑ z : d, overlapSq ϕ ϑ x₀ z * (basisProj ϑ z * (Λ.mats x₀).mat).trace.re :=
  joint_meas_harmonic_lower_bound ϕ ϑ Λ

/-- Consumer check: Qutrit counterexample to Renes–Scholz Eqs. (34)–(36). -/
example :
    ∃ (ϕ ϑ : OrthoBasis (Fin 3)) (Λ : POVM (Fin 3) (Fin 3)),
      (∀ x : Fin 3,
        1 - ∑ z : Fin 3, overlapSq ϕ ϑ x z * (basisProj ϑ z * (Λ.mats x).mat).trace.re ≤ 5 / 9) ∧
      (2 / 3 : ℝ) = 1 - Finset.univ.inf' Finset.univ_nonempty (rowMaxOverlap ϕ ϑ) :=
  erratum_eq34_36_counterexample

/-- Consumer check: Concrete pinching vs. uniform total-variation bound (Eqs. (52)–(54)). -/
example (ϕ ϑ : OrthoBasis d) (ρ : MState d) :
    let q : d → ℝ := fun z => (basisProj ϑ z * ρ.m).trace.re
    let p : d → ℝ := fun x => ∑ z : d, overlapSq ϕ ϑ x z * q z
    (1 / 2 : ℝ) * ∑ x : d, |p x - 1 / (Fintype.card d : ℝ)| ≤ 1 - c2Compat ϕ ϑ :=
  pinch_vs_uniform_tv_bound_eq52_54 ϕ ϑ ρ

/-- Consumer check: Theorem 2 error–disturbance tradeoff (Eq. (10)). -/
example (ϕ ϑ : OrthoBasis d) {Ch : Type*} (M : ChannelDistModel Ch)
    (AX_QZ P_QX_QZ C_PF : Ch) (εX ηZ δ_QXQZ_F : ℝ)
    (hThm4 : M.δ AX_QZ P_QX_QZ ≤ Real.sqrt (2 * εX))
    (hMono : M.δ P_QX_QZ C_PF ≤ δ_QXQZ_F)
    (hDual : δ_QXQZ_F ≤ 1 - c2Compat ϕ ϑ)
    (hDist : 1 - M.δ AX_QZ C_PF ≤ ηZ) :
    Real.sqrt 2 * Real.sqrt εX + ηZ ≥ c2Compat ϕ ϑ :=
  theorem2_error_disturbance_eq10 ϕ ϑ M AX_QZ P_QX_QZ C_PF εX ηZ δ_QXQZ_F
    hThm4 hMono hDual hDist

end ConsumerChecks
