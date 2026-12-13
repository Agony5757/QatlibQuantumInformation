module

import QatlibQuantumInformation.Papers.GenMandelTamm96.GeneralizedMandelstamTamm

set_option autoImplicit false

open QatlibQuantumInformation.Papers.GenMandelTamm96
open Matrix

section ConsumerChecks

variable {d d₁ d₂ Ω : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype d₁] [DecidableEq d₁]
variable [Fintype d₂] [DecidableEq d₂]
variable [Fintype Ω]

/-- Consumer check: Quantum Cramér–Rao bound `F(E; ρ, ρ') ≤ ds²/dX²` (Eq. (9)). -/
example (ρ : MState d) (ρ' : Matrix d d ℂ)
    (hρ'h : ρ'ᴴ = ρ') (hsupp : HasSupportOnState ρ ρ') (E : POVM Ω d) :
    classicalFisherInfo (fun ω => ((E.measure ρ) ω : ℝ))
      (fun ω => ((E.mats ω).mat * ρ').trace.re) ≤ qfiLineElement ρ ρ' :=
  quantum_cramer_rao_eq9 ρ ρ' hρ'h hsupp E

/-- Consumer check: Unitary QFI bound `ds²/dX² ≤ 4 ⟨(Δh)²⟩` (Eq. (17)) and pure-state saturation
(Eq. (26)). -/
example (ρ : MState d) (hpure : ρ.m * ρ.m = ρ.m) (h : Matrix d d ℂ) (hh : hᴴ = h) :
    qfiLineElement ρ (unitaryTangent ρ h) = 4 * genVar ρ h :=
  qfi_pure_state_eq25_26 ρ hpure h hh

/-- Consumer check: Generalized Mandelstam–Tamm uncertainty relation `⟨(δX)²⟩ ⟨(Δh)²⟩ ≥ 1 / (4 N)`
(Eqs. (18), (19), (31)). -/
example (N : ℕ) (hN : 0 < N) (ρ : MState d) (h : Matrix d d ℂ) (hh : hᴴ = h) (E : POVM Ω d)
    (Xest : (Fin N → Ω) → ℝ) (X : ℝ)
    (hsupp_povm : ∀ ω : Ω, ((E.measure ρ) ω : ℝ) = 0 →
      ((E.mats ω).mat * unitaryTangent ρ h).trace.re = 0)
    (hμ'_ne : ∑ ξ : Fin N → Ω,
      iidProbDeriv (fun ω => ((E.measure ρ) ω : ℝ))
        (fun ω => ((E.mats ω).mat * unitaryTangent ρ h).trace.re) ξ * Xest ξ ≠ 0) :
    let p : Ω → ℝ := fun ω => ((E.measure ρ) ω : ℝ)
    let p' : Ω → ℝ := fun ω => ((E.mats ω).mat * unitaryTangent ρ h).trace.re
    let μ' : ℝ := ∑ ξ : Fin N → Ω, iidProbDeriv p p' ξ * Xest ξ
    1 / (4 * (N : ℝ)) ≤
      estimatorSecondMoment (iidProb (N := N) p) Xest μ' X * genVar ρ h :=
  (generalized_mandelstam_tamm_eq18_19_31 N hN ρ h hh E Xest X hsupp_povm hμ'_ne).2

end ConsumerChecks
