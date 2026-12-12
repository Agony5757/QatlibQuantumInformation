module

public import QatlibQuantumInformation.Papers.CoherentTUR25.CoherentIncoherentTUR

@[expose] public section

open QatlibQuantumInformation.Papers.CoherentTUR25
open scoped Matrix

section ConsumerCheck

example {d : Type} [Fintype d] [DecidableEq d] {H Lm : Matrix d d ℂ} {ω : ℝ}
    (hcomm : Lm * H - H * Lm = (ω : ℂ) • Lm) (t : ℝ) :
    Lm * unitaryProp H t = Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • (unitaryProp H t * Lm) :=
  eq7_jump_unitary_comm hcomm t

example {d : Type} [Fintype d] [DecidableEq d] {N : ℕ} {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ₀ : Matrix d d ℂ) (jumps : List (Fin N × ℝ)) (dtLast : ℝ) :
    (cohTrajOp H L jumps dtLast * ρ₀ * (cohTrajOp H L jumps dtLast)ᴴ).trace =
      (incTrajOp L jumps dtLast * ρ₀ * (incTrajOp L jumps dtLast)ᴴ).trace :=
  (cic_trajectory_probability_and_moments.{0} hH hcond ρ₀).1 jumps dtLast

example {R S_ep y : ℝ} (hR : 0 < R) (hy : 0 < y)
    (hS : S_ep / 2 = y * Real.tanh y) (hEq24 : 1 / (Real.sinh y) ^ 2 ≤ R) :
    (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) ≤ S_ep :=
  eq27_entropy_production_lower_bound hR hy hS hEq24

end ConsumerCheck
