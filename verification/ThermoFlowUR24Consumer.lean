module

public import QatlibQuantumInformation.Papers.ThermoFlowUR24.EnergyFlowUR

@[expose] public section

open QatlibQuantumInformation.Papers.ThermoFlowUR24

section ConsumerCheck

example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) {U W Q : Matrix d d ℂ}
    (hU : U.IsHermitian) (hW : W.IsHermitian) (hQ : Q.IsHermitian) :
    (1 / 4 : ℝ) * ‖mCommExpect ρ Q W‖ ^ 2 + (mCov ρ Q W) ^ 2 ≤ mVar ρ Q * mVar ρ W :=
  (section4_energy_flow_uncertainty_relations ρ hU hW hQ).1

example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) {U W Q : Matrix d d ℂ}
    (hU : U.IsHermitian) (hW : W.IsHermitian) (hQ : Q.IsHermitian) :
    (1 / 4 : ℝ) * ‖mCommExpect ρ U (W + Q)‖ ^ 2 + (mCov ρ U (W + Q)) ^ 2 ≤
      mVar ρ U * ((mStdDev ρ Q + mStdDev ρ W) ^ 2 - 2 * tMinus ρ Q W) :=
  (section4_energy_flow_uncertainty_relations ρ hU hW hQ).2.2.1

example (hbar : ℝ) {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d)
    {H₀ V_S : Matrix d d ℂ} (hH₀ : H₀.IsHermitian) (hVS : V_S.IsHermitian) :
    let PB := closedBatteryPowerOp hbar H₀ V_S
    (1 / 4 : ℝ) * ‖mCommExpect ρ H₀ PB‖ ^ 2 + (mCov ρ H₀ PB) ^ 2 ≤ mVar ρ H₀ * mVar ρ PB :=
  (closed_battery_energy_power_ur hbar ρ hH₀ hVS).2.2

example {k : ℕ} (hbar : ℝ) {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d)
    {H₀ V_S : Matrix d d ℂ} (hH₀ : H₀.IsHermitian) (hVS : V_S.IsHermitian)
    (γ : Fin k → ℝ) (L : Fin k → Matrix d d ℂ) :
    let PB := openBatteryPowerOpLindblad hbar H₀ V_S γ L
    (1 / 4 : ℝ) * ‖mCommExpect ρ H₀ PB‖ ^ 2 + (mCov ρ H₀ PB) ^ 2 ≤ mVar ρ H₀ * mVar ρ PB :=
  (open_lindblad_battery_eq41_and_ur hbar ρ hH₀ hVS γ L).2.2

end ConsumerCheck
