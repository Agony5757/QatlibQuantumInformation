module

import QatlibQuantumInformation.Papers.AxisymClone10.AxisymmetricIsometry
import QatlibQuantumInformation.Papers.AxisymClone10.ChoiOptimality
import QatlibQuantumInformation.Papers.AxisymClone10.CloningCircuit

open QatlibQuantumInformation.Papers.AxisymClone10
open scoped Matrix

-- Sec. II–IV: Universal cloner (5/6) and equatorial PCC ((2 + √2)/4) optimality
example (αp αm : ℝ) : avgFidelity 0 0 αp αm ≤ 5 / 6 :=
  universal_cloner_optimal_fidelity.1 αp αm

example (αp αm : ℝ) : avgFidelity 0 (-1 / 2) αp αm ≤ (2 + Real.sqrt 2) / 4 :=
  equatorial_pcc_optimal_fidelity.1 αp αm

-- Sec. V: Global CPTP optimality over all symmetric phase-independent Choi matrices
example (a₁ a₂ : ℝ) (ha₁_lo : -1 ≤ a₁) (ha₁_hi : a₁ ≤ 1)
    (ha₂_lo : (3 * a₁ ^ 2 - 1) / 2 ≤ a₂) (ha₂_hi : a₂ ≤ 1)
    (p : AxisymChoiParams) (hp : IsAxisymCPTP p) :
    ∃ αp αm : ℝ, Matrix.trace (axisymChoi p * fidelityTargetOp a₁ a₂) ≤
      Matrix.trace (extremalChoi αp αm * fidelityTargetOp a₁ a₂) := by
  obtain ⟨αp, αm, hle⟩ := choi_fidelity_le_optimal_isometry a₁ a₂ ha₁_lo ha₁_hi ha₂_lo ha₂_hi p hp
  exact ⟨αp, αm, by rwa [extremalChoi_fidelity_eq_avgFidelity]⟩

example (p : AxisymChoiParams) :
    blockBasisUᵀ * axisymChoi p * blockBasisU = blockDiagChoi p :=
  axisymChoi_block_diag p

-- Sec. VI: Six-gate circuit unitarity, U_CH decomposition, and channel equivalence
example : ch32Gate = gateA2 * cnot32Gate * gateA2 :=
  ch32_decomp_eq29

example (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    circuitTwoCloneState αp αm ψ = isometryTwoCloneState αp αm ψ ∧
      circuitReducedState1 αp αm ψ = cloneReducedState1 αp αm ψ :=
  cloningCircuit_channel_equiv αp αm ψ

-- Confirmed source errata witnesses (Eqs. (8), (15), (25), (27))
example : printedEq25Choi 0 (Real.pi / 2) ≠ (printedEq25Choi 0 (Real.pi / 2))ᵀ :=
  erratum_eq25_non_hermitian.2.2

example (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    circuitOutputState αp αm ψ = ancillaX3Gate *ᵥ cloningIsometry αp αm ψ :=
  (erratum_eq27_ancilla_bitflip αp αm ψ).1
