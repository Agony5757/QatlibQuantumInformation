module

public import QatlibQuantumInformation.Papers.ControlRevUR25.ControlReverseUR

@[expose] public section

open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Papers.RevMultiUR23
open QatlibQuantumInformation.Papers.ControlRevUR25

namespace ControlRevUR25Consumer

theorem consumer_total_variance_and_eq11 {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC] [Nonempty dA]
    (ρ : MState (dA × dC)) (A B : HermitianMat dA ℂ) (OA OB : POVM Λ dC) :
    variance ρ.traceRight A = avgCondVar ρ OA A + varOfCondExp ρ OA A ∧
    avgCondVar ρ OA A + avgCondVar ρ OB B ≤
      Real.sqrt (purity ρ.traceRight) *
        Real.sqrt ((quadOp ρ.traceRight A B 1 * quadOp ρ.traceRight A B 1).trace.re) +
        1 * imagCommExp ρ.traceRight A B -
        (varOfCondExp ρ OA A + varOfCondExp ρ OB B) :=
  ⟨eq17_law_of_total_variance ρ OA A,
   (eq11_with_revMultiUR23_pair ρ A B OA OB (s := 1) (by norm_num)).1⟩

theorem consumer_bell_control_witness :
    let ρ : MState (Fin 2 × Fin 2) :=
      QatlibQuantumInformation.Papers.IncompatGMS26.maxEntangledState (Fin 2)
    variance ρ.traceRight QatlibQuantumInformation.Papers.MargSurgJM20.pauliX +
      variance ρ.traceRight QatlibQuantumInformation.Papers.MargSurgJM20.pauliZ = 2 ∧
    avgCondVar ρ pauliXPOVM QatlibQuantumInformation.Papers.MargSurgJM20.pauliX +
      avgCondVar ρ pauliZPOVM QatlibQuantumInformation.Papers.MargSurgJM20.pauliZ = 0 :=
  ⟨bell_state_control_breaks_reverse_bound.1, bell_state_control_breaks_reverse_bound.2.2.2⟩

end ControlRevUR25Consumer
