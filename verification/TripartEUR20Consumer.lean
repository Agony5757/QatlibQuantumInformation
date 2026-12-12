module

public import QatlibQuantumInformation.Papers.TripartEUR20.TripartiteQMAEUR

@[expose] public section

open QatlibQuantumInformation.Papers.TripartEUR20

section ConsumerCheck

example {dA dB dC dX dZ : Type}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    [Fintype dX] [DecidableEq dX] [Fintype dZ] [DecidableEq dZ]
    (ρ : MState (dA × dB × dC)) (ρXB : MState (dX × dB)) (ρZC : MState (dZ × dC)) {qMU : ℝ}
    (hEq4 : qMU + Sᵥₙ (margA ρ) ≤ Sᵥₙ ρXB.traceRight + Sᵥₙ ρZC.traceRight)
    (hEq6 : qMU ≤ qConditionalEnt ρXB + qConditionalEnt ρZC) :
    qMU + max 0 ((qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 +
      deltaTerm ρ ρXB ρZC) ≤ qConditionalEnt ρXB + qConditionalEnt ρZC :=
  corrected_theorem1_tripartite_qma_eur ρ ρXB ρZC hEq4 hEq6

example :
    let ρ := counterexampleState
    let ρXB := counterexampleRhoXB
    let ρZC := counterexampleRhoZC
    let qMU := Real.log 2
    qConditionalEnt ρXB + qConditionalEnt ρZC <
      qMU + (qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 +
        max 0 (deltaTerm ρ ρXB ρZC) :=
  erratum_printed_theorem1_qsk_and_ssa_counterexample.2.2.2.1

end ConsumerCheck
