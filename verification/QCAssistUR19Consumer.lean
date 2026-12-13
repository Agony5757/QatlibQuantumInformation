module

public import QatlibQuantumInformation.Papers.QCAssistUR19.QuantumControlUR

open scoped Matrix
open QatlibQuantumInformation.Papers.QCAssistUR19

namespace QCAssistUR19Consumer

/-- Consumer check: Law of total variance, conditional variance reduction (Eq. 4),
and the two-qubit counterexample to traditional conditional variance. -/
example {d : ℕ} {ι : Type*} [Fintype ι] (E : StateEnsemble d ι)
    (Q : Matrix (Fin d) (Fin d) ℂ) :
    varOf E.avgState Q = condVar E Q + varOfCondExp E Q ∧
    condVar E Q ≤ varOf E.avgState Q ∧
    condVar counterexampleEnsemble sigmaZ = 1 / 2 ∧
    condVar bellZEnsemble sigmaZ = 0 :=
  ⟨law_of_total_variance E Q,
   condVar_le_var_eq4 E Q,
   traditional_condVar_counterexample.2.2.2.1,
   bell_maximal_prediction_zero_condVar.2.1⟩

/-- Consumer check: Multi-observable quantum-control UR (Eq. 5), MERL monotonicity (Eq. 7),
and correlation witness contrapositive. -/
example {d N K : ℕ} (F : Fin K → ControlFiltration d N)
    (Q : Fin K → Matrix (Fin d) (Fin d) ℂ)
    {L_tra : ℝ} (hL : L_tra ≤ ∑ k : Fin K, filtCondVar (F k) 0 (Q k))
    (n : Fin N) :
    L_tra - ∑ k : Fin K, ∑ j : Fin N, filtStepGain (F k) j (Q k) ≤
      ∑ k : Fin K, filtCondVar (F k) (Fin.last N) (Q k) ∧
    merl F Q L_tra n.succ ≤ merl F Q L_tra n.castSucc :=
  ⟨quantum_control_ur_eq5 F Q hL,
   merl_antitone_eq7 F Q L_tra n⟩

end QCAssistUR19Consumer
