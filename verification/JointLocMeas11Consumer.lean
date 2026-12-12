module

import QatlibQuantumInformation.Concepts.POVM.JointMeasurability
import QatlibQuantumInformation.Papers.JointLocMeas11.WidthBridge
import QatlibQuantumInformation.Papers.JointLocMeas11.DistanceBounds

open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Papers.JointLocMeas11

example {ΩA ΩB d : Type} [Fintype ΩA] [Fintype ΩB] [Fintype d] [DecidableEq d] [Nonempty d]
    (mA : FiniteMetric ΩA) (mB : FiniteMetric ΩB)
    (A : POVM ΩA d) (B : POVM ΩB d) (hA : IsPVM A) (hB : IsPVM B)
    (M : POVM (ΩA × ΩB) d) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    ∃ ρ : MState d,
      overallWidth mA (A.measure ρ) (ε₁ + ε₂) ≤ errorBarWidth mA (marginalFst M) A ε₁ ∧
      overallWidth mB (B.measure ρ) (ε₁ + ε₂) ≤ errorBarWidth mB (marginalSnd M) B ε₂ :=
  theorem1_width_bridge mA mB A B hA hB M hε₁ hε₂

example {ΩA ΩB d : Type} [Fintype ΩA] [Fintype ΩB] [Fintype d] [DecidableEq d] [Nonempty d]
    (mA : FiniteMetric ΩA) (mB : FiniteMetric ΩB)
    (A : POVM ΩA d) (B : POVM ΩB d) (hA : IsPVM A) (hB : IsPVM B)
    (M : POVM (ΩA × ΩB) d) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ ρ : MState d,
      (ε₁ / 2) * overallWidth mA (A.measure ρ) (ε₁ + ε₂) ≤ wernerDist mA (marginalFst M) A ∧
      (ε₂ / 2) * overallWidth mB (B.measure ρ) (ε₁ + ε₂) ≤ wernerDist mB (marginalSnd M) B :=
  theorem3_werner_joint_measurability mA mB A B hA hB M hε₁ hε₂

example {ΩA ΩB d : Type} [Fintype ΩA] [Fintype ΩB] [Fintype d] [DecidableEq d]
    [Nonempty d] [Nonempty ΩA] [Nonempty ΩB]
    (A : POVM ΩA d) (B : POVM ΩB d) (hA : IsPVM A) (hB : IsPVM B)
    (M : POVM (ΩA × ΩB) d) :
    ∃ ρ : MState d,
      minLocErr (A.measure ρ) + minLocErr (B.measure ρ) ≤
        linfDist (marginalFst M) A + linfDist (marginalSnd M) B :=
  theorem4_linf_joint_measurability A B hA hB M

example :
    IsPVM c3PVM_A ∧ IsPVM c3PVM_B ∧
      (∃ ρ : MState (Fin 3), (c3PVM_A.measure ρ 0 : ℝ) = 1 ∧ (c3PVM_B.measure ρ 0 : ℝ) = 1) ∧
      ¬ JointlyMeasurablePair c3PVM_A c3PVM_B :=
  sec5_c3_jointly_localizable_not_jointly_measurable
