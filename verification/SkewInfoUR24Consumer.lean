module

import QatlibQuantumInformation.Papers.SkewInfoUR24.MixedUncertaintyEqualities
import QatlibQuantumInformation.Papers.SkewInfoUR24.StateIndependentBounds

open scoped Matrix
open QatlibQuantumInformation.Papers.SkewInfoUR24

example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (A : Matrix d d ℂ) :
    wySkewInfo ρ A ≤ opVar ρ A :=
  wySkewInfo_le_opVar ρ A

example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (A : Matrix d d ℂ) :
    opVar ρ A = opVar ρ (hermPart A) + opVar ρ (imagPart A) :=
  opVar_hermitian_decomp ρ A

example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (A : Matrix d d ℂ) :
    wySkewInfo ρ A = wySkewInfo ρ (hermPart A) + wySkewInfo ρ (imagPart A) :=
  wySkewInfo_hermitian_decomp ρ A

example {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (A B : Matrix d d ℂ) :
    Real.sqrt (wySkewInfo ρ A * wySkewInfo ρ B) ≤ opStdDev ρ A * opStdDev ρ B :=
  wy_product_uncertainty_corollary ρ A B

example {d : Type} [Fintype d] [DecidableEq d] (ψ : Ket d) (A : Matrix d d ℂ) :
    wySkewInfo (MState.pure ψ) A = opVar (MState.pure ψ) A :=
  wySkewInfo_pure_eq_opVar ψ A

example (ρ : MState (Fin 2)) :
    let Sx : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1 / 2; 1 / 2, 0]
    let Sy : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I / 2; Complex.I / 2, 0]
    let Sz : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 0; 0, -1 / 2]
    opVar ρ Sx + opVar ρ Sy + opVar ρ Sz = 1 - (1 / 2 : ℝ) * ((ρ.m * ρ.m).trace).re :=
  qubit_spin_variance_sum_eq ρ

example :
    ∃ (A₁ A₂ : Matrix (Fin 4) (Fin 4) ℂ) (ρ : MState (Fin 4)),
      A₁.IsHermitian ∧ A₂.IsHermitian ∧
      (∀ v : Fin 4 → ℂ, (∃ μ₁ μ₂ : ℂ, A₁ *ᵥ v = μ₁ • v ∧ A₂ *ᵥ v = μ₂ • v) → v = 0) ∧
      wySkewInfo ρ A₁ + wySkewInfo ρ A₂ = 0 ∧
      1 - ((ρ.M.sqrt.mat.trace).re) ^ 2 / 4 = 1 / 2 :=
  appendix_d_no_common_eigenstate_counterexample
