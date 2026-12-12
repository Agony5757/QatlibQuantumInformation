module

public import QatlibQuantumInformation.Papers.ParamMultiUR23.ParameterizedSumUR

@[expose] public section

open QatlibQuantumInformation.Papers.ParamMultiUR23

section ConsumerCheck

variable {d : Type} [Fintype d] [DecidableEq d]

example {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) (α : ℝ) :
    lb1 ρ A α ≤ ∑ i : Fin N, mixVar ρ (A i) :=
  theorem1_param_sum_ur hN ρ A hA α

example {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) (α : ℝ) (π : Equiv.Perm (Fin N)) :
    lb1 ρ (fun i => A (π i)) α ≤ ∑ i : Fin N, mixVar ρ (A i) :=
  theorem1_perm_sum_ur hN ρ A hA α π

example {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) (α : ℝ) :
    lb1 ρ A α = 0 ↔ ∀ i : Fin N, mixVar ρ (A i) = 0 :=
  theorem1_lb1_eq_zero_iff hN ρ A hA α

example {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    max (lb2X ρ A α β) (max (lb2Y ρ A α β) (lb2Z ρ A α β)) ≤ ∑ i : Fin N, mixVar ρ (A i) :=
  theorem2_param_sum_ur hN ρ A hA hα hαβ

example {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) :
    max (lb2X ρ A 2 1) (max (lb2Y ρ A 1 2) (lb2Z ρ A 1 2)) ≤ ∑ i : Fin N, mixVar ρ (A i) :=
  theorem2_eq26_28_special hN ρ A hA

end ConsumerCheck
