module

public import QatlibQuantumInformation.Papers.InferredVarUR22.InferredVarianceUR

@[expose] public section

open QatlibQuantumInformation.Papers.InferredVarUR22

section ConsumerCheck

example (ρ : MState (Fin 2 × Fin 2)) (n m : Fin 3 → ℝ)
    (hBn : localVarB ρ n ≠ 0) (hBm : localVarB ρ m ≠ 0) :
    inferredVar ρ n + inferredVar ρ m =
      localVarA ρ n + localVarA ρ m -
        ((connCorr ρ n n) ^ 2 / localVarB ρ n + (connCorr ρ m m) ^ 2 / localVarB ρ m) :=
  theorem_sum_inferred_var_eq ρ n m hBn hBm

example (ρ : MState (Fin 2 × Fin 2)) {n m : Fin 3 → ℝ}
    (hn : IsUnitVec3 n) (hm : IsUnitVec3 m)
    (hBn : 0 < localVarB ρ n) (hBm : 0 < localVarB ρ m) :
    localVarA ρ n + localVarA ρ m - gWitness ρ * (1 / localVarB ρ n + 1 / localVarB ρ m) ≤
      inferredVar ρ n + inferredVar ρ m :=
  proposition2_sum_gWitness_bound ρ hn hm hBn hBm

example (ρ : MState (Fin 2 × Fin 2)) {n m : Fin 3 → ℝ}
    (hn : IsUnitVec3 n) (hm : IsUnitVec3 m)
    (hBn : 0 < localVarB ρ n) (hBm : 0 < localVarB ρ m) :
    localVarA ρ n * localVarA ρ m -
        gWitness ρ * (localVarA ρ n / localVarB ρ m + localVarA ρ m / localVarB ρ n) ≤
      inferredVar ρ n * inferredVar ρ m :=
  proposition4_prod_gWitness_bound ρ hn hm hBn hBm

example (θ : ℝ) :
    localVarA (schmidtState θ) dirX = 1 ∧
      localVarA (schmidtState θ) dirY = 1 ∧
      localVarB (schmidtState θ) dirX = 1 ∧
      localVarB (schmidtState θ) dirY = 1 ∧
      inferredVar (schmidtState θ) dirX + inferredVar (schmidtState θ) dirY =
        2 - 2 * (Real.sin (2 * θ)) ^ 2 :=
  example_pure_schmidt_state θ

example {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    inferredVar (wernerState hp0 hp1) dirX + inferredVar (wernerState hp0 hp1) dirY = 2 - 2 * p ^ 2 ∧
      gWitness (wernerState hp0 hp1) = 3 * p ^ 2 :=
  example_werner_state hp0 hp1

example :
    inferredVar asymDiagState dirX * inferredVar asymDiagState dirZ <
      localVarA asymDiagState dirX * localVarA asymDiagState dirZ -
        gWitness asymDiagState *
          (localVarA asymDiagState dirX / localVarB asymDiagState dirX +
            localVarA asymDiagState dirZ / localVarB asymDiagState dirZ) :=
  printed_prop4_counterexample

end ConsumerCheck
