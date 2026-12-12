module

public import QatlibQuantumInformation.Papers.AntiCommEUR08.AntiCommutingEUR

@[expose] public section

open QatlibQuantumInformation.Papers.AntiCommEUR08

section AntiCommEUR08Consumer

/-- Ordinary consumer verifying Wehner–Winter (2008) on the explicit Jordan–Wigner
Clifford family for `n` qubits (`2n + 1` pairwise anti-commuting binary observables). -/
theorem consumer_jordan_wigner_collision_and_shannon (n : ℕ) (ρ : MState (QubitSpace n)) :
    let Γ := jordanWignerFamily n
    (∑ j : Fin (2 * n + 1), bias Γ ρ j ^ 2 ≤ 1) ∧
    (1 - Real.logb 2 (1 + 1 / ((2 * n + 1 : ℕ) : ℝ)) ≤
      (1 / ((2 * n + 1 : ℕ) : ℝ)) * ∑ j : Fin (2 * n + 1), collisionEntropy Γ ρ j) ∧
    (1 - 1 / ((2 * n + 1 : ℕ) : ℝ) ≤
      (1 / ((2 * n + 1 : ℕ) : ℝ)) * ∑ j : Fin (2 * n + 1), shannonEntropy Γ ρ j) ∧
    (1 - Real.logb 2 (1 + 1 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ)) ≤
      (1 / ((2 * n + 1 : ℕ) : ℝ)) * ∑ j : Fin (2 * n + 1), minEntropy Γ ρ j) := by
  intro Γ
  have hpos : 0 < 2 * n + 1 := by omega
  exact ⟨sum_sq_bias_le_one Γ ρ,
    theorem3_collision_entropy_ur Γ hpos ρ,
    theorem4_shannon_entropy_ur Γ hpos ρ,
    min_entropy_ur Γ hpos ρ⟩

/-- Ordinary consumer verifying tightness of Theorems 3 and 4 and the min-entropy bound
on `n ≥ 1` qubits (`K = 2n + 1 ≥ 3`). -/
theorem consumer_jordan_wigner_tightness (n : ℕ) (hn : 1 ≤ n) :
    let Γ := jordanWignerFamily n
    (∃ ρ : MState (QubitSpace n),
      (1 / ((2 * n + 1 : ℕ) : ℝ)) * ∑ j : Fin (2 * n + 1), collisionEntropy Γ ρ j =
        1 - Real.logb 2 (1 + 1 / ((2 * n + 1 : ℕ) : ℝ))) ∧
    (∃ ρ : MState (QubitSpace n),
      (1 / ((2 * n + 1 : ℕ) : ℝ)) * ∑ j : Fin (2 * n + 1), shannonEntropy Γ ρ j =
        1 - 1 / ((2 * n + 1 : ℕ) : ℝ)) ∧
    (∃ ρ : MState (QubitSpace n),
      (1 / ((2 * n + 1 : ℕ) : ℝ)) * ∑ j : Fin (2 * n + 1), minEntropy Γ ρ j =
        1 - Real.logb 2 (1 + 1 / Real.sqrt ((2 * n + 1 : ℕ) : ℝ))) := by
  intro Γ
  have hge2 : 2 ≤ 2 * n + 1 := by omega
  exact ⟨theorem3_collision_entropy_tight Γ hge2,
    theorem4_shannon_entropy_tight Γ hge2,
    min_entropy_tight Γ hge2⟩

/-- Ordinary consumer verifying Theorem 3 large-`K` asymptotics and Lemma 1 projection map. -/
theorem consumer_asymptotics_and_projection :
    Filter.Tendsto
      (fun K : ℕ => (K : ℝ) * (1 - (1 - Real.logb 2 (1 + 1 / (K : ℝ)))))
      Filter.atTop (nhds (1 / Real.log 2)) ∧
    (∀ (ρ : MState (QubitSpace 1)) (j : Fin 3),
      bias (jordanWignerFamily 1) (projectState (jordanWignerFamily 1) (by omega) ρ) j =
        bias (jordanWignerFamily 1) ρ j) :=
  ⟨theorem3_collision_entropy_asymptotic_tendsto,
   fun ρ j => bias_projectState (jordanWignerFamily 1) (by omega) ρ j⟩

end AntiCommEUR08Consumer

end
