module

public import QatlibQuantumInformation.Papers.DiscordUpper12.QuantumDiscord
public import QatlibQuantumInformation.Papers.InferredVarUR22.InferredVarianceUR

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Counterexamples in the dephasing section of *Robustness of quantum discord to sudden death*

The dephasing section of arXiv:0905.3376v3 asserts that discord vanishes only
asymptotically for every Werner parameter `α`.  At `α = 0`, however, the state is
already maximally mixed and has zero discord.  Its displayed formula also uses
`a - b = -2` at `α = 1, γ = 0`, outside the real logarithm's domain, while the
singlet has discord `log 2` in nats.  This module supplies exact Lean witnesses
for both defects using the existing `InferredVarUR22.wernerState` representation.
-/

namespace QatlibQuantumInformation.Papers.DiscordRobust09

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker ENNReal NNReal

open QatlibQuantumInformation.Papers.DiscordUpper12
open QatlibQuantumInformation.Papers.InferredVarUR22

/-- The singlet `(|01⟩ - |10⟩) / √2` used by the Werner family. -/
def singletKet : Ket (Fin 2 × Fin 2) where
  vec q := if q = (0, 1) then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else
    if q = (1, 0) then -((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
  normalized' := by
    rw [Fintype.sum_prod_type]
    simp [Fin.sum_univ_two, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

variable {d : Type} [Fintype d] [DecidableEq d]

private theorem ofClassical_m_apply (p : ProbDistribution d) (i j : d) :
    (MState.ofClassical p).m i j = if i = j then (p i : ℂ) else 0 := rfl

private theorem uniform_m_apply [Nonempty d] (i j : d) :
    (MState.uniform : MState d).m i j =
      if i = j then (1 / Fintype.card d : ℂ) else 0 := by
  rw [MState.uniform, ofClassical_m_apply]
  simp [ProbDistribution.uniform_def]

private theorem prod_m_apply (ρ σ : MState (Fin 2)) (a b c d : Fin 2) :
    (ρ ⊗ᴹ σ).m (a, b) (c, d) = ρ.m a c * σ.m b d := rfl

private theorem traceRight_m_apply (ρ : MState (Fin 2 × Fin 2)) (a c : Fin 2) :
    ρ.traceRight.m a c = ∑ b : Fin 2, ρ.m (a, b) (c, b) := rfl

private theorem traceLeft_m_apply (ρ : MState (Fin 2 × Fin 2)) (b d : Fin 2) :
    ρ.traceLeft.m b d = ∑ a : Fin 2, ρ.m (a, b) (a, d) := rfl

private theorem werner_zero_eq_uniform :
    wernerState (p := 0) (by norm_num) (by norm_num) = MState.uniform := by
  apply MState.ext_m
  ext ⟨a, b⟩ ⟨c, d⟩
  change wernerStateMat 0 (a, b) (c, d) =
    (MState.uniform : MState (Fin 2 × Fin 2)).m (a, b) (c, d)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [wernerStateMat, uniform_m_apply]

private theorem werner_one_eq_pure_singlet :
    wernerState (p := 1) (by norm_num) (by norm_num) = MState.pure singletKet := by
  apply MState.ext_m
  ext ⟨a, b⟩ ⟨c, d⟩
  change wernerStateMat 1 (a, b) (c, d) = (MState.pure singletKet).m (a, b) (c, d)
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [wernerStateMat, singletKet, MState.pure_apply, Ket.apply] <;>
      norm_num [← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

private theorem uniform_eq_marginals_prod :
    (MState.uniform : MState (Fin 2 × Fin 2)) =
      (MState.uniform : MState (Fin 2 × Fin 2)).traceRight ⊗ᴹ
        (MState.uniform : MState (Fin 2 × Fin 2)).traceLeft := by
  apply MState.ext_m
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [uniform_m_apply, prod_m_apply, traceRight_m_apply, traceLeft_m_apply] <;> norm_num

private theorem quantumDiscord_uniform_fin2 :
    quantumDiscord (MState.uniform : MState (Fin 2 × Fin 2)) = 0 := by
  have hI := (qMutualInfo_eq_zero_iff_prod
    (MState.uniform : MState (Fin 2 × Fin 2))).2.1.mpr uniform_eq_marginals_prod
  have hJ := (classicalCorr_eq_zero_iff_prod
    (MState.uniform : MState (Fin 2 × Fin 2))).mpr uniform_eq_marginals_prod
  unfold quantumDiscord
  rw [hI, hJ, sub_self]

private theorem traceRight_pure_singlet :
    (MState.pure singletKet).traceRight = MState.uniform := by
  apply MState.ext_m
  ext a c
  fin_cases a <;> fin_cases c <;>
    simp [traceRight_m_apply, singletKet, MState.pure_apply, Ket.apply, uniform_m_apply] <;>
      norm_num [← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The `α = 0` Werner state has zero discord from the outset, contradicting the assertion
that discord is nonzero except in the asymptotic limit for every `α`. -/
theorem erratum_dephasing_alpha_zero_discord :
    quantumDiscord (wernerState (p := 0) (by norm_num) (by norm_num)) = 0 := by
  rw [werner_zero_eq_uniform, quantumDiscord_uniform_fin2]

/-- The singlet has discord `log 2` in nats, while the source formula's real-log argument
`a - b` is negative at `α = 1, γ = 0`. -/
theorem erratum_dephasing_formula_singlet :
    (1 - 1 : ℝ) - 2 * 1 * (1 - 0) < 0 ∧
      quantumDiscord (wernerState (p := 1) (by norm_num) (by norm_num)) = Real.log 2 := by
  refine ⟨by norm_num, ?_⟩
  rw [werner_one_eq_pure_singlet, (quantumDiscord_pure singletKet).2.1,
    traceRight_pure_singlet]
  simp [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform]

end

end QatlibQuantumInformation.Papers.DiscordRobust09
