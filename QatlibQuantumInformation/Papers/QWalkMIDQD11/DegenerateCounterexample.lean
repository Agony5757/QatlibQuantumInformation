module

public import QatlibQuantumInformation.Papers.QWalkMIDQD11.MeasurementDisturbance

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Degenerate-marginal counterexample to Theorem 1

The statement of Theorem 1 in arXiv:1012.5040v3 does not require the two local
spectral bases to be Schmidt aligned.  On the Bell state, both marginals are
maximally mixed, so the computational basis and the Hadamard basis are both
legitimate spectral bases.  Using different bases on the two sides dephases the
Bell state to the maximally mixed state.  The resulting MID is `2 * log 2`, while
quantum discord and entanglement entropy are `log 2` (in nats).
-/

namespace QatlibQuantumInformation.Papers.QWalkMIDQD11

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker ENNReal NNReal

open QatlibQuantumInformation.Papers.DiscordUpper12

variable {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- Entrywise formula for a classical mixed state. -/
private theorem ofClassical_m_apply (p : ProbDistribution dA) (i j : dA) :
    (MState.ofClassical p).m i j = if i = j then (p i : ℂ) else 0 := rfl

/-- Entrywise formula for the maximally mixed state. -/
private theorem uniform_m_apply [Nonempty dA] (i j : dA) :
    (MState.uniform : MState dA).m i j =
      if i = j then (1 / Fintype.card dA : ℂ) else 0 := by
  rw [MState.uniform, ofClassical_m_apply]
  simp [ProbDistribution.uniform_def]

/-- Entrywise formula for swapping the two tensor factors. -/
private theorem swap_m_apply (ρ : MState (dA × dB)) (b : dB) (a : dA) (d : dB) (c : dA) :
    ρ.SWAP.m (b, a) (d, c) = ρ.m (a, b) (c, d) := rfl

/-- Entrywise formula for a product state. -/
private theorem prod_m_apply (ρ : MState dA) (σ : MState dB) (a : dA) (b : dB) (c : dA) (d : dB) :
    (ρ ⊗ᴹ σ).m (a, b) (c, d) = ρ.m a c * σ.m b d := rfl

/-- Entrywise formula for tracing out the right factor. -/
private theorem traceRight_m_apply (ρ : MState (dA × dB)) (a c : dA) :
    ρ.traceRight.m a c = ∑ b : dB, ρ.m (a, b) (c, b) := rfl

/-- Entrywise formula for tracing out the left factor. -/
private theorem traceLeft_m_apply (ρ : MState (dA × dB)) (b d : dB) :
    ρ.traceLeft.m b d = ∑ a : dA, ρ.m (a, b) (a, d) := rfl

/-- The classical distribution supported equally on `00` and `11`. -/
def bellClassicalDistribution : ProbDistribution (Fin 2 × Fin 2) :=
  ProbDistribution.mk'
    (f := fun p => if p.1 = p.2 then (1 / 2 : ℝ) else 0)
    (h₁ := fun p => by split_ifs <;> norm_num)
    (hN := by
      rw [Fintype.sum_prod_type]
      norm_num [Fin.sum_univ_two])

/-- The equal classical mixture of `|00⟩` and `|11⟩`. -/
def bellClassical : MState (Fin 2 × Fin 2) :=
  MState.ofClassical bellClassicalDistribution

/-- The Bell state is invariant under swapping its two subsystems. -/
private theorem pure_mes_SWAP (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] :
    (MState.pure (Ket.MES d)).SWAP = MState.pure (Ket.MES d) := by
  apply MState.ext_m
  ext ⟨i, j⟩ ⟨k, l⟩
  simp [MState.SWAP, MState.pure_apply, Ket.MES, Ket.apply, Ket.relabel, eq_comm]

/-- Both marginals of the Bell state are maximally mixed. -/
private theorem traceLeft_pure_mes (d : Type) [Fintype d] [DecidableEq d] [Nonempty d] :
    (MState.pure (Ket.MES d)).traceLeft = MState.uniform := by
  rw [← MState.traceRight_SWAP, pure_mes_SWAP, traceRight_pure_MES]

/-- The equal `00`/`11` mixture is swap invariant. -/
private theorem bellClassical_SWAP : bellClassical.SWAP = bellClassical := by
  apply MState.ext_m
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [swap_m_apply, bellClassical, ofClassical_m_apply, bellClassicalDistribution,
      ProbDistribution.funlike_apply, ProbDistribution.mk']

/-- Computational-basis dephasing on one side turns the Bell state into the equal classical
mixture of `00` and `11`. -/
private theorem dephaseRightBasis_mes_computational :
    dephaseRightBasis (MState.pure (Ket.MES (Fin 2))) 1 = bellClassical := by
  apply MState.ext_m
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [dephaseRightBasis_apply]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [unnormPostMat_apply, basisPOVM, basisEffect_apply, Ket.MES, bellClassical,
      ofClassical_m_apply, bellClassicalDistribution, MState.pure_apply,
      Matrix.mul_apply, Matrix.single_apply, Ket.apply,
      ProbDistribution.funlike_apply, ProbDistribution.mk', Fin.sum_univ_two] <;>
      norm_num [← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Hadamard-basis dephasing turns the equal `00`/`11` mixture into the maximally mixed state. -/
private theorem dephaseRightBasis_bellClassical_hadamard :
    dephaseRightBasis bellClassical Qubit.H = MState.uniform := by
  apply MState.ext_m
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  rw [dephaseRightBasis_apply]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [unnormPostMat_apply, basisPOVM, basisEffect_apply, Qubit.H, bellClassical,
      ofClassical_m_apply, bellClassicalDistribution, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.vecMul_eq_sum, Matrix.single_apply,
      ProbDistribution.funlike_apply, ProbDistribution.mk', uniform_m_apply,
      Fin.sum_univ_two] <;>
      norm_num [← mul_inv, ← Complex.ofReal_mul,
        Real.mul_self_sqrt (show (0 : ℝ) ≤ 2 by norm_num)] <;>
      ring_nf <;>
      norm_num [← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Computational dephasing on one side and Hadamard dephasing on the other sends the Bell
state to the maximally mixed state. -/
private theorem dephaseBasis_mes_hadamard_computational :
    dephaseBasis (MState.pure (Ket.MES (Fin 2))) Qubit.H 1 = MState.uniform := by
  unfold dephaseBasis
  rw [dephaseRightBasis_mes_computational, bellClassical_SWAP,
    dephaseRightBasis_bellClassical_hadamard]
  apply MState.ext_m
  ext ⟨a, b⟩ ⟨c, d⟩
  simp [swap_m_apply, uniform_m_apply, and_comm]

/-- The maximally mixed two-qubit state has zero mutual information. -/
private theorem qMutualInfo_uniform_fin2 : qMutualInfo (MState.uniform : MState (Fin 2 × Fin 2)) = 0 := by
  apply (qMutualInfo_eq_zero_iff_prod (MState.uniform : MState (Fin 2 × Fin 2))).2.1.mpr
  apply MState.ext_m
  ext ⟨a, b⟩ ⟨c, d⟩
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [uniform_m_apply, prod_m_apply, traceRight_m_apply, traceLeft_m_apply] <;>
      norm_num

/-- The Bell state's mutual information is `2 * log 2` in nats. -/
private theorem qMutualInfo_pure_mes_fin2 :
    qMutualInfo (MState.pure (Ket.MES (Fin 2))) = 2 * Real.log 2 := by
  unfold qMutualInfo
  rw [Sᵥₙ_of_pure_zero, traceLeft_pure_mes, traceRight_pure_MES]
  simp [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform]
  ring

/-- The mismatched-basis MID of the Bell state is `2 * log 2`, twice its entanglement entropy. -/
private theorem midWith_mes_hadamard_computational :
    midWith (MState.pure (Ket.MES (Fin 2))) Qubit.H 1 = 2 * Real.log 2 := by
  unfold midWith
  rw [dephaseBasis_mes_hadamard_computational, qMutualInfo_uniform_fin2,
    qMutualInfo_pure_mes_fin2, sub_zero]

/-- The Bell state's quantum discord is `log 2` in nats. -/
private theorem quantumDiscord_mes_fin2 :
    quantumDiscord (MState.pure (Ket.MES (Fin 2))) = Real.log 2 := by
  rw [(quantumDiscord_pure (Ket.MES (Fin 2))).2.1, traceRight_pure_MES]
  simp [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform]

/-- Counterexample to the unaligned Theorem 1: both marginals are maximally mixed, yet the
legal computational/Hadamard spectral-basis choice gives MID different from QD and from the
entanglement entropy. -/
theorem erratum_theorem1_misaligned_spectral_bases :
    (MState.pure (Ket.MES (Fin 2))).traceRight = MState.uniform ∧
      (MState.pure (Ket.MES (Fin 2))).traceLeft = MState.uniform ∧
      midWith (MState.pure (Ket.MES (Fin 2))) Qubit.H 1 = 2 * Real.log 2 ∧
      quantumDiscord (MState.pure (Ket.MES (Fin 2))) = Real.log 2 ∧
      midWith (MState.pure (Ket.MES (Fin 2))) Qubit.H 1 ≠
        quantumDiscord (MState.pure (Ket.MES (Fin 2))) := by
  refine ⟨traceRight_pure_MES _, traceLeft_pure_mes _, midWith_mes_hadamard_computational,
    quantumDiscord_mes_fin2, ?_⟩
  rw [midWith_mes_hadamard_computational, quantumDiscord_mes_fin2]
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  linarith

end

end QatlibQuantumInformation.Papers.QWalkMIDQD11
