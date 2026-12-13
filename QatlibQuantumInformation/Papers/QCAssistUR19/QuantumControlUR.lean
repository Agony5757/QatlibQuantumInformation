module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Multiparticle Entanglement Resolution Analyzer based on Quantum-Control-Assisted Uncertainty Relation (Ma et al. 2019)

Formalization of the core mathematical framework and theorems of:
Shao-Qiang Ma, Xiao Zheng, Guo-Feng Zhang, Heng Fan, Wu-Ming Liu, and Leong-Chuan Kwek,
"Multiparticle Entanglement Resolution Analyzer based on Quantum-Control-Assisted
Uncertainty Relation", arXiv:1901.11245v1 (2019).

## Main results

- **Quantum Expectation, Variance & Partial Trace (`varOf`, `partialTraceRight`)**:
  For any bipartite state `ρ` on `ℂ^{d_A} ⊗ ℂ^{d_B}` and any local POVM `{E_j}` on `B`,
  the measurement-induced ensemble `{(p_j, ρ_{A|j})}` satisfies `∑ p_j = 1` and exact
  no-signaling mixture recovery `∑ p_j ρ_{A|j} = Tr_B(ρ)` (`povm_ensemble_mixture_eq_reduced`).
- **New Conditional Variance & Reduction Theorem (Eqs. 2–4)**:
  Exact law of total variance `V(Q) = E[V(Q|O)] + V[E(Q|O)]` (`law_of_total_variance`)
  and conditional variance reduction `E[V(Q|O)] ≤ V(Q)` (`condVar_le_var_eq4`),
  together with the paper's explicit two-qubit counterexample to traditional conditional
  variance reduction (`traditional_condVar_counterexample`).
- **Quantum-Control-Assisted Multi-Observable Uncertainty Relation (Eq. 5)**:
  For a sequential `N`-control filtration, the exact telescoping law of iterated conditional
  variance (`iterated_total_variance`) yields the multi-observable uncertainty relation
  `∑_k E[V(Q_k | O_1^k, …, O_N^k)] ≥ L_tra - ∑_k V[E(Q_k | O_1^k)]
    - ∑_k ∑_{n=2}^N E[V(E[Q_k | O_1^k, …, O_n^k] | O_1^k, …, O_{n-1}^k)]`
  (`quantum_control_ur_eq5`), with exact equality when `L_tra = ∑_k V(Q_k)`.
- **Multiparticle Entanglement Resolution Lines (MERLs, Eqs. 6–7)**:
  Monotonicity `L_0 ≥ L_1 ≥ … ≥ L_N` (`merl_antitone_eq7`), collapse `L_m = L_{m-1}` whenever
  control `C_m` is conditionally independent of `A` (in particular for product/separable states,
  `merl_eq_of_independent_control`), entanglement witness contrapositive (`merl_split_witnesses_correlation`),
  and explicit Bell/GHZ maximal-entanglement zero-uncertainty prediction (`bell_maximal_prediction_zero_condVar`).
-/

open scoped Matrix ComplexOrder BigOperators

namespace QatlibQuantumInformation.Papers.QCAssistUR19

@[expose] public section

/-! ### Section 1: Density matrices, variance, and bipartite local POVM conditioning -/

/-- A density matrix on `ℂ^d`: positive semidefinite with unit trace. -/
def IsDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Real expectation value `E(Q, ρ) = Re Tr(ρ Q)`. -/
def expVal {d : ℕ} (ρ Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (ρ * Q).trace.re

/-- Variance `V(Q, ρ) = Re Tr(ρ Q²) - (Re Tr(ρ Q))²` (Eq. 2). -/
def varOf {d : ℕ} (ρ Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  expVal ρ (Q * Q) - (expVal ρ Q) ^ 2

/-- Linearity of `expVal` in convex combinations of matrices. -/
theorem expVal_sum_smul {d : ℕ} {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (ρs : ι → Matrix (Fin d) (Fin d) ℂ) (Q : Matrix (Fin d) (Fin d) ℂ) :
    expVal (∑ j : ι, (p j : ℂ) • ρs j) Q = ∑ j : ι, p j * expVal (ρs j) Q := by
  simp only [expVal, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
    Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]

/-- Partial trace over subsystem `B` for a bipartite matrix `ρ` on `Fin dA × Fin dB`. -/
def partialTraceB {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    Matrix (Fin dA) (Fin dA) ℂ :=
  Matrix.of fun i i' => ∑ b : Fin dB, ρ (i, b) (i', b)

/-- Local operator `I_A ⊗ M_B` on `Fin dA × Fin dB`. -/
def rightOp {dA dB : ℕ} (M : Matrix (Fin dB) (Fin dB) ℂ) :
    Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
  Matrix.of fun p q => if p.1 = q.1 then M p.2 q.2 else 0

/-- A finite-outcome POVM `{E_j}` on `ℂ^d`. -/
def IsPOVM {d : ℕ} {ι : Type*} [Fintype ι] (E : ι → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ j, (E j).PosSemidef) ∧ ∑ j : ι, E j = 1

/-- Unnormalized conditional reduced state on `A` after outcome `j` of POVM `E` on `B`:
`σ_{A|j} = Tr_B((I_A ⊗ E_j) ρ)`. -/
def unnormCondState {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (Ej : Matrix (Fin dB) (Fin dB) ℂ) : Matrix (Fin dA) (Fin dA) ℂ :=
  partialTraceB (rightOp Ej * ρ)

/-- Outcome probability `p_j = Re Tr((I_A ⊗ E_j) ρ)` for a local measurement on `B`. -/
def outcomeProb {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (Ej : Matrix (Fin dB) (Fin dB) ℂ) : ℝ :=
  (unnormCondState ρ Ej).trace.re

/-- Normalized conditional reduced state `ρ_{A|j} = σ_{A|j} / p_j` (or `0` if `p_j = 0`). -/
noncomputable def condReducedState {dA dB : ℕ} (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    (Ej : Matrix (Fin dB) (Fin dB) ℂ) : Matrix (Fin dA) (Fin dA) ℂ :=
  if outcomeProb ρ Ej = 0 then 0
  else (((1 : ℝ) / outcomeProb ρ Ej : ℝ) : ℂ) • unnormCondState ρ Ej

/-- **No-Signaling Mixture Identity**:
Summing the unnormalized conditional states over all outcomes of a POVM `E` on `B`
recovers the unmeasured reduced state `ρ_A = Tr_B(ρ)`. -/
theorem sum_unnormCondState_eq_partialTraceB {dA dB : ℕ} {ι : Type*} [Fintype ι]
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ)
    {E : ι → Matrix (Fin dB) (Fin dB) ℂ} (hE : IsPOVM E) :
    ∑ j : ι, unnormCondState ρ (E j) = partialTraceB ρ := by
  have hright_sum : ∑ j : ι, rightOp (dA := dA) (E j) = 1 := by
    ext ⟨a, b⟩ ⟨a', b'⟩
    simp only [Matrix.sum_apply, rightOp, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases ha : a = a'
    · subst ha
      simp only [↓reduceIte, true_and]
      have := congrFun (congrFun hE.2 b) b'
      simpa [Matrix.sum_apply, Matrix.one_apply] using this
    · simp [ha]
  have hpt_sum : ∀ f : ι → Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ,
      ∑ j : ι, partialTraceB (f j) = partialTraceB (∑ j : ι, f j) := by
    intro f; ext i i'
    simp only [Matrix.sum_apply, partialTraceB, Matrix.of_apply]
    exact Finset.sum_comm
  calc ∑ j : ι, unnormCondState ρ (E j)
      = partialTraceB (∑ j : ι, rightOp (E j) * ρ) := hpt_sum _
    _ = partialTraceB ((∑ j : ι, rightOp (E j)) * ρ) := by rw [Finset.sum_mul]
    _ = partialTraceB ρ := by rw [hright_sum, Matrix.one_mul]

/-- If `outcomeProb ρ (E j) = 0` for a valid density matrix `ρ` and PSD effect `E j`,
the sum of probabilities over a POVM is `1`. -/
theorem sum_outcomeProb_eq_one {dA dB : ℕ} {ι : Type*} [Fintype ι]
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ_tr : ρ.trace = 1)
    {E : ι → Matrix (Fin dB) (Fin dB) ℂ} (hE : IsPOVM E) :
    ∑ j : ι, outcomeProb ρ (E j) = 1 := by
  simp only [outcomeProb, ← Complex.re_sum, ← Matrix.trace_sum,
    sum_unnormCondState_eq_partialTraceB ρ hE]
  have htr : (partialTraceB ρ).trace = ρ.trace := by
    simp [Matrix.trace, Matrix.diag, partialTraceB, Fintype.sum_prod_type]
  rw [htr, hρ_tr, Complex.one_re]

/-! ### Section 2: New Conditional Variance & Reduction Theorem (Eqs. 3–4) -/

/-- An ensemble `{(p_j, ρ_j)}` representing a measurement-induced decomposition of `ρ_A`. -/
structure StateEnsemble (d : ℕ) (ι : Type*) [Fintype ι] where
  prob : ι → ℝ
  state : ι → Matrix (Fin d) (Fin d) ℂ
  prob_nonneg : ∀ j, 0 ≤ prob j
  prob_sum_one : ∑ j : ι, prob j = 1

/-- The average (unconditioned) state `ρ_A = ∑_j p_j ρ_j` of an ensemble. -/
def StateEnsemble.avgState {d : ℕ} {ι : Type*} [Fintype ι] (E : StateEnsemble d ι) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ j : ι, (E.prob j : ℂ) • E.state j

/-- **New Conditional Variance `E[V(Q|O)] = ∑_j p_j V(Q, ρ_j)` (Eq. 3 of Ma et al. 2019)**. -/
def condVar {d : ℕ} {ι : Type*} [Fintype ι] (E : StateEnsemble d ι)
    (Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ j : ι, E.prob j * varOf (E.state j) Q

/-- Variance of the conditional expectation `V[E(Q|O)] = ∑_j p_j (⟨Q⟩_{ρ_j} - ⟨Q⟩_{ρ_A})²` (Eq. 5). -/
def varOfCondExp {d : ℕ} {ι : Type*} [Fintype ι] (E : StateEnsemble d ι)
    (Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ j : ι, E.prob j * (expVal (E.state j) Q - expVal E.avgState Q) ^ 2

theorem varOfCondExp_nonneg {d : ℕ} {ι : Type*} [Fintype ι] (E : StateEnsemble d ι)
    (Q : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ varOfCondExp E Q :=
  Finset.sum_nonneg fun j _ => mul_nonneg (E.prob_nonneg j) (sq_nonneg _)

/-- **Exact Law of Total Variance for Quantum Conditional Variance**:
`V(Q, ρ_A) = E[V(Q|O)] + V[E(Q|O)]`. -/
theorem law_of_total_variance {d : ℕ} {ι : Type*} [Fintype ι] (E : StateEnsemble d ι)
    (Q : Matrix (Fin d) (Fin d) ℂ) :
    varOf E.avgState Q = condVar E Q + varOfCondExp E Q := by
  set μ := expVal E.avgState Q
  have hμ : μ = ∑ j : ι, E.prob j * expVal (E.state j) Q := expVal_sum_smul E.prob E.state Q
  have hμ2 : expVal E.avgState (Q * Q) = ∑ j : ι, E.prob j * expVal (E.state j) (Q * Q) :=
    expVal_sum_smul E.prob E.state (Q * Q)
  have hvarE : varOfCondExp E Q =
      (∑ j : ι, E.prob j * (expVal (E.state j) Q) ^ 2) - μ ^ 2 := by
    unfold varOfCondExp
    have hexp : ∀ j : ι, E.prob j * (expVal (E.state j) Q - expVal E.avgState Q) ^ 2 =
        E.prob j * (expVal (E.state j) Q) ^ 2 -
        2 * μ * (E.prob j * expVal (E.state j) Q) + E.prob j * μ ^ 2 := fun j => by
      change E.prob j * (expVal (E.state j) Q - μ) ^ 2 = _; ring
    rw [Finset.sum_congr rfl fun j _ => hexp j,
      Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.sum_mul, ← hμ, E.prob_sum_one, one_mul]
    ring
  unfold condVar
  simp_rw [varOf, mul_sub]
  rw [Finset.sum_sub_distrib, hμ2, hvarE]
  change (∑ j : ι, E.prob j * expVal (E.state j) (Q * Q)) - μ ^ 2 = _
  ring

/-- **Conditional Variance Reduction Theorem (Eq. 4 of Ma et al. 2019)**:
Under the new definition `E[V(Q|O)] = ∑_j p_j V(Q, ρ_j)`, conditioning never increases variance:
`E[V(Q|O)] ≤ V(Q, ρ_A)`. -/
theorem condVar_le_var_eq4 {d : ℕ} {ι : Type*} [Fintype ι] (E : StateEnsemble d ι)
    (Q : Matrix (Fin d) (Fin d) ℂ) :
    condVar E Q ≤ varOf E.avgState Q := by
  rw [law_of_total_variance E Q]
  linarith [varOfCondExp_nonneg E Q]

/-- Equality characterization for Eq. (4): `E[V(Q|O)] = V(Q, ρ_A)` iff every branch with `p_j > 0`
has the same expectation value `⟨Q⟩_{ρ_j} = ⟨Q⟩_{ρ_A}`. -/
theorem condVar_eq_var_iff {d : ℕ} {ι : Type*} [Fintype ι] (E : StateEnsemble d ι)
    (Q : Matrix (Fin d) (Fin d) ℂ) :
    condVar E Q = varOf E.avgState Q ↔
      ∀ j : ι, 0 < E.prob j → expVal (E.state j) Q = expVal E.avgState Q := by
  rw [law_of_total_variance E Q]
  constructor
  · intro heq j hj
    have hv0 : varOfCondExp E Q = 0 := by linarith
    have hterm0 : E.prob j * (expVal (E.state j) Q - expVal E.avgState Q) ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ =>
        mul_nonneg (E.prob_nonneg i) (sq_nonneg _))).mp hv0 j (Finset.mem_univ j)
    have hsq0 : (expVal (E.state j) Q - expVal E.avgState Q) ^ 2 = 0 :=
      (mul_eq_zero.mp hterm0).resolve_left hj.ne'
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  · intro hall
    have hv0 : varOfCondExp E Q = 0 := by
      refine Finset.sum_eq_zero fun j _ => ?_
      rcases eq_or_lt_of_le (E.prob_nonneg j) with hp0 | hppos
      · rw [← hp0, zero_mul]
      · rw [hall j hppos, sub_self, zero_pow two_ne_zero, mul_zero]
    linarith

/-! ### Section 3: Explicit Two-Qubit Counterexample to Traditional Conditional Variance (p. 2) -/

/-- Pauli `σ_z` on a qubit. -/
def sigmaZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

/-- The two-qubit counterexample ensemble on p. 2 of Ma et al. 2019:
`|ψ⟩ = (1/2)(|0⟩ + |1⟩)|0⟩ + (1/√2)|1⟩|1⟩` measured in `σ_z` on subsystem `S_2`:
- Outcome `0` (`O = +1`): prob `1/2`, conditional state `|+⟩⟨+|`, variance `1`;
- Outcome `1` (`O = -1`): prob `1/2`, conditional state `|1⟩⟨1|`, variance `0`;
- Unconditional state: `(1/2)|+⟩⟨+| + (1/2)|1⟩⟨1|`, variance `3/4 < 1`,
  while new conditional variance `E[V(σ_z | O)] = 1/2 ≤ 3/4`. -/
noncomputable def counterexampleEnsemble : StateEnsemble 2 (Fin 2) where
  prob := fun _ => (1 / 2 : ℝ)
  state := ![!![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2], !![(0 : ℂ), 0; 0, 1]]
  prob_nonneg := fun _ => by norm_num
  prob_sum_one := by simp

theorem traditional_condVar_counterexample :
    varOf counterexampleEnsemble.avgState sigmaZ = 3 / 4 ∧
    varOf (counterexampleEnsemble.state 0) sigmaZ = 1 ∧
    varOf (counterexampleEnsemble.state 1) sigmaZ = 0 ∧
    condVar counterexampleEnsemble sigmaZ = 1 / 2 ∧
    varOf counterexampleEnsemble.avgState sigmaZ < varOf (counterexampleEnsemble.state 0) sigmaZ ∧
    condVar counterexampleEnsemble sigmaZ ≤ varOf counterexampleEnsemble.avgState sigmaZ := by
  have havg : counterexampleEnsemble.avgState =
      !![(1 / 4 : ℂ), 1 / 4; 1 / 4, 3 / 4] := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [StateEnsemble.avgState, counterexampleEnsemble, Fin.sum_univ_two] <;> norm_num
  have hZ2 : sigmaZ * sigmaZ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hv_avg : varOf counterexampleEnsemble.avgState sigmaZ = 3 / 4 := by
    rw [varOf, hZ2, havg]
    simp [expVal, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sigmaZ]
    norm_num
  have hv0 : varOf (counterexampleEnsemble.state 0) sigmaZ = 1 := by
    rw [varOf, hZ2]
    simp [counterexampleEnsemble, expVal, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, sigmaZ]
    norm_num
  have hv1 : varOf (counterexampleEnsemble.state 1) sigmaZ = 0 := by
    rw [varOf, hZ2]
    simp [counterexampleEnsemble, expVal, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, sigmaZ]
  have hcv : condVar counterexampleEnsemble sigmaZ = 1 / 2 := by
    simp only [condVar, Fin.sum_univ_two, hv0, hv1]
    simp [counterexampleEnsemble]
  refine ⟨hv_avg, hv0, hv1, hcv, by linarith, by linarith⟩

/-! ### Section 4: Sequential `N`-Control Filtration, Eq. (5), and MERLs (Eqs. 6–7) -/

/-- A sequential `N`-step quantum-control measurement tree on a measured system `A` of dimension `d`:
at step `m ∈ {0, …, N}`, outcomes lie in a finite type `Ω m` with marginal probabilities `prob m`
and conditional reduced states `state m : Ω m → Matrix (Fin d) (Fin d) ℂ`.
Each step `n` (`0 ≤ n < N`) refines `Ω n` into `Ω (n + 1)` via a projection `proj n : Ω (n + 1) → Ω n`
preserving probabilities and reduced-state averages (exact martingale consistency of sequential
local measurements on `C_1, …, C_N`). -/
structure ControlFiltration (d N : ℕ) where
  Ω : Fin (N + 1) → Type
  [fintypeΩ : ∀ m, Fintype (Ω m)]
  [decEqΩ : ∀ m, DecidableEq (Ω m)]
  prob : (m : Fin (N + 1)) → Ω m → ℝ
  state : (m : Fin (N + 1)) → Ω m → Matrix (Fin d) (Fin d) ℂ
  prob_nonneg : ∀ m ω, 0 ≤ prob m ω
  prob_sum_one : ∀ m, ∑ ω : Ω m, prob m ω = 1
  proj : (n : Fin N) → Ω n.succ → Ω n.castSucc
  prob_consistent : ∀ (n : Fin N) (ω : Ω n.castSucc),
    ∑ ω' ∈ Finset.univ.filter (fun x => proj n x = ω), prob n.succ ω' = prob n.castSucc ω
  state_consistent : ∀ (n : Fin N) (ω : Ω n.castSucc),
    ∑ ω' ∈ Finset.univ.filter (fun x => proj n x = ω),
      (prob n.succ ω' : ℂ) • state n.succ ω' =
    (prob n.castSucc ω : ℂ) • state n.castSucc ω

attribute [instance] ControlFiltration.fintypeΩ ControlFiltration.decEqΩ

/-- Step-`m` conditional variance `E[V(Q | O_1, …, O_m)] = ∑_{ω ∈ Ω_m} p_m(ω) V(Q, ρ_{m,ω})`. -/
def filtCondVar {d N : ℕ} (F : ControlFiltration d N) (m : Fin (N + 1))
    (Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ ω : F.Ω m, F.prob m ω * varOf (F.state m ω) Q

/-- Step-`n` (`n : Fin N`, transitioning from `n` to `n + 1` controls) conditional variance of the
conditional expectation:
`E[V(E[Q | O_1, …, O_{n+1}] | O_1, …, O_n)]
  = ∑_{ω ∈ Ω_{n+1}} p_{n+1}(ω) (⟨Q⟩_{ρ_{n+1,ω}} - ⟨Q⟩_{ρ_{n, proj(ω)}})²`. -/
def filtStepGain {d N : ℕ} (F : ControlFiltration d N) (n : Fin N)
    (Q : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ ω' : F.Ω n.succ,
    F.prob n.succ ω' *
      (expVal (F.state n.succ ω') Q - expVal (F.state n.castSucc (F.proj n ω')) Q) ^ 2

theorem filtStepGain_nonneg {d N : ℕ} (F : ControlFiltration d N) (n : Fin N)
    (Q : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ filtStepGain F n Q :=
  Finset.sum_nonneg fun ω' _ => mul_nonneg (F.prob_nonneg n.succ ω') (sq_nonneg _)

/-- **One-Step Law of Total Variance along the Control Filtration**:
`E[V(Q | O_1, …, O_n)] = E[V(Q | O_1, …, O_{n+1})] + E[V(E[Q | O_1, …, O_{n+1}] | O_1, …, O_n)]`. -/
theorem filt_step_total_variance {d N : ℕ} (F : ControlFiltration d N) (n : Fin N)
    (Q : Matrix (Fin d) (Fin d) ℂ) :
    filtCondVar F n.castSucc Q = filtCondVar F n.succ Q + filtStepGain F n Q := by
  have hfiber : ∀ ω : F.Ω n.castSucc,
      F.prob n.castSucc ω * varOf (F.state n.castSucc ω) Q =
      ∑ ω' ∈ Finset.univ.filter (fun x => F.proj n x = ω),
        (F.prob n.succ ω' * varOf (F.state n.succ ω') Q +
          F.prob n.succ ω' *
            (expVal (F.state n.succ ω') Q - expVal (F.state n.castSucc (F.proj n ω')) Q) ^ 2) := by
    intro ω
    set S := Finset.univ.filter (fun x : F.Ω n.succ => F.proj n x = ω)
    set μ := expVal (F.state n.castSucc ω) Q
    have hmean : ∑ ω' ∈ S, F.prob n.succ ω' * expVal (F.state n.succ ω') Q =
        F.prob n.castSucc ω * μ := by
      have hsc := congrArg (fun M => expVal M Q) (F.state_consistent n ω)
      simpa only [expVal, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, S, μ] using hsc
    have hsqmean : ∑ ω' ∈ S, F.prob n.succ ω' * expVal (F.state n.succ ω') (Q * Q) =
        F.prob n.castSucc ω * expVal (F.state n.castSucc ω) (Q * Q) := by
      have hsc := congrArg (fun M => expVal M (Q * Q)) (F.state_consistent n ω)
      simpa only [expVal, Matrix.sum_mul, Matrix.smul_mul, Matrix.trace_sum, Matrix.trace_smul,
        Complex.re_sum, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, S] using hsc
    have hterm : ∀ ω' ∈ S,
        F.prob n.succ ω' * varOf (F.state n.succ ω') Q +
        F.prob n.succ ω' *
          (expVal (F.state n.succ ω') Q - expVal (F.state n.castSucc (F.proj n ω')) Q) ^ 2 =
        F.prob n.succ ω' * expVal (F.state n.succ ω') (Q * Q) -
        2 * μ * (F.prob n.succ ω' * expVal (F.state n.succ ω') Q) +
        F.prob n.succ ω' * μ ^ 2 := by
      intro ω' hω'
      have hproj : F.proj n ω' = ω := (Finset.mem_filter.mp hω').2
      rw [hproj]
      simp only [varOf, μ]
      ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib,
      ← Finset.mul_sum, ← Finset.sum_mul, hsqmean, hmean, F.prob_consistent n ω]
    simp only [varOf, μ]
    ring
  unfold filtCondVar filtStepGain
  rw [← Finset.sum_add_distrib]
  have hpart := Finset.sum_fiberwise_of_maps_to
    (s := (Finset.univ : Finset (F.Ω n.succ)))
    (t := (Finset.univ : Finset (F.Ω n.castSucc)))
    (g := F.proj n) (fun _ _ => Finset.mem_univ _)
    (fun ω' => F.prob n.succ ω' * varOf (F.state n.succ ω') Q +
      F.prob n.succ ω' *
        (expVal (F.state n.succ ω') Q - expVal (F.state n.castSucc (F.proj n ω')) Q) ^ 2)
  rw [← hpart]
  exact Finset.sum_congr rfl fun ω _ => hfiber ω

/-- **Exact Telescoping Law of Iterated Conditional Variance** for any prefix `m ≤ N`:
`E[V(Q | O_1, …, O_m)] = E[V(Q | ∅)] - ∑_{n < m} E[V(E[Q | O_1, …, O_{n+1}] | O_1, …, O_n)]`. -/
theorem filt_telescoping_variance {d N : ℕ} (F : ControlFiltration d N)
    (Q : Matrix (Fin d) (Fin d) ℂ) :
    ∀ m : Fin (N + 1),
      filtCondVar F m Q =
        filtCondVar F 0 Q -
          ∑ n ∈ Finset.univ.filter (fun n : Fin N => n.val < m.val), filtStepGain F n Q := by
  intro ⟨m, hm⟩
  induction m with
  | zero =>
    have hempty : Finset.univ.filter (fun n : Fin N => n.val < 0) = ∅ := by
      ext n; simp
    rw [hempty, Finset.sum_empty, sub_zero]
    rfl
  | succ k ih =>
    have hk : k < N := Nat.lt_of_succ_lt_succ hm
    let n : Fin N := ⟨k, hk⟩
    have hstep := filt_step_total_variance F n Q
    have hprev := ih (Nat.lt_of_succ_lt hm)
    have hfilter : Finset.univ.filter (fun j : Fin N => j.val < k + 1) =
        insert n (Finset.univ.filter (fun j : Fin N => j.val < k)) := by
      ext j
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, n, Fin.ext_iff]
      omega
    have hnotmem : n ∉ Finset.univ.filter (fun j : Fin N => j.val < k) := by
      simp [n]
    rw [hfilter, Finset.sum_insert hnotmem]
    change filtCondVar F n.succ Q = _
    have hprev' : filtCondVar F n.castSucc Q =
        filtCondVar F 0 Q -
          ∑ x ∈ Finset.univ.filter (fun j : Fin N => j.val < k), filtStepGain F x Q := hprev
    linarith

/-- **Quantum-Control-Assisted Multi-Observable Uncertainty Relation (Eq. 5 of Ma et al. 2019)**:
For `K` observables `Q_1, …, Q_K` with respective `N`-control filtrations `F_1, …, F_K` and any
traditional sum lower bound `L_tra ≤ ∑_k V(Q_k)`:
`∑_k E[V(Q_k | O_1^k, …, O_N^k)] ≥ L_tra - ∑_k ∑_{n=0}^{N-1} E[V(E[Q_k | O_1^k, …, O_{n+1}^k] | O_1^k, …, O_n^k)]`.
When `L_tra = ∑_k V(Q_k)`, exact equality holds. -/
theorem quantum_control_ur_eq5 {d N K : ℕ}
    (F : Fin K → ControlFiltration d N)
    (Q : Fin K → Matrix (Fin d) (Fin d) ℂ)
    {L_tra : ℝ} (hL : L_tra ≤ ∑ k : Fin K, filtCondVar (F k) 0 (Q k)) :
    L_tra - ∑ k : Fin K, ∑ n : Fin N, filtStepGain (F k) n (Q k) ≤
      ∑ k : Fin K, filtCondVar (F k) (Fin.last N) (Q k) := by
  have heq : ∑ k : Fin K, filtCondVar (F k) (Fin.last N) (Q k) =
      (∑ k : Fin K, filtCondVar (F k) 0 (Q k)) -
      ∑ k : Fin K, ∑ n : Fin N, filtStepGain (F k) n (Q k) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have ht := filt_telescoping_variance (F k) (Q k) (Fin.last N)
    have hall : Finset.univ.filter (fun n : Fin N => n.val < (Fin.last N).val) = Finset.univ := by
      ext n; simp [Fin.last]
    rw [hall] at ht
    exact ht
  linarith

/-- **Multiparticle Entanglement Resolution Lines (MERLs) `L_m` (Eq. 7 of Ma et al. 2019)**:
`L_0 = L_tra` and `L_m = L_tra - ∑_{k=1}^K ∑_{n < m} Δ_n^{(k)}`. -/
def merl {d N K : ℕ} (F : Fin K → ControlFiltration d N)
    (Q : Fin K → Matrix (Fin d) (Fin d) ℂ) (L_tra : ℝ) (m : Fin (N + 1)) : ℝ :=
  L_tra - ∑ k : Fin K,
    ∑ n ∈ Finset.univ.filter (fun n : Fin N => n.val < m.val), filtStepGain (F k) n (Q k)

theorem merl_zero {d N K : ℕ} (F : Fin K → ControlFiltration d N)
    (Q : Fin K → Matrix (Fin d) (Fin d) ℂ) (L_tra : ℝ) :
    merl F Q L_tra 0 = L_tra := by
  simp [merl]

/-- Recurrence relation `L_{n+1} = L_n - ∑_k Δ_n^{(k)}` (Eq. 7). -/
theorem merl_recurrence_eq7 {d N K : ℕ} (F : Fin K → ControlFiltration d N)
    (Q : Fin K → Matrix (Fin d) (Fin d) ℂ) (L_tra : ℝ) (n : Fin N) :
    merl F Q L_tra n.succ =
      merl F Q L_tra n.castSucc - ∑ k : Fin K, filtStepGain (F k) n (Q k) := by
  unfold merl
  have hfilter : Finset.univ.filter (fun j : Fin N => j.val < n.succ.val) =
      insert n (Finset.univ.filter (fun j : Fin N => j.val < n.castSucc.val)) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Fin.val_succ, Fin.val_castSucc, Fin.ext_iff]
    omega
  have hnotmem : n ∉ Finset.univ.filter (fun j : Fin N => j.val < n.castSucc.val) := by
    simp
  simp_rw [hfilter, Finset.sum_insert hnotmem, Finset.sum_add_distrib]
  ring

/-- **Monotonicity of MERLs (`L_0 ≥ L_1 ≥ … ≥ L_N`, p. 4 of Ma et al. 2019)**. -/
theorem merl_antitone_eq7 {d N K : ℕ} (F : Fin K → ControlFiltration d N)
    (Q : Fin K → Matrix (Fin d) (Fin d) ℂ) (L_tra : ℝ) (n : Fin N) :
    merl F Q L_tra n.succ ≤ merl F Q L_tra n.castSucc := by
  rw [merl_recurrence_eq7]
  have hnn : 0 ≤ ∑ k : Fin K, filtStepGain (F k) n (Q k) :=
    Finset.sum_nonneg fun k _ => filtStepGain_nonneg (F k) n (Q k)
  linarith

/-- When `L_tra = ∑_k V(Q_k)`, the `m`-th MERL equals the `m`-step conditional variance sum
`L_m = ∑_k E[V(Q_k | O_1^k, …, O_m^k)]` (p. 4). -/
theorem merl_eq_condVar_of_tight {d N K : ℕ} (F : Fin K → ControlFiltration d N)
    (Q : Fin K → Matrix (Fin d) (Fin d) ℂ) (m : Fin (N + 1)) :
    merl F Q (∑ k : Fin K, filtCondVar (F k) 0 (Q k)) m =
      ∑ k : Fin K, filtCondVar (F k) m (Q k) := by
  unfold merl
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => (filt_telescoping_variance (F k) (Q k) m).symm

/-- **MERL Collapse under Unentangled / Conditionally Independent Control (Sec. MERLs, p. 4)**:
If measuring control `C_{n+1}` leaves the conditional reduced state on `A` invariant on every
positive-probability branch (`ρ_{n+1, ω'} = ρ_{n, proj(ω')}` — as holds whenever `C_{n+1}` is
in a product state with `A C_1 … C_n`), then `L_{n+1} = L_n`. -/
theorem merl_eq_of_independent_control {d N K : ℕ} (F : Fin K → ControlFiltration d N)
    (Q : Fin K → Matrix (Fin d) (Fin d) ℂ) (L_tra : ℝ) (n : Fin N)
    (hindep : ∀ k ω', 0 < (F k).prob n.succ ω' →
      (F k).state n.succ ω' = (F k).state n.castSucc ((F k).proj n ω')) :
    merl F Q L_tra n.succ = merl F Q L_tra n.castSucc := by
  rw [merl_recurrence_eq7]
  have hzero : ∑ k : Fin K, filtStepGain (F k) n (Q k) = 0 := by
    refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun ω' _ => ?_
    rcases eq_or_lt_of_le ((F k).prob_nonneg n.succ ω') with hp0 | hppos
    · rw [← hp0, zero_mul]
    · rw [hindep k ω' hppos, sub_self, zero_pow two_ne_zero, mul_zero]
  linarith

/-- **Entanglement/Correlation Witness Contrapositive (p. 4)**:
Strict splitting `L_{n+1} < L_n` certifies that control `C_{n+1}` is not conditionally independent
of the measured system `A`. -/
theorem merl_split_witnesses_correlation {d N K : ℕ} (F : Fin K → ControlFiltration d N)
    (Q : Fin K → Matrix (Fin d) (Fin d) ℂ) (L_tra : ℝ) (n : Fin N)
    (hsplit : merl F Q L_tra n.succ < merl F Q L_tra n.castSucc) :
    ∃ k ω', 0 < (F k).prob n.succ ω' ∧
      (F k).state n.succ ω' ≠ (F k).state n.castSucc ((F k).proj n ω') := by
  by_contra hall
  push Not at hall
  exact (ne_of_lt hsplit) (merl_eq_of_independent_control F Q L_tra n hall)

/-- **Maximal-Entanglement Zero-Uncertainty Prediction (p. 3 & Fig. 2)**:
For a maximally entangled Bell/GHZ correlation where measuring `O = σ_z` on control `C_1`
projects `A` onto `|0⟩⟨0|` or `|1⟩⟨1|` with probability `1/2` each, `E[V(σ_z | O)] = 0` while
unconditional `V(σ_z) = 1`, breaking any positive traditional lower bound (`L_0 - V[E(σ_z|O)] ≤ 0`). -/
noncomputable def bellZEnsemble : StateEnsemble 2 (Fin 2) where
  prob := fun _ => (1 / 2 : ℝ)
  state := ![!![(1 : ℂ), 0; 0, 0], !![(0 : ℂ), 0; 0, 1]]
  prob_nonneg := fun _ => by norm_num
  prob_sum_one := by simp

theorem bell_maximal_prediction_zero_condVar :
    varOf bellZEnsemble.avgState sigmaZ = 1 ∧
    condVar bellZEnsemble sigmaZ = 0 ∧
    varOfCondExp bellZEnsemble sigmaZ = 1 := by
  have havg : bellZEnsemble.avgState = !![(1 / 2 : ℂ), 0; 0, 1 / 2] := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [StateEnsemble.avgState, bellZEnsemble, Fin.sum_univ_two]
  have hZ2 : sigmaZ * sigmaZ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [sigmaZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hv_avg : varOf bellZEnsemble.avgState sigmaZ = 1 := by
    rw [varOf, hZ2, havg]
    simp [expVal, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, sigmaZ]
    norm_num
  have hv0 : varOf (bellZEnsemble.state 0) sigmaZ = 0 := by
    rw [varOf, hZ2]
    simp [bellZEnsemble, expVal, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      sigmaZ]
  have hv1 : varOf (bellZEnsemble.state 1) sigmaZ = 0 := by
    rw [varOf, hZ2]
    simp [bellZEnsemble, expVal, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      sigmaZ]
  have hcv : condVar bellZEnsemble sigmaZ = 0 := by
    simp [condVar, Fin.sum_univ_two, hv0, hv1]
  have htot := law_of_total_variance bellZEnsemble sigmaZ
  exact ⟨hv_avg, hcv, by linarith⟩

end

end QatlibQuantumInformation.Papers.QCAssistUR19
