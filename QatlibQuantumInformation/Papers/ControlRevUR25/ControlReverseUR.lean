module

public import QatlibQuantumInformation.Concepts.POVM.JointMeasurability
public import QatlibQuantumInformation.Papers.RevMultiUR23.ReverseMultipleUR
public import QatlibQuantumInformation.Papers.MargSurgJM20.MarginalSurgeryJM
public import QatlibQuantumInformation.Papers.IncompatGMS26.IncompatibilityGMS

@[expose] public section

/-!
# Quantum-Control-Assisted Reverse Uncertainty Relation

This module formalizes the analytical core of Qiyi Li, Shaoqiang Ma, Sansheng Wang, Xiao Zheng,
and Guofeng Zhang,
*Dynamic Investigation of the New Quantum-Control-Assisted Reverse uncertainty relation*
(arXiv:2507.15619v1, 2025):

* **Conditional steered state and outcome distribution (Sec. II, Eqs. (13)–(15))**:
  For any bipartite state `ρ : MState (dA × dC)` and any finite POVM `O : POVM Λ dC` on the
  control subsystem `C` (generalizing projective measurements `{|λ_j⟩⟨λ_j|}`), defines the
  outcome probability `controlProb ρ O j = ⟪O_j, ρ_C⟫` and normalized post-measurement steered
  state `controlSteeredState ρ O j : MState dA`.
* **Quantum law of total expectation (Sec. II, Eqs. (12), (16))**:
  `eq12_law_of_total_expectation`: `∑ j, P(O_C = j) * E[Q_A | O_C = j] = E[Q_A]` for every
  Hermitian observable `Q_A` on `A`.
* **Quantum law of total variance (Sec. II, Eq. (17))**:
  `eq17_law_of_total_variance`: `V(Q_A) = E[V(Q_A | O_C)] + V(E[Q_A | O_C])`, where
  `V(E[Q_A | O_C]) ≥ 0` quantifies the variance reduction enabled by quantum control on `C`.
* **Quantum-control-assisted reverse uncertainty relation (Sec. II, Eq. (11))**:
  - `eq11_quantum_control_reverse_ur`: for any `K` observables `Q_k` on `A`, any control POVMs
    `O_k` on `C`, and any traditional unconditional upper bound `U_tra` on `∑_k V(Q_k)`,
    `∑_k E[V(Q_k | O_k)] ≤ U_tra - ∑_k V(E[Q_k | O_k])`.
  - `eq11_with_revMultiUR23_pair` and `eq11_with_revMultiUR23_multi`: explicit instantiations
    combining Eq. (11) with the traditional reverse uncertainty bounds Eqs. (8)–(10) from
    `RevMultiUR23` (Zheng, Ji, & Zhang).
* **Entanglement-assisted breaking of the unconditional reverse bound (Sec. II)**:
  - `bell_state_control_breaks_reverse_bound`: on the two-qubit maximally entangled state
    `|Φ⁺⟩⟨Φ⁺|` with Pauli `σ_X, σ_Z` on `A` and matched projective control measurements on `C`,
    unconditional variances sum to `2` while the control terms `V(E[σ_X | O_X]) = V(E[σ_Z | O_Z]) = 1`
    reduce the conditional variance sum all the way to `0`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.ControlRevUR25

open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace Kronecker
open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Papers.RevMultiUR23
open QatlibQuantumInformation.Papers.MargSurgJM20
open QatlibQuantumInformation.Papers.IncompatGMS26

/-! ## Section 1: Conditional steered states, expectations, and variances (Eqs. (13)–(15)) -/

/-- Outcome probability `P(ρ, O_C := j) = Tr((I_A ⊗ O_j) ρ) = ⟪O_j, ρ_C⟫` (Eq. (13)). -/
def controlProb {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (j : Λ) : ℝ :=
  ⟪O.mats j, ρ.traceLeft.M⟫

theorem controlProb_nonneg {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (j : Λ) :
    0 ≤ controlProb ρ O j :=
  HermitianMat.inner_ge_zero (O.nonneg j) ρ.traceLeft.nonneg

theorem controlProb_sum_one {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) :
    ∑ j : Λ, controlProb ρ O j = 1 := by
  unfold controlProb
  rw [← sum_inner, O.normalized, HermitianMat.one_inner, ρ.traceLeft.tr]

/-- Normalized post-measurement reduced state `Tr_C(ρ(O_C := j))` on subsystem `A` (Eqs. (14)–(15)).
Falls back to `ρ_A = Tr_C(ρ)` on zero-probability outcomes (which contribute weight `0`). -/
def controlSteeredState {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (j : Λ) : MState dA :=
  if h : 0 < controlProb ρ O j then
    steeredState ρ (O.nonneg j) h
  else
    ρ.traceRight

/-- Conditional expectation `E[Q_A | O_C := j] = Tr(Q_A ρ_{A|j})` (Sec. II). -/
def condExp {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (Q : HermitianMat dA ℂ) (j : Λ) : ℝ :=
  expVal (controlSteeredState ρ O j) Q

/-- Conditional variance `V(Q_A | O_C := j)` of observable `Q` in the steered state `ρ_{A|j}`. -/
def condVar {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (Q : HermitianMat dA ℂ) (j : Λ) : ℝ :=
  variance (controlSteeredState ρ O j) Q

/-- Average conditional variance `E[V(Q_A | O_C)] = ∑_j P(j) V(Q_A | O_C := j)` (Eqs. (11), (17)). -/
def avgCondVar {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (Q : HermitianMat dA ℂ) : ℝ :=
  ∑ j : Λ, controlProb ρ O j * condVar ρ O Q j

/-- Variance of the conditional expectation `V(E[Q_A | O_C]) = ∑_j P(j) (E[Q_A|j] - E[Q_A])²`
quantifying quantum control (Eqs. (11), (17)). -/
def varOfCondExp {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (Q : HermitianMat dA ℂ) : ℝ :=
  ∑ j : Λ, controlProb ρ O j * (condExp ρ O Q j - expVal ρ.traceRight Q) ^ 2

theorem varOfCondExp_nonneg {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (Q : HermitianMat dA ℂ) :
    0 ≤ varOfCondExp ρ O Q :=
  Finset.sum_nonneg fun j _ => mul_nonneg (controlProb_nonneg ρ O j) (sq_nonneg _)

/-! ## Section 2: Quantum Law of Total Expectation and Total Variance (Eqs. (12), (16)–(17)) -/

/-- Weighted conditional expectation equals the Born expectation with the unnormalized steered
operator: `P(j) * E[Q_A | O_C := j] = ⟪Q, steeredOp ρ (O_j)⟫`. -/
theorem controlProb_mul_condExp {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (Q : HermitianMat dA ℂ) (j : Λ) :
    controlProb ρ O j * condExp ρ O Q j = ⟪Q, steeredOp ρ (O.mats j)⟫ := by
  unfold condExp expVal controlSteeredState
  by_cases hpos : 0 < controlProb ρ O j
  · simp only [hpos, ↓reduceDIte]
    change controlProb ρ O j * ⟪Q, (controlProb ρ O j)⁻¹ • steeredOp ρ (O.mats j)⟫ = _
    rw [real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul]
  · have hzero : controlProb ρ O j = 0 :=
      le_antisymm (not_lt.mp hpos) (controlProb_nonneg ρ O j)
    have htr0 : (steeredOp ρ (O.mats j)).trace = 0 := by
      rw [trace_steeredOp ρ (O.nonneg j)]
      exact hzero
    have hsteered0 : steeredOp ρ (O.mats j) = 0 := by
      have hle : steeredOp ρ (O.mats j) ≤ (steeredOp ρ (O.mats j)).trace • 1 :=
        HermitianMat.le_trace_smul_one (steeredOp_nonneg ρ (O.mats j))
      rw [htr0, zero_smul] at hle
      exact le_antisymm hle (steeredOp_nonneg ρ (O.mats j))
    simp only [hpos, ↓reduceDIte]
    rw [hzero, zero_mul, hsteered0, inner_zero_right]

/-- **Eqs. (12) and (16) — Quantum Law of Total Expectation**:
`∑ j, P(ρ, O_C := j) * E[Q_A | O_C := j] = E[Q_A]`. -/
theorem eq12_law_of_total_expectation {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (Q : HermitianMat dA ℂ) :
    ∑ j : Λ, controlProb ρ O j * condExp ρ O Q j = expVal ρ.traceRight Q := by
  have hstep : ∀ j : Λ, controlProb ρ O j * condExp ρ O Q j = ⟪Q.kronecker (O.mats j), ρ.M⟫ := by
    intro j
    rw [controlProb_mul_condExp, inner_steeredOp ρ Q (O.nonneg j)]
  simp_rw [hstep, ← sum_inner]
  have hsum_kron : ∑ j : Λ, Q.kronecker (O.mats j) = Q.kronecker (1 : HermitianMat dC ℂ) := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    ext ⟨a₁, c₁⟩ ⟨a₂, c₂⟩
    simp only [Matrix.sum_apply, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply,
      ← Finset.mul_sum]
    have hO : ∑ j : Λ, (O.mats j).mat c₁ c₂ = (1 : HermitianMat dC ℂ).mat c₁ c₂ := by
      have h := congrArg HermitianMat.mat O.normalized
      rw [HermitianMat.mat_finset_sum] at h
      simpa [Matrix.sum_apply] using congrFun (congrFun h c₁) c₂
    rw [hO]
  rw [hsum_kron]
  -- `⟪Q ⊗ 1, ρ⟫ = ⟪Q, Tr_C(ρ)⟫`
  unfold expVal
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  congr 1
  simp only [HermitianMat.kronecker_mat, HermitianMat.mat_one, MState.traceRight,
    HermitianMat.traceRight_mat, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply,
    Matrix.traceRight, Matrix.of_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
    Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  trans (∑ c₁ : dC, ∑ a₂ : dA, Q.mat a₁ a₂ * ρ.m (a₂, c₁) (a₁, c₁))
  · refine Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
    rw [Finset.sum_eq_single c₁]
    · simp only [↓reduceIte, mul_one]; rfl
    · intro c₂ _ hc2
      have hne : c₁ ≠ c₂ := Ne.symm hc2
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ c₁) h
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => (Finset.mul_sum _ _ _).symm

/-- Square of a Hermitian matrix as a `HermitianMat`. -/
def hermSq {d : Type*} [Fintype d] [DecidableEq d] (Q : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨Q.mat * Q.mat, by
    have hH : (Q.mat * Q.mat)ᴴ = Q.mat * Q.mat := by
      rw [Matrix.conjTranspose_mul, Q.H.eq]
    exact hH⟩

/-- Standard variance identity `variance ρ Q = expVal ρ (Q²) - (expVal ρ Q)²`. -/
theorem variance_eq_expVal_sq_sub_sq {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (Q : HermitianMat d ℂ) :
    variance ρ Q = expVal ρ (hermSq Q) - (expVal ρ Q) ^ 2 := by
  unfold variance centeredMat expVal
  set m : ℝ := ⟪Q, ρ.M⟫
  have hm_tr : (ρ.m * Q.mat).trace.re = m := by
    have h1 : ⟪Q, ρ.M⟫ = (Q.mat * ρ.m).trace.re := HermitianMat.inner_eq_re_trace Q ρ.M
    rw [Matrix.trace_mul_comm] at h1
    exact h1.symm
  have hρ_tr : ρ.m.trace = 1 := by
    have hre : ρ.m.trace.re = 1 := by
      have h := ρ.tr
      rwa [HermitianMat.trace_eq_re_trace] at h
    have him : ρ.m.trace.im = 0 := by
      have h := (posSemidef_trace_eq_ofReal_re (HermitianMat.zero_le_iff.mp ρ.nonneg)).1
      have h' := congrArg Complex.im h
      rw [Complex.ofReal_im] at h'
      exact h'
    exact Complex.ext hre him
  have hexp :
      ρ.m * ((Q.mat - (m : ℂ) • (1 : Matrix d d ℂ)) * (Q.mat - (m : ℂ) • (1 : Matrix d d ℂ))) =
      ρ.m * (Q.mat * Q.mat) - ((2 * m : ℝ) : ℂ) • (ρ.m * Q.mat) + ((m ^ 2 : ℝ) : ℂ) • ρ.m := by
    simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, mul_one, one_mul,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_pow]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul, hρ_tr,
    smul_eq_mul, smul_eq_mul, mul_one, Complex.add_re, Complex.sub_re, Complex.re_ofReal_mul,
    Complex.ofReal_re, hm_tr]
  have hsq_eq : (ρ.m * (Q.mat * Q.mat)).trace.re = ⟪hermSq Q, ρ.M⟫ := by
    rw [HermitianMat.inner_eq_re_trace, Matrix.trace_mul_comm]
    rfl
  rw [hsq_eq]
  ring

/-- **Eq. (17) — Quantum Law of Total Variance**:
For every bipartite state `ρ : MState (dA × dC)`, every observable `Q` on `A`, and every control
POVM `O` on `C`:
`V(Q_A) = E[V(Q_A | O_C)] + V(E[Q_A | O_C])`. -/
theorem eq17_law_of_total_variance {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC]
    (ρ : MState (dA × dC)) (O : POVM Λ dC) (Q : HermitianMat dA ℂ) :
    variance ρ.traceRight Q = avgCondVar ρ O Q + varOfCondExp ρ O Q := by
  unfold avgCondVar varOfCondExp condVar
  simp_rw [variance_eq_expVal_sq_sub_sq]
  have h1 : ∑ j : Λ, controlProb ρ O j * (expVal (controlSteeredState ρ O j) (hermSq Q) -
      (expVal (controlSteeredState ρ O j) Q) ^ 2) +
      ∑ j : Λ, controlProb ρ O j * (condExp ρ O Q j - expVal ρ.traceRight Q) ^ 2 =
      (∑ j : Λ, controlProb ρ O j * condExp ρ O (hermSq Q) j) -
      2 * expVal ρ.traceRight Q * (∑ j : Λ, controlProb ρ O j * condExp ρ O Q j) +
      (expVal ρ.traceRight Q) ^ 2 * (∑ j : Λ, controlProb ρ O j) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    unfold condExp
    ring
  rw [h1, eq12_law_of_total_expectation ρ O (hermSq Q),
    eq12_law_of_total_expectation ρ O Q, controlProb_sum_one ρ O]
  ring

/-! ## Section 3: Quantum-Control-Assisted Reverse Uncertainty Relation (Eq. (11)) -/

/-- **Eq. (11) — General Quantum-Control-Assisted Reverse Uncertainty Relation**:
For any `K` Hermitian observables `Q : Fin K → HermitianMat dA ℂ`, any control POVMs
`O : Fin K → POVM Λ dC`, and any traditional unconditional upper bound `U_tra` on
`∑ k, V(Q_k)` for the reduced state `ρ_A = Tr_C(ρ)`:
`∑ k, E[V(Q_k | O_k)] ≤ U_tra - ∑ k, V(E[Q_k | O_k])`. -/
theorem eq11_quantum_control_reverse_ur {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC] {K : ℕ}
    (ρ : MState (dA × dC)) (Q : Fin K → HermitianMat dA ℂ) (O : Fin K → POVM Λ dC)
    (U_tra : ℝ) (hU : ∑ k : Fin K, variance ρ.traceRight (Q k) ≤ U_tra) :
    ∑ k : Fin K, avgCondVar ρ (O k) (Q k) ≤ U_tra - ∑ k : Fin K, varOfCondExp ρ (O k) (Q k) := by
  have hsum : ∑ k : Fin K, variance ρ.traceRight (Q k) =
      (∑ k : Fin K, avgCondVar ρ (O k) (Q k)) + ∑ k : Fin K, varOfCondExp ρ (O k) (Q k) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ => eq17_law_of_total_variance ρ (O k) (Q k)
  linarith

/-- **Eq. (11) instantiated with `RevMultiUR23` Eqs. (14)/(16)/(17)** (Eqs. (8)–(9) of the paper):
for two observables `A, B` on `A` and control POVMs `O_A, O_B` on `C` (`s² = 1`),
`E[V(A | O_A)] + E[V(B | O_B)] ≤ √(Tr ρ_A²) √(Tr Q²) + s · i⟨[A, B]⟩_{ρ_A} - V(E[A|O_A]) - V(E[B|O_B])`. -/
theorem eq11_with_revMultiUR23_pair {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC] [Nonempty dA]
    (ρ : MState (dA × dC)) (A B : HermitianMat dA ℂ) (OA OB : POVM Λ dC)
    {s : ℝ} (hs : s ^ 2 = 1) :
    let Q := quadOp ρ.traceRight A B s
    (avgCondVar ρ OA A + avgCondVar ρ OB B ≤
      Real.sqrt (purity ρ.traceRight) * Real.sqrt ((Q * Q).trace.re) +
        s * imagCommExp ρ.traceRight A B -
        (varOfCondExp ρ OA A + varOfCondExp ρ OB B)) ∧
    (avgCondVar ρ OA A + avgCondVar ρ OB B ≤
      Real.sqrt (purity ρ.traceRight) * Q.trace.re +
        s * imagCommExp ρ.traceRight A B -
        (varOfCondExp ρ OA A + varOfCondExp ρ OB B)) := by
  intro Q
  have hrev := reverse_uncertainty_eq14_16_17 ρ.traceRight A B hs
  have hA := eq17_law_of_total_variance ρ OA A
  have hB := eq17_law_of_total_variance ρ OB B
  exact ⟨by linarith [hrev.1], by linarith [hrev.2.1]⟩

/-- **Eq. (11) instantiated with `RevMultiUR23` multi-observable bound Eq. (27)** (Eq. (10) of the
paper) for any `N` observables `Q_1, …, Q_N`, phases `θ`, control POVMs `O_1, …, O_N`, and
`m ≥ 1` auxiliary operators `Aux` with `Aux 0 = ρ_A`. -/
theorem eq11_with_revMultiUR23_multi {dA dC Λ : Type*} [Fintype dA] [Fintype dC] [Fintype Λ]
    [DecidableEq dA] [DecidableEq dC] [Nonempty dA] {N : ℕ}
    (ρ : MState (dA × dC)) (Q : Fin N → HermitianMat dA ℂ) (O : Fin N → POVM Λ dC)
    (θ : Fin N → ℝ) (Aux : ℕ → Matrix dA dA ℂ) (hAux0 : Aux 0 = ρ.traceRight.m)
    {m : ℕ} (hm : 1 ≤ m) :
    let F₀ := multiQuadOp ρ.traceRight Q θ
    let tail := ∑ r ∈ Finset.Ico 1 m, unifiedStepGain (maxMixedState dA) F₀ Aux r
    let cross := ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N => k < l),
      (ρ.traceRight.m * genAntiComm
        (Complex.exp ((θ k : ℂ) * Complex.I) • centeredMat ρ.traceRight (Q k))
        (Complex.exp ((θ l : ℂ) * Complex.I) • centeredMat ρ.traceRight (Q l))).trace.re
    0 ≤ tail ∧
    ∑ k : Fin N, avgCondVar ρ (O k) (Q k) ≤
      -cross + Real.sqrt ((Fintype.card dA : ℝ) * purity ρ.traceRight * ((opFormMx F₀ F₀).re - tail)) -
        ∑ k : Fin N, varOfCondExp ρ (O k) (Q k) := by
  intro F₀ tail cross
  have hmulti := reverse_uncertainty_multi_eq27 ρ.traceRight Q θ Aux hAux0 hm
  exact ⟨hmulti.1, eq11_quantum_control_reverse_ur ρ Q O _ hmulti.2⟩

/-! ## Section 4: Explicit Entangled Witness Breaking the Unconditional Reverse Bound -/

/-- Projective Pauli `σ_Z` POVM on a qubit: `false ↦ |0⟩⟨0|`, `true ↦ |1⟩⟨1|`. -/
def pauliZPOVM : POVM Bool (Fin 2) :=
  unbiasedQubitPOVM 1 ![0, 0, 1] (by norm_num) le_rfl (by simp [blochNorm, blochNormSq])

/-- Projective Pauli `σ_X` POVM on a qubit: `false ↦ |+⟩⟨+|`, `true ↦ |-⟩⟨-|`. -/
def pauliXPOVM : POVM Bool (Fin 2) :=
  unbiasedQubitPOVM 1 ![1, 0, 0] (by norm_num) le_rfl (by simp [blochNorm, blochNormSq])

/-- **Entanglement-assisted breaking of the unconditional reverse bound (Sec. II)**:
On the two-qubit maximally entangled Bell state `|Φ⁺⟩⟨Φ⁺| = maxEntangledState (Fin 2)` with
observables `σ_X, σ_Z` on Alice and matched projective control measurements `pauliXPOVM`,
`pauliZPOVM` on Bob:
1. Unconditional variances satisfy `V(σ_X) + V(σ_Z) = 2`;
2. Control terms satisfy `V(E[σ_X | O_X]) = 1 > 0` and `V(E[σ_Z | O_Z]) = 1 > 0`;
3. Conditional variances vanish identically: `E[V(σ_X | O_X)] + E[V(σ_Z | O_Z)] = 0 < 2`. -/
theorem bell_state_control_breaks_reverse_bound :
    let ρ : MState (Fin 2 × Fin 2) := maxEntangledState (Fin 2)
    variance ρ.traceRight pauliX + variance ρ.traceRight pauliZ = 2 ∧
    varOfCondExp ρ pauliXPOVM pauliX = 1 ∧
    varOfCondExp ρ pauliZPOVM pauliZ = 1 ∧
    avgCondVar ρ pauliXPOVM pauliX + avgCondVar ρ pauliZPOVM pauliZ = 0 := by
  intro ρ
  -- Step 1: reduced states of `|Φ⁺⟩⟨Φ⁺|` are `I / 2`!
  have htrR : ρ.traceRight.m = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    change (∑ c : Fin 2, if i = c ∧ j = c then ((Fintype.card (Fin 2) : ℝ)⁻¹ : ℂ) else 0) = _
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  have htrL : ρ.traceLeft.m = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    change (∑ a : Fin 2, if a = i ∧ a = j then ((Fintype.card (Fin 2) : ℝ)⁻¹ : ℂ) else 0) = _
    rw [Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp
  have hexpX : expVal ρ.traceRight pauliX = 0 := by
    unfold expVal
    rw [HermitianMat.inner_eq_re_trace]
    change (pauliX.mat * ρ.traceRight.m).trace.re = 0
    rw [htrR]
    simp [pauliX, Matrix.trace, Fin.sum_univ_two]
  have hexpZ : expVal ρ.traceRight pauliZ = 0 := by
    unfold expVal
    rw [HermitianMat.inner_eq_re_trace]
    change (pauliZ.mat * ρ.traceRight.m).trace.re = 0
    rw [htrR]
    simp [pauliZ, Matrix.trace, Fin.sum_univ_two]
  have hXsq : pauliX.mat * pauliX.mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hZsq : pauliZ.mat * pauliZ.mat = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hvarX : variance ρ.traceRight pauliX = 1 := by
    rw [variance_eq_expVal_sq_sub_sq, hexpX, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    unfold expVal
    rw [HermitianMat.inner_eq_re_trace]
    change ((pauliX.mat * pauliX.mat) * ρ.traceRight.m).trace.re = 1
    rw [hXsq, one_mul, htrR]
    simp [Matrix.trace]
  have hvarZ : variance ρ.traceRight pauliZ = 1 := by
    rw [variance_eq_expVal_sq_sub_sq, hexpZ, zero_pow (by norm_num : 2 ≠ 0), sub_zero]
    unfold expVal
    rw [HermitianMat.inner_eq_re_trace]
    change ((pauliZ.mat * pauliZ.mat) * ρ.traceRight.m).trace.re = 1
    rw [hZsq, one_mul, htrR]
    simp [Matrix.trace]
  -- Step 2: compute `pauliXPOVM` and `pauliZPOVM` matrices explicitly, then `controlProb` and `condExp`
  have hPX_mat : ∀ j : Bool, (pauliXPOVM.mats j).mat =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (if j then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) • pauliX.mat := by
    intro j
    have hcoeff : ∀ (r : ℝ) (M : HermitianMat (Fin 2) ℂ), (r • M).mat = (r : ℂ) • M.mat := by
      intro r M; rfl
    have hadd : ∀ (A B : HermitianMat (Fin 2) ℂ), (A + B).mat = A.mat + B.mat := fun _ _ => rfl
    have hneg : ∀ (A : HermitianMat (Fin 2) ℂ), (-A).mat = -A.mat := fun _ => rfl
    cases j <;>
      simp only [pauliXPOVM, unbiasedQubitPOVM, binaryQubitPOVM, blochEffect, pauliDot,
        hadd, hcoeff, hneg, HermitianMat.mat_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero,
        zero_smul, add_zero, sub_zero, neg_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, Bool.false_eq_true, ↓reduceIte]
  have hPZ_mat : ∀ j : Bool, (pauliZPOVM.mats j).mat =
      (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (if j then -(1 / 2 : ℂ) else (1 / 2 : ℂ)) • pauliZ.mat := by
    intro j
    have hcoeff : ∀ (r : ℝ) (M : HermitianMat (Fin 2) ℂ), (r • M).mat = (r : ℂ) • M.mat := by
      intro r M; rfl
    have hadd : ∀ (A B : HermitianMat (Fin 2) ℂ), (A + B).mat = A.mat + B.mat := fun _ _ => rfl
    have hneg : ∀ (A : HermitianMat (Fin 2) ℂ), (-A).mat = -A.mat := fun _ => rfl
    cases j <;>
      simp only [pauliZPOVM, unbiasedQubitPOVM, binaryQubitPOVM, blochEffect, pauliDot,
        hadd, hcoeff, hneg, HermitianMat.mat_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, Pi.smul_apply, smul_eq_mul, mul_one, mul_zero,
        zero_smul, zero_add, add_zero, sub_zero, neg_smul, Complex.ofReal_div, Complex.ofReal_one,
        Complex.ofReal_ofNat, Bool.false_eq_true, ↓reduceIte]
  have hprob_X : ∀ j : Bool, controlProb ρ pauliXPOVM j = 1 / 2 := by
    intro j
    unfold controlProb
    rw [HermitianMat.inner_eq_re_trace]
    change ((pauliXPOVM.mats j).mat * ρ.traceLeft.m).trace.re = 1 / 2
    rw [hPX_mat j, htrL]
    cases j <;> (simp [pauliX, Matrix.trace, Fin.sum_univ_two]; norm_num)
  have hprob_Z : ∀ j : Bool, controlProb ρ pauliZPOVM j = 1 / 2 := by
    intro j
    unfold controlProb
    rw [HermitianMat.inner_eq_re_trace]
    change ((pauliZPOVM.mats j).mat * ρ.traceLeft.m).trace.re = 1 / 2
    rw [hPZ_mat j, htrL]
    cases j <;> (simp [pauliZ, Matrix.trace, Fin.sum_univ_two]; norm_num)
  have hjoint : ∀ (A B : HermitianMat (Fin 2) ℂ),
      ⟪A.kronecker B, ρ.M⟫ = (1 / 2) * (A.mat * B.mat.transpose).trace.re := by
    intro A B
    rw [HermitianMat.inner_eq_re_trace]
    change ((A.mat ⊗ₖ B.mat) * ρ.m).trace.re = _
    have htr_eq : ((A.mat ⊗ₖ B.mat) * ρ.m).trace = (1 / 2 : ℂ) * (A.mat * B.mat.transpose).trace := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Matrix.transpose_apply, Fintype.sum_prod_type]
      change (∑ a : Fin 2, ∑ b : Fin 2, ∑ a' : Fin 2, ∑ b' : Fin 2,
        (A.mat a a' * B.mat b b') *
          (if a' = b' ∧ a = b then ((Fintype.card (Fin 2) : ℝ)⁻¹ : ℂ) else 0)) = _
      simp only [Fin.sum_univ_two, Fintype.card_fin]
      norm_num
      ring
    rw [htr_eq, Complex.mul_re]
    norm_num
  have hXt : pauliX.mat.transpose = pauliX.mat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX]
  have hZt : pauliZ.mat.transpose = pauliZ.mat := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ]
  have htrX0 : pauliX.mat.trace = 0 := by simp [pauliX, Matrix.trace]
  have htrZ0 : pauliZ.mat.trace = 0 := by simp [pauliZ, Matrix.trace]
  have hcondX : ∀ j : Bool, condExp ρ pauliXPOVM pauliX j = if j then -1 else 1 := by
    intro j
    have hmul := controlProb_mul_condExp ρ pauliXPOVM pauliX j
    rw [hprob_X j, inner_steeredOp ρ pauliX (pauliXPOVM.nonneg j), hjoint] at hmul
    have htr : (pauliX.mat * (pauliXPOVM.mats j).mat.transpose).trace.re = if j then -1 else 1 := by
      rw [hPX_mat j, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_one, hXt, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        mul_one, hXsq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrX0]
      cases j <;> simp [Matrix.trace]
    rw [htr] at hmul
    linarith
  have hcondZ : ∀ j : Bool, condExp ρ pauliZPOVM pauliZ j = if j then -1 else 1 := by
    intro j
    have hmul := controlProb_mul_condExp ρ pauliZPOVM pauliZ j
    rw [hprob_Z j, inner_steeredOp ρ pauliZ (pauliZPOVM.nonneg j), hjoint] at hmul
    have htr : (pauliZ.mat * (pauliZPOVM.mats j).mat.transpose).trace.re = if j then -1 else 1 := by
      rw [hPZ_mat j, Matrix.transpose_add, Matrix.transpose_smul, Matrix.transpose_smul,
        Matrix.transpose_one, hZt, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
        mul_one, hZsq, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, htrZ0]
      cases j <;> simp [Matrix.trace]
    rw [htr] at hmul
    linarith
  have hctrlX : varOfCondExp ρ pauliXPOVM pauliX = 1 := by
    unfold varOfCondExp
    rw [Fintype.sum_bool, hprob_X true, hprob_X false, hcondX true, hcondX false, hexpX]
    norm_num
  have hctrlZ : varOfCondExp ρ pauliZPOVM pauliZ = 1 := by
    unfold varOfCondExp
    rw [Fintype.sum_bool, hprob_Z true, hprob_Z false, hcondZ true, hcondZ false, hexpZ]
    norm_num
  have htotX := eq17_law_of_total_variance ρ pauliXPOVM pauliX
  have htotZ := eq17_law_of_total_variance ρ pauliZPOVM pauliZ
  exact ⟨by linarith, hctrlX, hctrlZ, by linarith⟩

end QatlibQuantumInformation.Papers.ControlRevUR25
