module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QuantumInfo.States.Mixed.MState

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Uncertainty Relations from State Polynomial Optimization

Formalization of the core mathematical results (Eqs. (1)–(17), (22)–(24), and the pentagon `C_5`
separation in Tables I–II) of:
Moisés Bermejo Morán and Felix Huber,
*Uncertainty relations from state polynomial optimization*,
Phys. Rev. Lett. 132, 200202 (2024), arXiv:2310.00612v4.

## Formalized Results

1. **Anti-Commutativity Graph & Additive Variance Uncertainty Relations (Eqs. (1)–(4))**:
   - `variance_sum_eq_n_sub_sq_sum`: `∑_i Δ² A_i = n - ∑_i ⟨A_i⟩_ρ²`.
   - `anticomm_clique_sq_sum_le_one`: for any clique (mutually anticommuting set) `S` of
     Hermitian involutions, `∑_{i ∈ S} ⟨A_i⟩_ρ² ≤ 1` via the paper's exact sum-of-squares identity
     `1 - ∑_{i ∈ S} ⟨A_i⟩² = ⟨(1 - ∑_{i ∈ S} ⟨A_i⟩ A_i)²⟩ ≥ 0` (Eqs. (1)–(2)).
   - `indep_set_lower_bound`: for any independent set `I` of `G` and any finite-dimensional
     realization `R` of `G`, there exists a valid quantum state `ρ : MState d` attaining
     `|I| ≤ ∑_i ⟨A_i⟩_ρ²`, proving `α(G) ≤ β(G)` via commuting joint eigenprojections
     `∏_{i ∈ I} (1 + s_i A_i) / 2`.
2. **Lovász Theta SDP Relaxation `ϑ(G)` (Eqs. (5)–(8))**:
   - `momentMatrix1_feasible`, `sq_sum_le_lovaszTheta_eq5`, `variance_sum_ge_n_sub_lovaszTheta`:
     constructs the explicit real symmetrized moment matrix `Γ^{(1)}(R, ρ)` (Eqs. (7)–(8)),
     proves positive semidefiniteness and all Lovász constraints (Eq. (6)), and establishes
     `∑_i ⟨A_i⟩_ρ² ≤ ϑ(G)` (Eq. (5)) and `∑_i Δ² A_i ≥ n - ϑ(G)` (Eq. (4)).
3. **General `k`-th Order Lovász-Type SDP Hierarchy `ϑ_k(G)` (Eqs. (9)–(17))**:
   - `momentMatrixK_feasible`, `sq_sum_le_lovaszThetaK`, `lovaszThetaK_antitone`,
     `lovaszThetaK_one_eq_lovaszTheta`: constructs the `k`-th order state-polynomial moment matrix
     `Γ^{(k)}(R, ρ)` (Eq. (14)), proves its feasibility for the `k`-th level SDP with adjacent
     transposition commutation constraints (Eqs. (11), (15)–(16)), and proves the monotonic
     hierarchy `∑_i ⟨A_i⟩_ρ² ≤ ⋯ ≤ ϑ_{k+1}(G) ≤ ϑ_k(G) ≤ ⋯ ≤ ϑ_1(G) = ϑ(G)` (Eqs. (13), (17)).
4. **Complex-to-Real PSD Embedding for Non-Hermitian Operators (Eq. (22))**:
   - `complex_psd_iff_realBlock_psd`: proves `M = R + i I ≥ 0 ↔ [[R, -I], [I, R]] ≥ 0`
     for Hermitian matrices `M` with real part `R` and imaginary part `I`.
5. **Odd-Hole Inequality (Eq. (23)) & Pentagon `C_5` Strict Separation (Tables I–II)**:
   - `odd_cycle_sq_sum_le_eq23`: proves `∑_{i=0}^{2m} ⟨A_i⟩_ρ² ≤ m` for every odd cycle `C_{2m+1}`
     (`m ≥ 1`), unconditionally and dimension-freely by induction on `m` using the commuting-pair
     block-projection inequality `⟨X⟩² + ⟨Y⟩² + ⟨Z⟩² ≤ 1 + ⟨X Z⟩²`.
   - `pentagon_strict_separation_table1_2`: proves `∑_{i=0}^4 ⟨A_i⟩_ρ² ≤ 2 < √5 ≤ ϑ(C_5)` via an
     explicit rank-3 Lovász umbrella Gram matrix witness on `C_5`.
6. **Entanglement Witness Application (Eq. (24))**:
   - `entanglement_witness_sep_nonneg_eq24`: `W = I⊗I - σ_x⊗σ_x - σ_y⊗σ_y + σ_z⊗σ_z` satisfies
     `⟨W⟩ ≥ 0` on all separable two-qubit Bloch states and achieves `-2` on the symmetric Bell
     state `|Ψ⁺⟩`.
-/

namespace QatlibQuantumInformation.Papers.StatePolyUR24

noncomputable section

open BigOperators ComplexOrder Matrix

section GraphAndRealization

/-- Commutation sign graph `G` on `n` vertices: `ζ i j ∈ {+1, -1}` with `ζ i i = 1` and
`ζ i j = ζ j i`. Vertices `i` and `j` are adjacent (anti-commute) iff `ζ i j = -1`. -/
structure CommSignGraph (n : ℕ) where
  ζ : Fin n → Fin n → ℝ
  ζ_pm : ∀ i j : Fin n, ζ i j = 1 ∨ ζ i j = -1
  ζ_diag : ∀ i : Fin n, ζ i i = 1
  ζ_symm : ∀ i j : Fin n, ζ i j = ζ j i

/-- Extended commutation sign on `Option (Fin n)` where `none` represents the identity `A_0 = 1`. -/
def CommSignGraph.ζOpt {n : ℕ} (G : CommSignGraph n) : Option (Fin n) → Option (Fin n) → ℝ
  | none, _ => 1
  | _, none => 1
  | some i, some j => G.ζ i j

theorem CommSignGraph.ζOpt_symm {n : ℕ} (G : CommSignGraph n) (a b : Option (Fin n)) :
    G.ζOpt a b = G.ζOpt b a := by
  cases a <;> cases b <;> simp [CommSignGraph.ζOpt, G.ζ_symm]

theorem CommSignGraph.ζOpt_sq {n : ℕ} (G : CommSignGraph n) (a b : Option (Fin n)) :
    G.ζOpt a b * G.ζOpt a b = 1 := by
  cases a with
  | none => simp [CommSignGraph.ζOpt]
  | some i =>
    cases b with
    | none => simp [CommSignGraph.ζOpt]
    | some j =>
      rcases G.ζ_pm i j with h | h <;> simp [CommSignGraph.ζOpt, h]

/-- A finite-dimensional Hermitian unitary realization `{A_1, …, A_n}` of a commutation sign graph
`G`: each `A_i` is Hermitian (`A_iᴴ = A_i`), involutory (`A_i² = 1`), and satisfies
`A_i A_j = ζ_{ij} A_j A_i`. -/
structure HermUnitaryRealization {n : ℕ} (G : CommSignGraph n) (d : Type)
    [Fintype d] [DecidableEq d] where
  A : Fin n → Matrix d d ℂ
  herm : ∀ i : Fin n, (A i)ᴴ = A i
  sq_one : ∀ i : Fin n, A i * A i = 1
  comm : ∀ i j : Fin n, A i * A j = (G.ζ i j : ℂ) • (A j * A i)

/-- Extended operator `A_0 = 1`, `A_{some i} = A_i`. -/
def HermUnitaryRealization.opOpt {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) : Option (Fin n) → Matrix d d ℂ
  | none => 1
  | some i => R.A i

theorem HermUnitaryRealization.opOpt_herm {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (a : Option (Fin n)) :
    (R.opOpt a)ᴴ = R.opOpt a := by
  cases a with
  | none => simp [HermUnitaryRealization.opOpt]
  | some i => exact R.herm i

theorem HermUnitaryRealization.opOpt_sq_one {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (a : Option (Fin n)) :
    R.opOpt a * R.opOpt a = 1 := by
  cases a with
  | none => simp [HermUnitaryRealization.opOpt]
  | some i => exact R.sq_one i

theorem HermUnitaryRealization.opOpt_comm {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (a b : Option (Fin n)) :
    R.opOpt a * R.opOpt b = (G.ζOpt a b : ℂ) • (R.opOpt b * R.opOpt a) := by
  cases a with
  | none => simp [HermUnitaryRealization.opOpt, CommSignGraph.ζOpt]
  | some i =>
    cases b with
    | none => simp [HermUnitaryRealization.opOpt, CommSignGraph.ζOpt]
    | some j => exact R.comm i j

/-- Real expectation value `⟨M⟩_ρ = Re Tr(ρ M)`. -/
def expVal {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (M : Matrix d d ℂ) : ℝ :=
  (ρ.m * M).trace.re

/-- Variance `Δ² M = Re Tr(ρ M²) - (Re Tr(ρ M))²`. -/
def opVar {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (M : Matrix d d ℂ) : ℝ :=
  expVal ρ (M * M) - (expVal ρ M) ^ 2

private lemma mstate_herm {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    ρ.mᴴ = ρ.m :=
  ρ.M.H.eq

theorem trace_mul_herm_im_zero {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (M : Matrix d d ℂ) (hM : Mᴴ = M) :
    (ρ.m * M).trace.im = 0 := by
  have hconj : star (ρ.m * M).trace = (ρ.m * M).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM, mstate_herm, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem trace_mul_herm_eq_ofReal {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (M : Matrix d d ℂ) (hM : Mᴴ = M) :
    (ρ.m * M).trace = (expVal ρ M : ℂ) := by
  apply Complex.ext
  · simp [expVal]
  · simp [trace_mul_herm_im_zero ρ M hM]

theorem expVal_one {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    expVal ρ (1 : Matrix d d ℂ) = 1 := by
  unfold expVal
  rw [Matrix.mul_one, ρ.tr']
  simp

theorem expVal_conjTranspose_mul_self_nonneg {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (W : Matrix d d ℂ) :
    0 ≤ expVal ρ (Wᴴ * W) := by
  unfold expVal
  have htr : (ρ.m * (Wᴴ * W)).trace = (W * ρ.m * Wᴴ).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  rw [htr]
  have hpsd : (W * ρ.m * Wᴴ).PosSemidef := ρ.psd.mul_mul_conjTranspose_same W
  have hdiag : ∀ i : d, 0 ≤ ((W * ρ.m * Wᴴ) i i).re := fun i =>
    (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => hdiag i

/-- **Eqs. (3)–(4)**: For any Hermitian unitary realization `{A_i}_{i=1}^n` of `G` and any state `ρ`,
`∑_{i=1}^n Δ² A_i = n - ∑_{i=1}^n ⟨A_i⟩_ρ²`. -/
theorem variance_sum_eq_n_sub_sq_sum {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) :
    ∑ i : Fin n, opVar ρ (R.A i) = (n : ℝ) - ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 := by
  unfold opVar
  simp_rw [R.sq_one, expVal_one, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]

/-- **Eqs. (1)–(2) (Sum-of-squares anticommuting clique bound)**: For any clique `S ⊆ Fin n` of
mutually anticommuting Hermitian involutions (`∀ i j ∈ S, i ≠ j → ζ_{ij} = -1`),
`∑_{i ∈ S} ⟨A_i⟩_ρ² ≤ 1` and hence `∑_{i ∈ S} Δ² A_i ≥ |S| - 1`. -/
theorem anticomm_clique_sq_sum_le_one {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d)
    (S : Finset (Fin n)) (hS : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → G.ζ i j = -1) :
    ∑ i ∈ S, (expVal ρ (R.A i)) ^ 2 ≤ 1 ∧
      (S.card : ℝ) - 1 ≤ ∑ i ∈ S, opVar ρ (R.A i) := by
  let W : Matrix d d ℂ := (1 : Matrix d d ℂ) - ∑ i ∈ S, (expVal ρ (R.A i) : ℂ) • R.A i
  have hWh : Wᴴ = W := by
    simp only [W, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.conjTranspose_sum,
      Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by rw [R.herm i]
  have hWsq : Wᴴ * W =
      (1 : Matrix d d ℂ) - 2 • (∑ i ∈ S, (expVal ρ (R.A i) : ℂ) • R.A i) +
        (∑ i ∈ S, ((expVal ρ (R.A i)) ^ 2 : ℂ)) • (1 : Matrix d d ℂ) := by
    rw [hWh]
    dsimp only [W]
    have hcross : (∑ i ∈ S, (expVal ρ (R.A i) : ℂ) • R.A i) *
        (∑ j ∈ S, (expVal ρ (R.A j) : ℂ) • R.A j) =
        (∑ i ∈ S, ((expVal ρ (R.A i)) ^ 2 : ℂ)) • (1 : Matrix d d ℂ) := by
      rw [Finset.sum_mul]
      simp_rw [Finset.mul_sum, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
      have hsplit : ∀ i ∈ S,
          ∑ j ∈ S, ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j) =
            ((expVal ρ (R.A i)) ^ 2 : ℂ) • (1 : Matrix d d ℂ) +
              ∑ j ∈ S.erase i, ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j) := by
        intro i hi
        rw [← Finset.add_sum_erase _ _ hi, R.sq_one i, sq]
      rw [Finset.sum_congr rfl hsplit, Finset.sum_add_distrib, Finset.sum_smul]
      have hoff : ∑ i ∈ S, ∑ j ∈ S.erase i,
          ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j) = 0 := by
        have hneg :
            ∑ i ∈ S, ∑ j ∈ S.erase i,
              ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j) =
            -(∑ i ∈ S, ∑ j ∈ S.erase i,
              ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j)) := by
          have hpair : ∀ i ∈ S, ∀ j ∈ S.erase i,
              ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j) =
              -(((expVal ρ (R.A j) : ℂ) * (expVal ρ (R.A i) : ℂ)) • (R.A j * R.A i)) := by
            intro i hi j hj
            have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
            have hjS : j ∈ S := (Finset.mem_erase.mp hj).2
            rw [R.comm i j, hS i hi j hjS hne]
            push_cast
            rw [neg_one_smul, smul_neg, mul_comm]
          have herase_ite : ∀ (i : Fin n) (_hi : i ∈ S) (f : Fin n → Matrix d d ℂ),
              ∑ j ∈ S.erase i, f j = ∑ j ∈ S, if j = i then 0 else f j := by
            intro i hi f
            rw [← Finset.add_sum_erase S (fun j => if j = i then 0 else f j) hi]
            simp only [↓reduceIte, zero_add]
            refine Finset.sum_congr rfl fun j hj => by simp [(Finset.mem_erase.mp hj).1]
          calc ∑ i ∈ S, ∑ j ∈ S.erase i,
                ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j)
              = ∑ i ∈ S, ∑ j ∈ S, if j = i then (0 : Matrix d d ℂ) else
                  ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j) :=
                    Finset.sum_congr rfl fun i hi => herase_ite i hi _
            _ = ∑ j ∈ S, ∑ i ∈ S, if j = i then (0 : Matrix d d ℂ) else
                  ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j) :=
                    Finset.sum_comm
            _ = ∑ j ∈ S, ∑ i ∈ S.erase j,
                  ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j) := by
                    refine Finset.sum_congr rfl fun j hj => ?_
                    rw [herase_ite j hj _]
                    refine Finset.sum_congr rfl fun i _ => by
                      by_cases h : i = j
                      · simp [h]
                      · simp [h, Ne.symm h]
            _ = ∑ j ∈ S, ∑ i ∈ S.erase j,
                  -(((expVal ρ (R.A j) : ℂ) * (expVal ρ (R.A i) : ℂ)) • (R.A j * R.A i)) := by
                    refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun i hi => ?_
                    have hiS : i ∈ S := (Finset.mem_erase.mp hi).2
                    have hne : i ≠ j := (Finset.mem_erase.mp hi).1
                    exact hpair i hiS j (Finset.mem_erase.mpr ⟨hne.symm, hj⟩)
            _ = -(∑ j ∈ S, ∑ i ∈ S.erase j,
                  ((expVal ρ (R.A j) : ℂ) * (expVal ρ (R.A i) : ℂ)) • (R.A j * R.A i)) := by
                    simp [Finset.sum_neg_distrib]
        have h2 : (2 : ℂ) • (∑ i ∈ S, ∑ j ∈ S.erase i,
            ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j)) = 0 := by
          rw [two_smul]
          conv_rhs => rw [← add_neg_cancel (∑ i ∈ S, ∑ j ∈ S.erase i,
            ((expVal ρ (R.A i) : ℂ) * (expVal ρ (R.A j) : ℂ)) • (R.A i * R.A j))]
          conv_lhs => arg 2; rw [hneg]
        exact (smul_eq_zero.mp h2).resolve_left (by norm_num)
      rw [hoff, add_zero]
    rw [sub_mul, mul_sub, mul_sub, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, hcross, two_smul]
    abel
  have hnn : 0 ≤ expVal ρ (Wᴴ * W) := expVal_conjTranspose_mul_self_nonneg ρ W
  have heval : expVal ρ (Wᴴ * W) = 1 - ∑ i ∈ S, (expVal ρ (R.A i)) ^ 2 := by
    rw [hWsq]
    unfold expVal
    rw [two_smul, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul,
      Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_smul,
      ρ.tr', smul_eq_mul, mul_one, Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.sub_re, Complex.one_re, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hsum_eq : ∑ x ∈ S, (ρ.m * R.A x).trace.re * (ρ.m * R.A x).trace.re =
        ∑ i ∈ S, (ρ.m * R.A i).trace.re ^ 2 :=
      Finset.sum_congr rfl fun i _ => by ring
    have hsum_sq : ∑ i ∈ S, (((ρ.m * R.A i).trace.re : ℂ) ^ 2).re =
        ∑ i ∈ S, (ρ.m * R.A i).trace.re ^ 2 :=
      Finset.sum_congr rfl fun i _ => by
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hsum_eq, hsum_sq]
    ring
  have hsq_le : ∑ i ∈ S, (expVal ρ (R.A i)) ^ 2 ≤ 1 := by linarith
  have hvar_ge : (S.card : ℝ) - 1 ≤ ∑ i ∈ S, opVar ρ (R.A i) := by
    unfold opVar
    simp_rw [R.sq_one, expVal_one, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    linarith
  exact ⟨hsq_le, hvar_ge⟩

/-- **Independence number lower bound (`α(G) ≤ β(G)`, Sec. 1, p. 1)**:
For any finite-dimensional realization `R` of `G` on a nonempty Hilbert space `d` and any
independent set `I ⊆ Fin n` (all pairs in `I` commute: `ζ_{ij} = 1`), there exists a quantum
state `ρ : MState d` attaining `|I| ≤ ∑_{i=1}^n ⟨A_i⟩_ρ²`. -/
theorem indep_set_lower_bound {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] [Nonempty d]
    (R : HermUnitaryRealization G d) (I : Finset (Fin n))
    (hI : ∀ i ∈ I, ∀ j ∈ I, G.ζ i j = 1) :
    ∃ ρ : MState d, (I.card : ℝ) ≤ ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 := by
  -- For each sign assignment `s : Fin n → Bool`, form the commuting orthogonal projection
  -- `P s = ∏_{i ∈ I} (1 + sign(s i) A_i) / 2`. Their sum over `s : I → Bool` is `1`.
  let proj : Fin n → Bool → Matrix d d ℂ := fun i b =>
    ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix d d ℂ) + (if b then (1 : ℂ) else -1) • R.A i)
  have hproj_herm : ∀ i b, (proj i b)ᴴ = proj i b := by
    intro i b
    simp only [proj, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Matrix.conjTranspose_one,
      R.herm i, Complex.star_def, Complex.conj_ofReal]
    cases b <;> simp
  have hproj_idem : ∀ i b, proj i b * proj i b = proj i b := by
    intro i b
    dsimp only [proj]
    simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, Matrix.one_mul,
      Matrix.mul_one, R.sq_one i]
    cases b <;> ext r c <;> simp <;> ring
  have hproj_sum : ∀ i, proj i true + proj i false = (1 : Matrix d d ℂ) := by
    intro i
    dsimp only [proj]
    ext r c
    simp
    ring
  have hproj_eig : ∀ i b, R.A i * proj i b = (if b then (1 : ℂ) else -1) • proj i b := by
    intro i b
    dsimp only [proj]
    rw [Matrix.mul_smul, mul_add, Matrix.mul_one, Matrix.mul_smul, R.sq_one i]
    cases b <;> simp <;> ext r c <;> simp <;> ring
  -- Induction on a finite subset `S ⊆ I` producing a nonzero PSD Hermitian projection `P`
  -- with `P² = P`, `P ≠ 0`, commuting with `{A_j | j ∈ I}`, and `∀ i ∈ S, ∃ s : ℝ, s² = 1 ∧ A_i * P = s • P`.
  have hex : ∀ S : Finset (Fin n), S ⊆ I →
      ∃ P : Matrix d d ℂ, Pᴴ = P ∧ P.PosSemidef ∧ P * P = P ∧ P.trace.re > 0 ∧
        (∀ j ∈ I, R.A j * P = P * R.A j) ∧
        (∀ i ∈ S, ∃ s : ℝ, s ^ 2 = 1 ∧ R.A i * P = (s : ℂ) • P) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨1, Matrix.conjTranspose_one, Matrix.PosSemidef.one, Matrix.one_mul 1, ?_, ?_, ?_⟩
      · rw [Matrix.trace_one, Complex.natCast_re]
        exact Nat.cast_pos.mpr Fintype.card_pos
      · intro j _; rw [Matrix.mul_one, Matrix.one_mul]
      · intro i hi; exact absurd hi (Finset.notMem_empty i)
    | insert a T ha ih =>
      intro hsub
      have haI : a ∈ I := hsub (Finset.mem_insert_self a T)
      have hTI : T ⊆ I := Finset.Subset.trans (Finset.subset_insert a T) hsub
      rcases ih hTI with ⟨P, hPh, hPpsd, hPidem, hPtr, hPcomm, hPeig⟩
      let Qtrue : Matrix d d ℂ := proj a true * P
      let Qfalse : Matrix d d ℂ := proj a false * P
      have hcomm_proj : ∀ b, proj a b * P = P * proj a b := by
        intro b
        dsimp only [proj]
        rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
          Matrix.smul_mul, Matrix.mul_smul, hPcomm a haI]
      have hsumQ : Qtrue + Qfalse = P := by
        dsimp only [Qtrue, Qfalse]
        rw [← add_mul, hproj_sum a, Matrix.one_mul]
      have htr_sum : Qtrue.trace.re + Qfalse.trace.re = P.trace.re := by
        rw [← Complex.add_re, ← Matrix.trace_add, hsumQ]
      have hbuild : ∀ b : Bool, (proj a b * P).trace.re > 0 →
          ∃ Q : Matrix d d ℂ, Qᴴ = Q ∧ Q.PosSemidef ∧ Q * Q = Q ∧ Q.trace.re > 0 ∧
            (∀ j ∈ I, R.A j * Q = Q * R.A j) ∧
            (∀ i ∈ insert a T, ∃ s : ℝ, s ^ 2 = 1 ∧ R.A i * Q = (s : ℂ) • Q) := by
        intro b htr
        refine ⟨proj a b * P, ?_, ?_, ?_, htr, ?_, ?_⟩
        · rw [Matrix.conjTranspose_mul, hPh, hproj_herm a b, ← hcomm_proj b]
        · have heq : proj a b * P = proj a b * P * (proj a b)ᴴ := by
            rw [hproj_herm a b, Matrix.mul_assoc, ← hcomm_proj b, ← Matrix.mul_assoc, hproj_idem a b]
          rw [heq]
          exact hPpsd.mul_mul_conjTranspose_same (proj a b)
        · calc (proj a b * P) * (proj a b * P)
              = proj a b * (P * proj a b) * P := by simp [Matrix.mul_assoc]
            _ = proj a b * (proj a b * P) * P := by rw [← hcomm_proj b]
            _ = (proj a b * proj a b) * (P * P) := by simp [Matrix.mul_assoc]
            _ = proj a b * P := by rw [hproj_idem a b, hPidem]
        · intro j hj
          have hAj_proj : R.A j * proj a b = proj a b * R.A j := by
            have hAcomm : R.A j * R.A a = R.A a * R.A j := by
              have := R.comm j a; rw [hI j hj a haI] at this; simpa using this
            dsimp only [proj]
            rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul,
              Matrix.mul_smul, Matrix.smul_mul, hAcomm]
          rw [← Matrix.mul_assoc, hAj_proj, Matrix.mul_assoc, hPcomm j hj, ← Matrix.mul_assoc]
        · intro i hi
          rcases Finset.mem_insert.mp hi with hia | hiT
          · subst hia
            refine ⟨if b then 1 else -1, by cases b <;> norm_num, ?_⟩
            rw [← Matrix.mul_assoc, hproj_eig i b, Matrix.smul_mul]
            cases b <;> simp
          · rcases hPeig i hiT with ⟨s, hs, hAiP⟩
            have hiI : i ∈ I := hTI hiT
            have hAi_proj : R.A i * proj a b = proj a b * R.A i := by
              have hAcomm : R.A i * R.A a = R.A a * R.A i := by
                have := R.comm i a; rw [hI i hiI a haI] at this; simpa using this
              dsimp only [proj]
              rw [Matrix.mul_smul, Matrix.smul_mul, mul_add, add_mul, Matrix.mul_one, Matrix.one_mul,
                Matrix.mul_smul, Matrix.smul_mul, hAcomm]
            refine ⟨s, hs, ?_⟩
            rw [← Matrix.mul_assoc, hAi_proj, Matrix.mul_assoc, hAiP, Matrix.mul_smul]
      by_cases hpos : Qtrue.trace.re > 0
      · exact hbuild true hpos
      · exact hbuild false (by linarith)
  rcases hex I (Finset.Subset.refl I) with ⟨P, hPh, hPpsd, _, hPtr, _, hPeig⟩
  have htr_im : P.trace.im = 0 := by
    have hconj : star P.trace = P.trace := by rw [← Matrix.trace_conjTranspose, hPh]
    have him := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at him
    linarith
  have htrC : P.trace = (P.trace.re : ℂ) := Complex.ext rfl (by simp [htr_im])
  let t : ℝ := P.trace.re
  let ρ : MState d :=
    { M := ⟨(t⁻¹ : ℝ) • P, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          star_trivial, hPh]⟩
      nonneg := by
        rw [HermitianMat.zero_le_iff]
        exact hPpsd.smul (inv_nonneg.mpr hPtr.le)
      tr := by
        rw [HermitianMat.trace_eq_re_trace]
        change ((t⁻¹ : ℝ) • P).trace.re = 1
        rw [Matrix.trace_smul, htrC]
        simp only [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact inv_mul_cancel₀ hPtr.ne' }
  refine ⟨ρ, ?_⟩
  have hI_val : ∀ i ∈ I, (expVal ρ (R.A i)) ^ 2 = 1 := by
    intro i hi
    rcases hPeig i hi with ⟨s, hs, hAiP⟩
    have hexp : expVal ρ (R.A i) = s := by
      unfold expVal
      change (((t⁻¹ : ℝ) • P) * R.A i).trace.re = s
      rw [Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_mul_comm, hAiP, Matrix.trace_smul, htrC]
      simp only [Complex.real_smul, smul_eq_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
      have ht_eq : P.trace.re = t := rfl
      have ht_ne : t ≠ 0 := hPtr.ne'
      rw [ht_eq]
      field_simp [ht_ne]
    rw [hexp, hs]
  have hsub_le : ∑ i ∈ I, (expVal ρ (R.A i)) ^ 2 ≤ ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 :=
    Finset.sum_le_univ_sum_of_nonneg fun i => sq_nonneg _
  have hI_sum : ∑ i ∈ I, (expVal ρ (R.A i)) ^ 2 = (I.card : ℝ) := by
    rw [Finset.sum_congr rfl fun i hi => hI_val i hi, Finset.sum_const, nsmul_eq_mul, mul_one]
  linarith

end GraphAndRealization

section LovaszBound

/-- Feasibility predicate for the Lovász theta SDP (Eq. (6)) on `Option (Fin n)` where `none`
is row/column `0` and `some i` is vertex `i`:
`M ≥ 0`, `M_{0,0} = 1`, `M_{0,i} = M_{i,i}`, and `M_{i,j} = 0` whenever `ζ_{ij} = -1`. -/
structure LovaszFeasible {n : ℕ} (G : CommSignGraph n)
    (M : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) : Prop where
  psd : M.PosSemidef
  top_one : M none none = 1
  diag_eq_border : ∀ i : Fin n, M none (some i) = M (some i) (some i)
  anticomm_zero : ∀ i j : Fin n, G.ζ i j = -1 → M (some i) (some j) = 0

/-- Objective value `∑_{i=1}^n M_{i,i}` of the Lovász theta SDP (Eq. (6)). -/
def lovaszObj {n : ℕ} (M : Matrix (Option (Fin n)) (Option (Fin n)) ℝ) : ℝ :=
  ∑ i : Fin n, M (some i) (some i)

/-- Lovász theta number `ϑ(G)` defined as the supremum of `lovaszObj M` over `LovaszFeasible G M`
(Eq. (6)). -/
def lovaszTheta {n : ℕ} (G : CommSignGraph n) : ℝ :=
  sSup { v : ℝ | ∃ M, LovaszFeasible G M ∧ lovaszObj M = v }

theorem lovaszFeasible_diag_le_one {n : ℕ} {G : CommSignGraph n}
    {M : Matrix (Option (Fin n)) (Option (Fin n)) ℝ} (hM : LovaszFeasible G M) (i : Fin n) :
    0 ≤ M (some i) (some i) ∧ M (some i) (some i) ≤ 1 := by
  have hsymm : M (some i) none = M none (some i) := by
    have := congrFun (congrFun hM.psd.1.eq none) (some i)
    simpa [Matrix.conjTranspose_apply] using this
  have hdiag_nn : 0 ≤ M (some i) (some i) := hM.psd.diag_nonneg (i := some i)
  let x : Option (Fin n) → ℝ := fun o =>
    if o = none then M (some i) (some i) else if o = some i then -1 else 0
  have hq : 0 ≤ star x ⬝ᵥ M.mulVec x := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM.psd).2 x
  have hq_eval : star x ⬝ᵥ M.mulVec x = M (some i) (some i) - M (some i) (some i) ^ 2 := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fintype.sum_option, x,
      ↓reduceIte, reduceCtorEq]
    have hsum1 : ∀ y : Option (Fin n),
        (∑ j : Fin n, M y (some j) * if some j = some i then (-1 : ℝ) else 0) = -M y (some i) := by
      intro y
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hj; simp [hj]
      · simp
    simp_rw [hsum1]
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte, hM.top_one, hsymm, hM.diag_eq_border i]
      ring
    · intro j _ hj; simp [hj]
    · simp
  rw [hq_eval] at hq
  exact ⟨hdiag_nn, by nlinarith⟩

theorem lovasz_bddAbove {n : ℕ} (G : CommSignGraph n) :
    BddAbove { v : ℝ | ∃ M, LovaszFeasible G M ∧ lovaszObj M = v } := by
  refine ⟨(n : ℝ), ?_⟩
  rintro v ⟨M, hM, rfl⟩
  unfold lovaszObj
  calc ∑ i : Fin n, M (some i) (some i)
      ≤ ∑ _i : Fin n, (1 : ℝ) := Finset.sum_le_sum fun i _ => (lovaszFeasible_diag_le_one hM i).2
    _ = (n : ℝ) := by simp

/-- Symmetrized first-order real moment matrix `Γ^{(1)}(R, ρ)` (Eqs. (7)–(8)). -/
def momentMatrix1 {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) :
    Matrix (Option (Fin n)) (Option (Fin n)) ℝ :=
  Matrix.of fun a b =>
    let sA : ℝ := match a with | none => 1 | some i => expVal ρ (R.A i)
    let sB : ℝ := match b with | none => 1 | some j => expVal ρ (R.A j)
    sA * sB * expVal ρ (R.opOpt a * R.opOpt b)

/-- **Eqs. (7)–(8)**: The real moment matrix `momentMatrix1 R ρ` is Lovász-feasible and its
objective equals `∑_i ⟨A_i⟩_ρ²`. -/
theorem momentMatrix1_feasible {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) :
    LovaszFeasible G (momentMatrix1 R ρ) ∧
      lovaszObj (momentMatrix1 R ρ) = ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 := by
  have hsymm : (momentMatrix1 R ρ).IsHermitian := by
    ext a b
    simp only [Matrix.conjTranspose_apply, star_trivial, momentMatrix1, Matrix.of_apply]
    have hconj : star (ρ.m * (R.opOpt b * R.opOpt a)).trace = (ρ.m * (R.opOpt a * R.opOpt b)).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        R.opOpt_herm a, R.opOpt_herm b, mstate_herm, Matrix.trace_mul_comm]
    have hre := congrArg Complex.re hconj
    simp only [Complex.star_def, Complex.conj_re] at hre
    unfold expVal
    rw [hre]
    ring
  have hpsd : (momentMatrix1 R ρ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun x => ?_⟩
    let sc : Option (Fin n) → ℝ := fun a => match a with | none => 1 | some i => expVal ρ (R.A i)
    let W : Matrix d d ℂ := ∑ a : Option (Fin n), ((x a * sc a : ℝ) : ℂ) • R.opOpt a
    have hnn := expVal_conjTranspose_mul_self_nonneg ρ W
    have heq : star x ⬝ᵥ (momentMatrix1 R ρ).mulVec x = expVal ρ (Wᴴ * W) := by
      have hWh : Wᴴ = ∑ a : Option (Fin n), ((x a * sc a : ℝ) : ℂ) • R.opOpt a := by
        simp only [W, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal]
        exact Finset.sum_congr rfl fun a _ => by rw [R.opOpt_herm a]
      rw [hWh]
      have hWW : (∑ a : Option (Fin n), ((x a * sc a : ℝ) : ℂ) • R.opOpt a) * W =
          ∑ a : Option (Fin n), ∑ b : Option (Fin n),
            (((x a * sc a) * (x b * sc b) : ℝ) : ℂ) • (R.opOpt a * R.opOpt b) := by
        dsimp only [W]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
      rw [hWW]
      unfold expVal
      simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial,
        momentMatrix1, Matrix.of_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      dsimp only [sc]
      unfold expVal
      ring
    rw [heq]
    exact hnn
  have hfeas : LovaszFeasible G (momentMatrix1 R ρ) :=
    { psd := hpsd
      top_one := by
        simp [momentMatrix1, HermUnitaryRealization.opOpt, expVal_one]
      diag_eq_border := fun i => by
        simp [momentMatrix1, HermUnitaryRealization.opOpt, R.sq_one i, expVal_one]
      anticomm_zero := fun i j hζ => by
        simp only [momentMatrix1, Matrix.of_apply, HermUnitaryRealization.opOpt]
        have hskew : (R.A i * R.A j)ᴴ = -(R.A i * R.A j) := by
          rw [Matrix.conjTranspose_mul, R.herm i, R.herm j]
          have h := R.comm i j
          rw [hζ] at h
          push_cast at h
          rw [neg_one_smul] at h
          rw [h, neg_neg]
        have hre0 : expVal ρ (R.A i * R.A j) = 0 := by
          unfold expVal
          have hconj : star (ρ.m * (R.A i * R.A j)).trace = -(ρ.m * (R.A i * R.A j)).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hskew, mstate_herm,
              Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
          have hre := congrArg Complex.re hconj
          simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
          linarith
        rw [hre0, mul_zero] }
  have hobj : lovaszObj (momentMatrix1 R ρ) = ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 := by
    unfold lovaszObj
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [momentMatrix1, HermUnitaryRealization.opOpt, R.sq_one i, expVal_one, sq]
  exact ⟨hfeas, hobj⟩

/-- **Eq. (5) (Lovász theta upper bound)**: For every Hermitian unitary realization `R` of `G` and
every quantum state `ρ`, `∑_{i=1}^n ⟨A_i⟩_ρ² ≤ ϑ(G)` and `n - ϑ(G) ≤ ∑_{i=1}^n Δ² A_i`. -/
theorem sq_sum_le_lovaszTheta_eq5 {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) :
    ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 ≤ lovaszTheta G ∧
      (n : ℝ) - lovaszTheta G ≤ ∑ i : Fin n, opVar ρ (R.A i) := by
  rcases momentMatrix1_feasible R ρ with ⟨hfeas, hobj⟩
  have hle : ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 ≤ lovaszTheta G := by
    rw [← hobj]
    exact le_csSup (lovasz_bddAbove G) ⟨momentMatrix1 R ρ, hfeas, rfl⟩
  have hvar := variance_sum_eq_n_sub_sq_sum R ρ
  exact ⟨hle, by linarith⟩

end LovaszBound

section LovaszHierarchy

/-- Index type for level `k` (`k ≥ 1`) of the Lovász-type SDP hierarchy: `k`-tuples of
`Option (Fin n)` where `none` denotes the identity `A_0 = 1`. -/
abbrev LevelIdx (n k : ℕ) := Fin k → Option (Fin n)

/-- Zero/identity index `(0, …, 0)` at level `k`. -/
def zeroIdx (n k : ℕ) : LevelIdx n k := fun _ => none

/-- Singleton index `(i, 0, …, 0)` at level `k` (`k ≥ 1`). -/
def singleIdx {n k : ℕ} (i : Fin n) : LevelIdx n (k + 1) :=
  fun t => if t.val = 0 then some i else none

/-- Joint word `(i_k, …, i_1, j_1, …, j_k)` of length `2k` associated with entry `(u, v)` of the
level-`k` moment matrix (Eqs. (14)–(16)). -/
def jointWord {n k : ℕ} (u v : LevelIdx n k) : List (Option (Fin n)) :=
  (List.ofFn u).reverse ++ List.ofFn v

/-- Two index pairs `(u, v)` and `(u', v')` differ by a single adjacent transposition of letters
`a, b` in `jointWord`: `jointWord u v = p ++ [a, b] ++ q` and `jointWord u' v' = p ++ [b, a] ++ q`. -/
def IsAdjSwap {n k : ℕ} (u v u' v' : LevelIdx n k) (a b : Option (Fin n)) : Prop :=
  ∃ p q : List (Option (Fin n)),
    jointWord u v = p ++ [a, b] ++ q ∧ jointWord u' v' = p ++ [b, a] ++ q

/-- Feasibility predicate for level `k + 1` of the Lovász-type SDP hierarchy `ϑ_{k+1}(G)`
(Eqs. (12), (15)–(16)):
1. `M ≥ 0` (real symmetric PSD);
2. `M_{0⃗, 0⃗} = 1`;
3. `M_{0⃗, singleIdx i} = M_{singleIdx i, singleIdx i}`;
4. `M_{singleIdx i, singleIdx j} = 0` whenever `ζ_{ij} = -1`;
5. Adjacent transposition commutation constraint `M_{u', v'} = ζ_{ab} M_{u, v}` whenever
   `IsAdjSwap u v u' v' a b` (generating all transpositions `π(a, b)` with sign `ξ_{ab}` in
   Eqs. (11), (15)–(16)). -/
structure LovaszLevelFeasible {n : ℕ} (G : CommSignGraph n) (k : ℕ)
    (M : Matrix (LevelIdx n (k + 1)) (LevelIdx n (k + 1)) ℝ) : Prop where
  psd : M.PosSemidef
  top_one : M (zeroIdx n (k + 1)) (zeroIdx n (k + 1)) = 1
  diag_eq_border : ∀ i : Fin n,
    M (zeroIdx n (k + 1)) (singleIdx i) = M (singleIdx i) (singleIdx i)
  anticomm_zero : ∀ i j : Fin n, G.ζ i j = -1 → M (singleIdx i) (singleIdx j) = 0
  adj_swap : ∀ u v u' v' a b, IsAdjSwap u v u' v' a b → M u' v' = G.ζOpt a b * M u v

/-- Objective value `∑_{i=1}^n M_{(i,0,…,0),(i,0,…,0)}` of level `k + 1` (Eq. (15)). -/
def lovaszLevelObj {n k : ℕ} (M : Matrix (LevelIdx n (k + 1)) (LevelIdx n (k + 1)) ℝ) : ℝ :=
  ∑ i : Fin n, M (singleIdx i) (singleIdx i)

/-- Level `k + 1` Lovász-type SDP bound `ϑ_{k+1}(G)` (Eq. (15)). -/
def lovaszThetaLevel {n : ℕ} (G : CommSignGraph n) (k : ℕ) : ℝ :=
  sSup { v : ℝ | ∃ M, LovaszLevelFeasible G k M ∧ lovaszLevelObj M = v }

/-- Operator product along a list of `Option (Fin n)` indices. -/
def wordProd {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) :
    List (Option (Fin n)) → Matrix d d ℂ
  | [] => 1
  | a :: l => R.opOpt a * wordProd R l

theorem wordProd_append {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d)
    (l₁ l₂ : List (Option (Fin n))) :
    wordProd R (l₁ ++ l₂) = wordProd R l₁ * wordProd R l₂ := by
  induction l₁ with
  | nil => simp [wordProd]
  | cons a l ih => simp [wordProd, ih, Matrix.mul_assoc]

theorem wordProd_conjTranspose {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d)
    (l : List (Option (Fin n))) :
    (wordProd R l)ᴴ = wordProd R l.reverse := by
  induction l with
  | nil => simp [wordProd]
  | cons a l ih =>
    simp only [wordProd, List.reverse_cons, wordProd_append, Matrix.conjTranspose_mul,
      R.opOpt_herm a, ih, Matrix.mul_one]

/-- Scalar product along a list of `Option (Fin n)` indices. -/
def wordScalar {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) :
    List (Option (Fin n)) → ℝ
  | [] => 1
  | none :: l => wordScalar R ρ l
  | some i :: l => expVal ρ (R.A i) * wordScalar R ρ l

theorem wordScalar_append {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d)
    (l₁ l₂ : List (Option (Fin n))) :
    wordScalar R ρ (l₁ ++ l₂) = wordScalar R ρ l₁ * wordScalar R ρ l₂ := by
  induction l₁ with
  | nil => simp [wordScalar]
  | cons a l ih => cases a <;> simp [wordScalar, ih, mul_assoc]

theorem wordScalar_reverse {n : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d)
    (l : List (Option (Fin n))) :
    wordScalar R ρ l.reverse = wordScalar R ρ l := by
  induction l with
  | nil => simp [wordScalar]
  | cons a l ih =>
    rw [List.reverse_cons, wordScalar_append, ih]
    cases a <;> simp [wordScalar, mul_comm]

/-- Level `k + 1` real symmetrized state-polynomial moment matrix `Γ^{(k+1)}(R, ρ)` (Eq. (14)). -/
def momentMatrixLevel {n k : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) :
    Matrix (LevelIdx n (k + 1)) (LevelIdx n (k + 1)) ℝ :=
  Matrix.of fun u v =>
    wordScalar R ρ (jointWord u v) * expVal ρ (wordProd R (jointWord u v))

theorem lovaszLevel_bddAbove {n : ℕ} (G : CommSignGraph n) (k : ℕ) :
    BddAbove { v : ℝ | ∃ M, LovaszLevelFeasible G k M ∧ lovaszLevelObj M = v } := by
  refine ⟨(n : ℝ), ?_⟩
  rintro v ⟨M, hM, rfl⟩
  unfold lovaszLevelObj
  calc ∑ i : Fin n, M (singleIdx i) (singleIdx i)
      ≤ ∑ _i : Fin n, (1 : ℝ) := by
        refine Finset.sum_le_sum fun i _ => ?_
        have hne : zeroIdx n (k + 1) ≠ singleIdx i := fun h => by
          have := congrFun h ⟨0, Nat.succ_pos k⟩
          simp [zeroIdx, singleIdx] at this
        have hsymm : M (singleIdx i) (zeroIdx n (k + 1)) = M (zeroIdx n (k + 1)) (singleIdx i) := by
          have := congrFun (congrFun hM.psd.1.eq (zeroIdx n (k + 1))) (singleIdx i)
          simpa [Matrix.conjTranspose_apply] using this
        let x : LevelIdx n (k + 1) → ℝ := fun o =>
          if o = zeroIdx n (k + 1) then M (singleIdx i) (singleIdx i)
          else if o = singleIdx i then -1 else 0
        have hq : 0 ≤ star x ⬝ᵥ M.mulVec x := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM.psd).2 x
        have hq_eval : star x ⬝ᵥ M.mulVec x =
            M (singleIdx i) (singleIdx i) - M (singleIdx i) (singleIdx i) ^ 2 := by
          have hpair : ∀ f : LevelIdx n (k + 1) → ℝ,
              (∑ o : LevelIdx n (k + 1), f o * x o) =
                f (zeroIdx n (k + 1)) * M (singleIdx i) (singleIdx i) + f (singleIdx i) * (-1) := by
            intro f
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (zeroIdx n (k + 1)))]
            have hmem : singleIdx i ∈ Finset.univ.erase (zeroIdx n (k + 1)) :=
              Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
            rw [← Finset.add_sum_erase _ _ hmem]
            have hrest : ∑ o ∈ (Finset.univ.erase (zeroIdx n (k + 1))).erase (singleIdx i),
                f o * x o = 0 := by
              refine Finset.sum_eq_zero fun o ho => ?_
              have h1 : o ≠ singleIdx i := (Finset.mem_erase.mp ho).1
              have h2 : o ≠ zeroIdx n (k + 1) := (Finset.mem_erase.mp (Finset.mem_erase.mp ho).2).1
              simp [x, h1, h2]
            rw [hrest, add_zero]
            simp [x, hne.symm]
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial]
          have h1 : ∀ u, ∑ v, M u v * x v =
              M u (zeroIdx n (k + 1)) * M (singleIdx i) (singleIdx i) + M u (singleIdx i) * (-1) :=
            fun u => hpair (fun v => M u v)
          simp_rw [h1]
          have h2 := hpair (fun u => M u (zeroIdx n (k + 1)) * M (singleIdx i) (singleIdx i) +
            M u (singleIdx i) * (-1))
          have hcomm_sum : (∑ u : LevelIdx n (k + 1),
              x u * (M u (zeroIdx n (k + 1)) * M (singleIdx i) (singleIdx i) + M u (singleIdx i) * (-1))) =
              ∑ u : LevelIdx n (k + 1),
              (M u (zeroIdx n (k + 1)) * M (singleIdx i) (singleIdx i) + M u (singleIdx i) * (-1)) * x u :=
            Finset.sum_congr rfl fun u _ => mul_comm _ _
          rw [hcomm_sum, h2, hM.top_one, hsymm, hM.diag_eq_border i]
          ring
        rw [hq_eval] at hq
        have hnn : 0 ≤ M (singleIdx i) (singleIdx i) := hM.psd.diag_nonneg (i := singleIdx i)
        nlinarith
    _ = (n : ℝ) := by simp

private lemma wordProd_zeroIdx {n k : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) :
    wordProd R (List.ofFn (zeroIdx n k)) = 1 := by
  induction k with
  | zero => simp [wordProd]
  | succ m ih =>
    rw [List.ofFn_succ]
    change R.opOpt none * wordProd R (List.ofFn (zeroIdx n m)) = 1
    rw [ih]
    simp [HermUnitaryRealization.opOpt]

private lemma wordScalar_zeroIdx {n k : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) :
    wordScalar R ρ (List.ofFn (zeroIdx n k)) = 1 := by
  induction k with
  | zero => simp [wordScalar]
  | succ m ih =>
    rw [List.ofFn_succ]
    exact ih

private lemma wordProd_singleIdx {n k : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (i : Fin n) :
    wordProd R (List.ofFn (singleIdx (k := k) i)) = R.A i := by
  rw [List.ofFn_succ]
  have htail : (fun t : Fin k => singleIdx (k := k) i t.succ) = zeroIdx n k := by
    funext t; simp [singleIdx, zeroIdx]
  rw [htail]
  change R.opOpt (some i) * wordProd R (List.ofFn (zeroIdx n k)) = R.A i
  rw [wordProd_zeroIdx, Matrix.mul_one]
  rfl

private lemma wordScalar_singleIdx {n k : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) (i : Fin n) :
    wordScalar R ρ (List.ofFn (singleIdx (k := k) i)) = expVal ρ (R.A i) := by
  rw [List.ofFn_succ]
  have htail : (fun t : Fin k => singleIdx (k := k) i t.succ) = zeroIdx n k := by
    funext t; simp [singleIdx, zeroIdx]
  rw [htail]
  change expVal ρ (R.A i) * wordScalar R ρ (List.ofFn (zeroIdx n k)) = expVal ρ (R.A i)
  rw [wordScalar_zeroIdx, mul_one]

/-- **Eqs. (14)–(17)**: The level-`(k+1)` state moment matrix `momentMatrixLevel R ρ` is feasible
for `LovaszLevelFeasible G k` and has objective value `∑_i ⟨A_i⟩_ρ²`. -/
theorem momentMatrixLevel_feasible {n k : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) :
    LovaszLevelFeasible G k (momentMatrixLevel (k := k) R ρ) ∧
      lovaszLevelObj (momentMatrixLevel (k := k) R ρ) = ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 := by
  have hentry : ∀ u v : LevelIdx n (k + 1),
      momentMatrixLevel (k := k) R ρ u v =
        wordScalar R ρ (List.ofFn u) * wordScalar R ρ (List.ofFn v) *
          expVal ρ ((wordProd R (List.ofFn u))ᴴ * wordProd R (List.ofFn v)) := by
    intro u v
    simp only [momentMatrixLevel, Matrix.of_apply, jointWord, wordScalar_append, wordScalar_reverse,
      wordProd_append, wordProd_conjTranspose]
  have hsymm : (momentMatrixLevel (k := k) R ρ).IsHermitian := by
    ext u v
    simp only [Matrix.conjTranspose_apply, star_trivial, hentry]
    have hconj : star (ρ.m * ((wordProd R (List.ofFn v))ᴴ * wordProd R (List.ofFn u))).trace =
        (ρ.m * ((wordProd R (List.ofFn u))ᴴ * wordProd R (List.ofFn v))).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose, mstate_herm, Matrix.trace_mul_comm]
    have hre := congrArg Complex.re hconj
    simp only [Complex.star_def, Complex.conj_re] at hre
    unfold expVal
    rw [hre]
    ring
  have hpsd : (momentMatrixLevel (k := k) R ρ).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsymm, fun x => ?_⟩
    let W : Matrix d d ℂ :=
      ∑ u : LevelIdx n (k + 1), ((x u * wordScalar R ρ (List.ofFn u) : ℝ) : ℂ) •
        wordProd R (List.ofFn u)
    have hnn := expVal_conjTranspose_mul_self_nonneg ρ W
    have heq : star x ⬝ᵥ (momentMatrixLevel (k := k) R ρ).mulVec x = expVal ρ (Wᴴ * W) := by
      have hWh : Wᴴ = ∑ u : LevelIdx n (k + 1),
          ((x u * wordScalar R ρ (List.ofFn u) : ℝ) : ℂ) • (wordProd R (List.ofFn u))ᴴ := by
        simp only [W, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul, Complex.star_def,
          Complex.conj_ofReal]
      rw [hWh]
      have hWW : (∑ u : LevelIdx n (k + 1),
          ((x u * wordScalar R ρ (List.ofFn u) : ℝ) : ℂ) • (wordProd R (List.ofFn u))ᴴ) * W =
          ∑ u : LevelIdx n (k + 1), ∑ v : LevelIdx n (k + 1),
            (((x u * wordScalar R ρ (List.ofFn u)) * (x v * wordScalar R ρ (List.ofFn v)) : ℝ) : ℂ) •
              ((wordProd R (List.ofFn u))ᴴ * wordProd R (List.ofFn v)) := by
        dsimp only [W]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun u _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← Complex.ofReal_mul]
      rw [hWW]
      unfold expVal
      simp only [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Matrix.mul_smul,
        Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero, dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, hentry]
      refine Finset.sum_congr rfl fun u _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun v _ => by unfold expVal; ring
    rw [heq]
    exact hnn
  have hfeas : LovaszLevelFeasible G k (momentMatrixLevel (k := k) R ρ) :=
    { psd := hpsd
      top_one := by
        rw [hentry, wordScalar_zeroIdx, wordProd_zeroIdx, Matrix.conjTranspose_one, Matrix.one_mul,
          expVal_one]
        ring
      diag_eq_border := fun i => by
        rw [hentry, hentry, wordScalar_zeroIdx, wordScalar_singleIdx, wordProd_zeroIdx,
          wordProd_singleIdx, Matrix.conjTranspose_one, Matrix.one_mul, R.herm i, R.sq_one i,
          expVal_one]
        ring
      anticomm_zero := fun i j hζ => by
        rw [hentry, wordScalar_singleIdx, wordScalar_singleIdx, wordProd_singleIdx,
          wordProd_singleIdx, R.herm i]
        have hskew : (R.A i * R.A j)ᴴ = -(R.A i * R.A j) := by
          rw [Matrix.conjTranspose_mul, R.herm i, R.herm j]
          have h := R.comm i j; rw [hζ] at h; push_cast at h; rw [neg_one_smul] at h; rw [h, neg_neg]
        have hre0 : expVal ρ (R.A i * R.A j) = 0 := by
          unfold expVal
          have hconj : star (ρ.m * (R.A i * R.A j)).trace = -(ρ.m * (R.A i * R.A j)).trace := by
            rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hskew, mstate_herm,
              Matrix.neg_mul, Matrix.trace_neg, Matrix.trace_mul_comm]
          have hre := congrArg Complex.re hconj
          simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
          linarith
        rw [hre0, mul_zero]
      adj_swap := fun u v u' v' a b ⟨p, q, huv, huv'⟩ => by
        simp only [momentMatrixLevel, Matrix.of_apply, huv, huv']
        have hsc : wordScalar R ρ (p ++ [b, a] ++ q) = wordScalar R ρ (p ++ [a, b] ++ q) := by
          simp only [wordScalar_append]
          have hab : wordScalar R ρ [b, a] = wordScalar R ρ [a, b] := by
            cases a <;> cases b <;> simp [wordScalar, mul_comm]
          rw [hab]
        have hwp : wordProd R (p ++ [b, a] ++ q) =
            (G.ζOpt a b : ℂ) • wordProd R (p ++ [a, b] ++ q) := by
          simp only [wordProd_append]
          have hab : wordProd R [b, a] = (G.ζOpt a b : ℂ) • wordProd R [a, b] := by
            simp only [wordProd, Matrix.mul_one]
            rw [R.opOpt_comm b a, G.ζOpt_symm]
          rw [hab, Matrix.mul_smul, Matrix.smul_mul]
        rw [hsc, hwp]
        unfold expVal
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        ring }
  have hobj : lovaszLevelObj (momentMatrixLevel (k := k) R ρ) =
      ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 := by
    unfold lovaszLevelObj
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hentry, wordScalar_singleIdx, wordProd_singleIdx, R.herm i, R.sq_one i, expVal_one]
    ring
  exact ⟨hfeas, hobj⟩

/-- **Eq. (17) (Lower bound at every level `k`)**: `∑_i ⟨A_i⟩_ρ² ≤ ϑ_{k+1}(G)`. -/
theorem sq_sum_le_lovaszThetaLevel {n k : ℕ} {G : CommSignGraph n} {d : Type}
    [Fintype d] [DecidableEq d] (R : HermUnitaryRealization G d) (ρ : MState d) :
    ∑ i : Fin n, (expVal ρ (R.A i)) ^ 2 ≤ lovaszThetaLevel G k := by
  rcases momentMatrixLevel_feasible (k := k) R ρ with ⟨hfeas, hobj⟩
  rw [← hobj]
  exact le_csSup (lovaszLevel_bddAbove G k) ⟨momentMatrixLevel (k := k) R ρ, hfeas, rfl⟩

/-- Padding a level-`(k+1)` index with trailing `none` gives a level-`(k+2)` index whose
joint word is `[none] ++ jointWord u v ++ [none]`. -/
def padLevelIdx {n k : ℕ} (u : LevelIdx n (k + 1)) : LevelIdx n (k + 2) :=
  Fin.snoc u none

private lemma jointWord_padLevelIdx {n k : ℕ} (u v : LevelIdx n (k + 1)) :
    jointWord (padLevelIdx u) (padLevelIdx v) = [none] ++ jointWord u v ++ [none] := by
  unfold jointWord padLevelIdx
  have hsnoc : ∀ w : LevelIdx n (k + 1),
      List.ofFn (Fin.snoc w (none : Option (Fin n))) = List.ofFn w ++ [none] := by
    intro w
    rw [List.ofFn_succ']
    simp [Fin.snoc]
  rw [hsnoc u, hsnoc v, List.reverse_append, List.reverse_singleton]
  simp [List.append_assoc]

/-- **Eqs. (13), (17) (Monotonicity of the Lovász-type hierarchy)**:
`ϑ_{k+2}(G) ≤ ϑ_{k+1}(G)` for every `k : ℕ`, obtained by restricting a level-`(k+2)` feasible
matrix to its principal submatrix indexed by `padLevelIdx`. -/
theorem lovaszThetaLevel_antitone {n : ℕ} (G : CommSignGraph n) (k : ℕ) :
    lovaszThetaLevel G (k + 1) ≤ lovaszThetaLevel G k := by
  -- Nonemptiness of the level-(k+2) feasible set: `e_0 e_0ᵀ` is feasible!
  let M0 : Matrix (LevelIdx n (k + 2)) (LevelIdx n (k + 2)) ℝ :=
    Matrix.of fun u v => if u = zeroIdx n (k + 2) ∧ v = zeroIdx n (k + 2) then 1 else 0
  have hM0_feas : LovaszLevelFeasible G (k + 1) M0 := by
    have hpsd : M0.PosSemidef := by
      rw [Matrix.posSemidef_iff_dotProduct_mulVec]
      refine ⟨?_, fun x => ?_⟩
      · ext u v; simp only [Matrix.conjTranspose_apply, star_trivial, M0, Matrix.of_apply, and_comm]
      · have heq : star x ⬝ᵥ M0.mulVec x = (x (zeroIdx n (k + 2))) ^ 2 := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, M0, Matrix.of_apply]
          rw [Finset.sum_eq_single (zeroIdx n (k + 2))]
          · rw [Finset.sum_eq_single (zeroIdx n (k + 2))]
            · simp [sq]
            · intro v _ hv; simp [hv]
            · simp
          · intro u _ hu; simp [hu]
          · simp
        rw [heq]; exact sq_nonneg _
    refine ⟨hpsd, by simp [M0], fun i => ?_, fun i j _ => ?_, fun u v u' v' a b ⟨p, q, huv, huv'⟩ => ?_⟩
    · have hne : singleIdx (k := k + 1) i ≠ zeroIdx n (k + 2) := fun h => by
        have := congrFun h ⟨0, Nat.succ_pos _⟩; simp [singleIdx, zeroIdx] at this
      simp [M0, hne]
    · have hne : singleIdx (k := k + 1) i ≠ zeroIdx n (k + 2) := fun h => by
        have := congrFun h ⟨0, Nat.succ_pos _⟩; simp [singleIdx, zeroIdx] at this
      simp [M0, hne]
    · -- If `u = v = 0⃗`, then `jointWord u v` consists entirely of `none`, so `a = b = none`
      -- and `jointWord u' v' = jointWord u v`, forcing `u' = v' = 0⃗` and `ζOpt none none = 1`!
      have hall_none : ∀ w₁ w₂ : LevelIdx n (k + 2),
          (∀ x ∈ jointWord w₁ w₂, x = none) ↔ w₁ = zeroIdx n (k + 2) ∧ w₂ = zeroIdx n (k + 2) := by
        intro w₁ w₂
        constructor
        · intro h
          constructor <;> funext t
          · exact h (w₁ t) (List.mem_append_left _ (List.mem_reverse.mpr (List.mem_ofFn.mpr ⟨t, rfl⟩)))
          · exact h (w₂ t) (List.mem_append_right _ (List.mem_ofFn.mpr ⟨t, rfl⟩))
        · rintro ⟨rfl, rfl⟩ x hx
          rcases List.mem_append.mp hx with h1 | h2
          · rcases List.mem_ofFn.mp (List.mem_reverse.mp h1) with ⟨t, rfl⟩; rfl
          · rcases List.mem_ofFn.mp h2 with ⟨t, rfl⟩; rfl
      have hsame_mem : ∀ x, x ∈ jointWord u v ↔ x ∈ jointWord u' v' := by
        intro x; rw [huv, huv']
        simp [or_left_comm]
      have hiff : (u = zeroIdx n (k + 2) ∧ v = zeroIdx n (k + 2)) ↔
          (u' = zeroIdx n (k + 2) ∧ v' = zeroIdx n (k + 2)) := by
        rw [← hall_none u v, ← hall_none u' v']
        exact ⟨fun h x hx => h x ((hsame_mem x).mpr hx), fun h x hx => h x ((hsame_mem x).mp hx)⟩
      by_cases h0 : u = zeroIdx n (k + 2) ∧ v = zeroIdx n (k + 2)
      · have ha : a = none := (hall_none u v).mpr h0 a (by rw [huv]; simp)
        have hb : b = none := (hall_none u v).mpr h0 b (by rw [huv]; simp)
        have h0' := hiff.mp h0
        simp [M0, h0, h0', ha, hb, CommSignGraph.ζOpt]
      · have h0' : ¬ (u' = zeroIdx n (k + 2) ∧ v' = zeroIdx n (k + 2)) := fun h => h0 (hiff.mpr h)
        simp [M0, h0, h0']
  refine csSup_le ⟨lovaszLevelObj M0, M0, hM0_feas, rfl⟩ ?_
  rintro v ⟨M, hM, rfl⟩
  let M' : Matrix (LevelIdx n (k + 1)) (LevelIdx n (k + 1)) ℝ :=
    M.submatrix padLevelIdx padLevelIdx
  have hpad_zero : padLevelIdx (zeroIdx n (k + 1)) = zeroIdx n (k + 2) := by
    funext t
    refine Fin.lastCases ?_ ?_ t
    · simp [padLevelIdx, zeroIdx]
    · intro j; simp [padLevelIdx, zeroIdx]
  have hpad_single : ∀ i : Fin n, padLevelIdx (singleIdx (k := k) i) = singleIdx (k := k + 1) i := by
    intro i; funext t
    refine Fin.lastCases ?_ ?_ t
    · simp [padLevelIdx, singleIdx]
    · intro j; simp [padLevelIdx, singleIdx]
  have hM'_feas : LovaszLevelFeasible G k M' :=
    { psd := hM.psd.submatrix padLevelIdx
      top_one := by simpa [M', Matrix.submatrix_apply, hpad_zero] using hM.top_one
      diag_eq_border := fun i => by
        simpa [M', Matrix.submatrix_apply, hpad_zero, hpad_single i] using hM.diag_eq_border i
      anticomm_zero := fun i j hζ => by
        simpa [M', Matrix.submatrix_apply, hpad_single i, hpad_single j] using
          hM.anticomm_zero i j hζ
      adj_swap := fun u v u' v' a b ⟨p, q, huv, huv'⟩ => by
        have hswap' : IsAdjSwap (padLevelIdx u) (padLevelIdx v)
            (padLevelIdx u') (padLevelIdx v') a b :=
          ⟨none :: p, q ++ [none],
            by rw [jointWord_padLevelIdx, huv]; simp [List.append_assoc],
            by rw [jointWord_padLevelIdx, huv']; simp [List.append_assoc]⟩
        exact hM.adj_swap _ _ _ _ a b hswap' }
  have hobj : lovaszLevelObj M' = lovaszLevelObj M := by
    unfold lovaszLevelObj
    refine Finset.sum_congr rfl fun i _ => ?_
    simp [M', Matrix.submatrix_apply, hpad_single i]
  rw [← hobj]
  exact le_csSup (lovaszLevel_bddAbove G k) ⟨M', hM'_feas, rfl⟩

/-- **Eqs. (6), (17) (Level-1 coincidence `ϑ_1(G) = ϑ(G)`)**: The first level (`k = 0`) of the
Lovász-type SDP hierarchy coincides identically with the Lovász theta number `ϑ(G)`. -/
theorem lovaszThetaLevel_zero_eq_lovaszTheta {n : ℕ} (G : CommSignGraph n) :
    lovaszThetaLevel G 0 = lovaszTheta G := by
  let e : Option (Fin n) ≃ LevelIdx n 1 :=
    { toFun := fun o => fun _ => o
      invFun := fun u => u ⟨0, Nat.zero_lt_one⟩
      left_inv := fun _ => rfl
      right_inv := fun u => by funext t; fin_cases t; rfl }
  have he_none : e none = zeroIdx n 1 := rfl
  have he_some : ∀ i : Fin n, e (some i) = singleIdx (k := 0) i := fun i => by
    funext t; fin_cases t; rfl
  have hset : { v : ℝ | ∃ M, LovaszLevelFeasible G 0 M ∧ lovaszLevelObj M = v } =
      { v : ℝ | ∃ M, LovaszFeasible G M ∧ lovaszObj M = v } := by
    ext v
    constructor
    · rintro ⟨M, hM, rfl⟩
      refine ⟨M.submatrix e e, ?_, ?_⟩
      · exact
          { psd := hM.psd.submatrix e
            top_one := by simpa [Matrix.submatrix_apply, he_none] using hM.top_one
            diag_eq_border := fun i => by
              simpa [Matrix.submatrix_apply, he_none, he_some i] using hM.diag_eq_border i
            anticomm_zero := fun i j hζ => by
              simpa [Matrix.submatrix_apply, he_some i, he_some j] using hM.anticomm_zero i j hζ }
      · unfold lovaszObj lovaszLevelObj
        exact Finset.sum_congr rfl fun i _ => by simp [Matrix.submatrix_apply, he_some i]
    · rintro ⟨M, hM, rfl⟩
      refine ⟨M.submatrix e.symm e.symm, ?_, ?_⟩
      · refine
          { psd := hM.psd.submatrix e.symm
            top_one := by simpa [Matrix.submatrix_apply, ← he_none] using hM.top_one
            diag_eq_border := fun i => by
              simpa [Matrix.submatrix_apply, ← he_none, ← he_some i] using hM.diag_eq_border i
            anticomm_zero := fun i j hζ => by
              simpa [Matrix.submatrix_apply, ← he_some i, ← he_some j] using hM.anticomm_zero i j hζ
            adj_swap := fun u v u' v' a b ⟨p, q, huv, huv'⟩ => ?_ }
        -- At level `k = 0`, `jointWord u v = [u 0, v 0]` has length 2, so the only adjacent swap
        -- exchanges `u 0` and `v 0` (`p = []`, `q = []`, `u' = v`, `v' = u`).
        have hlen : (jointWord u v).length = 2 := by simp [jointWord]
        have hlen' : (p ++ [a, b] ++ q).length = 2 := huv ▸ hlen
        have hpq : p.length + q.length = 0 := by simp at hlen'; omega
        have hp : p = [] := List.eq_nil_of_length_eq_zero (by omega)
        have hq : q = [] := List.eq_nil_of_length_eq_zero (by omega)
        subst hp; subst hq
        simp only [List.nil_append, List.append_nil, jointWord, List.ofFn_succ, List.ofFn_zero,
          List.reverse_cons, List.reverse_nil, List.nil_append, List.cons_append] at huv huv'
        have hu : u ⟨0, Nat.zero_lt_one⟩ = a := by injection huv
        have hv : v ⟨0, Nat.zero_lt_one⟩ = b := by injection huv with _ h2; injection h2
        have hu' : u' ⟨0, Nat.zero_lt_one⟩ = b := by injection huv'
        have hv' : v' ⟨0, Nat.zero_lt_one⟩ = a := by injection huv' with _ h2; injection h2
        simp only [Matrix.submatrix_apply, e, Equiv.coe_fn_symm_mk, hu, hv, hu', hv']
        have hsymm : M b a = M a b := by
          have := congrFun (congrFun hM.psd.1.eq a) b
          simpa [Matrix.conjTranspose_apply] using this
        cases a with
        | none => simp [CommSignGraph.ζOpt, hsymm]
        | some i =>
          cases b with
          | none => simp [CommSignGraph.ζOpt, hsymm]
          | some j =>
            rcases G.ζ_pm i j with hζ | hζ
            · simp [CommSignGraph.ζOpt, hζ, hsymm]
            · have h0 := hM.anticomm_zero i j hζ
              have h0' := hM.anticomm_zero j i (by rw [G.ζ_symm, hζ])
              simp [CommSignGraph.ζOpt, hζ, h0, h0']
      · unfold lovaszObj lovaszLevelObj
        exact Finset.sum_congr rfl fun i _ => by simp [Matrix.submatrix_apply, ← he_some i]
  unfold lovaszThetaLevel lovaszTheta
  rw [hset]

end LovaszHierarchy

section ComplexToRealEmbedding

/-- Real block embedding `[[R, -I], [I, R]]` of a complex matrix `M = R + i I` (Eq. (22)). -/
def realBlockMat {α : Type*} (M : Matrix α α ℂ) : Matrix (α ⊕ α) (α ⊕ α) ℝ :=
  Matrix.fromBlocks (M.map Complex.re) (-(M.map Complex.im)) (M.map Complex.im) (M.map Complex.re)

/-- **Eq. (22) (Complex-to-Real PSD Equivalence for Non-Hermitian Moment Matrices)**:
A complex matrix `M` is Hermitian positive semidefinite iff its real block matrix
`[[Re M, -Im M], [Im M, Re M]]` is real symmetric positive semidefinite. -/
theorem complex_psd_iff_realBlock_psd {α : Type*} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℂ) :
    M.PosSemidef ↔ (realBlockMat M).PosSemidef := by
  have hherm : M.IsHermitian ↔ (realBlockMat M).IsHermitian := by
    constructor
    · intro hM
      ext x y
      have hxy : ∀ i j, star (M j i) = M i j := fun i j => congrFun (congrFun hM.eq i) j
      cases x with
      | inl i =>
        cases y with
        | inl j =>
          have hre := congrArg Complex.re (hxy i j)
          simpa [realBlockMat, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] using hre
        | inr j =>
          have him := congrArg Complex.im (hxy i j)
          simp only [realBlockMat, Matrix.conjTranspose_apply, star_trivial,
            Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
            Matrix.map_apply]
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
      | inr i =>
        cases y with
        | inl j =>
          have him := congrArg Complex.im (hxy j i)
          simp only [realBlockMat, Matrix.conjTranspose_apply, star_trivial,
            Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₁₂, Matrix.neg_apply,
            Matrix.map_apply]
          simp only [Complex.star_def, Complex.conj_im] at him
          linarith
        | inr j =>
          have hre := congrArg Complex.re (hxy i j)
          simpa [realBlockMat, Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] using hre
    · intro hB
      ext i j
      have h11 := congrFun (congrFun hB.eq (Sum.inl i)) (Sum.inl j)
      have h12 := congrFun (congrFun hB.eq (Sum.inl i)) (Sum.inr j)
      simp only [realBlockMat, Matrix.conjTranspose_apply, star_trivial, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.neg_apply,
        Matrix.map_apply] at h11 h12
      apply Complex.ext
      · simpa [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_re] using h11
      · simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im]
        linarith
  have hquad : ∀ (u v : α → ℝ),
      let z : α → ℂ := fun i => ⟨u i, v i⟩
      let w : α ⊕ α → ℝ := Sum.elim u v
      (star z ⬝ᵥ M.mulVec z).re = star w ⬝ᵥ (realBlockMat M).mulVec w := by
    intro u v z w
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, Fintype.sum_sum_type,
      Complex.re_sum, realBlockMat, Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂,
      Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂, Matrix.neg_apply, Matrix.map_apply]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [w, Sum.elim_inl, Sum.elim_inr, Finset.mul_sum, Complex.re_sum, Complex.mul_re,
      Complex.mul_im, Complex.star_def, Complex.conj_re, Complex.conj_im, z]
    rw [← Finset.sum_add_distrib, Finset.mul_sum, mul_add, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => by ring
  rw [Matrix.posSemidef_iff_dotProduct_mulVec, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hM
    refine ⟨hherm.mp hM.1, fun w => ?_⟩
    let u : α → ℝ := fun i => w (Sum.inl i)
    let v : α → ℝ := fun i => w (Sum.inr i)
    have hw : w = Sum.elim u v := by funext x; cases x <;> rfl
    rw [hw, ← hquad u v]
    have hnn := hM.2 (fun i => ⟨u i, v i⟩)
    exact (RCLike.nonneg_iff.mp hnn).1
  · intro hB
    have hMh : M.IsHermitian := hherm.mpr hB.1
    refine ⟨hMh, fun z => ?_⟩
    let u : α → ℝ := fun i => (z i).re
    let v : α → ℝ := fun i => (z i).im
    have hz : z = fun i => ⟨u i, v i⟩ := by funext i; exact (Complex.eta (z i)).symm
    have him : (star z ⬝ᵥ M.mulVec z).im = 0 := by
      have hconj : star (star z ⬝ᵥ M.mulVec z) = star z ⬝ᵥ M.mulVec z := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hij := congrFun (congrFun hMh.eq i) j
        simp only [Matrix.conjTranspose_apply] at hij
        rw [hij]
        ring
      have h := congrArg Complex.im hconj
      simp only [Complex.star_def, Complex.conj_im] at h
      linarith
    rw [RCLike.nonneg_iff]
    refine ⟨?_, him⟩
    change 0 ≤ (star z ⬝ᵥ M.mulVec z).re
    rw [hz, hquad u v]
    exact hB.2 (Sum.elim u v)

end ComplexToRealEmbedding

section OddHoleAndPentagon

/-- Odd cycle graph `C_{2m+1}` (`m ≥ 1`): vertex `i` anticommutes with `i + 1` and `i - 1`
modulo `2m + 1`, and commutes with all other vertices. -/
def oddCycleGraph (m : ℕ) (hm : 1 ≤ m) : CommSignGraph (2 * m + 1) where
  ζ := fun i j =>
    if (i.val + 1) % (2 * m + 1) = j.val ∨ (j.val + 1) % (2 * m + 1) = i.val then -1 else 1
  ζ_pm := fun i j => by split_ifs <;> simp
  ζ_diag := fun i => by
    have hne : ¬ ((i.val + 1) % (2 * m + 1) = i.val) := by
      intro h
      by_cases hlt : i.val + 1 < 2 * m + 1
      · rw [Nat.mod_eq_of_lt hlt] at h; omega
      · have heq : i.val + 1 = 2 * m + 1 := by omega
        rw [heq, Nat.mod_self] at h; omega
    simp [hne]
  ζ_symm := fun i j => by split_ifs with h1 h2 <;> simp_all [or_comm]

/-- Key 3-operator block-projection lemma (Ref. [14] Lemma 3 / Eq. (23) induction engine):
for any three Hermitian involutions `X, Y, Z` where `X` and `Z` commute (`X Z = Z X`) and `Y`
anticommutes with both `X` and `Z` (`Y X = -X Y`, `Y Z = -Z Y`), and any state `ρ`:
`⟨X⟩² + ⟨Y⟩² + ⟨Z⟩² ≤ 1 + ⟨X Z⟩²`. -/
theorem triple_comm_anticomm_bound {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (X Y Z : Matrix d d ℂ)
    (hXh : Xᴴ = X) (hYh : Yᴴ = Y) (hZh : Zᴴ = Z)
    (hX2 : X * X = 1) (hY2 : Y * Y = 1) (hZ2 : Z * Z = 1)
    (hXZ : X * Z = Z * X) (hYX : Y * X = -(X * Y)) (hYZ : Y * Z = -(Z * Y)) :
    (expVal ρ X) ^ 2 + (expVal ρ Y) ^ 2 + (expVal ρ Z) ^ 2 ≤ 1 + (expVal ρ (X * Z)) ^ 2 := by
  let B : Matrix d d ℂ := X * Z
  have hBh : Bᴴ = B := by dsimp only [B]; rw [Matrix.conjTranspose_mul, hZh, hXh, hXZ]
  have hB2 : B * B = 1 := by
    calc (X * Z) * (X * Z) = X * (Z * X) * Z := by simp [Matrix.mul_assoc]
      _ = X * (X * Z) * Z := by rw [← hXZ]
      _ = (X * X) * (Z * Z) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hX2, hZ2, Matrix.one_mul]
  have hXB : X * B = Z := by simp [B, ← Matrix.mul_assoc, hX2]
  have hBX : B * X = Z := by
    calc (X * Z) * X = X * (Z * X) := by simp [Matrix.mul_assoc]
      _ = X * (X * Z) := by rw [← hXZ]
      _ = (X * X) * Z := by simp [Matrix.mul_assoc]
      _ = Z := by rw [hX2, Matrix.one_mul]
  have hYB : Y * B = B * Y := by
    calc Y * (X * Z) = (Y * X) * Z := by simp [Matrix.mul_assoc]
      _ = -(X * Y) * Z := by rw [hYX]
      _ = -(X * (Y * Z)) := by simp [Matrix.mul_assoc]
      _ = -(X * -(Z * Y)) := by rw [hYZ]
      _ = (X * Z) * Y := by simp [Matrix.mul_assoc]
  -- Orthogonal commuting eigenprojections `Qp = (1 + B)/2`, `Qm = (1 - B)/2`.
  let Qp : Matrix d d ℂ := ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix d d ℂ) + B)
  let Qm : Matrix d d ℂ := ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix d d ℂ) - B)
  have hQph : Qpᴴ = Qp := by
    simp [Qp, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, hBh]
  have hQmh : Qmᴴ = Qm := by
    simp [Qm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub, hBh]
  have hQp2 : Qp * Qp = Qp := by
    dsimp only [Qp]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_add, mul_add,
      Matrix.one_mul, Matrix.mul_one, hB2]
    ext r c; simp; ring
  have hQm2 : Qm * Qm = Qm := by
    dsimp only [Qm]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, sub_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hB2]
    ext r c; simp; ring
  have hQpQm : Qp * Qm = 0 := by
    dsimp only [Qp, Qm]
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, add_mul, mul_sub, mul_sub,
      Matrix.one_mul, Matrix.mul_one, hB2]
    ext r c; simp
  have hQsum : Qp + Qm = 1 := by
    dsimp only [Qp, Qm]; ext r c; simp; ring
  have hQdiff : Qp - Qm = B := by
    dsimp only [Qp, Qm]; ext r c; simp; ring
  -- Define block weights `p_+ = Tr(ρ Q_+)`, `p_- = Tr(ρ Q_-)` and block expectations
  -- `u_+ = Tr(ρ Q_+ X)`, `u_- = Tr(ρ Q_- X)`, `v_+ = Tr(ρ Q_+ Y)`, `v_- = Tr(ρ Q_- Y)`.
  set pp : ℝ := expVal ρ Qp
  set pm : ℝ := expVal ρ Qm
  set up : ℝ := expVal ρ (Qp * X)
  set um : ℝ := expVal ρ (Qm * X)
  set vp : ℝ := expVal ρ (Qp * Y)
  set vm : ℝ := expVal ρ (Qm * Y)
  -- Block sum-of-squares bounds `up² + vp² ≤ pp²` and `um² + vm² ≤ pm²`!
  have hblock : ∀ (Q : Matrix d d ℂ), Qᴴ = Q → Q * Q = Q → Q * X = X * Q → Q * Y = Y * Q →
      (expVal ρ (Q * X)) ^ 2 + (expVal ρ (Q * Y)) ^ 2 ≤ (expVal ρ Q) ^ 2 := by
    intro Q hQh hQ2 hQX hQY
    set p : ℝ := expVal ρ Q
    set u : ℝ := expVal ρ (Q * X)
    set v : ℝ := expVal ρ (Q * Y)
    -- Apply `0 ≤ expVal ρ (Wᴴ * W)` to `W = p • Q - u • (Q * X) - v • (Q * Y)`!
    let W : Matrix d d ℂ := (p : ℂ) • Q - (u : ℂ) • (Q * X) - (v : ℂ) • (Q * Y)
    have hWh : Wᴴ = W := by
      simp only [W, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
        hQh, hXh, hYh, Complex.star_def, Complex.conj_ofReal, hQX, hQY]
    have hWsq : Wᴴ * W =
        (((p ^ 2 + u ^ 2 + v ^ 2 : ℝ) : ℂ) • Q) -
          (((2 * p * u : ℝ) : ℂ) • (Q * X)) -
          (((2 * p * v : ℝ) : ℂ) • (Q * Y)) := by
      rw [hWh]
      dsimp only [W]
      have hQX_QX : (Q * X) * (Q * X) = Q := by
        calc (Q * X) * (Q * X) = Q * (X * Q) * X := by simp [Matrix.mul_assoc]
          _ = Q * (Q * X) * X := by rw [← hQX]
          _ = (Q * Q) * (X * X) := by simp [Matrix.mul_assoc]
          _ = Q := by rw [hQ2, hX2, Matrix.mul_one]
      have hQY_QY : (Q * Y) * (Q * Y) = Q := by
        calc (Q * Y) * (Q * Y) = Q * (Y * Q) * Y := by simp [Matrix.mul_assoc]
          _ = Q * (Q * Y) * Y := by rw [← hQY]
          _ = (Q * Q) * (Y * Y) := by simp [Matrix.mul_assoc]
          _ = Q := by rw [hQ2, hY2, Matrix.mul_one]
      have hQX_QY : (Q * X) * (Q * Y) + (Q * Y) * (Q * X) = 0 := by
        have h1 : (Q * X) * (Q * Y) = Q * (X * Y) := by
          calc (Q * X) * (Q * Y) = Q * (X * Q) * Y := by simp [Matrix.mul_assoc]
            _ = Q * (Q * X) * Y := by rw [← hQX]
            _ = (Q * Q) * (X * Y) := by simp [Matrix.mul_assoc]
            _ = Q * (X * Y) := by rw [hQ2]
        have h2 : (Q * Y) * (Q * X) = -(Q * (X * Y)) := by
          calc (Q * Y) * (Q * X) = Q * (Y * Q) * X := by simp [Matrix.mul_assoc]
            _ = Q * (Q * Y) * X := by rw [← hQY]
            _ = (Q * Q) * (Y * X) := by simp [Matrix.mul_assoc]
            _ = Q * -(X * Y) := by rw [hQ2, hYX]
            _ = -(Q * (X * Y)) := by rw [Matrix.mul_neg]
        rw [h1, h2, add_neg_cancel]
      have hQ_QX : Q * (Q * X) = Q * X := by rw [← Matrix.mul_assoc, hQ2]
      have hQX_Q : (Q * X) * Q = Q * X := by rw [Matrix.mul_assoc, ← hQX, ← Matrix.mul_assoc, hQ2]
      have hQ_QY : Q * (Q * Y) = Q * Y := by rw [← Matrix.mul_assoc, hQ2]
      have hQY_Q : (Q * Y) * Q = Q * Y := by rw [Matrix.mul_assoc, ← hQY, ← Matrix.mul_assoc, hQ2]
      calc ((p : ℂ) • Q - (u : ℂ) • (Q * X) - (v : ℂ) • (Q * Y)) *
            ((p : ℂ) • Q - (u : ℂ) • (Q * X) - (v : ℂ) • (Q * Y))
          = ((p : ℂ) * (p : ℂ)) • (Q * Q)
            - ((p : ℂ) * (u : ℂ)) • (Q * (Q * X)) - ((u : ℂ) * (p : ℂ)) • ((Q * X) * Q)
            - ((p : ℂ) * (v : ℂ)) • (Q * (Q * Y)) - ((v : ℂ) * (p : ℂ)) • ((Q * Y) * Q)
            + ((u : ℂ) * (u : ℂ)) • ((Q * X) * (Q * X))
            + ((v : ℂ) * (v : ℂ)) • ((Q * Y) * (Q * Y))
            + ((u : ℂ) * (v : ℂ)) • ((Q * X) * (Q * Y) + (Q * Y) * (Q * X)) := by
              simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add]
              rw [mul_comm (v : ℂ) (u : ℂ), mul_comm (u : ℂ) (p : ℂ), mul_comm (v : ℂ) (p : ℂ)]
              abel
        _ = (((p ^ 2 + u ^ 2 + v ^ 2 : ℝ) : ℂ) • Q) -
              (((2 * p * u : ℝ) : ℂ) • (Q * X)) -
              (((2 * p * v : ℝ) : ℂ) • (Q * Y)) := by
              rw [hQ2, hQ_QX, hQX_Q, hQ_QY, hQY_Q, hQX_QX, hQY_QY, hQX_QY, smul_zero, add_zero]
              ext r c; simp; ring
    have hnn := expVal_conjTranspose_mul_self_nonneg ρ W
    rw [hWsq] at hnn
    unfold expVal at hnn
    simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at hnn
    have hrew : p * (p ^ 2 - u ^ 2 - v ^ 2) ≥ 0 := by
      have hp_eq : (ρ.m * Q).trace.re = p := rfl
      have hu_eq : (ρ.m * (Q * X)).trace.re = u := rfl
      have hv_eq : (ρ.m * (Q * Y)).trace.re = v := rfl
      rw [hp_eq, hu_eq, hv_eq] at hnn
      linarith
    have hp_nn : 0 ≤ p := by
      have : Q = Qᴴ * Q := by rw [hQh, hQ2]
      dsimp only [p]; rw [this]; exact expVal_conjTranspose_mul_self_nonneg ρ Q
    by_cases hp0 : p = 0
    · -- If `p = 0`, then `W' = u • (Q * X) + v • (Q * Y)` gives `0 = p * (u² + v²)`, wait:
      -- `0 ≤ expVal ρ ((Q - t Q*X)ᴴ(Q - t Q*X))` for all `t` gives `u = v = 0`!
      have hu0 : u = 0 := by
        have hcs : ∀ t : ℝ, 0 ≤ p - 2 * t * u + t ^ 2 * p := by
          intro t
          let V : Matrix d d ℂ := Q - (t : ℂ) • (Q * X)
          have hVh : Vᴴ = V := by
            simp [V, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
              hQh, hXh, hQX]
          have hVsq : Vᴴ * V = (((1 + t ^ 2 : ℝ) : ℂ) • Q) - (((2 * t : ℝ) : ℂ) • (Q * X)) := by
            rw [hVh]; dsimp only [V]
            have hQX_QX : (Q * X) * (Q * X) = Q := by
              calc (Q * X) * (Q * X) = Q * (X * Q) * X := by simp [Matrix.mul_assoc]
                _ = Q * (Q * X) * X := by rw [← hQX]
                _ = (Q * Q) * (X * X) := by simp [Matrix.mul_assoc]
                _ = Q := by rw [hQ2, hX2, Matrix.mul_one]
            simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ2, hQX_QX]
            rw [← Matrix.mul_assoc Q Q X, hQ2, Matrix.mul_assoc Q X Q, ← hQX, ← Matrix.mul_assoc, hQ2]
            ext r c; simp; ring
          have hvnn := expVal_conjTranspose_mul_self_nonneg ρ V
          rw [hVsq] at hvnn; unfold expVal at hvnn
          simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero] at hvnn
          have hp_eq : (ρ.m * Q).trace.re = p := rfl
          have hu_eq : (ρ.m * (Q * X)).trace.re = u := rfl
          rw [hp_eq, hu_eq] at hvnn; linarith
        have h1 := hcs 1
        have h2 := hcs (-1)
        rw [hp0] at h1 h2; linarith
      have hv0 : v = 0 := by
        have hcs : ∀ t : ℝ, 0 ≤ p - 2 * t * v + t ^ 2 * p := by
          intro t
          let V : Matrix d d ℂ := Q - (t : ℂ) • (Q * Y)
          have hVh : Vᴴ = V := by
            simp [V, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul,
              hQh, hYh, hQY]
          have hVsq : Vᴴ * V = (((1 + t ^ 2 : ℝ) : ℂ) • Q) - (((2 * t : ℝ) : ℂ) • (Q * Y)) := by
            rw [hVh]; dsimp only [V]
            have hQY_QY : (Q * Y) * (Q * Y) = Q := by
              calc (Q * Y) * (Q * Y) = Q * (Y * Q) * Y := by simp [Matrix.mul_assoc]
                _ = Q * (Q * Y) * Y := by rw [← hQY]
                _ = (Q * Q) * (Y * Y) := by simp [Matrix.mul_assoc]
                _ = Q := by rw [hQ2, hY2, Matrix.mul_one]
            simp only [sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul, hQ2, hQY_QY]
            rw [← Matrix.mul_assoc Q Q Y, hQ2, Matrix.mul_assoc Q Y Q, ← hQY, ← Matrix.mul_assoc, hQ2]
            ext r c; simp; ring
          have hvnn := expVal_conjTranspose_mul_self_nonneg ρ V
          rw [hVsq] at hvnn; unfold expVal at hvnn
          simp only [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_smul, Matrix.trace_smul,
            smul_eq_mul, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
            zero_mul, sub_zero] at hvnn
          have hp_eq : (ρ.m * Q).trace.re = p := rfl
          have hv_eq : (ρ.m * (Q * Y)).trace.re = v := rfl
          rw [hp_eq, hv_eq] at hvnn; linarith
        have h1 := hcs 1
        have h2 := hcs (-1)
        rw [hp0] at h1 h2; linarith
      rw [hp0, hu0, hv0]; norm_num
    · have hp_pos : 0 < p := lt_of_le_of_ne hp_nn (Ne.symm hp0)
      nlinarith
  have hQpX : Qp * X = X * Qp := by
    dsimp only [Qp]
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one,
      hBX, hXB]
  have hQmX : Qm * X = X * Qm := by
    dsimp only [Qm]
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one,
      hBX, hXB]
  have hQpY : Qp * Y = Y * Qp := by
    dsimp only [Qp]
    rw [Matrix.smul_mul, Matrix.mul_smul, add_mul, mul_add, Matrix.one_mul, Matrix.mul_one, hYB]
  have hQmY : Qm * Y = Y * Qm := by
    dsimp only [Qm]
    rw [Matrix.smul_mul, Matrix.mul_smul, sub_mul, mul_sub, Matrix.one_mul, Matrix.mul_one, hYB]
  have hbp : up ^ 2 + vp ^ 2 ≤ pp ^ 2 := hblock Qp hQph hQp2 hQpX hQpY
  have hbm : um ^ 2 + vm ^ 2 ≤ pm ^ 2 := hblock Qm hQmh hQm2 hQmX hQmY
  -- Relate `⟨X⟩, ⟨Y⟩, ⟨Z⟩, ⟨B⟩` to `pp, pm, up, um, vp, vm`:
  have hpp_pm : pp + pm = 1 := by
    dsimp only [pp, pm]; unfold expVal
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, hQsum, Matrix.mul_one, ρ.tr']
    simp
  have hB_eq : expVal ρ B = pp - pm := by
    dsimp only [pp, pm]; unfold expVal
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, hQdiff]
  have hX_eq : expVal ρ X = up + um := by
    dsimp only [up, um]; unfold expVal
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, ← add_mul, hQsum, Matrix.one_mul]
  have hY_eq : expVal ρ Y = vp + vm := by
    dsimp only [vp, vm]; unfold expVal
    rw [← Complex.add_re, ← Matrix.trace_add, ← Matrix.mul_add, ← add_mul, hQsum, Matrix.one_mul]
  have hZ_eq : expVal ρ Z = up - um := by
    dsimp only [up, um]; unfold expVal
    rw [← Complex.sub_re, ← Matrix.trace_sub, ← Matrix.mul_sub, ← sub_mul, hQdiff, hBX]
  rw [hX_eq, hY_eq, hZ_eq]
  change (up + um) ^ 2 + (vp + vm) ^ 2 + (up - um) ^ 2 ≤ 1 + (expVal ρ B) ^ 2
  rw [hB_eq]
  nlinarith [sq_nonneg (vp - vm)]

/-- **Eq. (23) (Odd-Hole / Odd-Cycle Inequality)**:
For every `m ≥ 1`, every finite-dimensional Hermitian unitary realization `R` of the odd cycle
`C_{2m+1}`, and every quantum state `ρ`:
`∑_{i=0}^{2m} ⟨A_i⟩_ρ² ≤ m` and `∑_{i=0}^{2m} Δ² A_i ≥ m + 1`. -/
theorem odd_cycle_sq_sum_le_eq23 (m : ℕ) (hm : 1 ≤ m) {d : Type} [Fintype d] [DecidableEq d]
    (R : HermUnitaryRealization (oddCycleGraph m hm) d) (ρ : MState d) :
    ∑ i : Fin (2 * m + 1), (expVal ρ (R.A i)) ^ 2 ≤ (m : ℝ) ∧
      (m : ℝ) + 1 ≤ ∑ i : Fin (2 * m + 1), opVar ρ (R.A i) := by
  suffices hmain : ∀ k : ℕ, (hk : 1 ≤ k) →
      ∀ (R' : HermUnitaryRealization (oddCycleGraph k hk) d),
        ∑ i : Fin (2 * k + 1), (expVal ρ (R'.A i)) ^ 2 ≤ (k : ℝ) by
    have hle := hmain m hm R
    have hvar := variance_sum_eq_n_sub_sq_sum R ρ
    refine ⟨hle, ?_⟩
    push_cast at hvar
    linarith
  intro k
  induction k with
  | zero => intro hk; omega
  | succ k ih =>
    intro hk R'
    by_cases hk0 : k = 0
    · -- Base case `C_3` (`k = 0`, `2*1 + 1 = 3`): triangle clique, all 3 pairwise anticommute!
      subst hk0
      have hclique : ∀ i ∈ (Finset.univ : Finset (Fin 3)),
          ∀ j ∈ (Finset.univ : Finset (Fin 3)), i ≠ j →
          (oddCycleGraph 1 (le_refl 1)).ζ i j = -1 := by
        intro i _ j _ hne
        fin_cases i <;> fin_cases j <;> simp_all [oddCycleGraph]
      have h1 := (anticomm_clique_sq_sum_le_one R' ρ Finset.univ hclique).1
      simpa using h1
    · -- Inductive step `C_{2k+3} → C_{2k+1}` (`k ≥ 1`): contract `(2k, 2k+1, 2k+2)` into
      -- `B = A_{2k} * A_{2k+2}` and apply `triple_comm_anticomm_bound`!
      have hk1 : 1 ≤ k := Nat.one_le_iff_ne_zero.mpr hk0
      let i0 : Fin (2 * (k + 1) + 1) := ⟨2 * k, by omega⟩
      let i1 : Fin (2 * (k + 1) + 1) := ⟨2 * k + 1, by omega⟩
      let i2 : Fin (2 * (k + 1) + 1) := ⟨2 * k + 2, by omega⟩
      have hζ_val : ∀ a b : Fin (2 * (k + 1) + 1),
          (oddCycleGraph (k + 1) hk).ζ a b =
            if (a.val + 1) % (2 * k + 3) = b.val ∨ (b.val + 1) % (2 * k + 3) = a.val then -1 else 1 :=
        fun _ _ => rfl
      have hcomm02 : R'.A i0 * R'.A i2 = R'.A i2 * R'.A i0 := by
        have h := R'.comm i0 i2
        have hζ : (oddCycleGraph (k + 1) hk).ζ i0 i2 = 1 := by
          rw [hζ_val]
          have h1 : (2 * k + 1) % (2 * k + 3) = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
          have h2 : (2 * k + 2 + 1) % (2 * k + 3) = 0 := by
            rw [show 2 * k + 2 + 1 = 2 * k + 3 by omega, Nat.mod_self]
          simp [i0, i2, h1, h2]; omega
        rw [hζ] at h; simpa using h
      have hanti10 : R'.A i1 * R'.A i0 = -(R'.A i0 * R'.A i1) := by
        have h := R'.comm i1 i0
        have hζ : (oddCycleGraph (k + 1) hk).ζ i1 i0 = -1 := by
          rw [hζ_val]
          have h1 : (2 * k + 1) % (2 * k + 3) = 2 * k + 1 := Nat.mod_eq_of_lt (by omega)
          simp [i0, i1, h1]
        rw [hζ] at h; push_cast at h; simpa using h
      have hanti12 : R'.A i1 * R'.A i2 = -(R'.A i2 * R'.A i1) := by
        have h := R'.comm i1 i2
        have hζ : (oddCycleGraph (k + 1) hk).ζ i1 i2 = -1 := by
          rw [hζ_val]
          have h1 : (2 * k + 1 + 1) % (2 * k + 3) = 2 * k + 2 := Nat.mod_eq_of_lt (by omega)
          simp [i1, i2, h1]
        rw [hζ] at h; push_cast at h; simpa using h
      have htri := triple_comm_anticomm_bound ρ (R'.A i0) (R'.A i1) (R'.A i2)
        (R'.herm i0) (R'.herm i1) (R'.herm i2)
        (R'.sq_one i0) (R'.sq_one i1) (R'.sq_one i2)
        hcomm02 hanti10 hanti12
      -- Build the contracted realization `R_sub` of `C_{2k+1}`:
      -- `0, …, 2k-1 ↦ A_0, …, A_{2k-1}`, and `2k ↦ A_{2k} * A_{2k+2}`.
      let B : Matrix d d ℂ := R'.A i0 * R'.A i2
      have hBh : Bᴴ = B := by dsimp only [B]; rw [Matrix.conjTranspose_mul, R'.herm i2, R'.herm i0, hcomm02]
      have hB2 : B * B = 1 := by
        calc (R'.A i0 * R'.A i2) * (R'.A i0 * R'.A i2)
            = R'.A i0 * (R'.A i2 * R'.A i0) * R'.A i2 := by simp [Matrix.mul_assoc]
          _ = R'.A i0 * (R'.A i0 * R'.A i2) * R'.A i2 := by rw [← hcomm02]
          _ = (R'.A i0 * R'.A i0) * (R'.A i2 * R'.A i2) := by simp [Matrix.mul_assoc]
          _ = 1 := by rw [R'.sq_one i0, R'.sq_one i2, Matrix.one_mul]
      let R_sub : HermUnitaryRealization (oddCycleGraph k hk1) d :=
        { A := fun j => if h : j.val < 2 * k then R'.A ⟨j.val, by omega⟩ else B
          herm := fun j => by split_ifs with h; exact R'.herm _; exact hBh
          sq_one := fun j => by split_ifs with h; exact R'.sq_one _; exact hB2
          comm := fun a b => by
            have h2k3 : 2 * (k + 1) + 1 = 2 * k + 3 := by omega
            have hmod_small : ∀ x : ℕ, x < 2 * k + 1 →
                (x + 1) % (2 * k + 1) = if x = 2 * k then 0 else x + 1 := by
              intro x hx
              split_ifs with h
              · subst h; exact Nat.mod_self _
              · exact Nat.mod_eq_of_lt (by omega)
            have hmod_big : ∀ x : ℕ, x < 2 * k + 3 →
                (x + 1) % (2 * k + 3) = if x = 2 * k + 2 then 0 else x + 1 := by
              intro x hx
              split_ifs with h
              · subst h; exact Nat.mod_self _
              · exact Nat.mod_eq_of_lt (by omega)
            by_cases ha : a.val < 2 * k <;> by_cases hb : b.val < 2 * k
            · simp only [ha, hb, ↓reduceDIte]
              have hζeq : (oddCycleGraph k hk1).ζ a b =
                  (oddCycleGraph (k + 1) hk).ζ ⟨a.val, by omega⟩ ⟨b.val, by omega⟩ := by
                simp only [oddCycleGraph, h2k3]
                rw [hmod_small a.val a.isLt, hmod_small b.val b.isLt,
                  hmod_big a.val (by omega), hmod_big b.val (by omega)]
                have ha1 : a.val ≠ 2 * k := by omega
                have hb1 : b.val ≠ 2 * k := by omega
                have ha2 : a.val ≠ 2 * k + 2 := by omega
                have hb2 : b.val ≠ 2 * k + 2 := by omega
                simp [ha1, hb1, ha2, hb2]
              rw [hζeq]
              exact R'.comm ⟨a.val, by omega⟩ ⟨b.val, by omega⟩
            · simp only [ha, hb, ↓reduceDIte]
              have hb_eq : b.val = 2 * k := by omega
              have hcommB : R'.A ⟨a.val, by omega⟩ * B =
                  (((oddCycleGraph (k + 1) hk).ζ ⟨a.val, by omega⟩ i0 *
                    (oddCycleGraph (k + 1) hk).ζ ⟨a.val, by omega⟩ i2 : ℝ) : ℂ) •
                  (B * R'.A ⟨a.val, by omega⟩) := by
                dsimp only [B]
                rw [← Matrix.mul_assoc, R'.comm ⟨a.val, by omega⟩ i0, Matrix.smul_mul,
                  Matrix.mul_assoc, R'.comm ⟨a.val, by omega⟩ i2, Matrix.mul_smul, smul_smul,
                  ← Matrix.mul_assoc, ← Complex.ofReal_mul]
              have hζeq : (oddCycleGraph k hk1).ζ a b =
                  (oddCycleGraph (k + 1) hk).ζ ⟨a.val, by omega⟩ i0 *
                  (oddCycleGraph (k + 1) hk).ζ ⟨a.val, by omega⟩ i2 := by
                simp only [oddCycleGraph, i0, i2, h2k3]
                rw [hmod_small a.val a.isLt, hmod_small b.val b.isLt,
                  hmod_big a.val (by omega), hmod_big (2 * k) (by omega),
                  hmod_big (2 * k + 2) (by omega)]
                have ha1 : a.val ≠ 2 * k := by omega
                have ha2 : a.val ≠ 2 * k + 2 := by omega
                have h2k : 2 * k ≠ 2 * k + 2 := by omega
                have hne1 : 2 * k + 1 ≠ a.val := by omega
                have hne2 : a.val + 1 ≠ 2 * k + 2 := by omega
                simp only [ha1, ha2, hb_eq, h2k, hne1, hne2, ↓reduceIte, or_false]
                by_cases h0 : 0 = a.val
                · have hm1 : a.val + 1 ≠ 2 * k := by omega
                  simp [h0, hm1]
                · by_cases hm1 : a.val + 1 = 2 * k <;> simp [h0, hm1]
              rw [hζeq]
              exact hcommB
            · simp only [ha, hb, ↓reduceDIte]
              have ha_eq : a.val = 2 * k := by omega
              have hcommB : B * R'.A ⟨b.val, by omega⟩ =
                  (((oddCycleGraph (k + 1) hk).ζ i2 ⟨b.val, by omega⟩ *
                    (oddCycleGraph (k + 1) hk).ζ i0 ⟨b.val, by omega⟩ : ℝ) : ℂ) •
                  (R'.A ⟨b.val, by omega⟩ * B) := by
                dsimp only [B]
                rw [Matrix.mul_assoc, R'.comm i2 ⟨b.val, by omega⟩, Matrix.mul_smul,
                  ← Matrix.mul_assoc, R'.comm i0 ⟨b.val, by omega⟩, Matrix.smul_mul, smul_smul,
                  Matrix.mul_assoc, ← Complex.ofReal_mul]
              have hζeq : (oddCycleGraph k hk1).ζ a b =
                  (oddCycleGraph (k + 1) hk).ζ i2 ⟨b.val, by omega⟩ *
                  (oddCycleGraph (k + 1) hk).ζ i0 ⟨b.val, by omega⟩ := by
                simp only [oddCycleGraph, i0, i2, h2k3]
                rw [hmod_small a.val a.isLt, hmod_small b.val b.isLt,
                  hmod_big b.val (by omega), hmod_big (2 * k) (by omega),
                  hmod_big (2 * k + 2) (by omega)]
                have hb1 : b.val ≠ 2 * k := by omega
                have hb2 : b.val ≠ 2 * k + 2 := by omega
                have h2k : 2 * k ≠ 2 * k + 2 := by omega
                have hne1 : 2 * k + 1 ≠ b.val := by omega
                have hne2 : b.val + 1 ≠ 2 * k + 2 := by omega
                simp only [hb1, hb2, ha_eq, h2k, hne1, hne2, ↓reduceIte, or_false, false_or]
                by_cases h0 : 0 = b.val
                · have hm1 : b.val + 1 ≠ 2 * k := by omega
                  simp [h0, hm1]
                · by_cases hm1 : b.val + 1 = 2 * k <;> simp [h0, hm1]
              rw [hζeq]
              exact hcommB
            · simp only [ha, hb, ↓reduceDIte]
              have hab : a = b := Fin.ext (by omega)
              subst hab
              rw [(oddCycleGraph k hk1).ζ_diag a]
              simp }
      have hih := ih hk1 R_sub
      -- Split both sums cleanly into `Fin (2 * k)` plus the tail terms:
      have hsum_sub : ∑ j : Fin (2 * k + 1), (expVal ρ (R_sub.A j)) ^ 2 =
          (∑ j : Fin (2 * k), (expVal ρ (R'.A ⟨j.val, by omega⟩)) ^ 2) + (expVal ρ B) ^ 2 := by
        rw [Fin.sum_univ_castSucc]
        congr 1
        · refine Finset.sum_congr rfl fun j _ => ?_
          simp [R_sub, j.isLt]
        · simp [R_sub]
      have hsum_big : ∑ j : Fin (2 * (k + 1) + 1), (expVal ρ (R'.A j)) ^ 2 =
          (∑ j : Fin (2 * k), (expVal ρ (R'.A ⟨j.val, by omega⟩)) ^ 2) +
            (expVal ρ (R'.A i0)) ^ 2 + (expVal ρ (R'.A i1)) ^ 2 + (expVal ρ (R'.A i2)) ^ 2 := by
        have hstep1 : ∑ j : Fin (2 * (k + 1) + 1), (expVal ρ (R'.A j)) ^ 2 =
            (∑ j : Fin (2 * k + 2), (expVal ρ (R'.A ⟨j.val, by omega⟩)) ^ 2) +
              (expVal ρ (R'.A i2)) ^ 2 := by
          let f : Fin (2 * k + 3) → ℝ := fun j => (expVal ρ (R'.A ⟨j.val, by omega⟩)) ^ 2
          have h1 : ∑ j : Fin (2 * (k + 1) + 1), (expVal ρ (R'.A j)) ^ 2 = ∑ j : Fin (2 * k + 3), f j :=
            Fintype.sum_equiv (finCongr (by omega)) _ _ fun j => rfl
          rw [h1, Fin.sum_univ_castSucc]
          rfl
        have hstep2 : ∑ j : Fin (2 * k + 2), (expVal ρ (R'.A ⟨j.val, by omega⟩)) ^ 2 =
            (∑ j : Fin (2 * k + 1), (expVal ρ (R'.A ⟨j.val, by omega⟩)) ^ 2) +
              (expVal ρ (R'.A i1)) ^ 2 := by
          rw [Fin.sum_univ_castSucc]
          rfl
        have hstep3 : ∑ j : Fin (2 * k + 1), (expVal ρ (R'.A ⟨j.val, by omega⟩)) ^ 2 =
            (∑ j : Fin (2 * k), (expVal ρ (R'.A ⟨j.val, by omega⟩)) ^ 2) +
              (expVal ρ (R'.A i0)) ^ 2 := by
          rw [Fin.sum_univ_castSucc]
          rfl
        linarith
      push_cast
      linarith

/-- Pentagon anti-commutation graph `C_5 = oddCycleGraph 2`. -/
def pentagonGraph : CommSignGraph 5 := oddCycleGraph 2 (by norm_num)

/-- Explicit rank-3 Lovász umbrella vectors `v : Option (Fin 5) → Fin 3 → ℝ` whose Gram matrix
`M_{x, y} = v_x · v_y` is feasible for `LovaszFeasible pentagonGraph` and attains `lovaszObj M = √5`. -/
def pentagonUmbrellaVec : Option (Fin 5) → Fin 3 → ℝ
  | none => ![1, 0, 0]
  | some i =>
    let r : ℝ := Real.sqrt ((Real.sqrt 5 - 1) / 5)
    let c1 : ℝ := (Real.sqrt 5 - 1) / 4
    let s1 : ℝ := Real.sqrt ((5 + Real.sqrt 5) / 8)
    let c2 : ℝ := -(Real.sqrt 5 + 1) / 4
    let s2 : ℝ := Real.sqrt ((5 - Real.sqrt 5) / 8)
    match i with
    | ⟨0, _⟩ => ![1 / Real.sqrt 5, r, 0]
    | ⟨1, _⟩ => ![1 / Real.sqrt 5, r * c2, r * s2]
    | ⟨2, _⟩ => ![1 / Real.sqrt 5, r * c1, -(r * s1)]
    | ⟨3, _⟩ => ![1 / Real.sqrt 5, r * c1, r * s1]
    | ⟨4, _⟩ => ![1 / Real.sqrt 5, r * c2, -(r * s2)]

/-- Explicit rank-3 Lovász umbrella Gram matrix on `C_5`. -/
def pentagonLovaszWitness : Matrix (Option (Fin 5)) (Option (Fin 5)) ℝ :=
  Matrix.of fun x y => ∑ k : Fin 3, pentagonUmbrellaVec x k * pentagonUmbrellaVec y k

/-- **Tables I–II (Pentagon `C_5` Strict Separation `β(C_5) ≤ 2 < √5 ≤ ϑ(C_5)`)**:
1. Every quantum realization of `C_5` satisfies `∑_{i=0}^4 ⟨A_i⟩_ρ² ≤ 2` (and `∑ Δ² A_i ≥ 3`);
2. The Lovász theta SDP satisfies `√5 ≤ ϑ(C_5)` (witnessed by `pentagonLovaszWitness`), so
   `2 < √5 ≤ ϑ(C_5)`. -/
theorem pentagon_strict_separation_table1_2 :
    (∀ {d : Type} [Fintype d] [DecidableEq d]
      (R : HermUnitaryRealization pentagonGraph d) (ρ : MState d),
        ∑ i : Fin 5, (expVal ρ (R.A i)) ^ 2 ≤ 2) ∧
      (2 : ℝ) < Real.sqrt 5 ∧ Real.sqrt 5 ≤ lovaszTheta pentagonGraph := by
  have hsq5 : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5_pos : (0 : ℝ) < Real.sqrt 5 := Real.sqrt_pos.mpr (by norm_num)
  have h2_lt_s5 : (2 : ℝ) < Real.sqrt 5 := by nlinarith
  have hr_nn : 0 ≤ (Real.sqrt 5 - 1) / 5 := by linarith
  have hs1_nn : 0 ≤ (5 + Real.sqrt 5) / 8 := by linarith
  have hs2_nn : 0 ≤ (5 - Real.sqrt 5) / 8 := by nlinarith
  have hrsq : Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 = (Real.sqrt 5 - 1) / 5 := Real.sq_sqrt hr_nn
  have hs1sq : Real.sqrt ((5 + Real.sqrt 5) / 8) ^ 2 = (5 + Real.sqrt 5) / 8 := Real.sq_sqrt hs1_nn
  have hs2sq : Real.sqrt ((5 - Real.sqrt 5) / 8) ^ 2 = (5 - Real.sqrt 5) / 8 := Real.sq_sqrt hs2_nn
  have hs1s2 : Real.sqrt ((5 + Real.sqrt 5) / 8) * Real.sqrt ((5 - Real.sqrt 5) / 8) =
      Real.sqrt 5 / 4 := by
    rw [← Real.sqrt_mul hs1_nn]
    have hprod : (5 + Real.sqrt 5) / 8 * ((5 - Real.sqrt 5) / 8) = 5 / 16 := by nlinarith
    rw [hprod, Real.sqrt_div (by norm_num), show Real.sqrt 16 = 4 by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
  have hgram_psd : pentagonLovaszWitness.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun x => ?_⟩
    · ext a b
      simp only [Matrix.conjTranspose_apply, star_trivial, pentagonLovaszWitness, Matrix.of_apply]
      exact Finset.sum_congr rfl fun k _ => mul_comm _ _
    · have heq : star x ⬝ᵥ pentagonLovaszWitness.mulVec x =
          ∑ k : Fin 3, (∑ a : Option (Fin 5), x a * pentagonUmbrellaVec a k) ^ 2 := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_trivial, pentagonLovaszWitness,
          Matrix.of_apply, sq]
        calc ∑ a, x a * ∑ b, (∑ k, pentagonUmbrellaVec a k * pentagonUmbrellaVec b k) * x b
            = ∑ a, ∑ b, ∑ k, (x a * pentagonUmbrellaVec a k) * (x b * pentagonUmbrellaVec b k) := by
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun b _ => ?_
                rw [Finset.sum_mul, Finset.mul_sum]
                refine Finset.sum_congr rfl fun k _ => by ring
          _ = ∑ k, ∑ a, ∑ b, (x a * pentagonUmbrellaVec a k) * (x b * pentagonUmbrellaVec b k) := by
                trans (∑ a, ∑ k, ∑ b,
                    (x a * pentagonUmbrellaVec a k) * (x b * pentagonUmbrellaVec b k))
                · exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
                · exact Finset.sum_comm
          _ = ∑ k, (∑ a, x a * pentagonUmbrellaVec a k) * (∑ b, x b * pentagonUmbrellaVec b k) := by
                refine Finset.sum_congr rfl fun k _ => ?_
                rw [Finset.sum_mul]
                exact Finset.sum_congr rfl fun a _ => (Finset.mul_sum _ _ _).symm
      rw [heq]
      exact Finset.sum_nonneg fun k _ => sq_nonneg _
  have hinv5 : (1 / Real.sqrt 5) ^ 2 = 1 / 5 := by
    rw [one_div, inv_pow, hsq5, one_div]
  have hr_plus : 1 / 5 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 = 1 / Real.sqrt 5 := by
    rw [hrsq]
    field_simp [h5_pos.ne']
    nlinarith [hsq5]
  have hr_adj : 1 / 5 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 * (-(Real.sqrt 5 + 1) / 4) = 0 := by
    rw [hrsq]
    nlinarith [hsq5]
  have hc1s1 : ((Real.sqrt 5 - 1) / 4) ^ 2 + Real.sqrt ((5 + Real.sqrt 5) / 8) ^ 2 = 1 := by
    rw [hs1sq]; nlinarith [hsq5]
  have hc2s2 : (-(Real.sqrt 5 + 1) / 4) ^ 2 + Real.sqrt ((5 - Real.sqrt 5) / 8) ^ 2 = 1 := by
    rw [hs2sq]; nlinarith [hsq5]
  have hc1s1_diff : ((Real.sqrt 5 - 1) / 4) ^ 2 - Real.sqrt ((5 + Real.sqrt 5) / 8) ^ 2 =
      -(Real.sqrt 5 + 1) / 4 := by
    rw [hs1sq]; nlinarith [hsq5]
  have hc1c2_s1s2 : (-(Real.sqrt 5 + 1) / 4) * ((Real.sqrt 5 - 1) / 4) -
      Real.sqrt ((5 - Real.sqrt 5) / 8) * Real.sqrt ((5 + Real.sqrt 5) / 8) =
      -(Real.sqrt 5 + 1) / 4 := by
    have hcomm : Real.sqrt ((5 - Real.sqrt 5) / 8) * Real.sqrt ((5 + Real.sqrt 5) / 8) =
        Real.sqrt 5 / 4 := by rw [mul_comm, hs1s2]
    rw [hcomm]; nlinarith [hsq5]
  have hdiag_val : ∀ i : Fin 5, pentagonLovaszWitness (some i) (some i) = 1 / Real.sqrt 5 := by
    intro i
    fin_cases i <;>
      simp only [pentagonLovaszWitness, pentagonUmbrellaVec, Matrix.of_apply, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    · calc (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
            Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((Real.sqrt 5 - 1) / 5) + 0 * 0
          = (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 := by ring
        _ = 1 / Real.sqrt 5 := by rw [hinv5, hr_plus]
    · calc (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
            Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4) *
              (Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4)) +
            Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8) *
              (Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8))
          = (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 *
              ((-(Real.sqrt 5 + 1) / 4) ^ 2 + Real.sqrt ((5 - Real.sqrt 5) / 8) ^ 2) := by ring
        _ = 1 / Real.sqrt 5 := by rw [hinv5, hc2s2, mul_one, hr_plus]
    · calc (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
            Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4) *
              (Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4)) +
            -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8)) *
              -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8))
          = (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 *
              (((Real.sqrt 5 - 1) / 4) ^ 2 + Real.sqrt ((5 + Real.sqrt 5) / 8) ^ 2) := by ring
        _ = 1 / Real.sqrt 5 := by rw [hinv5, hc1s1, mul_one, hr_plus]
    · calc (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
            Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4) *
              (Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4)) +
            Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8) *
              (Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8))
          = (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 *
              (((Real.sqrt 5 - 1) / 4) ^ 2 + Real.sqrt ((5 + Real.sqrt 5) / 8) ^ 2) := by ring
        _ = 1 / Real.sqrt 5 := by rw [hinv5, hc1s1, mul_one, hr_plus]
    · calc (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
            Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4) *
              (Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4)) +
            -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8)) *
              -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8))
          = (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 *
              ((-(Real.sqrt 5 + 1) / 4) ^ 2 + Real.sqrt ((5 - Real.sqrt 5) / 8) ^ 2) := by ring
        _ = 1 / Real.sqrt 5 := by rw [hinv5, hc2s2, mul_one, hr_plus]
  have hfeas : LovaszFeasible pentagonGraph pentagonLovaszWitness :=
    { psd := hgram_psd
      top_one := by
        simp [pentagonLovaszWitness, pentagonUmbrellaVec, Fin.sum_univ_three]
      diag_eq_border := fun i => by
        rw [hdiag_val i]
        fin_cases i <;> simp [pentagonLovaszWitness, pentagonUmbrellaVec, Fin.sum_univ_three]
      anticomm_zero := fun i j hζ => by
        fin_cases i <;> fin_cases j <;> simp [pentagonGraph, oddCycleGraph] at hζ <;>
          (try norm_num at hζ) <;>
          simp only [pentagonLovaszWitness, pentagonUmbrellaVec, Matrix.of_apply, Fin.sum_univ_three,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
        · -- (0, 1)
          have : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * (Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4)) +
              0 * (Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8)) =
              (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 * (-(Real.sqrt 5 + 1) / 4) := by ring
          rw [this, hinv5, hr_adj]
        · -- (0, 4)
          have : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * (Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4)) +
              0 * -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8)) =
              (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 * (-(Real.sqrt 5 + 1) / 4) := by ring
          rw [this, hinv5, hr_adj]
        · -- (1, 0)
          have : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4) * Real.sqrt ((Real.sqrt 5 - 1) / 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8) * 0 =
              (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 * (-(Real.sqrt 5 + 1) / 4) := by ring
          rw [this, hinv5, hr_adj]
        · -- (1, 2)
          have : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4) *
                (Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4)) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8) *
                -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8)) =
              (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 *
                ((-(Real.sqrt 5 + 1) / 4) * ((Real.sqrt 5 - 1) / 4) -
                  Real.sqrt ((5 - Real.sqrt 5) / 8) * Real.sqrt ((5 + Real.sqrt 5) / 8)) := by ring
          rw [this, hinv5, hc1c2_s1s2, hr_adj]
        · -- (2, 1)
          have : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4) *
                (Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4)) +
              -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8)) *
                (Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8)) =
              (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 *
                ((-(Real.sqrt 5 + 1) / 4) * ((Real.sqrt 5 - 1) / 4) -
                  Real.sqrt ((5 - Real.sqrt 5) / 8) * Real.sqrt ((5 + Real.sqrt 5) / 8)) := by ring
          rw [this, hinv5, hc1c2_s1s2, hr_adj]
        · -- (2, 3)
          have : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4) *
                (Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4)) +
              -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8)) *
                (Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8)) =
              (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 *
                (((Real.sqrt 5 - 1) / 4) ^ 2 - Real.sqrt ((5 + Real.sqrt 5) / 8) ^ 2) := by ring
          rw [this, hinv5, hc1s1_diff, hr_adj]
        · -- (3, 2)
          have : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4) *
                (Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4)) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8) *
                -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8)) =
              (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 *
                (((Real.sqrt 5 - 1) / 4) ^ 2 - Real.sqrt ((5 + Real.sqrt 5) / 8) ^ 2) := by ring
          rw [this, hinv5, hc1s1_diff, hr_adj]
        · -- (3, 4)
          have : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4) *
                (Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4)) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8) *
                -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8)) =
              (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 *
                ((-(Real.sqrt 5 + 1) / 4) * ((Real.sqrt 5 - 1) / 4) -
                  Real.sqrt ((5 - Real.sqrt 5) / 8) * Real.sqrt ((5 + Real.sqrt 5) / 8)) := by ring
          rw [this, hinv5, hc1c2_s1s2, hr_adj]
        · -- (4, 0)
          have : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4) * Real.sqrt ((Real.sqrt 5 - 1) / 5) +
              -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8)) * 0 =
              (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 * (-(Real.sqrt 5 + 1) / 4) := by ring
          rw [this, hinv5, hr_adj]
        · -- (4, 3)
          have : (1 / Real.sqrt 5) * (1 / Real.sqrt 5) +
              Real.sqrt ((Real.sqrt 5 - 1) / 5) * (-(Real.sqrt 5 + 1) / 4) *
                (Real.sqrt ((Real.sqrt 5 - 1) / 5) * ((Real.sqrt 5 - 1) / 4)) +
              -(Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 - Real.sqrt 5) / 8)) *
                (Real.sqrt ((Real.sqrt 5 - 1) / 5) * Real.sqrt ((5 + Real.sqrt 5) / 8)) =
              (1 / Real.sqrt 5) ^ 2 + Real.sqrt ((Real.sqrt 5 - 1) / 5) ^ 2 *
                ((-(Real.sqrt 5 + 1) / 4) * ((Real.sqrt 5 - 1) / 4) -
                  Real.sqrt ((5 - Real.sqrt 5) / 8) * Real.sqrt ((5 + Real.sqrt 5) / 8)) := by ring
          rw [this, hinv5, hc1c2_s1s2, hr_adj] }
  have hobj : lovaszObj pentagonLovaszWitness = Real.sqrt 5 := by
    unfold lovaszObj
    simp_rw [hdiag_val]
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]
    field_simp [h5_pos.ne']
    nlinarith
  refine ⟨fun R ρ => ?_, h2_lt_s5, ?_⟩
  · simpa using (odd_cycle_sq_sum_le_eq23 2 (by norm_num) R ρ).1
  · rw [← hobj]
    exact le_csSup (lovasz_bddAbove pentagonGraph) ⟨pentagonLovaszWitness, hfeas, rfl⟩

end OddHoleAndPentagon

section EntanglementWitness

/-- **Eq. (24) (Entanglement witness from Eq. (1))**:
For every separable two-qubit state represented as a convex mixture of product states with local
Bloch vectors `a_k, b_k : Fin 3 → ℝ` (`‖a_k‖² ≤ 1`, `‖b_k‖² ≤ 1`),
`⟨W⟩ = 1 - ⟨σ_x ⊗ σ_x⟩ - ⟨σ_y ⊗ σ_y⟩ + ⟨σ_z ⊗ σ_z⟩ ≥ 0`,
whereas the maximally entangled symmetric Bell state `|Ψ⁺⟩` (with correlators `(1, 1, -1)`)
violates this witness with value `-2`. -/
theorem entanglement_witness_sep_nonneg_eq24 {K : ℕ}
    (p : Fin K → ℝ) (hp : ∀ k, 0 ≤ p k) (hsum : ∑ k : Fin K, p k = 1)
    (a b : Fin K → Fin 3 → ℝ)
    (ha : ∀ k, a k 0 ^ 2 + a k 1 ^ 2 + a k 2 ^ 2 ≤ 1)
    (hb : ∀ k, b k 0 ^ 2 + b k 1 ^ 2 + b k 2 ^ 2 ≤ 1) :
    0 ≤ 1 - (∑ k : Fin K, p k * (a k 0 * b k 0)) -
          (∑ k : Fin K, p k * (a k 1 * b k 1)) +
          (∑ k : Fin K, p k * (a k 2 * b k 2)) := by
  have hprod : ∀ k : Fin K,
      0 ≤ 1 - a k 0 * b k 0 - a k 1 * b k 1 + a k 2 * b k 2 := by
    intro k
    have h1 := ha k
    have h2 := hb k
    nlinarith [sq_nonneg (a k 0 - b k 0), sq_nonneg (a k 1 - b k 1), sq_nonneg (a k 2 + b k 2)]
  have havg : 0 ≤ ∑ k : Fin K, p k * (1 - a k 0 * b k 0 - a k 1 * b k 1 + a k 2 * b k 2) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp k) (hprod k)
  have hexp : ∑ k : Fin K, p k * (1 - a k 0 * b k 0 - a k 1 * b k 1 + a k 2 * b k 2) =
      (∑ k : Fin K, p k) - (∑ k : Fin K, p k * (a k 0 * b k 0)) -
        (∑ k : Fin K, p k * (a k 1 * b k 1)) + (∑ k : Fin K, p k * (a k 2 * b k 2)) := by
    simp_rw [mul_add, mul_sub, mul_one, Finset.sum_add_distrib, Finset.sum_sub_distrib]
  rw [hexp, hsum] at havg
  exact havg

end EntanglementWitness

end
end QatlibQuantumInformation.Papers.StatePolyUR24
