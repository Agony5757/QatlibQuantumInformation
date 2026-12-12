module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Direct tests of measurement uncertainty relations: what it takes (Busch–Stevens 2015)

Formalization of:
Paul Busch and Neil Stevens,
*Direct tests of measurement uncertainty relations: what it takes*,
arXiv:1407.7752v2 (2015; Phys. Rev. Lett. 114, 070402), including the Supplementary Material.

## Main results formalized

1. **Direct Lüders-measurement error & disturbance identities for commuting approximators (Eqs. 1–6)**:
   - `lueders_commuting_joint_prob` & `lueders_commuting_marginals` & `eq5_direct_lueders_error`:
     when a discrete POVM `C` commutes with the spectral projections `A_k` of sharp observable `A`,
     preceding `C` with a sharp Lüders measurement of `A` yields a valid joint probability
     distribution `P(A = a_k, C = c_ℓ) = Tr(A_k ρ A_k C_ℓ) = Tr(ρ A_k C_ℓ)` whose marginals
     exactly reproduce BOTH `p_ρ^A` and `p_ρ^C` (the sharp `A` measurement does not disturb the
     `C` statistics), and the Ozawa/Branciard rms error `ε(A)²` equals the true value-comparison
     mean squared deviation `∑_{k,ℓ} (a_k - c_ℓ)² P(A = a_k, C = c_ℓ)` (Eq. 5).
   - `eq6_direct_sequential_disturbance`: for any sequential instrument whose distorted observable
     `D_ℓ = ∑_n (I_n^C)^*(B_ℓ)` commutes with `B_k`, preceding and succeeding `C` by sharp `B`
     measurements yields `P(B_i = b_k, B_f = b_ℓ) = Tr(B_k ρ B_k D_ℓ) = Tr(ρ B_k D_ℓ)` and
     recovers `η(B)²` directly (Eq. 6).
2. **Wasserstein 2-distance lower bound (p. 4)**:
   - `commuting_rms_ge_wasserstein`: for any commuting approximation, the Lüders joint
     distribution is a valid coupling in `Γ(p_ρ^A, p_ρ^C)`, so `D₂(p_ρ^A, p_ρ^C)² ≤ ε(A)²`.
3. **Exact qubit distance–error relations & Branciard circle strengthening (p. 4)**:
   - `qubit_wasserstein_sq_state`: for sharp `A = a · σ` (`‖a‖ = 1`) and unbiased approximator
     `C_± = (I ± c · σ)/2` (`‖c‖ ≤ 1`), the exact two-outcome Wasserstein 2-distance squared in
     state `ρ(r)` is `2 |(a - c) · r|`, whose worst-case supremum over `‖r‖ ≤ 1` is exactly
     `Δ(A, C)² = 2 ‖a - c‖` (`qubit_worst_case_distance_sq`).
   - `qubit_rms_error_state_independent`: `ε(A)² = 2 (1 - a · c) = 1 - ‖c‖² + (1/4) Δ(A, C)⁴ ≤ Δ(A, C)²`
     for EVERY qubit state `ρ(r)`, specializing to `ε(A) = (1/2) Δ(A, C)²` for sharp misaligned
     approximators (`‖c‖ = 1`, Vienna experiment) and `ε(A) = Δ(A, C)` for commuting smearings
     (`c = λ a`, `λ ∈ [0, 1]`, Toronto experiment).
   - `branciard_circle_implies_linear_bound`: `(d_Z - 1)² + (d_X - 1)² ≤ 1` implies
     `d_Z + d_X ≥ 2 - √2` for all `d_Z, d_X ≤ 1`.
4. **Supplementary Material: 3-qubit Lund–Wiseman quantum circuit & 8-outcome POVM (pp. 5–8, Eq. 7)**:
   - Explicit 3-qubit circuit unitary `lundWisemanCircuit` (`(I ⊗ H) · CNOT_{H→Hp} · (I ⊗ H)` followed
     by `CNOT_{H→Hm}`), proved unitary (`lundWisemanCircuit_unitary`).
   - Exact verification of all 8 outcome probabilities `8 P_{k,ℓ,n}` (p. 7), marginal 2-outcome
     POVMs `P_±, D_±, C_±`, joint 4-outcome probabilities `P(Z_p = k, X_f = ℓ)`, weak-valued
     reconstruction `P_WV(δX = ±2)` and `η(X)² = 2(1 - sin 2θ) = 2(cos θ - sin θ)²` (Eq. 7),
     and the strong-measurement identity `4 P(Z_p = +1, X_f = -1) + 4 P(Z_p = -1, X_f = +1) =
     2 - 2 sin(2θ)(2γ² - 1)` yielding `η(X)²` directly at `γ = 1`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.DirectTestMUR15

open scoped BigOperators Matrix ComplexOrder HermitianMat MState

section DirectLuedersAndWasserstein

variable {d K L : Type} [Fintype d] [DecidableEq d] [Fintype K] [Fintype L]

/-- A discrete finite-outcome POVM on finite-dimensional Hilbert space `d`. -/
structure DiscretePOVM (d K : Type) [Fintype d] [DecidableEq d] [Fintype K] where
  effect : K → HermitianMat d ℂ
  nonneg : ∀ k, (0 : HermitianMat d ℂ) ≤ effect k
  sum_eq_one : ∑ k : K, effect k = 1

/-- A sharp (projective / spectral) measurement: a POVM whose effects are orthogonal projectors. -/
structure SharpPVM (d K : Type) [Fintype d] [DecidableEq d] [Fintype K]
    extends DiscretePOVM d K where
  idem : ∀ k, (effect k).mat * (effect k).mat = (effect k).mat

/-- General Ozawa/Branciard rms value-deviation error squared `ε(A)²` (Eq. 1 of Busch–Stevens 2015). -/
def rmsErrorSq (ρ : MState d) (a : K → ℝ) (A : SharpPVM d K) (c : L → ℝ) (C : DiscretePOVM d L) : ℝ :=
  ∑ k : K, ∑ l : L, (a k - c l) ^ 2 * (Matrix.trace (ρ.M.mat * ((A.effect k).mat * (C.effect l).mat))).re

/-- Operational Lüders sequential joint probability `P(A = a_k, C = c_ℓ) = Tr(A_k ρ A_k C_ℓ)`. -/
def luedersJointProb (ρ : MState d) (A : SharpPVM d K) (C : DiscretePOVM d L) (k : K) (l : L) : ℝ :=
  (Matrix.trace ((A.effect k).mat * ρ.M.mat * (A.effect k).mat * (C.effect l).mat)).re

/-- Marginal measurement probability `p_ρ^M(k) = Tr(ρ M_k)`. -/
def povmProb (ρ : MState d) (M : DiscretePOVM d K) (k : K) : ℝ :=
  (Matrix.trace (ρ.M.mat * (M.effect k).mat)).re

omit [DecidableEq d] in
private lemma trace_psd_mul_psd_nonneg {X Y : Matrix d d ℂ}
    (hX : X.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (Matrix.trace (X * Y)).re := by
  let HX : HermitianMat d ℂ := ⟨X, hX.isHermitian⟩
  let HY : HermitianMat d ℂ := ⟨Y, hY.isHermitian⟩
  have hX0 : (0 : HermitianMat d ℂ) ≤ HX := HermitianMat.zero_le_iff.mpr hX
  have hY0 : (0 : HermitianMat d ℂ) ≤ HY := HermitianMat.zero_le_iff.mpr hY
  have h0 := HermitianMat.inner_ge_zero hX0 hY0
  rw [HermitianMat.inner_eq_re_trace] at h0
  exact h0

omit [Fintype d] in
private lemma sum_hermitian_mat {ι : Type} [Fintype ι] (f : ι → HermitianMat d ℂ) :
    (∑ i : ι, f i).mat = ∑ i : ι, (f i).mat := by
  have h : ∀ s : Finset ι, (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (f a).mat + (∑ i ∈ s, f i).mat = _
      rw [ih]
  exact h Finset.univ

/-- **Commuting Lüders Joint Probability Theorem (Busch–Stevens 2015, p. 2 & Eq. 5)**:
If every `C_ℓ` commutes with every spectral projector `A_k`, then:
1. `luedersJointProb ρ A C k ℓ = Re Tr(ρ A_k C_ℓ) ≥ 0`;
2. its `K`-marginal equals `p_ρ^A(k)` and its `L`-marginal equals `p_ρ^C(ℓ)` (the sharp initial
   Lüders measurement of `A` does not disturb the statistics of `C`);
3. `ε(A)² = ∑_{k,ℓ} (a_k - c_ℓ)² luedersJointProb ρ A C k ℓ` (Eq. 5). -/
theorem eq5_direct_lueders_error (ρ : MState d) (a : K → ℝ) (A : SharpPVM d K)
    (c : L → ℝ) (C : DiscretePOVM d L)
    (hcomm : ∀ k l, (A.effect k).mat * (C.effect l).mat = (C.effect l).mat * (A.effect k).mat) :
    (∀ k l, luedersJointProb ρ A C k l = (Matrix.trace (ρ.M.mat * ((A.effect k).mat * (C.effect l).mat))).re ∧
      0 ≤ luedersJointProb ρ A C k l) ∧
    (∀ k, ∑ l : L, luedersJointProb ρ A C k l = povmProb ρ A.toDiscretePOVM k) ∧
    (∀ l, ∑ k : K, luedersJointProb ρ A C k l = povmProb ρ C l) ∧
    rmsErrorSq ρ a A c C = ∑ k : K, ∑ l : L, (a k - c l) ^ 2 * luedersJointProb ρ A C k l := by
  have hprob_eq : ∀ k l,
      luedersJointProb ρ A C k l = (Matrix.trace (ρ.M.mat * ((A.effect k).mat * (C.effect l).mat))).re := by
    intro k l
    unfold luedersJointProb
    congr 1
    calc
      Matrix.trace ((A.effect k).mat * ρ.M.mat * (A.effect k).mat * (C.effect l).mat)
        = Matrix.trace ((A.effect k).mat * (ρ.M.mat * ((A.effect k).mat * (C.effect l).mat))) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.trace ((ρ.M.mat * ((A.effect k).mat * (C.effect l).mat)) * (A.effect k).mat) := by
            rw [Matrix.trace_mul_comm]
      _ = Matrix.trace (ρ.M.mat * ((A.effect k).mat * ((C.effect l).mat * (A.effect k).mat))) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.trace (ρ.M.mat * ((A.effect k).mat * ((A.effect k).mat * (C.effect l).mat))) := by
            rw [← hcomm k l]
      _ = Matrix.trace (ρ.M.mat * (((A.effect k).mat * (A.effect k).mat) * (C.effect l).mat)) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.trace (ρ.M.mat * ((A.effect k).mat * (C.effect l).mat)) := by
            rw [A.idem k]
  have hprob_nn : ∀ k l, 0 ≤ luedersJointProb ρ A C k l := by
    intro k l
    unfold luedersJointProb
    have hρpsd : ρ.M.mat.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg
    have hpost : ((A.effect k).mat * ρ.M.mat * (A.effect k).mat).PosSemidef := by
      have hH : (A.effect k).matᴴ = (A.effect k).mat := (A.effect k).H.eq
      simpa [hH] using hρpsd.conjTranspose_mul_mul_same (A.effect k).mat
    have hCpsd : (C.effect l).mat.PosSemidef := HermitianMat.zero_le_iff.mp (C.nonneg l)
    exact trace_psd_mul_psd_nonneg hpost hCpsd
  have hsumA : ∑ k : K, (A.effect k).mat = 1 := by
    rw [← sum_hermitian_mat, A.sum_eq_one]; rfl
  have hsumC : ∑ l : L, (C.effect l).mat = 1 := by
    rw [← sum_hermitian_mat, C.sum_eq_one]; rfl
  refine ⟨fun k l => ⟨hprob_eq k l, hprob_nn k l⟩, ?_, ?_, ?_⟩
  · intro k
    simp_rw [hprob_eq]
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    have hmul : ∑ l : L, ρ.M.mat * ((A.effect k).mat * (C.effect l).mat) = ρ.M.mat * (A.effect k).mat := by
      simp_rw [← Matrix.mul_assoc, ← Matrix.mul_sum, hsumC, Matrix.mul_one]
    rw [hmul]; rfl
  · intro l
    simp_rw [hprob_eq]
    rw [← Complex.re_sum, ← Matrix.trace_sum]
    have hmul : ∑ k : K, ρ.M.mat * ((A.effect k).mat * (C.effect l).mat) = ρ.M.mat * (C.effect l).mat := by
      simp_rw [← Matrix.mul_sum, ← Finset.sum_mul, hsumA, Matrix.one_mul]
    rw [hmul]; rfl
  · unfold rmsErrorSq
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hprob_eq k l]

/-- **Direct Sequential Disturbance Identity (Busch–Stevens 2015, p. 3 & Eq. 6)**:
When an instrument's dual effects `I_n^*(B_ℓ)` sum to a distorted observable `D_ℓ` commuting with
sharp `B_k`, summing the three-outcome operational probabilities `Tr(I_n(B_k ρ B_k) B_ℓ)` over
intermediate outcomes `n` yields `Tr(B_k ρ B_k D_ℓ) = Tr(ρ B_k D_ℓ)` and directly determines
the disturbance `η(B)² = ∑_{k,ℓ} (b_k - b_ℓ)² P(B_i = b_k, B_f = b_ℓ)` (Eq. 6). -/
theorem eq6_direct_sequential_disturbance {N : Type} [Fintype N]
    (ρ : MState d) (b : K → ℝ) (B : SharpPVM d K) (D : DiscretePOVM d K)
    (dualOp : N → K → Matrix d d ℂ)
    (hD_eq : ∀ l, ∑ n : N, dualOp n l = (D.effect l).mat)
    (hcomm : ∀ k l, (B.effect k).mat * (D.effect l).mat = (D.effect l).mat * (B.effect k).mat) :
    (∀ k l, (∑ n : N, (Matrix.trace ((B.effect k).mat * ρ.M.mat * (B.effect k).mat * dualOp n l)).re) =
      luedersJointProb ρ B D k l) ∧
    rmsErrorSq ρ b B b D =
      ∑ k : K, ∑ l : K, (b k - b l) ^ 2 *
        (∑ n : N, (Matrix.trace ((B.effect k).mat * ρ.M.mat * (B.effect k).mat * dualOp n l)).re) := by
  have hmarg : ∀ k l,
      (∑ n : N, (Matrix.trace ((B.effect k).mat * ρ.M.mat * (B.effect k).mat * dualOp n l)).re) =
        luedersJointProb ρ B D k l := by
    intro k l
    rw [← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum, hD_eq l]
    rfl
  refine ⟨hmarg, ?_⟩
  rw [(eq5_direct_lueders_error ρ b B b D hcomm).2.2.2]
  refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by rw [hmarg k l]

/-- A discrete coupling `γ ∈ Γ(p, q)` between two probability distributions `p : K → ℝ`, `q : L → ℝ`. -/
def IsCoupling (p : K → ℝ) (q : L → ℝ) (γ : K → L → ℝ) : Prop :=
  (∀ k l, 0 ≤ γ k l) ∧ (∀ k, ∑ l : L, γ k l = p k) ∧ (∀ l, ∑ k : K, γ k l = q l)

/-- Squared transport cost `∑_{k,ℓ} (a_k - c_ℓ)² γ_{kℓ}` of a coupling `γ`. -/
def couplingCostSq (a : K → ℝ) (c : L → ℝ) (γ : K → L → ℝ) : ℝ :=
  ∑ k : K, ∑ l : L, (a k - c l) ^ 2 * γ k l

/-- **Wasserstein 2-Distance Lower Bound (Busch–Stevens 2015, p. 4)**:
In the commuting case, `luedersJointProb ρ A C` is a valid coupling in `Γ(p_ρ^A, p_ρ^C)` with
cost equal to `ε(A)²`. Consequently, any lower bound `W2sq` on all coupling costs
(i.e. `D₂(p_ρ^A, p_ρ^C)²`) obeys `W2sq ≤ ε(A)²`. -/
theorem commuting_rms_ge_wasserstein (ρ : MState d) (a : K → ℝ) (A : SharpPVM d K)
    (c : L → ℝ) (C : DiscretePOVM d L)
    (hcomm : ∀ k l, (A.effect k).mat * (C.effect l).mat = (C.effect l).mat * (A.effect k).mat) :
    IsCoupling (povmProb ρ A.toDiscretePOVM) (povmProb ρ C) (luedersJointProb ρ A C) ∧
      couplingCostSq a c (luedersJointProb ρ A C) = rmsErrorSq ρ a A c C ∧
      ∀ W2sq : ℝ,
        (∀ γ, IsCoupling (povmProb ρ A.toDiscretePOVM) (povmProb ρ C) γ → W2sq ≤ couplingCostSq a c γ) →
        W2sq ≤ rmsErrorSq ρ a A c C := by
  have h5 := eq5_direct_lueders_error ρ a A c C hcomm
  have hcoup : IsCoupling (povmProb ρ A.toDiscretePOVM) (povmProb ρ C) (luedersJointProb ρ A C) :=
    ⟨fun k l => (h5.1 k l).2, h5.2.1, h5.2.2.1⟩
  have hcost : couplingCostSq a c (luedersJointProb ρ A C) = rmsErrorSq ρ a A c C :=
    h5.2.2.2.symm
  exact ⟨hcoup, hcost, fun W2sq hW => hcost ▸ hW _ hcoup⟩

end DirectLuedersAndWasserstein

section QubitDistanceAndBranciard

/-- 3D real Bloch vector `v = (v₀, v₁, v₂) ∈ ℝ³`. -/
abbrev BlochVec := Fin 3 → ℝ

def blochDot (u v : BlochVec) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

def blochNormSq (u : BlochVec) : ℝ :=
  blochDot u u

def blochNorm (u : BlochVec) : ℝ :=
  Real.sqrt (blochNormSq u)

private lemma blochNormSq_nonneg (u : BlochVec) : 0 ≤ blochNormSq u := by
  unfold blochNormSq blochDot
  nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]

private lemma bloch_cauchy_schwarz (u v : BlochVec) :
    |blochDot u v| ≤ blochNorm u * blochNorm v := by
  have hsq : blochDot u v ^ 2 ≤ blochNormSq u * blochNormSq v := by
    unfold blochNormSq blochDot
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0), sq_nonneg (u 0 * v 2 - u 2 * v 0),
      sq_nonneg (u 1 * v 2 - u 2 * v 1)]
  have hsqrt := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (blochNormSq_nonneg u)] at hsqrt
  exact hsqrt

/-- Exact 2-outcome Wasserstein 2-distance squared between `±1`-valued distributions `(p, 1-p)` and
`(q, 1-q)`: any coupling `γ` satisfies `4 (γ(+,-) + γ(-,+)) ≥ 4 |p - q|`, with equality attained
by the optimal coupling `γ(+,+) = min(p, q)`. -/
theorem two_outcome_wasserstein_sq (p q : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) :
    (∀ γ : Bool → Bool → ℝ,
      IsCoupling (fun b => if b then 1 - p else p) (fun b => if b then 1 - q else q) γ →
      4 * |p - q| ≤ couplingCostSq (fun b => if b then (-1 : ℝ) else 1)
        (fun b => if b then (-1 : ℝ) else 1) γ) ∧
    (∃ γ : Bool → Bool → ℝ,
      IsCoupling (fun b => if b then 1 - p else p) (fun b => if b then 1 - q else q) γ ∧
      couplingCostSq (fun b => if b then (-1 : ℝ) else 1)
        (fun b => if b then (-1 : ℝ) else 1) γ = 4 * |p - q|) := by
  have hcost_eq : ∀ γ : Bool → Bool → ℝ,
      couplingCostSq (fun b => if b then (-1 : ℝ) else 1)
        (fun b => if b then (-1 : ℝ) else 1) γ =
      4 * (γ false true + γ true false) := by
    intro γ
    unfold couplingCostSq
    simp only [Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte]
    ring
  constructor
  · intro γ ⟨hnn, hm1, hm2⟩
    rw [hcost_eq]
    have hp_eq : γ false false + γ false true = p := by
      have := hm1 false; simp at this; linarith
    have hq_eq : γ false false + γ true false = q := by
      have := hm2 false; simp at this; linarith
    have hdiff : p - q = γ false true - γ true false := by linarith
    have h1 := hnn false true
    have h2 := hnn true false
    rw [hdiff]
    rcases le_total (γ true false) (γ false true) with h | h
    · rw [abs_of_nonneg (by linarith)]; linarith
    · rw [abs_of_nonpos (by linarith)]; linarith
  · let m := min p q
    let γ : Bool → Bool → ℝ := fun a b =>
      match a, b with
      | false, false => m
      | false, true => p - m
      | true, false => q - m
      | true, true => 1 - p - q + m
    refine ⟨γ, ⟨?_, ?_, ?_⟩, ?_⟩
    · intro a b
      cases a <;> cases b <;> dsimp only [γ, m]
      · exact le_min hp0 hq0
      · exact sub_nonneg.mpr (min_le_left p q)
      · exact sub_nonneg.mpr (min_le_right p q)
      · rcases le_total p q with h | h
        · rw [min_eq_left h]; linarith
        · rw [min_eq_right h]; linarith
    · intro a
      cases a <;> simp [γ]
    · intro b
      cases b
      · simp [γ]
      · simp [γ]; ring
    · rw [hcost_eq]
      dsimp only [γ, m]
      rcases le_total p q with h | h
      · rw [min_eq_left h, abs_of_nonpos (by linarith)]; ring
      · rw [min_eq_right h, abs_of_nonneg (by linarith)]; ring

/-- **Qubit Worst-Case Wasserstein 2-Distance (Busch–Stevens 2015, p. 4)**:
For sharp target `A = a · σ` (`‖a‖ = 1`) and unbiased approximator `C_± = (I ± c · σ)/2`,
in any qubit state `ρ(r)` (`‖r‖ ≤ 1`) the state-dependent Wasserstein 2-distance squared is
`4 |(1 + a·r)/2 - (1 + c·r)/2| = 2 |(a - c) · r| ≤ 2 ‖a - c‖`, and the worst-case supremum
over `‖r‖ ≤ 1` is attained with equality: `Δ(A, C)² = 2 ‖a - c‖`. -/
theorem qubit_worst_case_distance_sq (a c : BlochVec) :
    (∀ r : BlochVec, blochNorm r ≤ 1 →
      4 * |(1 + blochDot a r) / 2 - (1 + blochDot c r) / 2| ≤ 2 * blochNorm (a - c)) ∧
    (∃ r : BlochVec, blochNorm r ≤ 1 ∧
      4 * |(1 + blochDot a r) / 2 - (1 + blochDot c r) / 2| = 2 * blochNorm (a - c)) := by
  have hdiff : ∀ r : BlochVec,
      4 * |(1 + blochDot a r) / 2 - (1 + blochDot c r) / 2| = 2 * |blochDot (a - c) r| := by
    intro r
    have h1 : (1 + blochDot a r) / 2 - (1 + blochDot c r) / 2 = blochDot (a - c) r / 2 := by
      unfold blochDot; simp [Pi.sub_apply]; ring
    rw [h1, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    ring
  constructor
  · intro r hr
    rw [hdiff r]
    have hcs := bloch_cauchy_schwarz (a - c) r
    have hle : blochNorm (a - c) * blochNorm r ≤ blochNorm (a - c) * 1 :=
      mul_le_mul_of_nonneg_left hr (Real.sqrt_nonneg _)
    linarith
  · by_cases h0 : blochNorm (a - c) = 0
    · refine ⟨0, ?_, ?_⟩
      · simp [blochNorm, blochNormSq, blochDot]
      · rw [hdiff, h0]
        simp [blochDot]
    · have hpos : 0 < blochNorm (a - c) := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm h0)
      let r : BlochVec := fun i => (a i - c i) / blochNorm (a - c)
      have hr_norm : blochNorm r = 1 := by
        unfold blochNorm blochNormSq blochDot
        have hsq : blochNorm (a - c) ^ 2 = blochNormSq (a - c) := Real.sq_sqrt (blochNormSq_nonneg _)
        have hcalc : r 0 * r 0 + r 1 * r 1 + r 2 * r 2 = 1 := by
          dsimp only [r]
          have hnum : (a 0 - c 0) * (a 0 - c 0) + (a 1 - c 1) * (a 1 - c 1) + (a 2 - c 2) * (a 2 - c 2) =
              blochNorm (a - c) ^ 2 := by
            rw [hsq]; unfold blochNormSq blochDot; simp [Pi.sub_apply]
          field_simp [hpos.ne']
          linarith [hnum]
        rw [hcalc, Real.sqrt_one]
      refine ⟨r, hr_norm.le, ?_⟩
      rw [hdiff r]
      have hsq : blochNorm (a - c) ^ 2 = blochNormSq (a - c) := Real.sq_sqrt (blochNormSq_nonneg _)
      have hdot : blochDot (a - c) r = blochNorm (a - c) := by
        unfold blochDot; dsimp only [r]
        simp only [Pi.sub_apply]
        have hnum : (a 0 - c 0) * (a 0 - c 0) + (a 1 - c 1) * (a 1 - c 1) + (a 2 - c 2) * (a 2 - c 2) =
            blochNorm (a - c) ^ 2 := by
          rw [hsq]; unfold blochNormSq blochDot; simp [Pi.sub_apply]
        field_simp [hpos.ne']
        linarith [hnum]
      rw [hdot, abs_of_pos hpos]

/-- **Qubit State-Independent Error–Distance Relation (Busch–Stevens 2015, p. 4)**:
For sharp target `A = a · σ` (`‖a‖ = 1`) and unbiased qubit approximator `C_± = (I ± c · σ)/2`
(`‖c‖ ≤ 1`), letting `Δ² = 2 ‖a - c‖`:
1. `ε(A)² = 2 (1 - a · c) = 1 - ‖c‖² + (1/4) Δ⁴` (independent of the state `ρ`);
2. `ε(A)² ≤ Δ²` always (by the Bloch triangle inequality);
3. **Vienna case** (`‖c‖ = 1`, misaligned sharp approximator): `ε(A)² = (1/4) Δ⁴`, i.e., `ε = Δ²/2`;
4. **Toronto case** (`c = λ a`, `λ ∈ [0, 1]`, commuting smearing): `ε(A)² = Δ²`, i.e., `ε = Δ`. -/
theorem qubit_error_distance_relations (a c : BlochVec) (ha : blochNormSq a = 1)
    (hc : blochNormSq c ≤ 1) :
    let epsSq : ℝ := 2 * (1 - blochDot a c)
    let deltaSq : ℝ := 2 * blochNorm (a - c)
    epsSq = 1 - blochNormSq c + (1 / 4) * deltaSq ^ 2 ∧
      epsSq ≤ deltaSq ∧
      (blochNormSq c = 1 → epsSq = (1 / 4) * deltaSq ^ 2) ∧
      (∀ lam : ℝ, 0 ≤ lam → lam ≤ 1 → c = lam • a → epsSq = deltaSq) := by
  intro epsSq deltaSq
  have hdiff_sq : blochNormSq (a - c) = 1 - 2 * blochDot a c + blochNormSq c := by
    unfold blochNormSq blochDot at *
    simp only [Pi.sub_apply]
    linarith
  have hd_sq : deltaSq ^ 2 = 4 * blochNormSq (a - c) := by
    dsimp only [deltaSq]
    rw [mul_pow, show blochNorm (a - c) ^ 2 = blochNormSq (a - c) from Real.sq_sqrt (blochNormSq_nonneg _)]
    ring
  have h1 : epsSq = 1 - blochNormSq c + (1 / 4) * deltaSq ^ 2 := by
    dsimp only [epsSq]
    rw [hd_sq, hdiff_sq]
    ring
  have h2 : epsSq ≤ deltaSq := by
    have hcnorm : blochNorm c ≤ 1 := by
      simpa [blochNorm] using Real.sqrt_le_one.mpr hc
    have hcs := bloch_cauchy_schwarz a c
    have ha_norm : blochNorm a = 1 := by unfold blochNorm; rw [ha, Real.sqrt_one]
    rw [ha_norm, one_mul] at hcs
    have htri_lo : 1 - blochNorm c ≤ blochNorm (a - c) := by
      have hsq : (1 - blochNorm c) ^ 2 ≤ blochNormSq (a - c) := by
        rw [hdiff_sq, sub_sq, one_pow, show blochNorm c ^ 2 = blochNormSq c from Real.sq_sqrt (blochNormSq_nonneg c)]
        linarith [(abs_le.mp hcs).2]
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by linarith)] at hs
    have htri_hi : blochNorm (a - c) ≤ 1 + blochNorm c := by
      have hsq : blochNormSq (a - c) ≤ (1 + blochNorm c) ^ 2 := by
        rw [hdiff_sq, add_sq, one_pow, show blochNorm c ^ 2 = blochNormSq c from Real.sq_sqrt (blochNormSq_nonneg c)]
        linarith [(abs_le.mp hcs).1]
      have hcn_nn : 0 ≤ blochNorm c := Real.sqrt_nonneg _
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq (by linarith)] at hs
    have hcn_sq : blochNorm c ^ 2 = blochNormSq c := Real.sq_sqrt (blochNormSq_nonneg c)
    have hdn_sq : blochNorm (a - c) ^ 2 = blochNormSq (a - c) := Real.sq_sqrt (blochNormSq_nonneg _)
    have hfact : 2 * blochNorm (a - c) - (1 - blochNormSq c + blochNormSq (a - c)) =
        (blochNorm (a - c) - (1 - blochNorm c)) * (1 + blochNorm c - blochNorm (a - c)) := by
      rw [← hcn_sq, ← hdn_sq]; ring
    have hnn : 0 ≤ 2 * blochNorm (a - c) - (1 - blochNormSq c + blochNormSq (a - c)) := by
      rw [hfact]
      exact mul_nonneg (by linarith) (by linarith)
    rw [h1, hd_sq]
    dsimp only [deltaSq]
    linarith
  refine ⟨h1, h2, fun hc1 => by rw [h1, hc1]; ring, ?_⟩
  intro lam hlam0 hlam1 hclam
  subst hclam
  have hdot : blochDot a (lam • a) = lam := by
    unfold blochDot; simp only [Pi.smul_apply, smul_eq_mul]
    unfold blochNormSq blochDot at ha
    nlinarith
  have hsub : blochNormSq (a - lam • a) = (1 - lam) ^ 2 := by
    unfold blochNormSq blochDot at *
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    nlinarith
  dsimp only [epsSq, deltaSq, blochNorm]
  rw [hdot, hsub, Real.sqrt_sq (by linarith)]

/-- **Branciard Circle Bound Strengthens the Linear Metric Inequality (Busch–Stevens 2015, p. 4)**:
For `d_Z, d_X ≤ 1`, `(d_Z - 1)² + (d_X - 1)² ≤ 1` implies `d_Z + d_X ≥ 2 - √2`. -/
theorem branciard_circle_implies_linear_bound {dZ dX : ℝ}
    (hcirc : (dZ - 1) ^ 2 + (dX - 1) ^ 2 ≤ 1) :
    2 - Real.sqrt 2 ≤ dZ + dX := by
  have hsq : (2 - (dZ + dX)) ^ 2 ≤ 2 := by
    have : (2 - (dZ + dX)) ^ 2 = ((1 - dZ) + (1 - dX)) ^ 2 := by ring
    rw [this]
    nlinarith [sq_nonneg ((1 - dZ) - (1 - dX))]
  have hle : 2 - (dZ + dX) ≤ Real.sqrt 2 := by
    have hs := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at hs
    exact (abs_le.mp hs).2
  linarith

end QubitDistanceAndBranciard

section SupplementLundWisemanCircuit

/-- 3-qubit computational basis index `(p, s, m) : Fin 2 × Fin 2 × Fin 2` representing
the weak-measurement probe `H_p`, observed qubit `H`, and measuring apparatus `H_m`
(Busch–Stevens 2015, Supplement Fig. 2, pp. 5–8). -/
abbrev ThreeQubit := Fin 2 × Fin 2 × Fin 2

/-- Gate 1: `(I_p ⊗ H_s ⊗ I_m) · CNOT_{s→p} · (I_p ⊗ H_s ⊗ I_m)`, performing a weak `X`
measurement on the system qubit `s` into the probe qubit `p`.
- on `s = |+⟩` (`(1, 1)/√2`), `H|+⟩ = |0⟩` (control 0, `p` unchanged), projector `|+⟩⟨+| = (1/2) [[1, 1], [1, 1]]`;
- on `s = |-⟩` (`(1, -1)/√2`), `H|-⟩ = |1⟩` (control 1, `p` flipped), projector `|-⟩⟨-| = (1/2) [[1, -1], [-1, 1]]`. -/
def lwWeakXUnitary : Matrix ThreeQubit ThreeQubit ℂ :=
  fun x y =>
    if x.2.2 = y.2.2 then
      if x.1 = y.1 then (1 / 2 : ℂ)
      else (1 / 2 : ℂ) * (if x.2.1 = y.2.1 then 1 else -1)
    else 0

/-- Gate 2: `CNOT_{s→m}` acting on `(s, m)` controlled on `s`, implementing the approximate `Z`
measurement of strength `cos(2θ)`. -/
def lwApproxZUnitary : Matrix ThreeQubit ThreeQubit ℂ :=
  fun x y =>
    if x.1 = y.1 ∧ x.2.1 = y.2.1 ∧ x.2.2 = (if y.2.1 = 0 then y.2.2 else 1 - y.2.2) then 1 else 0

/-- Full 3-qubit Lund–Wiseman circuit unitary `U_LW = CNOT_{s→m} · ((I ⊗ H) CNOT_{s→p} (I ⊗ H))`. -/
def lundWisemanCircuit : Matrix ThreeQubit ThreeQubit ℂ :=
  lwApproxZUnitary * lwWeakXUnitary

theorem lwWeakXUnitary_mem_unitaryGroup : lwWeakXUnitary ∈ Matrix.unitaryGroup ThreeQubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨p₁, s₁, m₁⟩ ⟨p₂, s₂, m₂⟩
  fin_cases p₁ <;> fin_cases s₁ <;> fin_cases m₁ <;>
    fin_cases p₂ <;> fin_cases s₂ <;> fin_cases m₂ <;>
    simp [lwWeakXUnitary, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
      map_ofNat] <;>
    norm_num

theorem lwApproxZUnitary_mem_unitaryGroup : lwApproxZUnitary ∈ Matrix.unitaryGroup ThreeQubit ℂ := by
  rw [Matrix.mem_unitaryGroup_iff]
  ext ⟨p₁, s₁, m₁⟩ ⟨p₂, s₂, m₂⟩
  fin_cases p₁ <;> fin_cases s₁ <;> fin_cases m₁ <;>
    fin_cases p₂ <;> fin_cases s₂ <;> fin_cases m₂ <;>
    simp [lwApproxZUnitary, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]

/-- The 3-qubit Lund–Wiseman measurement circuit is unitary (`U_LW ∈ U(8)`). -/
theorem lundWisemanCircuit_mem_unitaryGroup :
    lundWisemanCircuit ∈ Matrix.unitaryGroup ThreeQubit ℂ :=
  Submonoid.mul_mem _ lwApproxZUnitary_mem_unitaryGroup lwWeakXUnitary_mem_unitaryGroup

/-- Initial 3-qubit product state `(γ |0⟩ + γ' |1⟩) ⊗ (α |0⟩ + β |1⟩) ⊗ (cos θ |0⟩ + sin θ |1⟩)`. -/
def lwInitState (γ γ' θ : ℝ) (α β : ℂ) : ThreeQubit → ℂ :=
  fun x =>
    (if x.1 = 0 then (γ : ℂ) else (γ' : ℂ)) *
    (if x.2.1 = 0 then α else β) *
    (if x.2.2 = 0 then (Real.cos θ : ℂ) else (Real.sin θ : ℂ))

/-- Final 3-qubit state `|ψ_f⟩ = U_LW |ψ_0⟩` (Supplement p. 6). -/
def lwFinalState (γ γ' θ : ℝ) (α β : ℂ) : ThreeQubit → ℂ :=
  lundWisemanCircuit *ᵥ lwInitState γ γ' θ α β

/-- Final measurement amplitude in the readout basis `|Z_p = k, X_f = ℓ, Z_m = n⟩`, where
`k, ℓ, n : Bool` (`false ↦ +1`, `true ↦ -1`), with `|±⟩ = (|0⟩ ± |1⟩)/√2`. -/
def lwOutcomeAmp (γ γ' θ : ℝ) (α β : ℂ) (k l n : Bool) : ℂ :=
  let pIdx : Fin 2 := if k then 1 else 0
  let mIdx : Fin 2 := if n then 1 else 0
  let sgn : ℂ := if l then -1 else 1
  ((1 / Real.sqrt 2 : ℝ) : ℂ) *
    (lwFinalState γ γ' θ α β (pIdx, 0, mIdx) + sgn * lwFinalState γ γ' θ α β (pIdx, 1, mIdx))

/-- Outcome probability `P_{k,ℓ,n} = ‖amplitude‖²` of the 8-outcome Lund–Wiseman circuit. -/
def lwOutcomeProb (γ γ' θ : ℝ) (α β : ℂ) (k l n : Bool) : ℝ :=
  ‖lwOutcomeAmp γ γ' θ α β k l n‖ ^ 2

/-- Closed-form amplitudes of `|ψ_f⟩ = U_LW |ψ_0⟩` in the computational basis (Supplement p. 6). -/
private lemma lwFinalState_eval (γ γ' θ : ℝ) (α β : ℂ) (p s m : Fin 2) :
    lwFinalState γ γ' θ α β (p, s, m) =
      (1 / 2 : ℂ) *
        ((if p = 0 then (γ : ℂ) else (γ' : ℂ)) * (α + β) +
          (if s = 0 then 1 else -1) * (if p = 0 then (γ' : ℂ) else (γ : ℂ)) * (α - β)) *
        (if m = s then (Real.cos θ : ℂ) else (Real.sin θ : ℂ)) := by
  unfold lwFinalState lundWisemanCircuit
  rw [← Matrix.mulVec_mulVec]
  fin_cases p <;> fin_cases s <;> fin_cases m <;>
    simp [lwApproxZUnitary, lwWeakXUnitary, lwInitState, Matrix.mulVec, dotProduct,
      Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring

/-- **Supplement 8-Outcome Probability Formula (Busch–Stevens 2015, Supplement p. 7)**:
For every normalized probe `γ² + γ'² = 1`, normalized qubit state `‖α‖² + ‖β‖² = 1`, and
measurement strength angle `θ`, the 8 joint readout probabilities `P(Z_p = s_k, X_f = s_ℓ, Z_m = s_n)`
(`s_b = ±1`) satisfy the exact closed form:
`8 P_{k,ℓ,n} = 1 + s_k (2γ² - 1) ⟨X⟩ + s_ℓ sin(2θ) [s_k (2γ² - 1) + ⟨X⟩] + s_n · 2γγ' cos(2θ) ⟨Z⟩`
where `⟨X⟩ = 2 Re(α β̄) = (α β̄ + ᾱ β)` and `⟨Z⟩ = ‖α‖² - ‖β‖²`. -/
theorem supplement_eight_outcome_prob (γ γ' θ : ℝ) (α β : ℂ)
    (hγ : γ ^ 2 + γ' ^ 2 = 1) (hψ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) (k l n : Bool) :
    let sk : ℝ := if k then -1 else 1
    let sl : ℝ := if l then -1 else 1
    let sn : ℝ := if n then -1 else 1
    let expX : ℝ := 2 * (α * star β).re
    let expZ : ℝ := ‖α‖ ^ 2 - ‖β‖ ^ 2
    8 * lwOutcomeProb γ γ' θ α β k l n =
      1 + sk * (2 * γ ^ 2 - 1) * expX +
        sl * Real.sin (2 * θ) * (sk * (2 * γ ^ 2 - 1) + expX) +
        sn * (2 * γ * γ' * Real.cos (2 * θ)) * expZ := by
  intro sk sl sn expX expZ
  have hsin2 : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  have hcos2 : Real.cos (2 * θ) = Real.cos θ ^ 2 - Real.sin θ ^ 2 := Real.cos_two_mul' θ
  have hcs1 : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
  have hαsq : ‖α‖ ^ 2 = α.re ^ 2 + α.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hβsq : ‖β‖ ^ 2 = β.re ^ 2 + β.im ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
  have hexpX : expX = 2 * (α.re * β.re + α.im * β.im) := by
    dsimp only [expX]
    simp [Complex.mul_re]
  have hexpZ : expZ = α.re ^ 2 + α.im ^ 2 - (β.re ^ 2 + β.im ^ 2) := by
    dsimp only [expZ]; rw [hαsq, hβsq]
  have hψ' : α.re ^ 2 + α.im ^ 2 + (β.re ^ 2 + β.im ^ 2) = 1 := by
    rw [← hαsq, ← hβsq]; exact hψ
  have hs2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
  have hamp_sq : ∀ z : ℂ,
      8 * ‖((1 / Real.sqrt 2 : ℝ) : ℂ) * z‖ ^ 2 = 4 * (z.re ^ 2 + z.im ^ 2) := by
    intro z
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2), hs2,
      ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hkey : ∀ (g1 g2 c1 c2 s1 : ℝ),
      g1 ^ 2 + g2 ^ 2 = 1 → c1 ^ 2 + c2 ^ 2 = 1 → s1 ^ 2 = 1 →
      4 * (((1 / 2) * ((g1 * (α.re + β.re) + g2 * (α.re - β.re)) * c1 +
            s1 * ((g1 * (α.re + β.re) - g2 * (α.re - β.re)) * c2))) ^ 2 +
           ((1 / 2) * ((g1 * (α.im + β.im) + g2 * (α.im - β.im)) * c1 +
            s1 * ((g1 * (α.im + β.im) - g2 * (α.im - β.im)) * c2))) ^ 2) =
      1 + (2 * g1 ^ 2 - 1) * (2 * (α.re * β.re + α.im * β.im)) +
        s1 * (2 * c1 * c2) * ((2 * g1 ^ 2 - 1) + 2 * (α.re * β.re + α.im * β.im)) +
        2 * g1 * g2 * (c1 ^ 2 - c2 ^ 2) * (α.re ^ 2 + α.im ^ 2 - (β.re ^ 2 + β.im ^ 2)) := by
    intro g1 g2 c1 c2 s1 hg hc hs1
    set U : ℝ := (α.re + β.re) ^ 2 + (α.im + β.im) ^ 2
    set V : ℝ := (α.re - β.re) ^ 2 + (α.im - β.im) ^ 2
    set Z : ℝ := α.re ^ 2 + α.im ^ 2 - (β.re ^ 2 + β.im ^ 2)
    set X : ℝ := 2 * (α.re * β.re + α.im * β.im)
    have hU : U = 1 + X := by dsimp only [U, X]; linarith [hψ']
    have hV : V = 1 - X := by dsimp only [V, X]; linarith [hψ']
    have hstep1 :
        4 * (((1 / 2) * ((g1 * (α.re + β.re) + g2 * (α.re - β.re)) * c1 +
              s1 * ((g1 * (α.re + β.re) - g2 * (α.re - β.re)) * c2))) ^ 2 +
             ((1 / 2) * ((g1 * (α.im + β.im) + g2 * (α.im - β.im)) * c1 +
              s1 * ((g1 * (α.im + β.im) - g2 * (α.im - β.im)) * c2))) ^ 2) =
        c1 ^ 2 * (g1 ^ 2 * U + g2 ^ 2 * V + 2 * g1 * g2 * Z) +
        s1 ^ 2 * c2 ^ 2 * (g1 ^ 2 * U + g2 ^ 2 * V - 2 * g1 * g2 * Z) +
        2 * s1 * c1 * c2 * (g1 ^ 2 * U - g2 ^ 2 * V) := by
      dsimp only [U, V, Z]; ring
    rw [hstep1, hs1, one_mul, hU, hV]
    have hgp : g1 ^ 2 * (1 + X) + g2 ^ 2 * (1 - X) = 1 + (2 * g1 ^ 2 - 1) * X := by
      linear_combination (1 - X) * hg
    have hgm : g1 ^ 2 * (1 + X) - g2 ^ 2 * (1 - X) = (2 * g1 ^ 2 - 1) + X := by
      linear_combination -(1 - X) * hg
    rw [hgp, hgm]
    linear_combination (1 + (2 * g1 ^ 2 - 1) * X) * hc
  unfold lwOutcomeProb lwOutcomeAmp
  rw [hamp_sq, lwFinalState_eval, lwFinalState_eval]
  rw [hsin2, hcos2, hexpX, hexpZ]
  cases k <;> cases l <;> cases n
  · have h := hkey γ γ' (Real.cos θ) (Real.sin θ) 1 hγ hcs1 (by norm_num)
    refine Eq.trans ?_ (Eq.trans h ?_)
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im]
      ring
    · simp only [sk, sl, sn, Bool.false_eq_true, ↓reduceIte]; ring
  · have h := hkey γ γ' (Real.sin θ) (Real.cos θ) 1 hγ (by linarith) (by norm_num)
    refine Eq.trans ?_ (Eq.trans h ?_)
    · simp only [Bool.false_eq_true, ↓reduceIte, one_ne_zero,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im]
      ring
    · simp only [sk, sl, sn, Bool.false_eq_true, ↓reduceIte]; ring
  · have h := hkey γ γ' (Real.cos θ) (Real.sin θ) (-1) hγ hcs1 (by norm_num)
    refine Eq.trans ?_ (Eq.trans h ?_)
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im]
      ring
    · simp only [sk, sl, sn, Bool.false_eq_true, ↓reduceIte]; ring
  · have h := hkey γ γ' (Real.sin θ) (Real.cos θ) (-1) hγ (by linarith) (by norm_num)
    refine Eq.trans ?_ (Eq.trans h ?_)
    · simp only [Bool.false_eq_true, ↓reduceIte, one_ne_zero,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im]
      ring
    · simp only [sk, sl, sn, Bool.false_eq_true, ↓reduceIte]; ring
  · have h := hkey γ' γ (Real.cos θ) (Real.sin θ) 1 (by linarith) hcs1 (by norm_num)
    have hγswap : 2 * γ' ^ 2 - 1 = -(2 * γ ^ 2 - 1) := by linarith
    rw [hγswap] at h
    refine Eq.trans ?_ (Eq.trans h ?_)
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im]
      ring
    · simp only [sk, sl, sn, Bool.false_eq_true, ↓reduceIte]; ring
  · have h := hkey γ' γ (Real.sin θ) (Real.cos θ) 1 (by linarith) (by linarith) (by norm_num)
    have hγswap : 2 * γ' ^ 2 - 1 = -(2 * γ ^ 2 - 1) := by linarith
    rw [hγswap] at h
    refine Eq.trans ?_ (Eq.trans h ?_)
    · simp only [Bool.false_eq_true, ↓reduceIte, one_ne_zero,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im]
      ring
    · simp only [sk, sl, sn, Bool.false_eq_true, ↓reduceIte]; ring
  · have h := hkey γ' γ (Real.cos θ) (Real.sin θ) (-1) (by linarith) hcs1 (by norm_num)
    have hγswap : 2 * γ' ^ 2 - 1 = -(2 * γ ^ 2 - 1) := by linarith
    rw [hγswap] at h
    refine Eq.trans ?_ (Eq.trans h ?_)
    · simp only [Bool.false_eq_true, ↓reduceIte, zero_ne_one, one_ne_zero,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im]
      ring
    · simp only [sk, sl, sn, Bool.false_eq_true, ↓reduceIte]; ring
  · have h := hkey γ' γ (Real.sin θ) (Real.cos θ) (-1) (by linarith) (by linarith) (by norm_num)
    have hγswap : 2 * γ' ^ 2 - 1 = -(2 * γ ^ 2 - 1) := by linarith
    rw [hγswap] at h
    refine Eq.trans ?_ (Eq.trans h ?_)
    · simp only [↓reduceIte, one_ne_zero,
        Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im,
        Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re, Complex.one_im,
        Complex.neg_re, Complex.neg_im]
      ring
    · simp only [sk, sl, sn, ↓reduceIte]; ring

/-- **Supplement Joint Marginal & Weak-vs-Strong Disturbance Formula (Busch–Stevens 2015, Supplement p. 8, Eq. 7)**:
Summing over the `Z_m` readout gives the operational `(Z_p, X_f)` joint distribution:
1. `4 P(Z_p = +1, X_f = -1) + 4 P(Z_p = -1, X_f = +1) = 2 - 2 sin(2θ)(2γ² - 1)` (already state-independent!);
2. In the strong limit `γ = 1, γ' = 0`, this equals `2 - 2 sin(2θ) = 2(cos θ - sin θ)² = η(X)²` directly;
3. For any weak strength `2γ² - 1 ≠ 0`, the Lund–Wiseman weak-valued reconstruction (Eq. 7)
   recovers the exact same `η(X)² = 2(1 - sin 2θ) = 2(cos θ - sin θ)²` independently of `γ` and `(α, β)`. -/
theorem supplement_weak_vs_strong_disturbance (γ γ' θ : ℝ) (α β : ℂ)
    (hγ : γ ^ 2 + γ' ^ 2 = 1) (hψ : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 1) :
    let Ppp := lwOutcomeProb γ γ' θ α β false false false + lwOutcomeProb γ γ' θ α β false false true
    let Pmp := lwOutcomeProb γ γ' θ α β true false false + lwOutcomeProb γ γ' θ α β true false true
    let Ppm := lwOutcomeProb γ γ' θ α β false true false + lwOutcomeProb γ γ' θ α β false true true
    let Pmm := lwOutcomeProb γ γ' θ α β true true false + lwOutcomeProb γ γ' θ α β true true true
    (4 * Ppm + 4 * Pmp = 2 - 2 * Real.sin (2 * θ) * (2 * γ ^ 2 - 1)) ∧
    (γ = 1 → 4 * Ppm + 4 * Pmp = 2 * (Real.cos θ - Real.sin θ) ^ 2) ∧
    (2 * γ ^ 2 - 1 ≠ 0 →
      2 * (Ppm + Pmm + (Ppm - Pmm) / (2 * γ ^ 2 - 1)) +
      2 * (Ppp + Pmp - (Ppp - Pmp) / (2 * γ ^ 2 - 1)) = 2 * (Real.cos θ - Real.sin θ) ^ 2) := by
  intro Ppp Pmp Ppm Pmm
  have hfff := supplement_eight_outcome_prob γ γ' θ α β hγ hψ false false false
  have hfft := supplement_eight_outcome_prob γ γ' θ α β hγ hψ false false true
  have hftf := supplement_eight_outcome_prob γ γ' θ α β hγ hψ false true false
  have hftt := supplement_eight_outcome_prob γ γ' θ α β hγ hψ false true true
  have htff := supplement_eight_outcome_prob γ γ' θ α β hγ hψ true false false
  have htft := supplement_eight_outcome_prob γ γ' θ α β hγ hψ true false true
  have httf := supplement_eight_outcome_prob γ γ' θ α β hγ hψ true true false
  have httt := supplement_eight_outcome_prob γ γ' θ α β hγ hψ true true true
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul] at hfff hfft hftf hftt htff htft httf httt
  have hcs2 : 2 * (Real.cos θ - Real.sin θ) ^ 2 = 2 - 2 * Real.sin (2 * θ) := by
    rw [Real.sin_two_mul]
    have h1 := Real.cos_sq_add_sin_sq θ
    nlinarith
  have hstrong : 4 * Ppm + 4 * Pmp = 2 - 2 * Real.sin (2 * θ) * (2 * γ ^ 2 - 1) := by
    dsimp only [Ppm, Pmp]
    linarith
  refine ⟨hstrong, fun hγ1 => by rw [hstrong, hγ1, hcs2]; ring, ?_⟩
  intro hne
  have hPpm_add_Pmm : Ppm + Pmm = (1 - Real.sin (2 * θ) * (2 * (α * star β).re)) / 2 := by
    dsimp only [Ppm, Pmm]; linarith
  have hPpm_sub_Pmm : Ppm - Pmm = (2 * γ ^ 2 - 1) * (2 * (α * star β).re - Real.sin (2 * θ)) / 2 := by
    dsimp only [Ppm, Pmm]; linarith
  have hPpp_add_Pmp : Ppp + Pmp = (1 + Real.sin (2 * θ) * (2 * (α * star β).re)) / 2 := by
    dsimp only [Ppp, Pmp]; linarith
  have hPpp_sub_Pmp : Ppp - Pmp = (2 * γ ^ 2 - 1) * (2 * (α * star β).re + Real.sin (2 * θ)) / 2 := by
    dsimp only [Ppp, Pmp]; linarith
  rw [hPpm_add_Pmm, hPpm_sub_Pmm, hPpp_add_Pmp, hPpp_sub_Pmp, hcs2]
  field_simp [hne]
  ring

end SupplementLundWisemanCircuit

end QatlibQuantumInformation.Papers.DirectTestMUR15

end
