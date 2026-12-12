module

public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Measurement Incompatibility Based In-equivalence Between Bell and Network Nonlocality

Formalization of:
Kaushiki Mukherjee and Biswajit Paul,
"Measurement Incompatibility Based In-equivalence Between Bell and Network Nonlocality",
arXiv:2508.10670v1 (2025).

## Main results formalized

1. **Qubit POVM Compatibility and Busch's Criterion (Appendix A, Eqs. 8–9)**:
   - Complete proof of both directions of Busch's joint measurability theorem for unbiased
     dichotomic qubit POVMs `E_j(±) = (I ± b_j · σ)/2`: jointly measurable iff
     `‖b_0 + b_1‖ + ‖b_0 - b_1‖ ≤ 2`.
   - Specialization to equatorial XZ-plane and XY-plane noisy projective measurements:
     compatible iff `η (|cos t| + |sin t|) ≤ 1` (Eq. 9), and incompatibility of Pauli pairs
     `{σ_1, σ_3}` and `{σ_1, σ_2}`.
2. **Theorem 1 (Appendix B, Eqs. 10–23)**:
   - In any standard linear `n`-local network with states satisfying Eq. (15), non-`n`-locality
     (violation of BRGP inequality Eq. 1) is detected with one extreme party performing
     genuinely incompatible measurements and the other performing genuinely compatible ones.
   - Includes the Section I bilocal Werner-state witness (`v_1 = 0.87, v_2 = 0.97`).
3. **Theorem 2 (Appendix C, Eqs. 24–26)**:
   - When both extreme parties perform incompatible Pauli `{σ_1, σ_3}` measurements,
     `√|I_n| + √|J_n| = (√(∏ E_{i1}) + √(∏ E_{i3})) / 2 ≤ 1` for all `n` two-qubit states.
4. **Theorem 3 (Appendix D, Eqs. 27–32)**:
   - Part 2 (`n = 2`): any bilocal network in which both extreme parties perform compatible
     POVMs admits a bilocal hidden-variable model (Eqs. 3–4, 31–32), proved directly on
     Qatlib `MState` tensor products.
   - Part 1 (`n ≥ 3`): general Fritz reduction (an `n`-local HV model induces an `(n-2)`-local
     HV model on the conditional distribution `P(a_2, …, a_n | a_1, a_{n+1})`), soundness of CHSH
     (`m = 1`) and BRGP (`m ≥ 2`) for linear `m`-local HV models, and explicit non-`n`-local
     distributions with single (hence compatible) measurements for all `n ≥ 3`.
5. **Theorem 4 (Appendix E, Eqs. 36–50) and Formal Erratum on Appendix F**:
   - In any standard `n`-local star network (`n ≥ 2`) satisfying Eq. (41), non-`n`-locality
     (violation of Eq. 5) is detected with a single incompatible edge party and `n - 1`
     compatible edge parties; includes the Section IV `n = 3` Werner-state witness (`v = 0.93`).
   - **Erratum (`e001`)**: Appendix F's `n = 4, v = 0.74` claim (`V_{4-star} = 1.0114 > 1`)
     is refuted: under Eq. (44) the true value is `2^(1/8) * 0.74 < 0.81 < 1` (the paper
     erroneously evaluated `2^(1/8) * 0.74^(1/4) ≈ 1.0114`). Furthermore, for all `n ≥ 2` and
     identical Werner states `v ∈ (0, 1]`, the optimal single-incompatible / rest-compatible
     linear and star thresholds coincide (`v > 2^(-1/(2n))`).
6. **Theorem 5 (Appendix G, Eqs. 58–59)**:
   - When all `n` edge parties perform incompatible Pauli `{σ_1, σ_2}` measurements in a star
     network, Eq. (5) is never violated for any two-qubit states.
7. **Theorem 6 (Sec. IV, Eq. 7) & Theorem 7 (Appendix H, Eqs. 60–64)**:
   - Full arbitrary-`n`, arbitrary-finite-dimension quantum proof on Qatlib `MState`:
     - All edge parties compatible ⇒ star `n`-local HV model (Theorem 6).
     - Any single edge party `j : Fin n` compatible ⇒ local-source decomposition Eq. (60)/(64),
       so correlations are never full network nonlocal (Theorem 7).
-/

@[expose] public section

namespace QatlibQuantumInformation.Papers.NetIncompat25

open scoped Matrix ComplexOrder

noncomputable section

/-! ### Section 1: General POVMs and Joint Measurability -/

/-- A quantum POVM on Hilbert space `d` with outcome set `A`. -/
structure POVM (d A : Type*) [Fintype d] [DecidableEq d] [Fintype A] where
  effect : A → HermitianMat d ℂ
  nonneg : ∀ a, 0 ≤ effect a
  sum_eq_one : ∑ a : A, effect a = 1

/-- A collection of POVMs indexed by setting `x : X` is jointly measurable (compatible)
if there exists a finite-outcome parent POVM `G` and classical stochastic post-processing
`p(a | x, λ)` reproducing every effect `M x a = ∑ λ, p x a λ • G λ` (Eqs. 27, 29, 61). -/
structure JointMeasurabilityWitness {d X A : Type*} [Fintype d] [DecidableEq d] [Fintype A]
    (M : X → POVM d A) where
  Λ : Type
  fintypeΛ : Fintype Λ
  decEqΛ : DecidableEq Λ
  parent : POVM d Λ
  post : X → A → Λ → ℝ
  post_nonneg : ∀ x a lam, 0 ≤ post x a lam
  post_sum_one : ∀ x lam, ∑ a : A, post x a lam = 1
  reproduce : ∀ x a, (M x).effect a = ∑ lam : Λ, post x a lam • parent.effect lam

attribute [instance] JointMeasurabilityWitness.fintypeΛ JointMeasurabilityWitness.decEqΛ

/-- Joint measurability predicate for a family of POVMs `M : X → POVM d A`. -/
def JointlyMeasurable {d X A : Type*} [Fintype d] [DecidableEq d] [Fintype A]
    (M : X → POVM d A) : Prop :=
  Nonempty (JointMeasurabilityWitness M)

/-- Any single-input measurement family (`Subsingleton X`) is trivially jointly measurable. -/
theorem jointlyMeasurable_of_subsingleton {d X A : Type*} [Fintype d] [DecidableEq d]
    [Fintype A] [DecidableEq A] [Subsingleton X] [Nonempty X] (M : X → POVM d A) :
    JointlyMeasurable M := by
  let x₀ : X := Classical.arbitrary X
  let e : A ≃ Fin (Fintype.card A) := Fintype.equivFin A
  let parent : POVM d (Fin (Fintype.card A)) :=
    { effect := fun k => (M x₀).effect (e.symm k)
      nonneg := fun k => (M x₀).nonneg (e.symm k)
      sum_eq_one :=
        (Equiv.sum_comp e.symm (fun a => (M x₀).effect a)).trans (M x₀).sum_eq_one }
  refine ⟨⟨Fin (Fintype.card A), inferInstance, inferInstance, parent,
    fun _ a k => if e a = k then 1 else 0, ?_, ?_, ?_⟩⟩
  · intro _ a k; split_ifs <;> norm_num
  · intro _ k
    rw [Finset.sum_eq_single (e.symm k)]
    · simp
    · intro a _ hne
      have : e a ≠ k := fun h => hne (by rw [← h, Equiv.symm_apply_apply])
      simp [this]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro x a
    rw [Subsingleton.elim x x₀]
    simp [parent]

/-! ### Section 2: Qubit Bloch POVMs and Busch's Compatibility Theorem (Appendix A) -/

/-- Pauli `X` (`σ₁`), `Y` (`σ₂`), and `Z` (`σ₃`) Hermitian matrices. -/
def pauliX : HermitianMat (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def pauliY : HermitianMat (Fin 2) ℂ :=
  ⟨!![0, -Complex.I; Complex.I, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

def pauliZ : HermitianMat (Fin 2) ℂ :=
  ⟨!![1, 0; 0, -1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Bloch operator `v · σ = v₀ σ₁ + v₁ σ₂ + v₂ σ₃` for `v : Fin 3 → ℝ`. -/
def blochOp (v : Fin 3 → ℝ) : HermitianMat (Fin 2) ℂ :=
  v 0 • pauliX + v 1 • pauliY + v 2 • pauliZ

lemma hermitianMat_sum_mat {ι d : Type*} [Fintype d] [DecidableEq d] (s : Finset ι)
    (f : ι → HermitianMat d ℂ) : (∑ i ∈ s, f i).mat = ∑ i ∈ s, (f i).mat := by
  induction s using Finset.cons_induction with
  | empty => rfl
  | cons a s ha ih => simp [Finset.sum_cons, ih]

lemma blochOp_00 (v : Fin 3 → ℝ) : (blochOp v).mat 0 0 = (v 2 : ℂ) := by
  change (v 0 : ℂ) * 0 + (v 1 : ℂ) * 0 + (v 2 : ℂ) * 1 = (v 2 : ℂ); ring

lemma blochOp_11 (v : Fin 3 → ℝ) : (blochOp v).mat 1 1 = -(v 2 : ℂ) := by
  change (v 0 : ℂ) * 0 + (v 1 : ℂ) * 0 + (v 2 : ℂ) * (-1) = -(v 2 : ℂ); ring

lemma blochOp_01 (v : Fin 3 → ℝ) : (blochOp v).mat 0 1 = (v 0 : ℂ) - Complex.I * (v 1 : ℂ) := by
  change (v 0 : ℂ) * 1 + (v 1 : ℂ) * (-Complex.I) + (v 2 : ℂ) * 0 = (v 0 : ℂ) - Complex.I * (v 1 : ℂ); ring

lemma blochOp_10 (v : Fin 3 → ℝ) : (blochOp v).mat 1 0 = (v 0 : ℂ) + Complex.I * (v 1 : ℂ) := by
  change (v 0 : ℂ) * 1 + (v 1 : ℂ) * Complex.I + (v 2 : ℂ) * 0 = (v 0 : ℂ) + Complex.I * (v 1 : ℂ); ring

lemma prod_abs_le_one {ι : Type*} [Fintype ι] (f : ι → ℝ) (hf : ∀ i, |f i| ≤ 1) :
    ∏ i : ι, |f i| ≤ 1 := by
  have h : ∀ s : Finset ι, ∏ i ∈ s, |f i| ≤ 1 := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.prod_cons]
      have hnn : 0 ≤ ∏ i ∈ s, |f i| := Finset.prod_nonneg fun _ _ => abs_nonneg _
      nlinarith [abs_nonneg (f a), hf a]
  exact h Finset.univ

/-- Euclidean squared norm of a 3D Bloch vector `v`. -/
def blochNormSq (v : Fin 3 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- Euclidean norm `‖v‖` of a 3D Bloch vector `v`. -/
def blochNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (blochNormSq v)

lemma blochNormSq_nonneg (v : Fin 3 → ℝ) : 0 ≤ blochNormSq v := by
  unfold blochNormSq; positivity

lemma blochNorm_nonneg (v : Fin 3 → ℝ) : 0 ≤ blochNorm v :=
  Real.sqrt_nonneg _

lemma blochNorm_sq (v : Fin 3 → ℝ) : blochNorm v ^ 2 = blochNormSq v :=
  Real.sq_sqrt (blochNormSq_nonneg v)

/-- Unbiased 2×2 Hermitian matrix `c I + v · σ` is positive semidefinite iff `‖v‖ ≤ c`. -/
lemma bloch_posSemidef_iff (c : ℝ) (v : Fin 3 → ℝ) :
    0 ≤ c • (1 : HermitianMat (Fin 2) ℂ) + blochOp v ↔ blochNorm v ≤ c := by
  set M := c • (1 : HermitianMat (Fin 2) ℂ) + blochOp v
  have hM00 : M.mat 0 0 = ((c + v 2 : ℝ) : ℂ) := by
    have h1 : M.mat 0 0 = (c : ℂ) * 1 + (blochOp v).mat 0 0 := rfl
    rw [h1, blochOp_00]; push_cast; ring
  have hM11 : M.mat 1 1 = ((c - v 2 : ℝ) : ℂ) := by
    have h1 : M.mat 1 1 = (c : ℂ) * 1 + (blochOp v).mat 1 1 := rfl
    rw [h1, blochOp_11]; push_cast; ring
  have hM01 : M.mat 0 1 = (v 0 : ℂ) - Complex.I * (v 1 : ℂ) := by
    have h1 : M.mat 0 1 = (c : ℂ) * 0 + (blochOp v).mat 0 1 := rfl
    rw [h1, blochOp_01]; ring
  have hM10 : M.mat 1 0 = (v 0 : ℂ) + Complex.I * (v 1 : ℂ) := by
    have h1 : M.mat 1 0 = (c : ℂ) * 0 + (blochOp v).mat 1 0 := rfl
    rw [h1, blochOp_10]; ring
  have hquad : ∀ z : Fin 2 → ℂ,
      (star z ⬝ᵥ M.mat.mulVec z).re =
        (c + v 2) * Complex.normSq (z 0) + (c - v 2) * Complex.normSq (z 1) +
        2 * (v 0 * (star (z 0) * z 1).re + v 1 * (star (z 0) * z 1).im) := by
    intro z
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, hM00, hM01, hM10, hM11]
    simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
      Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      RCLike.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
    ring
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · intro hpsd
    have h0 := hpsd.2 ![1, 0]
    have h1 := hpsd.2 ![0, 1]
    have hre0 : 0 ≤ (star (![1, 0] : Fin 2 → ℂ) ⬝ᵥ M.mat.mulVec ![1, 0]).re :=
      (RCLike.nonneg_iff.mp h0).1
    have hre1 : 0 ≤ (star (![0, 1] : Fin 2 → ℂ) ⬝ᵥ M.mat.mulVec ![0, 1]).re :=
      (RCLike.nonneg_iff.mp h1).1
    rw [hquad] at hre0 hre1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
      Complex.normSq_one, Complex.normSq_zero, star_one, star_zero, mul_zero,
      Complex.zero_re, Complex.zero_im, add_zero, zero_add, mul_one] at hre0 hre1
    have hc_nonneg : 0 ≤ c := by linarith
    have hdet : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ c ^ 2 := by
      by_cases hcp : c + v 2 = 0
      · have hv01 : v 0 ^ 2 + v 1 ^ 2 = 0 := by
          by_contra hne
          have hpos : 0 < v 0 ^ 2 + v 1 ^ 2 :=
            lt_of_le_of_ne (by positivity) (Ne.symm hne)
          set w : ℂ := -((v 0 : ℂ) + Complex.I * (v 1 : ℂ))
          set t : ℝ := (c - v 2) + 1
          have ht : 0 ≤ (star (![((t : ℝ) : ℂ), w] : Fin 2 → ℂ) ⬝ᵥ
              M.mat.mulVec ![((t : ℝ) : ℂ), w]).re :=
            (RCLike.nonneg_iff.mp (hpsd.2 ![((t : ℝ) : ℂ), w])).1
          rw [hquad] at ht
          have hnw : Complex.normSq w = v 0 ^ 2 + v 1 ^ 2 := by
            simp [w, Complex.normSq_apply]; ring
          have hcross : (star ((t : ℝ) : ℂ) * w).re = -t * v 0 ∧
              (star ((t : ℝ) : ℂ) * w).im = -t * v 1 := by
            simp [w, RCLike.star_def, Complex.mul_re, Complex.mul_im]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            hcp, zero_mul, zero_add, hnw, hcross.1, hcross.2] at ht
          have htpos : 0 < t := by linarith
          nlinarith
        nlinarith
      · have hcp_pos : 0 < c + v 2 := lt_of_le_of_ne hre0 (Ne.symm hcp)
        set z : Fin 2 → ℂ := ![(-(v 0 : ℂ) + Complex.I * (v 1 : ℂ)), ((c + v 2 : ℝ) : ℂ)]
        have hz : 0 ≤ (star z ⬝ᵥ M.mat.mulVec z).re := (RCLike.nonneg_iff.mp (hpsd.2 z)).1
        rw [hquad] at hz
        have hnz0 : Complex.normSq (z 0) = v 0 ^ 2 + v 1 ^ 2 := by
          simp [z, Complex.normSq_apply]; ring
        have hnz1 : Complex.normSq (z 1) = (c + v 2) ^ 2 := by
          simp [z, Complex.normSq_apply]; ring
        have hcross_re : (star (z 0) * z 1).re = -v 0 * (c + v 2) := by
          simp [z, RCLike.star_def, Complex.mul_re, Complex.mul_im]
        have hcross_im : (star (z 0) * z 1).im = -v 1 * (c + v 2) := by
          simp [z, RCLike.star_def, Complex.mul_re, Complex.mul_im]
        rw [hnz0, hnz1, hcross_re, hcross_im] at hz
        have hfac : (c + v 2) * (c ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) ≥ 0 := by linarith
        nlinarith
    have hsr := Real.sqrt_le_sqrt hdet
    rwa [Real.sqrt_sq hc_nonneg] at hsr
  · intro hle
    refine ⟨M.H, fun z => ?_⟩
    have hc_nonneg : 0 ≤ c := (blochNorm_nonneg v).trans hle
    have hsq : blochNormSq v ≤ c ^ 2 := by
      rw [← blochNorm_sq]
      exact sq_le_sq' (by linarith [blochNorm_nonneg v]) hle
    have him : (star z ⬝ᵥ M.mat.mulVec z).im = 0 := by
      have hconj : star (star z ⬝ᵥ M.mat.mulVec z) = star z ⬝ᵥ M.mat.mulVec z := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have hH : star (M.mat j i) = M.mat i j := by
          have := congrFun (congrFun M.H.eq i) j
          simpa [Matrix.conjTranspose_apply] using this
        rw [hH]
        ring
      exact Complex.conj_eq_iff_im.mp hconj
    rw [RCLike.nonneg_iff]
    refine ⟨?_, him⟩
    change 0 ≤ (star z ⬝ᵥ M.mat.mulVec z).re
    rw [hquad]
    have hc_v2 : 0 ≤ c + v 2 ∧ 0 ≤ c - v 2 := by
      unfold blochNormSq at hsq
      constructor <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]
    have hcs : (v 0 * (star (z 0) * z 1).re + v 1 * (star (z 0) * z 1).im) ^ 2 ≤
        (v 0 ^ 2 + v 1 ^ 2) * (Complex.normSq (z 0) * Complex.normSq (z 1)) := by
      have hnorm : (star (z 0) * z 1).re ^ 2 + (star (z 0) * z 1).im ^ 2 =
          Complex.normSq (z 0) * Complex.normSq (z 1) := by
        rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_mul, RCLike.star_def, Complex.normSq_conj]
      nlinarith [sq_nonneg (v 0 * (star (z 0) * z 1).im - v 1 * (star (z 0) * z 1).re)]
    have hprod : (v 0 ^ 2 + v 1 ^ 2) * (Complex.normSq (z 0) * Complex.normSq (z 1)) ≤
        ((c + v 2) * Complex.normSq (z 0)) * ((c - v 2) * Complex.normSq (z 1)) := by
      unfold blochNormSq at hsq
      have hnn : 0 ≤ Complex.normSq (z 0) * Complex.normSq (z 1) :=
        mul_nonneg (Complex.normSq_nonneg _) (Complex.normSq_nonneg _)
      have hdiff : v 0 ^ 2 + v 1 ^ 2 ≤ (c + v 2) * (c - v 2) := by nlinarith
      nlinarith
    have h2 : (2 * (v 0 * (star (z 0) * z 1).re + v 1 * (star (z 0) * z 1).im)) ^ 2 ≤
        ((c + v 2) * Complex.normSq (z 0) + (c - v 2) * Complex.normSq (z 1)) ^ 2 := by
      nlinarith [sq_nonneg ((c + v 2) * Complex.normSq (z 0) - (c - v 2) * Complex.normSq (z 1))]
    have hsum_nn : 0 ≤ (c + v 2) * Complex.normSq (z 0) + (c - v 2) * Complex.normSq (z 1) := by
      nlinarith [Complex.normSq_nonneg (z 0), Complex.normSq_nonneg (z 1)]
    nlinarith [sq_nonneg ((c + v 2) * Complex.normSq (z 0) + (c - v 2) * Complex.normSq (z 1) +
      2 * (v 0 * (star (z 0) * z 1).re + v 1 * (star (z 0) * z 1).im))]

/-- Trace bound for difference of two 2×2 positive semidefinite matrices:
if `A ≥ 0`, `B ≥ 0`, and `A - B = w · σ`, then `2 ‖w‖ ≤ Tr(A + B)`. -/
lemma trace_add_ge_two_blochNorm {A B : HermitianMat (Fin 2) ℂ} (hA : 0 ≤ A) (hB : 0 ≤ B)
    (w : Fin 3 → ℝ) (hdiff : A - B = blochOp w) :
    2 * blochNorm w ≤ (A + B).trace := by
  have htr_tr : (A + B).trace = ((A + B).mat 0 0 + (A + B).mat 1 1).re := by
    rw [HermitianMat.trace_eq_re_trace, Matrix.trace, Fin.sum_univ_two]
    rfl
  -- Decompose `A + B = c I + u · σ` with `c = Tr(A + B) / 2`.
  set c : ℝ := (A + B).trace / 2
  set u : Fin 3 → ℝ := fun k =>
    match k with
    | ⟨0, _⟩ => ((A + B).mat 0 1).re
    | ⟨1, _⟩ => -((A + B).mat 0 1).im
    | ⟨2, _⟩ => (((A + B).mat 0 0).re - ((A + B).mat 1 1).re) / 2
  have hAB_eq : A + B = c • (1 : HermitianMat (Fin 2) ℂ) + blochOp u := by
    apply HermitianMat.ext
    ext i j
    have hoff : (A + B).mat 1 0 = star ((A + B).mat 0 1) := by
      have h := congrFun (congrFun (A + B).H.eq 1) 0
      rw [Matrix.conjTranspose_apply] at h
      exact h.symm
    fin_cases i <;> fin_cases j
    · change (A + B).mat 0 0 = (c : ℂ) * 1 + (blochOp u).mat 0 0
      rw [blochOp_00]
      apply Complex.ext
      · simp [c, u, htr_tr]; ring
      · simp [Complex.add_im, Complex.ofReal_im]
    · change (A + B).mat 0 1 = (c : ℂ) * 0 + (blochOp u).mat 0 1
      rw [blochOp_01]
      apply Complex.ext
      · simp [u]
      · simp [u]
    · change (A + B).mat 1 0 = (c : ℂ) * 0 + (blochOp u).mat 1 0
      rw [blochOp_10, hoff]
      apply Complex.ext
      · simp [u, RCLike.star_def]
      · simp [u, RCLike.star_def]
    · change (A + B).mat 1 1 = (c : ℂ) * 1 + (blochOp u).mat 1 1
      rw [blochOp_11]
      apply Complex.ext
      · simp [c, u, htr_tr]; ring
      · simp [Complex.add_im, Complex.ofReal_im]
  have h2A : c • (1 : HermitianMat (Fin 2) ℂ) + blochOp (fun i => u i + w i) = 2 • A := by
    have hadd : blochOp (fun i => u i + w i) = blochOp u + blochOp w := by
      simp only [blochOp, add_smul]; abel
    rw [hadd, ← add_assoc, ← hAB_eq, ← hdiff]
    rw [two_smul]; abel
  have h2B : c • (1 : HermitianMat (Fin 2) ℂ) + blochOp (fun i => u i - w i) = 2 • B := by
    have hsub : blochOp (fun i => u i - w i) = blochOp u - blochOp w := by
      simp only [blochOp, sub_smul]; abel
    rw [hsub, ← add_sub_assoc, ← hAB_eq, ← hdiff]
    rw [two_smul]; abel
  have hnorm1 : blochNorm (fun i => u i + w i) ≤ c := by
    rw [← bloch_posSemidef_iff, h2A]
    exact smul_nonneg (by norm_num) hA
  have hnorm2 : blochNorm (fun i => u i - w i) ≤ c := by
    rw [← bloch_posSemidef_iff, h2B]
    exact smul_nonneg (by norm_num) hB
  have hc_nn : 0 ≤ c := (blochNorm_nonneg _).trans hnorm1
  have hsq1 : blochNormSq (fun i => u i + w i) ≤ c ^ 2 := by
    rw [← blochNorm_sq]; exact sq_le_sq' (by linarith [blochNorm_nonneg (fun i => u i + w i)]) hnorm1
  have hsq2 : blochNormSq (fun i => u i - w i) ≤ c ^ 2 := by
    rw [← blochNorm_sq]; exact sq_le_sq' (by linarith [blochNorm_nonneg (fun i => u i - w i)]) hnorm2
  have hw_sq : blochNormSq w ≤ c ^ 2 := by
    unfold blochNormSq at hsq1 hsq2 ⊢
    nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2)]
  have hw_le : blochNorm w ≤ c := by
    have h := Real.sqrt_le_sqrt hw_sq
    rwa [Real.sqrt_sq hc_nn] at h
  have hc_def : c = (A + B).trace / 2 := rfl
  linarith

/-- Unbiased dichotomic qubit POVM `E(true) = (I + b · σ)/2`, `E(false) = (I - b · σ)/2`. -/
def unbiasedQubitPOVM (b : Fin 3 → ℝ) (hb : blochNorm b ≤ 1) : POVM (Fin 2) Bool where
  effect a := (1 / 2 : ℝ) • ((1 : HermitianMat (Fin 2) ℂ) + blochOp (if a then b else fun i => -b i))
  nonneg a := by
    apply smul_nonneg (by norm_num)
    have h1 : (1 : HermitianMat (Fin 2) ℂ) = (1 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) := by simp
    rw [h1, bloch_posSemidef_iff]
    cases a
    · simp only [Bool.false_eq_true, ↓reduceIte, blochNorm, blochNormSq, neg_sq]
      exact hb
    · simpa using hb
  sum_eq_one := by
    simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
    have hneg : blochOp (fun i => -b i) = -blochOp b := by
      simp only [blochOp, neg_smul]; abel
    rw [hneg, ← smul_add]
    have h2 : (1 : HermitianMat (Fin 2) ℂ) + blochOp b + ((1 : HermitianMat (Fin 2) ℂ) + -blochOp b) =
        (2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) := by
      rw [two_smul]; abel
    rw [h2, smul_smul]
    norm_num

/-- **Busch's Joint Measurability Theorem (1986, Appendix A Eq. 9)**:
Two unbiased dichotomic qubit POVMs with Bloch vectors `b₀, b₁` (`‖b₀‖, ‖b₁‖ ≤ 1`) are
jointly measurable if and only if `‖b₀ + b₁‖ + ‖b₀ - b₁‖ ≤ 2`. -/
theorem busch_joint_measurability_iff (b₀ b₁ : Fin 3 → ℝ)
    (h₀ : blochNorm b₀ ≤ 1) (h₁ : blochNorm b₁ ≤ 1) :
    JointlyMeasurable (fun x : Bool =>
      if x then unbiasedQubitPOVM b₁ h₁ else unbiasedQubitPOVM b₀ h₀) ↔
      blochNorm (fun i => b₀ i + b₁ i) + blochNorm (fun i => b₀ i - b₁ i) ≤ 2 := by
  set M : Bool → POVM (Fin 2) Bool := fun x =>
    if x then unbiasedQubitPOVM b₁ h₁ else unbiasedQubitPOVM b₀ h₀
  set bPlus : Fin 3 → ℝ := fun i => b₀ i + b₁ i
  set bMinus : Fin 3 → ℝ := fun i => b₀ i - b₁ i
  constructor
  · rintro ⟨W⟩
    -- Coarse-grain the arbitrary parent POVM `W.parent` into the canonical 4-outcome joint POVM `G`.
    let G : Bool → Bool → HermitianMat (Fin 2) ℂ := fun a₀ a₁ =>
      ∑ lam : W.Λ, (W.post false a₀ lam * W.post true a₁ lam) • W.parent.effect lam
    have hG_nonneg : ∀ a₀ a₁, 0 ≤ G a₀ a₁ := fun a₀ a₁ =>
      Finset.sum_nonneg fun lam _ =>
        smul_nonneg (mul_nonneg (W.post_nonneg _ _ _) (W.post_nonneg _ _ _)) (W.parent.nonneg lam)
    have hG_m0 : ∀ a₀, G a₀ true + G a₀ false = (M false).effect a₀ := by
      intro a₀
      have hrep := W.reproduce false a₀
      rw [hrep]
      simp only [G, ← Finset.sum_add_distrib, ← add_smul, ← mul_add]
      refine Finset.sum_congr rfl fun lam _ => ?_
      have hsum := W.post_sum_one true lam
      rw [Fintype.sum_bool] at hsum
      rw [hsum, mul_one]
    have hG_m1 : ∀ a₁, G true a₁ + G false a₁ = (M true).effect a₁ := by
      intro a₁
      have hrep := W.reproduce true a₁
      rw [hrep]
      simp only [G, ← Finset.sum_add_distrib, ← add_smul, ← add_mul]
      refine Finset.sum_congr rfl fun lam _ => ?_
      have hsum := W.post_sum_one false lam
      rw [Fintype.sum_bool] at hsum
      rw [hsum, one_mul]
    have hG_sum : G true true + G true false + G false true + G false false = 1 := by
      calc
        G true true + G true false + G false true + G false false
            = (G true true + G true false) + (G false true + G false false) := by abel
        _ = (M false).effect true + (M false).effect false := by rw [hG_m0 true, hG_m0 false]
        _ = ∑ a : Bool, (M false).effect a := by rw [Fintype.sum_bool]
        _ = 1 := (M false).sum_eq_one
    have hdiff1 : G true true - G false false = blochOp (fun i => bPlus i / 2) := by
      have h1 : G true true - G false false =
          (G true true + G true false) + (G true true + G false true) -
            (G true true + G true false + G false true + G false false) := by abel
      rw [h1, hG_sum, hG_m0 true, hG_m1 true]
      simp only [M, unbiasedQubitPOVM, Bool.false_eq_true, ↓reduceIte, blochOp, bPlus]
      apply HermitianMat.ext
      ext i j
      simp only [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Complex.real_smul]
      push_cast; ring
    have hdiff2 : G true false - G false true = blochOp (fun i => bMinus i / 2) := by
      have h2 : G true false - G false true =
          (G true true + G true false) - (G true true + G false true) := by abel
      rw [h2, hG_m0 true, hG_m1 true]
      simp only [M, unbiasedQubitPOVM, Bool.false_eq_true, ↓reduceIte, blochOp, bMinus]
      apply HermitianMat.ext
      ext i j
      simp only [HermitianMat.mat_add, HermitianMat.mat_sub, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        Complex.real_smul]
      push_cast; ring
    have htr1 := trace_add_ge_two_blochNorm (hG_nonneg true true) (hG_nonneg false false)
      (fun i => bPlus i / 2) hdiff1
    have htr2 := trace_add_ge_two_blochNorm (hG_nonneg true false) (hG_nonneg false true)
      (fun i => bMinus i / 2) hdiff2
    have hscale : ∀ v : Fin 3 → ℝ, 2 * blochNorm (fun i => v i / 2) = blochNorm v := by
      intro v
      rw [blochNorm, blochNorm, blochNormSq, blochNormSq]
      have hrew : (v 0 / 2) ^ 2 + (v 1 / 2) ^ 2 + (v 2 / 2) ^ 2 =
          (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) / 4 := by ring
      rw [hrew, Real.sqrt_div (by positivity),
        show Real.sqrt 4 = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      ring
    rw [hscale] at htr1 htr2
    have htot : (G true true + G false false).trace + (G true false + G false true).trace = 2 := by
      rw [← HermitianMat.trace_add]
      have hre : G true true + G false false + (G true false + G false true) = 1 := by
        rw [← hG_sum]; abel
      rw [hre, HermitianMat.trace_one]
      simp
    linarith
  · intro hbusch
    -- Construct the explicit 4-outcome Busch parent POVM `G_{a₀, a₁}` on `Bool × Bool`.
    set c : ℝ := (blochNorm bPlus - blochNorm bMinus) / 2
    let sign : Bool → ℝ := fun a => if a then 1 else -1
    let Geff : Bool × Bool → HermitianMat (Fin 2) ℂ := fun p =>
      (1 / 4 : ℝ) • ((1 + sign p.1 * sign p.2 * c) • (1 : HermitianMat (Fin 2) ℂ) +
        blochOp (fun i => sign p.1 * b₀ i + sign p.2 * b₁ i))
    have hGeff_nn : ∀ p, 0 ≤ Geff p := by
      intro ⟨a₀, a₁⟩
      apply smul_nonneg (by norm_num)
      rw [bloch_posSemidef_iff]
      cases a₀ <;> cases a₁
      · have heq : blochNorm (fun i => sign false * b₀ i + sign false * b₁ i) = blochNorm bPlus := by
          simp only [blochNorm, blochNormSq, sign, bPlus, Bool.false_eq_true, ↓reduceIte]; congr 1; ring
        rw [heq]; simp only [sign, c, Bool.false_eq_true, ↓reduceIte]; linarith
      · have heq : blochNorm (fun i => sign false * b₀ i + sign true * b₁ i) = blochNorm bMinus := by
          simp only [blochNorm, blochNormSq, sign, bMinus, Bool.false_eq_true, ↓reduceIte]; congr 1; ring
        rw [heq]; simp only [sign, c, Bool.false_eq_true, ↓reduceIte]; linarith
      · have heq : blochNorm (fun i => sign true * b₀ i + sign false * b₁ i) = blochNorm bMinus := by
          simp only [blochNorm, blochNormSq, sign, bMinus, Bool.false_eq_true, ↓reduceIte]; congr 1; ring
        rw [heq]; simp only [sign, c, Bool.false_eq_true, ↓reduceIte]; linarith
      · have heq : blochNorm (fun i => sign true * b₀ i + sign true * b₁ i) = blochNorm bPlus := by
          simp only [blochNorm, blochNormSq, sign, bPlus, ↓reduceIte]; congr 1; ring
        rw [heq]; simp only [sign, c, ↓reduceIte]; linarith
    have hGeff_sum : ∑ p : Bool × Bool, Geff p = 1 := by
      rw [Fintype.sum_prod_type]
      simp only [Fintype.sum_bool, Geff, blochOp, sign, Bool.false_eq_true, ↓reduceIte]
      apply HermitianMat.ext
      ext i j
      simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
        Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
      push_cast; ring
    let parentPOVM : POVM (Fin 2) (Bool × Bool) := ⟨Geff, hGeff_nn, hGeff_sum⟩
    refine ⟨⟨Bool × Bool, inferInstance, inferInstance, parentPOVM,
      fun x a p => if (if x then p.2 else p.1) = a then 1 else 0, ?_, ?_, ?_⟩⟩
    · intro x a p; split_ifs <;> norm_num
    · intro x p; cases x <;> cases p.1 <;> cases p.2 <;> simp
    · intro x a
      rw [Fintype.sum_prod_type]
      cases x <;> cases a <;>
        (simp only [M, unbiasedQubitPOVM, parentPOVM, Geff, blochOp, sign,
          Fintype.sum_bool, Bool.false_eq_true, ↓reduceIte, zero_smul, one_smul, add_zero]
         apply HermitianMat.ext
         ext i j
         simp only [HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_one,
           Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
         push_cast; ring)

/-- Equatorial XZ-plane Bloch vector `η (sin t, 0, ± cos t)` (Appendix A Eq. 8, Appendix B). -/
def equatorialXZVec (η t : ℝ) (j : Bool) : Fin 3 → ℝ :=
  ![η * Real.sin t, 0, (if j then -1 else 1) * η * Real.cos t]

/-- Equatorial XY-plane Bloch vector `η (cos t, ± sin t, 0)` (Appendix A, Appendix E). -/
def equatorialXYVec (η t : ℝ) (j : Bool) : Fin 3 → ℝ :=
  ![η * Real.cos t, (if j then -1 else 1) * η * Real.sin t, 0]

lemma blochNorm_equatorialXZVec (η t : ℝ) (hη : 0 ≤ η) (j : Bool) :
    blochNorm (equatorialXZVec η t j) = η := by
  rw [blochNorm, blochNormSq, equatorialXZVec]
  cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Bool.false_eq_true, ↓reduceIte]
  · have h : (η * Real.sin t) ^ 2 + 0 ^ 2 + (1 * η * Real.cos t) ^ 2 =
        η ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [h, Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq hη]
  · have h : (η * Real.sin t) ^ 2 + 0 ^ 2 + (-1 * η * Real.cos t) ^ 2 =
        η ^ 2 * (Real.sin t ^ 2 + Real.cos t ^ 2) := by ring
    rw [h, Real.sin_sq_add_cos_sq, mul_one, Real.sqrt_sq hη]

lemma blochNorm_equatorialXYVec (η t : ℝ) (hη : 0 ≤ η) (j : Bool) :
    blochNorm (equatorialXYVec η t j) = η := by
  rw [blochNorm, blochNormSq, equatorialXYVec]
  cases j <;> simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Bool.false_eq_true, ↓reduceIte]
  · have h : (η * Real.cos t) ^ 2 + (1 * η * Real.sin t) ^ 2 + 0 ^ 2 =
        η ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    rw [h, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hη]
  · have h : (η * Real.cos t) ^ 2 + (-1 * η * Real.sin t) ^ 2 + 0 ^ 2 =
        η ^ 2 * (Real.cos t ^ 2 + Real.sin t ^ 2) := by ring
    rw [h, Real.cos_sq_add_sin_sq, mul_one, Real.sqrt_sq hη]

/-- Equatorial XZ-plane pair of noisy qubit POVMs `{M₀, M₁}` for `0 ≤ η ≤ 1`. -/
def equatorialXZPair (η t : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Bool → POVM (Fin 2) Bool :=
  fun x =>
    if x then
      unbiasedQubitPOVM (equatorialXZVec η t true)
        (by rw [blochNorm_equatorialXZVec η t hη0]; exact hη1)
    else
      unbiasedQubitPOVM (equatorialXZVec η t false)
        (by rw [blochNorm_equatorialXZVec η t hη0]; exact hη1)

/-- Equatorial XY-plane pair of noisy qubit POVMs `{M₀, M₁}` for `0 ≤ η ≤ 1`. -/
def equatorialXYPair (η t : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) : Bool → POVM (Fin 2) Bool :=
  fun x =>
    if x then
      unbiasedQubitPOVM (equatorialXYVec η t true)
        (by rw [blochNorm_equatorialXYVec η t hη0]; exact hη1)
    else
      unbiasedQubitPOVM (equatorialXYVec η t false)
        (by rw [blochNorm_equatorialXYVec η t hη0]; exact hη1)

/-- **Appendix A Eq. (9) (XZ-plane)**:
`{η(sin t σ₁ + (-1)^j cos t σ₃)}` is jointly measurable iff `η (|cos t| + |sin t|) ≤ 1`. -/
theorem equatorialXZ_compatible_iff (η t : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    JointlyMeasurable (equatorialXZPair η t hη0 hη1) ↔
      η * (|Real.cos t| + |Real.sin t|) ≤ 1 := by
  have hbm := busch_joint_measurability_iff
    (equatorialXZVec η t false) (equatorialXZVec η t true)
    (by rw [blochNorm_equatorialXZVec η t hη0]; exact hη1)
    (by rw [blochNorm_equatorialXZVec η t hη0]; exact hη1)
  change JointlyMeasurable (fun x : Bool =>
      if x then unbiasedQubitPOVM (equatorialXZVec η t true) _
      else unbiasedQubitPOVM (equatorialXZVec η t false) _) ↔ _
  rw [hbm]
  have hp : blochNorm (fun i => equatorialXZVec η t false i + equatorialXZVec η t true i) =
      2 * η * |Real.sin t| := by
    change Real.sqrt ((η * Real.sin t + η * Real.sin t) ^ 2 + (0 + 0) ^ 2 +
        (1 * η * Real.cos t + -1 * η * Real.cos t) ^ 2) = 2 * η * |Real.sin t|
    have h : (η * Real.sin t + η * Real.sin t) ^ 2 + (0 + 0) ^ 2 +
        (1 * η * Real.cos t + -1 * η * Real.cos t) ^ 2 = (2 * η * Real.sin t) ^ 2 := by ring
    rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
  have hm : blochNorm (fun i => equatorialXZVec η t false i - equatorialXZVec η t true i) =
      2 * η * |Real.cos t| := by
    change Real.sqrt ((η * Real.sin t - η * Real.sin t) ^ 2 + (0 - 0) ^ 2 +
        (1 * η * Real.cos t - -1 * η * Real.cos t) ^ 2) = 2 * η * |Real.cos t|
    have h : (η * Real.sin t - η * Real.sin t) ^ 2 + (0 - 0) ^ 2 +
        (1 * η * Real.cos t - -1 * η * Real.cos t) ^ 2 = (2 * η * Real.cos t) ^ 2 := by ring
    rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
  rw [hp, hm]
  constructor <;> intro h <;> linarith

/-- **Appendix A Eq. (9) (XY-plane)**:
`{η(cos t σ₁ + (-1)^j sin t σ₂)}` is jointly measurable iff `η (|cos t| + |sin t|) ≤ 1`. -/
theorem equatorialXY_compatible_iff (η t : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    JointlyMeasurable (equatorialXYPair η t hη0 hη1) ↔
      η * (|Real.cos t| + |Real.sin t|) ≤ 1 := by
  have hbm := busch_joint_measurability_iff
    (equatorialXYVec η t false) (equatorialXYVec η t true)
    (by rw [blochNorm_equatorialXYVec η t hη0]; exact hη1)
    (by rw [blochNorm_equatorialXYVec η t hη0]; exact hη1)
  change JointlyMeasurable (fun x : Bool =>
      if x then unbiasedQubitPOVM (equatorialXYVec η t true) _
      else unbiasedQubitPOVM (equatorialXYVec η t false) _) ↔ _
  rw [hbm]
  have hp : blochNorm (fun i => equatorialXYVec η t false i + equatorialXYVec η t true i) =
      2 * η * |Real.cos t| := by
    change Real.sqrt ((η * Real.cos t + η * Real.cos t) ^ 2 +
        (1 * η * Real.sin t + -1 * η * Real.sin t) ^ 2 + (0 + 0) ^ 2) = 2 * η * |Real.cos t|
    have h : (η * Real.cos t + η * Real.cos t) ^ 2 +
        (1 * η * Real.sin t + -1 * η * Real.sin t) ^ 2 + (0 + 0) ^ 2 =
        (2 * η * Real.cos t) ^ 2 := by ring
    rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
  have hm : blochNorm (fun i => equatorialXYVec η t false i - equatorialXYVec η t true i) =
      2 * η * |Real.sin t| := by
    change Real.sqrt ((η * Real.cos t - η * Real.cos t) ^ 2 +
        (1 * η * Real.sin t - -1 * η * Real.sin t) ^ 2 + (0 - 0) ^ 2) = 2 * η * |Real.sin t|
    have h : (η * Real.cos t - η * Real.cos t) ^ 2 +
        (1 * η * Real.sin t - -1 * η * Real.sin t) ^ 2 + (0 - 0) ^ 2 =
        (2 * η * Real.sin t) ^ 2 := by ring
    rw [h, Real.sqrt_sq_eq_abs, abs_mul, abs_of_nonneg (by linarith)]
  rw [hp, hm]
  constructor <;> intro h <;> linarith

/-- Pauli `X` and `Z` projective measurements are incompatible (`‖e_x + e_z‖ + ‖e_x - e_z‖ = 2√2 > 2`). -/
theorem pauliXZ_incompatible :
    ¬ JointlyMeasurable (fun x : Bool =>
      if x then unbiasedQubitPOVM ![0, 0, 1] (by simp [blochNorm, blochNormSq])
      else unbiasedQubitPOVM ![1, 0, 0] (by simp [blochNorm, blochNormSq])) := by
  rw [busch_joint_measurability_iff]
  have h1 : blochNorm (fun i => (![1, 0, 0] : Fin 3 → ℝ) i + (![0, 0, 1] : Fin 3 → ℝ) i) =
      Real.sqrt 2 := by
    simp [blochNorm, blochNormSq]; norm_num
  have h2 : blochNorm (fun i => (![1, 0, 0] : Fin 3 → ℝ) i - (![0, 0, 1] : Fin 3 → ℝ) i) =
      Real.sqrt 2 := by
    simp [blochNorm, blochNormSq]; norm_num
  rw [h1, h2]
  have hsq : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-- Pauli `X` and `Y` projective measurements are incompatible (`‖e_x + e_y‖ + ‖e_x - e_y‖ = 2√2 > 2`). -/
theorem pauliXY_incompatible :
    ¬ JointlyMeasurable (fun x : Bool =>
      if x then unbiasedQubitPOVM ![0, 1, 0] (by simp [blochNorm, blochNormSq])
      else unbiasedQubitPOVM ![1, 0, 0] (by simp [blochNorm, blochNormSq])) := by
  rw [busch_joint_measurability_iff]
  have h1 : blochNorm (fun i => (![1, 0, 0] : Fin 3 → ℝ) i + (![0, 1, 0] : Fin 3 → ℝ) i) =
      Real.sqrt 2 := by
    simp [blochNorm, blochNormSq]; norm_num
  have h2 : blochNorm (fun i => (![1, 0, 0] : Fin 3 → ℝ) i - (![0, 1, 0] : Fin 3 → ℝ) i) =
      Real.sqrt 2 := by
    simp [blochNorm, blochNormSq]; norm_num
  rw [h1, h2]
  have hsq : (1 : ℝ) < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  linarith

/-! ### Section 3: Theorem 1 & Theorem 2 — Standard Linear `n`-Local Network (Appendices B & C) -/

/-- Noiseless upper bound of the linear `n`-local BRGP inequality:
`B_{n-lin} = √(P₁ + P₂)` where `P_k = ∏_{i=1}^n E_{ik}` (Eq. 10). -/
def linearBound (P₁ P₂ : ℝ) : ℝ :=
  Real.sqrt (P₁ + P₂)

/-- Noisy BRGP value under extreme-party noise parameters `η₁, η₂`:
`B_{n-lin}^{(η₁, η₂)} = √(η₁ η₂) B_{n-lin}` (Eq. 20). -/
def noisyLinearBound (η₁ η₂ P₁ P₂ : ℝ) : ℝ :=
  Real.sqrt (η₁ * η₂) * linearBound P₁ P₂

/-- Optimal equatorial angle `r = arcsin √(P₁ / (P₁ + P₂))` (Eq. 12, 16). -/
def linearOptAngle (P₁ P₂ : ℝ) : ℝ :=
  Real.arcsin (Real.sqrt (P₁ / (P₁ + P₂)))

lemma sin_cos_linearOptAngle {P₁ P₂ : ℝ} (hP₁ : 0 < P₁) (hP₂ : 0 < P₂) :
    Real.sin (linearOptAngle P₁ P₂) = Real.sqrt (P₁ / (P₁ + P₂)) ∧
    Real.cos (linearOptAngle P₁ P₂) = Real.sqrt (P₂ / (P₁ + P₂)) := by
  have hden : 0 < P₁ + P₂ := by linarith
  have hle1 : P₁ / (P₁ + P₂) ≤ 1 := (div_le_one hden).mpr (by linarith)
  have hsq_le1 : Real.sqrt (P₁ / (P₁ + P₂)) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hle1
  have hsin : Real.sin (linearOptAngle P₁ P₂) = Real.sqrt (P₁ / (P₁ + P₂)) :=
    Real.sin_arcsin (by linarith [Real.sqrt_nonneg (P₁ / (P₁ + P₂))]) hsq_le1
  have hcos : Real.cos (linearOptAngle P₁ P₂) = Real.sqrt (P₂ / (P₁ + P₂)) := by
    rw [linearOptAngle, Real.cos_arcsin, Real.sq_sqrt (div_nonneg hP₁.le hden.le)]
    have h1 : 1 - P₁ / (P₁ + P₂) = P₂ / (P₁ + P₂) := by field_simp [hden.ne']; ring
    rw [h1]
  exact ⟨hsin, hcos⟩

/-- **Theorem 1 (Appendix B, Eqs. 15–23)**:
For any linear `n`-local network whose singular-value products `0 < P₂ ≤ P₁ ≤ 1` satisfy Eq. (15)
(`√P₁ + √P₂ < (P₁ + P₂) √(P₁ + P₂)`), the valid interval `((cos r + sin r) / (P₁ + P₂), 1]` for `η₁`
is nonempty, every `η₁` in this interval defines genuinely incompatible equatorial XZ measurements
for `A₁`, and there exists `η₂ ∈ [0, 1]` defining genuinely compatible equatorial XZ measurements
for `A_{n+1}` such that the noisy BRGP inequality is violated: `1 < B_{n-lin}^{(η₁, η₂)}`. -/
theorem theorem1_linear_single_incompatible {P₁ P₂ : ℝ} (hP₂ : 0 < P₂) (hP₂₁ : P₂ ≤ P₁)
    (hP₁ : P₁ ≤ 1)
    (hcrit : Real.sqrt P₁ + Real.sqrt P₂ < (P₁ + P₂) * Real.sqrt (P₁ + P₂)) :
    let r := linearOptAngle P₁ P₂
    let low := (Real.cos r + Real.sin r) / (P₁ + P₂)
    0 < low ∧ low < 1 ∧
    ∀ η₁ : ℝ, low < η₁ → η₁ ≤ 1 →
      ∃ (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ ≤ 1),
        ¬ JointlyMeasurable (equatorialXZPair η₁ r hη₁0 hη₁1) ∧
        ∃ (η₂ : ℝ) (hη₂0 : 0 ≤ η₂) (hη₂1 : η₂ ≤ 1),
          JointlyMeasurable (equatorialXZPair η₂ r hη₂0 hη₂1) ∧
          1 < noisyLinearBound η₁ η₂ P₁ P₂ := by
  intro r low
  have hP₁_pos : 0 < P₁ := lt_of_lt_of_le hP₂ hP₂₁
  have hsum_pos : 0 < P₁ + P₂ := by linarith
  have hsc := sin_cos_linearOptAngle hP₁_pos hP₂
  have hsin_pos : 0 < Real.sin r := by rw [hsc.1]; exact Real.sqrt_pos.mpr (div_pos hP₁_pos hsum_pos)
  have hcos_pos : 0 < Real.cos r := by rw [hsc.2]; exact Real.sqrt_pos.mpr (div_pos hP₂ hsum_pos)
  have hcs_eq : Real.cos r + Real.sin r = (Real.sqrt P₁ + Real.sqrt P₂) / Real.sqrt (P₁ + P₂) := by
    rw [hsc.1, hsc.2, Real.sqrt_div hP₁_pos.le, Real.sqrt_div hP₂.le]
    ring
  have hcs_pos : 0 < Real.cos r + Real.sin r := by linarith
  have hlow_pos : 0 < low := div_pos hcs_pos hsum_pos
  have hlow_lt_one : low < 1 := by
    rw [show low = (Real.cos r + Real.sin r) / (P₁ + P₂) from rfl, div_lt_one hsum_pos, hcs_eq,
      div_lt_iff₀ (Real.sqrt_pos.mpr hsum_pos)]
    exact hcrit
  -- Crucial observation: `(cos r + sin r)² ≥ P₁ + P₂` since `√P₁ ≥ P₁` and `√P₂ ≥ P₂` on `(0, 1]`.
  have hcs_sq_ge : P₁ + P₂ ≤ (Real.cos r + Real.sin r) ^ 2 := by
    have hP₂_le1 : P₂ ≤ 1 := hP₂₁.trans hP₁
    have hsr1 : P₁ ≤ Real.sqrt P₁ := by
      have h : P₁ ^ 2 ≤ P₁ := by nlinarith
      have hs := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq hP₁_pos.le] at hs
    have hsr2 : P₂ ≤ Real.sqrt P₂ := by
      have h : P₂ ^ 2 ≤ P₂ := by nlinarith
      have hs := Real.sqrt_le_sqrt h
      rwa [Real.sqrt_sq hP₂.le] at hs
    rw [hcs_eq, div_pow, Real.sq_sqrt hsum_pos.le, le_div_iff₀ hsum_pos]
    nlinarith
  refine ⟨hlow_pos, hlow_lt_one, fun η₁ hη₁_gt hη₁_le => ?_⟩
  have hη₁_pos : 0 < η₁ := hlow_pos.trans hη₁_gt
  refine ⟨hη₁_pos.le, hη₁_le, ?_, ?_⟩
  · -- Incompatibility of `A₁`: `η₁ (|cos r| + |sin r|) > 1`.
    rw [equatorialXZ_compatible_iff, abs_of_pos hcos_pos, abs_of_pos hsin_pos]
    push Not
    have hmul : Real.cos r + Real.sin r < η₁ * (P₁ + P₂) :=
      (div_lt_iff₀ hsum_pos).mp hη₁_gt
    have hstep : (Real.cos r + Real.sin r) * (Real.cos r + Real.sin r) <
        η₁ * (P₁ + P₂) * (Real.cos r + Real.sin r) :=
      mul_lt_mul_of_pos_right hmul hcs_pos
    nlinarith [sq (Real.cos r + Real.sin r)]
  · -- Compatible witness `η₂ := 1 / (cos r + sin r)` (upper endpoint of Eq. 23).
    set η₂ : ℝ := 1 / (Real.cos r + Real.sin r)
    have hη₂_pos : 0 < η₂ := div_pos one_pos hcs_pos
    have hcs_ge1 : 1 ≤ Real.cos r + Real.sin r := by
      have hsq : 1 ^ 2 ≤ (Real.cos r + Real.sin r) ^ 2 := by
        have h1 := Real.cos_sq_add_sin_sq r
        nlinarith [mul_pos hcos_pos hsin_pos]
      have hs := Real.sqrt_le_sqrt hsq
      rwa [Real.sqrt_sq zero_le_one, Real.sqrt_sq hcs_pos.le] at hs
    have hη₂_le1 : η₂ ≤ 1 := (div_le_one hcs_pos).mpr hcs_ge1
    refine ⟨η₂, hη₂_pos.le, hη₂_le1, ?_, ?_⟩
    · rw [equatorialXZ_compatible_iff, abs_of_pos hcos_pos, abs_of_pos hsin_pos]
      have heq : η₂ * (Real.cos r + Real.sin r) = 1 := by
        simp only [η₂]; field_simp [hcs_pos.ne']
      linarith
    · rw [noisyLinearBound, linearBound, ← Real.sqrt_mul (mul_nonneg hη₁_pos.le hη₂_pos.le)]
      have hgt1 : 1 < η₁ * η₂ * (P₁ + P₂) := by
        have hmul : Real.cos r + Real.sin r < η₁ * (P₁ + P₂) :=
          (div_lt_iff₀ hsum_pos).mp hη₁_gt
        have hrew : η₁ * η₂ * (P₁ + P₂) = (η₁ * (P₁ + P₂)) / (Real.cos r + Real.sin r) := by
          simp only [η₂]; ring
        rw [hrew, one_lt_div hcs_pos]
        exact hmul
      rw [← Real.sqrt_one]
      exact Real.sqrt_lt_sqrt zero_le_one hgt1

/-- Section I numerical witness (`n = 2`, Werner states `v₁ = 0.87, v₂ = 0.97`,
`η₁ = 0.664 √2`, `η₂ = 0.494 √2`, `t = π / 4`):
`A₁` is incompatible, `A₃` is compatible, and BRGP inequality is violated (`> 1`). -/
theorem sec1_bilocal_werner_example :
    let v₁ : ℝ := 87 / 100
    let v₂ : ℝ := 97 / 100
    let η₁ : ℝ := (664 / 1000) * Real.sqrt 2
    let η₂ : ℝ := (494 / 1000) * Real.sqrt 2
    let t : ℝ := Real.pi / 4
    ∃ (hη₁0 : 0 ≤ η₁) (hη₁1 : η₁ ≤ 1) (hη₂0 : 0 ≤ η₂) (hη₂1 : η₂ ≤ 1),
      ¬ JointlyMeasurable (equatorialXZPair η₁ t hη₁0 hη₁1) ∧
      JointlyMeasurable (equatorialXZPair η₂ t hη₂0 hη₂1) ∧
      1 < noisyLinearBound η₁ η₂ (v₁ * v₂) (v₁ * v₂) := by
  intro v₁ v₂ η₁ η₂ t
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lt : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hη₁0 : 0 ≤ η₁ := by positivity
  have hη₁1 : η₁ ≤ 1 := by simp only [η₁]; nlinarith
  have hη₂0 : 0 ≤ η₂ := by positivity
  have hη₂1 : η₂ ≤ 1 := by simp only [η₂]; nlinarith
  have hcs : |Real.cos t| + |Real.sin t| = Real.sqrt 2 := by
    simp only [t, Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [abs_of_pos (div_pos hs2_pos (by norm_num))]
    ring
  refine ⟨hη₁0, hη₁1, hη₂0, hη₂1, ?_, ?_, ?_⟩
  · rw [equatorialXZ_compatible_iff, hcs]
    simp only [η₁]
    nlinarith
  · rw [equatorialXZ_compatible_iff, hcs]
    simp only [η₂]
    nlinarith
  · rw [noisyLinearBound, linearBound, ← Real.sqrt_mul (mul_nonneg hη₁0 hη₂0), ← Real.sqrt_one]
    apply Real.sqrt_lt_sqrt zero_le_one
    have hprod : η₁ * η₂ * (v₁ * v₂ + v₁ * v₂) =
        (664 / 1000) * (494 / 1000) * 2 * (2 * (87 / 100) * (97 / 100)) := by
      simp only [η₁, η₂, v₁, v₂]
      calc
        664 / 1000 * Real.sqrt 2 * (494 / 1000 * Real.sqrt 2) * (87 / 100 * (97 / 100) + 87 / 100 * (97 / 100))
            = (664 / 1000) * (494 / 1000) * Real.sqrt 2 ^ 2 * (2 * (87 / 100) * (97 / 100)) := by ring
        _ = (664 / 1000) * (494 / 1000) * 2 * (2 * (87 / 100) * (97 / 100)) := by rw [hs2_sq]
    rw [hprod]
    norm_num

/-- **Theorem 2 (Appendix C, Eqs. 24–26)**:
When both extreme parties perform incompatible Pauli `{σ₁, σ₃}` measurements (`pauliXZ_incompatible`),
the resulting BRGP LHS `√|I_n| + √|J_n| = (√(∏ E_{i1}) + √(∏ E_{i3})) / 2` never exceeds `1`
for any `n` two-qubit states with correlation tensor singular values `|E i j| ≤ 1`. -/
theorem theorem2_linear_pauli_xz_no_violation (n : ℕ) (E : Fin n → Fin 3 → ℝ)
    (hE : ∀ i j, |E i j| ≤ 1) :
    let I_n := (1 / 4 : ℝ) * ∏ i : Fin n, E i 2
    let J_n := (1 / 4 : ℝ) * ∏ i : Fin n, E i 0
    Real.sqrt |I_n| + Real.sqrt |J_n| =
      (Real.sqrt (∏ i : Fin n, |E i 0|) + Real.sqrt (∏ i : Fin n, |E i 2|)) / 2 ∧
    Real.sqrt |I_n| + Real.sqrt |J_n| ≤ 1 := by
  intro I_n J_n
  have hprod_le : ∀ j : Fin 3, ∏ i : Fin n, |E i j| ≤ 1 := fun j =>
    prod_abs_le_one (fun i => E i j) (fun i => hE i j)
  have hprod_nn : ∀ j : Fin 3, 0 ≤ ∏ i : Fin n, |E i j| := fun j =>
    Finset.prod_nonneg (fun i _ => abs_nonneg _)
  have hI : Real.sqrt |I_n| = Real.sqrt (∏ i : Fin n, |E i 2|) / 2 := by
    simp only [I_n, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num), Finset.abs_prod]
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hJ : Real.sqrt |J_n| = Real.sqrt (∏ i : Fin n, |E i 0|) / 2 := by
    simp only [J_n, abs_mul, abs_of_pos (show (0 : ℝ) < 1 / 4 by norm_num), Finset.abs_prod]
    rw [Real.sqrt_mul (by norm_num),
      show Real.sqrt (1 / 4 : ℝ) = 1 / 2 by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring
  have hsr0 : Real.sqrt (∏ i : Fin n, |E i 0|) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hprod_le 0)
  have hsr2 : Real.sqrt (∏ i : Fin n, |E i 2|) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt (hprod_le 2)
  rw [hI, hJ]
  exact ⟨by ring, by linarith⟩

/-! ### Section 4: Theorem 4, Appendix F Erratum, and Theorem 5 — Star `n`-Local Network -/

/-- Noisy star `n`-local LHS under edge noise parameters `η : Fin n → ℝ`:
`V_{n-star}^{(η)} = (∏_{i=1}^n η_i)^(1/n) * V_{n-star}` (Eq. 44). -/
def noisyStarBound (n : ℕ) (η : Fin n → ℝ) (V : ℝ) : ℝ :=
  (∏ i : Fin n, η i) ^ ((1 : ℝ) / n) * V

/-- **Theorem 4 (Appendix E, Eqs. 38–50)**:
In any standard `n`-local star network (`n ≥ 2`) with equatorial angle `t ∈ (0, π/2)` and
noiseless star value `V > 0` satisfying Eq. (41) `(cos t + sin t)^(n-1) < V^n` and
`V ≤ cos t + sin t`: for every `η₁ ∈ ((cos t + sin t)^(n-1) / V^n, 1]`, party `A₂` performs
genuinely incompatible equatorial XY measurements, while there exist `η₂, …, η_n ∈ [0, 1]`
such that all `n - 1` remaining edge parties perform genuinely compatible equatorial XY
measurements and the star `n`-local inequality Eq. (5) is violated (`1 < V_{n-star}^{(η)}`). -/
theorem theorem4_star_single_incompatible {n : ℕ} (hn : 2 ≤ n) {t V : ℝ}
    (hcos : 0 < Real.cos t) (hsin : 0 < Real.sin t) (hV : 0 < V)
    (hcrit : (Real.cos t + Real.sin t) ^ (n - 1) < V ^ n)
    (hV_le : V ≤ Real.cos t + Real.sin t) :
    let low := (Real.cos t + Real.sin t) ^ (n - 1) / V ^ n
    0 < low ∧ low < 1 ∧
    ∀ η₁ : ℝ, low < η₁ → η₁ ≤ 1 →
      ∃ (η : Fin n → ℝ) (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1),
        η ⟨0, by omega⟩ = η₁ ∧
        ¬ JointlyMeasurable (equatorialXYPair (η ⟨0, by omega⟩) t (hη0 ⟨0, by omega⟩) (hη1 ⟨0, by omega⟩)) ∧
        (∀ i : Fin n, i.val ≠ 0 →
          JointlyMeasurable (equatorialXYPair (η i) t (hη0 i) (hη1 i))) ∧
        1 < noisyStarBound n η V := by
  intro low
  have hcs_pos : 0 < Real.cos t + Real.sin t := by linarith
  have hcs_ge1 : 1 ≤ Real.cos t + Real.sin t := by
    have hsq : 1 ^ 2 ≤ (Real.cos t + Real.sin t) ^ 2 := by
      have h1 := Real.cos_sq_add_sin_sq t
      nlinarith [mul_pos hcos hsin]
    have hs := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq zero_le_one, Real.sqrt_sq hcs_pos.le] at hs
  have hVn_pos : 0 < V ^ n := pow_pos hV n
  have hlow_pos : 0 < low := div_pos (pow_pos hcs_pos _) hVn_pos
  have hlow_lt_one : low < 1 := (div_lt_one hVn_pos).mpr hcrit
  refine ⟨hlow_pos, hlow_lt_one, fun η₁ hη₁_gt hη₁_le => ?_⟩
  have hη₁_pos : 0 < η₁ := hlow_pos.trans hη₁_gt
  set ηc : ℝ := 1 / (Real.cos t + Real.sin t)
  have hηc_pos : 0 < ηc := div_pos one_pos hcs_pos
  have hηc_le1 : ηc ≤ 1 := (div_le_one hcs_pos).mpr hcs_ge1
  let η : Fin n → ℝ := fun i => if i.val = 0 then η₁ else ηc
  have hη0 : ∀ i, 0 ≤ η i := fun i => by
    simp only [η]; split_ifs <;> linarith
  have hη1 : ∀ i, η i ≤ 1 := fun i => by
    simp only [η]; split_ifs <;> assumption
  refine ⟨η, hη0, hη1, by simp [η], ?_, ?_, ?_⟩
  · -- `A₂` (`i = 0`) is incompatible because `η₁ > (cos t + sin t)^(n-1) / V^n ≥ 1 / (cos t + sin t)`.
    rw [equatorialXY_compatible_iff, abs_of_pos hcos, abs_of_pos hsin]
    push Not
    simp only [η, ↓reduceIte]
    have hVn_le : V ^ n ≤ (Real.cos t + Real.sin t) ^ n := pow_le_pow_left₀ hV.le hV_le n
    have hpow : (Real.cos t + Real.sin t) ^ n = (Real.cos t + Real.sin t) ^ (n - 1) * (Real.cos t + Real.sin t) := by
      rw [← pow_succ, Nat.sub_add_cancel (by omega)]
    have hmul : (Real.cos t + Real.sin t) ^ (n - 1) < η₁ * V ^ n :=
      (div_lt_iff₀ hVn_pos).mp hη₁_gt
    have hstep : (Real.cos t + Real.sin t) ^ n < η₁ * V ^ n * (Real.cos t + Real.sin t) := by
      rw [hpow]; exact mul_lt_mul_of_pos_right hmul hcs_pos
    nlinarith
  · -- Remaining `n - 1` edge parties (`i ≠ 0`) have `η i = 1 / (cos t + sin t)`, hence compatible.
    intro i hi
    rw [equatorialXY_compatible_iff, abs_of_pos hcos, abs_of_pos hsin]
    simp only [η, hi, ↓reduceIte, ηc]
    have heq : 1 / (Real.cos t + Real.sin t) * (Real.cos t + Real.sin t) = 1 := by
      field_simp [hcs_pos.ne']
    linarith
  · -- Violation `1 < (∏ i, η i)^(1/n) * V` (Eq. 44).
    have hprod : ∏ i : Fin n, η i = η₁ * ηc ^ (n - 1) := by
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) η (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      rw [← hsplit]
      have h0 : η ⟨0, by omega⟩ = η₁ := by simp [η]
      rw [h0]
      congr 1
      have hconst : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), η i = ηc := by
        intro i hi
        have hne : i ≠ ⟨0, by omega⟩ := Finset.ne_of_mem_erase hi
        have hv : i.val ≠ 0 := fun h => hne (Fin.ext h)
        simp [η, hv]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hprod_gt : 1 < (∏ i : Fin n, η i) * V ^ n := by
      rw [hprod]
      have hmul : (Real.cos t + Real.sin t) ^ (n - 1) < η₁ * V ^ n :=
        (div_lt_iff₀ hVn_pos).mp hη₁_gt
      have hrew : η₁ * ηc ^ (n - 1) * V ^ n = (η₁ * V ^ n) / (Real.cos t + Real.sin t) ^ (n - 1) := by
        simp only [ηc, one_div, inv_pow]; ring
      rw [hrew, one_lt_div (pow_pos hcs_pos _)]
      exact hmul
    have hprod_nn : 0 ≤ ∏ i : Fin n, η i := Finset.prod_nonneg fun i _ => hη0 i
    have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
    have h1 : (1 : ℝ) < ((∏ i : Fin n, η i) * V ^ n) ^ ((1 : ℝ) / n) := by
      have h := Real.rpow_lt_rpow zero_le_one hprod_gt (div_pos one_pos hn_pos)
      rwa [Real.one_rpow] at h
    rw [Real.mul_rpow hprod_nn hVn_pos.le, ← Real.rpow_natCast V n,
      ← Real.rpow_mul hV.le, mul_one_div_cancel hn_pos.ne', Real.rpow_one] at h1
    exact h1

/-- Section IV numerical witness (`n = 3` trilocal star network, `v = 0.93`,
`η₁ = 0.672 √2`, `η₂ = 0.5 √2`, `η₃ = 0.488 √2`):
`A₂` is incompatible, `A₃, A₄` are compatible, and `V_{3-star}^{(η)} > 1`. -/
theorem sec4_trilocal_star_werner_example :
    let v : ℝ := 93 / 100
    let t : ℝ := Real.pi / 4
    let η : Fin 3 → ℝ := ![(672 / 1000) * Real.sqrt 2, (5 / 10) * Real.sqrt 2, (488 / 1000) * Real.sqrt 2]
    ∃ (hη0 : ∀ i, 0 ≤ η i) (hη1 : ∀ i, η i ≤ 1),
      ¬ JointlyMeasurable (equatorialXYPair (η 0) t (hη0 0) (hη1 0)) ∧
      JointlyMeasurable (equatorialXYPair (η 1) t (hη0 1) (hη1 1)) ∧
      JointlyMeasurable (equatorialXYPair (η 2) t (hη0 2) (hη1 2)) ∧
      1 < noisyStarBound 3 η (v * Real.sqrt 2) := by
  intro v t η
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hs2_lt : Real.sqrt 2 < 1415 / 1000 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hη0 : ∀ i, 0 ≤ η i := fun i => by fin_cases i <;> simp [η]
  have hη1 : ∀ i, η i ≤ 1 := fun i => by fin_cases i <;> simp [η] <;> nlinarith
  have hcs : |Real.cos t| + |Real.sin t| = Real.sqrt 2 := by
    simp only [t, Real.cos_pi_div_four, Real.sin_pi_div_four]
    rw [abs_of_pos (div_pos hs2_pos (by norm_num))]
    ring
  refine ⟨hη0, hη1, ?_, ?_, ?_, ?_⟩
  · have h0 : η 0 = 672 / 1000 * Real.sqrt 2 := rfl
    rw [equatorialXY_compatible_iff, hcs, h0]; nlinarith
  · have h1' : η 1 = 5 / 10 * Real.sqrt 2 := rfl
    rw [equatorialXY_compatible_iff, hcs, h1']; nlinarith
  · have h2 : η 2 = 488 / 1000 * Real.sqrt 2 := rfl
    rw [equatorialXY_compatible_iff, hcs, h2]; nlinarith
  · -- `(η₀ η₁ η₂) * (v √2)³ > 1 ⇒ (η₀ η₁ η₂)^(1/3) * (v √2) > 1`.
    have hV_pos : 0 < v * Real.sqrt 2 := by positivity
    have hprod_nn : 0 ≤ ∏ i : Fin 3, η i := Finset.prod_nonneg fun i _ => hη0 i
    have hcube : (1 : ℝ) < (∏ i : Fin 3, η i) * (v * Real.sqrt 2) ^ 3 := by
      have h0 : η 0 = (672 / 1000) * Real.sqrt 2 := rfl
      have h1 : η 1 = (5 / 10) * Real.sqrt 2 := rfl
      have h2 : η 2 = (488 / 1000) * Real.sqrt 2 := rfl
      rw [Fin.prod_univ_three, h0, h1, h2]
      have hpow6 : (Real.sqrt 2) ^ 6 = 8 := by
        calc
          (Real.sqrt 2) ^ 6 = ((Real.sqrt 2) ^ 2) ^ 3 := by ring
          _ = 2 ^ 3 := by rw [hs2_sq]
          _ = 8 := by norm_num
      have hrew : (672 / 1000 * Real.sqrt 2) * (5 / 10 * Real.sqrt 2) * (488 / 1000 * Real.sqrt 2) *
          (v * Real.sqrt 2) ^ 3 =
          (672 / 1000) * (5 / 10) * (488 / 1000) * v ^ 3 * (Real.sqrt 2) ^ 6 := by ring
      rw [hrew, hpow6]
      norm_num [v]
    have h1 : (1 : ℝ) < ((∏ i : Fin 3, η i) * (v * Real.sqrt 2) ^ 3) ^ ((1 : ℝ) / 3) := by
      have h := Real.rpow_lt_rpow zero_le_one hcube (by norm_num : (0 : ℝ) < 1 / 3)
      rwa [Real.one_rpow] at h
    rw [Real.mul_rpow hprod_nn (pow_pos hV_pos 3).le, ← Real.rpow_natCast (v * Real.sqrt 2) 3,
      ← Real.rpow_mul hV_pos.le] at h1
    have hexp : ((3 : ℕ) : ℝ) * (1 / 3) = 1 := by norm_num
    rw [hexp, Real.rpow_one] at h1
    simpa [noisyStarBound] using h1

/-- **Formal Erratum (`e001`) on Section IV / Appendix F (`n = 4, v = 0.74`)**:
1. Under the paper's own exact formulas Eq. (55) and Eq. (44) for four identical Werner states
   `v = 0.74` with `η₁ = 1` and remaining noise parameters `1/√2`, NEITHER the linear 4-local
   inequality (`B_{4-lin}^{(1, 1/√2)} < 0.66 < 1`) NOR the star 4-local inequality
   (`V_{4-star}^{(1, 1/√2, 1/√2, 1/√2)} < 0.81 < 1`) is violated, refuting the paper's claimed
   `1.0114` in Appendix F (the paper erroneously evaluated `2^(1/8) * 0.74^(1/4) > 1.011`).
2. More generally, for ALL `n ≥ 2` and ALL identical Werner visibilities `v > 0`, the optimal
   single-incompatible / rest-compatible linear and star violation thresholds are IDENTICAL:
   `1 < B_{n-lin}^{(1, 1/√2)} ↔ 1 < V_{n-star}^{(1, 1/√2, …, 1/√2)}`. -/
theorem appendixF_werner_erratum :
    let v : ℝ := 74 / 100
    let ηStar : Fin 4 → ℝ := fun i => if i.val = 0 then 1 else 1 / Real.sqrt 2
    noisyLinearBound 1 (1 / Real.sqrt 2) (v ^ 4) (v ^ 4) < 66 / 100 ∧
    noisyStarBound 4 ηStar (v * Real.sqrt 2) < 81 / 100 ∧
    1011 / 1000 < (2 : ℝ) ^ ((1 : ℝ) / 8) * v ^ ((1 : ℝ) / 4) ∧
    ∀ (n : ℕ) (_hn : 2 ≤ n) (w : ℝ) (_hw : 0 < w),
      (1 < noisyLinearBound 1 (1 / Real.sqrt 2) (w ^ n) (w ^ n) ↔
        1 < noisyStarBound n (fun i => if i.val = 0 then 1 else 1 / Real.sqrt 2) (w * Real.sqrt 2)) := by
  intro v ηStar
  have hs2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hs2_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hlin_val : noisyLinearBound 1 (1 / Real.sqrt 2) (v ^ 4) (v ^ 4) < 66 / 100 := by
    rw [noisyLinearBound, linearBound, ← Real.sqrt_mul (by positivity)]
    have harg : 1 * (1 / Real.sqrt 2) * (v ^ 4 + v ^ 4) = Real.sqrt 2 * v ^ 4 := by
      field_simp [hs2_pos.ne']
      rw [hs2_sq]; ring
    rw [harg, Real.sqrt_lt' (by norm_num)]
    have hs2_lt : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    simp only [v]
    nlinarith
  have hstar_val : noisyStarBound 4 ηStar (v * Real.sqrt 2) < 81 / 100 := by
    have hprod : ∏ i : Fin 4, ηStar i = (1 / Real.sqrt 2) ^ 3 := by
      simp [Fin.prod_univ_four, ηStar]; ring
    have hpow4 : (noisyStarBound 4 ηStar (v * Real.sqrt 2)) ^ 4 = Real.sqrt 2 * v ^ 4 := by
      rw [noisyStarBound, hprod, mul_pow]
      have h1 : (((1 / Real.sqrt 2) ^ 3) ^ ((1 : ℝ) / 4)) ^ 4 = (1 / Real.sqrt 2) ^ 3 := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        norm_num
      have hpow4_cast : ((4 : ℕ) : ℝ) = 4 := by norm_num
      rw [hpow4_cast, h1, mul_pow]
      have hs4 : (Real.sqrt 2) ^ 4 = 4 := by
        calc (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
          _ = 4 := by rw [hs2_sq]; norm_num
      rw [hs4]
      field_simp [hs2_pos.ne']
      calc
        v ^ 4 * 4 = v ^ 4 * (Real.sqrt 2) ^ 4 := by rw [hs4]
        _ = (Real.sqrt 2) ^ 4 * v ^ 4 := by ring
    have hnn : 0 ≤ noisyStarBound 4 ηStar (v * Real.sqrt 2) := by
      rw [noisyStarBound]; positivity
    have hlt4 : (noisyStarBound 4 ηStar (v * Real.sqrt 2)) ^ 4 < (81 / 100 : ℝ) ^ 4 := by
      rw [hpow4]
      have hs2_lt : Real.sqrt 2 < 1415 / 1000 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
      simp only [v]
      nlinarith
    by_contra hge
    push Not at hge
    have hpow_ge : (81 / 100 : ℝ) ^ 4 ≤ (noisyStarBound 4 ηStar (v * Real.sqrt 2)) ^ 4 :=
      pow_le_pow_left₀ (by norm_num) hge 4
    linarith
  have herr_val : 1011 / 1000 < (2 : ℝ) ^ ((1 : ℝ) / 8) * v ^ ((1 : ℝ) / 4) := by
    have hnn : 0 ≤ (2 : ℝ) ^ ((1 : ℝ) / 8) * v ^ ((1 : ℝ) / 4) := by
      simp only [v]; positivity
    have h8 : (1011 / 1000 : ℝ) ^ 8 < ((2 : ℝ) ^ ((1 : ℝ) / 8) * v ^ ((1 : ℝ) / 4)) ^ 8 := by
      have hv_nn : 0 ≤ v := by simp only [v]; norm_num
      rw [mul_pow, ← Real.rpow_natCast ((2 : ℝ) ^ ((1 : ℝ) / 8)) 8,
        ← Real.rpow_natCast (v ^ ((1 : ℝ) / 4)) 8,
        ← Real.rpow_mul (by norm_num), ← Real.rpow_mul hv_nn]
      have h8a : (1 : ℝ) / 8 * (8 : ℕ) = 1 := by norm_num
      have h8b : (1 : ℝ) / 4 * (8 : ℕ) = (2 : ℕ) := by norm_num
      rw [h8a, h8b, Real.rpow_one, Real.rpow_natCast]
      norm_num [v]
    by_contra hle
    push Not at hle
    have hpow_le : ((2 : ℝ) ^ ((1 : ℝ) / 8) * v ^ ((1 : ℝ) / 4)) ^ 8 ≤ (1011 / 1000 : ℝ) ^ 8 :=
      pow_le_pow_left₀ hnn hle 8
    linarith
  refine ⟨hlin_val, hstar_val, herr_val, fun n hn w hw => ?_⟩
  have hlin_iff : 1 < noisyLinearBound 1 (1 / Real.sqrt 2) (w ^ n) (w ^ n) ↔ 1 < 2 * w ^ (2 * n) := by
    rw [noisyLinearBound, linearBound, ← Real.sqrt_mul (by positivity)]
    have harg : 1 * (1 / Real.sqrt 2) * (w ^ n + w ^ n) = Real.sqrt 2 * w ^ n := by
      field_simp [hs2_pos.ne']
      rw [hs2_sq]; ring
    rw [harg, Real.lt_sqrt zero_le_one, one_pow]
    constructor
    · intro h
      have hsq : (1 : ℝ) ^ 2 < (Real.sqrt 2 * w ^ n) ^ 2 := by nlinarith
      rw [mul_pow, hs2_sq, ← pow_mul, mul_comm n 2] at hsq
      linarith
    · intro h
      have hsq : (1 : ℝ) ^ 2 < (Real.sqrt 2 * w ^ n) ^ 2 := by
        rw [mul_pow, hs2_sq, ← pow_mul, mul_comm n 2]; linarith
      have hs := Real.sqrt_lt_sqrt (by norm_num) hsq
      rwa [Real.sqrt_sq zero_le_one, Real.sqrt_sq (by positivity)] at hs
  have hstar_iff :
      1 < noisyStarBound n (fun i => if i.val = 0 then 1 else 1 / Real.sqrt 2) (w * Real.sqrt 2) ↔
      1 < 2 * w ^ (2 * n) := by
    set η : Fin n → ℝ := fun i => if i.val = 0 then 1 else 1 / Real.sqrt 2
    have hprod : ∏ i : Fin n, η i = (1 / Real.sqrt 2) ^ (n - 1) := by
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) η
        (Finset.mem_univ (⟨0, by omega⟩ : Fin n))
      rw [← hsplit]
      have h0 : η ⟨0, by omega⟩ = 1 := by simp [η]
      rw [h0, one_mul]
      have hconst : ∀ i ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), η i = 1 / Real.sqrt 2 := by
        intro i hi
        have hv : i.val ≠ 0 := fun h => Finset.ne_of_mem_erase hi (Fin.ext h)
        simp [η, hv]
      rw [Finset.prod_congr rfl hconst, Finset.prod_const,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    have hnn : 0 ≤ noisyStarBound n η (w * Real.sqrt 2) := by
      rw [noisyStarBound, hprod]; positivity
    have h2n_pos : 0 < 2 * n := by omega
    have hpow2n : (noisyStarBound n η (w * Real.sqrt 2)) ^ (2 * n) = 2 * w ^ (2 * n) := by
      rw [noisyStarBound, hprod, mul_pow]
      have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have h1 : (((1 / Real.sqrt 2) ^ (n - 1)) ^ ((1 : ℝ) / n)) ^ (2 * n) =
          (1 / Real.sqrt 2) ^ (2 * (n - 1)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
        have hexp : (1 : ℝ) / n * (2 * n : ℕ) = (2 : ℝ) := by
          push_cast; field_simp [hn_ne]
        rw [hexp, show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast, ← pow_mul, mul_comm]
      rw [h1, mul_pow]
      have hinv2 : (1 / Real.sqrt 2) ^ (2 * (n - 1)) = (1 / 2 : ℝ) ^ (n - 1) := by
        rw [pow_mul, div_pow, one_pow, hs2_sq]
      have hs2_2n : (Real.sqrt 2) ^ (2 * n) = 2 ^ n := by
        rw [pow_mul, hs2_sq]
      rw [hinv2, hs2_2n]
      have h2n : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
        rw [mul_comm, ← pow_succ, Nat.sub_add_cancel (by omega)]
      rw [h2n, one_div, inv_pow]
      have h2ne : (2 : ℝ) ^ (n - 1) ≠ 0 := by positivity
      field_simp [h2ne]
    constructor
    · intro h
      have hp := pow_lt_pow_left₀ h zero_le_one h2n_pos.ne'
      rwa [one_pow, hpow2n] at hp
    · intro h
      by_contra hle
      push Not at hle
      have hp := pow_le_pow_left₀ hnn hle (2 * n)
      rw [one_pow, hpow2n] at hp
      linarith
  exact hlin_iff.trans hstar_iff.symm

/-- Set of even-parity binary tuples `h : Fin n → Bool` (even number of `true` entries). -/
def evenParityTuples (n : ℕ) : Finset (Fin n → Bool) :=
  Finset.univ.filter fun h => Even (Finset.univ.filter fun i => h i = true).card

lemma card_evenParityTuples {n : ℕ} (hn : 1 ≤ n) :
    (evenParityTuples n).card = 2 ^ (n - 1) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  -- Bijection `(Fin m → Bool) ≃ evenParityTuples (m + 1)` by fixing the last bit to match parity.
  let e : (Fin m → Bool) → (Fin (m + 1) → Bool) := fun f i =>
    if h : i.val < m then f ⟨i.val, h⟩
    else decide (Odd (Finset.univ.filter fun j : Fin m => f j = true).card)
  have he_mem : ∀ f, e f ∈ evenParityTuples (m + 1) := by
    intro f
    rw [evenParityTuples, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    set S := Finset.univ.filter fun i : Fin (m + 1) => e f i = true
    set S₀ := Finset.univ.filter fun j : Fin m => f j = true
    have hsplit : S.card = S₀.card + (if Odd S₀.card then 1 else 0) := by
      have hbij : (S.erase (Fin.last m)).card = S₀.card := by
        refine Finset.card_bij
          (fun i hi => ⟨i.val, by
            have hne : i.val ≠ m := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
            have := i.isLt
            omega⟩) ?_ ?_ ?_
        · intro i hi
          rw [Finset.mem_erase] at hi
          have hlt : i.val < m := by
            have := i.isLt
            have hne : i.val ≠ m := fun h => hi.1 (Fin.ext h)
            omega
          have hmem := (Finset.mem_filter.mp hi.2).2
          simp only [e, hlt, ↓reduceDIte] at hmem
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hmem⟩
        · intro i₁ _ i₂ _ heq
          exact Fin.ext (by simpa using congrArg Fin.val heq)
        · intro j hj
          refine ⟨⟨j.val, by omega⟩, ?_, by simp⟩
          rw [Finset.mem_erase]
          refine ⟨fun h => by have := congrArg Fin.val h; simp [Fin.last] at this; omega, ?_⟩
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          have hmem := (Finset.mem_filter.mp hj).2
          simpa [e, j.isLt] using hmem
      by_cases hodd : Odd S₀.card
      · have hlast : Fin.last m ∈ S := by
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          simp [e, S₀, hodd]
        simp only [hodd, ↓reduceIte]
        rw [← hbij, Finset.card_erase_add_one hlast]
      · have hlast : Fin.last m ∉ S := by
          rw [Finset.mem_filter]
          intro h
          have h2 := h.2
          simp [e, S₀, hodd] at h2
        simp only [hodd, ↓reduceIte, add_zero]
        rw [← hbij, Finset.erase_eq_of_notMem hlast]
    rw [hsplit]
    by_cases hodd : Odd S₀.card
    · simp only [hodd, ↓reduceIte]; exact hodd.add_odd odd_one
    · simp only [hodd, ↓reduceIte, add_zero]; exact Nat.not_odd_iff_even.mp hodd
  have hcard : (evenParityTuples (m + 1)).card = Fintype.card (Fin m → Bool) := by
    symm
    refine Finset.card_bij (fun f _ => e f) (fun f _ => he_mem f) ?_ ?_
    · intro f₁ _ f₂ _ heq
      funext j
      have hj := congrFun heq ⟨j.val, by omega⟩
      simpa [e, j.isLt] using hj
    · intro h hh
      refine ⟨fun j => h ⟨j.val, by omega⟩, Finset.mem_univ _, ?_⟩
      funext i
      by_cases hlt : i.val < m
      · simp [e, hlt]
      · have hi : i = Fin.last m := Fin.ext (by simp [Fin.last]; omega)
        subst hi
        have hev : Even (Finset.univ.filter fun k : Fin (m + 1) => h k = true).card :=
          (Finset.mem_filter.mp hh).2
        set S := Finset.univ.filter fun k : Fin (m + 1) => h k = true
        set S₀ := Finset.univ.filter fun j : Fin m => h ⟨j.val, by omega⟩ = true
        have hbij : (S.erase (Fin.last m)).card = S₀.card := by
          refine Finset.card_bij
            (fun k hk => ⟨k.val, by
              have hne : k.val ≠ m := fun heq => (Finset.mem_erase.mp hk).1 (Fin.ext heq)
              have := k.isLt
              omega⟩) ?_ ?_ ?_
          · intro k hk
            have hne : k.val ≠ m := fun heq => (Finset.mem_erase.mp hk).1 (Fin.ext heq)
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_erase.mp hk).2).2⟩
          · intro k₁ _ k₂ _ heq; exact Fin.ext (by simpa using congrArg Fin.val heq)
          · intro j hj
            refine ⟨⟨j.val, by omega⟩, Finset.mem_erase.mpr ⟨fun heq => by
              have := congrArg Fin.val heq; simp [Fin.last] at this; omega,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hj).2⟩⟩, by simp⟩
        simp only [e, Fin.val_last, lt_irrefl, ↓reduceDIte]
        cases hval : h (Fin.last m)
        · have hnot : Fin.last m ∉ S := by simp [S, hval]
          have heq_card : S.card = S₀.card := by rw [← hbij, Finset.erase_eq_of_notMem hnot]
          have hnot_odd : ¬ Odd S₀.card := Nat.not_odd_iff_even.mpr (heq_card ▸ hev)
          simp [S₀, hnot_odd]
        · have hmem : Fin.last m ∈ S := by simp [S, hval]
          have heq_card : S₀.card + 1 = S.card := by rw [← hbij, Finset.card_erase_add_one hmem]
          have hodd : Odd S₀.card := by
            obtain ⟨k, hk⟩ := hev
            refine ⟨k - 1, ?_⟩
            omega
          simp [S₀, hodd]
  rw [hcard]
  simp

/-- **Theorem 5 (Appendix G, Eqs. 58–59)**:
When all `n` edge parties (`n ≥ 2`) perform incompatible Pauli `{σ₁, σ₂}` measurements
(`pauliXY_incompatible`), the star `n`-local inequality LHS Eq. (5) never exceeds `1`
for any `n` two-qubit states with correlation tensor singular values `|E i j| ≤ 1`. -/
theorem theorem5_star_pauli_xy_no_violation {n : ℕ} (hn : 2 ≤ n) (E : Fin n → Fin 3 → ℝ)
    (hE : ∀ i j, |E i j| ≤ 1) :
    (1 / (2 : ℝ) ^ (n - 2)) *
      ∑ h ∈ evenParityTuples n,
        ((1 / (2 : ℝ) ^ n) * ∏ i : Fin n, |E i (if h i then 1 else 0)|) ^ ((1 : ℝ) / n) ≤ 1 := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hterm : ∀ h ∈ evenParityTuples n,
      ((1 / (2 : ℝ) ^ n) * ∏ i : Fin n, |E i (if h i then 1 else 0)|) ^ ((1 : ℝ) / n) ≤ 1 / 2 := by
    intro h _
    have hprod_le : ∏ i : Fin n, |E i (if h i then 1 else 0)| ≤ 1 :=
      prod_abs_le_one (fun i => E i (if h i then 1 else 0)) (fun i => hE i _)
    have hprod_nn : 0 ≤ ∏ i : Fin n, |E i (if h i then 1 else 0)| :=
      Finset.prod_nonneg fun i _ => abs_nonneg _
    have hle : (1 / (2 : ℝ) ^ n) * ∏ i : Fin n, |E i (if h i then 1 else 0)| ≤ (1 / 2 : ℝ) ^ n := by
      rw [one_div, one_div, inv_pow]
      nlinarith [inv_nonneg.mpr (pow_nonneg (show (0 : ℝ) ≤ 2 by norm_num) n)]
    calc
      ((1 / (2 : ℝ) ^ n) * ∏ i : Fin n, |E i (if h i then 1 else 0)|) ^ ((1 : ℝ) / n)
          ≤ ((1 / 2 : ℝ) ^ n) ^ ((1 : ℝ) / n) :=
            Real.rpow_le_rpow (mul_nonneg (by positivity) hprod_nn) hle (by positivity)
      _ = 1 / 2 := by
            rw [← Real.rpow_natCast (1 / 2 : ℝ) n, ← Real.rpow_mul (by norm_num),
              mul_one_div_cancel hn_pos.ne', Real.rpow_one]
  have hsum : ∑ h ∈ evenParityTuples n,
      ((1 / (2 : ℝ) ^ n) * ∏ i : Fin n, |E i (if h i then 1 else 0)|) ^ ((1 : ℝ) / n) ≤
      (evenParityTuples n).card * (1 / 2 : ℝ) := by
    calc
      _ ≤ ∑ _h ∈ evenParityTuples n, (1 / 2 : ℝ) := Finset.sum_le_sum hterm
      _ = (evenParityTuples n).card * (1 / 2 : ℝ) := by simp
  have hcard : (evenParityTuples n).card = 2 ^ (n - 1) := card_evenParityTuples (by omega)
  rw [hcard] at hsum
  have hpow : ((2 ^ (n - 1) : ℕ) : ℝ) * (1 / 2) = (2 : ℝ) ^ (n - 2) := by
    push_cast
    have heq : n - 1 = (n - 2) + 1 := by omega
    rw [heq, pow_succ]
    ring
  rw [hpow] at hsum
  have hden_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 2) := by positivity
  calc
    (1 / (2 : ℝ) ^ (n - 2)) * _ ≤ (1 / (2 : ℝ) ^ (n - 2)) * (2 : ℝ) ^ (n - 2) :=
      mul_le_mul_of_nonneg_left hsum (by positivity)
    _ = 1 := by field_simp [hden_pos.ne']

/-! ### Section 5: General Quantum Star Network Born Rule, Theorem 6, Theorem 7, and Theorem 3 Part 2 -/

section QuantumStarNetwork

variable {n : ℕ}
variable {dC dE : Fin n → Type*}
variable [∀ k, Fintype (dC k)] [∀ k, DecidableEq (dC k)]
variable [∀ k, Fintype (dE k)] [∀ k, DecidableEq (dE k)]

/-- Raw complex Born-rule amplitude in an `n`-source quantum star network with independent
bipartite states `ρ k : MState (dC k × dE k)`, central operator `M_c` on `∀ k, dC k`, and
edge operators `M_e k` on `dE k`:
`Tr[(M_c ⊗ ⨂_k M_e k) (⨂_k ρ k)]`. -/
def starBornAmplitude (ρ : ∀ k : Fin n, MState (dC k × dE k))
    (M_c : Matrix (∀ k, dC k) (∀ k, dC k) ℂ)
    (M_e : ∀ k : Fin n, Matrix (dE k) (dE k) ℂ) : ℂ :=
  ∑ c : (∀ k, dC k), ∑ c' : (∀ k, dC k), ∑ e : (∀ k, dE k), ∑ e' : (∀ k, dE k),
    M_c c' c * (∏ k : Fin n, M_e k (e' k) (e k)) * (∏ k : Fin n, (ρ k).m (c k, e k) (c' k, e' k))

/-- Real Born-rule probability in an `n`-source quantum star network. -/
def starBornProb (ρ : ∀ k : Fin n, MState (dC k × dE k))
    (M_c : Matrix (∀ k, dC k) (∀ k, dC k) ℂ)
    (M_e : ∀ k : Fin n, Matrix (dE k) (dE k) ℂ) : ℝ :=
  (starBornAmplitude ρ M_c M_e).re

/-- Marginal edge probability `Tr[(I_{dC k} ⊗ E) · ρ_k]` for source `k` and edge operator `E`. -/
def edgeMarginalProb {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : MState (α × β)) (E : HermitianMat β ℂ) : ℝ :=
  (∑ c : α, ∑ e : β, ∑ e' : β, E.mat e' e * ρ.m (c, e) (c, e')).re

lemma starBornAmplitude_nonneg_re (ρ : ∀ k : Fin n, MState (dC k × dE k))
    (M_c : HermitianMat (∀ k, dC k) ℂ) (hMc : 0 ≤ M_c)
    (M_e : ∀ k : Fin n, HermitianMat (dE k) ℂ) (hMe : ∀ k, 0 ≤ M_e k) :
    0 ≤ starBornProb ρ M_c.mat (fun k => (M_e k).mat) := by
  -- Express as `Tr(Xᴴ * X) = ∑ x y, normSq (X x y) ≥ 0` using square roots of `M_c`, `M_e k`, `ρ k`.
  let ι := (∀ k : Fin n, dC k) × (∀ k : Fin n, dE k)
  let Es : Matrix ι ι ℂ := fun p q =>
    M_c.sqrt.mat p.1 q.1 * ∏ k : Fin n, (M_e k).sqrt.mat (p.2 k) (q.2 k)
  let Ss : Matrix ι ι ℂ := fun p q =>
    ∏ k : Fin n, (ρ k).M.sqrt.mat (p.1 k, p.2 k) (q.1 k, q.2 k)
  have hEs_sq : ∀ p q, (Es * Es) p q = M_c.mat p.1 q.1 * ∏ k : Fin n, (M_e k).mat (p.2 k) (q.2 k) := by
    intro ⟨c, e⟩ ⟨c', e'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [Es]
    have h1 : (∑ x : (∀ k, dC k), ∑ y : (∀ k, dE k),
        M_c.sqrt.mat c x * (∏ k, (M_e k).sqrt.mat (e k) (y k)) *
          (M_c.sqrt.mat x c' * (∏ k, (M_e k).sqrt.mat (y k) (e' k)))) =
        (∑ x : (∀ k, dC k), M_c.sqrt.mat c x * M_c.sqrt.mat x c') *
        (∑ y : (∀ k, dE k), ∏ k, (M_e k).sqrt.mat (e k) (y k) * (M_e k).sqrt.mat (y k) (e' k)) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => ?_
      have hpm : (∏ k, (M_e k).sqrt.mat (e k) (y k)) * (∏ k, (M_e k).sqrt.mat (y k) (e' k)) =
          ∏ k, (M_e k).sqrt.mat (e k) (y k) * (M_e k).sqrt.mat (y k) (e' k) :=
        (Finset.prod_mul_distrib).symm
      calc
        M_c.sqrt.mat c x * (∏ k, (M_e k).sqrt.mat (e k) (y k)) *
            (M_c.sqrt.mat x c' * (∏ k, (M_e k).sqrt.mat (y k) (e' k)))
            = M_c.sqrt.mat c x * M_c.sqrt.mat x c' *
                ((∏ k, (M_e k).sqrt.mat (e k) (y k)) * (∏ k, (M_e k).sqrt.mat (y k) (e' k))) := by ring
        _ = M_c.sqrt.mat c x * M_c.sqrt.mat x c' *
              ∏ k, (M_e k).sqrt.mat (e k) (y k) * (M_e k).sqrt.mat (y k) (e' k) := by rw [hpm]
    rw [h1]
    have hMc_sq : ∑ x : (∀ k, dC k), M_c.sqrt.mat c x * M_c.sqrt.mat x c' = M_c.mat c c' := by
      have := congrFun (congrFun (HermitianMat.sqrt_sq hMc) c) c'
      simpa [Matrix.mul_apply] using this
    have hMe_sq : (∑ y : (∀ k, dE k), ∏ k, (M_e k).sqrt.mat (e k) (y k) * (M_e k).sqrt.mat (y k) (e' k)) =
        ∏ k, (M_e k).mat (e k) (e' k) := by
      rw [← Fintype.prod_sum (fun k y => (M_e k).sqrt.mat (e k) y * (M_e k).sqrt.mat y (e' k))]
      refine Finset.prod_congr rfl fun k _ => ?_
      have := congrFun (congrFun (HermitianMat.sqrt_sq (hMe k)) (e k)) (e' k)
      simpa [Matrix.mul_apply] using this
    rw [hMc_sq, hMe_sq]
  have hSs_sq : ∀ p q, (Ss * Ss) p q = ∏ k : Fin n, (ρ k).m (p.1 k, p.2 k) (q.1 k, q.2 k) := by
    intro ⟨c, e⟩ ⟨c', e'⟩
    rw [Matrix.mul_apply]
    dsimp only [Ss]
    let pairEquiv : ((∀ k : Fin n, dC k) × (∀ k : Fin n, dE k)) ≃ (∀ k : Fin n, dC k × dE k) :=
      { toFun := fun p k => (p.1 k, p.2 k)
        invFun := fun f => (fun k => (f k).1, fun k => (f k).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [Fintype.sum_equiv pairEquiv _ (fun f => ∏ k, (ρ k).M.sqrt.mat (c k, e k) (f k) *
        (ρ k).M.sqrt.mat (f k) (c' k, e' k)) (fun p => by
          dsimp only [pairEquiv]
          exact (Finset.prod_mul_distrib).symm)]
    rw [← Fintype.prod_sum (fun k x => (ρ k).M.sqrt.mat (c k, e k) x * (ρ k).M.sqrt.mat x (c' k, e' k))]
    refine Finset.prod_congr rfl fun k _ => ?_
    have := congrFun (congrFun (HermitianMat.sqrt_sq (ρ k).nonneg) (c k, e k)) (c' k, e' k)
    change ∑ x : dC k × dE k, (ρ k).M.sqrt.mat (c k, e k) x * (ρ k).M.sqrt.mat x (c' k, e' k) =
      (ρ k).M.mat (c k, e k) (c' k, e' k)
    simpa [Matrix.mul_apply] using this
  have hEs_H : Esᴴ = Es := by
    ext ⟨c, e⟩ ⟨c', e'⟩
    rw [Matrix.conjTranspose_apply]
    dsimp only [Es]
    rw [star_mul', star_prod]
    have hc : star (M_c.sqrt.mat c' c) = M_c.sqrt.mat c c' := by
      have := congrFun (congrFun M_c.sqrt.H.eq c) c'
      simpa [Matrix.conjTranspose_apply] using this
    have he : ∀ k, star ((M_e k).sqrt.mat (e' k) (e k)) = (M_e k).sqrt.mat (e k) (e' k) := fun k => by
      have := congrFun (congrFun (M_e k).sqrt.H.eq (e k)) (e' k)
      simpa [Matrix.conjTranspose_apply] using this
    rw [hc, Finset.prod_congr rfl (fun k _ => he k), mul_comm]
  have hSs_H : Ssᴴ = Ss := by
    ext ⟨c, e⟩ ⟨c', e'⟩
    rw [Matrix.conjTranspose_apply]
    dsimp only [Ss]
    rw [star_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    have := congrFun (congrFun (ρ k).M.sqrt.H.eq (c k, e k)) (c' k, e' k)
    simpa [Matrix.conjTranspose_apply] using this
  have hamp : starBornAmplitude ρ M_c.mat (fun k => (M_e k).mat) =
      ((Es * Ss)ᴴ * (Es * Ss)).trace := by
    have htr1 : ((Es * Ss)ᴴ * (Es * Ss)).trace = ((Ss * Ss) * (Es * Es)).trace := by
      calc
        ((Es * Ss)ᴴ * (Es * Ss)).trace = (Ss * (Es * Es) * Ss).trace := by
          rw [Matrix.conjTranspose_mul, hEs_H, hSs_H]; simp only [Matrix.mul_assoc]
        _ = (Ss * (Ss * (Es * Es))).trace := Matrix.trace_mul_comm (Ss * (Es * Es)) Ss
        _ = ((Ss * Ss) * (Es * Es)).trace := by rw [Matrix.mul_assoc]
    rw [htr1]
    set A : Matrix ι ι ℂ := Ss * Ss
    set B : Matrix ι ι ℂ := Es * Es
    rw [Matrix.trace, Fintype.sum_prod_type]
    rw [starBornAmplitude]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c' _ => Finset.sum_congr rfl fun e' _ => ?_
    rw [show A (c, e) (c', e') = ∏ k : Fin n, (ρ k).m (c k, e k) (c' k, e' k) from hSs_sq (c, e) (c', e'),
      show B (c', e') (c, e) = M_c.mat c' c * ∏ k : Fin n, (M_e k).mat (e' k) (e k) from hEs_sq (c', e') (c, e),
      mul_comm]
  rw [starBornProb, hamp]
  have htr_norm : ((Es * Ss)ᴴ * (Es * Ss)).trace =
      ((∑ p : ι, ∑ q : ι, Complex.normSq ((Es * Ss) q p) : ℝ) : ℂ) := by
    set X : Matrix ι ι ℂ := Es * Ss
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj]
  rw [htr_norm, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma edgeMarginalAmp_eq_ofReal {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : MState (α × β)) (E : HermitianMat β ℂ) :
    (∑ c : α, ∑ e : β, ∑ e' : β, E.mat e' e * ρ.m (c, e) (c, e')) =
      (edgeMarginalProb ρ E : ℂ) := by
  set z : ℂ := ∑ c : α, ∑ e : β, ∑ e' : β, E.mat e' e * ρ.m (c, e) (c, e')
  have hconj : star z = z := by
    simp only [z, star_sum, star_mul']
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    have hE : star (E.mat e e') = E.mat e' e := by
      have := congrFun (congrFun E.H.eq e') e
      simpa [Matrix.conjTranspose_apply] using this
    have hρ : star (ρ.m (c, e') (c, e)) = ρ.m (c, e) (c, e') := by
      have h := congrFun (congrFun ρ.M.H.eq (c, e)) (c, e')
      rw [Matrix.conjTranspose_apply] at h
      exact h
    rw [hE, hρ, mul_comm]
  have him : z.im = 0 := Complex.conj_eq_iff_im.mp hconj
  exact Complex.ext rfl (by simp [him])

lemma edgeMarginalProb_nonneg {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (ρ : MState (α × β)) (E : HermitianMat β ℂ) (hE : 0 ≤ E) :
    0 ≤ edgeMarginalProb ρ E := by
  -- Express as `Tr((I ⊗ E_s) * R)ᴴ * ((I ⊗ E_s) * R)` on `α × β`.
  let Es : Matrix (α × β) (α × β) ℂ := fun p q => if p.1 = q.1 then E.sqrt.mat p.2 q.2 else 0
  let Rs : Matrix (α × β) (α × β) ℂ := ρ.M.sqrt.mat
  have hEs_H : Esᴴ = Es := by
    ext ⟨c, e⟩ ⟨c', e'⟩
    rw [Matrix.conjTranspose_apply]
    dsimp only [Es]
    by_cases h : c = c'
    · subst h
      simp only [↓reduceIte]
      have h1 := congrFun (congrFun E.sqrt.H.eq e) e'
      rw [Matrix.conjTranspose_apply] at h1
      exact h1
    · have h' : c' ≠ c := fun hc => h hc.symm
      simp [h, h']
  have hEs_sq : ∀ p q, (Es * Es) p q = if p.1 = q.1 then E.mat p.2 q.2 else 0 := by
    intro ⟨c, e⟩ ⟨c', e'⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    dsimp only [Es]
    by_cases h : c = c'
    · subst h
      simp only [↓reduceIte]
      rw [Finset.sum_eq_single c]
      · simp only [↓reduceIte]
        have := congrFun (congrFun (HermitianMat.sqrt_sq hE) e) e'
        simpa [Matrix.mul_apply] using this
      · intro b _ hb; simp [Ne.symm hb]
      · intro hc; exact absurd (Finset.mem_univ c) hc
    · simp only [h, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases h1 : c = b
      · subst h1; simp [h]
      · simp [h1]
  have hRs_H : Rsᴴ = Rs := ρ.M.sqrt.H.eq
  have hamp : (∑ c : α, ∑ e : β, ∑ e' : β, E.mat e' e * ρ.m (c, e) (c, e')) =
      ((Es * Rs)ᴴ * (Es * Rs)).trace := by
    have htr : ((Es * Rs)ᴴ * (Es * Rs)).trace = ((Rs * Rs) * (Es * Es)).trace := by
      calc
        ((Es * Rs)ᴴ * (Es * Rs)).trace = (Rs * (Es * Es) * Rs).trace := by
          rw [Matrix.conjTranspose_mul, hEs_H, hRs_H]; simp only [Matrix.mul_assoc]
        _ = (Rs * (Rs * (Es * Es))).trace := Matrix.trace_mul_comm (Rs * (Es * Es)) Rs
        _ = ((Rs * Rs) * (Es * Es)).trace := by rw [Matrix.mul_assoc]
    rw [htr]
    set A : Matrix (α × β) (α × β) ℂ := Rs * Rs
    set B : Matrix (α × β) (α × β) ℂ := Es * Es
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single c]
    · refine Finset.sum_congr rfl fun e' _ => ?_
      have hB : B (c, e') (c, e) = E.mat e' e := by
        simpa using hEs_sq (c, e') (c, e)
      have hA : A (c, e) (c, e') = ρ.m (c, e) (c, e') :=
        congrFun (congrFun (HermitianMat.sqrt_sq ρ.nonneg) (c, e)) (c, e')
      rw [hA, hB, mul_comm]
    · intro c' _ hc'
      refine Finset.sum_eq_zero fun e' _ => ?_
      have hB : B (c', e') (c, e) = 0 := by
        have := hEs_sq (c', e') (c, e)
        simpa [hc'] using this
      rw [hB, mul_zero]
    · intro hc; exact absurd (Finset.mem_univ c) hc
  rw [edgeMarginalProb, hamp]
  have htr_norm : ((Es * Rs)ᴴ * (Es * Rs)).trace =
      ((∑ p : α × β, ∑ q : α × β, Complex.normSq ((Es * Rs) q p) : ℝ) : ℂ) := by
    set X : Matrix (α × β) (α × β) ℂ := Es * Rs
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => ?_
    rw [RCLike.star_def, mul_comm, Complex.mul_conj]
  rw [htr_norm, Complex.ofReal_re]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma edgeMarginalProb_sum_one {α β A : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] [Fintype A]
    (ρ : MState (α × β)) (M : POVM β A) :
    ∑ a : A, edgeMarginalProb ρ (M.effect a) = 1 := by
  have hsum : (∑ a : A, edgeMarginalProb ρ (M.effect a)) =
      (∑ c : α, ∑ e : β, ∑ e' : β, (∑ a : A, (M.effect a).mat) e' e * ρ.m (c, e) (c, e')).re := by
    simp only [edgeMarginalProb, ← Complex.re_sum]
    congr 1
    calc
      ∑ a : A, ∑ c : α, ∑ e : β, ∑ e' : β, (M.effect a).mat e' e * ρ.m (c, e) (c, e')
          = ∑ c : α, ∑ a : A, ∑ e : β, ∑ e' : β, (M.effect a).mat e' e * ρ.m (c, e) (c, e') :=
            Finset.sum_comm
      _ = ∑ c : α, ∑ e : β, ∑ a : A, ∑ e' : β, (M.effect a).mat e' e * ρ.m (c, e) (c, e') :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : α, ∑ e : β, ∑ e' : β, ∑ a : A, (M.effect a).mat e' e * ρ.m (c, e) (c, e') :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ c : α, ∑ e : β, ∑ e' : β, (∑ a : A, (M.effect a).mat) e' e * ρ.m (c, e) (c, e') := by
            refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ =>
              Finset.sum_congr rfl fun e' _ => ?_
            rw [← Finset.sum_mul, Matrix.sum_apply]
  have hM1 : ∑ a : A, (M.effect a).mat = (1 : Matrix β β ℂ) := by
    rw [← hermitianMat_sum_mat, M.sum_eq_one, HermitianMat.mat_one]
  rw [hsum, hM1]
  have htr : (∑ c : α, ∑ e : β, ∑ e' : β, (1 : Matrix β β ℂ) e' e * ρ.m (c, e) (c, e')) =
      ρ.m.trace := by
    rw [Matrix.trace, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun e _ => ?_
    rw [Finset.sum_eq_single e]
    · simp [Matrix.diag]
    · intro e' _ he'; simp [he']
    · intro he; exact absurd (Finset.mem_univ e) he
  rw [htr, MState.tr']
  simp

/-- Summing `starBornProb` over all outcomes of the central POVM factorizes into the product
of independent edge marginals `∏ k, Tr[(I ⊗ M_e k) ρ_k]`. -/
lemma starBornProb_sum_central {aC : Type*} [Fintype aC]
    (ρ : ∀ k : Fin n, MState (dC k × dE k))
    (M_c : POVM (∀ k, dC k) aC)
    (M_e : ∀ k : Fin n, HermitianMat (dE k) ℂ) :
    ∑ a : aC, starBornProb ρ (M_c.effect a).mat (fun k => (M_e k).mat) =
      ∏ k : Fin n, edgeMarginalProb (ρ k) (M_e k) := by
  have hsum : (∑ a : aC, starBornAmplitude ρ (M_c.effect a).mat (fun k => (M_e k).mat)) =
      ∏ k : Fin n, (edgeMarginalProb (ρ k) (M_e k) : ℂ) := by
    have hMc1 : ∑ a : aC, (M_c.effect a).mat = (1 : Matrix (∀ k, dC k) (∀ k, dC k) ℂ) := by
      rw [← hermitianMat_sum_mat, M_c.sum_eq_one, HermitianMat.mat_one]
    calc
      ∑ a : aC, starBornAmplitude ρ (M_c.effect a).mat (fun k => (M_e k).mat)
          = ∑ c : (∀ k, dC k), ∑ c' : (∀ k, dC k), ∑ e : (∀ k, dE k), ∑ e' : (∀ k, dE k),
              (∑ a : aC, (M_c.effect a).mat) c' c *
                (∏ k, (M_e k).mat (e' k) (e k)) *
                (∏ k, (ρ k).m (c k, e k) (c' k, e' k)) := by
            simp only [starBornAmplitude]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun c' _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun e' _ => ?_
            rw [← Finset.sum_mul, ← Finset.sum_mul, Matrix.sum_apply]
      _ = ∑ c : (∀ k, dC k), ∑ e : (∀ k, dE k), ∑ e' : (∀ k, dE k),
            (∏ k, (M_e k).mat (e' k) (e k)) * (∏ k, (ρ k).m (c k, e k) (c k, e' k)) := by
            rw [hMc1]
            refine Finset.sum_congr rfl fun c _ => ?_
            rw [Finset.sum_eq_single c]
            · simp
            · intro c' _ hc'; simp [hc']
            · intro hc; exact absurd (Finset.mem_univ c) hc
      _ = ∏ k : Fin n, (∑ c_k : dC k, ∑ e_k : dE k, ∑ e'_k : dE k,
            (M_e k).mat e'_k e_k * (ρ k).m (c_k, e_k) (c_k, e'_k)) := by
            let tripleEquiv :
                (((∀ k : Fin n, dC k) × (∀ k : Fin n, dE k)) × (∀ k : Fin n, dE k)) ≃
                (∀ k : Fin n, (dC k × dE k) × dE k) :=
              { toFun := fun p k => ((p.1.1 k, p.1.2 k), p.2 k)
                invFun := fun f => ((fun k => (f k).1.1, fun k => (f k).1.2), fun k => (f k).2)
                left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
                right_inv := fun _ => rfl }
            have hL : (∑ c : (∀ k, dC k), ∑ e : (∀ k, dE k), ∑ e' : (∀ k, dE k),
                (∏ k, (M_e k).mat (e' k) (e k)) * (∏ k, (ρ k).m (c k, e k) (c k, e' k))) =
                ∑ f : (∀ k : Fin n, (dC k × dE k) × dE k),
                  ∏ k, (M_e k).mat (f k).2 (f k).1.2 * (ρ k).m ((f k).1.1, (f k).1.2) ((f k).1.1, (f k).2) := by
              rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type']
              refine Fintype.sum_equiv tripleEquiv _ _ fun p => ?_
              dsimp only [tripleEquiv]
              exact (Finset.prod_mul_distrib).symm
            rw [hL]
            symm
            have hR : (∏ k : Fin n, (∑ c_k : dC k, ∑ e_k : dE k, ∑ e'_k : dE k,
                (M_e k).mat e'_k e_k * (ρ k).m (c_k, e_k) (c_k, e'_k))) =
                ∏ k : Fin n, ∑ t : (dC k × dE k) × dE k,
                  (M_e k).mat t.2 t.1.2 * (ρ k).m (t.1.1, t.1.2) (t.1.1, t.2) := by
              refine Finset.prod_congr rfl fun k _ => ?_
              rw [Fintype.sum_prod_type (f := fun t : (dC k × dE k) × dE k =>
                (M_e k).mat t.2 t.1.2 * (ρ k).m (t.1.1, t.1.2) (t.1.1, t.2))]
              rw [Fintype.sum_prod_type (f := fun p : dC k × dE k =>
                ∑ e'_k : dE k, (M_e k).mat e'_k p.2 * (ρ k).m (p.1, p.2) (p.1, e'_k))]
            rw [hR, Fintype.prod_sum]
      _ = ∏ k : Fin n, (edgeMarginalProb (ρ k) (M_e k) : ℂ) := by
            refine Finset.prod_congr rfl fun k _ => edgeMarginalAmp_eq_ofReal (ρ k) (M_e k)
  rw [← Complex.ofReal_prod] at hsum
  have hre := congrArg Complex.re hsum
  rw [Complex.re_sum, Complex.ofReal_re] at hre
  exact hre

/-- Star `n`-local hidden-variable model (Section IV, Eq. 7):
`P(aC, a | x) = ∑ λ, (∏ k, μ_k(λ_k)) P_c(aC | λ) (∏ k, P_e_k(a_k | x_k, λ_k))`. -/
def IsStarNLocalHV {aC : Type*} {X A : Fin n → Type*}
    [Fintype aC] [∀ k, Fintype (A k)]
    (P : aC → (∀ k : Fin n, X k) → (∀ k : Fin n, A k) → ℝ) : Prop :=
  ∃ (Λ : Fin n → Type) (_ : ∀ k, Fintype (Λ k))
    (μ : ∀ k : Fin n, Λ k → ℝ)
    (P_c : aC → (∀ k : Fin n, Λ k) → ℝ)
    (P_e : ∀ k : Fin n, X k → A k → Λ k → ℝ),
    (∀ k l, 0 ≤ μ k l) ∧
    (∀ k, ∑ l : Λ k, μ k l = 1) ∧
    (∀ a lam, 0 ≤ P_c a lam) ∧
    (∀ lam, ∑ a : aC, P_c a lam = 1) ∧
    (∀ k x a l, 0 ≤ P_e k x a l) ∧
    (∀ k x l, ∑ a : A k, P_e k x a l = 1) ∧
    (∀ a x y, P a x y =
      ∑ lam : (∀ k : Fin n, Λ k),
        (∏ k : Fin n, μ k (lam k)) * P_c a lam * (∏ k : Fin n, P_e k (x k) (y k) (lam k)))

/-- **Theorem 6 (Section IV, Eq. 7)**:
In any standard `n`-local star network with arbitrary independent finite-dimensional quantum
states `ρ k : MState (dC k × dE k)` and arbitrary central POVM `M_c`, if ALL `n` edge parties
perform compatible (jointly measurable) POVMs, the resulting Born-rule correlations admit
a star `n`-local hidden-variable model. -/
theorem theorem6_star_all_compatible_hv {aC : Type*} {X A : Fin n → Type*}
    [Fintype aC] [DecidableEq aC] [Nonempty aC]
    [∀ k, Fintype (A k)]
    (ρ : ∀ k : Fin n, MState (dC k × dE k))
    (M_c : POVM (∀ k, dC k) aC)
    (M_e : ∀ k : Fin n, X k → POVM (dE k) (A k))
    (hcomp : ∀ k : Fin n, JointlyMeasurable (M_e k)) :
    IsStarNLocalHV (fun a x y =>
      starBornProb ρ (M_c.effect a).mat (fun k => ((M_e k (x k)).effect (y k)).mat)) := by
  let W : ∀ k : Fin n, JointMeasurabilityWitness (M_e k) := fun k => Classical.choice (hcomp k)
  let Λ : Fin n → Type := fun k => (W k).Λ
  let μ : ∀ k : Fin n, Λ k → ℝ := fun k l => edgeMarginalProb (ρ k) ((W k).parent.effect l)
  let U : aC → (∀ k : Fin n, Λ k) → ℝ := fun a lam =>
    starBornProb ρ (M_c.effect a).mat (fun k => ((W k).parent.effect (lam k)).mat)
  have hμ_nn : ∀ k l, 0 ≤ μ k l := fun k l =>
    edgeMarginalProb_nonneg (ρ k) ((W k).parent.effect l) ((W k).parent.nonneg l)
  have hμ_sum : ∀ k, ∑ l : Λ k, μ k l = 1 := fun k =>
    edgeMarginalProb_sum_one (ρ k) (W k).parent
  have hU_nn : ∀ a lam, 0 ≤ U a lam := fun a lam =>
    starBornAmplitude_nonneg_re ρ (M_c.effect a) (M_c.nonneg a)
      (fun k => (W k).parent.effect (lam k)) (fun k => (W k).parent.nonneg (lam k))
  have hU_sum : ∀ lam, ∑ a : aC, U a lam = ∏ k : Fin n, μ k (lam k) := fun lam =>
    starBornProb_sum_central ρ M_c (fun k => (W k).parent.effect (lam k))
  let a₀ : aC := Classical.arbitrary aC
  let P_c : aC → (∀ k : Fin n, Λ k) → ℝ := fun a lam =>
    if ∏ k : Fin n, μ k (lam k) = 0 then (if a = a₀ then 1 else 0)
    else U a lam / (∏ k : Fin n, μ k (lam k))
  have hPc_nn : ∀ a lam, 0 ≤ P_c a lam := by
    intro a lam
    simp only [P_c]
    split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg (hU_nn a lam) (Finset.prod_nonneg fun k _ => hμ_nn k (lam k))
  have hPc_sum : ∀ lam, ∑ a : aC, P_c a lam = 1 := by
    intro lam
    by_cases h0 : ∏ k : Fin n, μ k (lam k) = 0
    · simp [P_c, h0]
    · simp only [P_c, h0, ↓reduceIte, ← Finset.sum_div, hU_sum]
      exact div_self h0
  have hmul_Pc : ∀ a lam, (∏ k : Fin n, μ k (lam k)) * P_c a lam = U a lam := by
    intro a lam
    by_cases h0 : ∏ k : Fin n, μ k (lam k) = 0
    · simp only [P_c, h0, zero_mul]
      have hsum0 : ∑ a' : aC, U a' lam = 0 := by rw [hU_sum, h0]
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun a' _ => hU_nn a' lam).mp hsum0 a (Finset.mem_univ a)).symm
    · simp only [P_c, h0, ↓reduceIte]
      exact mul_div_cancel₀ _ h0
  refine ⟨Λ, inferInstance, μ, P_c, fun k => (W k).post, hμ_nn, hμ_sum, hPc_nn, hPc_sum,
    fun k => (W k).post_nonneg, fun k => (W k).post_sum_one, ?_⟩
  intro a x y
  -- Expand each `((M_e k (x k)).effect (y k)).mat` via `(W k).reproduce` and apply `Fintype.prod_sum`.
  have hamp_eq : starBornAmplitude ρ (M_c.effect a).mat (fun k => ((M_e k (x k)).effect (y k)).mat) =
      ∑ lam : (∀ k : Fin n, Λ k),
        ((∏ k : Fin n, (W k).post (x k) (y k) (lam k) : ℝ) : ℂ) *
          starBornAmplitude ρ (M_c.effect a).mat (fun k => ((W k).parent.effect (lam k)).mat) := by
    have hprod_exp : ∀ e e' : (∀ k : Fin n, dE k),
        (∏ k : Fin n, ((M_e k (x k)).effect (y k)).mat (e' k) (e k)) =
        ∑ lam : (∀ k : Fin n, Λ k),
          ((∏ k : Fin n, (W k).post (x k) (y k) (lam k) : ℝ) : ℂ) *
            ∏ k : Fin n, ((W k).parent.effect (lam k)).mat (e' k) (e k) := by
      intro e e'
      have hterm : ∀ k : Fin n,
          ((M_e k (x k)).effect (y k)).mat (e' k) (e k) =
          ∑ l : Λ k, ((W k).post (x k) (y k) l : ℂ) * ((W k).parent.effect l).mat (e' k) (e k) := by
        intro k
        have hrep := congrArg HermitianMat.mat ((W k).reproduce (x k) (y k))
        rw [hermitianMat_sum_mat] at hrep
        have hent := congrFun (congrFun hrep (e' k)) (e k)
        simpa [HermitianMat.mat_smul, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul] using hent
      rw [Finset.prod_congr rfl (fun k _ => hterm k), Fintype.prod_sum]
      refine Finset.sum_congr rfl fun lam _ => ?_
      rw [Finset.prod_mul_distrib, Complex.ofReal_prod]
    simp only [starBornAmplitude, Finset.mul_sum]
    have hswap : ∀ f : (∀ k, dC k) → (∀ k, dC k) → (∀ k, dE k) → (∀ k, dE k) → (∀ k, Λ k) → ℂ,
        (∑ c, ∑ c', ∑ e, ∑ e', ∑ lam, f c c' e e' lam) =
        ∑ lam, ∑ c, ∑ c', ∑ e, ∑ e', f c c' e e' lam := by
      intro f
      calc
        ∑ c, ∑ c', ∑ e, ∑ e', ∑ lam, f c c' e e' lam
            = ∑ c, ∑ c', ∑ e, ∑ lam, ∑ e', f c c' e e' lam :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c, ∑ c', ∑ lam, ∑ e, ∑ e', f c c' e e' lam :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c, ∑ lam, ∑ c', ∑ e, ∑ e', f c c' e e' lam :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ lam, ∑ c, ∑ c', ∑ e, ∑ e', f c c' e e' lam := Finset.sum_comm
    rw [← hswap]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    rw [hprod_exp e e', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun lam _ => by ring
  dsimp only
  rw [starBornProb, hamp_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun lam _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show (starBornAmplitude ρ (M_c.effect a).mat (fun k => ((W k).parent.effect (lam k)).mat)).re = U a lam from rfl,
    ← hmul_Pc a lam]
  ring

/-- **Theorem 3, Part 2 (`n = 2`, Appendix D Eqs. 27–32)**:
In a linear bilocal network (two independent bipartite sources `ρ₀, ρ₁`, one central party `A₂`
performing a single POVM `M_c`, and two extreme parties `A₁, A₃` performing compatible POVMs),
the quantum correlations admit a bilocal hidden-variable model with independent hidden variables
`P(λ, ν) = P(λ) P(ν)`. -/
theorem theorem3_bilocal_all_compatible_hv {aC : Type*} {X A : Fin 2 → Type*}
    {dC₂ dE₂ : Fin 2 → Type*}
    [Fintype aC] [DecidableEq aC] [Nonempty aC]
    [∀ k, Fintype (dC₂ k)] [∀ k, DecidableEq (dC₂ k)]
    [∀ k, Fintype (dE₂ k)] [∀ k, DecidableEq (dE₂ k)]
    [∀ k, Fintype (A k)]
    (ρ : ∀ k : Fin 2, MState (dC₂ k × dE₂ k))
    (M_c : POVM (∀ k, dC₂ k) aC)
    (M_e : ∀ k : Fin 2, X k → POVM (dE₂ k) (A k))
    (hcomp₀ : JointlyMeasurable (M_e 0))
    (hcomp₁ : JointlyMeasurable (M_e 1)) :
    IsStarNLocalHV (fun a x y =>
      starBornProb ρ (M_c.effect a).mat (fun k => ((M_e k (x k)).effect (y k)).mat)) :=
  theorem6_star_all_compatible_hv ρ M_c M_e (fun k => by fin_cases k; exact hcomp₀; exact hcomp₁)

/-- Local-source decomposition (Appendix H, Eq. 60):
source `j` is replaced by a local hidden variable `λ` with distribution `σ(λ)`, while all
remaining `n - 1` sources may be arbitrarily nonlocal. Any correlation admitting such a
decomposition fails to be full network nonlocal. -/
def HasLocalSourceDecomp {aC : Type*} {X A : Fin n → Type*}
    [Fintype aC] [∀ k, Fintype (A k)]
    (j : Fin n)
    (P : aC → (∀ k : Fin n, X k) → (∀ k : Fin n, A k) → ℝ) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ)
    (σ : Λ → ℝ)
    (p_j : X j → A j → Λ → ℝ)
    (Q : aC → (∀ k : {k : Fin n // k ≠ j}, X k.1) →
      (∀ k : {k : Fin n // k ≠ j}, A k.1) → Λ → ℝ),
    (∀ l, 0 ≤ σ l) ∧
    (∑ l : Λ, σ l = 1) ∧
    (∀ x a l, 0 ≤ p_j x a l) ∧
    (∀ x l, ∑ a : A j, p_j x a l = 1) ∧
    (∀ aC' x' a' l, 0 ≤ Q aC' x' a' l) ∧
    (∀ x' l, ∑ aC' : aC, ∑ a' : (∀ k : {k : Fin n // k ≠ j}, A k.1), Q aC' x' a' l = 1) ∧
    (∀ aC' x a, P aC' x a =
      ∑ l : Λ, σ l * p_j (x j) (a j) l *
        Q aC' (fun k => x k.1) (fun k => a k.1) l)

/-- **Theorem 7 (Appendix H, Eqs. 60–64)**:
In any `n`-local star network with arbitrary independent quantum sources `ρ k`, if EVEN A SINGLE
edge party `j : Fin n` performs compatible measurements, the resulting Born-rule correlations
admit the local-source decomposition Eq. (60) (with source `j` replaced by a local hidden variable),
and therefore CANNOT be full network nonlocal. -/
theorem theorem7_single_compatible_not_full_network_nonlocal {aC : Type*} {X A : Fin n → Type*}
    [Fintype aC] [DecidableEq aC] [Nonempty aC]
    [∀ k, Fintype (A k)] [∀ k, DecidableEq (A k)] [∀ k, Nonempty (A k)]
    (ρ : ∀ k : Fin n, MState (dC k × dE k))
    (M_c : POVM (∀ k, dC k) aC)
    (M_e : ∀ k : Fin n, X k → POVM (dE k) (A k))
    (j : Fin n) (hcomp_j : JointlyMeasurable (M_e j)) :
    HasLocalSourceDecomp j (fun a x y =>
      starBornProb ρ (M_c.effect a).mat (fun k => ((M_e k (x k)).effect (y k)).mat)) := by
  obtain ⟨W⟩ := hcomp_j
  let σ : W.Λ → ℝ := fun l => edgeMarginalProb (ρ j) (W.parent.effect l)
  have hσ_nn : ∀ l, 0 ≤ σ l := fun l =>
    edgeMarginalProb_nonneg (ρ j) (W.parent.effect l) (W.parent.nonneg l)
  have hσ_sum : ∑ l : W.Λ, σ l = 1 := edgeMarginalProb_sum_one (ρ j) W.parent
  -- Helper: edge operator family with party `j` replaced by parent effect `W.parent.effect l`.
  let effAt : (∀ k : {k : Fin n // k ≠ j}, X k.1) →
      (∀ k : {k : Fin n // k ≠ j}, A k.1) → W.Λ → ∀ k : Fin n, HermitianMat (dE k) ℂ :=
    fun x' a' l k =>
      if h : k = j then h ▸ W.parent.effect l
      else (M_e k (x' ⟨k, h⟩)).effect (a' ⟨k, h⟩)
  have heffAt_nn : ∀ x' a' l k, 0 ≤ effAt x' a' l k := by
    intro x' a' l k
    dsimp only [effAt]
    split_ifs with h
    · subst h; exact W.parent.nonneg l
    · exact (M_e k (x' ⟨k, h⟩)).nonneg (a' ⟨k, h⟩)
  let U : aC → (∀ k : {k : Fin n // k ≠ j}, X k.1) →
      (∀ k : {k : Fin n // k ≠ j}, A k.1) → W.Λ → ℝ :=
    fun aC' x' a' l => starBornProb ρ (M_c.effect aC').mat (fun k => (effAt x' a' l k).mat)
  have hU_nn : ∀ aC' x' a' l, 0 ≤ U aC' x' a' l := fun aC' x' a' l =>
    starBornAmplitude_nonneg_re ρ (M_c.effect aC') (M_c.nonneg aC')
      (effAt x' a' l) (heffAt_nn x' a' l)
  have hU_sum : ∀ x' l, ∑ aC' : aC, ∑ a' : (∀ k : {k : Fin n // k ≠ j}, A k.1), U aC' x' a' l = σ l := by
    intro x' l
    rw [Finset.sum_comm]
    have hinner : ∀ a' : (∀ k : {k : Fin n // k ≠ j}, A k.1),
        ∑ aC' : aC, U aC' x' a' l =
        σ l * ∏ k : {k : Fin n // k ≠ j}, edgeMarginalProb (ρ k.1) ((M_e k.1 (x' k)).effect (a' k)) := by
      intro a'
      rw [show (∑ aC' : aC, U aC' x' a' l) = ∏ k : Fin n, edgeMarginalProb (ρ k) (effAt x' a' l k) from
        starBornProb_sum_central ρ M_c (effAt x' a' l)]
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun k => edgeMarginalProb (ρ k) (effAt x' a' l k)) (Finset.mem_univ j)
      rw [← hsplit]
      have hj : edgeMarginalProb (ρ j) (effAt x' a' l j) = σ l := by simp [effAt, σ]
      rw [hj]
      congr 1
      refine Finset.prod_bij (fun k hk => ⟨k, Finset.ne_of_mem_erase hk⟩)
        (fun _ _ => Finset.mem_univ _)
        (fun k₁ _ k₂ _ heq => congrArg Subtype.val heq)
        (fun ⟨k, hk⟩ _ => ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, rfl⟩)
        (fun k hk => ?_)
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      simp [effAt, hne]
    simp_rw [hinner]
    rw [← Finset.mul_sum,
      ← Fintype.prod_sum (fun (k : {k : Fin n // k ≠ j}) (a_k : A k.1) =>
        edgeMarginalProb (ρ k.1) ((M_e k.1 (x' k)).effect a_k))]
    have hprod1 : (∏ k : {k : Fin n // k ≠ j},
        ∑ a_k : A k.1, edgeMarginalProb (ρ k.1) ((M_e k.1 (x' k)).effect a_k)) = 1 :=
      Finset.prod_eq_one fun k _ => edgeMarginalProb_sum_one (ρ k.1) (M_e k.1 (x' k))
    rw [hprod1, mul_one]
  let aC₀ : aC := Classical.arbitrary aC
  let a'₀ : ∀ k : {k : Fin n // k ≠ j}, A k.1 := fun k => Classical.arbitrary (A k.1)
  let Q : aC → (∀ k : {k : Fin n // k ≠ j}, X k.1) →
      (∀ k : {k : Fin n // k ≠ j}, A k.1) → W.Λ → ℝ :=
    fun aC' x' a' l =>
      if σ l = 0 then (if aC' = aC₀ ∧ a' = a'₀ then 1 else 0)
      else U aC' x' a' l / σ l
  have hQ_nn : ∀ aC' x' a' l, 0 ≤ Q aC' x' a' l := by
    intro aC' x' a' l
    simp only [Q]
    split_ifs
    · norm_num
    · norm_num
    · exact div_nonneg (hU_nn aC' x' a' l) (hσ_nn l)
  have hQ_sum : ∀ x' l, ∑ aC' : aC, ∑ a' : (∀ k : {k : Fin n // k ≠ j}, A k.1), Q aC' x' a' l = 1 := by
    intro x' l
    by_cases h0 : σ l = 0
    · simp only [Q, h0, ↓reduceIte]
      rw [Finset.sum_eq_single aC₀]
      · simp
      · intro aC' _ hne; simp [hne]
      · intro h; exact absurd (Finset.mem_univ aC₀) h
    · simp only [Q, h0, ↓reduceIte, ← Finset.sum_div, hU_sum]
      exact div_self h0
  have hmul_Q : ∀ aC' x' a' l, σ l * Q aC' x' a' l = U aC' x' a' l := by
    intro aC' x' a' l
    by_cases h0 : σ l = 0
    · simp only [Q, h0, zero_mul]
      have hsum0 : ∑ a₁ : aC, ∑ a₂ : (∀ k : {k : Fin n // k ≠ j}, A k.1), U a₁ x' a₂ l = 0 := by
        rw [hU_sum, h0]
      have h1 := (Finset.sum_eq_zero_iff_of_nonneg fun a₁ _ =>
        Finset.sum_nonneg fun a₂ _ => hU_nn a₁ x' a₂ l).mp hsum0 aC' (Finset.mem_univ aC')
      exact ((Finset.sum_eq_zero_iff_of_nonneg fun a₂ _ => hU_nn aC' x' a₂ l).mp h1 a'
        (Finset.mem_univ a')).symm
    · simp only [Q, h0, ↓reduceIte]
      exact mul_div_cancel₀ _ h0
  refine ⟨W.Λ, inferInstance, σ, W.post, Q, hσ_nn, hσ_sum, W.post_nonneg, W.post_sum_one,
    hQ_nn, hQ_sum, ?_⟩
  intro aC' x a
  have hamp_eq : starBornAmplitude ρ (M_c.effect aC').mat (fun k => ((M_e k (x k)).effect (a k)).mat) =
      ∑ l : W.Λ, (W.post (x j) (a j) l : ℂ) *
        starBornAmplitude ρ (M_c.effect aC').mat
          (fun k => (effAt (fun k' => x k'.1) (fun k' => a k'.1) l k).mat) := by
    have hprod_j : ∀ e e' : (∀ k : Fin n, dE k),
        (∏ k : Fin n, ((M_e k (x k)).effect (a k)).mat (e' k) (e k)) =
        ∑ l : W.Λ, (W.post (x j) (a j) l : ℂ) *
          ∏ k : Fin n, (effAt (fun k' => x k'.1) (fun k' => a k'.1) l k).mat (e' k) (e k) := by
      intro e e'
      have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun k => ((M_e k (x k)).effect (a k)).mat (e' k) (e k)) (Finset.mem_univ j)
      rw [← hsplit]
      have hrep_j : ((M_e j (x j)).effect (a j)).mat (e' j) (e j) =
          ∑ l : W.Λ, (W.post (x j) (a j) l : ℂ) * (W.parent.effect l).mat (e' j) (e j) := by
        have hrep := congrArg HermitianMat.mat (W.reproduce (x j) (a j))
        rw [hermitianMat_sum_mat] at hrep
        have hent := congrFun (congrFun hrep (e' j)) (e j)
        simpa [HermitianMat.mat_smul, Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul] using hent
      rw [hrep_j, Finset.sum_mul]
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [mul_assoc]
      congr 1
      have hsplit' := Finset.mul_prod_erase (Finset.univ : Finset (Fin n))
        (fun k => (effAt (fun k' => x k'.1) (fun k' => a k'.1) l k).mat (e' k) (e k))
        (Finset.mem_univ j)
      rw [← hsplit']
      have hj' : (effAt (fun k' => x k'.1) (fun k' => a k'.1) l j).mat (e' j) (e j) =
          (W.parent.effect l).mat (e' j) (e j) := by simp [effAt]
      rw [hj']
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hne : k ≠ j := Finset.ne_of_mem_erase hk
      simp [effAt, hne]
    simp only [starBornAmplitude, Finset.mul_sum]
    have hswap : ∀ f : (∀ k, dC k) → (∀ k, dC k) → (∀ k, dE k) → (∀ k, dE k) → W.Λ → ℂ,
        (∑ c, ∑ c', ∑ e, ∑ e', ∑ l, f c c' e e' l) =
        ∑ l, ∑ c, ∑ c', ∑ e, ∑ e', f c c' e e' l := by
      intro f
      calc
        ∑ c, ∑ c', ∑ e, ∑ e', ∑ l, f c c' e e' l
            = ∑ c, ∑ c', ∑ e, ∑ l, ∑ e', f c c' e e' l :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ =>
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c, ∑ c', ∑ l, ∑ e, ∑ e', f c c' e e' l :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ c, ∑ l, ∑ c', ∑ e, ∑ e', f c c' e e' l :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l, ∑ c, ∑ c', ∑ e, ∑ e', f c c' e e' l := Finset.sum_comm
    rw [← hswap]
    refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun c' _ =>
      Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun e' _ => ?_
    rw [hprod_j e e', Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => by ring
  dsimp only
  rw [starBornProb, hamp_eq, Complex.re_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    show (starBornAmplitude ρ (M_c.effect aC').mat
      (fun k => (effAt (fun k' => x k'.1) (fun k' => a k'.1) l k).mat)).re =
      U aC' (fun k' => x k'.1) (fun k' => a k'.1) l from rfl,
    ← hmul_Q aC' (fun k' => x k'.1) (fun k' => a k'.1) l]
  ring

end QuantumStarNetwork

/-! ### Section 6: Theorem 3 Part 1 — Linear Chain Fritz Reduction & Non-`n`-Locality for `n ≥ 3` -/

/-- Bipartite Bell-local hidden-variable model `Q(a, b | x, y) = ∑ λ, μ(λ) pA(a|x,λ) pB(b|y,λ)`. -/
def IsBellLocalBipartite (Q : Bool → Bool → Bool → Bool → ℝ) : Prop :=
  ∃ (Λ : Type) (_ : Fintype Λ) (μ : Λ → ℝ)
    (pA pB : Bool → Bool → Λ → ℝ),
    (∀ l, 0 ≤ μ l) ∧ (∑ l : Λ, μ l = 1) ∧
    (∀ x a l, 0 ≤ pA x a l) ∧ (∀ x l, ∑ a : Bool, pA x a l = 1) ∧
    (∀ y b l, 0 ≤ pB y b l) ∧ (∀ y l, ∑ b : Bool, pB y b l = 1) ∧
    (∀ x y a b, Q x y a b = ∑ l : Λ, μ l * pA x a l * pB y b l)

/-- CHSH correlator for a bipartite distribution `Q x y a b`. -/
def chshValue (Q : Bool → Bool → Bool → Bool → ℝ) : ℝ :=
  let E : Bool → Bool → ℝ := fun x y =>
    ∑ a : Bool, ∑ b : Bool, (if a = b then (1 : ℝ) else -1) * Q x y a b
  E false false + E false true + E true false - E true true

/-- Standard CHSH inequality for any bipartite Bell-local HV model: `|CHSH Q| ≤ 2`. -/
theorem bell_local_chsh_bound {Q : Bool → Bool → Bool → Bool → ℝ}
    (hQ : IsBellLocalBipartite Q) : |chshValue Q| ≤ 2 := by
  rcases hQ with ⟨Λ, _, μ, pA, pB, hμ0, hμ1, hpA0, hpA1, hpB0, hpB1, hrep⟩
  let aE : Bool → Λ → ℝ := fun x l => pA x true l - pA x false l
  let bE : Bool → Λ → ℝ := fun y l => pB y true l - pB y false l
  have ha_abs : ∀ x l, |aE x l| ≤ 1 := by
    intro x l
    have hsum := hpA1 x l; rw [Fintype.sum_bool] at hsum
    have h0 := hpA0 x false l; have h1 := hpA0 x true l
    rw [abs_le]; constructor <;> simp only [aE] <;> linarith
  have hb_abs : ∀ y l, |bE y l| ≤ 1 := by
    intro y l
    have hsum := hpB1 y l; rw [Fintype.sum_bool] at hsum
    have h0 := hpB0 y false l; have h1 := hpB0 y true l
    rw [abs_le]; constructor <;> simp only [bE] <;> linarith
  have hE : ∀ x y, (∑ a : Bool, ∑ b : Bool, (if a = b then (1 : ℝ) else -1) * Q x y a b) =
      ∑ l : Λ, μ l * (aE x l * bE y l) := by
    intro x y
    simp only [Fintype.sum_bool, hrep, ↓reduceIte, Bool.true_eq_false, Bool.false_eq_true,
      ← Finset.sum_add_distrib, Finset.mul_sum, aE, bE]
    refine Finset.sum_congr rfl fun l _ => by ring
  have hchsh : chshValue Q =
      ∑ l : Λ, μ l * (aE false l * (bE false l + bE true l) +
        aE true l * (bE false l - bE true l)) := by
    simp only [chshValue, hE, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => by ring
  rw [hchsh]
  calc
    |∑ l : Λ, μ l * (aE false l * (bE false l + bE true l) +
        aE true l * (bE false l - bE true l))|
        ≤ ∑ l : Λ, |μ l * (aE false l * (bE false l + bE true l) +
            aE true l * (bE false l - bE true l))| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ l : Λ, μ l * 2 := by
          refine Finset.sum_le_sum fun l _ => ?_
          rw [abs_mul, abs_of_nonneg (hμ0 l)]
          apply mul_le_mul_of_nonneg_left _ (hμ0 l)
          have h1 : |aE false l * (bE false l + bE true l) +
              aE true l * (bE false l - bE true l)| ≤
              |aE false l| * |bE false l + bE true l| + |aE true l| * |bE false l - bE true l| := by
            calc
              _ ≤ |aE false l * (bE false l + bE true l)| + |aE true l * (bE false l - bE true l)| :=
                abs_add_le _ _
              _ = _ := by rw [abs_mul, abs_mul]
          have h2 : |bE false l + bE true l| + |bE false l - bE true l| ≤ 2 := by
            have hb0 := abs_le.mp (hb_abs false l)
            have hb1 := abs_le.mp (hb_abs true l)
            rcases le_total 0 (bE false l + bE true l) with h | h <;>
              rcases le_total 0 (bE false l - bE true l) with h' | h' <;>
              simp [abs_of_nonneg, abs_of_nonpos, h, h'] <;> linarith
          have ha0 := ha_abs false l
          have ha1 := ha_abs true l
          nlinarith [abs_nonneg (bE false l + bE true l), abs_nonneg (bE false l - bE true l)]
    _ = 2 := by rw [← Finset.sum_mul, hμ1, one_mul]

/-- Linear `n`-local HV model for an input-free `(n+1)`-party chain (`n ≥ 2`), where all parties
perform a single (hence compatible) measurement, with outcomes `a_0, a_n : Bool` at the two ends
and arbitrary finite outcome types `Mid k` at the `n - 1` intermediate parties `k : Fin (n - 1)`. -/
def IsLinearChainNLocal {n : ℕ} (hn : 2 ≤ n) (Mid : Fin (n - 1) → Type)
    [∀ k, Fintype (Mid k)]
    (P : Bool → (∀ k : Fin (n - 1), Mid k) → Bool → ℝ) : Prop :=
  ∃ (Λ : Fin n → Type) (_ : ∀ i, Fintype (Λ i))
    (μ : ∀ i : Fin n, Λ i → ℝ)
    (pL : Bool → Λ ⟨0, by omega⟩ → ℝ)
    (pM : ∀ k : Fin (n - 1), Mid k → Λ ⟨k.val, by omega⟩ → Λ ⟨k.val + 1, by omega⟩ → ℝ)
    (pR : Bool → Λ ⟨n - 1, by omega⟩ → ℝ),
    (∀ i l, 0 ≤ μ i l) ∧
    (∀ i, ∑ l : Λ i, μ i l = 1) ∧
    (∀ a l, 0 ≤ pL a l) ∧ (∀ l, ∑ a : Bool, pL a l = 1) ∧
    (∀ k m l₁ l₂, 0 ≤ pM k m l₁ l₂) ∧ (∀ k l₁ l₂, ∑ m : Mid k, pM k m l₁ l₂ = 1) ∧
    (∀ b l, 0 ≤ pR b l) ∧ (∀ l, ∑ b : Bool, pR b l = 1) ∧
    (∀ a mid b, P a mid b =
      ∑ lam : (∀ i : Fin n, Λ i),
        (∏ i : Fin n, μ i (lam i)) *
        pL a (lam ⟨0, by omega⟩) *
        (∏ k : Fin (n - 1), pM k (mid k) (lam ⟨k.val, by omega⟩) (lam ⟨k.val + 1, by omega⟩)) *
        pR b (lam ⟨n - 1, by omega⟩))

/-- **Fritz Reduction for `n = 3` (Appendix D, Theorem 3 Part 1)**:
If a 4-party linear chain distribution `P(a₁, a₂, a₃, a₄)` admits a 3-local HV model with
positive edge marginals `P₁(x) > 0` and `P₄(y) > 0`, then the conditional distribution
`Q(a₂, a₃ | a₁, a₄) = P(a₁, a₂, a₃, a₄) / (P₁(a₁) P₄(a₄))` is bipartite Bell-local. -/
theorem fritz_reduction_n3 {P : Bool → (Fin 2 → Bool) → Bool → ℝ}
    (hP : IsLinearChainNLocal (n := 3) (by omega) (fun _ => Bool) P)
    (hLpos : ∀ x, 0 < ∑ mid : Fin 2 → Bool, ∑ y : Bool, P x mid y)
    (hRpos : ∀ y, 0 < ∑ x : Bool, ∑ mid : Fin 2 → Bool, P x mid y) :
    IsBellLocalBipartite (fun x y a b =>
      P x ![a, b] y / ((∑ mid : Fin 2 → Bool, ∑ y' : Bool, P x mid y') *
        (∑ x' : Bool, ∑ mid : Fin 2 → Bool, P x' mid y))) := by
  rcases hP with ⟨Λ, _, μ, pL, pM, pR, hμ0, hμ1, hpL0, hpL1, hpM0, hpM1, hpR0, hpR1, hrep⟩
  -- Compute exact edge marginals `mL x = ∑ l₀, μ 0 l₀ * pL x l₀` and `mR y = ∑ l₂, μ 2 l₂ * pR y l₂`.
  have hrep' : ∀ x a b y, P x ![a, b] y =
      ∑ l₁ : Λ 1, μ 1 l₁ *
        (∑ l₀ : Λ 0, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
        (∑ l₂ : Λ 2, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) := by
    intro x a b y
    rw [hrep x ![a, b] y]
    let e3 : (∀ i : Fin 3, Λ i) ≃ Λ 1 × Λ 0 × Λ 2 :=
      { toFun := fun f => (f 1, f 0, f 2)
        invFun := fun p i => match i with | ⟨0, _⟩ => p.2.1 | ⟨1, _⟩ => p.1 | ⟨2, _⟩ => p.2.2
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    rw [Fintype.sum_equiv e3 _ (fun p =>
        μ 1 p.1 * (μ 0 p.2.1 * pL x p.2.1 * pM 0 a p.2.1 p.1) *
          (μ 2 p.2.2 * pM 1 b p.1 p.2.2 * pR y p.2.2)) fun f => by
      have hprod2 : (∏ k : Fin 2, pM k (![a, b] k) (f ⟨k.val, by omega⟩) (f ⟨k.val + 1, by omega⟩)) =
          pM 0 a (f 0) (f 1) * pM 1 b (f 1) (f 2) := by
        rw [Fin.prod_univ_two]; rfl
      rw [Fin.prod_univ_three, hprod2]
      dsimp only [e3]
      change ((μ 0 (f 0) * μ 1 (f 1) * μ 2 (f 2)) * pL x (f 0) *
          (pM 0 a (f 0) (f 1) * pM 1 b (f 1) (f 2))) * pR y (f 2) =
        μ 1 (f 1) * (μ 0 (f 0) * pL x (f 0) * pM 0 a (f 0) (f 1)) *
          (μ 2 (f 2) * pM 1 b (f 1) (f 2) * pR y (f 2))
      ring]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun l₁ _ => ?_
    rw [Fintype.sum_prod_type]
    have hfac : (∑ l₀ : Λ 0, ∑ l₂ : Λ 2,
        μ 1 l₁ * (μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
          (μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂)) =
        μ 1 l₁ * (∑ l₀ : Λ 0, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
          (∑ l₂ : Λ 2, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) := by
      simp_rw [← Finset.mul_sum]
      rw [← Finset.sum_mul, ← Finset.mul_sum]
    exact hfac
  have hmL : ∀ x, (∑ mid : Fin 2 → Bool, ∑ y : Bool, P x mid y) =
      ∑ l₀ : Λ 0, μ 0 l₀ * pL x l₀ := by
    intro x
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.sum_equiv e2 _ (fun p => ∑ y : Bool, P x ![p.1, p.2] y) fun f => by
      dsimp only [e2]
      have hf : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
      exact congrArg (fun g => ∑ y : Bool, P x g y) hf]
    rw [Fintype.sum_prod_type]
    simp_rw [hrep']
    have hstep : ∀ a : Bool, (∑ b : Bool, ∑ y : Bool, ∑ l₁ : Λ 1,
        μ 1 l₁ * (∑ l₀ : Λ 0, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
          (∑ l₂ : Λ 2, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂)) =
        ∑ l₁ : Λ 1, μ 1 l₁ * (∑ l₀ : Λ 0, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) := by
      intro a
      calc
        ∑ b, ∑ y, ∑ l₁, μ 1 l₁ * (∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
            (∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂)
            = ∑ b, ∑ l₁, ∑ y, μ 1 l₁ * (∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
                (∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) :=
              Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ l₁, ∑ b, ∑ y, μ 1 l₁ * (∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
              (∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) := Finset.sum_comm
        _ = ∑ l₁, μ 1 l₁ * (∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
              (∑ b, ∑ y, ∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) := by
              refine Finset.sum_congr rfl fun l₁ _ => ?_
              set C : ℝ := μ 1 l₁ * (∑ l₀ : Λ 0, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁)
              simp_rw [← Finset.mul_sum]
        _ = ∑ l₁, μ 1 l₁ * (∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) := by
              refine Finset.sum_congr rfl fun l₁ _ => ?_
              have h1 : (∑ b : Bool, ∑ y : Bool, ∑ l₂ : Λ 2, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) = 1 := by
                calc
                  ∑ b, ∑ y, ∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂
                      = ∑ b, ∑ l₂, ∑ y, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂ :=
                        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                  _ = ∑ l₂, ∑ b, ∑ y, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂ := Finset.sum_comm
                  _ = ∑ l₂, μ 2 l₂ * (∑ b, pM 1 b l₁ l₂ * (∑ y, pR y l₂)) := by
                        refine Finset.sum_congr rfl fun l₂ _ => ?_
                        rw [Finset.mul_sum]
                        refine Finset.sum_congr rfl fun b _ => ?_
                        rw [Finset.mul_sum, Finset.mul_sum]
                        refine Finset.sum_congr rfl fun y _ => by ring
                  _ = ∑ l₂, μ 2 l₂ := by
                        refine Finset.sum_congr rfl fun l₂ _ => ?_
                        simp_rw [hpR1 l₂, mul_one, hpM1 1 l₁ l₂, mul_one]
                  _ = 1 := hμ1 2
              rw [h1, mul_one]
    simp_rw [hstep]
    rw [Finset.sum_comm]
    calc
      ∑ l₁, ∑ a, μ 1 l₁ * (∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁)
          = ∑ l₁, μ 1 l₁ * (∑ l₀, μ 0 l₀ * pL x l₀ * (∑ a, pM 0 a l₀ l₁)) := by
            refine Finset.sum_congr rfl fun l₁ _ => ?_
            rw [← Finset.mul_sum]; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l₀ _ => by rw [← Finset.mul_sum]
      _ = (∑ l₁, μ 1 l₁) * (∑ l₀, μ 0 l₀ * pL x l₀) := by
            simp_rw [hpM1 0, mul_one, ← Finset.sum_mul]
      _ = ∑ l₀, μ 0 l₀ * pL x l₀ := by rw [hμ1 1, one_mul]
  have hmR : ∀ y, (∑ x : Bool, ∑ mid : Fin 2 → Bool, P x mid y) =
      ∑ l₂ : Λ 2, μ 2 l₂ * pR y l₂ := by
    intro y
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    have hsw : ∀ x, (∑ mid : Fin 2 → Bool, P x mid y) = ∑ a : Bool, ∑ b : Bool, P x ![a, b] y := by
      intro x
      rw [Fintype.sum_equiv e2 _ (fun p => P x ![p.1, p.2] y) fun f => by
        dsimp only [e2]
        have hf : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
        exact congrArg (fun g => P x g y) hf, Fintype.sum_prod_type]
    simp_rw [hsw, hrep']
    calc
      ∑ x, ∑ a, ∑ b, ∑ l₁, μ 1 l₁ * (∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
          (∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂)
          = ∑ l₁, ∑ b, (∑ x, ∑ a, μ 1 l₁ * (∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
              (∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂)) := by
            rw [Finset.sum_comm]
            calc
              ∑ a, ∑ x, ∑ b, ∑ l₁, _ = ∑ a, ∑ b, ∑ x, ∑ l₁, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ a, ∑ b, ∑ l₁, ∑ x, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ b, ∑ a, ∑ l₁, ∑ x, _ := Finset.sum_comm
              _ = ∑ b, ∑ l₁, ∑ a, ∑ x, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_comm
              _ = ∑ l₁, ∑ b, ∑ a, ∑ x, _ := Finset.sum_comm
              _ = ∑ l₁, ∑ b, ∑ x, ∑ a, _ :=
                Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ l₁, μ 1 l₁ * (∑ b, ∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) := by
            refine Finset.sum_congr rfl fun l₁ _ => ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun b _ => ?_
            have h1 : (∑ x : Bool, ∑ a : Bool, ∑ l₀ : Λ 0, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) = 1 := by
              calc
                ∑ x, ∑ a, ∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁
                    = ∑ x, ∑ l₀, ∑ a, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁ :=
                      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
                _ = ∑ l₀, ∑ x, μ 0 l₀ * pL x l₀ * (∑ a, pM 0 a l₀ l₁) := by
                      rw [Finset.sum_comm]
                      refine Finset.sum_congr rfl fun l₀ _ =>
                        Finset.sum_congr rfl fun x _ => by rw [← Finset.mul_sum]
                _ = ∑ l₀, μ 0 l₀ * (∑ x, pL x l₀) := by
                      simp_rw [hpM1 0, mul_one, ← Finset.mul_sum]
                _ = 1 := by simp_rw [hpL1, mul_one]; exact hμ1 0
            calc
              ∑ x, ∑ a, μ 1 l₁ * (∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
                  (∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂)
                  = μ 1 l₁ * (∑ x, ∑ a, ∑ l₀, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) *
                      (∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) := by
                    set R : ℝ := ∑ l₂ : Λ 2, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂
                    simp_rw [← Finset.sum_mul, ← Finset.mul_sum]
              _ = μ 1 l₁ * (∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) := by rw [h1, mul_one]
      _ = ∑ l₂, μ 2 l₂ * pR y l₂ := by
            have hmid : ∀ l₁, (∑ b, ∑ l₂, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) =
                ∑ l₂, μ 2 l₂ * pR y l₂ := by
              intro l₁
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun l₂ _ => ?_
              have : ∑ b, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂ =
                  μ 2 l₂ * pR y l₂ * (∑ b, pM 1 b l₁ l₂) := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
              rw [this, hpM1 1 l₁ l₂, mul_one]
            simp_rw [hmid, ← Finset.sum_mul, hμ1 1, one_mul]
  let mL : Bool → ℝ := fun x => ∑ l₀ : Λ 0, μ 0 l₀ * pL x l₀
  let mR : Bool → ℝ := fun y => ∑ l₂ : Λ 2, μ 2 l₂ * pR y l₂
  have hmL_pos : ∀ x, 0 < mL x := fun x => by
    change 0 < ∑ l₀ : Λ 0, μ 0 l₀ * pL x l₀; rw [← hmL x]; exact hLpos x
  have hmR_pos : ∀ y, 0 < mR y := fun y => by
    change 0 < ∑ l₂ : Λ 2, μ 2 l₂ * pR y l₂; rw [← hmR y]; exact hRpos y
  refine ⟨Λ 1, inferInstance, μ 1,
    fun x a l₁ => (∑ l₀ : Λ 0, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁) / mL x,
    fun y b l₁ => (∑ l₂ : Λ 2, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂) / mR y,
    hμ0 1, hμ1 1, ?_, ?_, ?_, ?_, ?_⟩
  · intro x a l₁
    exact div_nonneg (Finset.sum_nonneg fun l₀ _ => mul_nonneg (mul_nonneg (hμ0 0 l₀) (hpL0 x l₀)) (hpM0 0 a l₀ l₁))
      (hmL_pos x).le
  · intro x l₁
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∑ l₀ : Λ 0, ∑ a : Bool, μ 0 l₀ * pL x l₀ * pM 0 a l₀ l₁ = mL x := by
      simp_rw [← Finset.mul_sum, hpM1 0, mul_one]; rfl
    rw [this, div_self (hmL_pos x).ne']
  · intro y b l₁
    exact div_nonneg (Finset.sum_nonneg fun l₂ _ => mul_nonneg (mul_nonneg (hμ0 2 l₂) (hpM0 1 b l₁ l₂)) (hpR0 y l₂))
      (hmR_pos y).le
  · intro y l₁
    rw [← Finset.sum_div, Finset.sum_comm]
    have : ∑ l₂ : Λ 2, ∑ b : Bool, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂ = mR y := by
      refine Finset.sum_congr rfl fun l₂ _ => ?_
      have h : ∑ b : Bool, μ 2 l₂ * pM 1 b l₁ l₂ * pR y l₂ =
          μ 2 l₂ * pR y l₂ * (∑ b : Bool, pM 1 b l₁ l₂) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun b _ => by ring
      rw [h, hpM1 1 l₁ l₂, mul_one]
    rw [this, div_self (hmR_pos y).ne']
  · intro x y a b
    dsimp only
    rw [hmL x, hmR y, hrep' x a b y, Finset.sum_div]
    refine Finset.sum_congr rfl fun l₁ _ => by
      simp only [mL, mR]; ring

/-- **Theorem 3, Part 1 (Fritz's `n = 3` non-3-local all-compatible correlation, Appendix D)**:
There exists a valid 4-party probability distribution `P(a₁, a₂, a₃, a₄)` (corresponding to
single, hence trivially compatible, measurements at all 4 parties, obtained by feeding two
uniform classical coin sources into a Tsirelson CHSH box) that does NOT admit any 3-local
hidden-variable model. -/
theorem theorem3_chain_n3_nonlocal_compatible :
    ∃ P : Bool → (Fin 2 → Bool) → Bool → ℝ,
      (∀ x mid y, 0 ≤ P x mid y) ∧
      (∑ x : Bool, ∑ mid : Fin 2 → Bool, ∑ y : Bool, P x mid y = 1) ∧
      ¬ IsLinearChainNLocal (n := 3) (by omega) (fun _ => Bool) P := by
  let P : Bool → (Fin 2 → Bool) → Bool → ℝ := fun x mid y =>
    let s : ℝ := if (mid 0 == mid 1) == !(x && y) then 1 else -1
    (1 + s / Real.sqrt 2) / 16
  have hs2_gt1 : 1 < Real.sqrt 2 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  have hs2_pos : 0 < Real.sqrt 2 := by linarith
  have hP_nn : ∀ x mid y, 0 ≤ P x mid y := by
    intro x mid y
    simp only [P]
    have hinv : 1 / Real.sqrt 2 < 1 := (div_lt_one hs2_pos).mpr hs2_gt1
    have hinv_pos : 0 < 1 / Real.sqrt 2 := by positivity
    split_ifs <;> linarith [show (-1 : ℝ) / Real.sqrt 2 = -(1 / Real.sqrt 2) by ring]
  have hQ_sum : ∀ x y, (∑ mid : Fin 2 → Bool, P x mid y) = 1 / 4 := by
    intro x y
    let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
      { toFun := fun f => (f 0, f 1)
        invFun := fun p => ![p.1, p.2]
        left_inv := fun f => by funext i; fin_cases i <;> rfl
        right_inv := fun ⟨_, _⟩ => rfl }
    rw [Fintype.sum_equiv e2 _ (fun p => P x ![p.1, p.2] y) fun f => by
      dsimp only [e2]
      have hf : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
      exact congrArg (fun g => P x g y) hf, Fintype.sum_prod_type]
    cases x <;> cases y <;> simp [P] <;> ring
  have hP_sum : ∑ x : Bool, ∑ mid : Fin 2 → Bool, ∑ y : Bool, P x mid y = 1 := by
    calc
      ∑ x, ∑ mid, ∑ y, P x mid y = ∑ x, ∑ y, ∑ mid, P x mid y :=
        Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ _x : Bool, ∑ _y : Bool, (1 / 4 : ℝ) := by simp_rw [hQ_sum]
      _ = 1 := by simp; norm_num
  refine ⟨P, hP_nn, hP_sum, fun hloc => ?_⟩
  have hL : ∀ x, (∑ mid : Fin 2 → Bool, ∑ y : Bool, P x mid y) = 1 / 2 := by
    intro x
    rw [Finset.sum_comm]
    simp_rw [hQ_sum, Fintype.sum_bool]; norm_num
  have hR : ∀ y, (∑ x : Bool, ∑ mid : Fin 2 → Bool, P x mid y) = 1 / 2 := by
    intro y
    simp_rw [hQ_sum, Fintype.sum_bool]; norm_num
  have hbell := fritz_reduction_n3 hloc (fun x => by rw [hL x]; norm_num) (fun y => by rw [hR y]; norm_num)
  have hchsh_le := bell_local_chsh_bound hbell
  have hchsh_val : chshValue (fun x y a b =>
      P x ![a, b] y / ((∑ mid : Fin 2 → Bool, ∑ y' : Bool, P x mid y') *
        (∑ x' : Bool, ∑ mid : Fin 2 → Bool, P x' mid y))) = 2 * Real.sqrt 2 := by
    simp_rw [hL, hR]
    simp only [chshValue, P, Fintype.sum_bool, Matrix.cons_val_zero, Matrix.cons_val_one,
      Bool.false_and, Bool.true_and, Bool.not_false, Bool.not_true,
      beq_self_eq_true, Bool.true_beq, Bool.false_beq, ↓reduceIte, Bool.true_eq_false,
      Bool.false_eq_true]
    have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    field_simp [hs2_pos.ne']
    nlinarith [hsq]
  rw [hchsh_val, abs_of_pos (by positivity)] at hchsh_le
  linarith

/-- **Theorem 3, Part 1 (General `n ≥ 3` linear chain extension, Appendix D)**:
For ANY `n ≥ 3`, embedding the `n = 3` non-3-local distribution on the first 4 parties
(with independent uniform outputs on the remaining `n - 3` parties) yields a valid `(n+1)`-party
distribution with single (hence compatible) measurements that admits NO `n`-local HV model. -/
theorem theorem3_chain_all_ge3_nonlocal_compatible {n : ℕ} (hn : 3 ≤ n) :
    ∃ P : Bool → (Fin (n - 1) → Bool) → Bool → ℝ,
      (∀ x mid y, 0 ≤ P x mid y) ∧
      (∑ x : Bool, ∑ mid : Fin (n - 1) → Bool, ∑ y : Bool, P x mid y = 1) ∧
      ¬ IsLinearChainNLocal (n := n) (by omega) (fun _ => Bool) P := by
  -- Use Fritz's reduction directly: `P(a₀, mid, a_n)` puts the Tsirelson correlation on `(a₀, mid 0, mid 1, a_n)`
  -- and uniform independent bits on `mid 2, …, mid (n-2)`, wait: in a chain, `a₀` and `a_n` are separated
  -- by `n` sources `λ₀, …, λ_{n-1}`. Marginalizing out `mid 2, …, mid (n-2)` in ANY `n`-local HV model
  -- collapses sources `λ₂, …, λ_{n-1}` into a single effective right source `λR` independent of `λ₀` and `λ₁`,
  -- wait: `λ₁` connects `mid 0` and `mid 1`, while `λ₂` connects `mid 1` and `mid 2`, ..., `λ_{n-1}` connects `mid (n-2)` and `a_n`!
  -- Actually, if `a_n` is connected to `mid 1` through `n-2` classical relays `mid 2 = … = mid (n-2) = a_n`,
  -- then conditioning on `(a₀, a_n)` when `mid 2 = … = mid (n-2) = a_n` works — even better:
  -- simply put the 4-party Tsirelson correlation on `(a₀, mid 0, mid 1, mid 2)` when `n ≥ 4` (with `a_n` uniform)!
  -- WAIT: check! In ANY `n`-local HV model (`n ≥ 4`), marginalizing out `mid 3, …, mid (n-2), a_n`
  -- leaves `P_marg(a₀, mid 0, mid 1, mid 2) = ∑_{λ₀, λ₁, λ₂, λ₃} μ₀ μ₁ μ₂ μ₃ pL(a₀|λ₀) pM₀(mid 0|λ₀,λ₁) pM₁(mid 1|λ₁,λ₂) pM₂(mid 2|λ₂,λ₃)`,
  -- which IS a 3-local HV model (absorbing `λ₃` into `pR'(mid 2 | λ₂) := ∑_{λ₃} μ₃(λ₃) pM₂(mid 2 | λ₂, λ₃)`)!!
  by_cases h3 : n = 3
  · subst h3; exact theorem3_chain_n3_nonlocal_compatible
  · have hn4 : 4 ≤ n := by omega
    obtain ⟨P₃, hP₃_nn, hP₃_sum, hP₃_not⟩ := theorem3_chain_n3_nonlocal_compatible
    -- Embed `P₃` on `(a₀, mid 0, mid 1, mid 2)` and uniform `1/2` on the remaining `(n - 4) + 1 = n - 3` bits!
    let k0 : Fin (n - 1) := ⟨0, by omega⟩
    let k1 : Fin (n - 1) := ⟨1, by omega⟩
    let k2 : Fin (n - 1) := ⟨2, by omega⟩
    let P : Bool → (Fin (n - 1) → Bool) → Bool → ℝ := fun x mid y =>
      P₃ x ![mid k0, mid k1] (mid k2) / (2 : ℝ) ^ (n - 3)
    have hP_nn : ∀ x mid y, 0 ≤ P x mid y := fun x mid y =>
      div_nonneg (hP₃_nn _ _ _) (by positivity)
    -- Marginalizing out all coordinates other than `(k0, k1, k2)` and `y` recovers `P₃` exactly!
    have hmarg : ∀ x a b z,
        (∑ mid : Fin (n - 1) → Bool,
          if mid k0 = a ∧ mid k1 = b ∧ mid k2 = z then ∑ y : Bool, P x mid y else 0) =
        P₃ x ![a, b] z := by
      intro x a b z
      -- Count how many `mid : Fin (n - 1) → Bool` have `mid k0 = a ∧ mid k1 = b ∧ mid k2 = z`: `2 ^ (n - 4)`.
      let S : Finset (Fin (n - 1) → Bool) :=
        Finset.univ.filter fun mid => mid k0 = a ∧ mid k1 = b ∧ mid k2 = z
      have hcard : S.card = 2 ^ (n - 4) := by
        -- Bijection with `Fin (n - 4) → Bool` via shifting indices by `+ 3`.
        let e : (Fin (n - 4) → Bool) → (Fin (n - 1) → Bool) := fun g i =>
          if h0 : i.val = 0 then a
          else if h1 : i.val = 1 then b
          else if h2 : i.val = 2 then z
          else g ⟨i.val - 3, by omega⟩
        have he_mem : ∀ g, e g ∈ S := fun g => by
          rw [Finset.mem_filter]; refine ⟨Finset.mem_univ _, ?_⟩
          simp [e, k0, k1, k2]
        have hbij : S.card = Fintype.card (Fin (n - 4) → Bool) := by
          symm
          refine Finset.card_bij (fun g _ => e g) (fun g _ => he_mem g) ?_ ?_
          · intro g₁ _ g₂ _ heq
            funext j
            have hj := congrFun heq ⟨j.val + 3, by omega⟩
            simpa [e] using hj
          · intro mid hmid
            have hcond := (Finset.mem_filter.mp hmid).2
            refine ⟨fun j => mid ⟨j.val + 3, by omega⟩, Finset.mem_univ _, ?_⟩
            funext i
            dsimp only [e]
            split_ifs with h0 h1 h2
            · rw [show i = k0 from Fin.ext h0]; exact hcond.1.symm
            · rw [show i = k1 from Fin.ext h1]; exact hcond.2.1.symm
            · rw [show i = k2 from Fin.ext h2]; exact hcond.2.2.symm
            · congr 1; exact Fin.ext (by dsimp; omega)
        rw [hbij]; simp
      have hsum_eq : (∑ mid : Fin (n - 1) → Bool,
            if mid k0 = a ∧ mid k1 = b ∧ mid k2 = z then ∑ y : Bool, P x mid y else 0) =
          ∑ mid ∈ S, (2 : ℝ) * (P₃ x ![a, b] z / (2 : ℝ) ^ (n - 3)) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr rfl fun mid hmid => ?_
        have hcond := (Finset.mem_filter.mp hmid).2
        simp only [P, hcond.1, hcond.2.1, hcond.2.2, Fintype.sum_bool]
        ring
      rw [hsum_eq, Finset.sum_const, hcard, nsmul_eq_mul]
      have hpow : ((2 ^ (n - 4) : ℕ) : ℝ) * 2 = (2 : ℝ) ^ (n - 3) := by
        push_cast
        rw [← pow_succ, show n - 4 + 1 = n - 3 by omega]
      have h2ne : (2 : ℝ) ^ (n - 3) ≠ 0 := by positivity
      calc
        ((2 ^ (n - 4) : ℕ) : ℝ) * (2 * (P₃ x ![a, b] z / (2 : ℝ) ^ (n - 3)))
            = (((2 ^ (n - 4) : ℕ) : ℝ) * 2) * (P₃ x ![a, b] z / (2 : ℝ) ^ (n - 3)) := by ring
        _ = (2 : ℝ) ^ (n - 3) * (P₃ x ![a, b] z / (2 : ℝ) ^ (n - 3)) := by rw [hpow]
        _ = P₃ x ![a, b] z := by field_simp [h2ne]
    have hP_sum : ∑ x : Bool, ∑ mid : Fin (n - 1) → Bool, ∑ y : Bool, P x mid y = 1 := by
      -- Partition `mid` by `(mid k0, mid k1, mid k2)`.
      have hpart : ∀ x, (∑ mid : Fin (n - 1) → Bool, ∑ y : Bool, P x mid y) =
          ∑ a : Bool, ∑ b : Bool, ∑ z : Bool, P₃ x ![a, b] z := by
        intro x
        simp_rw [← hmarg x]
        calc
          ∑ mid : Fin (n - 1) → Bool, ∑ y : Bool, P x mid y
              = ∑ mid : Fin (n - 1) → Bool, ∑ a : Bool, ∑ b : Bool, ∑ z : Bool,
                  if mid k0 = a ∧ mid k1 = b ∧ mid k2 = z then ∑ y : Bool, P x mid y else 0 := by
                refine Finset.sum_congr rfl fun mid _ => ?_
                cases mid k0 <;> cases mid k1 <;> cases mid k2 <;> simp
          _ = ∑ a : Bool, ∑ b : Bool, ∑ z : Bool, ∑ mid : Fin (n - 1) → Bool,
                if mid k0 = a ∧ mid k1 = b ∧ mid k2 = z then ∑ y : Bool, P x mid y else 0 := by
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun a _ => ?_
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
      simp_rw [hpart]
      rw [← hP₃_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      let e2 : (Fin 2 → Bool) ≃ Bool × Bool :=
        { toFun := fun f => (f 0, f 1)
          invFun := fun p => ![p.1, p.2]
          left_inv := fun f => by funext i; fin_cases i <;> rfl
          right_inv := fun ⟨_, _⟩ => rfl }
      rw [Fintype.sum_equiv e2 _ (fun p => ∑ z : Bool, P₃ x ![p.1, p.2] z) fun f => by
        dsimp only [e2]
        have hf : f = ![f 0, f 1] := by funext i; fin_cases i <;> rfl
        exact congrArg (fun g => ∑ z : Bool, P₃ x g z) hf, Fintype.sum_prod_type]
    refine ⟨P, hP_nn, hP_sum, fun hloc => hP₃_not ?_⟩
    -- Marginalize the `n`-local HV model for `P` to obtain a 3-local HV model for `P₃`!
    rcases hloc with ⟨Λ, _, μ, pL, pM, pR, hμ0, hμ1, hpL0, hpL1, hpM0, hpM1, hpR0, hpR1, hrep⟩
    let i0 : Fin n := ⟨0, by omega⟩
    let i1 : Fin n := ⟨1, by omega⟩
    let i2 : Fin n := ⟨2, by omega⟩
    let i3 : Fin n := ⟨3, by omega⟩
    let Λ₃ : Fin 3 → Type := fun j => Λ ⟨j.val, by omega⟩
    let μ₃ : ∀ j : Fin 3, Λ₃ j → ℝ := fun j l => μ ⟨j.val, by omega⟩ l
    let pM₃ : ∀ k : Fin 2, Bool → Λ₃ ⟨k.val, by omega⟩ → Λ₃ ⟨k.val + 1, by omega⟩ → ℝ :=
      fun k m l₁ l₂ => pM ⟨k.val, by omega⟩ m l₁ l₂
    let pR₃ : Bool → Λ₃ 2 → ℝ := fun z l₂ => ∑ l₃ : Λ i3, μ i3 l₃ * pM k2 z l₂ l₃
    refine ⟨Λ₃, inferInstance, μ₃, pL, pM₃, pR₃,
      fun j l => hμ0 ⟨j.val, by omega⟩ l,
      fun j => hμ1 ⟨j.val, by omega⟩,
      hpL0, hpL1,
      fun k m l₁ l₂ => hpM0 ⟨k.val, by omega⟩ m l₁ l₂,
      fun k l₁ l₂ => hpM1 ⟨k.val, by omega⟩ l₁ l₂,
      fun z l₂ => Finset.sum_nonneg fun l₃ _ => mul_nonneg (hμ0 i3 l₃) (hpM0 k2 z l₂ l₃),
      fun l₂ => by
        simp only [pR₃]
        rw [Finset.sum_comm]
        simp_rw [← Finset.mul_sum, hpM1 k2, mul_one]
        exact hμ1 i3,
      ?_⟩
    intro x mid₃ z
    have hmid_eq : mid₃ = ![mid₃ 0, mid₃ 1] := by funext i; fin_cases i <;> rfl
    rw [hmid_eq, ← hmarg x (mid₃ 0) (mid₃ 1) z]
    -- Compute the marginalized sum from `hrep`:
    have hRHS : (∑ mid : Fin (n - 1) → Bool,
          if mid k0 = mid₃ 0 ∧ mid k1 = mid₃ 1 ∧ mid k2 = z then ∑ y : Bool, P x mid y else 0) =
        ∑ lam : (∀ i : Fin n, Λ i),
          (∏ i : Fin n, μ i (lam i)) * pL x (lam i0) *
          pM k0 (mid₃ 0) (lam i0) (lam i1) *
          pM k1 (mid₃ 1) (lam i1) (lam i2) *
          pM k2 z (lam i2) (lam i3) := by
      have h1 : ∀ mid : Fin (n - 1) → Bool,
          (∑ y : Bool, P x mid y) =
          ∑ lam : (∀ i : Fin n, Λ i),
            (∏ i : Fin n, μ i (lam i)) * pL x (lam i0) *
            (∏ k : Fin (n - 1), pM k (mid k) (lam ⟨k.val, by omega⟩) (lam ⟨k.val + 1, by omega⟩)) := by
        intro mid
        simp_rw [hrep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun lam _ => ?_
        rw [← Finset.mul_sum, hpR1, mul_one]
      simp_rw [h1]
      rw [← Finset.sum_filter, Finset.sum_comm]
      refine Finset.sum_congr rfl fun lam _ => ?_
      -- Summing `∏ k, pM k (mid k) ...` over all `mid` with `mid k0 = a, mid k1 = b, mid k2 = z`
      -- equals `pM k0 a * pM k1 b * pM k2 z` because every `k ≥ 3` sums to `1`!
      rw [← Finset.mul_sum]
      have hprod_sum :
          (∑ mid ∈ Finset.univ.filter (fun mid : Fin (n - 1) → Bool =>
              mid k0 = mid₃ 0 ∧ mid k1 = mid₃ 1 ∧ mid k2 = z),
            ∏ k : Fin (n - 1), pM k (mid k) (lam ⟨k.val, by omega⟩) (lam ⟨k.val + 1, by omega⟩)) =
          pM k0 (mid₃ 0) (lam i0) (lam i1) *
          pM k1 (mid₃ 1) (lam i1) (lam i2) *
          pM k2 z (lam i2) (lam i3) := by
        let e : (Fin (n - 4) → Bool) → (Fin (n - 1) → Bool) := fun g i =>
          if h0 : i.val = 0 then mid₃ 0
          else if h1 : i.val = 1 then mid₃ 1
          else if h2 : i.val = 2 then z
          else g ⟨i.val - 3, by omega⟩
        have hbij : (∑ mid ∈ Finset.univ.filter (fun mid : Fin (n - 1) → Bool =>
              mid k0 = mid₃ 0 ∧ mid k1 = mid₃ 1 ∧ mid k2 = z),
            ∏ k : Fin (n - 1), pM k (mid k) (lam ⟨k.val, by omega⟩) (lam ⟨k.val + 1, by omega⟩)) =
            ∑ g : (Fin (n - 4) → Bool),
              (pM k0 (mid₃ 0) (lam i0) (lam i1) * pM k1 (mid₃ 1) (lam i1) (lam i2) * pM k2 z (lam i2) (lam i3)) *
              (∏ j : Fin (n - 4), pM ⟨j.val + 3, by omega⟩ (g j) (lam ⟨j.val + 3, by omega⟩) (lam ⟨j.val + 4, by omega⟩)) := by
          symm
          refine Finset.sum_bij (fun g _ => e g)
            (fun g _ => by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by simp [e, k0, k1, k2]⟩)
            (fun g₁ _ g₂ _ heq => by
              funext j; have := congrFun heq ⟨j.val + 3, by omega⟩; simpa [e] using this)
            (fun mid hmid => by
              have hc := (Finset.mem_filter.mp hmid).2
              refine ⟨fun j => mid ⟨j.val + 3, by omega⟩, Finset.mem_univ _, ?_⟩
              funext i; dsimp only [e]; split_ifs with h0 h1 h2
              · rw [show i = k0 from Fin.ext h0]; exact hc.1.symm
              · rw [show i = k1 from Fin.ext h1]; exact hc.2.1.symm
              · rw [show i = k2 from Fin.ext h2]; exact hc.2.2.symm
              · congr 1; exact Fin.ext (by dsimp; omega))
            (fun g _ => ?_)
          let f : Fin (n - 1) → ℝ := fun k =>
            pM k (e g k) (lam ⟨k.val, by omega⟩) (lam ⟨k.val + 1, by omega⟩)
          have h0 := Finset.mul_prod_erase (Finset.univ : Finset (Fin (n - 1))) f (Finset.mem_univ k0)
          have hk1_mem : k1 ∈ (Finset.univ : Finset (Fin (n - 1))).erase k0 :=
            Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [k0, k1] at this, Finset.mem_univ k1⟩
          have h1 := Finset.mul_prod_erase _ f hk1_mem
          have hk2_mem : k2 ∈ ((Finset.univ : Finset (Fin (n - 1))).erase k0).erase k1 :=
            Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [k1, k2] at this,
              Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [k0, k2] at this,
                Finset.mem_univ k2⟩⟩
          have h2 := Finset.mul_prod_erase _ f hk2_mem
          have hrest : (∏ k ∈ (((Finset.univ : Finset (Fin (n - 1))).erase k0).erase k1).erase k2, f k) =
              ∏ j : Fin (n - 4), pM ⟨j.val + 3, by omega⟩ (g j) (lam ⟨j.val + 3, by omega⟩) (lam ⟨j.val + 4, by omega⟩) := by
            symm
            refine Finset.prod_bij (fun j _ => ⟨j.val + 3, by omega⟩)
              (fun j _ => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true]
                refine ⟨fun h => by have := congrArg Fin.val h; simp [k2] at this,
                  fun h => by have := congrArg Fin.val h; simp [k1] at this,
                  fun h => by have := congrArg Fin.val h; simp [k0] at this⟩)
              (fun j₁ _ j₂ _ heq => Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
              (fun k hk => by
                simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
                have hne2 : k.val ≠ 2 := fun h => hk.1 (Fin.ext h)
                have hne1 : k.val ≠ 1 := fun h => hk.2.1 (Fin.ext h)
                have hne0 : k.val ≠ 0 := fun h => hk.2.2 (Fin.ext h)
                exact ⟨⟨k.val - 3, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
              (fun j _ => by
                simp only [f, e]
                have h1' : ¬ j.val + 3 = 1 := by omega
                have h2' : ¬ j.val + 3 = 2 := by omega
                simp [h1', h2'])
          have hf0 : f k0 = pM k0 (mid₃ 0) (lam i0) (lam i1) := by simp [f, e, k0, i0, i1]
          have hf1 : f k1 = pM k1 (mid₃ 1) (lam i1) (lam i2) := by simp [f, e, k1, i1, i2]
          have hf2 : f k2 = pM k2 z (lam i2) (lam i3) := by simp [f, e, k2, i2, i3]
          rw [← h0, ← h1, ← h2, hrest, hf0, hf1, hf2]
          ring
        rw [hbij, ← Finset.mul_sum,
          ← Fintype.prod_sum (fun (j : Fin (n - 4)) (b : Bool) =>
            pM ⟨j.val + 3, by omega⟩ b (lam ⟨j.val + 3, by omega⟩) (lam ⟨j.val + 4, by omega⟩))]
        have h1s : (∏ j : Fin (n - 4), ∑ b : Bool,
            pM ⟨j.val + 3, by omega⟩ b (lam ⟨j.val + 3, by omega⟩) (lam ⟨j.val + 4, by omega⟩)) = 1 :=
          Finset.prod_eq_one fun j _ => hpM1 ⟨j.val + 3, by omega⟩ _ _
        rw [h1s, mul_one]
      rw [hprod_sum]
      ring
    rw [hRHS]
    have hcast : ∀ (f : ∀ i : Fin n, Λ i) {a b : Fin n} (h : a = b), h ▸ f a = f b := by
      intro f a b h; subst h; rfl
    let splitEquiv : (∀ i : Fin n, Λ i) ≃ (∀ j : Fin 3, Λ₃ j) × Λ i3 × (∀ r : Fin (n - 4), Λ ⟨r.val + 4, by omega⟩) :=
      { toFun := fun f => (fun j => f ⟨j.val, by omega⟩, f i3, fun r => f ⟨r.val + 4, by omega⟩)
        invFun := fun p i =>
          if h0 : i.val < 3 then p.1 ⟨i.val, h0⟩
          else if h3' : i.val = 3 then (show i3 = i from Fin.ext h3'.symm) ▸ p.2.1
          else (show ⟨(i.val - 4) + 4, by omega⟩ = i from Fin.ext (by dsimp; omega)) ▸ p.2.2 ⟨i.val - 4, by omega⟩
        left_inv := fun f => by
          funext i; dsimp only
          split_ifs with h0 h3'
          · rfl
          · exact hcast f (Fin.ext h3'.symm)
          · exact hcast f (Fin.ext (by dsimp; omega))
        right_inv := fun ⟨p1, p2, p3⟩ => by
          refine Prod.ext (by funext j; simp [j.isLt]) (Prod.ext ?_ ?_)
          · simp [i3]
          · funext r
            have h1 : ¬ r.val + 4 < 3 := by omega
            have h2 : ¬ r.val + 4 = 3 := by omega
            simp only [h1, ↓reduceDIte, h2]
            have hcast' : ∀ {a b : Fin (n - 4)} (ha : (⟨a.val + 4, by omega⟩ : Fin n) = ⟨b.val + 4, by omega⟩),
                ha ▸ p3 a = p3 b := by
              intro a b ha
              have hab : a = b := Fin.ext (by have := congrArg Fin.val ha; simp at this; omega)
              subst hab; rfl
            exact hcast' (a := ⟨r.val + 4 - 4, by omega⟩) (b := r) (Fin.ext (by dsimp; omega)) }
    rw [Fintype.sum_equiv splitEquiv _ (fun p =>
        ((∏ j : Fin 3, μ₃ j (p.1 j)) * pL x (p.1 0) *
          (∏ k : Fin 2, pM₃ k (![mid₃ 0, mid₃ 1] k) (p.1 ⟨k.val, by omega⟩) (p.1 ⟨k.val + 1, by omega⟩)) *
          (μ i3 p.2.1 * pM k2 z (p.1 2) p.2.1)) *
        (∏ r : Fin (n - 4), μ ⟨r.val + 4, by omega⟩ (p.2.2 r))) fun lam => ?_]
    · rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun lam₃ _ => ?_
      rw [Fintype.sum_prod_type]
      simp_rw [← Finset.mul_sum,
        ← Fintype.prod_sum (fun (r : Fin (n - 4)) (l : Λ ⟨r.val + 4, by omega⟩) =>
          μ ⟨r.val + 4, by omega⟩ l)]
      have htail : (∏ r : Fin (n - 4), ∑ l : Λ ⟨r.val + 4, by omega⟩, μ ⟨r.val + 4, by omega⟩ l) = 1 :=
        Finset.prod_eq_one fun r _ => hμ1 ⟨r.val + 4, by omega⟩
      simp_rw [htail, mul_one, ← Finset.mul_sum]
      rfl
    · have hprod_split : (∏ i : Fin n, μ i (lam i)) =
          (∏ j : Fin 3, μ₃ j (lam ⟨j.val, by omega⟩)) * μ i3 (lam i3) *
          (∏ r : Fin (n - 4), μ ⟨r.val + 4, by omega⟩ (lam ⟨r.val + 4, by omega⟩)) := by
        let g : Fin n → ℝ := fun i => μ i (lam i)
        have h0 := Finset.mul_prod_erase (Finset.univ : Finset (Fin n)) g (Finset.mem_univ i0)
        have hi1 : i1 ∈ (Finset.univ : Finset (Fin n)).erase i0 :=
          Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0, i1] at this, Finset.mem_univ i1⟩
        have h1 := Finset.mul_prod_erase _ g hi1
        have hi2 : i2 ∈ ((Finset.univ : Finset (Fin n)).erase i0).erase i1 :=
          Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i1, i2] at this,
            Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0, i2] at this, Finset.mem_univ i2⟩⟩
        have h2 := Finset.mul_prod_erase _ g hi2
        have hi3 : i3 ∈ (((Finset.univ : Finset (Fin n)).erase i0).erase i1).erase i2 :=
          Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i2, i3] at this,
            Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i1, i3] at this,
              Finset.mem_erase.mpr ⟨by intro h; have := congrArg Fin.val h; simp [i0, i3] at this, Finset.mem_univ i3⟩⟩⟩
        have h3' := Finset.mul_prod_erase _ g hi3
        have hrest : (∏ i ∈ ((((Finset.univ : Finset (Fin n)).erase i0).erase i1).erase i2).erase i3, g i) =
            ∏ r : Fin (n - 4), μ ⟨r.val + 4, by omega⟩ (lam ⟨r.val + 4, by omega⟩) := by
          symm
          refine Finset.prod_bij (fun r _ => ⟨r.val + 4, by omega⟩)
            (fun r _ => by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true]
              refine ⟨fun h => by have := congrArg Fin.val h; simp [i3] at this,
                fun h => by have := congrArg Fin.val h; simp [i2] at this,
                fun h => by have := congrArg Fin.val h; simp [i1] at this,
                fun h => by have := congrArg Fin.val h; simp [i0] at this⟩)
            (fun r₁ _ r₂ _ heq => Fin.ext (by have := congrArg Fin.val heq; simp at this; omega))
            (fun i hi => by
              simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hi
              have hne3 : i.val ≠ 3 := fun h => hi.1 (Fin.ext h)
              have hne2 : i.val ≠ 2 := fun h => hi.2.1 (Fin.ext h)
              have hne1 : i.val ≠ 1 := fun h => hi.2.2.1 (Fin.ext h)
              have hne0 : i.val ≠ 0 := fun h => hi.2.2.2 (Fin.ext h)
              exact ⟨⟨i.val - 4, by omega⟩, Finset.mem_univ _, Fin.ext (by dsimp; omega)⟩)
            (fun r _ => rfl)
        rw [← h0, ← h1, ← h2, ← h3', hrest, Fin.prod_univ_three]
        change g i0 * (g i1 * (g i2 * (g i3 * _))) = (g i0 * g i1 * g i2) * g i3 * _
        ring
      rw [hprod_split]
      change ((∏ j : Fin 3, μ₃ j (lam ⟨j.val, by omega⟩)) * μ i3 (lam i3) *
          (∏ r : Fin (n - 4), μ ⟨r.val + 4, by omega⟩ (lam ⟨r.val + 4, by omega⟩))) *
          pL x (lam i0) * pM k0 (mid₃ 0) (lam i0) (lam i1) *
          pM k1 (mid₃ 1) (lam i1) (lam i2) * pM k2 z (lam i2) (lam i3) =
        ((∏ j : Fin 3, μ₃ j (lam ⟨j.val, by omega⟩)) * pL x (lam i0) *
          (∏ k : Fin 2, pM₃ k (![mid₃ 0, mid₃ 1] k)
            (lam ⟨(⟨k.val, by omega⟩ : Fin 3).val, by omega⟩)
            (lam ⟨(⟨k.val + 1, by omega⟩ : Fin 3).val, by omega⟩)) *
          (μ i3 (lam i3) * pM k2 z (lam i2) (lam i3))) *
          (∏ r : Fin (n - 4), μ ⟨r.val + 4, by omega⟩ (lam ⟨r.val + 4, by omega⟩))
      have hpm2 : (∏ k : Fin 2, pM₃ k (![mid₃ 0, mid₃ 1] k)
          (lam ⟨(⟨k.val, by omega⟩ : Fin 3).val, by omega⟩)
          (lam ⟨(⟨k.val + 1, by omega⟩ : Fin 3).val, by omega⟩)) =
          pM k0 (mid₃ 0) (lam i0) (lam i1) * pM k1 (mid₃ 1) (lam i1) (lam i2) := by
        rw [Fin.prod_univ_two]; rfl
      rw [hpm2]
      ring

end

end QatlibQuantumInformation.Papers.NetIncompat25
