module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Higher entropic uncertainty relations for anti-commuting observables (Wehner–Winter 2008)

Formalization of:
Stephanie Wehner and Andreas Winter,
*Higher entropic uncertainty relations for anti-commuting observables*,
arXiv:0710.1185v2 (2008; J. Math. Phys. 49, 062105).

## Main results formalized

1. **Clifford anti-commuting observable families & Jordan–Wigner construction (Sec. II, Eq. 1)**:
   - `AntiCommFamily d K`: `K` Hermitian involutions `Γ₀, …, Γ_{K-1}` on finite-dimensional
     Hilbert space `d` satisfying `{Γ_j, Γ_k} = 2 δ_{jk} I`.
   - `jordanWignerFamily n`: explicit recursive Jordan–Wigner construction of `2n + 1` pairwise
     anti-commuting binary observables on `n` qubits (dimension `2^n`), including the
     pseudo-scalar generator `Γ₀`.
2. **Lemma 1 & Lemma 2 (Bloch-ball generalization, Eqs. 2–3)**:
   - `sum_sq_bias_le_one` (Lemma 2): for any quantum state `ρ : MState d` and any anti-commuting
     family `Γ`, `∑ j, (Tr(ρ Γ_j))² ≤ 1`.
   - `stateOfBias` & `projectState` (Lemma 1): for `K ≥ 2`, `σ(g) = (1/d)(I + ∑ g_j Γ_j)` is a
     valid `MState d` if and only if `∑ g_j² ≤ 1`, and the projection map `P(ρ) = σ(bias Γ ρ)`
     maps states to states while preserving all observable expectations `Tr(P(ρ) Γ_j) = Tr(ρ Γ_j)`.
3. **Theorem 3 (Optimal collision-entropy EUR & large-`K` asymptotics)**:
   - `theorem3_collision_entropy_ur`: `(1/K) ∑ H₂(Γ_j | ρ) ≥ 1 - log₂(1 + 1/K)`.
   - `theorem3_collision_entropy_tight`: attained with equality at uniform biases `g_j = 1/√K`.
   - `theorem3_collision_entropy_asymptotic_bounds` & `theorem3_collision_entropy_asymptotic_tendsto`:
     explicit two-sided finite-`K` bounds
     `1 - (log₂ e)/K ≤ 1 - log₂(1 + 1/K) ≤ 1 - (log₂ e)/(K + 1)` and exact asymptotic limit
     `K · (1 - (1 - log₂(1 + 1/K))) → log₂ e = 1 / ln 2` as `K → ∞`.
4. **Theorem 4 (Optimal Shannon-entropy EUR & Appendix concavity lemma)**:
   - `concaveOn_shannonOfSq` (Appendix): `f(t) = H_bin((1 + √t)/2)` is concave on `[0, 1]`.
   - `theorem4_shannon_entropy_ur`: `(1/K) ∑ H(Γ_j | ρ) ≥ 1 - 1/K`.
   - `theorem4_shannon_entropy_tight`: attained with equality on an eigenstate (`g₀ = 1, g_{j>0} = 0`).
5. **Min-entropy `H_∞` uncertainty relation (p. 4)**:
   - `min_entropy_ur` and `min_entropy_tight`: `(1/K) ∑ H_∞(Γ_j | ρ) ≥ 1 - log₂(1 + 1/√K)`,
     attained at `g_j = 1/√K`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.AntiCommEUR08

open scoped BigOperators Matrix ComplexOrder HermitianMat MState

section AntiCommutingStructure

/-- A family of `K` pairwise anti-commuting Hermitian involutions (`{Γ_j, Γ_k} = 2 δ_{jk} I`)
representing binary `±1`-valued observables on finite-dimensional Hilbert space `d`. -/
structure AntiCommFamily (d : Type) [Fintype d] [DecidableEq d] (K : ℕ) where
  op : Fin K → HermitianMat d ℂ
  op_sq : ∀ j, (op j).mat * (op j).mat = 1
  anticomm : ∀ i j, i ≠ j → (op i).mat * (op j).mat + (op j).mat * (op i).mat = 0

variable {d : Type} [Fintype d] [DecidableEq d] {K : ℕ}

/-- Real linear combination `A(g) = ∑ j, g j • Γ j` of an anti-commuting family. -/
def linearComb (Γ : AntiCommFamily d K) (g : Fin K → ℝ) : HermitianMat d ℂ :=
  ∑ j : Fin K, g j • Γ.op j

omit [Fintype d] [DecidableEq d] in
private lemma hermitian_smul_mat (c : ℝ) (A : HermitianMat d ℂ) :
    (c • A).mat = (c : ℂ) • A.mat := by
  ext x y
  simp [Complex.real_smul]

private lemma linearComb_mat (Γ : AntiCommFamily d K) (g : Fin K → ℝ) :
    (linearComb Γ g).mat = ∑ j : Fin K, (g j : ℂ) • (Γ.op j).mat := by
  unfold linearComb
  have h : ∀ (s : Finset (Fin K)),
      (∑ j ∈ s, g j • Γ.op j).mat = ∑ j ∈ s, (g j : ℂ) • (Γ.op j).mat := by
    intro s
    induction s using Finset.cons_induction with
    | empty => rfl
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      change (g a • Γ.op a).mat + (∑ j ∈ s, g j • Γ.op j).mat = _
      rw [hermitian_smul_mat, ih]
  exact h Finset.univ

/-- Key Clifford-algebra identity: `(∑ g_j Γ_j)² = (∑ g_j²) I`. -/
theorem linearComb_sq (Γ : AntiCommFamily d K) (g : Fin K → ℝ) :
    (linearComb Γ g).mat * (linearComb Γ g).mat =
      ((∑ j : Fin K, g j ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
  rw [linearComb_mat, Finset.sum_mul]
  have hterm : ∀ i : Fin K,
      ((g i : ℂ) • (Γ.op i).mat) * (∑ j : Fin K, (g j : ℂ) • (Γ.op j).mat) =
        ∑ j : Fin K, ((g i * g j : ℝ) : ℂ) • ((Γ.op i).mat * (Γ.op j).mat) := by
    intro i
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Complex.ofReal_mul]
  simp_rw [hterm]
  have hdiag :
      ∑ i : Fin K, ∑ j : Fin K, ((g i * g j : ℝ) : ℂ) • ((Γ.op i).mat * (Γ.op j).mat) =
        (∑ i : Fin K, ((g i ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ)) +
          ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
            ((g i * g j : ℝ) : ℂ) • ((Γ.op i).mat * (Γ.op j).mat) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i), Γ.op_sq i, sq]
  rw [hdiag]
  have hoff :
      ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
        ((g i * g j : ℝ) : ℂ) • ((Γ.op i).mat * (Γ.op j).mat) = 0 := by
    have htwice :
        (2 : ℂ) • (∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
          ((g i * g j : ℝ) : ℂ) • ((Γ.op i).mat * (Γ.op j).mat)) = 0 := by
      have hswap :
          ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
            ((g i * g j : ℝ) : ℂ) • ((Γ.op i).mat * (Γ.op j).mat) =
          ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
            ((g i * g j : ℝ) : ℂ) • ((Γ.op j).mat * (Γ.op i).mat) := by
        have hL :
            ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
              ((g i * g j : ℝ) : ℂ) • ((Γ.op i).mat * (Γ.op j).mat) =
            ∑ i : Fin K, ∑ j : Fin K,
              if i ≠ j then ((g i * g j : ℝ) : ℂ) • ((Γ.op i).mat * (Γ.op j).mat) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp [ne_comm]
        have hR :
            ∑ i : Fin K, ∑ j ∈ Finset.univ.erase i,
              ((g i * g j : ℝ) : ℂ) • ((Γ.op j).mat * (Γ.op i).mat) =
            ∑ i : Fin K, ∑ j : Fin K,
              if i ≠ j then ((g i * g j : ℝ) : ℂ) • ((Γ.op j).mat * (Γ.op i).mat) else 0 := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp [ne_comm]
        rw [hL, hR, Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        by_cases hij : i = j
        · simp [hij]
        · have hji : j ≠ i := Ne.symm hij
          simp [hij, hji, mul_comm]
      rw [two_smul]
      conv_lhs => rhs; rw [hswap]
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun j hj => ?_
      have hij : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      rw [← smul_add, Γ.anticomm i j hij, smul_zero]
    exact (smul_eq_zero.mp htwice).resolve_left two_ne_zero
  rw [hoff, add_zero, ← Finset.sum_smul, Complex.ofReal_sum]

/-- When `K ≥ 2`, every anti-commuting involution `Γ_j` is traceless (`Tr(Γ_j) = 0`). -/
theorem trace_op_eq_zero (Γ : AntiCommFamily d K) (hK : 2 ≤ K) (j : Fin K) :
    Matrix.trace (Γ.op j).mat = 0 := by
  obtain ⟨k, hjk⟩ : ∃ k : Fin K, j ≠ k := by
    by_cases hj : j.val = 0
    · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
      have : j.val = 1 := congrArg Fin.val h
      omega
    · refine ⟨⟨0, by omega⟩, fun h => hj (congrArg Fin.val h)⟩
  have hanti : (Γ.op j).mat * (Γ.op k).mat = -((Γ.op k).mat * (Γ.op j).mat) :=
    eq_neg_of_add_eq_zero_left (Γ.anticomm j k hjk)
  have htr : Matrix.trace (Γ.op j).mat = -Matrix.trace (Γ.op j).mat := by
    calc
      Matrix.trace (Γ.op j).mat
        = Matrix.trace ((Γ.op j).mat * ((Γ.op k).mat * (Γ.op k).mat)) := by
            rw [Γ.op_sq k, Matrix.mul_one]
      _ = Matrix.trace (((Γ.op j).mat * (Γ.op k).mat) * (Γ.op k).mat) := by
            rw [Matrix.mul_assoc]
      _ = Matrix.trace ((-((Γ.op k).mat * (Γ.op j).mat)) * (Γ.op k).mat) := by
            rw [hanti]
      _ = -Matrix.trace ((Γ.op k).mat * ((Γ.op j).mat * (Γ.op k).mat)) := by
            rw [Matrix.neg_mul, Matrix.trace_neg, Matrix.mul_assoc]
      _ = -Matrix.trace (((Γ.op j).mat * (Γ.op k).mat) * (Γ.op k).mat) := by
            rw [Matrix.trace_mul_comm]
      _ = -Matrix.trace (Γ.op j).mat := by
            rw [Matrix.mul_assoc, Γ.op_sq k, Matrix.mul_one]
  have h2 : (2 : ℂ) * Matrix.trace (Γ.op j).mat = 0 := by
    rw [two_mul]
    conv_lhs => rhs; rw [htr]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Distinct anti-commuting observables are Hilbert–Schmidt orthogonal (`Tr(Γ_i Γ_j) = 0`). -/
theorem trace_op_mul_op_eq_zero (Γ : AntiCommFamily d K) {i j : Fin K} (hij : i ≠ j) :
    Matrix.trace ((Γ.op i).mat * (Γ.op j).mat) = 0 := by
  have hanti : (Γ.op i).mat * (Γ.op j).mat = -((Γ.op j).mat * (Γ.op i).mat) :=
    eq_neg_of_add_eq_zero_left (Γ.anticomm i j hij)
  have htr : Matrix.trace ((Γ.op i).mat * (Γ.op j).mat) =
      -Matrix.trace ((Γ.op i).mat * (Γ.op j).mat) := by
    calc
      Matrix.trace ((Γ.op i).mat * (Γ.op j).mat)
        = Matrix.trace (-((Γ.op j).mat * (Γ.op i).mat)) := by rw [hanti]
      _ = -Matrix.trace ((Γ.op j).mat * (Γ.op i).mat) := Matrix.trace_neg _
      _ = -Matrix.trace ((Γ.op i).mat * (Γ.op j).mat) := by rw [Matrix.trace_mul_comm]
  have h2 : (2 : ℂ) * Matrix.trace ((Γ.op i).mat * (Γ.op j).mat) = 0 := by
    rw [two_mul]
    conv_lhs => rhs; rw [htr]
    exact add_neg_cancel _
  exact (mul_eq_zero.mp h2).resolve_left two_ne_zero

/-- Spectral eigenprojectors `Γ_j^b = (I + (-1)^b Γ_j) / 2` for `b ∈ {false (+1), true (-1)}`. -/
def eigProj (Γ : AntiCommFamily d K) (j : Fin K) (b : Bool) : HermitianMat d ℂ :=
  (1 / 2 : ℝ) • ((1 : HermitianMat d ℂ) + (if b then (-1 : ℝ) else 1) • Γ.op j)

private lemma eigProj_mat (Γ : AntiCommFamily d K) (j : Fin K) (b : Bool) :
    (eigProj Γ j b).mat =
      ((1 / 2 : ℝ) : ℂ) • ((1 : Matrix d d ℂ) +
        ((if b then (-1 : ℝ) else 1 : ℝ) : ℂ) • (Γ.op j).mat) := by
  unfold eigProj
  rw [hermitian_smul_mat]
  congr 1

theorem eigProj_sq (Γ : AntiCommFamily d K) (j : Fin K) (b : Bool) :
    (eigProj Γ j b).mat * (eigProj Γ j b).mat = (eigProj Γ j b).mat := by
  rw [eigProj_mat, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  cases b
  · simp only [Bool.false_eq_true, ↓reduceIte, Complex.ofReal_one, one_smul]
    rw [add_mul, mul_add, mul_add, Matrix.one_mul, Matrix.mul_one, Γ.op_sq j]
    ext x y; simp; ring
  · simp only [↓reduceIte, Complex.ofReal_neg, Complex.ofReal_one, neg_smul, one_smul]
    rw [add_mul, mul_add, mul_add]
    simp only [Matrix.one_mul, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg, Γ.op_sq j]
    ext x y; simp; ring

theorem eigProj_add (Γ : AntiCommFamily d K) (j : Fin K) :
    eigProj Γ j false + eigProj Γ j true = 1 := by
  apply Subtype.ext
  change (eigProj Γ j false).mat + (eigProj Γ j true).mat = (1 : Matrix d d ℂ)
  rw [eigProj_mat, eigProj_mat]
  ext x y
  simp only [Bool.false_eq_true, ↓reduceIte, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
    Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat]
  ring

theorem eigProj_posSemidef (Γ : AntiCommFamily d K) (j : Fin K) (b : Bool) :
    (eigProj Γ j b).mat.PosSemidef := by
  have hsq : (eigProj Γ j b).matᴴ * (eigProj Γ j b).mat = (eigProj Γ j b).mat := by
    rw [(eigProj Γ j b).H.eq, eigProj_sq]
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- Bias `g_j = Tr(ρ Γ_j) ∈ ℝ` of the binary observable `Γ_j` in state `ρ`. -/
def bias (Γ : AntiCommFamily d K) (ρ : MState d) (j : Fin K) : ℝ :=
  (Matrix.trace (ρ.M.mat * (Γ.op j).mat)).re

/-- Measurement outcome probability `Pr(Γ_j = ±1 | ρ) = Tr(ρ Γ_j^b)`. -/
def measProb (Γ : AntiCommFamily d K) (ρ : MState d) (j : Fin K) (b : Bool) : ℝ :=
  (Matrix.trace (ρ.M.mat * (eigProj Γ j b).mat)).re

theorem measProb_eq_bias (Γ : AntiCommFamily d K) (ρ : MState d) (j : Fin K) (b : Bool) :
    measProb Γ ρ j b = (1 + (if b then (-1 : ℝ) else 1) * bias Γ ρ j) / 2 := by
  have htr1 : Matrix.trace (ρ.M.mat * (1 : Matrix d d ℂ)) = 1 := by
    rw [Matrix.mul_one]
    exact ρ.tr'
  unfold measProb bias
  rw [eigProj_mat, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_smul, Matrix.trace_smul,
    Matrix.trace_add, Matrix.trace_smul, htr1]
  cases b <;> simp [Complex.add_re, Complex.mul_re] <;> ring

omit [DecidableEq d] in
private lemma trace_posSemidef_mul_posSemidef_nonneg {A B : Matrix d d ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) : 0 ≤ (Matrix.trace (A * B)).re := by
  let HA : HermitianMat d ℂ := ⟨A, hA.isHermitian⟩
  let HB : HermitianMat d ℂ := ⟨B, hB.isHermitian⟩
  have hA0 : (0 : HermitianMat d ℂ) ≤ HA := HermitianMat.zero_le_iff.mpr hA
  have hB0 : (0 : HermitianMat d ℂ) ≤ HB := HermitianMat.zero_le_iff.mpr hB
  have h0 := HermitianMat.inner_ge_zero hA0 hB0
  rw [HermitianMat.inner_eq_re_trace] at h0
  exact h0

/-- **Lemma 2 (Wehner–Winter 2008)**: For any quantum state `ρ` and any `K` pairwise
anti-commuting binary observables `Γ`, `∑ j, (Tr(ρ Γ_j))² ≤ 1`. -/
theorem sum_sq_bias_le_one (Γ : AntiCommFamily d K) (ρ : MState d) :
    ∑ j : Fin K, bias Γ ρ j ^ 2 ≤ 1 := by
  set g : Fin K → ℝ := bias Γ ρ
  set S : ℝ := ∑ j : Fin K, g j ^ 2
  set A : HermitianMat d ℂ := linearComb Γ g
  set M : HermitianMat d ℂ := A - S • (1 : HermitianMat d ℂ)
  have hMsq : (M.mat * M.mat).PosSemidef := by
    simpa [M.H.eq] using Matrix.posSemidef_conjTranspose_mul_self M.mat
  have hρpsd : ρ.M.mat.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg
  have hnonneg : 0 ≤ (Matrix.trace (ρ.M.mat * (M.mat * M.mat))).re :=
    trace_posSemidef_mul_posSemidef_nonneg hρpsd hMsq
  have hM_mat : M.mat = A.mat - (S : ℂ) • (1 : Matrix d d ℂ) := by
    change A.mat - (S • (1 : HermitianMat d ℂ)).mat = _
    rw [hermitian_smul_mat]
    rfl
  have hMsq_eq : M.mat * M.mat =
      ((S + S ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) - ((2 * S : ℝ) : ℂ) • A.mat := by
    have hAsq : A.mat * A.mat = (S : ℂ) • (1 : Matrix d d ℂ) := linearComb_sq Γ g
    rw [hM_mat, sub_mul, mul_sub, mul_sub, hAsq]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext x y
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_mul, Complex.ofReal_ofNat]
    ring
  have htrA : (Matrix.trace (ρ.M.mat * A.mat)).re = S := by
    rw [linearComb_mat, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul]
    simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, g, bias, sq]
  have htr1 : (Matrix.trace (ρ.M.mat * (1 : Matrix d d ℂ))).re = 1 := by
    rw [Matrix.mul_one]
    have htrC : Matrix.trace ρ.M.mat = 1 := ρ.tr'
    rw [htrC, Complex.one_re]
  have hval : (Matrix.trace (ρ.M.mat * (M.mat * M.mat))).re = S - S ^ 2 := by
    rw [hMsq_eq, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
      Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul]
    simp only [Complex.sub_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, htr1, htrA]
    ring
  rw [hval] at hnonneg
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (g j)
  by_cases hSpos : S = 0
  · linarith
  · have hSgt : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hSpos)
    nlinarith

/-- Every bias `g_j = Tr(ρ Γ_j)` lies in `[-1, 1]`. -/
theorem abs_bias_le_one (Γ : AntiCommFamily d K) (ρ : MState d) (j : Fin K) :
    |bias Γ ρ j| ≤ 1 := by
  have hsq : bias Γ ρ j ^ 2 ≤ 1 := by
    calc
      bias Γ ρ j ^ 2 ≤ ∑ i : Fin K, bias Γ ρ i ^ 2 :=
        Finset.single_le_sum (fun i _ => sq_nonneg _) (Finset.mem_univ j)
      _ ≤ 1 := sum_sq_bias_le_one Γ ρ
  have h := Real.sqrt_le_sqrt hsq
  simpa [Real.sqrt_sq_eq_abs] using h

omit [Fintype d] [DecidableEq d] in
private lemma posSemidef_real_smul {c : ℝ} {M : Matrix d d ℂ} (hc : 0 ≤ c) (hM : M.PosSemidef) :
    ((c : ℂ) • M).PosSemidef := by
  have heq : (c : ℂ) • M = c • M := by
    ext x y; simp [Complex.real_smul]
  rw [heq]
  exact hM.smul hc

/-- **Lemma 1 (Converse direction)**: If `∑ g_j² ≤ 1`, then `I + ∑ g_j Γ_j` is positive semidefinite. -/
theorem one_add_linearComb_posSemidef (Γ : AntiCommFamily d K) (g : Fin K → ℝ)
    (hg : ∑ j : Fin K, g j ^ 2 ≤ 1) :
    ((1 : HermitianMat d ℂ) + linearComb Γ g).mat.PosSemidef := by
  set S : ℝ := ∑ j : Fin K, g j ^ 2
  set A : HermitianMat d ℂ := linearComb Γ g
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun j _ => sq_nonneg (g j)
  by_cases hS : S = 0
  · have hg0 : ∀ j : Fin K, g j = 0 := by
      have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (g j))).mp hS
      intro j
      exact sq_eq_zero_iff.mp (hall j (Finset.mem_univ j))
    have hA0 : A.mat = 0 := by
      rw [linearComb_mat]
      exact Finset.sum_eq_zero fun j _ => by simp [hg0 j]
    have h1 : ((1 : HermitianMat d ℂ) + A).mat = (1 : Matrix d d ℂ) := by
      change (1 : Matrix d d ℂ) + A.mat = 1
      rw [hA0, add_zero]
    rw [h1]
    exact Matrix.PosSemidef.one
  · have hSpos : 0 < S := lt_of_le_of_ne hS0 (Ne.symm hS)
    set r : ℝ := Real.sqrt S
    have hrpos : 0 < r := Real.sqrt_pos.mpr hSpos
    have hrle : r ≤ 1 := by
      simpa [r] using Real.sqrt_le_one.mpr hg
    have hrsq : r ^ 2 = S := Real.sq_sqrt hS0
    set B : HermitianMat d ℂ := r • (1 : HermitianMat d ℂ) + A
    have hdecomp : ((1 : HermitianMat d ℂ) + A).mat =
        ((1 - r : ℝ) : ℂ) • (1 : Matrix d d ℂ) + ((1 / (2 * r) : ℝ) : ℂ) • (B.mat * B.mat) := by
      have hBmat : B.mat = (r : ℂ) • (1 : Matrix d d ℂ) + A.mat := by
        change (r • (1 : HermitianMat d ℂ)).mat + A.mat = _
        rw [hermitian_smul_mat]
        rfl
      have hBsq : B.mat * B.mat = ((2 * r : ℝ) : ℂ) • ((r : ℂ) • (1 : Matrix d d ℂ) + A.mat) := by
        have hAsq : A.mat * A.mat = (S : ℂ) • (1 : Matrix d d ℂ) := linearComb_sq Γ g
        rw [hBmat, add_mul, mul_add, mul_add, hAsq]
        rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
        ext x y
        simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_mul,
          Complex.ofReal_ofNat]
        have hrsqC : (r : ℂ) * (r : ℂ) = (S : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hrsq]
        linear_combination -(1 : Matrix d d ℂ) x y * hrsqC
      rw [hBsq, smul_smul]
      have hcancel : ((1 / (2 * r) : ℝ) : ℂ) * ((2 * r : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, one_div_mul_cancel (by positivity), Complex.ofReal_one]
      rw [hcancel, one_smul]
      ext x y
      change (1 : Matrix d d ℂ) x y + A.mat x y = _
      simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, Complex.ofReal_sub,
        Complex.ofReal_one]
      ring
    rw [hdecomp]
    have h1 : (((1 - r : ℝ) : ℂ) • (1 : Matrix d d ℂ)).PosSemidef :=
      posSemidef_real_smul (by linarith) Matrix.PosSemidef.one
    have hBsq_psd : (B.mat * B.mat).PosSemidef := by
      simpa [B.H.eq] using Matrix.posSemidef_conjTranspose_mul_self B.mat
    have h2 : (((1 / (2 * r) : ℝ) : ℂ) • (B.mat * B.mat)).PosSemidef :=
      posSemidef_real_smul (by positivity) hBsq_psd
    exact h1.add h2

/-- Construct the quantum state `σ(g) = (1/d)(I + ∑ g_j Γ_j)` from any bias vector `g`
with `∑ g_j² ≤ 1` (Lemma 1). -/
def stateOfBias [Nonempty d] (Γ : AntiCommFamily d K) (hK : 2 ≤ K) (g : Fin K → ℝ)
    (hg : ∑ j : Fin K, g j ^ 2 ≤ 1) : MState d :=
  { M := ((1 / (Fintype.card d : ℝ)) : ℝ) • ((1 : HermitianMat d ℂ) + linearComb Γ g)
    nonneg := by
      apply HermitianMat.zero_le_iff.mpr
      rw [hermitian_smul_mat]
      exact posSemidef_real_smul (by positivity) (one_add_linearComb_posSemidef Γ g hg)
    tr := by
      have hdC : (Fintype.card d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
      have htrA : Matrix.trace (linearComb Γ g).mat = 0 := by
        rw [linearComb_mat, Matrix.trace_sum]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [Matrix.trace_smul, trace_op_eq_zero Γ hK j, smul_zero]
      have htrM : Matrix.trace (((1 / (Fintype.card d : ℝ)) : ℝ) •
          ((1 : HermitianMat d ℂ) + linearComb Γ g)).mat = 1 := by
        rw [hermitian_smul_mat]
        change Matrix.trace (((1 / (Fintype.card d : ℝ) : ℝ) : ℂ) •
          ((1 : Matrix d d ℂ) + (linearComb Γ g).mat)) = 1
        rw [Matrix.trace_smul, Matrix.trace_add, Matrix.trace_one, htrA, add_zero, smul_eq_mul,
          Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_natCast]
        field_simp [hdC]
      have hre : (Matrix.trace (((1 / (Fintype.card d : ℝ)) : ℝ) •
          ((1 : HermitianMat d ℂ) + linearComb Γ g)).mat).re = 1 := by
        rw [htrM, Complex.one_re]
      simpa [HermitianMat.trace_eq_re_trace] using hre }

/-- The state `σ(g)` reproduces every prescribed bias: `Tr(σ(g) Γ_j) = g_j`. -/
theorem bias_stateOfBias [Nonempty d] (Γ : AntiCommFamily d K) (hK : 2 ≤ K) (g : Fin K → ℝ)
    (hg : ∑ j : Fin K, g j ^ 2 ≤ 1) (j : Fin K) :
    bias Γ (stateOfBias Γ hK g hg) j = g j := by
  unfold bias stateOfBias
  dsimp only
  rw [hermitian_smul_mat]
  change (Matrix.trace ((((1 / (Fintype.card d : ℝ) : ℝ) : ℂ) •
    ((1 : Matrix d d ℂ) + (linearComb Γ g).mat)) * (Γ.op j).mat)).re = g j
  rw [Matrix.smul_mul, add_mul, Matrix.one_mul, linearComb_mat, Finset.sum_mul,
    Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, trace_op_eq_zero Γ hK j, zero_add]
  have hsum :
      ∑ i : Fin K, Matrix.trace (((g i : ℂ) • (Γ.op i).mat) * (Γ.op j).mat) =
        (g j : ℂ) * (Fintype.card d : ℂ) := by
    rw [Finset.sum_eq_single j]
    · rw [Matrix.smul_mul, Matrix.trace_smul, Γ.op_sq j, Matrix.trace_one, smul_eq_mul]
    · intro i _ hij
      rw [Matrix.smul_mul, Matrix.trace_smul, trace_op_mul_op_eq_zero Γ hij, smul_zero]
    · intro h; exact absurd (Finset.mem_univ j) h
  rw [hsum, smul_eq_mul]
  simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.natCast_re, Complex.natCast_im, mul_zero, zero_mul, sub_zero]
  have hd : (Fintype.card d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  field_simp [hd]

/-- **Lemma 1 (Forward direction)**: The linear map `P(ρ) = (1/d)(I + ∑ Tr(ρ Γ_j) Γ_j)` is
positive (maps every quantum state to a quantum state) and preserves all `Γ_j` expectations. -/
def projectState [Nonempty d] (Γ : AntiCommFamily d K) (hK : 2 ≤ K) (ρ : MState d) : MState d :=
  stateOfBias Γ hK (bias Γ ρ) (sum_sq_bias_le_one Γ ρ)

theorem bias_projectState [Nonempty d] (Γ : AntiCommFamily d K) (hK : 2 ≤ K)
    (ρ : MState d) (j : Fin K) :
    bias Γ (projectState Γ hK ρ) j = bias Γ ρ j :=
  bias_stateOfBias Γ hK (bias Γ ρ) (sum_sq_bias_le_one Γ ρ) j

end AntiCommutingStructure

section JordanWignerConstruction

/-- Pauli `X` matrix used in the recursive Jordan–Wigner construction. -/
def pauliXMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y` matrix used in the recursive Jordan–Wigner construction. -/
def pauliYMat : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `Z` matrix used in the recursive Jordan–Wigner construction. -/
def pauliZMat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

private lemma pauliX_herm : pauliXMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat]

private lemma pauliY_herm : pauliYMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliYMat]

private lemma pauliZ_herm : pauliZMat.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZMat]

private lemma pauliX_sq : pauliXMat * pauliXMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliY_sq : pauliYMat * pauliYMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliYMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliZ_sq : pauliZMat * pauliZMat = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZMat, Matrix.mul_apply, Fin.sum_univ_two]

private lemma pauliXY_anti : pauliXMat * pauliYMat + pauliYMat * pauliXMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat, pauliYMat]

private lemma pauliXZ_anti : pauliXMat * pauliZMat + pauliZMat * pauliXMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliXMat, pauliZMat]

private lemma pauliYZ_anti : pauliYMat * pauliZMat + pauliZMat * pauliYMat = 0 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliYMat, pauliZMat]

private lemma kronecker_isHermitian {α β : Type} [Fintype α] [Fintype β]
    {A : Matrix α α ℂ} {B : Matrix β β ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (Matrix.kroneckerMap (· * ·) A B).IsHermitian := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply, star_mul']
  have ha : star (A a₂ a₁) = A a₁ a₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq a₁) a₂
  have hb : star (B b₂ b₁) = B b₁ b₂ := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hB.eq b₁) b₂
  rw [ha, hb, mul_comm]

private lemma kronecker_mul {α β : Type} [Fintype α] [Fintype β]
    (A₁ A₂ : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    Matrix.kroneckerMap (· * ·) A₁ B₁ * Matrix.kroneckerMap (· * ·) A₂ B₂ =
      Matrix.kroneckerMap (· * ·) (A₁ * A₂) (B₁ * B₂) :=
  (Matrix.mul_kronecker_mul A₁ A₂ B₁ B₂).symm

private lemma kronecker_one {α β : Type} [DecidableEq α] [DecidableEq β] :
    Matrix.kroneckerMap (· * ·) (1 : Matrix α α ℂ) (1 : Matrix β β ℂ) = 1 :=
  Matrix.one_kronecker_one

private lemma kronecker_add_right {α β : Type} (A : Matrix α α ℂ) (B₁ B₂ : Matrix β β ℂ) :
    Matrix.kroneckerMap (· * ·) A B₁ + Matrix.kroneckerMap (· * ·) A B₂ =
      Matrix.kroneckerMap (· * ·) A (B₁ + B₂) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [mul_add]

private lemma kronecker_add_left {α β : Type} (A₁ A₂ : Matrix α α ℂ) (B : Matrix β β ℂ) :
    Matrix.kroneckerMap (· * ·) A₁ B + Matrix.kroneckerMap (· * ·) A₂ B =
      Matrix.kroneckerMap (· * ·) (A₁ + A₂) B := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp [add_mul]

/-- Recursively constructed `n`-qubit index type `QubitSpace n` of cardinality `2^n`. -/
def QubitSpace : ℕ → Type
  | 0 => Unit
  | n + 1 => QubitSpace n × Fin 2

instance instFintypeQubitSpace : ∀ n, Fintype (QubitSpace n)
  | 0 => inferInstanceAs (Fintype Unit)
  | n + 1 => @instFintypeProd (QubitSpace n) (Fin 2) (instFintypeQubitSpace n) inferInstance

instance instDecidableEqQubitSpace : ∀ n, DecidableEq (QubitSpace n)
  | 0 => inferInstanceAs (DecidableEq Unit)
  | n + 1 => @instDecidableEqProd (QubitSpace n) (Fin 2) (instDecidableEqQubitSpace n) inferInstance

instance instNonemptyQubitSpace : ∀ n, Nonempty (QubitSpace n)
  | 0 => ⟨()⟩
  | n + 1 => ⟨((instNonemptyQubitSpace n).some, 0)⟩

theorem card_qubitSpace (n : ℕ) : Fintype.card (QubitSpace n) = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change Fintype.card (QubitSpace n × Fin 2) = 2 ^ (n + 1)
    rw [Fintype.card_prod, ih, Fintype.card_fin, pow_succ]

/-- One recursive Jordan–Wigner doubling step lifting `m` anti-commuting observables on `d`
to `m + 2` anti-commuting observables on `d × Fin 2`. -/
def jordanWignerStep {d : Type} [Fintype d] [DecidableEq d] {m : ℕ}
    (prev : AntiCommFamily d m) :
    AntiCommFamily (d × Fin 2) (m + 2) where
  op j :=
    if h : j.val < m then
      ⟨Matrix.kroneckerMap (· * ·) (prev.op ⟨j.val, h⟩).mat pauliZMat, by
        exact kronecker_isHermitian (prev.op ⟨j.val, h⟩).H pauliZ_herm⟩
    else if j.val = m then
      ⟨Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat, by
        exact kronecker_isHermitian Matrix.isHermitian_one pauliX_herm⟩
    else
      ⟨Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat, by
        exact kronecker_isHermitian Matrix.isHermitian_one pauliY_herm⟩
  op_sq j := by
    by_cases h1 : j.val < m
    · simp only [h1, ↓reduceDIte]
      change Matrix.kroneckerMap (· * ·) (prev.op ⟨j.val, h1⟩).mat pauliZMat *
        Matrix.kroneckerMap (· * ·) (prev.op ⟨j.val, h1⟩).mat pauliZMat = 1
      rw [kronecker_mul, prev.op_sq ⟨j.val, h1⟩, pauliZ_sq, kronecker_one]
    · by_cases h2 : j.val = m
      · simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceIte]
        change Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat *
          Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat = 1
        rw [kronecker_mul, Matrix.one_mul, pauliX_sq, kronecker_one]
      · simp only [h1, ↓reduceDIte]
        simp only [h2, ↓reduceIte]
        change Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat *
          Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat = 1
        rw [kronecker_mul, Matrix.one_mul, pauliY_sq, kronecker_one]
  anticomm i j hij := by
    by_cases hi1 : i.val < m
    · by_cases hj1 : j.val < m
      · simp only [hi1, hj1, ↓reduceDIte]
        have hne : (⟨i.val, hi1⟩ : Fin m) ≠ ⟨j.val, hj1⟩ :=
          fun h => hij (Fin.ext (by simpa using congrArg Fin.val h))
        change Matrix.kroneckerMap (· * ·) (prev.op ⟨i.val, hi1⟩).mat pauliZMat *
            Matrix.kroneckerMap (· * ·) (prev.op ⟨j.val, hj1⟩).mat pauliZMat +
          Matrix.kroneckerMap (· * ·) (prev.op ⟨j.val, hj1⟩).mat pauliZMat *
            Matrix.kroneckerMap (· * ·) (prev.op ⟨i.val, hi1⟩).mat pauliZMat = 0
        rw [kronecker_mul, kronecker_mul, pauliZ_sq, kronecker_add_left, prev.anticomm _ _ hne]
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp
      · by_cases hj2 : j.val = m
        · simp only [hi1, hj1, ↓reduceDIte]
          simp only [hj2, ↓reduceIte]
          change Matrix.kroneckerMap (· * ·) (prev.op ⟨i.val, hi1⟩).mat pauliZMat *
              Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat +
            Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat *
              Matrix.kroneckerMap (· * ·) (prev.op ⟨i.val, hi1⟩).mat pauliZMat = 0
          rw [kronecker_mul, kronecker_mul, Matrix.mul_one, Matrix.one_mul, kronecker_add_right]
          have hZX : pauliZMat * pauliXMat + pauliXMat * pauliZMat = 0 := by
            rw [add_comm]; exact pauliXZ_anti
          rw [hZX]; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp
        · simp only [hi1, hj1, ↓reduceDIte]
          simp only [hj2, ↓reduceIte]
          change Matrix.kroneckerMap (· * ·) (prev.op ⟨i.val, hi1⟩).mat pauliZMat *
              Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat +
            Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat *
              Matrix.kroneckerMap (· * ·) (prev.op ⟨i.val, hi1⟩).mat pauliZMat = 0
          rw [kronecker_mul, kronecker_mul, Matrix.mul_one, Matrix.one_mul, kronecker_add_right]
          have hZY : pauliZMat * pauliYMat + pauliYMat * pauliZMat = 0 := by
            rw [add_comm]; exact pauliYZ_anti
          rw [hZY]; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp
    · by_cases hi2 : i.val = m
      · by_cases hj1 : j.val < m
        · simp only [hi1, hj1, ↓reduceDIte]
          simp only [hi2, ↓reduceIte]
          change Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat *
              Matrix.kroneckerMap (· * ·) (prev.op ⟨j.val, hj1⟩).mat pauliZMat +
            Matrix.kroneckerMap (· * ·) (prev.op ⟨j.val, hj1⟩).mat pauliZMat *
              Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat = 0
          rw [kronecker_mul, kronecker_mul, Matrix.one_mul, Matrix.mul_one, kronecker_add_right,
            pauliXZ_anti]
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp
        · by_cases hj2 : j.val = m
          · exact absurd (Fin.ext (by omega)) hij
          · simp only [hi1, hj1, ↓reduceDIte]
            simp only [hi2, hj2, ↓reduceIte]
            change Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat *
                Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat +
              Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat *
                Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat = 0
            rw [kronecker_mul, kronecker_mul, Matrix.one_mul, kronecker_add_right, pauliXY_anti]
            ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp
      · by_cases hj1 : j.val < m
        · simp only [hi1, hj1, ↓reduceDIte]
          simp only [hi2, ↓reduceIte]
          change Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat *
              Matrix.kroneckerMap (· * ·) (prev.op ⟨j.val, hj1⟩).mat pauliZMat +
            Matrix.kroneckerMap (· * ·) (prev.op ⟨j.val, hj1⟩).mat pauliZMat *
              Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat = 0
          rw [kronecker_mul, kronecker_mul, Matrix.one_mul, Matrix.mul_one, kronecker_add_right,
            pauliYZ_anti]
          ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp
        · by_cases hj2 : j.val = m
          · simp only [hi1, hj1, ↓reduceDIte]
            simp only [hi2, hj2, ↓reduceIte]
            change Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat *
                Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat +
              Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliXMat *
                Matrix.kroneckerMap (· * ·) (1 : Matrix d d ℂ) pauliYMat = 0
            rw [kronecker_mul, kronecker_mul, Matrix.one_mul, kronecker_add_right]
            have hYX : pauliYMat * pauliXMat + pauliXMat * pauliYMat = 0 := by
              rw [add_comm]; exact pauliXY_anti
            rw [hYX]; ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩; simp
          · exact absurd (Fin.ext (by omega)) hij

/-- Explicit Jordan–Wigner construction of `2n + 1` pairwise anti-commuting Hermitian involutions
on `n` qubits (`dim = 2^n`), realizing the Clifford algebra generators `Γ₁, …, Γ_{2n}` together
with the pseudo-scalar `Γ₀` (Wehner–Winter 2008, Sec. II). -/
def jordanWignerFamily : (n : ℕ) → AntiCommFamily (QubitSpace n) (2 * n + 1)
  | 0 =>
    { op := fun _ => (1 : HermitianMat Unit ℂ)
      op_sq := fun _ => Matrix.one_mul 1
      anticomm := fun i j hij => absurd (Fin.ext (by omega)) hij }
  | n + 1 => jordanWignerStep (jordanWignerFamily n)

/-- Restrict a family of `M` anti-commuting observables to any `K ≤ M` observables. -/
def restrictFamily {d : Type} [Fintype d] [DecidableEq d] {M K : ℕ} (hKM : K ≤ M)
    (Γ : AntiCommFamily d M) : AntiCommFamily d K where
  op j := Γ.op ⟨j.val, lt_of_lt_of_le j.isLt hKM⟩
  op_sq j := Γ.op_sq ⟨j.val, lt_of_lt_of_le j.isLt hKM⟩
  anticomm i j hij := Γ.anticomm _ _ (fun h => hij (Fin.ext (by simpa using congrArg Fin.val h)))

end JordanWignerConstruction

section EntropicUncertaintyRelations

variable {d : Type} [Fintype d] [DecidableEq d] {K : ℕ}

/-- Binary collision entropy (Rényi entropy of order 2, in bits) of measuring `Γ_j` on `ρ`:
`H₂(Γ_j | ρ) = -log₂(p₀² + p₁²)`. -/
def collisionEntropy (Γ : AntiCommFamily d K) (ρ : MState d) (j : Fin K) : ℝ :=
  -Real.logb 2 (measProb Γ ρ j false ^ 2 + measProb Γ ρ j true ^ 2)

/-- Binary Shannon entropy (in bits) of measuring `Γ_j` on `ρ`:
`H(Γ_j | ρ) = (-p₀ ln p₀ - p₁ ln p₁) / ln 2`. -/
def shannonEntropy (Γ : AntiCommFamily d K) (ρ : MState d) (j : Fin K) : ℝ :=
  (Real.negMulLog (measProb Γ ρ j false) + Real.negMulLog (measProb Γ ρ j true)) / Real.log 2

/-- Binary min-entropy (Rényi entropy of order `∞`, in bits) of measuring `Γ_j` on `ρ`:
`H_∞(Γ_j | ρ) = -log₂(max(p₀, p₁))`. -/
def minEntropy (Γ : AntiCommFamily d K) (ρ : MState d) (j : Fin K) : ℝ :=
  -Real.logb 2 (max (measProb Γ ρ j false) (measProb Γ ρ j true))

theorem collisionEntropy_eq_bias (Γ : AntiCommFamily d K) (ρ : MState d) (j : Fin K) :
    collisionEntropy Γ ρ j = 1 - Real.logb 2 (1 + bias Γ ρ j ^ 2) := by
  unfold collisionEntropy
  rw [measProb_eq_bias Γ ρ j false, measProb_eq_bias Γ ρ j true]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
  have hsum :
      ((1 + bias Γ ρ j) / 2) ^ 2 + ((1 + -bias Γ ρ j) / 2) ^ 2 = (1 + bias Γ ρ j ^ 2) / 2 := by
    ring
  rw [hsum, Real.logb_div (by positivity) two_ne_zero, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

theorem minEntropy_eq_bias (Γ : AntiCommFamily d K) (ρ : MState d) (j : Fin K) :
    minEntropy Γ ρ j = 1 - Real.logb 2 (1 + |bias Γ ρ j|) := by
  unfold minEntropy
  rw [measProb_eq_bias Γ ρ j false, measProb_eq_bias Γ ρ j true]
  simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
  have hmax : max ((1 + bias Γ ρ j) / 2) ((1 + -bias Γ ρ j) / 2) = (1 + |bias Γ ρ j|) / 2 := by
    rcases le_total 0 (bias Γ ρ j) with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith)]
    · rw [abs_of_nonpos h, max_eq_right (by linarith)]
  rw [hmax, Real.logb_div (by positivity) two_ne_zero, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
  ring

private lemma log_average_le_log_of_pos {n : ℕ} (hn : 0 < n) (x : Fin n → ℝ)
    (hx : ∀ j, 0 < x j) :
    (1 / (n : ℝ)) * ∑ j : Fin n, Real.log (x j) ≤
      Real.log ((1 / (n : ℝ)) * ∑ j : Fin n, x j) := by
  have hconc : ConcaveOn ℝ (Set.Ioi (0 : ℝ)) Real.log :=
    (strictConcaveOn_log_Ioi).concaveOn
  have hw0 : ∀ j ∈ (Finset.univ : Finset (Fin n)), (0 : ℝ) ≤ 1 / (n : ℝ) :=
    fun _ _ => by positivity
  have hw1 : ∑ _j ∈ (Finset.univ : Finset (Fin n)), (1 / (n : ℝ)) = 1 := by
    simp [Nat.cast_ne_zero.mpr hn.ne']
  have hmem : ∀ j ∈ (Finset.univ : Finset (Fin n)), x j ∈ Set.Ioi (0 : ℝ) :=
    fun j _ => hx j
  have hj := hconc.le_map_sum hw0 hw1 hmem
  simpa [Finset.mul_sum, smul_eq_mul] using hj

/-- **Theorem 3 (Wehner–Winter 2008, Collision Entropy EUR)**:
For any state `ρ` and any `K ≥ 1` pairwise anti-commuting binary observables `Γ`,
`(1/K) ∑ H₂(Γ_j | ρ) ≥ 1 - log₂(1 + 1/K)`. -/
theorem theorem3_collision_entropy_ur (Γ : AntiCommFamily d K) (hK : 0 < K) (ρ : MState d) :
    1 - Real.logb 2 (1 + 1 / (K : ℝ)) ≤
      (1 / (K : ℝ)) * ∑ j : Fin K, collisionEntropy Γ ρ j := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrw : (1 / (K : ℝ)) * ∑ j : Fin K, collisionEntropy Γ ρ j =
      1 - ((1 / (K : ℝ)) * ∑ j : Fin K, Real.log (1 + bias Γ ρ j ^ 2)) / Real.log 2 := by
    simp_rw [collisionEntropy_eq_bias, Real.logb, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    field_simp [hKpos.ne', hlog2.ne']
  rw [hrw, Real.logb]
  have hj := log_average_le_log_of_pos hK (fun j => 1 + bias Γ ρ j ^ 2) (fun j => by positivity)
  have havg : (1 / (K : ℝ)) * ∑ j : Fin K, (1 + bias Γ ρ j ^ 2) ≤ 1 + 1 / (K : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_add]
    have h1 : (1 / (K : ℝ)) * (K : ℝ) = 1 := one_div_mul_cancel hKpos.ne'
    rw [h1]
    have hle := sum_sq_bias_le_one Γ ρ
    nlinarith [one_div_pos.mpr hKpos]
  have hlog_le : Real.log ((1 / (K : ℝ)) * ∑ j : Fin K, (1 + bias Γ ρ j ^ 2)) ≤
      Real.log (1 + 1 / (K : ℝ)) := by
    refine Real.log_le_log ?_ havg
    have hsumpos : 0 < ∑ j : Fin K, (1 + bias Γ ρ j ^ 2) :=
      Finset.sum_pos (fun j _ => by positivity) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    exact mul_pos (one_div_pos.mpr hKpos) hsumpos
  have hcomb : (1 / (K : ℝ)) * ∑ j : Fin K, Real.log (1 + bias Γ ρ j ^ 2) ≤
      Real.log (1 + 1 / (K : ℝ)) := hj.trans hlog_le
  have hdiv : ((1 / (K : ℝ)) * ∑ j : Fin K, Real.log (1 + bias Γ ρ j ^ 2)) / Real.log 2 ≤
      Real.log (1 + 1 / (K : ℝ)) / Real.log 2 := div_le_div_of_nonneg_right hcomb hlog2.le
  linarith

/-- **Theorem 3 (Tightness)**: For `K ≥ 2`, the uniform-bias state `g_j = 1 / √K` achieves
exact equality `(1/K) ∑ H₂(Γ_j | ρ) = 1 - log₂(1 + 1/K)`. -/
theorem theorem3_collision_entropy_tight [Nonempty d] (Γ : AntiCommFamily d K) (hK : 2 ≤ K) :
    ∃ ρ : MState d,
      (1 / (K : ℝ)) * ∑ j : Fin K, collisionEntropy Γ ρ j = 1 - Real.logb 2 (1 + 1 / (K : ℝ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let g : Fin K → ℝ := fun _ => 1 / Real.sqrt (K : ℝ)
  have hg : ∑ j : Fin K, g j ^ 2 ≤ 1 := by
    have hsq : (1 / Real.sqrt (K : ℝ)) ^ 2 = 1 / (K : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt hKpos.le]
    simp only [g, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div_cancel hKpos.ne']
  refine ⟨stateOfBias Γ hK g hg, ?_⟩
  have hsq : (1 / Real.sqrt (K : ℝ)) ^ 2 = 1 / (K : ℝ) := by
    rw [div_pow, one_pow, Real.sq_sqrt hKpos.le]
  simp_rw [collisionEntropy_eq_bias, bias_stateOfBias Γ hK g hg, g, hsq]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hKpos.ne']

/-- **Theorem 3 (Large-`K` Asymptotics)**: Explicit two-sided finite-`K` bounds
`1 - (log₂ e) / K ≤ 1 - log₂(1 + 1/K) ≤ 1 - (log₂ e) / (K + 1)`. -/
theorem theorem3_collision_entropy_asymptotic_bounds (K : ℕ) (hK : 0 < K) :
    1 - (1 / Real.log 2) / (K : ℝ) ≤ 1 - Real.logb 2 (1 + 1 / (K : ℝ)) ∧
      1 - Real.logb 2 (1 + 1 / (K : ℝ)) ≤ 1 - (1 / Real.log 2) / ((K : ℝ) + 1) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos : 0 < 1 + 1 / (K : ℝ) := by positivity
  have hupper : Real.log (1 + 1 / (K : ℝ)) ≤ 1 / (K : ℝ) := by
    have := Real.log_le_sub_one_of_pos hpos
    linarith
  have hlower : 1 / ((K : ℝ) + 1) ≤ Real.log (1 + 1 / (K : ℝ)) := by
    have hinv : 0 < (1 + 1 / (K : ℝ))⁻¹ := inv_pos.mpr hpos
    have h := Real.log_le_sub_one_of_pos hinv
    rw [Real.log_inv] at h
    have heq : 1 - (1 + 1 / (K : ℝ))⁻¹ = 1 / ((K : ℝ) + 1) := by
      field_simp [hKpos.ne']
      ring
    linarith
  rw [Real.logb]
  constructor
  · have := div_le_div_of_nonneg_right hupper hlog2.le
    have heq : (1 / (K : ℝ)) / Real.log 2 = (1 / Real.log 2) / (K : ℝ) := by ring
    linarith
  · have := div_le_div_of_nonneg_right hlower hlog2.le
    have heq : (1 / ((K : ℝ) + 1)) / Real.log 2 = (1 / Real.log 2) / ((K : ℝ) + 1) := by ring
    linarith

/-- **Theorem 3 (Asymptotic limit)**: `K · log₂(1 + 1/K) → log₂ e = 1 / ln 2` as `K → ∞`. -/
theorem theorem3_collision_entropy_asymptotic_tendsto :
    Filter.Tendsto
      (fun K : ℕ => (K : ℝ) * (1 - (1 - Real.logb 2 (1 + 1 / (K : ℝ)))))
      Filter.atTop (nhds (1 / Real.log 2)) := by
  have h_ev_le : ∀ᶠ K : ℕ in Filter.atTop,
      (K : ℝ) / ((K : ℝ) + 1) * (1 / Real.log 2) ≤
        (K : ℝ) * (1 - (1 - Real.logb 2 (1 + 1 / (K : ℝ)))) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hb := (theorem3_collision_entropy_asymptotic_bounds K hK).2
    have h1 : (1 / Real.log 2) / ((K : ℝ) + 1) ≤ Real.logb 2 (1 + 1 / (K : ℝ)) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hKpos.le
    have hL : (K : ℝ) * ((1 / Real.log 2) / ((K : ℝ) + 1)) =
        (K : ℝ) / ((K : ℝ) + 1) * (1 / Real.log 2) := by ring
    have hR : (K : ℝ) * (1 - (1 - Real.logb 2 (1 + 1 / (K : ℝ)))) =
        (K : ℝ) * Real.logb 2 (1 + 1 / (K : ℝ)) := by ring
    linarith
  have h_ev_ge : ∀ᶠ K : ℕ in Filter.atTop,
      (K : ℝ) * (1 - (1 - Real.logb 2 (1 + 1 / (K : ℝ)))) ≤ 1 / Real.log 2 := by
    filter_upwards [Filter.eventually_ge_atTop 1] with K hK
    have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
    have hb := (theorem3_collision_entropy_asymptotic_bounds K hK).1
    have h1 : Real.logb 2 (1 + 1 / (K : ℝ)) ≤ (1 / Real.log 2) / (K : ℝ) := by linarith
    have h2 := mul_le_mul_of_nonneg_left h1 hKpos.le
    have hL : (K : ℝ) * ((1 / Real.log 2) / (K : ℝ)) = 1 / Real.log 2 := by
      field_simp [hKpos.ne']
    have hR : (K : ℝ) * (1 - (1 - Real.logb 2 (1 + 1 / (K : ℝ)))) =
        (K : ℝ) * Real.logb 2 (1 + 1 / (K : ℝ)) := by ring
    linarith
  have hlow_lim : Filter.Tendsto (fun K : ℕ => (K : ℝ) / ((K : ℝ) + 1) * (1 / Real.log 2))
      Filter.atTop (nhds (1 / Real.log 2)) := by
    have hratio : Filter.Tendsto (fun K : ℕ => (K : ℝ) / ((K : ℝ) + 1)) Filter.atTop (nhds 1) := by
      have hinv : Filter.Tendsto (fun K : ℕ => (1 : ℝ) / ((K : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun K : ℕ => (K : ℝ) + 1) Filter.atTop Filter.atTop :=
          (tendsto_natCast_atTop_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hnat
      have heq : (fun K : ℕ => (K : ℝ) / ((K : ℝ) + 1)) =
          fun K : ℕ => 1 - 1 / ((K : ℝ) + 1) := by
        funext K
        have hpos : (K : ℝ) + 1 ≠ 0 := by positivity
        field_simp [hpos]
        ring
      rw [heq]
      simpa using tendsto_const_nhds.sub hinv
    simpa using hratio.mul_const (1 / Real.log 2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds h_ev_le h_ev_ge

/-- Auxiliary function `shannonOfSq t = H_bin((1 + √t)/2)` (in nats), studied in the Appendix
of Wehner–Winter (2008). -/
def shannonOfSq (t : ℝ) : ℝ :=
  Real.negMulLog ((1 + Real.sqrt t) / 2) + Real.negMulLog ((1 - Real.sqrt t) / 2)

private lemma hasDerivAt_shannonOfSq {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt shannonOfSq
      (-(1 / (4 * Real.sqrt t)) * Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t))) t := by
  have hspos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht0
  have hslt1 : Real.sqrt t < 1 := by
    simpa using Real.sqrt_lt_sqrt ht0.le ht1
  have hp : 0 < (1 + Real.sqrt t) / 2 := by linarith
  have hm : 0 < (1 - Real.sqrt t) / 2 := by linarith
  have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t :=
    Real.hasDerivAt_sqrt ht0.ne'
  have h1 : HasDerivAt (fun x => (1 + Real.sqrt x) / 2) (1 / (4 * Real.sqrt t)) t := by
    have := (hsqrt.const_add 1).div_const 2
    convert this using 1; ring
  have h2 : HasDerivAt (fun x => (1 - Real.sqrt x) / 2) (-(1 / (4 * Real.sqrt t))) t := by
    have := (hsqrt.const_sub 1).div_const 2
    convert this using 1; ring
  have hlog1 : HasDerivAt (fun x => Real.negMulLog ((1 + Real.sqrt x) / 2))
      ((-(Real.log ((1 + Real.sqrt t) / 2)) - 1) * (1 / (4 * Real.sqrt t))) t := by
    have hnml : HasDerivAt Real.negMulLog (-Real.log ((1 + Real.sqrt t) / 2) - 1)
        ((1 + Real.sqrt t) / 2) := by
      have hmul : HasDerivAt (fun y => y * Real.log y) (1 * Real.log ((1 + Real.sqrt t) / 2) +
          ((1 + Real.sqrt t) / 2) * ((1 + Real.sqrt t) / 2)⁻¹) ((1 + Real.sqrt t) / 2) :=
        (hasDerivAt_id _).mul (Real.hasDerivAt_log hp.ne')
      have hneg : HasDerivAt (fun y => -(y * Real.log y))
          (-(1 * Real.log ((1 + Real.sqrt t) / 2) +
            ((1 + Real.sqrt t) / 2) * ((1 + Real.sqrt t) / 2)⁻¹)) ((1 + Real.sqrt t) / 2) :=
        hmul.neg
      convert hneg using 1
      · funext y; simp [Real.negMulLog]
      · rw [mul_inv_cancel₀ hp.ne']; ring
    exact hnml.comp t h1
  have hlog2 : HasDerivAt (fun x => Real.negMulLog ((1 - Real.sqrt x) / 2))
      ((-(Real.log ((1 - Real.sqrt t) / 2)) - 1) * (-(1 / (4 * Real.sqrt t)))) t := by
    have hnml : HasDerivAt Real.negMulLog (-Real.log ((1 - Real.sqrt t) / 2) - 1)
        ((1 - Real.sqrt t) / 2) := by
      have hmul : HasDerivAt (fun y => y * Real.log y) (1 * Real.log ((1 - Real.sqrt t) / 2) +
          ((1 - Real.sqrt t) / 2) * ((1 - Real.sqrt t) / 2)⁻¹) ((1 - Real.sqrt t) / 2) :=
        (hasDerivAt_id _).mul (Real.hasDerivAt_log hm.ne')
      have hneg : HasDerivAt (fun y => -(y * Real.log y))
          (-(1 * Real.log ((1 - Real.sqrt t) / 2) +
            ((1 - Real.sqrt t) / 2) * ((1 - Real.sqrt t) / 2)⁻¹)) ((1 - Real.sqrt t) / 2) :=
        hmul.neg
      convert hneg using 1
      · funext y; simp [Real.negMulLog]
      · rw [mul_inv_cancel₀ hm.ne']; ring
    exact hnml.comp t h2
  have hsum := hlog1.add hlog2
  have hdiv : Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)) =
      Real.log ((1 + Real.sqrt t) / 2) - Real.log ((1 - Real.sqrt t) / 2) := by
    rw [← Real.log_div hp.ne' hm.ne']
    congr 1; field_simp
  have hval : (-(Real.log ((1 + Real.sqrt t) / 2)) - 1) * (1 / (4 * Real.sqrt t)) +
      (-(Real.log ((1 - Real.sqrt t) / 2)) - 1) * (-(1 / (4 * Real.sqrt t))) =
      -(1 / (4 * Real.sqrt t)) * Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)) := by
    rw [hdiv]; ring
  rw [hval] at hsum
  exact hsum

private lemma log_ratio_lt_two_mul_div {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) < 2 * u / (1 - u ^ 2) := by
  let ψ : ℝ → ℝ := fun x => Real.log ((1 + x) / (1 - x)) - 2 * x / (1 - x ^ 2)
  have hcont : ContinuousOn ψ (Set.Icc 0 u) := by
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.log ?_ ?_
      · exact (continuousOn_const.add continuousOn_id).div
          (continuousOn_const.sub continuousOn_id) (fun x hx => by linarith [hx.2])
      · intro x hx
        have h1 : 0 < 1 + x := by linarith [hx.1]
        have h2 : 0 < 1 - x := by linarith [hx.2]
        exact (div_pos h1 h2).ne'
    · exact (continuousOn_const.mul continuousOn_id).div
        (continuousOn_const.sub (continuousOn_id.pow 2))
        (fun x hx => by nlinarith [hx.1, hx.2])
  have hderiv : ∀ x ∈ Set.Ioo 0 u,
      HasDerivAt ψ (-(4 * x ^ 2) / (1 - x ^ 2) ^ 2) x := by
    intro x hx
    have hx0 : 0 < x := hx.1
    have hx1 : x < 1 := hx.2.trans hu1
    have h1p : 0 < 1 + x := by linarith
    have h1m : 0 < 1 - x := by linarith
    have hden : 1 - x ^ 2 ≠ 0 := by nlinarith
    have hlog : HasDerivAt (fun y => Real.log ((1 + y) / (1 - y)))
        (2 / (1 - x ^ 2)) x := by
      have hq : HasDerivAt (fun y => (1 + y) / (1 - y))
          ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x :=
        ((hasDerivAt_id x).const_add 1).div ((hasDerivAt_id x).const_sub 1) h1m.ne'
      have := hq.log (div_pos h1p h1m).ne'
      convert this using 1
      field_simp [h1p.ne', h1m.ne', hden]
      ring
    have hrat : HasDerivAt (fun y => 2 * y / (1 - y ^ 2))
        ((2 * (1 - x ^ 2) - 2 * x * (-(2 * x))) / (1 - x ^ 2) ^ 2) x := by
      have hnum : HasDerivAt (fun y => 2 * y) 2 x := by
        simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
      have hd : HasDerivAt (fun y => 1 - y ^ 2) (-(2 * x)) x := by
        have hp2 : HasDerivAt (fun y => y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        simpa using hp2.const_sub 1
      exact hnum.div hd hden
    convert hlog.sub hrat using 1
    field_simp [hden]
    ring
  have hanti : StrictAntiOn ψ (Set.Icc 0 u) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc 0 u) hcont ?_
    intro x hx
    rw [interior_Icc] at hx
    rw [(hderiv x hx).deriv]
    have hxpos : 0 < x := hx.1
    have hxlt1 : x < 1 := hx.2.trans hu1
    have h1mx : 0 < 1 - x ^ 2 := by nlinarith
    have hdenpos : 0 < (1 - x ^ 2) ^ 2 := sq_pos_of_pos h1mx
    exact div_neg_of_neg_of_pos (by nlinarith) hdenpos
  have hlt := hanti (Set.left_mem_Icc.mpr hu0.le) (Set.right_mem_Icc.mpr hu0.le) hu0
  have hψ0 : ψ 0 = 0 := by simp [ψ]
  rw [hψ0] at hlt
  linarith

/-- **Appendix Lemma (Wehner–Winter 2008)**: `f(t) = H_bin((1 + √t)/2)` is concave on `[0, 1]`. -/
theorem concaveOn_shannonOfSq : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) shannonOfSq := by
  have hcont : ContinuousOn shannonOfSq (Set.Icc 0 1) := by
    unfold shannonOfSq
    refine ContinuousOn.add ?_ ?_
    · exact Real.continuous_negMulLog.continuousOn.comp
        ((continuousOn_const.add Real.continuous_sqrt.continuousOn).div_const 2)
        (Set.mapsTo_univ _ _)
    · exact Real.continuous_negMulLog.continuousOn.comp
        ((continuousOn_const.sub Real.continuous_sqrt.continuousOn).div_const 2)
        (Set.mapsTo_univ _ _)
  let df : ℝ → ℝ :=
    fun t => -(1 / (4 * Real.sqrt t)) * Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t))
  have hdf : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt shannonOfSq (df t) t :=
    fun t ht => hasDerivAt_shannonOfSq ht.1 ht.2
  have hdf_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt df
        (1 / (8 * t * Real.sqrt t) *
          (Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)) - 2 * Real.sqrt t / (1 - t))) t := by
    intro t ht
    have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
    have hs1 : Real.sqrt t < 1 := by simpa using Real.sqrt_lt_sqrt ht.1.le ht.2
    have hsqrt : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := Real.hasDerivAt_sqrt ht.1.ne'
    have ha : HasDerivAt (fun x => -(1 / (4 * Real.sqrt x))) (1 / (8 * t * Real.sqrt t)) t := by
      have h1 : HasDerivAt (fun x => 4 * Real.sqrt x) (2 / Real.sqrt t) t := by
        convert hsqrt.const_mul 4 using 1; ring
      have h2 := (h1.inv (by positivity)).neg
      convert h2 using 1
      · funext x; simp [one_div]
      · have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
        field_simp [hs0.ne', ht.1.ne']
        linarith [htsq]
    have hb : HasDerivAt (fun x => Real.log ((1 + Real.sqrt x) / (1 - Real.sqrt x)))
        (1 / (Real.sqrt t * (1 - t))) t := by
      have hq : HasDerivAt (fun x => (1 + Real.sqrt x) / (1 - Real.sqrt x))
          ((1 / (2 * Real.sqrt t) * (1 - Real.sqrt t) - (1 + Real.sqrt t) * (-(1 / (2 * Real.sqrt t)))) /
            (1 - Real.sqrt t) ^ 2) t :=
        (hsqrt.const_add 1).div (hsqrt.const_sub 1) (by linarith)
      have hl := hq.log (div_pos (by linarith) (by linarith)).ne'
      convert hl using 1
      have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
      have h1m : 1 - Real.sqrt t ≠ 0 := by linarith
      have h1p : 1 + Real.sqrt t ≠ 0 := by linarith
      have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
      field_simp [hs0.ne', h1m, h1p, h1mt]
      nlinarith [htsq]
    have hmul : HasDerivAt df
        (1 / (8 * t * Real.sqrt t) * Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)) +
          -(1 / (4 * Real.sqrt t)) * (1 / (Real.sqrt t * (1 - t)))) t := ha.mul hb
    convert hmul using 1
    have htsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.1.le
    have h1mt : 1 - t ≠ 0 := by linarith [ht.2]
    field_simp [hs0.ne', ht.1.ne', h1mt]
    nlinarith [htsq]
  have hdf_anti : AntitoneOn df (Set.Ioo (0 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ioo 0 1) ?_ ?_ ?_
    · exact fun t ht => (hdf_deriv t ht).continuousAt.continuousWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      exact (hdf_deriv t ht).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ioo] at ht
      rw [(hdf_deriv t ht).deriv]
      have hs0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
      have hs1 : Real.sqrt t < 1 := by simpa using Real.sqrt_lt_sqrt ht.1.le ht.2
      have hloglt := log_ratio_lt_two_mul_div hs0 hs1
      rw [Real.sq_sqrt ht.1.le] at hloglt
      have hcoef : 0 < 1 / (8 * t * Real.sqrt t) :=
        div_pos one_pos (mul_pos (mul_pos (by norm_num) ht.1) hs0)
      exact (mul_neg_of_pos_of_neg hcoef (by linarith)).le
  have hderiv_anti : AntitoneOn (deriv shannonOfSq) (interior (Set.Icc (0 : ℝ) 1)) := by
    rw [interior_Icc]
    intro x hx y hy hxy
    rw [(hdf x hx).deriv, (hdf y hy).deriv]
    exact hdf_anti hx hy hxy
  exact hderiv_anti.concaveOn_of_deriv (convex_Icc 0 1) hcont
    (fun t ht => (hdf t (by rwa [interior_Icc] at ht)).differentiableAt.differentiableWithinAt)

/-- Linear lower bound implied by concavity of `shannonOfSq`: `H_bin((1 + √t)/2) ≥ (1 - t) ln 2`. -/
theorem shannonOfSq_ge_linear {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (1 - t) * Real.log 2 ≤ shannonOfSq t := by
  have h0 : shannonOfSq 0 = Real.log 2 := by
    simp only [shannonOfSq, Real.sqrt_zero, add_zero, sub_zero, Real.negMulLog]
    rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]
    ring
  have h1 : shannonOfSq 1 = 0 := by
    simp [shannonOfSq]
  have hc := concaveOn_shannonOfSq.2
    (Set.left_mem_Icc.mpr zero_le_one) (Set.right_mem_Icc.mpr zero_le_one)
    (show 0 ≤ 1 - t by linarith) ht0 (by ring)
  simpa [smul_eq_mul, h0, h1] using hc

/-- **Theorem 4 (Wehner–Winter 2008, Optimal Shannon-Entropy EUR)**:
For any state `ρ` and any `K ≥ 1` pairwise anti-commuting binary observables `Γ`,
`(1/K) ∑ H(Γ_j | ρ) ≥ 1 - 1/K`. -/
theorem theorem4_shannon_entropy_ur (Γ : AntiCommFamily d K) (hK : 0 < K) (ρ : MState d) :
    1 - 1 / (K : ℝ) ≤ (1 / (K : ℝ)) * ∑ j : Fin K, shannonEntropy Γ ρ j := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hterm : ∀ j : Fin K,
      (1 - bias Γ ρ j ^ 2) * Real.log 2 ≤
        Real.negMulLog (measProb Γ ρ j false) + Real.negMulLog (measProb Γ ρ j true) := by
    intro j
    rw [measProb_eq_bias Γ ρ j false, measProb_eq_bias Γ ρ j true]
    simp only [Bool.false_eq_true, ↓reduceIte, one_mul, neg_mul]
    have ht0 : 0 ≤ bias Γ ρ j ^ 2 := sq_nonneg _
    have ht1 : bias Γ ρ j ^ 2 ≤ 1 := by
      have habs : |bias Γ ρ j| ≤ 1 := abs_bias_le_one Γ ρ j
      have hsq : |bias Γ ρ j| ^ 2 ≤ 1 ^ 2 :=
        sq_le_sq' (by linarith [abs_nonneg (bias Γ ρ j)]) habs
      simpa [sq_abs] using hsq
    have hlin := shannonOfSq_ge_linear ht0 ht1
    have hsym : Real.negMulLog ((1 + bias Γ ρ j) / 2) + Real.negMulLog ((1 + -bias Γ ρ j) / 2) =
        shannonOfSq (bias Γ ρ j ^ 2) := by
      unfold shannonOfSq
      rw [Real.sqrt_sq_eq_abs]
      rcases le_total 0 (bias Γ ρ j) with h | h
      · rw [abs_of_nonneg h]; ring_nf
      · rw [abs_of_nonpos h, add_comm]; ring_nf
    rw [hsym]
    exact hlin
  have hsum : (∑ j : Fin K, (1 - bias Γ ρ j ^ 2)) * Real.log 2 ≤
      ∑ j : Fin K, (Real.negMulLog (measProb Γ ρ j false) + Real.negMulLog (measProb Γ ρ j true)) := by
    rw [Finset.sum_mul]
    exact Finset.sum_le_sum fun j _ => hterm j
  have hsum_ge : (K : ℝ) - 1 ≤ ∑ j : Fin K, (1 - bias Γ ρ j ^ 2) := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one]
    linarith [sum_sq_bias_le_one Γ ρ]
  have hdiv : (K : ℝ) - 1 ≤ ∑ j : Fin K, shannonEntropy Γ ρ j := by
    unfold shannonEntropy
    rw [← Finset.sum_div, le_div_iff₀ hlog2]
    exact (mul_le_mul_of_nonneg_right hsum_ge hlog2.le).trans hsum
  have hmul := mul_le_mul_of_nonneg_left hdiv (one_div_pos.mpr hKpos).le
  have hL : (1 / (K : ℝ)) * ((K : ℝ) - 1) = 1 - 1 / (K : ℝ) := by
    field_simp [hKpos.ne']
  linarith

/-- **Theorem 4 (Tightness)**: For `K ≥ 2`, choosing `g₀ = 1` and `g_j = 0` (`j ≠ 0`) constructs
a valid quantum state achieving exact equality `(1/K) ∑ H(Γ_j | ρ) = 1 - 1/K`. -/
theorem theorem4_shannon_entropy_tight [Nonempty d] (Γ : AntiCommFamily d K) (hK : 2 ≤ K) :
    ∃ ρ : MState d, (1 / (K : ℝ)) * ∑ j : Fin K, shannonEntropy Γ ρ j = 1 - 1 / (K : ℝ) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let j₀ : Fin K := ⟨0, by omega⟩
  let g : Fin K → ℝ := fun j => if j = j₀ then 1 else 0
  have hg : ∑ j : Fin K, g j ^ 2 ≤ 1 := by
    rw [Finset.sum_eq_single j₀]
    · simp [g]
    · intro j _ hj; simp [g, hj]
    · intro h; exact absurd (Finset.mem_univ j₀) h
  refine ⟨stateOfBias Γ hK g hg, ?_⟩
  have hsum : ∑ j : Fin K, shannonEntropy Γ (stateOfBias Γ hK g hg) j = (K : ℝ) - 1 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
    have hj0 : shannonEntropy Γ (stateOfBias Γ hK g hg) j₀ = 0 := by
      unfold shannonEntropy
      rw [measProb_eq_bias _ _ _ false, measProb_eq_bias _ _ _ true,
        bias_stateOfBias Γ hK g hg j₀]
      simp [g]
    have hrest : ∀ j ∈ Finset.univ.erase j₀,
        shannonEntropy Γ (stateOfBias Γ hK g hg) j = 1 := by
      intro j hj
      have hne : j ≠ j₀ := (Finset.mem_erase.mp hj).1
      unfold shannonEntropy
      rw [measProb_eq_bias _ _ _ false, measProb_eq_bias _ _ _ true,
        bias_stateOfBias Γ hK g hg j]
      simp only [g, hne, ↓reduceIte, Bool.false_eq_true, one_mul, neg_mul, add_zero, neg_zero,
        Real.negMulLog]
      have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
        rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
      rw [hhalf]
      field_simp [hlog2.ne']
      ring
    rw [hj0, zero_add, Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ j₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, Nat.cast_sub (by omega : 1 ≤ K), Nat.cast_one]
  rw [hsum]
  field_simp [hKpos.ne']

/-- **Min-entropy `H_∞` EUR (Wehner–Winter 2008, p. 4)**:
`(1/K) ∑ H_∞(Γ_j | ρ) ≥ 1 - log₂(1 + 1 / √K)`. -/
theorem min_entropy_ur (Γ : AntiCommFamily d K) (hK : 0 < K) (ρ : MState d) :
    1 - Real.logb 2 (1 + 1 / Real.sqrt (K : ℝ)) ≤
      (1 / (K : ℝ)) * ∑ j : Fin K, minEntropy Γ ρ j := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hrw : (1 / (K : ℝ)) * ∑ j : Fin K, minEntropy Γ ρ j =
      1 - ((1 / (K : ℝ)) * ∑ j : Fin K, Real.log (1 + |bias Γ ρ j|)) / Real.log 2 := by
    simp_rw [minEntropy_eq_bias, Real.logb, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, ← Finset.sum_div]
    field_simp [hKpos.ne', hlog2.ne']
  rw [hrw, Real.logb]
  have hj := log_average_le_log_of_pos hK (fun j => 1 + |bias Γ ρ j|)
    (fun j => by linarith [abs_nonneg (bias Γ ρ j)])
  have hcs : (∑ j : Fin K, |bias Γ ρ j|) ^ 2 ≤ (K : ℝ) * ∑ j : Fin K, bias Γ ρ j ^ 2 := by
    have h := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin K))
      (fun _ => (1 : ℝ)) (fun j => |bias Γ ρ j|)
    simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, sq_abs] using h
  have hsum_abs : ∑ j : Fin K, |bias Γ ρ j| ≤ Real.sqrt (K : ℝ) := by
    have hsqle : (∑ j : Fin K, |bias Γ ρ j|) ^ 2 ≤ (K : ℝ) := by
      calc
        (∑ j : Fin K, |bias Γ ρ j|) ^ 2 ≤ (K : ℝ) * ∑ j : Fin K, bias Γ ρ j ^ 2 := hcs
        _ ≤ (K : ℝ) * 1 := mul_le_mul_of_nonneg_left (sum_sq_bias_le_one Γ ρ) hKpos.le
        _ = (K : ℝ) := mul_one _
    have h := Real.sqrt_le_sqrt hsqle
    rwa [Real.sqrt_sq (Finset.sum_nonneg fun j _ => abs_nonneg _)] at h
  have havg : (1 / (K : ℝ)) * ∑ j : Fin K, (1 + |bias Γ ρ j|) ≤ 1 + 1 / Real.sqrt (K : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, mul_add, one_div_mul_cancel hKpos.ne']
    have hsqrt_pos : 0 < Real.sqrt (K : ℝ) := Real.sqrt_pos.mpr hKpos
    have hstep : (1 / (K : ℝ)) * ∑ j : Fin K, |bias Γ ρ j| ≤ (1 / (K : ℝ)) * Real.sqrt (K : ℝ) :=
      mul_le_mul_of_nonneg_left hsum_abs (one_div_pos.mpr hKpos).le
    have hsimp : (1 / (K : ℝ)) * Real.sqrt (K : ℝ) = 1 / Real.sqrt (K : ℝ) := by
      have hsq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) := Real.mul_self_sqrt hKpos.le
      field_simp [hKpos.ne', hsqrt_pos.ne']
      linarith [hsq]
    linarith
  have hlog_le : Real.log ((1 / (K : ℝ)) * ∑ j : Fin K, (1 + |bias Γ ρ j|)) ≤
      Real.log (1 + 1 / Real.sqrt (K : ℝ)) := by
    refine Real.log_le_log ?_ havg
    have hsumpos : 0 < ∑ j : Fin K, (1 + |bias Γ ρ j|) :=
      Finset.sum_pos (fun j _ => by linarith [abs_nonneg (bias Γ ρ j)]) ⟨⟨0, hK⟩, Finset.mem_univ _⟩
    exact mul_pos (one_div_pos.mpr hKpos) hsumpos
  have hcomb : (1 / (K : ℝ)) * ∑ j : Fin K, Real.log (1 + |bias Γ ρ j|) ≤
      Real.log (1 + 1 / Real.sqrt (K : ℝ)) := hj.trans hlog_le
  have hdiv : ((1 / (K : ℝ)) * ∑ j : Fin K, Real.log (1 + |bias Γ ρ j|)) / Real.log 2 ≤
      Real.log (1 + 1 / Real.sqrt (K : ℝ)) / Real.log 2 := div_le_div_of_nonneg_right hcomb hlog2.le
  linarith

/-- **Min-entropy `H_∞` Tightness**: Attained at the uniform-bias state `g_j = 1 / √K`. -/
theorem min_entropy_tight [Nonempty d] (Γ : AntiCommFamily d K) (hK : 2 ≤ K) :
    ∃ ρ : MState d,
      (1 / (K : ℝ)) * ∑ j : Fin K, minEntropy Γ ρ j = 1 - Real.logb 2 (1 + 1 / Real.sqrt (K : ℝ)) := by
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr (by omega)
  let g : Fin K → ℝ := fun _ => 1 / Real.sqrt (K : ℝ)
  have hg : ∑ j : Fin K, g j ^ 2 ≤ 1 := by
    have hsq : (1 / Real.sqrt (K : ℝ)) ^ 2 = 1 / (K : ℝ) := by
      rw [div_pow, one_pow, Real.sq_sqrt hKpos.le]
    simp only [g, hsq, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [mul_one_div_cancel hKpos.ne']
  refine ⟨stateOfBias Γ hK g hg, ?_⟩
  have habs : |1 / Real.sqrt (K : ℝ)| = 1 / Real.sqrt (K : ℝ) := abs_of_pos (by positivity)
  simp_rw [minEntropy_eq_bias, bias_stateOfBias Γ hK g hg, g, habs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  field_simp [hKpos.ne']

end EntropicUncertaintyRelations

end QatlibQuantumInformation.Papers.AntiCommEUR08

end
