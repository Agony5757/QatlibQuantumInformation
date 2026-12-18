module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import QatlibQuantumInformation.Papers.MultiGD21.MultipartiteGeometricDiscord
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.States.Entanglement
public import QuantumInfo.States.Mixed.MState

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Multipartite quantum discord for `N`-qubit Pauli-correlation states

Formalization of Sections I and II (Eqs. (1)–(26) and Theorem 1) of:
Bo Li, Chen-Lu Zhu, Xiao-Bin Liang, Biao-Liang Ye, and Shao-Ming Fei,
*Quantum discord for multi-qubit systems*, Phys. Rev. A 104, 012428 (2021),
arXiv:2104.11378v2.

Main results proved directly on Qatlib's finite-dimensional `MState` and von Neumann entropy `Sᵥₙ`:
1. **Exact spectrum, positivity, and entropy of `pauliCorrOp N c`** for all `N ≥ 2` via an
   explicit `2 × 2` pair-block unitary diagonalization on `{x, ¬x}`:
   - Odd `N = 2v + 1`: `pauliCorrOp N c` is positive semidefinite iff `c₁² + c₂² + c₃² ≤ 1`,
     with `2^{2v}` eigenvalues each of `(1 ± ξ) / 2^N` and entropy `N - (1/2) paperH ξ`
     (Eqs. (5), (22) and Proof 1).
   - Even `N = 4v - 2` (`N % 4 = 2`, `N ≥ 2`): positive semidefinite iff all four combinations
     `1 - c₁ - c₂ - c₃`, `1 - c₁ + c₂ + c₃`, `1 + c₁ - c₂ + c₃`, `1 + c₁ + c₂ - c₃` are `≥ 0`,
     each appearing with multiplicity `2^{N-2}` (Proof 1).
   - Even `N = 4v` (`N % 4 = 0`, `N ≥ 4`): positive semidefinite iff all four combinations
     `1 + c₁ - c₂ - c₃`, `1 - c₁ + c₂ - c₃`, `1 - c₁ - c₂ + c₃`, `1 + c₁ + c₂ + c₃` are `≥ 0`,
     each appearing with multiplicity `2^{N-2}` (Eq. (16) and Proof 1).
2. **Authentic Radhakrishnan–Laurière–Byrnes conditional-measurement multipartite quantum discord**
   `multipartiteQuantumDiscord k ρ` (Eq. (1)) over all adaptive sequential projective measurements
   `AdaptiveProjectiveMeas k` on the first `k = N - 1` qubits:
   - Exact intermediate conditional entropies `S_{A_{m+1} | Π^{A_1…A_m}}(ρ) = 1` for every
     `1 ≤ m < k` and every adaptive measurement (Eqs. (8), (23)).
   - Exact final conditional entropy minimization `min S_{A_N | Π^{A_1…A_{N-1}}}(ρ) = 1 - (1/2) paperH c`
     achieved by coordinate-axis measurements `axisMeas k j₀` (Eqs. (12), (17), (24)).
   - **Theorem 1** (`theorem1_odd`, `theorem1_mod4_eq2`, `theorem1_mod4_eq0`): exact closed-form
     discord formulas Eqs. (19), (20), (21) for every `N ≥ 2`, plus explicit corollaries for
     `N = 2, 3, 4, 5, 6` (Eqs. (13), (18), (25), (26)) and the mod-4 periodicity equalities.
-/

namespace QatlibQuantumInformation.Papers.MultiQubitQD21

noncomputable section

open BigOperators ComplexOrder Matrix Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ENNReal NNReal
open QatlibQuantumInformation.Papers.MultiGD21

/-! ## Section 1: Base-2 von Neumann entropy, `paperH`, and Bloch unitaries -/

/-- Base-2 von Neumann entropy of a quantum state `ρ` in bits: `S_bit(ρ) = Sᵥₙ(ρ) / ln 2`. -/
def S_bit {α : Type} [Fintype α] [DecidableEq α] (ρ : MState α) : ℝ :=
  Sᵥₙ ρ / Real.log 2

/-- Helper `x log₂ x` (with `qlog 0 = 0`, matching Mathlib's `Real.logb 2 0 = 0`). -/
def qlog (x : ℝ) : ℝ := x * Real.logb 2 x

/-- Symmetric binary information function `H(u) = (1 + u) log₂(1 + u) + (1 - u) log₂(1 - u)`. -/
def paperH (u : ℝ) : ℝ := qlog (1 + u) + qlog (1 - u)

theorem qlog_zero : qlog 0 = 0 := by simp [qlog]

theorem qlog_eq_negMulLog (x : ℝ) : qlog x = -Real.negMulLog x / Real.log 2 := by
  unfold qlog Real.negMulLog Real.logb
  ring

theorem negMulLog_div_log2 (x : ℝ) : Real.negMulLog x / Real.log 2 = -qlog x := by
  rw [qlog_eq_negMulLog]; ring

theorem negMulLog_div_scale {x D : ℝ} (hx : 0 ≤ x) (hD : 0 < D) :
    Real.negMulLog (x / D) / Real.log 2 = (x / D) * Real.logb 2 D - qlog x / D := by
  unfold Real.negMulLog qlog Real.logb
  by_cases hx0 : x = 0
  · subst hx0; simp
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    rw [Real.log_div hxpos.ne' hD.ne']
    ring

theorem paperH_zero : paperH 0 = 0 := by
  simp [paperH, qlog]

theorem paperH_one : paperH 1 = 2 := by
  unfold paperH qlog
  norm_num [Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]

theorem paperH_neg (u : ℝ) : paperH (-u) = paperH u := by
  unfold paperH
  rw [show 1 + -u = 1 - u by ring, show 1 - -u = 1 + u by ring, add_comm]

theorem paperH_abs (u : ℝ) : paperH |u| = paperH u := by
  rcases le_total 0 u with hu | hu
  · rw [abs_of_nonneg hu]
  · rw [abs_of_nonpos hu, paperH_neg]

theorem paperH_eq_negMulLog (u : ℝ) :
    paperH u = (-Real.negMulLog (1 + u) - Real.negMulLog (1 - u)) / Real.log 2 := by
  unfold paperH
  rw [qlog_eq_negMulLog, qlog_eq_negMulLog]
  ring

theorem continuousOn_paperH : ContinuousOn paperH (Set.Icc 0 1) := by
  have heq : paperH = fun u => (-Real.negMulLog (1 + u) - Real.negMulLog (1 - u)) / Real.log 2 :=
    funext paperH_eq_negMulLog
  rw [heq]
  exact (((Real.continuous_negMulLog.comp (continuous_const.add continuous_id)).neg.sub
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).div_const _).continuousOn

theorem hasDerivAt_paperH {u : ℝ} (hu0 : -1 < u) (hu1 : u < 1) :
    HasDerivAt paperH (Real.logb 2 ((1 + u) / (1 - u))) u := by
  have hp : 0 < 1 + u := by linarith
  have hm : 0 < 1 - u := by linarith
  have h1 : HasDerivAt (fun t : ℝ => (1 + t) * Real.log (1 + t)) (Real.log (1 + u) + 1) u := by
    have ha : HasDerivAt (fun t : ℝ => 1 + t) 1 u := by
      simpa using (hasDerivAt_id' u).const_add 1
    have hl : HasDerivAt (fun t : ℝ => Real.log (1 + t)) (1 / (1 + u)) u := by
      simpa using ha.log hp.ne'
    convert ha.mul hl using 1
    field_simp [hp.ne']
  have h2 : HasDerivAt (fun t : ℝ => (1 - t) * Real.log (1 - t)) (-(Real.log (1 - u) + 1)) u := by
    have hb : HasDerivAt (fun t : ℝ => 1 - t) (-1) u := by
      simpa using (hasDerivAt_id' u).const_sub 1
    have hl : HasDerivAt (fun t : ℝ => Real.log (1 - t)) (-1 / (1 - u)) u := by
      simpa using hb.log hm.ne'
    convert hb.mul hl using 1
    field_simp [hm.ne']
    ring
  have hsum : HasDerivAt (fun t : ℝ => ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / Real.log 2)
      (((Real.log (1 + u) + 1) + -(Real.log (1 - u) + 1)) / Real.log 2) u :=
    (h1.add h2).div_const (Real.log 2)
  have hfun : paperH = fun t : ℝ =>
      ((1 + t) * Real.log (1 + t) + (1 - t) * Real.log (1 - t)) / Real.log 2 := by
    funext t; unfold paperH qlog Real.logb; ring
  rw [hfun]
  convert hsum using 1
  unfold Real.logb
  rw [Real.log_div hp.ne' hm.ne']
  ring

/-- `paperH` is strictly increasing on `[0, 1]`. -/
theorem strictMonoOn_paperH : StrictMonoOn paperH (Set.Icc 0 1) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc 0 1) continuousOn_paperH ?_
  intro u hu
  rw [interior_Icc] at hu
  rw [(hasDerivAt_paperH (by linarith [hu.1]) hu.2).deriv]
  unfold Real.logb
  refine div_pos (Real.log_pos ?_) (Real.log_pos (by norm_num))
  rw [one_lt_div (by linarith [hu.2])]
  linarith [hu.1]

theorem paperH_nonneg {u : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 1) : 0 ≤ paperH u := by
  rw [← paperH_abs]
  have habs : |u| ∈ Set.Icc (0 : ℝ) 1 := ⟨abs_nonneg u, abs_le.mpr ⟨hu0, hu1⟩⟩
  have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
  rw [← paperH_zero]
  exact strictMonoOn_paperH.monotoneOn h0 habs (abs_nonneg u)

theorem paperH_pos {u : ℝ} (hu0 : -1 ≤ u) (hu1 : u ≤ 1) (hne : u ≠ 0) : 0 < paperH u := by
  rw [← paperH_abs, ← paperH_zero]
  exact strictMonoOn_paperH ⟨le_rfl, by norm_num⟩
    ⟨abs_nonneg u, abs_le.mpr ⟨hu0, hu1⟩⟩ (abs_pos.mpr hne)

/-- Base-2 von Neumann entropy of a state unitarily diagonalized to `d`. -/
theorem S_bit_of_uConj_diagonal {α : Type} [Fintype α] [DecidableEq α]
    (ρ : MState α) (U : Matrix.unitaryGroup α ℂ) (d : α → ℝ)
    (hd_nn : ∀ i, 0 ≤ d i) (hd_sum : ∑ i, d i = 1)
    (hU : (ρ.uConj U).m = Matrix.diagonal (fun i => (d i : ℂ))) :
    S_bit ρ = (∑ i, Real.negMulLog (d i)) / Real.log 2 := by
  let p : ProbDistribution α := ProbDistribution.mk' d hd_nn hd_sum
  have heq : ρ.uConj U = MState.ofClassical p := by
    apply MState.ext_m
    rw [hU]
    ext a b
    simp only [MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat, Matrix.diagonal_apply]
    by_cases hab : a = b
    · subst hab; simp [p, ProbDistribution.mk']
    · simp [hab]
  have hS : Sᵥₙ ρ = Hₛ p := by
    have h1 : Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ := congrArg Hₛ (MState.uConj_spectrum_eq ρ U)
    rw [← h1, heq, Sᵥₙ_ofClassical]
  unfold S_bit
  rw [hS]
  rfl

/-- Explicit `2 × 2` unitary matrix sending a unit Bloch vector `u` to the `+z` axis:
`W * projBloch u b * Wᴴ = compProj b`. -/
def blochUnitary (u : Fin 3 → ℝ) (hu : ∑ j : Fin 3, (u j) ^ 2 = 1) :
    Matrix.unitaryGroup (Fin 2) ℂ :=
  if h2 : u 2 = -1 then
    ⟨(su2Unitary 0 1 0 0)ᴴ, by
      have hu' := su2Unitary_unitary (t := 0) (y₁ := 1) (y₂ := 0) (y₃ := 0) (by norm_num)
      rw [Matrix.mem_unitaryGroup_iff']
      simpa [Matrix.star_eq_conjTranspose] using hu'.1⟩
  else
    let t := Real.sqrt ((1 + u 2) / 2)
    let y₁ := u 1 / (2 * t)
    let y₂ := -u 0 / (2 * t)
    ⟨(su2Unitary t y₁ y₂ 0)ᴴ, by
      have hu_sum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by simpa [Fin.sum_univ_three] using hu
      have hpos1 : 0 < 1 + u 2 := by
        have hge : -1 ≤ u 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2 + 1)]
        exact lt_of_le_of_ne (by linarith) (fun h => h2 (by linarith))
      have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
      have ht_sq : t ^ 2 = (1 + u 2) / 2 := Real.sq_sqrt (by linarith)
      have hnorm : t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + 0 ^ 2 = 1 := by
        have h2t : 2 * t ≠ 0 := by positivity
        dsimp only [y₁, y₂]
        field_simp [h2t]
        nlinarith [ht_sq, hu_sum]
      have hu' := su2Unitary_unitary hnorm
      rw [Matrix.mem_unitaryGroup_iff']
      simpa [Matrix.star_eq_conjTranspose] using hu'.1⟩

/-- Conjugating `projBloch u b` by `blochUnitary u hu` yields `compProj b`. -/
theorem blochUnitary_conj_projBloch (u : Fin 3 → ℝ) (hu : ∑ j : Fin 3, (u j) ^ 2 = 1)
    (b : Fin 2) :
    (blochUnitary u hu).val * projBloch u b * (blochUnitary u hu).valᴴ = compProj b := by
  have hu_sum : u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2 = 1 := by simpa [Fin.sum_univ_three] using hu
  unfold blochUnitary
  split_ifs with h2
  · have hu0 : u 0 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hu1 : u 1 = 0 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]
    have hbu : su2Bloch 0 1 0 0 = u := by
      funext j; fin_cases j <;> simp [su2Bloch, hu0, hu1, h2]
    have hconj := su2Unitary_conj_compProj (t := 0) (y₁ := 1) (y₂ := 0) (y₃ := 0) (by norm_num) b
    rw [hbu] at hconj
    have hunit := su2Unitary_unitary (t := 0) (y₁ := 1) (y₂ := 0) (y₃ := 0) (by norm_num)
    dsimp only
    rw [Matrix.conjTranspose_conjTranspose, ← hconj]
    calc (su2Unitary 0 1 0 0)ᴴ * (su2Unitary 0 1 0 0 * compProj b * (su2Unitary 0 1 0 0)ᴴ) *
            su2Unitary 0 1 0 0
        = ((su2Unitary 0 1 0 0)ᴴ * su2Unitary 0 1 0 0) * compProj b *
            ((su2Unitary 0 1 0 0)ᴴ * su2Unitary 0 1 0 0) := by simp only [Matrix.mul_assoc]
      _ = compProj b := by rw [hunit.2, Matrix.one_mul, Matrix.mul_one]
  · set t := Real.sqrt ((1 + u 2) / 2)
    set y₁ := u 1 / (2 * t)
    set y₂ := -u 0 / (2 * t)
    have hpos1 : 0 < 1 + u 2 := by
      have hge : -1 ≤ u 2 := by nlinarith [sq_nonneg (u 0), sq_nonneg (u 1), sq_nonneg (u 2 + 1)]
      exact lt_of_le_of_ne (by linarith) (fun h => h2 (by linarith))
    have ht_pos : 0 < t := Real.sqrt_pos.mpr (by linarith)
    have ht_sq : t ^ 2 = (1 + u 2) / 2 := Real.sq_sqrt (by linarith)
    have h2t : 2 * t ≠ 0 := by positivity
    have hnorm : t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + 0 ^ 2 = 1 := by
      dsimp only [y₁, y₂]
      field_simp [h2t]
      nlinarith [ht_sq, hu_sum]
    have hbu : su2Bloch t y₁ y₂ 0 = u := by
      have ht_ne : t ≠ 0 := ht_pos.ne'
      funext j
      fin_cases j
      · change 2 * (-t * (-u 0 / (2 * t)) + (u 1 / (2 * t)) * 0) = u 0
        field_simp [ht_ne]; ring
      · change 2 * (t * (u 1 / (2 * t)) + (-u 0 / (2 * t)) * 0) = u 1
        field_simp [ht_ne]; ring
      · change t ^ 2 - (u 1 / (2 * t)) ^ 2 - (-u 0 / (2 * t)) ^ 2 + 0 ^ 2 = u 2
        field_simp [ht_ne]
        nlinarith [ht_sq, hu_sum]
    have hconj := su2Unitary_conj_compProj hnorm b
    rw [hbu] at hconj
    have hunit := su2Unitary_unitary hnorm
    dsimp only
    rw [Matrix.conjTranspose_conjTranspose, ← hconj]
    calc (su2Unitary t y₁ y₂ 0)ᴴ * (su2Unitary t y₁ y₂ 0 * compProj b * (su2Unitary t y₁ y₂ 0)ᴴ) *
            su2Unitary t y₁ y₂ 0
        = ((su2Unitary t y₁ y₂ 0)ᴴ * su2Unitary t y₁ y₂ 0) * compProj b *
            ((su2Unitary t y₁ y₂ 0)ᴴ * su2Unitary t y₁ y₂ 0) := by simp only [Matrix.mul_assoc]
      _ = compProj b := by rw [hunit.2, Matrix.one_mul, Matrix.mul_one]

/-- Conjugating `u · σ` by `blochUnitary u hu` yields `σ₃`. -/
theorem blochUnitary_conj_pauliSum (u : Fin 3 → ℝ) (hu : ∑ j : Fin 3, (u j) ^ 2 = 1) :
    (blochUnitary u hu).val * (∑ j : Fin 3, (u j : ℂ) • pauli j.succ) * (blochUnitary u hu).valᴴ =
      pauli 3 := by
  have hsub1 : projBloch u 0 - projBloch u 1 = ∑ j : Fin 3, (u j : ℂ) • pauli j.succ := by
    ext a b; fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [projBloch, pauli, Fin.sum_univ_three] <;> ring
  have hsub2 : compProj 0 - compProj 1 = pauli 3 := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [compProj, pauli]
  rw [← hsub1, Matrix.mul_sub, Matrix.sub_mul, blochUnitary_conj_projBloch,
    blochUnitary_conj_projBloch, hsub2]

/-- Any single-qubit Bloch matrix `(I + r · σ) / 2` is unitarily diagonalizable to
`diag((1 + ‖r‖) / 2, (1 - ‖r‖) / 2)`. -/
theorem exists_unitary_diag_bloch (r : Fin 3 → ℝ) :
    ∃ U : Matrix.unitaryGroup (Fin 2) ℂ,
      U.val * (((2 : ℝ)⁻¹ : ℂ) • (pauli 0 + ∑ j : Fin 3, (r j : ℂ) • pauli j.succ)) * U.valᴴ =
        Matrix.diagonal
          ![(((1 + Real.sqrt (∑ j : Fin 3, (r j) ^ 2)) / 2 : ℝ) : ℂ),
            (((1 - Real.sqrt (∑ j : Fin 3, (r j) ^ 2)) / 2 : ℝ) : ℂ)] := by
  set μ := Real.sqrt (∑ j : Fin 3, (r j) ^ 2)
  have hsum_nn : 0 ≤ ∑ j : Fin 3, (r j) ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  by_cases hμ : μ = 0
  · have hr0 : ∀ j : Fin 3, r j = 0 := by
      have hsq : ∑ j : Fin 3, (r j) ^ 2 = 0 := by
        have := Real.sq_sqrt hsum_nn
        change μ ^ 2 = ∑ j : Fin 3, (r j) ^ 2 at this
        rw [hμ] at this; linarith
      intro j
      have hle : (r j) ^ 2 ≤ 0 := by
        rw [← hsq]
        exact Finset.single_le_sum (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
      nlinarith [sq_nonneg (r j)]
    refine ⟨1, ?_⟩
    simp only [OneMemClass.coe_one, Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one,
      hr0, Complex.ofReal_zero, zero_smul, Finset.sum_const_zero, add_zero, hμ]
    ext a b
    fin_cases a <;> fin_cases b <;> simp [pauli]
  · have hμ_pos : 0 < μ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hμ)
    have hμ_sq : μ ^ 2 = ∑ j : Fin 3, (r j) ^ 2 := Real.sq_sqrt hsum_nn
    let u : Fin 3 → ℝ := fun j => r j / μ
    have hu : ∑ j : Fin 3, (u j) ^ 2 = 1 := by
      simp only [u, div_pow, ← Finset.sum_div, ← hμ_sq]
      exact div_self (pow_ne_zero 2 hμ_pos.ne')
    refine ⟨blochUnitary u hu, ?_⟩
    have hU1 : (blochUnitary u hu).val * (blochUnitary u hu).valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (blochUnitary u hu).property
    have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
    have hscale : ∑ j : Fin 3, (r j : ℂ) • pauli j.succ =
        (μ : ℂ) • ∑ j : Fin 3, (u j : ℂ) • pauli j.succ := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul, ← Complex.ofReal_mul]
      congr 2
      dsimp only [u]
      exact (mul_div_cancel₀ (r j) hμ_pos.ne').symm
    rw [hscale, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, hp0,
      Matrix.mul_one, hU1, Matrix.mul_smul, Matrix.smul_mul, blochUnitary_conj_pauliSum u hu]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pauli, div_eq_inv_mul]
    ring

/-- Hadamard unitary `(1 / √2) ![![1, 1], ![1, -1]]`. -/
def hadamardUnitary : Matrix.unitaryGroup (Fin 2) ℂ :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  ⟨![![s, s], ![s, -s]], by
    have hsq2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    rw [Matrix.mem_unitaryGroup_iff']
    ext a b
    fin_cases a <;> fin_cases b <;> apply Complex.ext <;>
      simp [s, Matrix.star_eq_conjTranspose, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two] <;> nlinarith [hsq2]⟩

theorem hadamard_conj_pauli0_pauli1 (a b : ℂ) :
    hadamardUnitary.val * (a • pauli 0 + b • pauli 1) * hadamardUnitary.valᴴ =
      Matrix.diagonal ![a + b, a - b] := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) * (Real.sqrt 2)⁻¹ = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]; norm_num
  have hsqC : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = ((1 / 2 : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hsq]
  have hsqC' : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (2 : ℂ)⁻¹ := by
    rw [sq]; simpa [one_div] using hsqC
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamardUnitary, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  · ring_nf; rw [hsqC']; ring
  · ring
  · ring
  · ring_nf; rw [hsqC']; ring

private lemma fin2_eq (b : Fin 2) : b = 0 ∨ b = 1 := by
  fin_cases b <;> simp

/-! ## Section 2: Exact spectrum, positivity, and entropy of `pauliCorrOp N c` for all `N ≥ 2` -/

/-- Bitwise complement `¬x` on `N`-qubit bitstrings `Fin N → Fin 2`. -/
def bitFlip {N : ℕ} (x : Fin N → Fin 2) : Fin N → Fin 2 :=
  fun k => if x k = 0 then 1 else 0

theorem bitFlip_involutive {N : ℕ} (x : Fin N → Fin 2) : bitFlip (bitFlip x) = x := by
  funext k; simp only [bitFlip]; rcases fin2_eq (x k) with h | h <;> simp [h]

theorem bitFlip_injective {N : ℕ} : Function.Injective (@bitFlip N) :=
  Function.LeftInverse.injective bitFlip_involutive

theorem bitFlip_ne {N : ℕ} (hN : 1 ≤ N) (x : Fin N → Fin 2) : bitFlip x ≠ x := by
  intro h
  have h0 := congrFun h ⟨0, hN⟩
  simp only [bitFlip] at h0
  generalize x ⟨0, hN⟩ = b at h0
  fin_cases b <;> simp at h0

/-- Parity sign `(-1)^{|x|}` of an `N`-qubit bitstring `x : Fin N → Fin 2`. -/
def paritySign {N : ℕ} (x : Fin N → Fin 2) : ℝ :=
  ∏ k : Fin N, if x k = 0 then (1 : ℝ) else -1

theorem paritySign_sq {N : ℕ} (x : Fin N → Fin 2) : (paritySign x) ^ 2 = 1 := by
  unfold paritySign
  rw [← Finset.prod_pow]
  refine Finset.prod_eq_one fun k _ => ?_
  split_ifs <;> norm_num

theorem paritySign_eq_one_or_neg_one {N : ℕ} (x : Fin N → Fin 2) :
    paritySign x = 1 ∨ paritySign x = -1 :=
  sq_eq_one_iff.mp (paritySign_sq x)

theorem paritySign_bitFlip {N : ℕ} (x : Fin N → Fin 2) :
    paritySign (bitFlip x) = (-1 : ℝ) ^ N * paritySign x := by
  unfold paritySign bitFlip
  have hterm : ∀ k : Fin N,
      (if (if x k = 0 then (1 : Fin 2) else 0) = 0 then (1 : ℝ) else -1) =
        (-1 : ℝ) * (if x k = 0 then (1 : ℝ) else -1) := by
    intro k; generalize x k = b; fin_cases b <;> norm_num
  simp_rw [hterm]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem paritySign_cons_zero {k : ℕ} (y : Fin k → Fin 2) :
    paritySign (Fin.cons (0 : Fin 2) y) = paritySign y := by
  unfold paritySign
  rw [Fin.prod_univ_succ]
  simp

/-- Exact matrix entries of `σ₁^{⊗N}`. -/
theorem pauliTensor_one_apply (N : ℕ) (x y : Fin N → Fin 2) :
    pauliTensor N (fun _ => 1) x y = if x = bitFlip y then 1 else 0 := by
  unfold pauliTensor kronN
  by_cases hxy : x = bitFlip y
  · subst hxy
    simp only [↓reduceIte]
    refine Finset.prod_eq_one fun k _ => ?_
    simp only [bitFlip]; generalize y k = b; fin_cases b <;> simp [pauli]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ k : Fin N, x k ≠ bitFlip y k := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp only [bitFlip] at hk
    generalize hx : x k = a at hk
    generalize hy : y k = b at hk
    fin_cases a <;> fin_cases b <;> simp_all [pauli]

/-- Exact matrix entries of `σ₂^{⊗N}`. -/
theorem pauliTensor_two_apply (N : ℕ) (x y : Fin N → Fin 2) :
    pauliTensor N (fun _ => 2) x y =
      if x = bitFlip y then Complex.I ^ N * (paritySign y : ℂ) else 0 := by
  unfold pauliTensor kronN
  by_cases hxy : x = bitFlip y
  · subst hxy
    simp only [↓reduceIte, paritySign, Complex.ofReal_prod]
    have h1 : Complex.I ^ N = ∏ _k : Fin N, Complex.I := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    rw [h1, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    simp only [bitFlip]
    rcases fin2_eq (y k) with h | h <;> simp [h, pauli]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ k : Fin N, x k ≠ bitFlip y k := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    simp only [bitFlip] at hk
    generalize hx : x k = a at hk
    generalize hy : y k = b at hk
    fin_cases a <;> fin_cases b <;> simp_all [pauli]

/-- Exact matrix entries of `σ₃^{⊗N}`. -/
theorem pauliTensor_three_apply (N : ℕ) (x y : Fin N → Fin 2) :
    pauliTensor N (fun _ => 3) x y = if x = y then (paritySign y : ℂ) else 0 := by
  unfold pauliTensor kronN
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, paritySign, Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun k _ => ?_
    generalize x k = b; fin_cases b <;> simp [pauli]
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ k : Fin N, x k ≠ y k := by
      by_contra hall; push Not at hall; exact hxy (funext hall)
    obtain ⟨k, hk⟩ := hex
    refine Finset.prod_eq_zero (Finset.mem_univ k) ?_
    generalize hx : x k = a at hk
    generalize hy : y k = b at hk
    fin_cases a <;> fin_cases b <;> simp_all [pauli]

/-- Partition of `(Fin (k + 1) → Fin 2)` into `2^k` complementary pairs `{x, ¬x}` indexed by
`y : Fin k → Fin 2` and pair bit `b : Fin 2` (`0 ↦ Fin.cons 0 y`, `1 ↦ bitFlip (Fin.cons 0 y)`). -/
def pairEquiv (k : ℕ) : (Fin (k + 1) → Fin 2) ≃ (Fin k → Fin 2) × Fin 2 where
  toFun x := if x 0 = 0 then (Fin.tail x, 0) else (bitFlip (Fin.tail x), 1)
  invFun p := if p.2 = 0 then Fin.cons 0 p.1 else bitFlip (Fin.cons 0 p.1)
  left_inv x := by
    dsimp only
    by_cases hx : x 0 = 0
    · simp only [hx, ↓reduceIte]
      ext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [hx]
      · simp [Fin.tail]
    · have hx1 : x 0 = 1 := by
        rcases fin2_eq (x 0) with h | h
        · exact absurd h hx
        · exact h
      simp only [hx, ↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      ext i; refine Fin.cases ?_ (fun j => ?_) i
      · simp [bitFlip, hx1]
      · simp only [bitFlip, Fin.cons_succ, Fin.tail]
        rcases fin2_eq (x j.succ) with h | h <;> simp [h]
  right_inv p := by
    rcases p with ⟨y, b⟩
    dsimp only
    rcases fin2_eq b with rfl | rfl
    · simp only [↓reduceIte, Fin.cons_zero, Fin.tail_cons]
    · simp only [Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, ↓reduceIte]
      have h0 : bitFlip (Fin.cons (0 : Fin 2) y) 0 ≠ 0 := by simp [bitFlip]
      simp only [h0, ↓reduceIte]
      congr 1
      funext j
      simp only [bitFlip, Fin.tail, Fin.cons_succ]
      rcases fin2_eq (y j) with h | h <;> simp [h]

theorem pairEquiv_symm_bitFlip (k : ℕ) (y : Fin k → Fin 2) (b : Fin 2) :
    bitFlip ((pairEquiv k).symm (y, b)) = (pairEquiv k).symm (y, if b = 0 then 1 else 0) := by
  fin_cases b
  · simp [pairEquiv]
  · simp [pairEquiv, bitFlip_involutive]

/-- Direct-sum unitary on `Fin (k + 1) → Fin 2` acting by a `2 × 2` unitary `W y` on each
complementary pair `{Fin.cons 0 y, bitFlip (Fin.cons 0 y)}`. -/
def blockPairUnitary (k : ℕ) (W : (Fin k → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ) :
    Matrix.unitaryGroup (Fin (k + 1) → Fin 2) ℂ :=
  ⟨fun x x' =>
      if (pairEquiv k x).1 = (pairEquiv k x').1 then
        (W (pairEquiv k x).1).val (pairEquiv k x).2 (pairEquiv k x').2
      else 0, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext x z
    simp only [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    rw [← Equiv.sum_comp (pairEquiv k).symm, Fintype.sum_prod_type]
    simp only [Equiv.apply_symm_apply]
    rw [Finset.sum_eq_single (pairEquiv k x).1]
    · by_cases h1 : (pairEquiv k z).1 = (pairEquiv k x).1
      · simp only [↓reduceIte, h1]
        have hW := congrFun (congrFun
          (by simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (W (pairEquiv k x).1).property)
          (pairEquiv k x).2) (pairEquiv k z).2
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] at hW
        rw [hW]
        by_cases hxz : x = z
        · subst hxz; simp
        · simp only [hxz, ↓reduceIte]
          have h2 : (pairEquiv k x).2 ≠ (pairEquiv k z).2 := by
            intro heq
            apply hxz
            apply (pairEquiv k).injective
            exact Prod.ext h1.symm heq
          simp [h2]
      · simp only [↓reduceIte, h1]
        have hxz : x ≠ z := fun heq => h1 (by rw [heq])
        simp [hxz]
    · intro y _ hy
      simp [Ne.symm hy]
    · simp⟩

/-- Conjugation of a pair-block matrix `A` by `blockPairUnitary k W` acts independently by `W y`
on each `2 × 2` pair block `y`. -/
theorem blockPairUnitary_conj_diag (k : ℕ)
    (W : (Fin k → Fin 2) → Matrix.unitaryGroup (Fin 2) ℂ)
    (A : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ)
    (hblock : ∀ x x', (pairEquiv k x).1 ≠ (pairEquiv k x').1 → A x x' = 0)
    (d : (Fin k → Fin 2) → Fin 2 → ℂ)
    (hdiag : ∀ y : Fin k → Fin 2,
      (W y).val * Matrix.of (fun b b' => A ((pairEquiv k).symm (y, b)) ((pairEquiv k).symm (y, b'))) *
        (W y).valᴴ = Matrix.diagonal (d y)) :
    (blockPairUnitary k W).val * A * (blockPairUnitary k W).valᴴ =
      Matrix.diagonal (fun x => d (pairEquiv k x).1 (pairEquiv k x).2) := by
  ext x z
  simp only [Matrix.mul_apply, blockPairUnitary, Matrix.conjTranspose_apply, Matrix.diagonal_apply]
  rw [← Equiv.sum_comp (pairEquiv k).symm, Fintype.sum_prod_type]
  simp only [Equiv.apply_symm_apply]
  rw [Finset.sum_eq_single (pairEquiv k z).1]
  · have hinner : ∀ b' : Fin 2,
        (∑ u : Fin (k + 1) → Fin 2,
            (if (pairEquiv k x).1 = (pairEquiv k u).1 then
                (W (pairEquiv k x).1).val (pairEquiv k x).2 (pairEquiv k u).2 else 0) *
              A u ((pairEquiv k).symm ((pairEquiv k z).1, b'))) =
          if (pairEquiv k x).1 = (pairEquiv k z).1 then
            ∑ b : Fin 2, (W (pairEquiv k x).1).val (pairEquiv k x).2 b *
              A ((pairEquiv k).symm ((pairEquiv k x).1, b))
                ((pairEquiv k).symm ((pairEquiv k z).1, b'))
          else 0 := by
      intro b'
      rw [← Equiv.sum_comp (pairEquiv k).symm, Fintype.sum_prod_type]
      simp only [Equiv.apply_symm_apply]
      rw [Finset.sum_eq_single (pairEquiv k x).1]
      · by_cases hxz1 : (pairEquiv k x).1 = (pairEquiv k z).1
        · simp [hxz1]
        · simp only [hxz1, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          have h0 := hblock ((pairEquiv k).symm ((pairEquiv k x).1, b))
            ((pairEquiv k).symm ((pairEquiv k z).1, b')) (by simpa using hxz1)
          simp [h0]
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    simp_rw [hinner]
    by_cases hxz1 : (pairEquiv k x).1 = (pairEquiv k z).1
    · simp only [hxz1, ↓reduceIte]
      have hd := congrFun (congrFun (hdiag (pairEquiv k z).1) (pairEquiv k x).2) (pairEquiv k z).2
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply,
        Matrix.of_apply] at hd
      rw [hd]
      by_cases hxz : x = z
      · subst hxz; simp
      · simp only [hxz, ↓reduceIte]
        have h2 : (pairEquiv k x).2 ≠ (pairEquiv k z).2 := fun heq =>
          hxz ((pairEquiv k).injective (Prod.ext hxz1 heq))
        simp [h2]
    · simp only [hxz1, ↓reduceIte, zero_mul, Finset.sum_const_zero]
      have hxz : x ≠ z := fun heq => hxz1 (by rw [heq])
      simp [hxz]
  · intro y _ hy; simp [Ne.symm hy]
  · simp

/-- `pauliCorrOp (k + 1) c` is pair-block diagonal with respect to `pairEquiv k`. -/
theorem pauliCorrOp_pairBlock (k : ℕ) (c : Fin 3 → ℝ) (x x' : Fin (k + 1) → Fin 2)
    (hne : (pairEquiv k x).1 ≠ (pairEquiv k x').1) :
    pauliCorrOp (k + 1) c x x' = 0 := by
  have hneq : x ≠ x' := fun h => hne (by rw [h])
  have hneq_flip : x ≠ bitFlip x' := by
    intro h
    apply hne
    have h1 : (pairEquiv k x).1 = (pairEquiv k (bitFlip x')).1 := by rw [h]
    have h2 : (pairEquiv k (bitFlip x')).1 = (pairEquiv k x').1 := by
      have hx' : x' = (pairEquiv k).symm (pairEquiv k x') := ((pairEquiv k).symm_apply_apply x').symm
      conv_lhs => rw [hx']
      rw [pairEquiv_symm_bitFlip, Equiv.apply_symm_apply]
    exact h1.trans h2
  unfold pauliCorrOp
  have hp0 : pauliTensor (k + 1) 0 = (1 : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ) :=
    kronN_pauli_zero (k + 1)
  rw [hp0, Fin.sum_univ_three]
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, hneq, ↓reduceIte, smul_eq_mul]
  change ((2 ^ (k + 1) : ℝ)⁻¹ : ℂ) *
      (0 + ((c 0 : ℂ) * pauliTensor (k + 1) (fun _ => 1) x x' +
        (c 1 : ℂ) * pauliTensor (k + 1) (fun _ => 2) x x' +
        (c 2 : ℂ) * pauliTensor (k + 1) (fun _ => 3) x x')) = 0
  rw [pauliTensor_one_apply, pauliTensor_two_apply, pauliTensor_three_apply]
  simp [hneq, hneq_flip]

/-- Explicit unitary diagonalization of `pauliCorrOp (2 * v + 1) c` (odd `N = 2v + 1`):
`2^{2v}` eigenvalues each of `(1 + ξ) / 2^{2v + 1}` and `(1 - ξ) / 2^{2v + 1}`,
where `ξ = √(c₁² + c₂² + c₃²)`. -/
theorem pauliCorrOp_odd_exists_unitary_diag (v : ℕ) (c : Fin 3 → ℝ) :
    let ξ := Real.sqrt (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
    ∃ U : Matrix.unitaryGroup (Fin (2 * v + 1) → Fin 2) ℂ,
      U.val * pauliCorrOp (2 * v + 1) c * U.valᴴ =
        Matrix.diagonal (fun x =>
          if (pairEquiv (2 * v) x).2 = 0 then (((1 + ξ) / 2 ^ (2 * v + 1) : ℝ) : ℂ)
          else (((1 - ξ) / 2 ^ (2 * v + 1) : ℝ) : ℂ)) := by
  dsimp only
  set ξ := Real.sqrt (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
  have hIpow : Complex.I ^ (2 * v + 1) = (((-1 : ℝ) ^ v : ℝ) : ℂ) * Complex.I := by
    rw [pow_succ, pow_mul, Complex.I_sq]
    push_cast; rfl
  let r : (Fin (2 * v) → Fin 2) → Fin 3 → ℝ := fun y =>
    ![c 0, (-1 : ℝ) ^ v * paritySign y * c 1, paritySign y * c 2]
  have hr_norm : ∀ y : Fin (2 * v) → Fin 2, Real.sqrt (∑ j : Fin 3, (r y j) ^ 2) = ξ := by
    intro y
    dsimp only [ξ]
    congr 1
    rw [Fin.sum_univ_three]
    simp only [r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, mul_pow]
    have hp1 : ((-1 : ℝ) ^ v) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
    rw [hp1, paritySign_sq]
    ring
  have hW_ex : ∀ y : Fin (2 * v) → Fin 2,
      ∃ W : Matrix.unitaryGroup (Fin 2) ℂ,
        W.val * Matrix.of (fun b b' => pauliCorrOp (2 * v + 1) c
            ((pairEquiv (2 * v)).symm (y, b)) ((pairEquiv (2 * v)).symm (y, b'))) * W.valᴴ =
          Matrix.diagonal ![(((1 + ξ) / 2 ^ (2 * v + 1) : ℝ) : ℂ),
                            (((1 - ξ) / 2 ^ (2 * v + 1) : ℝ) : ℂ)] := by
    intro y
    obtain ⟨W, hW⟩ := exists_unitary_diag_bloch (r y)
    rw [hr_norm y] at hW
    refine ⟨W, ?_⟩
    have hblock_eq :
        Matrix.of (fun b b' => pauliCorrOp (2 * v + 1) c
            ((pairEquiv (2 * v)).symm (y, b)) ((pairEquiv (2 * v)).symm (y, b'))) =
          (((2 ^ (2 * v) : ℝ)⁻¹ : ℂ)) •
            (((2 : ℝ)⁻¹ : ℂ) • (pauli 0 + ∑ j : Fin 3, (r y j : ℂ) • pauli j.succ)) := by
      have hp0 : pauliTensor (2 * v + 1) 0 =
          (1 : Matrix (Fin (2 * v + 1) → Fin 2) (Fin (2 * v + 1) → Fin 2) ℂ) :=
        kronN_pauli_zero (2 * v + 1)
      have hne01 : (pairEquiv (2 * v)).symm (y, 0) ≠ (pairEquiv (2 * v)).symm (y, 1) := by
        intro h; have := (pairEquiv (2 * v)).symm.injective h; simp at this
      have hflip0 : bitFlip ((pairEquiv (2 * v)).symm (y, 0)) = (pairEquiv (2 * v)).symm (y, 1) := by
        rw [pairEquiv_symm_bitFlip]; simp
      have hflip1 : bitFlip ((pairEquiv (2 * v)).symm (y, 1)) = (pairEquiv (2 * v)).symm (y, 0) := by
        rw [pairEquiv_symm_bitFlip]; simp
      have hs0 : paritySign ((pairEquiv (2 * v)).symm (y, 0)) = paritySign y := by
        simp [pairEquiv, paritySign_cons_zero]
      have hs1 : paritySign ((pairEquiv (2 * v)).symm (y, 1)) = -paritySign y := by
        rw [← hflip0, paritySign_bitFlip, hs0, pow_succ, pow_mul]
        norm_num
      ext a b
      unfold pauliCorrOp
      rw [hp0, Fin.sum_univ_three]
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul,
        Fin.sum_univ_three]
      change ((2 ^ (2 * v + 1) : ℝ)⁻¹ : ℂ) *
          ((if (pairEquiv (2 * v)).symm (y, a) = (pairEquiv (2 * v)).symm (y, b) then (1 : ℂ) else 0) +
            ((c 0 : ℂ) * pauliTensor (2 * v + 1) (fun _ => 1)
                ((pairEquiv (2 * v)).symm (y, a)) ((pairEquiv (2 * v)).symm (y, b)) +
              (c 1 : ℂ) * pauliTensor (2 * v + 1) (fun _ => 2)
                ((pairEquiv (2 * v)).symm (y, a)) ((pairEquiv (2 * v)).symm (y, b)) +
              (c 2 : ℂ) * pauliTensor (2 * v + 1) (fun _ => 3)
                ((pairEquiv (2 * v)).symm (y, a)) ((pairEquiv (2 * v)).symm (y, b)))) = _
      rw [pauliTensor_one_apply, pauliTensor_two_apply, pauliTensor_three_apply]
      have hpowC : ((2 ^ (2 * v + 1) : ℝ)⁻¹ : ℂ) = ((2 ^ (2 * v) : ℝ)⁻¹ : ℂ) * ((2 : ℝ)⁻¹ : ℂ) := by
        push_cast; rw [pow_succ, mul_inv]
      rw [hpowC]
      fin_cases a <;> fin_cases b <;>
        simp [hflip0, hflip1, hne01, hne01.symm, hs0, hs1, hIpow, pauli, r] <;> ring
    rw [hblock_eq, Matrix.mul_smul, Matrix.smul_mul, hW]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [pow_succ, div_eq_inv_mul] <;> ring
  choose W hW using hW_ex
  refine ⟨blockPairUnitary (2 * v) W, ?_⟩
  have hdiag := blockPairUnitary_conj_diag (2 * v) W (pauliCorrOp (2 * v + 1) c)
    (pauliCorrOp_pairBlock (2 * v) c)
    (fun _ => ![(((1 + ξ) / 2 ^ (2 * v + 1) : ℝ) : ℂ), (((1 - ξ) / 2 ^ (2 * v + 1) : ℝ) : ℂ)])
    hW
  rw [hdiag]
  congr 1
  funext x
  generalize (pairEquiv (2 * v) x).2 = b
  fin_cases b <;> simp

/-- Exact positivity criterion for odd `N = 2v + 1`:
`pauliCorrOp (2v + 1) c` is positive semidefinite iff `c₁² + c₂² + c₃² ≤ 1`. -/
theorem pauliCorrOp_odd_posSemidef_iff (v : ℕ) (c : Fin 3 → ℝ) :
    (pauliCorrOp (2 * v + 1) c).PosSemidef ↔ c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≤ 1 := by
  obtain ⟨U, hU⟩ := pauliCorrOp_odd_exists_unitary_diag v c
  set ξ := Real.sqrt (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
  have hU1 : U.val * U.valᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
  have hU2 : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hconj_iff : (pauliCorrOp (2 * v + 1) c).PosSemidef ↔
      (U.val * pauliCorrOp (2 * v + 1) c * U.valᴴ).PosSemidef := by
    constructor
    · intro h; exact h.mul_mul_conjTranspose_same U.val
    · intro h
      have hback : pauliCorrOp (2 * v + 1) c =
          U.valᴴ * (U.val * pauliCorrOp (2 * v + 1) c * U.valᴴ) * U.valᴴᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
        calc pauliCorrOp (2 * v + 1) c
            = 1 * pauliCorrOp (2 * v + 1) c * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
          _ = (U.valᴴ * U.val) * pauliCorrOp (2 * v + 1) c * (U.valᴴ * U.val) := by rw [hU2]
          _ = U.valᴴ * (U.val * pauliCorrOp (2 * v + 1) c * U.valᴴ) * U.val := by
                simp only [Matrix.mul_assoc]
      rw [hback]
      exact h.mul_mul_conjTranspose_same U.valᴴ
  rw [hconj_iff, hU, Matrix.posSemidef_diagonal_iff]
  have h2pos : (0 : ℝ) < 2 ^ (2 * v + 1) := by positivity
  constructor
  · intro h
    let x₁ := (pairEquiv (2 * v)).symm (fun _ => 0, 1)
    have hx₁ := h x₁
    simp only [x₁, Equiv.apply_symm_apply, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      ↓reduceIte, Complex.zero_le_real] at hx₁
    have hξle : ξ ≤ 1 := by
      have : 0 ≤ 1 - ξ := by
        have := mul_nonneg hx₁ h2pos.le
        rwa [div_mul_cancel₀ _ h2pos.ne'] at this
      linarith
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) hξle 2
    rw [Real.sq_sqrt (by positivity)] at hsq
    simpa using hsq
  · intro hsum x
    have hξle : ξ ≤ 1 := le_trans (Real.sqrt_le_sqrt hsum) (by norm_num)
    have hξnn : 0 ≤ ξ := Real.sqrt_nonneg _
    split_ifs
    · exact Complex.zero_le_real.mpr (div_nonneg (by linarith) h2pos.le)
    · exact Complex.zero_le_real.mpr (div_nonneg (by linarith) h2pos.le)

/-- Explicit unitary diagonalization of `pauliCorrOp (k + 1) c` for any odd `k` (so `k + 1`
is even `≥ 2`, with half-index `m = (k + 1) / 2`) via the fixed pair-block Hadamard unitary. -/
theorem pauliCorrOp_even_exists_unitary_diag (k m : ℕ) (hkm : k + 1 = 2 * m) (c : Fin 3 → ℝ) :
    let U := blockPairUnitary k (fun _ => hadamardUnitary)
    U.val * pauliCorrOp (k + 1) c * U.valᴴ =
      Matrix.diagonal (fun x =>
        let s := paritySign (pairEquiv k x).1
        let t : ℝ := if (pairEquiv k x).2 = 0 then 1 else -1
        (((1 + s * c 2 + t * (c 0 + (-1 : ℝ) ^ m * s * c 1)) / 2 ^ (k + 1) : ℝ) : ℂ)) := by
  dsimp only
  have hIpow : Complex.I ^ (k + 1) = (((-1 : ℝ) ^ m : ℝ) : ℂ) := by
    rw [hkm, pow_mul, Complex.I_sq]; push_cast; rfl
  have hdiag : ∀ y : Fin k → Fin 2,
      hadamardUnitary.val *
        Matrix.of (fun b b' => pauliCorrOp (k + 1) c
          ((pairEquiv k).symm (y, b)) ((pairEquiv k).symm (y, b'))) *
        hadamardUnitary.valᴴ =
        Matrix.diagonal
          ![(((1 + paritySign y * c 2 + (c 0 + (-1 : ℝ) ^ m * paritySign y * c 1)) /
                2 ^ (k + 1) : ℝ) : ℂ),
            (((1 + paritySign y * c 2 - (c 0 + (-1 : ℝ) ^ m * paritySign y * c 1)) /
                2 ^ (k + 1) : ℝ) : ℂ)] := by
    intro y
    have hblock_eq :
        Matrix.of (fun b b' => pauliCorrOp (k + 1) c
          ((pairEquiv k).symm (y, b)) ((pairEquiv k).symm (y, b'))) =
          ((2 ^ (k + 1) : ℝ)⁻¹ : ℂ) •
            ((((1 + paritySign y * c 2 : ℝ) : ℂ)) • pauli 0 +
              (((c 0 + (-1 : ℝ) ^ m * paritySign y * c 1 : ℝ) : ℂ)) • pauli 1) := by
      have hp0 : pauliTensor (k + 1) 0 =
          (1 : Matrix (Fin (k + 1) → Fin 2) (Fin (k + 1) → Fin 2) ℂ) :=
        kronN_pauli_zero (k + 1)
      have hne01 : (pairEquiv k).symm (y, 0) ≠ (pairEquiv k).symm (y, 1) := by
        intro h; have := (pairEquiv k).symm.injective h; simp at this
      have hflip0 : bitFlip ((pairEquiv k).symm (y, 0)) = (pairEquiv k).symm (y, 1) := by
        rw [pairEquiv_symm_bitFlip]; simp
      have hflip1 : bitFlip ((pairEquiv k).symm (y, 1)) = (pairEquiv k).symm (y, 0) := by
        rw [pairEquiv_symm_bitFlip]; simp
      have hs0 : paritySign ((pairEquiv k).symm (y, 0)) = paritySign y := by
        simp [pairEquiv, paritySign_cons_zero]
      have hs1 : paritySign ((pairEquiv k).symm (y, 1)) = paritySign y := by
        rw [← hflip0, paritySign_bitFlip, hs0, hkm, pow_mul]; norm_num
      ext a b
      unfold pauliCorrOp
      rw [hp0, Fin.sum_univ_three]
      simp only [Matrix.of_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, smul_eq_mul]
      change ((2 ^ (k + 1) : ℝ)⁻¹ : ℂ) *
          ((if (pairEquiv k).symm (y, a) = (pairEquiv k).symm (y, b) then (1 : ℂ) else 0) +
            ((c 0 : ℂ) * pauliTensor (k + 1) (fun _ => 1)
                ((pairEquiv k).symm (y, a)) ((pairEquiv k).symm (y, b)) +
              (c 1 : ℂ) * pauliTensor (k + 1) (fun _ => 2)
                ((pairEquiv k).symm (y, a)) ((pairEquiv k).symm (y, b)) +
              (c 2 : ℂ) * pauliTensor (k + 1) (fun _ => 3)
                ((pairEquiv k).symm (y, a)) ((pairEquiv k).symm (y, b)))) = _
      rw [pauliTensor_one_apply, pauliTensor_two_apply, pauliTensor_three_apply]
      fin_cases a <;> fin_cases b <;>
        simp [hflip0, hflip1, hne01, hne01.symm, hs0, hs1, hIpow, pauli] <;> ring
    rw [hblock_eq, Matrix.mul_smul, Matrix.smul_mul, hadamard_conj_pauli0_pauli1]
    ext a b
    fin_cases a <;> fin_cases b <;>
      simp [div_eq_inv_mul]
  rw [blockPairUnitary_conj_diag k (fun _ => hadamardUnitary)
    (pauliCorrOp (k + 1) c) (pauliCorrOp_pairBlock k c) _ hdiag]
  congr 1
  funext x
  generalize (pairEquiv k x).2 = b
  fin_cases b <;> simp [sub_eq_add_neg]

/-- Helper: among all `y : Fin k → Fin 2` with `k ≥ 1`, exactly `2^(k - 1)` have `paritySign y = 1`
and `2^(k - 1)` have `paritySign y = -1`. -/
theorem card_paritySign_eq (k : ℕ) (hk : 1 ≤ k) :
    (Finset.univ.filter fun y : Fin k → Fin 2 => paritySign y = 1).card = 2 ^ (k - 1) ∧
    (Finset.univ.filter fun y : Fin k → Fin 2 => paritySign y = -1).card = 2 ^ (k - 1) := by
  let flip0 : (Fin k → Fin 2) → (Fin k → Fin 2) := fun y i =>
    if i.val = 0 then (if y i = 0 then 1 else 0) else y i
  have hflip0_inv : ∀ y, flip0 (flip0 y) = y := by
    intro y; funext i; dsimp only [flip0]
    by_cases h : i.val = 0
    · simp only [h, ↓reduceIte]
      rcases fin2_eq (y i) with hb | hb <;> simp [hb]
    · simp [h]
  have hflip0_sign : ∀ y, paritySign (flip0 y) = -paritySign y := by
    intro y
    unfold paritySign
    let i0 : Fin k := ⟨0, hk⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0),
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have herase :
        (∏ i ∈ Finset.univ.erase i0, if flip0 y i = 0 then (1 : ℝ) else -1) =
          ∏ i ∈ Finset.univ.erase i0, if y i = 0 then (1 : ℝ) else -1 := by
      refine Finset.prod_congr rfl fun i hi => ?_
      have hne : i.val ≠ 0 := fun h => (Finset.mem_erase.mp hi).1 (Fin.ext h)
      simp [flip0, hne]
    rw [herase]
    have h0 : (if flip0 y i0 = 0 then (1 : ℝ) else -1) = -(if y i0 = 0 then (1 : ℝ) else -1) := by
      simp only [flip0, i0, ↓reduceIte]
      generalize y ⟨0, hk⟩ = b; fin_cases b <;> norm_num
    rw [h0, neg_mul]
  let Spos := Finset.univ.filter fun y : Fin k → Fin 2 => paritySign y = 1
  let Sneg := Finset.univ.filter fun y : Fin k → Fin 2 => paritySign y = -1
  have hcard_eq : Spos.card = Sneg.card := by
    refine Finset.card_bij (fun y _ => flip0 y) ?_ ?_ ?_
    · intro y hy
      simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hflip0_sign, hy]
    · intro y₁ _ y₂ _ h
      have := congrArg flip0 h
      rwa [hflip0_inv, hflip0_inv] at this
    · intro y hy
      refine ⟨flip0 y, ?_, hflip0_inv y⟩
      simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
      rw [hflip0_sign, hy]; norm_num
  have hdisj : Disjoint Spos Sneg := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    linarith
  have hunion : Spos ∪ Sneg = Finset.univ := by
    ext y
    simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    exact paritySign_eq_one_or_neg_one y
  have htot : Spos.card + Sneg.card = 2 ^ k := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin]
  have hpow : 2 ^ k = 2 * 2 ^ (k - 1) := by
    conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
  have h2 : 2 * Spos.card = 2 * 2 ^ (k - 1) := by omega
  have hspos : Spos.card = 2 ^ (k - 1) := Nat.eq_of_mul_eq_mul_left (by norm_num) h2
  exact ⟨hspos, hcard_eq.symm.trans hspos⟩

/-- Exact positivity criterion for `N = 4v - 2` (`N = 4*v + 2`, `v ≥ 0`):
`pauliCorrOp (4*v + 2) c` is positive semidefinite iff all four combinations
`1 - c₁ - c₂ - c₃`, `1 - c₁ + c₂ + c₃`, `1 + c₁ - c₂ + c₃`, `1 + c₁ + c₂ - c₃` are `≥ 0`. -/
theorem pauliCorrOp_mod4_eq2_posSemidef_iff (v : ℕ) (c : Fin 3 → ℝ) :
    (pauliCorrOp (4 * v + 2) c).PosSemidef ↔
      0 ≤ 1 - c 0 - c 1 - c 2 ∧ 0 ≤ 1 - c 0 + c 1 + c 2 ∧
      0 ≤ 1 + c 0 - c 1 + c 2 ∧ 0 ≤ 1 + c 0 + c 1 - c 2 := by
  have hdiag := pauliCorrOp_even_exists_unitary_diag (4 * v + 1) (2 * v + 1) (by omega) c
  set U := blockPairUnitary (4 * v + 1) (fun _ => hadamardUnitary)
  have hU2 : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hconj_iff : (pauliCorrOp (4 * v + 2) c).PosSemidef ↔
      (U.val * pauliCorrOp (4 * v + 2) c * U.valᴴ).PosSemidef := by
    constructor
    · intro h; exact h.mul_mul_conjTranspose_same U.val
    · intro h
      have hback : pauliCorrOp (4 * v + 2) c =
          U.valᴴ * (U.val * pauliCorrOp (4 * v + 2) c * U.valᴴ) * U.valᴴᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
        calc pauliCorrOp (4 * v + 2) c
            = 1 * pauliCorrOp (4 * v + 2) c * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
          _ = (U.valᴴ * U.val) * pauliCorrOp (4 * v + 2) c * (U.valᴴ * U.val) := by rw [hU2]
          _ = U.valᴴ * (U.val * pauliCorrOp (4 * v + 2) c * U.valᴴ) * U.val := by
                simp only [Matrix.mul_assoc]
      rw [hback]; exact h.mul_mul_conjTranspose_same U.valᴴ
  have hpow : (-1 : ℝ) ^ (2 * v + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  have h2pos : (0 : ℝ) < 2 ^ (4 * v + 2) := by positivity
  rw [hconj_iff, hdiag, Matrix.posSemidef_diagonal_iff]
  have hcard := card_paritySign_eq (4 * v + 1) (by omega)
  have hex_pos : ∃ y : Fin (4 * v + 1) → Fin 2, paritySign y = 1 := by
    have hne : (Finset.univ.filter fun y : Fin (4 * v + 1) → Fin 2 =>
        paritySign y = 1).Nonempty := by
      rw [← Finset.card_pos, hcard.1]; positivity
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  have hex_neg : ∃ y : Fin (4 * v + 1) → Fin 2, paritySign y = -1 := by
    have hne : (Finset.univ.filter fun y : Fin (4 * v + 1) → Fin 2 =>
        paritySign y = -1).Nonempty := by
      rw [← Finset.card_pos, hcard.2]; positivity
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  constructor
  · intro h
    obtain ⟨yp, hyp⟩ := hex_pos
    obtain ⟨yn, hyn⟩ := hex_neg
    have hev : ∀ (y : Fin (4 * v + 1) → Fin 2) (b : Fin 2), 0 ≤ 1 + paritySign y * c 2 +
        (if b = 0 then (1 : ℝ) else -1) * (c 0 + (-1 : ℝ) ^ (2 * v + 1) * paritySign y * c 1) := by
      intro y b
      have hx := h ((pairEquiv (4 * v + 1)).symm (y, b))
      simp only [Equiv.apply_symm_apply, Complex.zero_le_real] at hx
      have := mul_nonneg hx h2pos.le
      rwa [div_mul_cancel₀ _ h2pos.ne'] at this
    have h1 := hev yn 1; rw [hyn, hpow] at h1; norm_num at h1
    have h2 := hev yp 1; rw [hyp, hpow] at h2; norm_num at h2
    have h3 := hev yp 0; rw [hyp, hpow] at h3; norm_num at h3
    have h4 := hev yn 0; rw [hyn, hpow] at h4; norm_num at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩ x
    simp only [Complex.zero_le_real, hpow]
    refine div_nonneg ?_ h2pos.le
    rcases paritySign_eq_one_or_neg_one (pairEquiv (4 * v + 1) x).1 with hs | hs
    · rw [hs]; generalize (pairEquiv (4 * v + 1) x).2 = b; fin_cases b <;> simp <;> linarith
    · rw [hs]; generalize (pairEquiv (4 * v + 1) x).2 = b; fin_cases b <;> simp <;> linarith

/-- Exact positivity criterion for `N = 4v` (`N = 4*v + 4`, `v ≥ 0`):
`pauliCorrOp (4*v + 4) c` is positive semidefinite iff all four combinations
`1 + c₁ - c₂ - c₃`, `1 - c₁ + c₂ - c₃`, `1 - c₁ - c₂ + c₃`, `1 + c₁ + c₂ + c₃` are `≥ 0`. -/
theorem pauliCorrOp_mod4_eq0_posSemidef_iff (v : ℕ) (c : Fin 3 → ℝ) :
    (pauliCorrOp (4 * v + 4) c).PosSemidef ↔
      0 ≤ 1 + c 0 - c 1 - c 2 ∧ 0 ≤ 1 - c 0 + c 1 - c 2 ∧
      0 ≤ 1 - c 0 - c 1 + c 2 ∧ 0 ≤ 1 + c 0 + c 1 + c 2 := by
  have hdiag := pauliCorrOp_even_exists_unitary_diag (4 * v + 3) (2 * v + 2) (by omega) c
  set U := blockPairUnitary (4 * v + 3) (fun _ => hadamardUnitary)
  have hU2 : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hconj_iff : (pauliCorrOp (4 * v + 4) c).PosSemidef ↔
      (U.val * pauliCorrOp (4 * v + 4) c * U.valᴴ).PosSemidef := by
    constructor
    · intro h; exact h.mul_mul_conjTranspose_same U.val
    · intro h
      have hback : pauliCorrOp (4 * v + 4) c =
          U.valᴴ * (U.val * pauliCorrOp (4 * v + 4) c * U.valᴴ) * U.valᴴᴴ := by
        rw [Matrix.conjTranspose_conjTranspose]
        calc pauliCorrOp (4 * v + 4) c
            = 1 * pauliCorrOp (4 * v + 4) c * 1 := by rw [Matrix.one_mul, Matrix.mul_one]
          _ = (U.valᴴ * U.val) * pauliCorrOp (4 * v + 4) c * (U.valᴴ * U.val) := by rw [hU2]
          _ = U.valᴴ * (U.val * pauliCorrOp (4 * v + 4) c * U.valᴴ) * U.val := by
                simp only [Matrix.mul_assoc]
      rw [hback]; exact h.mul_mul_conjTranspose_same U.valᴴ
  have hpow : (-1 : ℝ) ^ (2 * v + 2) = 1 := by
    rw [show 2 * v + 2 = 2 * (v + 1) by ring, pow_mul]; norm_num
  have h2pos : (0 : ℝ) < 2 ^ (4 * v + 4) := by positivity
  rw [hconj_iff, hdiag, Matrix.posSemidef_diagonal_iff]
  have hcard := card_paritySign_eq (4 * v + 3) (by omega)
  have hex_pos : ∃ y : Fin (4 * v + 3) → Fin 2, paritySign y = 1 := by
    have hne : (Finset.univ.filter fun y : Fin (4 * v + 3) → Fin 2 =>
        paritySign y = 1).Nonempty := by
      rw [← Finset.card_pos, hcard.1]; positivity
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  have hex_neg : ∃ y : Fin (4 * v + 3) → Fin 2, paritySign y = -1 := by
    have hne : (Finset.univ.filter fun y : Fin (4 * v + 3) → Fin 2 =>
        paritySign y = -1).Nonempty := by
      rw [← Finset.card_pos, hcard.2]; positivity
    obtain ⟨y, hy⟩ := hne
    exact ⟨y, (Finset.mem_filter.mp hy).2⟩
  constructor
  · intro h
    obtain ⟨yp, hyp⟩ := hex_pos
    obtain ⟨yn, hyn⟩ := hex_neg
    have hev : ∀ (y : Fin (4 * v + 3) → Fin 2) (b : Fin 2), 0 ≤ 1 + paritySign y * c 2 +
        (if b = 0 then (1 : ℝ) else -1) *
          (c 0 + (-1 : ℝ) ^ (2 * v + 2) * paritySign y * c 1) := by
      intro y b
      have hx := h ((pairEquiv (4 * v + 3)).symm (y, b))
      simp only [Equiv.apply_symm_apply, Complex.zero_le_real] at hx
      have := mul_nonneg hx h2pos.le
      rwa [div_mul_cancel₀ _ h2pos.ne'] at this
    have h1 := hev yn 0; rw [hyn, hpow] at h1; norm_num at h1
    have h2 := hev yn 1; rw [hyn, hpow] at h2; norm_num at h2
    have h3 := hev yp 1; rw [hyp, hpow] at h3; norm_num at h3
    have h4 := hev yp 0; rw [hyp, hpow] at h4; norm_num at h4
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨h1, h2, h3, h4⟩ x
    simp only [Complex.zero_le_real, hpow]
    refine div_nonneg ?_ h2pos.le
    rcases paritySign_eq_one_or_neg_one (pairEquiv (4 * v + 3) x).1 with hs | hs
    · rw [hs]; generalize (pairEquiv (4 * v + 3) x).2 = b; fin_cases b <;> simp <;> linarith
    · rw [hs]; generalize (pairEquiv (4 * v + 3) x).2 = b; fin_cases b <;> simp <;> linarith

/-- Package a valid `pauliCorrOp N c` (`N ≥ 1`, `PosSemidef`) as a Qatlib `MState`. -/
def pauliCorrMState (N : ℕ) (hN : 1 ≤ N) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp N c).PosSemidef) : MState (Fin N → Fin 2) where
  M := ⟨pauliCorrOp N c, hpsd.1⟩
  nonneg := HermitianMat.zero_le_iff.mpr hpsd
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (Matrix.trace (pauliCorrOp N c)).re = 1
    rw [pauliCorrOp_trace N hN c]
    simp

/-- Exact base-2 von Neumann entropy of odd-`N` (`N = 2v + 1`) Pauli-correlation states
(Eq. (5), Eq. (22), and Proof 1): `S_bit(ρ) = (2v + 1) - (1 / 2) paperH ξ`. -/
theorem pauliCorrMState_odd_S_bit (v : ℕ) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp (2 * v + 1) c).PosSemidef) :
    S_bit (pauliCorrMState (2 * v + 1) (by omega) c hpsd) =
      (2 * v + 1 : ℝ) - (1 / 2) * paperH (Real.sqrt (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)) := by
  have hsum : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≤ 1 := (pauliCorrOp_odd_posSemidef_iff v c).mp hpsd
  set ξ := Real.sqrt (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)
  have hξ0 : 0 ≤ ξ := Real.sqrt_nonneg _
  have hξ1 : ξ ≤ 1 := le_trans (Real.sqrt_le_sqrt hsum) (by norm_num)
  obtain ⟨U, hU⟩ := pauliCorrOp_odd_exists_unitary_diag v c
  let D : ℝ := 2 ^ (2 * v + 1)
  have hD : 0 < D := by positivity
  let d : (Fin (2 * v + 1) → Fin 2) → ℝ := fun x =>
    if (pairEquiv (2 * v) x).2 = 0 then (1 + ξ) / D else (1 - ξ) / D
  have hd_nn : ∀ x, 0 ≤ d x := fun x => by
    dsimp only [d]; split_ifs <;> exact div_nonneg (by linarith) hD.le
  have hd_sum : ∑ x, d x = 1 := by
    rw [← Equiv.sum_comp (pairEquiv (2 * v)).symm, Fintype.sum_prod_type]
    simp only [d, Equiv.apply_symm_apply, Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    dsimp only [D]
    push_cast
    rw [pow_succ]
    field_simp
    ring
  have hU' : ((pauliCorrMState (2 * v + 1) (by omega) c hpsd).uConj U).m =
      Matrix.diagonal (fun x => (d x : ℂ)) := by
    change U.val * pauliCorrOp (2 * v + 1) c * U.valᴴ = _
    rw [hU]
    congr 1; funext x; dsimp only [d, D]; split_ifs <;> rfl
  rw [S_bit_of_uConj_diagonal _ U d hd_nn hd_sum hU']
  rw [← Equiv.sum_comp (pairEquiv (2 * v)).symm, Fintype.sum_prod_type]
  simp only [d, Equiv.apply_symm_apply, Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
    Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul, mul_div_assoc, add_div, negMulLog_div_scale (by linarith) hD,
    negMulLog_div_scale (by linarith) hD]
  have hlogD : Real.logb 2 D = (2 * v + 1 : ℝ) := by
    dsimp only [D]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    push_cast; ring
  rw [hlogD]
  unfold paperH
  dsimp only [D]
  push_cast
  rw [pow_succ]
  field_simp
  ring

/-- Exact base-2 von Neumann entropy of `N = 4v - 2` (`4*v + 2`) Pauli-correlation states (Proof 1):
`S_bit(ρ) = (4v + 2) - (1/4) (qlog(1-c₁-c₂-c₃) + qlog(1-c₁+c₂+c₃) + qlog(1+c₁-c₂+c₃) + qlog(1+c₁+c₂-c₃))`. -/
theorem pauliCorrMState_mod4_eq2_S_bit (v : ℕ) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp (4 * v + 2) c).PosSemidef) :
    S_bit (pauliCorrMState (4 * v + 2) (by omega) c hpsd) =
      (4 * v + 2 : ℝ) -
        (1 / 4) * (qlog (1 - c 0 - c 1 - c 2) + qlog (1 - c 0 + c 1 + c 2) +
          qlog (1 + c 0 - c 1 + c 2) + qlog (1 + c 0 + c 1 - c 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := (pauliCorrOp_mod4_eq2_posSemidef_iff v c).mp hpsd
  have hdiag := pauliCorrOp_even_exists_unitary_diag (4 * v + 1) (2 * v + 1) (by omega) c
  set k := 4 * v + 1
  have hpow : (-1 : ℝ) ^ (2 * v + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  let D : ℝ := 2 ^ (4 * v + 2)
  have hD : 0 < D := by positivity
  let U : Matrix.unitaryGroup (Fin (4 * v + 2) → Fin 2) ℂ :=
    blockPairUnitary k (fun _ => hadamardUnitary)
  let d : (Fin (4 * v + 2) → Fin 2) → ℝ := fun x =>
    let s := paritySign (pairEquiv k x).1
    let t : ℝ := if (pairEquiv k x).2 = 0 then 1 else -1
    (1 + s * c 2 + t * (c 0 - s * c 1)) / D
  have hd_nn : ∀ x, 0 ≤ d x := fun x => by
    dsimp only [d]
    refine div_nonneg ?_ hD.le
    rcases paritySign_eq_one_or_neg_one (pairEquiv k x).1 with hs | hs
    · rw [hs]; generalize (pairEquiv k x).2 = b; fin_cases b <;> simp <;> linarith
    · rw [hs]; generalize (pairEquiv k x).2 = b; fin_cases b <;> simp <;> linarith
  have hsum_split : ∀ f : ℝ → ℝ,
      (∑ x : Fin (4 * v + 2) → Fin 2, f (d x)) =
        (2 ^ (4 * v) : ℝ) *
          (f ((1 - c 0 - c 1 - c 2) / D) + f ((1 - c 0 + c 1 + c 2) / D) +
            f ((1 + c 0 - c 1 + c 2) / D) + f ((1 + c 0 + c 1 - c 2) / D)) := by
    intro f
    rw [← Equiv.sum_comp (pairEquiv k).symm, Fintype.sum_prod_type]
    simp only [d, Equiv.apply_symm_apply, Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    let Spos := Finset.univ.filter fun y : Fin k → Fin 2 => paritySign y = 1
    let Sneg := Finset.univ.filter fun y : Fin k → Fin 2 => paritySign y = -1
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro y ha hb
      simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; linarith
    have hunion : Spos ∪ Sneg = Finset.univ := by
      ext y; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact paritySign_eq_one_or_neg_one y
    rw [← hunion, Finset.sum_union hdisj]
    have hpos_sum : (∑ y ∈ Spos,
        (f ((1 + paritySign y * c 2 + 1 * (c 0 - paritySign y * c 1)) / D) +
         f ((1 + paritySign y * c 2 + -1 * (c 0 - paritySign y * c 1)) / D))) =
        (Spos.card : ℝ) * (f ((1 + c 0 - c 1 + c 2) / D) + f ((1 - c 0 + c 1 + c 2) / D)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hs := (Finset.mem_filter.mp hy).2
      rw [hs]; ring_nf
    have hneg_sum : (∑ y ∈ Sneg,
        (f ((1 + paritySign y * c 2 + 1 * (c 0 - paritySign y * c 1)) / D) +
         f ((1 + paritySign y * c 2 + -1 * (c 0 - paritySign y * c 1)) / D))) =
        (Sneg.card : ℝ) * (f ((1 + c 0 + c 1 - c 2) / D) + f ((1 - c 0 - c 1 - c 2) / D)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hs := (Finset.mem_filter.mp hy).2
      rw [hs]; ring_nf
    rw [hpos_sum, hneg_sum]
    have hcard := card_paritySign_eq k (by omega)
    have hsub : k - 1 = 4 * v := by omega
    rw [hcard.1, hcard.2, hsub]
    push_cast
    ring
  have hd_sum : ∑ x, d x = 1 := by
    have := hsum_split id
    simp only [id_eq] at this
    rw [this]
    dsimp only [D]
    have hpow2 : (2 : ℝ) ^ (4 * v + 2) = 4 * (2 : ℝ) ^ (4 * v) := by
      rw [pow_add]; norm_num; ring
    rw [hpow2]
    have hpos4 : (2 : ℝ) ^ (4 * v) ≠ 0 := by positivity
    field_simp [hpos4]
    ring
  have hU' : ((pauliCorrMState (4 * v + 2) (by omega) c hpsd).uConj U).m =
      Matrix.diagonal (fun x => (d x : ℂ)) := by
    change U.val * pauliCorrOp (4 * v + 2) c * U.valᴴ = _
    rw [hdiag]
    congr 1; funext x
    simp only [d, D, k, hpow]
    congr 1; ring
  rw [S_bit_of_uConj_diagonal _ U d hd_nn hd_sum hU', hsum_split Real.negMulLog]
  rw [mul_div_assoc, add_div, add_div, add_div,
    negMulLog_div_scale h1 hD, negMulLog_div_scale h2 hD,
    negMulLog_div_scale h3 hD, negMulLog_div_scale h4 hD]
  have hlogD : Real.logb 2 D = (4 * v + 2 : ℝ) := by
    dsimp only [D]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    push_cast; ring
  rw [hlogD]
  dsimp only [D]
  have hpow2 : (2 : ℝ) ^ (4 * v + 2) = 4 * (2 : ℝ) ^ (4 * v) := by
    rw [pow_add]; norm_num; ring
  rw [hpow2]
  have hpos4 : (2 : ℝ) ^ (4 * v) ≠ 0 := by positivity
  field_simp [hpos4]
  ring

/-- Exact base-2 von Neumann entropy of `N = 4v` (`4*v + 4`) Pauli-correlation states
(Eq. (16) and Proof 1):
`S_bit(ρ) = (4v + 4) - (1/4) (qlog(1+c₁-c₂-c₃) + qlog(1-c₁+c₂-c₃) + qlog(1-c₁-c₂+c₃) + qlog(1+c₁+c₂+c₃))`. -/
theorem pauliCorrMState_mod4_eq0_S_bit (v : ℕ) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp (4 * v + 4) c).PosSemidef) :
    S_bit (pauliCorrMState (4 * v + 4) (by omega) c hpsd) =
      (4 * v + 4 : ℝ) -
        (1 / 4) * (qlog (1 + c 0 - c 1 - c 2) + qlog (1 - c 0 + c 1 - c 2) +
          qlog (1 - c 0 - c 1 + c 2) + qlog (1 + c 0 + c 1 + c 2)) := by
  obtain ⟨h1, h2, h3, h4⟩ := (pauliCorrOp_mod4_eq0_posSemidef_iff v c).mp hpsd
  have hdiag := pauliCorrOp_even_exists_unitary_diag (4 * v + 3) (2 * v + 2) (by omega) c
  set k := 4 * v + 3
  have hpow : (-1 : ℝ) ^ (2 * v + 2) = 1 := by
    rw [show 2 * v + 2 = 2 * (v + 1) by ring, pow_mul]; norm_num
  let D : ℝ := 2 ^ (4 * v + 4)
  have hD : 0 < D := by positivity
  let U : Matrix.unitaryGroup (Fin (4 * v + 4) → Fin 2) ℂ :=
    blockPairUnitary k (fun _ => hadamardUnitary)
  let d : (Fin (4 * v + 4) → Fin 2) → ℝ := fun x =>
    let s := paritySign (pairEquiv k x).1
    let t : ℝ := if (pairEquiv k x).2 = 0 then 1 else -1
    (1 + s * c 2 + t * (c 0 + s * c 1)) / D
  have hd_nn : ∀ x, 0 ≤ d x := fun x => by
    dsimp only [d]
    refine div_nonneg ?_ hD.le
    rcases paritySign_eq_one_or_neg_one (pairEquiv k x).1 with hs | hs
    · rw [hs]; generalize (pairEquiv k x).2 = b; fin_cases b <;> simp <;> linarith
    · rw [hs]; generalize (pairEquiv k x).2 = b; fin_cases b <;> simp <;> linarith
  have hsum_split : ∀ f : ℝ → ℝ,
      (∑ x : Fin (4 * v + 4) → Fin 2, f (d x)) =
        (2 ^ (4 * v + 2) : ℝ) *
          (f ((1 + c 0 - c 1 - c 2) / D) + f ((1 - c 0 + c 1 - c 2) / D) +
            f ((1 - c 0 - c 1 + c 2) / D) + f ((1 + c 0 + c 1 + c 2) / D)) := by
    intro f
    rw [← Equiv.sum_comp (pairEquiv k).symm, Fintype.sum_prod_type]
    simp only [d, Equiv.apply_symm_apply, Fin.sum_univ_two, ↓reduceIte, Fin.isValue,
      Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    let Spos := Finset.univ.filter fun y : Fin k → Fin 2 => paritySign y = 1
    let Sneg := Finset.univ.filter fun y : Fin k → Fin 2 => paritySign y = -1
    have hdisj : Disjoint Spos Sneg := by
      rw [Finset.disjoint_left]; intro y ha hb
      simp only [Spos, Sneg, Finset.mem_filter, Finset.mem_univ, true_and] at ha hb; linarith
    have hunion : Spos ∪ Sneg = Finset.univ := by
      ext y; simp only [Spos, Sneg, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
        true_and, iff_true]; exact paritySign_eq_one_or_neg_one y
    rw [← hunion, Finset.sum_union hdisj]
    have hpos_sum : (∑ y ∈ Spos,
        (f ((1 + paritySign y * c 2 + 1 * (c 0 + paritySign y * c 1)) / D) +
         f ((1 + paritySign y * c 2 + -1 * (c 0 + paritySign y * c 1)) / D))) =
        (Spos.card : ℝ) * (f ((1 + c 0 + c 1 + c 2) / D) + f ((1 - c 0 - c 1 + c 2) / D)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hs := (Finset.mem_filter.mp hy).2
      rw [hs]; ring_nf
    have hneg_sum : (∑ y ∈ Sneg,
        (f ((1 + paritySign y * c 2 + 1 * (c 0 + paritySign y * c 1)) / D) +
         f ((1 + paritySign y * c 2 + -1 * (c 0 + paritySign y * c 1)) / D))) =
        (Sneg.card : ℝ) * (f ((1 + c 0 - c 1 - c 2) / D) + f ((1 - c 0 + c 1 - c 2) / D)) := by
      rw [← nsmul_eq_mul, ← Finset.sum_const]
      refine Finset.sum_congr rfl fun y hy => ?_
      have hs := (Finset.mem_filter.mp hy).2
      rw [hs]; ring_nf
    rw [hpos_sum, hneg_sum]
    have hcard := card_paritySign_eq k (by omega)
    have hsub : k - 1 = 4 * v + 2 := by omega
    rw [hcard.1, hcard.2, hsub]
    push_cast
    ring
  have hd_sum : ∑ x, d x = 1 := by
    have := hsum_split id
    simp only [id_eq] at this
    rw [this]
    dsimp only [D]
    have hpow2 : (2 : ℝ) ^ (4 * v + 4) = 4 * (2 : ℝ) ^ (4 * v + 2) := by
      rw [show 4 * v + 4 = (4 * v + 2) + 2 by ring, pow_add]; norm_num; ring
    rw [hpow2]
    have hpos4 : (2 : ℝ) ^ (4 * v + 2) ≠ 0 := by positivity
    field_simp [hpos4]
    ring
  have hU' : ((pauliCorrMState (4 * v + 4) (by omega) c hpsd).uConj U).m =
      Matrix.diagonal (fun x => (d x : ℂ)) := by
    change U.val * pauliCorrOp (4 * v + 4) c * U.valᴴ = _
    rw [hdiag]
    congr 1; funext x
    simp only [d, D, k, hpow]
    congr 1; ring
  rw [S_bit_of_uConj_diagonal _ U d hd_nn hd_sum hU', hsum_split Real.negMulLog]
  rw [mul_div_assoc, add_div, add_div, add_div,
    negMulLog_div_scale h1 hD, negMulLog_div_scale h2 hD,
    negMulLog_div_scale h3 hD, negMulLog_div_scale h4 hD]
  have hlogD : Real.logb 2 D = (4 * v + 4 : ℝ) := by
    dsimp only [D]
    rw [Real.logb_pow, Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2), mul_one]
    push_cast; ring
  rw [hlogD]
  dsimp only [D]
  have hpow2 : (2 : ℝ) ^ (4 * v + 4) = 4 * (2 : ℝ) ^ (4 * v + 2) := by
    rw [show 4 * v + 4 = (4 * v + 2) + 2 by ring, pow_add]; norm_num; ring
  rw [hpow2]
  have hpos4 : (2 : ℝ) ^ (4 * v + 2) ≠ 0 := by positivity
  field_simp [hpos4]
  ring

/-! ## Section 3: Partial traces, Eq. (1) multipartite discord, and Theorem 1 -/

/-- Split an `N`-qubit bitstring into its prefix of length `m` and tail of length `N - m`. -/
def splitBits (N m : ℕ) (hm : m ≤ N) :
    (Fin N → Fin 2) ≃ (Fin m → Fin 2) × (Fin (N - m) → Fin 2) where
  toFun x := (fun i => x ⟨i.val, lt_of_lt_of_le i.isLt hm⟩,
              fun j => x ⟨m + j.val, by omega⟩)
  invFun p r := if hr : r.val < m then p.1 ⟨r.val, hr⟩ else p.2 ⟨r.val - m, by omega⟩
  left_inv x := by
    funext r; dsimp only
    split_ifs with hr
    · rfl
    · congr 1; ext; dsimp only; omega
  right_inv p := by
    rcases p with ⟨a, b⟩
    ext i
    · simp only [Fin.is_lt, ↓reduceDIte]
    · simp only [show ¬(m + i.val < m) by omega, ↓reduceDIte, Nat.add_sub_cancel_left]

/-- Partial trace of an `N`-qubit matrix over the last `N - m` qubits (`m ≤ N`). -/
def trTail (N m : ℕ) (hm : m ≤ N)
    (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    Matrix (Fin m → Fin 2) (Fin m → Fin 2) ℂ :=
  fun x y => ∑ z : Fin (N - m) → Fin 2,
    A ((splitBits N m hm).symm (x, z)) ((splitBits N m hm).symm (y, z))

theorem trTail_conjTranspose (N m : ℕ) (hm : m ≤ N)
    (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    (trTail N m hm A)ᴴ = trTail N m hm Aᴴ := by
  ext x y
  simp only [Matrix.conjTranspose_apply, trTail, star_sum]

theorem trTail_posSemidef (N m : ℕ) (hm : m ≤ N)
    {A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hA : A.PosSemidef) :
    (trTail N m hm A).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨show (trTail N m hm A)ᴴ = trTail N m hm A by rw [trTail_conjTranspose, hA.1.eq], fun v => ?_⟩
  let w : (Fin (N - m) → Fin 2) → (Fin N → Fin 2) → ℂ := fun z u =>
    if (splitBits N m hm u).2 = z then v (splitBits N m hm u).1 else 0
  have hterm : ∀ z : Fin (N - m) → Fin 2,
      star (w z) ⬝ᵥ A *ᵥ (w z) =
        ∑ x : Fin m → Fin 2, star (v x) *
          ∑ y : Fin m → Fin 2, A ((splitBits N m hm).symm (x, z))
            ((splitBits N m hm).symm (y, z)) * v y := by
    intro z
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
    rw [← Equiv.sum_comp (splitBits N m hm).symm, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_eq_single z]
    · simp only [w, Equiv.apply_symm_apply, ↓reduceIte]
      congr 1
      rw [← Equiv.sum_comp (splitBits N m hm).symm, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_eq_single z]
      · simp
      · intro z' _ hz'; simp [hz']
      · simp
    · intro z' _ hz'; simp [w, hz']
    · simp
  have hsum : star v ⬝ᵥ trTail N m hm A *ᵥ v =
      ∑ z : Fin (N - m) → Fin 2, star (w z) ⬝ᵥ A *ᵥ (w z) := by
    simp_rw [hterm]
    rw [Finset.sum_comm]
    simp only [dotProduct, Matrix.mulVec, trTail, Pi.star_apply]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
  rw [hsum]
  exact Finset.sum_nonneg fun z _ => hA.2 (w z)

theorem trTail_trace (N m : ℕ) (hm : m ≤ N)
    (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    Matrix.trace (trTail N m hm A) = Matrix.trace A := by
  simp only [Matrix.trace, Matrix.diag, trTail]
  rw [← Fintype.sum_prod_type']
  exact Equiv.sum_comp (splitBits N m hm).symm (fun x => A x x)

theorem trTail_self (N : ℕ) (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    trTail N N le_rfl A = A := by
  ext x y
  simp only [trTail]
  rw [Finset.sum_eq_single (fun i : Fin (N - N) => Fin.elim0 (Fin.cast (Nat.sub_self N) i))]
  · congr 1 <;> (funext r; simp [splitBits])
  · intro z _ hz
    exfalso; apply hz; funext i; exact absurd i.isLt (by omega)
  · simp

theorem trTail_add (N m : ℕ) (hm : m ≤ N)
    (A B : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    trTail N m hm (A + B) = trTail N m hm A + trTail N m hm B := by
  ext x y; simp [trTail, Finset.sum_add_distrib]

theorem trTail_sum {ι : Type} (s : Finset ι) (N m : ℕ) (hm : m ≤ N)
    (f : ι → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    trTail N m hm (∑ i ∈ s, f i) = ∑ i ∈ s, trTail N m hm (f i) := by
  ext x y; simp only [trTail, Matrix.sum_apply]; rw [Finset.sum_comm]

theorem trTail_smul (N m : ℕ) (hm : m ≤ N) (c : ℂ)
    (A : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    trTail N m hm (c • A) = c • trTail N m hm A := by
  ext x y; simp [trTail, Finset.mul_sum]

/-- Partial trace of a product operator `kronN N A` over the last `N - m` qubits. -/
theorem trTail_kronN (N m : ℕ) (hm : m ≤ N) (A : Fin N → Matrix (Fin 2) (Fin 2) ℂ) :
    trTail N m hm (kronN N A) =
      (∏ j : Fin (N - m), Matrix.trace (A ⟨m + j.val, by omega⟩)) •
        kronN m (fun i => A ⟨i.val, lt_of_lt_of_le i.isLt hm⟩) := by
  let eFin : Fin m ⊕ Fin (N - m) ≃ Fin N :=
    finSumFinEquiv.trans (finCongr (by omega))
  ext x y
  simp only [trTail, kronN, Matrix.smul_apply, smul_eq_mul]
  have hsplit : ∀ z : Fin (N - m) → Fin 2,
      (∏ r : Fin N, A r ((splitBits N m hm).symm (x, z) r) ((splitBits N m hm).symm (y, z) r)) =
        (∏ i : Fin m, A ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ (x i) (y i)) *
          (∏ j : Fin (N - m), A ⟨m + j.val, by omega⟩ (z j) (z j)) := by
    intro z
    rw [← Equiv.prod_comp eFin, Fintype.prod_sum_type]
    congr 1
    · refine Finset.prod_congr rfl fun i _ => ?_
      have hi : (eFin (Sum.inl i)).val = i.val := rfl
      have hidx : eFin (Sum.inl i) = ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ := Fin.ext hi
      rw [hidx]; simp [splitBits, i.isLt]
    · refine Finset.prod_congr rfl fun j _ => ?_
      have hj : (eFin (Sum.inr j)).val = m + j.val := rfl
      have hidx : eFin (Sum.inr j) = ⟨m + j.val, by omega⟩ := Fin.ext hj
      rw [hidx]; simp [splitBits, show ¬(m + j.val < m) by omega]
  simp_rw [hsplit]
  rw [← Finset.mul_sum, mul_comm]
  congr 1
  simp only [Matrix.trace, Matrix.diag]
  exact (Fintype.prod_sum (fun (j : Fin (N - m)) (b : Fin 2) =>
    A ⟨m + j.val, by omega⟩ b b)).symm

/-- Reduced single-qubit state `ρ_{A_1} = Tr_{A_2…A_N}(ρ)` on qubit `0`. -/
def firstQubitMarginal {k : ℕ} (ρ : MState (Fin (k + 1) → Fin 2)) : MState (Fin 2) :=
  let e1 : Fin 2 ≃ (Fin 1 → Fin 2) :=
    { toFun := fun b _ => b
      invFun := fun f => f 0
      left_inv := fun _ => rfl
      right_inv := fun f => funext fun i => by fin_cases i; rfl }
  let M1 : Matrix (Fin 2) (Fin 2) ℂ :=
    fun a b => trTail (k + 1) 1 (Nat.succ_pos k) ρ.m (e1 a) (e1 b)
  have hpsd1 : (trTail (k + 1) 1 (Nat.succ_pos k) ρ.m).PosSemidef :=
    trTail_posSemidef (k + 1) 1 (Nat.succ_pos k) (HermitianMat.zero_le_iff.mp ρ.nonneg)
  have hpsd : M1.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd1 ⊢
    refine ⟨show M1ᴴ = M1 by
      ext a b; simp only [M1, Matrix.conjTranspose_apply]
      have hH := congrFun (congrFun hpsd1.1.eq (e1 a)) (e1 b)
      simpa [Matrix.conjTranspose_apply] using hH, fun v => ?_⟩
    have := hpsd1.2 (v ∘ e1.symm)
    simpa only [M1, dotProduct, Matrix.mulVec, Pi.star_apply, Function.comp_apply,
      ← Equiv.sum_comp e1, Equiv.symm_apply_apply] using this
  { M := ⟨M1, hpsd.1⟩
    nonneg := HermitianMat.zero_le_iff.mpr hpsd
    tr := by
      rw [HermitianMat.trace_eq_re_trace]
      change (Matrix.trace M1).re = 1
      have htr : Matrix.trace M1 = Matrix.trace (trTail (k + 1) 1 (Nat.succ_pos k) ρ.m) := by
        simp only [M1, Matrix.trace, Matrix.diag]
        exact Equiv.sum_comp e1 (fun x => trTail (k + 1) 1 (Nat.succ_pos k) ρ.m x x)
      rw [htr, trTail_trace]
      have := ρ.tr
      rwa [HermitianMat.trace_eq_re_trace] at this }

/-- For `N = k + 1 ≥ 2`, the single-qubit marginal `ρ_{A_1}` of `pauliCorrOp (k + 1) c` is the
maximally mixed state `I / 2`, so `S_bit(ρ_{A_1}) = 1` (Eqs. (5), (16), Proof 1). -/
theorem firstQubitMarginal_pauliCorrMState (k : ℕ) (hk : 1 ≤ k) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp (k + 1) c).PosSemidef) :
    firstQubitMarginal (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) = MState.uniform ∧
      S_bit (firstQubitMarginal (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd)) = 1 := by
  have htr : trTail (k + 1) 1 (Nat.succ_pos k) (pauliCorrOp (k + 1) c) =
      ((2 : ℝ)⁻¹ : ℂ) • kronN 1 (fun _ => pauli 0) := by
    unfold pauliCorrOp
    rw [trTail_smul, trTail_add, trTail_sum]
    have h0 : trTail (k + 1) 1 (Nat.succ_pos k) (pauliTensor (k + 1) 0) =
        ((2 : ℂ) ^ k) • kronN 1 (fun _ => pauli 0) := by
      unfold pauliTensor
      rw [trTail_kronN]
      congr 1
      have hcard : k + 1 - 1 = k := by omega
      have hprod : (∏ j : Fin (k + 1 - 1), Matrix.trace (pauli (0 : Fin 4))) = (2 : ℂ) ^ k := by
        simp only [pauli_trace, ↓reduceIte, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
          hcard]
      exact hprod
    have hj : ∀ j : Fin 3,
        trTail (k + 1) 1 (Nat.succ_pos k) ((c j : ℂ) • pauliTensor (k + 1) (fun _ => j.succ)) = 0 := by
      intro j
      rw [trTail_smul]
      unfold pauliTensor
      rw [trTail_kronN]
      have hprod0 : (∏ _r : Fin (k + 1 - 1), Matrix.trace (pauli j.succ)) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (k + 1 - 1))) ?_
        rw [pauli_trace]; simp [Fin.succ_ne_zero j]
      rw [hprod0, zero_smul, smul_zero]
    rw [h0]
    simp only [hj, Finset.sum_const_zero, add_zero, smul_smul]
    congr 1
    have h2 : ((2 : ℝ) ^ k : ℂ) ≠ 0 := by
      exact_mod_cast (pow_ne_zero k (by norm_num : (2 : ℝ) ≠ 0))
    push_cast
    rw [pow_succ]
    field_simp
  have hunif : firstQubitMarginal (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) =
      MState.uniform := by
    apply MState.ext_m
    ext a b
    change trTail (k + 1) 1 (Nat.succ_pos k) (pauliCorrOp (k + 1) c) (fun _ => a) (fun _ => b) =
      (MState.uniform : MState (Fin 2)).m a b
    rw [htr]
    simp only [MState.m, MState.uniform, MState.coe_ofClassical, HermitianMat.diagonal_mat,
      Matrix.diagonal_apply, ProbDistribution.uniform_def]
    fin_cases a <;> fin_cases b <;> simp [kronN, pauli]
  refine ⟨hunif, ?_⟩
  rw [hunif]
  unfold S_bit
  rw [MState.uniform, Sᵥₙ_ofClassical ProbDistribution.uniform, Hₛ_uniform]
  simp only [Finset.card_univ, Fintype.card_fin, Nat.cast_ofNat]
  exact div_self (Real.log_pos (by norm_num)).ne'

/-- Prefix of an adaptive projective measurement `M` on `k` qubits restricted to the first `m ≤ k`
qubits. -/
def prefixMeas {k : ℕ} (M : AdaptiveProjectiveMeas k) (m : ℕ) (hm : m ≤ k) :
    AdaptiveProjectiveMeas m where
  bloch i hist := M.bloch ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ hist
  unit i hist := M.unit ⟨i.val, lt_of_lt_of_le i.isLt hm⟩ hist

/-- Extended branch projector `Π(s) ⊗ I^{⊗(N - m)}` acting on `N` qubits (`m ≤ N`). -/
def extProjPrefix (N m : ℕ) (_hm : m ≤ N) (M : AdaptiveProjectiveMeas m) (s : Fin m → Fin 2) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  kronN N fun r =>
    if hr : r.val < m then projBloch (M.bloch ⟨r.val, hr⟩ (outcomePrefix s ⟨r.val, hr⟩)) (s ⟨r.val, hr⟩)
    else pauli 0

theorem extProjPrefix_conjTranspose (N m : ℕ) (hm : m ≤ N)
    (M : AdaptiveProjectiveMeas m) (s : Fin m → Fin 2) :
    (extProjPrefix N m hm M s)ᴴ = extProjPrefix N m hm M s := by
  unfold extProjPrefix
  rw [kronN_conjTranspose]
  congr 1; funext r
  split_ifs
  · exact projBloch_conjTranspose _ _
  · exact pauli_conjTranspose 0

theorem extProjPrefix_eq_extProjBranch {k : ℕ} (M : AdaptiveProjectiveMeas k) (s : Fin k → Fin 2) :
    extProjPrefix (k + 1) k (Nat.le_succ k) M s = extProjBranch M s := by
  unfold extProjPrefix extProjBranch projBranch
  have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauli]
  rw [← hp0, tensorLast_kronN]
  refine congrArg (kronN (k + 1)) (funext fun r => ?_)
  refine Fin.lastCases ?_ (fun i => ?_) r
  · simp
  · simp [i.isLt]

/-- Unnormalized reduced post-measurement branch operator on `A_1 … A_{m+1}` after measuring
`A_1 … A_m` with outcome `s : Fin m → Fin 2` (`m < N`). -/
def unnormBranchOp (N m : ℕ) (hm : m < N) (ρ : MState (Fin N → Fin 2))
    (M : AdaptiveProjectiveMeas m) (s : Fin m → Fin 2) :
    Matrix (Fin (m + 1) → Fin 2) (Fin (m + 1) → Fin 2) ℂ :=
  trTail N (m + 1) hm
    (extProjPrefix N m (Nat.le_of_lt hm) M s * ρ.m * extProjPrefix N m (Nat.le_of_lt hm) M s)

theorem unnormBranchOp_posSemidef (N m : ℕ) (hm : m < N) (ρ : MState (Fin N → Fin 2))
    (M : AdaptiveProjectiveMeas m) (s : Fin m → Fin 2) :
    (unnormBranchOp N m hm ρ M s).PosSemidef := by
  unfold unnormBranchOp
  refine trTail_posSemidef N (m + 1) hm ?_
  have hH := extProjPrefix_conjTranspose N m (Nat.le_of_lt hm) M s
  have hρpsd : ρ.m.PosSemidef := HermitianMat.zero_le_iff.mp ρ.nonneg
  have h := hρpsd.mul_mul_conjTranspose_same (extProjPrefix N m (Nat.le_of_lt hm) M s)
  rwa [hH] at h

/-- Outcome probability `p(s) = Re Tr((Π(s) ⊗ I) ρ (Π(s) ⊗ I))` of branch `s`. -/
def branchProb (N m : ℕ) (hm : m < N) (ρ : MState (Fin N → Fin 2))
    (M : AdaptiveProjectiveMeas m) (s : Fin m → Fin 2) : ℝ :=
  (Matrix.trace (unnormBranchOp N m hm ρ M s)).re

/-- Normalized post-measurement branch `MState` on `A_1 … A_{m+1}` given `p(s) > 0`. -/
def branchMState (N m : ℕ) (hm : m < N) (ρ : MState (Fin N → Fin 2))
    (M : AdaptiveProjectiveMeas m) (s : Fin m → Fin 2)
    (hp : 0 < branchProb N m hm ρ M s) : MState (Fin (m + 1) → Fin 2) :=
  let p := branchProb N m hm ρ M s
  let A := ((p⁻¹ : ℝ) : ℂ) • unnormBranchOp N m hm ρ M s
  have hpsd_un := unnormBranchOp_posSemidef N m hm ρ M s
  have hpsd : A.PosSemidef := by
    have hsm := hpsd_un.smul (inv_nonneg.mpr hp.le)
    simpa [A, Complex.real_smul] using hsm
  { M := ⟨A, hpsd.1⟩
    nonneg := HermitianMat.zero_le_iff.mpr hpsd
    tr := by
      rw [HermitianMat.trace_eq_re_trace]
      change (Matrix.trace A).re = 1
      dsimp only [A]
      rw [Matrix.trace_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      exact inv_mul_cancel₀ hp.ne' }

/-- Conditional measurement entropy `S_{A_{m+1} | Π^{A_1…A_m}}(ρ) = ∑_s p(s) S_bit(ρ_s)` in bits
(Eq. (1)). -/
def condMeasEntropy (N m : ℕ) (hm : m < N) (ρ : MState (Fin N → Fin 2))
    (M : AdaptiveProjectiveMeas m) : ℝ :=
  ∑ s : Fin m → Fin 2,
    if hp : 0 < branchProb N m hm ρ M s then
      branchProb N m hm ρ M s * S_bit (branchMState N m hm ρ M s hp)
    else 0

/-- Radhakrishnan–Laurière–Byrnes multipartite quantum discord (Eq. (1)) of a `(k + 1)`-qubit
state `ρ` in bits, minimized over all adaptive sequential projective measurements `M` on the
first `k` qubits:
`D_{A_1;…;A_{k+1}}(ρ) = inf_M [-(S_bit(ρ) - S_bit(ρ_{A_1})) + ∑_{m=1}^k S_{A_{m+1}|Π^{A_1…A_m}}(ρ)]`. -/
def multipartiteQuantumDiscord (k : ℕ) (ρ : MState (Fin (k + 1) → Fin 2)) : ℝ :=
  sInf { d : ℝ | ∃ M : AdaptiveProjectiveMeas k,
    d = -(S_bit ρ - S_bit (firstQubitMarginal ρ)) +
      ∑ r : Fin k,
        condMeasEntropy (k + 1) (r.val + 1) (by omega) ρ
          (prefixMeas M (r.val + 1) (by omega)) }

/-- Unitary matrix on `Fin m → Fin 2` mapping the rank-1 branch projector `projBranch M s` to
the computational basis projector `|s⟩⟨s|`. -/
def branchUnitary {m : ℕ} (M : AdaptiveProjectiveMeas m) (s : Fin m → Fin 2) :
    Matrix.unitaryGroup (Fin m → Fin 2) ℂ :=
  ⟨kronN m (fun i => (blochUnitary (M.bloch i (outcomePrefix s i))
      (M.unit i (outcomePrefix s i))).val), by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, kronN_conjTranspose, kronN_mul, ← kronN_pauli_zero m]
    congr 1; funext i
    have hU := Matrix.mem_unitaryGroup_iff.mp
      (blochUnitary (M.bloch i (outcomePrefix s i)) (M.unit i (outcomePrefix s i))).property
    have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
    rw [hp0]
    simpa [Matrix.star_eq_conjTranspose] using hU⟩

theorem branchUnitary_conj_projBranch {m : ℕ} (M : AdaptiveProjectiveMeas m) (s : Fin m → Fin 2) :
    (branchUnitary M s).val * projBranch M s * (branchUnitary M s).valᴴ = Matrix.single s s 1 := by
  unfold branchUnitary projBranch
  rw [kronN_conjTranspose, kronN_mul, kronN_mul]
  ext x y
  simp only [kronN, Matrix.single_apply]
  have hfac : ∀ i : Fin m,
      ((blochUnitary (M.bloch i (outcomePrefix s i)) (M.unit i (outcomePrefix s i))).val *
        projBloch (M.bloch i (outcomePrefix s i)) (s i) *
        (blochUnitary (M.bloch i (outcomePrefix s i)) (M.unit i (outcomePrefix s i))).valᴴ)
        (x i) (y i) = if s i = x i ∧ s i = y i then 1 else 0 := by
    intro i
    rw [blochUnitary_conj_projBloch]
    simp [compProj, Matrix.single_apply]
  simp_rw [hfac]
  by_cases hxy : s = x ∧ s = y
  · rcases hxy with ⟨rfl, rfl⟩
    simp
  · simp only [hxy, ↓reduceIte]
    have hex : ∃ i : Fin m, ¬(s i = x i ∧ s i = y i) := by
      by_contra hall; push Not at hall
      exact hxy ⟨funext fun i => (hall i).1, funext fun i => (hall i).2⟩
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Tensor product of a unitary on `Fin m → Fin 2` with a single-qubit unitary on `Fin 2`. -/
def tensorLastUnitary {m : ℕ} (U : Matrix.unitaryGroup (Fin m → Fin 2) ℂ)
    (V : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup (Fin (m + 1) → Fin 2) ℂ :=
  ⟨tensorLast U.val V.val, by
    rw [Matrix.mem_unitaryGroup_iff]
    have hU : U.val * U.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
    have hV : V.val * V.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.property
    rw [Matrix.star_eq_conjTranspose, tensorLast_conjTranspose, tensorLast_mul, hU, hV]
    ext x y
    simp only [tensorLast, Matrix.one_apply]
    by_cases hxy : x = y
    · subst hxy; simp
    · simp only [hxy, ↓reduceIte]
      by_cases hlast : x (Fin.last m) = y (Fin.last m)
      · have hinit : (fun i : Fin m => x i.castSucc) ≠ (fun i : Fin m => y i.castSucc) := by
          intro h; apply hxy; funext i
          exact Fin.lastCases hlast (fun j => congrFun h j) i
        simp [hinit]
      · simp [hlast]⟩

/-- Base-2 von Neumann entropy of a product branch state `projBranch M s ⊗ (I + r · σ) / 2`
equals `1 - (1 / 2) paperH (‖r‖)`. -/
theorem S_bit_tensorLast_projBranch_bloch {m : ℕ} (M : AdaptiveProjectiveMeas m)
    (s : Fin m → Fin 2) (r : Fin 3 → ℝ) (hr : ∑ j : Fin 3, (r j) ^ 2 ≤ 1)
    (σ : MState (Fin (m + 1) → Fin 2))
    (hσ : σ.m = tensorLast (projBranch M s)
      (((2 : ℝ)⁻¹ : ℂ) • (pauli 0 + ∑ j : Fin 3, (r j : ℂ) • pauli j.succ))) :
    S_bit σ = 1 - (1 / 2) * paperH (Real.sqrt (∑ j : Fin 3, (r j) ^ 2)) := by
  set μ := Real.sqrt (∑ j : Fin 3, (r j) ^ 2)
  have hμ0 : 0 ≤ μ := Real.sqrt_nonneg _
  have hμ1 : μ ≤ 1 := le_trans (Real.sqrt_le_sqrt hr) (by norm_num)
  obtain ⟨V, hV⟩ := exists_unitary_diag_bloch r
  let U := tensorLastUnitary (branchUnitary M s) V
  let d : (Fin (m + 1) → Fin 2) → ℝ := fun x =>
    if (fun i : Fin m => x i.castSucc) = s then
      if x (Fin.last m) = 0 then (1 + μ) / 2 else (1 - μ) / 2
    else 0
  have hd_nn : ∀ x, 0 ≤ d x := fun x => by
    dsimp only [d]; split_ifs <;> linarith
  let e : (Fin (m + 1) → Fin 2) ≃ (Fin m → Fin 2) × Fin 2 :=
    { toFun := fun z => (fun i => z i.castSucc, z (Fin.last m))
      invFun := fun p => Fin.snoc p.1 p.2
      left_inv := fun z => by ext i; refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
      right_inv := fun ⟨u, b⟩ => by ext i <;> simp }
  have hsnoc_eq : ∀ (u : Fin m → Fin 2) (b : Fin 2),
      (fun i : Fin m => Fin.snoc (α := fun _ => Fin 2) u b i.castSucc) = u := fun u b =>
    funext fun i => by simp
  have hd_sum : ∑ x, d x = 1 := by
    rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single s]
    · simp only [d, e, Equiv.coe_fn_symm_mk, hsnoc_eq, ↓reduceIte, Fin.snoc_last,
        Fin.sum_univ_two, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
      ring
    · intro u _ hu
      refine Finset.sum_eq_zero fun b _ => ?_
      simp [d, e, hu]
    · simp
  have hU : (σ.uConj U).m = Matrix.diagonal (fun x => (d x : ℂ)) := by
    change U.val * σ.m * U.valᴴ = _
    rw [hσ]
    simp only [U, tensorLastUnitary, tensorLast_conjTranspose, tensorLast_mul,
      branchUnitary_conj_projBranch, hV]
    ext x y
    simp only [tensorLast, Matrix.single_apply, Matrix.diagonal_apply, d]
    by_cases hxy : x = y
    · subst hxy
      simp only [↓reduceIte]
      by_cases hs : (fun i : Fin m => x i.castSucc) = s
      · simp only [hs, ↓reduceIte, and_self, one_mul]
        generalize x (Fin.last m) = b
        fin_cases b <;> simp [μ]
      · have hs' : s ≠ (fun i : Fin m => x i.castSucc) := Ne.symm hs
        simp [hs, hs']
    · simp only [hxy, ↓reduceIte]
      by_cases hlast : x (Fin.last m) = y (Fin.last m)
      · have hinit : (fun i : Fin m => x i.castSucc) ≠ (fun i : Fin m => y i.castSucc) := by
          intro h; apply hxy; funext i
          exact Fin.lastCases hlast (fun j => congrFun h j) i
        have hnot : ¬(s = (fun i : Fin m => x i.castSucc) ∧ s = (fun i : Fin m => y i.castSucc)) :=
          fun h => hinit (h.1.symm.trans h.2)
        simp [hnot]
      · simp [hlast]
  rw [S_bit_of_uConj_diagonal σ U d hd_nn hd_sum hU]
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single s]
  · simp only [d, e, Equiv.coe_fn_symm_mk, hsnoc_eq, ↓reduceIte, Fin.snoc_last,
      Fin.sum_univ_two, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    rw [add_div, negMulLog_div_scale (by linarith) (by norm_num : (0 : ℝ) < 2),
      negMulLog_div_scale (by linarith) (by norm_num : (0 : ℝ) < 2),
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    unfold paperH
    ring
  · intro u _ hu
    refine Finset.sum_eq_zero fun b _ => ?_
    simp [d, e, hu]
  · simp

/-- Exact intermediate conditional measurement entropy (Eqs. (8), (23)):
for every `N ≥ 3`, every intermediate stage `1 ≤ m` with `m + 1 < N`, and every adaptive
measurement `M`, `S_{A_{m+1} | Π^{A_1…A_m}}(ρ) = 1`. -/
theorem condMeasEntropy_pauliCorrMState_intermediate {N m : ℕ} (hm1 : m + 1 < N)
    (c : Fin 3 → ℝ) (hpsd : (pauliCorrOp N c).PosSemidef) (M : AdaptiveProjectiveMeas m) :
    condMeasEntropy N m (Nat.lt_of_succ_lt hm1)
        (pauliCorrMState N (by omega) c hpsd) M = 1 := by
  have hmN : m < N := Nat.lt_of_succ_lt hm1
  have hunnorm : ∀ s : Fin m → Fin 2,
      unnormBranchOp N m hmN (pauliCorrMState N (by omega) c hpsd) M s =
        ((2 ^ m : ℝ)⁻¹ : ℂ) • tensorLast (projBranch M s) (((2 : ℝ)⁻¹ : ℂ) • pauli 0) := by
    intro s
    unfold unnormBranchOp
    change trTail N (m + 1) hmN
      (extProjPrefix N m (Nat.le_of_lt hmN) M s * pauliCorrOp N c *
        extProjPrefix N m (Nat.le_of_lt hmN) M s) = _
    unfold pauliCorrOp
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul,
      Matrix.mul_sum, Matrix.sum_mul, trTail_smul, trTail_add, trTail_sum]
    have h0 : trTail N (m + 1) hmN
        (extProjPrefix N m (Nat.le_of_lt hmN) M s * pauliTensor N 0 *
          extProjPrefix N m (Nat.le_of_lt hmN) M s) =
        ((2 : ℂ) ^ (N - (m + 1))) • tensorLast (projBranch M s) (pauli 0) := by
      change trTail N (m + 1) hmN
        (extProjPrefix N m (Nat.le_of_lt hmN) M s * pauliTensor N (fun _ => 0) *
          extProjPrefix N m (Nat.le_of_lt hmN) M s) = _
      unfold extProjPrefix pauliTensor
      rw [kronN_mul, kronN_mul, trTail_kronN]
      have hprod :
          (∏ j : Fin (N - (m + 1)),
              Matrix.trace
                ((if hr : (m + 1 + j.val) < m then
                    projBloch (M.bloch ⟨m + 1 + j.val, hr⟩ (outcomePrefix s ⟨m + 1 + j.val, hr⟩))
                      (s ⟨m + 1 + j.val, hr⟩)
                  else pauli 0) * pauli 0 *
                  (if hr : (m + 1 + j.val) < m then
                    projBloch (M.bloch ⟨m + 1 + j.val, hr⟩ (outcomePrefix s ⟨m + 1 + j.val, hr⟩))
                      (s ⟨m + 1 + j.val, hr⟩)
                  else pauli 0))) = (2 : ℂ) ^ (N - (m + 1)) := by
        have hterm : ∀ j : Fin (N - (m + 1)),
            Matrix.trace
              ((if hr : (m + 1 + j.val) < m then
                  projBloch (M.bloch ⟨m + 1 + j.val, hr⟩ (outcomePrefix s ⟨m + 1 + j.val, hr⟩))
                    (s ⟨m + 1 + j.val, hr⟩)
                else pauli 0) * pauli 0 *
                (if hr : (m + 1 + j.val) < m then
                  projBloch (M.bloch ⟨m + 1 + j.val, hr⟩ (outcomePrefix s ⟨m + 1 + j.val, hr⟩))
                    (s ⟨m + 1 + j.val, hr⟩)
                else pauli 0)) = 2 := by
          intro j
          have hnot : ¬(m + 1 + j.val < m) := by omega
          simp only [hnot, ↓reduceDIte]
          have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
            ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
          rw [hp0, Matrix.mul_one, Matrix.mul_one, ← hp0, pauli_trace]; simp
        simp_rw [hterm]
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
      rw [hprod]
      congr 1
      unfold projBranch
      rw [tensorLast_kronN]
      refine congrArg (kronN (m + 1)) (funext fun i => ?_)
      refine Fin.lastCases ?_ (fun r => ?_) i
      · simp only [Fin.snoc_last, Fin.val_last, show ¬(m < m) by omega, ↓reduceDIte]
        have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
        rw [hp0, Matrix.mul_one, Matrix.mul_one]
      · simp only [Fin.snoc_castSucc, Fin.val_castSucc, r.isLt, ↓reduceDIte]
        have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
        rw [hp0, Matrix.mul_one, projBloch_mul (M.unit r (outcomePrefix s r))]
        simp
    have hj : ∀ j : Fin 3,
        trTail N (m + 1) hmN
          (extProjPrefix N m (Nat.le_of_lt hmN) M s *
            ((c j : ℂ) • pauliTensor N (fun _ => j.succ)) *
            extProjPrefix N m (Nat.le_of_lt hmN) M s) = 0 := by
      intro j
      rw [Matrix.mul_smul, Matrix.smul_mul, trTail_smul]
      unfold extProjPrefix pauliTensor
      rw [kronN_mul, kronN_mul, trTail_kronN]
      have hprod0 :
          (∏ r : Fin (N - (m + 1)),
              Matrix.trace
                ((if hr : (m + 1 + r.val) < m then
                    projBloch (M.bloch ⟨m + 1 + r.val, hr⟩ (outcomePrefix s ⟨m + 1 + r.val, hr⟩))
                      (s ⟨m + 1 + r.val, hr⟩)
                  else pauli 0) * pauli j.succ *
                  (if hr : (m + 1 + r.val) < m then
                    projBloch (M.bloch ⟨m + 1 + r.val, hr⟩ (outcomePrefix s ⟨m + 1 + r.val, hr⟩))
                      (s ⟨m + 1 + r.val, hr⟩)
                  else pauli 0))) = 0 := by
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, by omega⟩ : Fin (N - (m + 1)))) ?_
        have hnot : ¬(m + 1 + 0 < m) := by omega
        simp only [hnot, ↓reduceDIte]
        have hp0 : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
          ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
        rw [hp0, Matrix.one_mul, Matrix.mul_one, pauli_trace]; simp [Fin.succ_ne_zero j]
      rw [hprod0, zero_smul, smul_zero]
    rw [h0]
    simp only [hj, Finset.sum_const_zero, add_zero, smul_smul]
    ext x y
    simp only [Matrix.smul_apply, tensorLast, smul_eq_mul]
    have hpow : (2 : ℂ) ^ N = (2 : ℂ) ^ (m + 1) * (2 : ℂ) ^ (N - (m + 1)) := by
      rw [← pow_add, Nat.add_sub_of_le (Nat.le_of_lt hm1)]
    have h2N : (2 : ℂ) ^ N ≠ 0 := pow_ne_zero N (by norm_num)
    have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero m (by norm_num)
    push_cast
    rw [hpow, pow_succ]
    field_simp [h2m]
  have hprob : ∀ s : Fin m → Fin 2,
      branchProb N m hmN (pauliCorrMState N (by omega) c hpsd) M s = (2 ^ m : ℝ)⁻¹ := by
    intro s
    unfold branchProb
    rw [hunnorm s, Matrix.trace_smul, tensorLast_trace, projBranch_trace, one_mul,
      Matrix.trace_smul, pauli_trace]
    simp only [↓reduceIte, smul_eq_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  unfold condMeasEntropy
  have hterm : ∀ s : Fin m → Fin 2,
      (if hp : 0 < branchProb N m hmN (pauliCorrMState N (by omega) c hpsd) M s then
        branchProb N m hmN (pauliCorrMState N (by omega) c hpsd) M s *
          S_bit (branchMState N m hmN (pauliCorrMState N (by omega) c hpsd) M s hp)
      else 0) = (2 ^ m : ℝ)⁻¹ := by
    intro s
    have hp : 0 < branchProb N m hmN (pauliCorrMState N (by omega) c hpsd) M s := by
      rw [hprob s]; positivity
    simp only [hp, ↓reduceDIte]
    have hσm : (branchMState N m hmN (pauliCorrMState N (by omega) c hpsd) M s hp).m =
        tensorLast (projBranch M s)
          (((2 : ℝ)⁻¹ : ℂ) • (pauli 0 + ∑ j : Fin 3, ((0 : ℝ) : ℂ) • pauli j.succ)) := by
      unfold branchMState
      simp only [MState.m, hprob s, hunnorm s, smul_smul, ← Complex.ofReal_inv,
        ← Complex.ofReal_mul, inv_inv,
        mul_inv_cancel₀ (by positivity : (2 ^ m : ℝ) ≠ 0), Complex.ofReal_one, one_smul]
      simp
    have hS := S_bit_tensorLast_projBranch_bloch M s (fun _ => 0) (by simp)
      (branchMState N m hmN (pauliCorrMState N (by omega) c hpsd) M s hp) hσm
    simp only [zero_pow two_ne_zero, Finset.sum_const_zero, Real.sqrt_zero, paperH_zero,
      mul_zero, sub_zero] at hS
    rw [hS, mul_one, hprob s]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  push_cast
  exact mul_inv_cancel₀ (by positivity)

/-- Every valid `pauliCorrOp N c` (`N ≥ 2`) satisfies `|c_j| ≤ 1` for all `j : Fin 3`. -/
theorem pauliCorrOp_abs_le_one {N : ℕ} (hN : 2 ≤ N) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp N c).PosSemidef) :
    max |c 0| (max |c 1| |c 2|) ≤ 1 := by
  rcases Nat.even_or_odd' N with ⟨m, rfl | rfl⟩
  · rcases Nat.even_or_odd' m with ⟨v, rfl | rfl⟩
    · have hv : 1 ≤ v := by omega
      obtain ⟨v', rfl⟩ : ∃ v', v = v' + 1 := ⟨v - 1, by omega⟩
      have h4 : 2 * (2 * (v' + 1)) = 4 * v' + 4 := by ring
      rw [h4] at hpsd
      obtain ⟨h1, h2, h3, h4'⟩ := (pauliCorrOp_mod4_eq0_posSemidef_iff v' c).mp hpsd
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
    · have h4 : 2 * (2 * v + 1) = 4 * v + 2 := by ring
      rw [h4] at hpsd
      obtain ⟨h1, h2, h3, h4'⟩ := (pauliCorrOp_mod4_eq2_posSemidef_iff v c).mp hpsd
      exact max_le (abs_le.mpr ⟨by linarith, by linarith⟩)
        (max_le (abs_le.mpr ⟨by linarith, by linarith⟩) (abs_le.mpr ⟨by linarith, by linarith⟩))
  · have hsum := (pauliCorrOp_odd_posSemidef_iff m c).mp hpsd
    have h0 : |c 0| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)],
      by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]⟩
    have h1 : |c 1| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)],
      by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]⟩
    have h2 : |c 2| ≤ 1 := abs_le.mpr ⟨by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)],
      by nlinarith [sq_nonneg (c 0), sq_nonneg (c 1), sq_nonneg (c 2)]⟩
    exact max_le h0 (max_le h1 h2)

/-- Exact final conditional measurement entropy on `A_N` for any adaptive strategy `M` on `k ≥ 1`
qubits (Eqs. (12), (17), (24)):
`S_{A_N | Π^{A_1…A_{N-1}}}(ρ) = 1 - (1 / 2) * 2⁻ᵏ ∑_s paperH (√(∑_j c_j² w(s, j)²)) ≥ 1 - (1 / 2) paperH c`. -/
theorem condMeasEntropy_pauliCorrMState_final {k : ℕ} (hk : 1 ≤ k) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp (k + 1) c).PosSemidef) (M : AdaptiveProjectiveMeas k) :
    condMeasEntropy (k + 1) k (Nat.lt_succ_self k)
        (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) M =
      1 - (1 / 2) * ((2 ^ k : ℝ)⁻¹ * ∑ s : Fin k → Fin 2,
        paperH (Real.sqrt (∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2))) ∧
    1 - (1 / 2) * paperH (max |c 0| (max |c 1| |c 2|)) ≤
      condMeasEntropy (k + 1) k (Nat.lt_succ_self k)
        (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) M := by
  have hc_le1 : max |c 0| (max |c 1| |c 2|) ≤ 1 := pauliCorrOp_abs_le_one (by omega) c hpsd
  have hbranch_le : ∀ s : Fin k → Fin 2,
      ∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2 ≤ (max |c 0| (max |c 1| |c 2|)) ^ 2 := by
    intro s
    set cmax := max |c 0| (max |c 1| |c 2|)
    have hc_le : ∀ j : Fin 3, (c j) ^ 2 ≤ cmax ^ 2 := by
      intro j
      have habs : |c j| ≤ cmax := by
        fin_cases j
        · exact le_max_left _ _
        · exact le_trans (le_max_left _ _) (le_max_right _ _)
        · exact le_trans (le_max_right _ _) (le_max_right _ _)
      rw [← sq_abs (c j)]
      exact pow_le_pow_left₀ (abs_nonneg _) habs 2
    calc
      ∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2
          = ∑ j : Fin 3, (c j) ^ 2 * (branchCoeff M s j) ^ 2 := by
              refine Finset.sum_congr rfl fun j _ => mul_pow _ _ 2
      _ ≤ ∑ j : Fin 3, cmax ^ 2 * (branchCoeff M s j) ^ 2 :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hc_le j) (sq_nonneg _)
      _ = cmax ^ 2 * ∑ j : Fin 3, (branchCoeff M s j) ^ 2 := (Finset.mul_sum _ _ _).symm
      _ ≤ cmax ^ 2 * 1 := mul_le_mul_of_nonneg_left (branchCoeff_sq_sum_le_one k hk M s) (sq_nonneg _)
      _ = cmax ^ 2 := mul_one _
  have hunnorm : ∀ s : Fin k → Fin 2,
      unnormBranchOp (k + 1) k (Nat.lt_succ_self k)
          (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) M s =
        ((2 ^ k : ℝ)⁻¹ : ℂ) •
          tensorLast (projBranch M s)
            (((2 : ℝ)⁻¹ : ℂ) •
              (pauli 0 + ∑ j : Fin 3, ((c j * branchCoeff M s j : ℝ) : ℂ) • pauli j.succ)) := by
    intro s
    unfold unnormBranchOp
    change trTail (k + 1) (k + 1) le_rfl
      (extProjPrefix (k + 1) k (Nat.le_succ k) M s * pauliCorrOp (k + 1) c *
        extProjPrefix (k + 1) k (Nat.le_succ k) M s) = _
    rw [trTail_self, extProjPrefix_eq_extProjBranch, extProjBranch_pauliCorrOp]
    ext x y
    simp only [Matrix.smul_apply, tensorLast, smul_eq_mul, pow_succ, mul_inv,
      Complex.ofReal_mul]
    ring
  have hprob : ∀ s : Fin k → Fin 2,
      branchProb (k + 1) k (Nat.lt_succ_self k)
        (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) M s = (2 ^ k : ℝ)⁻¹ := by
    intro s
    unfold branchProb
    rw [hunnorm s, Matrix.trace_smul, tensorLast_trace, projBranch_trace, one_mul,
      Matrix.trace_smul, Matrix.trace_add, Matrix.trace_sum, pauli_trace]
    have h0 : ∀ j : Fin 3,
        Matrix.trace (((c j * branchCoeff M s j : ℝ) : ℂ) • pauli j.succ) = 0 := by
      intro j; rw [Matrix.trace_smul, pauli_trace]; simp [Fin.succ_ne_zero j]
    simp only [↓reduceIte, h0, Finset.sum_const_zero, add_zero, smul_eq_mul]
    rw [← Complex.ofReal_inv, ← Complex.ofReal_inv, ← Complex.ofReal_ofNat,
      ← Complex.ofReal_mul, ← Complex.ofReal_mul, Complex.ofReal_re]
    ring
  have hformula :
      condMeasEntropy (k + 1) k (Nat.lt_succ_self k)
          (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) M =
        1 - (1 / 2) * ((2 ^ k : ℝ)⁻¹ * ∑ s : Fin k → Fin 2,
          paperH (Real.sqrt (∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2))) := by
    unfold condMeasEntropy
    have hterm : ∀ s : Fin k → Fin 2,
        (if hp : 0 < branchProb (k + 1) k (Nat.lt_succ_self k)
            (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) M s then
          branchProb (k + 1) k (Nat.lt_succ_self k)
              (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) M s *
            S_bit (branchMState (k + 1) k (Nat.lt_succ_self k)
              (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) M s hp)
        else 0) =
          (2 ^ k : ℝ)⁻¹ * (1 - (1 / 2) *
            paperH (Real.sqrt (∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2))) := by
      intro s
      have hp : 0 < branchProb (k + 1) k (Nat.lt_succ_self k)
          (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) M s := by
        rw [hprob s]; positivity
      simp only [hp, ↓reduceDIte]
      have hσm : (branchMState (k + 1) k (Nat.lt_succ_self k)
            (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) M s hp).m =
          tensorLast (projBranch M s)
            (((2 : ℝ)⁻¹ : ℂ) •
              (pauli 0 + ∑ j : Fin 3, ((c j * branchCoeff M s j : ℝ) : ℂ) • pauli j.succ)) := by
        unfold branchMState
        simp only [MState.m, hprob s, hunnorm s, smul_smul, ← Complex.ofReal_inv,
          ← Complex.ofReal_mul, inv_inv,
          mul_inv_cancel₀ (by positivity : (2 ^ k : ℝ) ≠ 0), Complex.ofReal_one, one_smul]
        rfl
      have hle1 : ∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2 ≤ 1 := by
        have hcmax_nn : 0 ≤ max |c 0| (max |c 1| |c 2|) := le_trans (abs_nonneg _) (le_max_left _ _)
        exact le_trans (hbranch_le s) (by nlinarith)
      rw [S_bit_tensorLast_projBranch_bloch M s (fun j => c j * branchCoeff M s j) hle1 _ hσm,
        hprob s]
    simp_rw [hterm]
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_fin, nsmul_eq_mul, mul_one,
      ← Finset.mul_sum]
    have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
    push_cast
    field_simp [h2k]
  refine ⟨hformula, ?_⟩
  rw [hformula]
  set cmax := max |c 0| (max |c 1| |c 2|)
  have hcmax_nn : 0 ≤ cmax := le_trans (abs_nonneg _) (le_max_left _ _)
  have hH_le : ∀ s : Fin k → Fin 2,
      paperH (Real.sqrt (∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2)) ≤ paperH cmax := by
    intro s
    have hsqrt_le : Real.sqrt (∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2) ≤ cmax := by
      calc Real.sqrt (∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2)
          ≤ Real.sqrt (cmax ^ 2) := Real.sqrt_le_sqrt (hbranch_le s)
        _ = cmax := Real.sqrt_sq hcmax_nn
    exact strictMonoOn_paperH.monotoneOn
      ⟨Real.sqrt_nonneg _, le_trans hsqrt_le hc_le1⟩
      ⟨hcmax_nn, hc_le1⟩ hsqrt_le
  have havg : (2 ^ k : ℝ)⁻¹ * ∑ s : Fin k → Fin 2,
      paperH (Real.sqrt (∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2)) ≤ paperH cmax := by
    calc
      (2 ^ k : ℝ)⁻¹ * ∑ s : Fin k → Fin 2,
          paperH (Real.sqrt (∑ j : Fin 3, (c j * branchCoeff M s j) ^ 2))
          ≤ (2 ^ k : ℝ)⁻¹ * ∑ _s : Fin k → Fin 2, paperH cmax :=
            mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun s _ => hH_le s) (by positivity)
      _ = (2 ^ k : ℝ)⁻¹ * ((2 ^ k : ℝ) * paperH cmax) := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
              Fintype.card_fin, nsmul_eq_mul]; push_cast; rfl
      _ = paperH cmax := by
            have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
            field_simp [h2k]
  linarith

/-- Coordinate-axis measurement `axisMeas k j₀` achieves exact final conditional entropy
`1 - (1 / 2) paperH (|c j₀|)` (Eqs. (12), (17), (24)). -/
theorem condMeasEntropy_pauliCorrMState_axisMeas {k : ℕ} (hk : 1 ≤ k) (j₀ : Fin 3)
    (c : Fin 3 → ℝ) (hpsd : (pauliCorrOp (k + 1) c).PosSemidef) :
    condMeasEntropy (k + 1) k (Nat.lt_succ_self k)
        (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) (axisMeas k j₀) =
      1 - (1 / 2) * paperH |c j₀| := by
  rw [(condMeasEntropy_pauliCorrMState_final hk c hpsd (axisMeas k j₀)).1]
  have hbc : ∀ (s : Fin k → Fin 2) (j : Fin 3),
      (branchCoeff (axisMeas k j₀) s j) ^ 2 = if j = j₀ then 1 else 0 := by
    intro s j
    by_cases hj : j = j₀
    · subst hj
      simp only [↓reduceIte, branchCoeff, axisMeas, mul_one]
      rw [← Finset.prod_pow]
      refine Finset.prod_eq_one fun i _ => ?_
      split_ifs <;> norm_num
    · simp only [hj, ↓reduceIte]
      have h0 : branchCoeff (axisMeas k j₀) s j = 0 := by
        unfold branchCoeff axisMeas
        refine Finset.prod_eq_zero (Finset.mem_univ (⟨0, hk⟩ : Fin k)) ?_
        dsimp only; simp only [hj, ↓reduceIte, mul_zero]
      rw [h0, zero_pow two_ne_zero]
  have hterm : ∀ s : Fin k → Fin 2,
      paperH (Real.sqrt (∑ j : Fin 3, (c j * branchCoeff (axisMeas k j₀) s j) ^ 2)) =
        paperH |c j₀| := by
    intro s
    congr 1
    have hsum : ∑ j : Fin 3, (c j * branchCoeff (axisMeas k j₀) s j) ^ 2 = (c j₀) ^ 2 := by
      have : ∀ j : Fin 3, (c j * branchCoeff (axisMeas k j₀) s j) ^ 2 =
          (c j) ^ 2 * if j = j₀ then 1 else 0 := fun j => by rw [mul_pow, hbc s j]
      simp_rw [this]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro j _ hne; simp [hne]
      · simp
    rw [hsum, Real.sqrt_sq_eq_abs]
  simp_rw [hterm]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
    nsmul_eq_mul]
  have h2k : (2 : ℝ) ^ k ≠ 0 := by positivity
  push_cast
  field_simp [h2k]

/-- Master reduction for Eq. (1) on any valid `(k + 1)`-qubit Pauli-correlation state (`k ≥ 1`):
`D_{A_1;…;A_{k+1}}(ρ) = (k + 1) - S_bit(ρ) - (1 / 2) paperH (max{|c₁|, |c₂|, |c₃|})`. -/
theorem multipartiteQuantumDiscord_pauliCorrMState (k : ℕ) (hk : 1 ≤ k) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp (k + 1) c).PosSemidef) :
    multipartiteQuantumDiscord k (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) =
      (k + 1 : ℝ) - S_bit (pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd) -
        (1 / 2) * paperH (max |c 0| (max |c 1| |c 2|)) := by
  let ρ := pauliCorrMState (k + 1) (Nat.succ_pos k) c hpsd
  have hmarg : S_bit (firstQubitMarginal ρ) = 1 :=
    (firstQubitMarginal_pauliCorrMState k hk c hpsd).2
  have hprefix_eq : ∀ (M : AdaptiveProjectiveMeas k),
      prefixMeas M k le_rfl = M := by
    intro M; cases M; rfl
  have hsum_split : ∀ (M : AdaptiveProjectiveMeas k),
      (∑ r : Fin k,
          condMeasEntropy (k + 1) (r.val + 1) (by omega) ρ
            (prefixMeas M (r.val + 1) (by omega))) =
        (k - 1 : ℝ) + condMeasEntropy (k + 1) k (Nat.lt_succ_self k) ρ M := by
    intro M
    let rlast : Fin k := ⟨k - 1, by omega⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ rlast)]
    have hlast_term :
        condMeasEntropy (k + 1) (rlast.val + 1) (by omega) ρ
            (prefixMeas M (rlast.val + 1) (by omega)) =
          condMeasEntropy (k + 1) k (Nat.lt_succ_self k) ρ M := by
      have hcongr : ∀ (m : ℕ) (hm : m ≤ k) (hm' : m < k + 1), m = k →
          condMeasEntropy (k + 1) m hm' ρ (prefixMeas M m hm) =
            condMeasEntropy (k + 1) k (Nat.lt_succ_self k) ρ M := by
        rintro _ hm hm' rfl; rw [hprefix_eq]
      exact hcongr (rlast.val + 1) (by omega) (by omega) (by dsimp [rlast]; omega)
    have hrest :
        (∑ r ∈ Finset.univ.erase rlast,
            condMeasEntropy (k + 1) (r.val + 1) (by omega) ρ
              (prefixMeas M (r.val + 1) (by omega))) = (k - 1 : ℝ) := by
      have h1 : ∀ r ∈ Finset.univ.erase rlast,
          condMeasEntropy (k + 1) (r.val + 1) (by omega) ρ
            (prefixMeas M (r.val + 1) (by omega)) = 1 := by
        intro r hr
        have hne : r ≠ rlast := (Finset.mem_erase.mp hr).1
        have hlt : r.val + 1 + 1 < k + 1 := by
          have : r.val ≠ k - 1 := fun h => hne (Fin.ext h)
          omega
        exact condMeasEntropy_pauliCorrMState_intermediate hlt c hpsd _
      rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      rw [Nat.cast_sub hk, Nat.cast_one]
    rw [hlast_term, hrest, add_comm]
  set cmax := max |c 0| (max |c 1| |c 2|)
  set target := (k + 1 : ℝ) - S_bit ρ - (1 / 2) * paperH cmax
  have hlower : ∀ d ∈ { d : ℝ | ∃ M : AdaptiveProjectiveMeas k,
      d = -(S_bit ρ - S_bit (firstQubitMarginal ρ)) +
        ∑ r : Fin k,
          condMeasEntropy (k + 1) (r.val + 1) (by omega) ρ
            (prefixMeas M (r.val + 1) (by omega)) }, target ≤ d := by
    rintro d ⟨M, rfl⟩
    rw [hmarg, hsum_split M]
    have hge : 1 - (1 / 2) * paperH cmax ≤ condMeasEntropy (k + 1) k (Nat.lt_succ_self k) ρ M :=
      (condMeasEntropy_pauliCorrMState_final hk c hpsd M).2
    dsimp only [target]
    linarith
  have hex_max : ∃ j₀ : Fin 3, |c j₀| = cmax := by
    by_cases h0 : |c 0| ≥ max |c 1| |c 2|
    · exact ⟨0, (max_eq_left h0).symm⟩
    · push Not at h0
      have hmax : cmax = max |c 1| |c 2| := max_eq_right h0.le
      by_cases h1 : |c 1| ≥ |c 2|
      · exact ⟨1, by rw [hmax, max_eq_left h1]⟩
      · push Not at h1
        exact ⟨2, by rw [hmax, max_eq_right h1.le]⟩
  obtain ⟨j₀, hj₀⟩ := hex_max
  have hmem : target ∈ { d : ℝ | ∃ M : AdaptiveProjectiveMeas k,
      d = -(S_bit ρ - S_bit (firstQubitMarginal ρ)) +
        ∑ r : Fin k,
          condMeasEntropy (k + 1) (r.val + 1) (by omega) ρ
            (prefixMeas M (r.val + 1) (by omega)) } := by
    refine ⟨axisMeas k j₀, ?_⟩
    rw [hmarg, hsum_split (axisMeas k j₀), condMeasEntropy_pauliCorrMState_axisMeas hk j₀ c hpsd,
      hj₀]
    dsimp only [target]
    ring
  unfold multipartiteQuantumDiscord
  exact le_antisymm (csInf_le ⟨target, hlower⟩ hmem) (le_csInf ⟨target, hmem⟩ hlower)

/-- **Theorem 1 (1)** of Li–Zhu–Liang–Ye–Fei (Eq. (19)): for every odd `N = 2v + 1` (`v ≥ 1`),
`D_{A_1;…;A_{2v+1}}(ρ) = (1/2) paperH ξ - (1/2) paperH c`, where `ξ = √(c₁² + c₂² + c₃²)` and
`c = max{|c₁|, |c₂|, |c₃|}`. -/
theorem theorem1_odd (v : ℕ) (hv : 1 ≤ v) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp (2 * v + 1) c).PosSemidef) :
    multipartiteQuantumDiscord (2 * v)
        (pauliCorrMState (2 * v + 1) (by omega) c hpsd) =
      (1 / 2) * paperH (Real.sqrt (c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2)) -
        (1 / 2) * paperH (max |c 0| (max |c 1| |c 2|)) := by
  rw [multipartiteQuantumDiscord_pauliCorrMState (2 * v) (by omega) c hpsd,
    pauliCorrMState_odd_S_bit v c hpsd]
  push_cast
  ring

/-- **Theorem 1 (2)** of Li–Zhu–Liang–Ye–Fei (Eq. (20)): for every `N = 4v - 2` (`4*v + 2`, `v ≥ 0`),
`D_{A_1;…;A_{4v+2}}(ρ) = (1/4) [qlog(1-c₁-c₂-c₃) + qlog(1-c₁+c₂+c₃) + qlog(1+c₁-c₂+c₃) + qlog(1+c₁+c₂-c₃)] - (1/2) paperH c`. -/
theorem theorem1_mod4_eq2 (v : ℕ) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp (4 * v + 2) c).PosSemidef) :
    multipartiteQuantumDiscord (4 * v + 1)
        (pauliCorrMState (4 * v + 2) (by omega) c hpsd) =
      (1 / 4) * (qlog (1 - c 0 - c 1 - c 2) + qlog (1 - c 0 + c 1 + c 2) +
          qlog (1 + c 0 - c 1 + c 2) + qlog (1 + c 0 + c 1 - c 2)) -
        (1 / 2) * paperH (max |c 0| (max |c 1| |c 2|)) := by
  rw [multipartiteQuantumDiscord_pauliCorrMState (4 * v + 1) (by omega) c hpsd,
    pauliCorrMState_mod4_eq2_S_bit v c hpsd]
  push_cast
  ring

/-- **Theorem 1 (3)** of Li–Zhu–Liang–Ye–Fei (Eq. (21)): for every `N = 4v` (`4*v + 4`, `v ≥ 0`),
`D_{A_1;…;A_{4v+4}}(ρ) = (1/4) [qlog(1+c₁-c₂-c₃) + qlog(1-c₁+c₂-c₃) + qlog(1-c₁-c₂+c₃) + qlog(1+c₁+c₂+c₃)] - (1/2) paperH c`. -/
theorem theorem1_mod4_eq0 (v : ℕ) (c : Fin 3 → ℝ)
    (hpsd : (pauliCorrOp (4 * v + 4) c).PosSemidef) :
    multipartiteQuantumDiscord (4 * v + 3)
        (pauliCorrMState (4 * v + 4) (by omega) c hpsd) =
      (1 / 4) * (qlog (1 + c 0 - c 1 - c 2) + qlog (1 - c 0 + c 1 - c 2) +
          qlog (1 - c 0 - c 1 + c 2) + qlog (1 + c 0 + c 1 + c 2)) -
        (1 / 2) * paperH (max |c 0| (max |c 1| |c 2|)) := by
  rw [multipartiteQuantumDiscord_pauliCorrMState (4 * v + 3) (by omega) c hpsd,
    pauliCorrMState_mod4_eq0_S_bit v c hpsd]
  push_cast
  ring

/-- Explicit `N = 3` corollary (Eq. (13)) and `N = 5` corollary (Eq. (25)), showing exact equality
across all odd `N = 2v + 1 ≥ 3`. -/
theorem discord_three_five_odd_periodic (v : ℕ) (hv : 1 ≤ v) (c : Fin 3 → ℝ)
    (hsum : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 ≤ 1) :
    let h3 := (pauliCorrOp_odd_posSemidef_iff 1 c).mpr hsum
    let h5 := (pauliCorrOp_odd_posSemidef_iff 2 c).mpr hsum
    let hN := (pauliCorrOp_odd_posSemidef_iff v c).mpr hsum
    multipartiteQuantumDiscord 2 (pauliCorrMState 3 (by omega) c h3) =
      multipartiteQuantumDiscord 4 (pauliCorrMState 5 (by omega) c h5) ∧
    multipartiteQuantumDiscord (2 * v) (pauliCorrMState (2 * v + 1) (by omega) c hN) =
      multipartiteQuantumDiscord 2 (pauliCorrMState 3 (by omega) c h3) := by
  dsimp only
  rw [theorem1_odd 1 le_rfl c, theorem1_odd 2 (by omega) c, theorem1_odd v hv c]
  exact ⟨rfl, rfl⟩

/-- Explicit `N = 2` (Luo) and `N = 6` (Eq. (26)) periodicity across all `N = 4v + 2`. -/
theorem discord_two_six_mod4_eq2_periodic (v : ℕ) (c : Fin 3 → ℝ)
    (h : 0 ≤ 1 - c 0 - c 1 - c 2 ∧ 0 ≤ 1 - c 0 + c 1 + c 2 ∧
         0 ≤ 1 + c 0 - c 1 + c 2 ∧ 0 ≤ 1 + c 0 + c 1 - c 2) :
    let h2 := (pauliCorrOp_mod4_eq2_posSemidef_iff 0 c).mpr h
    let h6 := (pauliCorrOp_mod4_eq2_posSemidef_iff 1 c).mpr h
    let hN := (pauliCorrOp_mod4_eq2_posSemidef_iff v c).mpr h
    multipartiteQuantumDiscord 1 (pauliCorrMState 2 (by omega) c h2) =
      multipartiteQuantumDiscord 5 (pauliCorrMState 6 (by omega) c h6) ∧
    multipartiteQuantumDiscord (4 * v + 1) (pauliCorrMState (4 * v + 2) (by omega) c hN) =
      multipartiteQuantumDiscord 1 (pauliCorrMState 2 (by omega) c h2) := by
  dsimp only
  rw [theorem1_mod4_eq2 0 c, theorem1_mod4_eq2 1 c, theorem1_mod4_eq2 v c]
  exact ⟨rfl, rfl⟩

/-- Explicit `N = 4` (Eq. (18)) periodicity across all `N = 4*v + 4`. -/
theorem discord_four_mod4_eq0_periodic (v : ℕ) (c : Fin 3 → ℝ)
    (h : 0 ≤ 1 + c 0 - c 1 - c 2 ∧ 0 ≤ 1 - c 0 + c 1 - c 2 ∧
         0 ≤ 1 - c 0 - c 1 + c 2 ∧ 0 ≤ 1 + c 0 + c 1 + c 2) :
    let h4 := (pauliCorrOp_mod4_eq0_posSemidef_iff 0 c).mpr h
    let hN := (pauliCorrOp_mod4_eq0_posSemidef_iff v c).mpr h
    multipartiteQuantumDiscord (4 * v + 3) (pauliCorrMState (4 * v + 4) (by omega) c hN) =
      multipartiteQuantumDiscord 3 (pauliCorrMState 4 (by omega) c h4) := by
  dsimp only
  rw [theorem1_mod4_eq0 v c, theorem1_mod4_eq0 0 c]

end
end QatlibQuantumInformation.Papers.MultiQubitQD21

