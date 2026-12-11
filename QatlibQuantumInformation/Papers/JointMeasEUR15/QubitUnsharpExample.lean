module

public import QatlibQuantumInformation.Papers.JointMeasEUR15.EntropicSteering
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Two-qubit singlet example and unsharp Pauli X/Z joint measurability

This module formalizes Section III.A (Eqs. (7)–(11)) of H. S. Karthik, A. R. Usha Devi,
and A. K. Rajagopal, *Joint measurability, steering and entropic uncertainty*
(arXiv:1410.1148v2; Phys. Rev. A 91, 012115, 2015), together with a complete proof of:

* The single-qubit Maassen–Uffink entropic uncertainty relation `H₂(X) + H₂(Z) ≥ 1` for
  every qubit state `ρ : MState (Fin 2)`.
* The exact singlet joint probabilities `p(x, x') = (1 - η x x') / 4` and conditional
  entropy sum `H₂(X | X') + H₂(Z | Z') = 2 h₂((1 + η) / 2)` (Eqs. (9)–(10)).
* The exact Busch–Stano joint measurability threshold `η ≤ 1 / √2` for unsharp qubit
  Pauli `X` and `Z` POVMs (both constructive sufficiency and necessity).
* The entropic steering inequality `H₂(X | X') + H₂(Z | Z') ≥ 1` for all `0 ≤ η ≤ 1 / √2`
  and for arbitrary bipartite states with any jointly measurable Bob POVMs (Eq. (11)).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.JointMeasEUR15

open scoped BigOperators Kronecker ComplexOrder RealInnerProductSpace Matrix
open QatlibQuantumInformation.Concepts.POVM
open QatlibQuantumInformation.Concepts.ShannonEntropy

/-- Sign encoding of binary measurement outcomes: `0 ↦ +1`, `1 ↦ -1`. -/
def pmSign (i : Fin 2) : ℝ :=
  if i = 0 then 1 else -1

private lemma pmSign_zero : pmSign 0 = 1 := rfl

private lemma pmSign_one : pmSign 1 = -1 := by
  unfold pmSign
  have h : (1 : Fin 2) ≠ 0 := by decide
  simp [h]

private lemma povm_ext {X d : Type*} [Fintype X] [Fintype d] [DecidableEq d]
    {A B : POVM X d} (h : ∀ x, A.mats x = B.mats x) : A = B := by
  cases A
  cases B
  congr
  funext x
  exact h x

/-- Single-qubit Pauli `X` matrix as a `HermitianMat (Fin 2) ℂ`. -/
def pauliX : HermitianMat (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

/-- Single-qubit Pauli `Z` matrix as a `HermitianMat (Fin 2) ℂ`. -/
def pauliZ : HermitianMat (Fin 2) ℂ :=
  ⟨!![1, 0; 0, -1], by
    ext i j
    fin_cases i <;> fin_cases j <;> simp⟩

private lemma pauliXZ_entry (a b c : ℝ) :
    let H := a • (1 : HermitianMat (Fin 2) ℂ) + b • pauliX + c • pauliZ
    H.mat 0 0 = ((a + c : ℝ) : ℂ) ∧
    H.mat 0 1 = (b : ℂ) ∧
    H.mat 1 0 = (b : ℂ) ∧
    H.mat 1 1 = ((a - c : ℝ) : ℂ) := by
  dsimp only
  rw [HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_smul, HermitianMat.mat_smul,
    HermitianMat.mat_smul, HermitianMat.mat_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [pauliX, pauliZ, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, sub_eq_add_neg]

/-- Positivity criterion for a real symmetric `2 × 2` Hermitian matrix of the form
`a • 1 + b • pauliX + c • pauliZ`: it is positive semidefinite whenever `0 ≤ a` and
`b ^ 2 + c ^ 2 ≤ a ^ 2`. -/
theorem hermitian_pauliXZ_nonneg {a b c : ℝ} (ha : 0 ≤ a) (hbc : b ^ 2 + c ^ 2 ≤ a ^ 2) :
    0 ≤ a • (1 : HermitianMat (Fin 2) ℂ) + b • pauliX + c • pauliZ := by
  set H : HermitianMat (Fin 2) ℂ := a • (1 : HermitianMat (Fin 2) ℂ) + b • pauliX + c • pauliZ
  obtain ⟨h00, h01, h10, h11⟩ := pauliXZ_entry a b c
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨H.H, ?_⟩
  intro v
  have hv : star v ⬝ᵥ H.mat *ᵥ v =
      (((a + c) * Complex.normSq (v 0) + (a - c) * Complex.normSq (v 1) +
        2 * b * (star (v 0) * v 1).re : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply]
    change star (v 0) * (H.mat 0 0 * v 0 + H.mat 0 1 * v 1) +
      star (v 1) * (H.mat 1 0 * v 0 + H.mat 1 1 * v 1) = _
    rw [h00, h01, h10, h11]
    apply Complex.ext
    · simp [Complex.normSq_apply]
      ring
    · simp [Complex.normSq_apply]
      ring
  rw [hv, Complex.le_def]
  refine ⟨?_, by simp⟩
  simp only [Complex.zero_re, Complex.ofReal_re]
  set r0 : ℝ := ‖v 0‖
  set r1 : ℝ := ‖v 1‖
  have hn0 : Complex.normSq (v 0) = r0 ^ 2 := Complex.normSq_eq_norm_sq (v 0)
  have hn1 : Complex.normSq (v 1) = r1 ^ 2 := Complex.normSq_eq_norm_sq (v 1)
  have hre : |(star (v 0) * v 1).re| ≤ r0 * r1 := by
    calc
      |(star (v 0) * v 1).re| ≤ ‖star (v 0) * v 1‖ := Complex.abs_re_le_norm _
      _ = r0 * r1 := by simp [r0, r1]
  have hcross : -(2 * |b| * r0 * r1) ≤ 2 * b * (star (v 0) * v 1).re := by
    have h1 : |2 * b * (star (v 0) * v 1).re| ≤ 2 * |b| * r0 * r1 := by
      rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      nlinarith [abs_nonneg b, hre]
    linarith [(abs_le.mp h1).1]
  rw [hn0, hn1]
  have hrad : (a + c) * r0 ^ 2 + (a - c) * r1 ^ 2 - 2 * |b| * r0 * r1 ≥ 0 := by
    by_cases h0 : a + c = 0
    · have hc_eq : c = -a := by linarith
      have hb_eq : b = 0 := by nlinarith [hbc, hc_eq]
      rw [hb_eq, abs_zero]
      nlinarith [ha, hc_eq, sq_nonneg r1]
    · have hca : c ≤ a := by nlinarith
      have hnca : -a ≤ c := by nlinarith
      have hpos : 0 < a + c := lt_of_le_of_ne (by linarith) (Ne.symm h0)
      have hdisc : b ^ 2 ≤ (a + c) * (a - c) := by nlinarith [hbc]
      have hsq : 0 ≤ ((a + c) * r0 - |b| * r1) ^ 2 := sq_nonneg _
      have hkey : 0 ≤ (a + c) * ((a + c) * r0 ^ 2 + (a - c) * r1 ^ 2 - 2 * |b| * r0 * r1) := by
        nlinarith [hsq, hdisc, sq_abs b, sq_nonneg r1]
      nlinarith
  linarith

/-- Unsharp Pauli `X` qubit POVM `E_{X'}(x') = (I + η x' X) / 2` for `0 ≤ η ≤ 1`
(Eq. (8) of arXiv:1410.1148v2). -/
def unsharpX (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : POVM (Fin 2) (Fin 2) where
  mats i := (1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((η * pmSign i) / 2) • pauliX
  nonneg i := by
    have h := hermitian_pauliXZ_nonneg (a := 1 / 2) (b := (η * pmSign i) / 2) (c := 0)
      (by norm_num) (by
        fin_cases i <;> simp [pmSign_zero, pmSign_one] <;> nlinarith)
    simpa using h
  normalized := by
    rw [Fin.sum_univ_two, pmSign_zero, pmSign_one]
    module

/-- Unsharp Pauli `Z` qubit POVM `E_{Z'}(z') = (I + η z' Z) / 2` for `0 ≤ η ≤ 1`
(Eq. (8) of arXiv:1410.1148v2). -/
def unsharpZ (η : ℝ) (h0 : 0 ≤ η) (h1 : η ≤ 1) : POVM (Fin 2) (Fin 2) where
  mats i := (1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((η * pmSign i) / 2) • pauliZ
  nonneg i := by
    have h := hermitian_pauliXZ_nonneg (a := 1 / 2) (b := 0) (c := (η * pmSign i) / 2)
      (by norm_num) (by
        fin_cases i <;> simp [pmSign_zero, pmSign_one] <;> nlinarith)
    simpa using h
  normalized := by
    rw [Fin.sum_univ_two, pmSign_zero, pmSign_one]
    module

/-- Sharp projective Pauli `X` measurement `Π_X(x) = (I + x X) / 2` (Eq. (7) of
arXiv:1410.1148v2). -/
def sharpX : POVM (Fin 2) (Fin 2) :=
  unsharpX 1 (by norm_num) (by norm_num)

/-- Sharp projective Pauli `Z` measurement `Π_Z(z) = (I + z Z) / 2` (Eq. (7) of
arXiv:1410.1148v2). -/
def sharpZ : POVM (Fin 2) (Fin 2) :=
  unsharpZ 1 (by norm_num) (by norm_num)

/-- Bloch-ball constraint `⟪pauliX, ρ.M⟫ ^ 2 + ⟪pauliZ, ρ.M⟫ ^ 2 ≤ 1` for every
qubit density matrix `ρ : MState (Fin 2)`. -/
theorem qubit_bloch_xz_sq_le_one (ρ : MState (Fin 2)) :
    ⟪pauliX, ρ.M⟫ ^ 2 + ⟪pauliZ, ρ.M⟫ ^ 2 ≤ 1 := by
  set x : ℝ := ⟪pauliX, ρ.M⟫
  set z : ℝ := ⟪pauliZ, ρ.M⟫
  have h10 : ρ.m 1 0 = star (ρ.m 0 1) := by
    have hH := congr_fun (congr_fun ρ.M.H 1) 0
    change star (ρ.m 0 1) = ρ.m 1 0 at hH
    exact hH.symm
  have hx_eq : x = 2 * (ρ.m 0 1).re := by
    change ⟪pauliX, ρ.M⟫ = 2 * (ρ.m 0 1).re
    rw [HermitianMat.inner_eq_re_trace]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliX, h10]
    ring
  have hz_eq : z = (ρ.m 0 0).re - (ρ.m 1 1).re := by
    change ⟪pauliZ, ρ.M⟫ = (ρ.m 0 0).re - (ρ.m 1 1).re
    rw [HermitianMat.inner_eq_re_trace]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliZ]
    ring
  have htr : (ρ.m 0 0).re + (ρ.m 1 1).re = 1 := by
    have h : (Matrix.trace ρ.m).re = 1 := by
      have h0 := ρ.tr
      rwa [HermitianMat.trace] at h0
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Complex.add_re] using h
  have h00_im : (ρ.m 0 0).im = 0 := by
    have hH := congr_fun (congr_fun ρ.M.H 0) 0
    have him := congrArg Complex.im hH
    simp [Matrix.conjTranspose_apply] at him
    linarith
  have h11_im : (ρ.m 1 1).im = 0 := by
    have hH := congr_fun (congr_fun ρ.M.H 1) 1
    have him := congrArg Complex.im hH
    simp [Matrix.conjTranspose_apply] at him
    linarith
  have hquad : ∀ a b : ℝ,
      0 ≤ (ρ.m 0 0).re * a ^ 2 + 2 * (ρ.m 0 1).re * a * b + (ρ.m 1 1).re * b ^ 2 := by
    intro a b
    have hpsd := Matrix.posSemidef_iff_dotProduct_mulVec.mp
      (HermitianMat.zero_le_iff.mp ρ.nonneg)
    have hvec := hpsd.2 ![((a : ℂ)), ((b : ℂ))]
    have hre : 0 ≤ (star ![((a : ℂ)), ((b : ℂ))] ⬝ᵥ ρ.m *ᵥ ![((a : ℂ)), ((b : ℂ))]).re :=
      (Complex.le_def.mp hvec).1
    have hexp : (star ![((a : ℂ)), ((b : ℂ))] ⬝ᵥ ρ.m *ᵥ ![((a : ℂ)), ((b : ℂ))]).re =
        (ρ.m 0 0).re * a ^ 2 + 2 * (ρ.m 0 1).re * a * b + (ρ.m 1 1).re * b ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, h10, h00_im, h11_im]
      ring
    linarith
  have h00_nn : 0 ≤ (ρ.m 0 0).re := by simpa using hquad 1 0
  have h11_nn : 0 ≤ (ρ.m 1 1).re := by simpa using hquad 0 1
  have hdet : ((ρ.m 0 1).re) ^ 2 ≤ (ρ.m 0 0).re * (ρ.m 1 1).re := by
    by_cases h0 : (ρ.m 0 0).re = 0
    · have hlin : ∀ b : ℝ, 0 ≤ 2 * (ρ.m 0 1).re * b + (ρ.m 1 1).re * b ^ 2 := by
        intro b; simpa [h0] using hquad 1 b
      by_cases hr : (ρ.m 0 1).re = 0
      · rw [hr, h0]; norm_num
      · exfalso
        let t : ℝ := -(ρ.m 0 1).re / ((ρ.m 1 1).re + 1)
        have hden : 0 < (ρ.m 1 1).re + 1 := by linarith
        have hbad := hlin t
        have hsimp : 2 * (ρ.m 0 1).re * t + (ρ.m 1 1).re * t ^ 2 =
            -(((ρ.m 0 1).re) ^ 2 * ((ρ.m 1 1).re + 2) / ((ρ.m 1 1).re + 1) ^ 2) := by
          dsimp [t]
          field_simp [hden.ne']
          ring
        rw [hsimp] at hbad
        have hsq_pos : 0 < ((ρ.m 0 1).re) ^ 2 := sq_pos_of_ne_zero hr
        have hnum : 0 < ((ρ.m 0 1).re) ^ 2 * ((ρ.m 1 1).re + 2) := by positivity
        have hpos_frac : 0 < ((ρ.m 0 1).re) ^ 2 * ((ρ.m 1 1).re + 2) / ((ρ.m 1 1).re + 1) ^ 2 :=
          div_pos hnum (sq_pos_of_pos hden)
        linarith
    · have hpos : 0 < (ρ.m 0 0).re := lt_of_le_of_ne h00_nn (Ne.symm h0)
      have hq := hquad (-(ρ.m 0 1).re) ((ρ.m 0 0).re)
      nlinarith
  rw [hx_eq, hz_eq]
  nlinarith [htr, hdet]

/-- Single-qubit Maassen–Uffink entropic uncertainty relation for sharp Pauli `X` and `Z`
measurements (Eq. (3) instantiated for `d = 2` unbiased bases in arXiv:1410.1148v2):
`1 ≤ H₂(X, ρ) + H₂(Z, ρ)` for every qubit state `ρ : MState (Fin 2)`. -/
theorem qubit_sharp_xz_eur (ρ : MState (Fin 2)) :
    1 ≤ shannonEntropyBit (fun x => (sharpX.measure ρ x : ℝ)) +
        shannonEntropyBit (fun z => (sharpZ.measure ρ z : ℝ)) := by
  have hsumX : (sharpX.measure ρ 0 : ℝ) + (sharpX.measure ρ 1 : ℝ) = 1 := by
    have h := (sharpX.measure ρ).normalized
    rw [Fin.sum_univ_two] at h
    exact h
  have hsumZ : (sharpZ.measure ρ 0 : ℝ) + (sharpZ.measure ρ 1 : ℝ) = 1 := by
    have h := (sharpZ.measure ρ).normalized
    rw [Fin.sum_univ_two] at h
    exact h
  rw [shannonEntropyBit_fin2 hsumX, shannonEntropyBit_fin2 hsumZ]
  have hpX0 : (sharpX.measure ρ 0 : ℝ) = (1 + ⟪pauliX, ρ.M⟫) / 2 := by
    change ⟪(1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((1 * pmSign 0) / 2) • pauliX, ρ.M⟫ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, HermitianMat.one_inner, ρ.tr,
      pmSign_zero]
    ring
  have hpZ0 : (sharpZ.measure ρ 0 : ℝ) = (1 + ⟪pauliZ, ρ.M⟫) / 2 := by
    change ⟪(1 / 2 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) + ((1 * pmSign 0) / 2) • pauliZ, ρ.M⟫ = _
    rw [inner_add_left, real_inner_smul_left, real_inner_smul_left, HermitianMat.one_inner, ρ.tr,
      pmSign_zero]
    ring
  rw [hpX0, hpZ0]
  have hbloch := qubit_bloch_xz_sq_le_one ρ
  have hx_bound : -1 ≤ ⟪pauliX, ρ.M⟫ ∧ ⟪pauliX, ρ.M⟫ ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg ⟪pauliZ, ρ.M⟫]
  have hz_bound : -1 ≤ ⟪pauliZ, ρ.M⟫ ∧ ⟪pauliZ, ρ.M⟫ ≤ 1 := by
    constructor <;> nlinarith [sq_nonneg ⟪pauliX, ρ.M⟫]
  have h1 := binaryEntropyBit_half_one_add_ge_one_sub_sq hx_bound.1 hx_bound.2
  have h2 := binaryEntropyBit_half_one_add_ge_one_sub_sq hz_bound.1 hz_bound.2
  linarith

/-- Exact Busch–Stano joint measurability characterization for unsharp qubit Pauli `X`
and `Z` POVMs (Sec. III.A of arXiv:1410.1148v2): for `0 ≤ η ≤ 1`, `unsharpX η` and
`unsharpZ η` are jointly measurable if and only if `η ≤ 1 / √2`. -/
theorem qubit_unsharp_xz_jointly_measurable_iff {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    JointlyMeasurablePair (unsharpX η h0 h1) (unsharpZ η h0 h1) ↔ η ≤ 1 / Real.sqrt 2 := by
  rw [jointlyMeasurablePair_iff_exists_marginal]
  constructor
  · rintro ⟨M, hX, hZ⟩
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hbound : ∀ i j : Fin 2,
        0 ≤ Real.sqrt 2 * (M.mats (i, j)).trace -
            pmSign i * ⟪pauliX, M.mats (i, j)⟫ -
            pmSign j * ⟪pauliZ, M.mats (i, j)⟫ := by
      intro i j
      let W : HermitianMat (Fin 2) ℂ :=
        Real.sqrt 2 • (1 : HermitianMat (Fin 2) ℂ) +
        (-pmSign i) • pauliX + (-pmSign j) • pauliZ
      have hW_nn : 0 ≤ W := by
        apply hermitian_pauliXZ_nonneg hsqrt2_pos.le
        have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
        fin_cases i <;> fin_cases j <;> simp [pmSign_zero, pmSign_one, hsq] <;> norm_num
      have hinner : 0 ≤ ⟪W, M.mats (i, j)⟫ := HermitianMat.inner_ge_zero hW_nn (M.nonneg (i, j))
      have hexp : ⟪W, M.mats (i, j)⟫ =
          Real.sqrt 2 * (M.mats (i, j)).trace -
          pmSign i * ⟪pauliX, M.mats (i, j)⟫ -
          pmSign j * ⟪pauliZ, M.mats (i, j)⟫ := by
        dsimp [W]
        rw [inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left,
          real_inner_smul_left, HermitianMat.one_inner]
        ring
      linarith
    have hsum_nn : 0 ≤ ∑ i : Fin 2, ∑ j : Fin 2,
        (Real.sqrt 2 * (M.mats (i, j)).trace -
          pmSign i * ⟪pauliX, M.mats (i, j)⟫ -
          pmSign j * ⟪pauliZ, M.mats (i, j)⟫) :=
      Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hbound i j
    have hsum_tr : ∑ i : Fin 2, ∑ j : Fin 2, (M.mats (i, j)).trace = 2 := by
      have hinner_eq : ∀ i j : Fin 2, (M.mats (i, j)).trace = ⟪(1 : HermitianMat (Fin 2) ℂ), M.mats (i, j)⟫ :=
        fun i j => (HermitianMat.one_inner _).symm
      simp_rw [hinner_eq, ← inner_sum, ← Fintype.sum_prod_type, M.normalized, HermitianMat.one_inner]
      simp [HermitianMat.trace, Matrix.trace, Matrix.diag]
    have hsum_X : ∑ i : Fin 2, ∑ j : Fin 2, pmSign i * ⟪pauliX, M.mats (i, j)⟫ = 2 * η := by
      have hrow : ∀ i : Fin 2, ∑ j : Fin 2, ⟪pauliX, M.mats (i, j)⟫ =
          ⟪pauliX, (unsharpX η h0 h1).mats i⟫ := by
        intro i
        rw [← inner_sum, hX]
        rfl
      simp_rw [← Finset.mul_sum, hrow]
      have hXX : ⟪pauliX, pauliX⟫ = 2 := by
        rw [HermitianMat.inner_eq_re_trace]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliX]
        norm_num
      have hX1 : ⟪pauliX, (1 : HermitianMat (Fin 2) ℂ)⟫ = 0 := by
        rw [HermitianMat.inner_one]
        simp [HermitianMat.trace, Matrix.trace, Matrix.diag, Fin.sum_univ_two, pauliX]
      rw [Fin.sum_univ_two]
      change pmSign 0 * ⟪pauliX, (1 / 2 : ℝ) • 1 + ((η * pmSign 0) / 2) • pauliX⟫ +
          pmSign 1 * ⟪pauliX, (1 / 2 : ℝ) • 1 + ((η * pmSign 1) / 2) • pauliX⟫ = 2 * η
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hX1, hXX, pmSign_zero, pmSign_one]
      ring
    have hsum_Z : ∑ i : Fin 2, ∑ j : Fin 2, pmSign j * ⟪pauliZ, M.mats (i, j)⟫ = 2 * η := by
      rw [Finset.sum_comm]
      have hcol : ∀ j : Fin 2, ∑ i : Fin 2, ⟪pauliZ, M.mats (i, j)⟫ =
          ⟪pauliZ, (unsharpZ η h0 h1).mats j⟫ := by
        intro j
        rw [← inner_sum, hZ]
        rfl
      simp_rw [← Finset.mul_sum, hcol]
      have hZZ : ⟪pauliZ, pauliZ⟫ = 2 := by
        rw [HermitianMat.inner_eq_re_trace]
        simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliZ]
        norm_num
      have hZ1 : ⟪pauliZ, (1 : HermitianMat (Fin 2) ℂ)⟫ = 0 := by
        rw [HermitianMat.inner_one]
        simp [HermitianMat.trace, Matrix.trace, Matrix.diag, Fin.sum_univ_two, pauliZ]
      rw [Fin.sum_univ_two]
      change pmSign 0 * ⟪pauliZ, (1 / 2 : ℝ) • 1 + ((η * pmSign 0) / 2) • pauliZ⟫ +
          pmSign 1 * ⟪pauliZ, (1 / 2 : ℝ) • 1 + ((η * pmSign 1) / 2) • pauliZ⟫ = 2 * η
      rw [inner_add_right, inner_add_right, real_inner_smul_right, real_inner_smul_right,
        real_inner_smul_right, hZ1, hZZ, pmSign_zero, pmSign_one]
      ring
    have hcombine :
        ∑ i : Fin 2, ∑ j : Fin 2,
          (Real.sqrt 2 * (M.mats (i, j)).trace -
            pmSign i * ⟪pauliX, M.mats (i, j)⟫ -
            pmSign j * ⟪pauliZ, M.mats (i, j)⟫) =
        Real.sqrt 2 * 2 - 2 * η - 2 * η := by
      simp_rw [Finset.sum_sub_distrib]
      have htr_scaled :
          ∑ i : Fin 2, ∑ j : Fin 2, Real.sqrt 2 * (M.mats (i, j)).trace =
          Real.sqrt 2 * ∑ i : Fin 2, ∑ j : Fin 2, (M.mats (i, j)).trace := by
        simp_rw [← Finset.mul_sum]
      rw [htr_scaled, hsum_tr, hsum_X, hsum_Z]
    have hineq : 4 * η ≤ 2 * Real.sqrt 2 := by linarith
    rw [le_div_iff₀ hsqrt2_pos]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    nlinarith
  · intro hle
    have hsqrt2_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
    have hη_sq : 2 * η ^ 2 ≤ 1 := by
      have hmul : η * Real.sqrt 2 ≤ 1 := (le_div_iff₀ hsqrt2_pos).mp hle
      have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      nlinarith [sq_nonneg (η * Real.sqrt 2 - 1), hmul, h0, hsqrt2_pos]
    let M : POVM (Fin 2 × Fin 2) (Fin 2) := {
      mats := fun p =>
        (1 / 4 : ℝ) • (1 : HermitianMat (Fin 2) ℂ) +
        (η * pmSign p.1 / 4) • pauliX +
        (η * pmSign p.2 / 4) • pauliZ
      nonneg := fun p => by
        apply hermitian_pauliXZ_nonneg (by norm_num)
        rcases p with ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [pmSign_zero, pmSign_one] <;> nlinarith [hη_sq]
      normalized := by
        rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
        dsimp only
        rw [pmSign_zero, pmSign_one]
        module
    }
    refine ⟨M, ?_, ?_⟩
    · apply povm_ext
      intro x
      change (1 / 2 : ℝ) • 1 + ((η * pmSign x) / 2) • pauliX =
        ∑ y : Fin 2, ((1 / 4 : ℝ) • 1 + (η * pmSign x / 4) • pauliX + (η * pmSign y / 4) • pauliZ)
      rw [Fin.sum_univ_two, pmSign_zero, pmSign_one]
      module
    · apply povm_ext
      intro z
      change (1 / 2 : ℝ) • 1 + ((η * pmSign z) / 2) • pauliZ =
        ∑ x : Fin 2, ((1 / 4 : ℝ) • 1 + (η * pmSign x / 4) • pauliX + (η * pmSign z / 4) • pauliZ)
      rw [Fin.sum_univ_two, pmSign_zero, pmSign_one]
      module

/-- Two-qubit singlet ket `|ψ⁻⟩ = (|01⟩ - |10⟩) / √2` (Sec. III.A of arXiv:1410.1148v2). -/
def singletKet : Ket (Fin 2 × Fin 2) where
  vec p :=
    if p = (0, 1) then (1 / Real.sqrt 2 : ℂ)
    else if p = (1, 0) then -(1 / Real.sqrt 2 : ℂ)
    else 0
  normalized' := by
    have hsq : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    simp [Fintype.sum_prod_type, Fin.sum_univ_two]
    field_simp
    linarith

/-- Two-qubit maximally entangled singlet state `|ψ⁻⟩⟨ψ⁻|` (Sec. III.A of
arXiv:1410.1148v2). -/
def singletState : MState (Fin 2 × Fin 2) :=
  MState.pure singletKet

/-- Closed-form expectation value of a tensor product observable `A ⊗ B` in the two-qubit
singlet state `|ψ⁻⟩⟨ψ⁻|`. -/
private lemma singlet_expectation (A B : HermitianMat (Fin 2) ℂ) :
    ⟪A.kronecker B, singletState.M⟫ =
      ((A.mat 0 0 * B.mat 1 1 - A.mat 0 1 * B.mat 1 0 -
        A.mat 1 0 * B.mat 0 1 + A.mat 1 1 * B.mat 0 0) / 2).re := by
  unfold singletState
  rw [HermitianMat.inner_eq_re_trace]
  change Complex.re _ = Complex.re _
  congr 1
  have hsq : ((Real.sqrt 2 : ℂ)) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hsqrt : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hket00 : singletKet.vec (0, 0) = 0 := by simp [singletKet]
  have hket11 : singletKet.vec (1, 1) = 0 := by simp [singletKet]
  have hket01 : singletKet.vec (0, 1) = (1 / Real.sqrt 2 : ℂ) := by simp [singletKet]
  have hket10 : singletKet.vec (1, 0) = -(1 / Real.sqrt 2 : ℂ) := by simp [singletKet]
  have hpure : ∀ p q : Fin 2 × Fin 2,
      (MState.pure singletKet).m p q = singletKet.vec p * star (singletKet.vec q) := by
    intro p q
    rfl
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two, HermitianMat.kronecker_mat, Matrix.kroneckerMap_apply]
  change (A.mat 0 0 * B.mat 0 0 * (MState.pure singletKet).m (0, 0) (0, 0) +
      A.mat 0 0 * B.mat 0 1 * (MState.pure singletKet).m (0, 1) (0, 0) +
      (A.mat 0 1 * B.mat 0 0 * (MState.pure singletKet).m (1, 0) (0, 0) +
       A.mat 0 1 * B.mat 0 1 * (MState.pure singletKet).m (1, 1) (0, 0))) +
    (A.mat 0 0 * B.mat 1 0 * (MState.pure singletKet).m (0, 0) (0, 1) +
      A.mat 0 0 * B.mat 1 1 * (MState.pure singletKet).m (0, 1) (0, 1) +
      (A.mat 0 1 * B.mat 1 0 * (MState.pure singletKet).m (1, 0) (0, 1) +
       A.mat 0 1 * B.mat 1 1 * (MState.pure singletKet).m (1, 1) (0, 1))) +
    ((A.mat 1 0 * B.mat 0 0 * (MState.pure singletKet).m (0, 0) (1, 0) +
      A.mat 1 0 * B.mat 0 1 * (MState.pure singletKet).m (0, 1) (1, 0) +
      (A.mat 1 1 * B.mat 0 0 * (MState.pure singletKet).m (1, 0) (1, 0) +
       A.mat 1 1 * B.mat 0 1 * (MState.pure singletKet).m (1, 1) (1, 0))) +
     (A.mat 1 0 * B.mat 1 0 * (MState.pure singletKet).m (0, 0) (1, 1) +
      A.mat 1 0 * B.mat 1 1 * (MState.pure singletKet).m (0, 1) (1, 1) +
      (A.mat 1 1 * B.mat 1 0 * (MState.pure singletKet).m (1, 0) (1, 1) +
       A.mat 1 1 * B.mat 1 1 * (MState.pure singletKet).m (1, 1) (1, 1)))) = _
  simp only [hpure, hket00, hket11, hket01, hket10, star_zero, mul_zero, zero_mul, add_zero,
    zero_add, star_neg, star_div₀, star_one, Complex.star_def, Complex.conj_ofReal]
  field_simp [hsqrt]
  ring_nf
  rw [hsq]

/-- Exact joint probability `p(x, x') = (1 - η x x') / 4` when Alice measures sharp `X`
and Bob measures unsharp `X'` on the singlet state (Eq. (9) of arXiv:1410.1148v2). -/
theorem singlet_joint_prob_X {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (x x' : Fin 2) :
    bipartiteJointProb singletState sharpX (unsharpX η h0 h1) x x' =
      (1 - η * pmSign x * pmSign x') / 4 := by
  unfold bipartiteJointProb
  rw [singlet_expectation]
  have hA := pauliXZ_entry (1 / 2) (1 * pmSign x / 2) 0
  have hB := pauliXZ_entry (1 / 2) (η * pmSign x' / 2) 0
  have hAeq : sharpX.mats x = (1 / 2 : ℝ) • 1 + (1 * pmSign x / 2) • pauliX + (0 : ℝ) • pauliZ := by
    change (1 / 2 : ℝ) • 1 + (1 * pmSign x / 2) • pauliX = _; module
  have hBeq : (unsharpX η h0 h1).mats x' =
      (1 / 2 : ℝ) • 1 + (η * pmSign x' / 2) • pauliX + (0 : ℝ) • pauliZ := by
    change (1 / 2 : ℝ) • 1 + (η * pmSign x' / 2) • pauliX = _; module
  rw [hAeq, hBeq, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
  simp only [add_zero, sub_zero]
  norm_cast
  ring

/-- Exact joint probability `p(z, z') = (1 - η z z') / 4` when Alice measures sharp `Z`
and Bob measures unsharp `Z'` on the singlet state (Eq. (9) of arXiv:1410.1148v2). -/
theorem singlet_joint_prob_Z {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) (z z' : Fin 2) :
    bipartiteJointProb singletState sharpZ (unsharpZ η h0 h1) z z' =
      (1 - η * pmSign z * pmSign z') / 4 := by
  unfold bipartiteJointProb
  rw [singlet_expectation]
  have hA := pauliXZ_entry (1 / 2) 0 (1 * pmSign z / 2)
  have hB := pauliXZ_entry (1 / 2) 0 (η * pmSign z' / 2)
  have hAeq : sharpZ.mats z = (1 / 2 : ℝ) • 1 + (0 : ℝ) • pauliX + (1 * pmSign z / 2) • pauliZ := by
    change (1 / 2 : ℝ) • 1 + (1 * pmSign z / 2) • pauliZ = _; module
  have hBeq : (unsharpZ η h0 h1).mats z' =
      (1 / 2 : ℝ) • 1 + (0 : ℝ) • pauliX + (η * pmSign z' / 2) • pauliZ := by
    change (1 / 2 : ℝ) • 1 + (η * pmSign z' / 2) • pauliZ = _; module
  rw [hAeq, hBeq, hA.1, hA.2.1, hA.2.2.1, hA.2.2.2, hB.1, hB.2.1, hB.2.2.1, hB.2.2.2]
  simp only [Complex.ofReal_zero, mul_zero, sub_zero]
  norm_cast
  ring

/-- Conditional entropy `H₂(X | X') = h₂((1 + η) / 2)` for any joint binary distribution
of the singlet form `p(a, b) = (1 - η pmSign a pmSign b) / 4`. -/
private theorem condEntropyBit_singlet_law (η : ℝ) (p : Fin 2 → Fin 2 → ℝ)
    (hp : ∀ a b, p a b = (1 - η * pmSign a * pmSign b) / 4) :
    condEntropyBit p = binaryEntropyBit ((1 + η) / 2) := by
  have hm0 : marginalRight p 0 = 1 / 2 := by
    simp [marginalRight, Fin.sum_univ_two, hp, pmSign_zero, pmSign_one]
    ring
  have hm1 : marginalRight p 1 = 1 / 2 := by
    simp [marginalRight, Fin.sum_univ_two, hp, pmSign_zero, pmSign_one]
    ring
  unfold condEntropyBit condEntropyNat shannonEntropyNat binaryEntropyBit binaryEntropyNat
  simp only [Fin.sum_univ_two, hm0, hm1, hp, pmSign_zero, pmSign_one]
  have h1 : (1 - η * 1 * 1) / 4 / (1 / 2 : ℝ) = 1 - (1 + η) / 2 := by ring
  have h2 : (1 - η * -1 * 1) / 4 / (1 / 2 : ℝ) = (1 + η) / 2 := by ring
  have h3 : (1 - η * 1 * -1) / 4 / (1 / 2 : ℝ) = (1 + η) / 2 := by ring
  have h4 : (1 - η * -1 * -1) / 4 / (1 / 2 : ℝ) = 1 - (1 + η) / 2 := by ring
  rw [h1, h2, h3, h4]
  ring

/-- Exact conditional entropy sum `H₂(X | X') + H₂(Z | Z') = 2 h₂((1 + η) / 2)` for the
two-qubit singlet state under sharp Alice and unsharp Bob Pauli measurements (Eq. (10) of
arXiv:1410.1148v2). -/
theorem singlet_cond_entropy_sum_eq {η : ℝ} (h0 : 0 ≤ η) (h1 : η ≤ 1) :
    condEntropyBit (bipartiteJointProb singletState sharpX (unsharpX η h0 h1)) +
    condEntropyBit (bipartiteJointProb singletState sharpZ (unsharpZ η h0 h1)) =
      2 * binaryEntropyBit ((1 + η) / 2) := by
  rw [condEntropyBit_singlet_law η _ (singlet_joint_prob_X h0 h1),
      condEntropyBit_singlet_law η _ (singlet_joint_prob_Z h0 h1)]
  ring

/-- General two-party qubit entropic steering inequality: for any bipartite state `ρ` on
`Fin 2 × dB` and any jointly measurable Bob POVMs `B₁, B₂`, Alice's sharp Pauli `X, Z`
outcomes satisfy `1 ≤ H₂(X | B₁) + H₂(Z | B₂)` (Eq. (11) general form). -/
theorem qubit_entropic_steering_of_jointly_measurable {dB Y₁ Y₂ : Type}
    [Fintype dB] [Fintype Y₁] [Fintype Y₂] [DecidableEq dB]
    (ρ : MState (Fin 2 × dB))
    (B₁ : POVM Y₁ dB) (B₂ : POVM Y₂ dB)
    (hjm : JointlyMeasurablePair B₁ B₂) :
    1 ≤ condEntropyBit (bipartiteJointProb ρ sharpX B₁) +
        condEntropyBit (bipartiteJointProb ρ sharpZ B₂) :=
  entropic_steering_of_jointly_measurable ρ sharpX sharpZ B₁ B₂ qubit_sharp_xz_eur hjm

/-- Entropic steering inequality for the two-qubit singlet state throughout the entire
joint measurability range `0 ≤ η ≤ 1 / √2` (Eq. (11) of arXiv:1410.1148v2). -/
theorem singlet_entropic_steering_in_jm_range {η : ℝ} (h0 : 0 ≤ η) (hjm : η ≤ 1 / Real.sqrt 2) :
    have h1 : η ≤ 1 := le_trans hjm (by
      rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
      exact Real.one_le_sqrt.mpr (by norm_num))
    1 ≤ condEntropyBit (bipartiteJointProb singletState sharpX (unsharpX η h0 h1)) +
        condEntropyBit (bipartiteJointProb singletState sharpZ (unsharpZ η h0 h1)) := by
  have h1 : η ≤ 1 := le_trans hjm (by
    rw [div_le_one (Real.sqrt_pos.mpr (by norm_num))]
    exact Real.one_le_sqrt.mpr (by norm_num))
  exact qubit_entropic_steering_of_jointly_measurable singletState
    (unsharpX η h0 h1) (unsharpZ η h0 h1)
    ((qubit_unsharp_xz_jointly_measurable_iff h0 h1).mpr hjm)

end QatlibQuantumInformation.Papers.JointMeasEUR15
