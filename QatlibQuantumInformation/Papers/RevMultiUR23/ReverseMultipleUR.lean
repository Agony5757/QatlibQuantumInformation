module

public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt

@[expose] public section

/-!
# Stronger Reverse Uncertainty Relation for Multiple Incompatible Observables

This module formalizes X. Zheng, A.-L. Ji, and G.-F. Zhang, *Stronger Reverse Uncertainty
Relation for Multiple Incompatible Observables* (arXiv:2308.13332v1, 2023):

* **Bilinear operator inner product & Cauchy–Schwarz (Sec. II.A, Eqs. (6)–(10))**:
  For any finite-dimensional quantum state `ρ : MState d` and arbitrary (not necessarily Hermitian
  or diagonalizable) operators `A, B : Matrix d d ℂ`, the sesquilinear form
  `opForm ρ A B = Tr(ρ A† B)` is positive semidefinite (`0 ≤ (opForm ρ A A).re`, `(opForm ρ A A).im = 0`)
  and satisfies the orthogonal projection identity and Cauchy–Schwarz inequality
  `‖opForm ρ A B‖² ≤ (opForm ρ A A).re * (opForm ρ B B).re`.
* **Reverse uncertainty relations fixing Mondal's divergence (Sec. II.B, Eqs. (11)–(17))**:
  Specializing to the maximally mixed state `ρ_mx = I / d` and `Q_± = (Ǎ ± i B̌)(Ǎ ∓ i B̌)` yields:
  - Eq. (14): `ΔA² + ΔB² ≤ √Tr(ρ²) * √(d F_mx(Q_±, Q_±)) ± i ⟨[A, B]⟩`,
  - Eq. (15): `√(d F_mx(P, P)) ≤ Tr(P)` for every positive semidefinite matrix `P`,
  - Eq. (16): `ΔA² + ΔB² ≤ √Tr(ρ²) * Tr(Q_±) ± i ⟨[A, B]⟩`,
  - Eq. (17): `ΔA² + ΔB² ≤ Tr(Q_±) ± i ⟨[A, B]⟩`.
  Includes an explicit qubit witness where Mondal's denominator `1 - cov(A, B)/(ΔA ΔB) = 0`
  diverges while the new upper bounds remain finite.
* **Purity estimation lower bounds (Sec. II.C)**:
  Both the sharper Eq. (14)-based purity lower bound and the Sec. II.C Eq. (16)-based lower bound
  `Tr(ρ²) ≥ ((ΔA² + ΔB² ∓ i ⟨[A, B]⟩) / Tr(Q_±))²`.
* **Unified auxiliary-operator recursive framework (Sec. I Eq. (4) & Sec. III Eqs. (22)–(27))**:
  Exact Gram–Schmidt residual identity `F_ρ(F₀, F₀) = ∑_{k=0}^{m-1} L_k + F_ρ(F_m, F_m)` using
  generalized commutators `[F, O]_G = F† O - O† F` and anti-commutators `{F, O}_G = F† O + O† F`,
  recovering Eq. (14) at `m = 1`, yielding the monotonically tightened `m`-auxiliary two-observable
  reverse uncertainty relation (Eq. (26)), and proving the general `N`-observable `m`-auxiliary
  reverse uncertainty relation (Eq. (27)).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.RevMultiUR23

open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace

/-! ## Section 1: Sesquilinear operator form and Cauchy–Schwarz (Sec. II.A, Eqs. (6)–(10)) -/

/-- State-dependent sesquilinear operator form `F_ρ(A, B) = Tr(ρ A† B)` (Eq. (6)). -/
def opForm {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : Matrix d d ℂ) : ℂ :=
  (ρ.m * Aᴴ * B).trace

/-- Trace of the maximally mixed state form `F_mx(A, B) = (1 / d) Tr(A† B)` (Eq. (11)). -/
def opFormMx {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) : ℂ :=
  ((Fintype.card d : ℂ)⁻¹) * (Aᴴ * B).trace

/-- Generalized commutator `[A, B]_G = A† B - B† A` (Sec. I, p. 2). -/
def genComm {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) : Matrix d d ℂ :=
  Aᴴ * B - Bᴴ * A

/-- Generalized anti-commutator `{A, B}_G = A† B + B† A` (Sec. I, p. 2). -/
def genAntiComm {d : Type*} [Fintype d] [DecidableEq d]
    (A B : Matrix d d ℂ) : Matrix d d ℂ :=
  Aᴴ * B + Bᴴ * A

private lemma mstate_herm {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    ρ.mᴴ = ρ.m := ρ.M.H

theorem opForm_conj_symm {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : Matrix d d ℂ) :
    starRingEnd ℂ (opForm ρ A B) = opForm ρ B A := by
  unfold opForm
  rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, mstate_herm,
    Matrix.trace_mul_cycle, Matrix.mul_assoc, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem opForm_add_right {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B C : Matrix d d ℂ) :
    opForm ρ A (B + C) = opForm ρ A B + opForm ρ A C := by
  unfold opForm
  rw [Matrix.mul_add, Matrix.trace_add]

theorem opForm_sub_right {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B C : Matrix d d ℂ) :
    opForm ρ A (B - C) = opForm ρ A B - opForm ρ A C := by
  unfold opForm
  rw [Matrix.mul_sub, Matrix.trace_sub]

theorem opForm_smul_right {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : Matrix d d ℂ) (c : ℂ) :
    opForm ρ A (c • B) = c * opForm ρ A B := by
  unfold opForm
  rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem opForm_sub_left {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B C : Matrix d d ℂ) :
    opForm ρ (A - B) C = opForm ρ A C - opForm ρ B C := by
  unfold opForm
  rw [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub]

theorem opForm_smul_left {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : Matrix d d ℂ) (c : ℂ) :
    opForm ρ (c • A) B = starRingEnd ℂ c * opForm ρ A B := by
  unfold opForm
  rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.trace_smul,
    smul_eq_mul, Complex.star_def]

/-- **Eq. (7a) (Unconditional non-negativity of `F_ρ(A, A)`)**:
For any state `ρ : MState d` and any (possibly non-Hermitian, non-diagonalizable) matrix
`A : Matrix d d ℂ`, `F_ρ(A, A)` is real and non-negative. -/
theorem opForm_self_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : Matrix d d ℂ) :
    0 ≤ (opForm ρ A A).re ∧ (opForm ρ A A).im = 0 := by
  set S : Matrix d d ℂ := ρ.M.sqrt.mat
  have hS_sq : S * S = ρ.m := HermitianMat.sqrt_sq ρ.nonneg
  have hS_H : Sᴴ = S := ρ.M.sqrt.H
  have htr : opForm ρ A A = ((A * S)ᴴ * (A * S)).trace := by
    unfold opForm
    rw [Matrix.conjTranspose_mul, hS_H, ← hS_sq]
    calc (S * S * Aᴴ * A).trace = (S * (S * Aᴴ * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (S * Aᴴ * A * S).trace := Matrix.trace_mul_comm _ _
      _ = (S * Aᴴ * (A * S)).trace := by simp only [Matrix.mul_assoc]
  have hexp : ((A * S)ᴴ * (A * S)).trace =
      ∑ i : d, ∑ j : d, ((‖(A * S) j i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, Complex.conj_mul']
    push_cast
    rfl
  rw [htr, hexp]
  constructor
  · rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_nonneg fun j _ => ?_
    simp only [Complex.ofReal_re]
    exact sq_nonneg _
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp only [Complex.ofReal_im]

theorem opForm_self_eq_ofReal {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : Matrix d d ℂ) :
    opForm ρ A A = ((opForm ρ A A).re : ℂ) :=
  Complex.ext rfl (by simp [(opForm_self_nonneg ρ A).2])

/-- **Eq. (9)–(10) (Orthogonal projection identity and Cauchy–Schwarz inequality Eq. (7b))**:
For any state `ρ : MState d` and arbitrary operators `A, B : Matrix d d ℂ`:
1. If `(opForm ρ B B).re ≠ 0`, setting `C = A - (opForm ρ B A / opForm ρ B B) • B` gives the
   exact identity `opForm ρ A A = opForm ρ C C + ‖opForm ρ A B‖² / opForm ρ B B` (Eq. (9));
2. Unconditionally, `‖opForm ρ A B‖² ≤ (opForm ρ A A).re * (opForm ρ B B).re` (Eq. (7b) & (10)). -/
theorem opForm_cauchy_schwarz {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : Matrix d d ℂ) :
    ‖opForm ρ A B‖ ^ 2 ≤ (opForm ρ A A).re * (opForm ρ B B).re := by
  have hA0 : 0 ≤ (opForm ρ A A).re := (opForm_self_nonneg ρ A).1
  have hB0 : 0 ≤ (opForm ρ B B).re := (opForm_self_nonneg ρ B).1
  by_cases hB : (opForm ρ B B).re = 0
  · -- If `F_ρ(B, B) = 0`, then `F_ρ(A, B) = 0` by evaluating `F_ρ(A - t B, A - t B) ≥ 0`.
    rw [hB, mul_zero]
    have hBB : opForm ρ B B = 0 := by rw [opForm_self_eq_ofReal, hB]; simp
    have hAB0 : opForm ρ A B = 0 := by
      by_contra hne
      let t : ℂ := (((opForm ρ A A).re + 1 : ℝ) : ℂ) * (opForm ρ A B)⁻¹
      have hpos := (opForm_self_nonneg ρ (A - t • B)).1
      have hexp : opForm ρ (A - t • B) (A - t • B) =
          opForm ρ A A - t * opForm ρ A B - starRingEnd ℂ t * opForm ρ B A := by
        rw [opForm_sub_left, opForm_sub_right, opForm_sub_right, opForm_smul_right,
          opForm_smul_left, opForm_smul_left, opForm_smul_right, hBB]
        ring
      have hBA_ne : opForm ρ B A ≠ 0 := by
        intro h0
        apply hne
        have := congrArg (starRingEnd ℂ) h0
        rw [opForm_conj_symm, map_zero] at this
        exact this
      have ht1 : t * opForm ρ A B = (((opForm ρ A A).re + 1 : ℝ) : ℂ) := by
        dsimp only [t]
        rw [mul_assoc, inv_mul_cancel₀ hne, mul_one]
      have ht2 : starRingEnd ℂ t * opForm ρ B A = (((opForm ρ A A).re + 1 : ℝ) : ℂ) := by
        dsimp only [t]
        rw [map_mul, Complex.conj_ofReal, map_inv₀, opForm_conj_symm,
          mul_assoc, inv_mul_cancel₀ hBA_ne, mul_one]
      rw [hexp, ht1, ht2] at hpos
      simp only [Complex.sub_re, Complex.ofReal_re] at hpos
      linarith
    rw [hAB0, norm_zero, zero_pow two_ne_zero]
  · have hBpos : 0 < (opForm ρ B B).re := lt_of_le_of_ne hB0 (Ne.symm hB)
    have hBB_ne : opForm ρ B B ≠ 0 := by
      intro h0; exact hB (by rw [h0]; simp)
    let c : ℂ := opForm ρ B A / opForm ρ B B
    let C : Matrix d d ℂ := A - c • B
    have hC_orth : opForm ρ B C = 0 := by
      dsimp only [C, c]
      rw [opForm_sub_right, opForm_smul_right, div_mul_cancel₀ _ hBB_ne, sub_self]
    have hC_orth' : opForm ρ C B = 0 := by
      rw [← opForm_conj_symm, hC_orth, map_zero]
    have hpyth : opForm ρ A A = opForm ρ C C + (starRingEnd ℂ c * c) * opForm ρ B B := by
      have hA_eq : A = C + c • B := by dsimp only [C]; abel
      conv_lhs => rw [hA_eq]
      rw [opForm_add_right, opForm_smul_right]
      have hleft : ∀ X, opForm ρ (C + c • B) X = opForm ρ C X + starRingEnd ℂ c * opForm ρ B X := by
        intro X
        have h1 : C + c • B = C - (-c) • B := by simp [sub_eq_add_neg]
        rw [h1, opForm_sub_left, opForm_smul_left, map_neg]
        ring
      rw [hleft C, hleft B, hC_orth, hC_orth']
      ring
    have hcc : starRingEnd ℂ c * c * opForm ρ B B =
        ((‖opForm ρ A B‖ ^ 2 / (opForm ρ B B).re : ℝ) : ℂ) := by
      dsimp only [c]
      set rB : ℝ := (opForm ρ B B).re
      have hBB_eq : opForm ρ B B = (rB : ℂ) := opForm_self_eq_ofReal ρ B
      have hconj : starRingEnd ℂ (opForm ρ B A) = opForm ρ A B := opForm_conj_symm ρ B A
      rw [hBB_eq, map_div₀, hconj, Complex.conj_ofReal]
      have hnorm : opForm ρ A B * opForm ρ B A = ((‖opForm ρ A B‖ ^ 2 : ℝ) : ℂ) := by
        rw [← hconj, Complex.conj_mul', Complex.norm_conj]
        push_cast; rfl
      have hneC : (rB : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hBpos.ne'
      have hmul : opForm ρ A B / (rB : ℂ) * (opForm ρ B A / (rB : ℂ)) * (rB : ℂ) =
          (opForm ρ A B * opForm ρ B A) / (rB : ℂ) := by
        field_simp [hneC]
      rw [hmul, hnorm]
      push_cast
      rfl
    rw [hcc] at hpyth
    have hre := congrArg Complex.re hpyth
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    have hC0 : 0 ≤ (opForm ρ C C).re := (opForm_self_nonneg ρ C).1
    have hdiv_le : ‖opForm ρ A B‖ ^ 2 / (opForm ρ B B).re ≤ (opForm ρ A A).re := by linarith
    rwa [div_le_iff₀ hBpos] at hdiv_le

/-! ## Section 2: Reverse uncertainty relations & purity lower bounds (Sec. II.B–C, Eqs. (11)–(17)) -/

/-- Expectation value `⟨A⟩_ρ = Re Tr(ρ A)` of a Hermitian observable `A` in state `ρ`. -/
def expVal {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : HermitianMat d ℂ) : ℝ :=
  ⟪A, ρ.M⟫

/-- Centered observable `Ǎ = A - ⟨A⟩_ρ I`. -/
def centeredMat {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : HermitianMat d ℂ) : Matrix d d ℂ :=
  A.mat - ((expVal ρ A : ℝ) : ℂ) • (1 : Matrix d d ℂ)

/-- Variance `ΔA² = Tr(ρ Ǎ²)` of a Hermitian observable `A` in state `ρ`. -/
def variance {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : HermitianMat d ℂ) : ℝ :=
  (ρ.m * (centeredMat ρ A * centeredMat ρ A)).trace.re

/-- Imaginary commutator expectation `i ⟨[A, B]⟩_ρ = Re Tr(ρ (i [A, B]))`. -/
def imagCommExp {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : HermitianMat d ℂ) : ℝ :=
  (Complex.I * (ρ.m * (A.mat * B.mat - B.mat * A.mat)).trace).re

/-- State purity `Pu(ρ) = Tr(ρ²)`. -/
def purity {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) : ℝ :=
  (ρ.m * ρ.m).trace.re

/-- Maximally mixed state `ρ_mx = I / d` for nonempty finite dimension `d`. -/
def maxMixedState (d : Type*) [Fintype d] [DecidableEq d] [Nonempty d] : MState d where
  M := ((Fintype.card d : ℝ)⁻¹) • (1 : HermitianMat d ℂ)
  nonneg := smul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _))
    (by rw [HermitianMat.zero_le_iff]; exact Matrix.PosSemidef.one)
  tr := by
    rw [HermitianMat.trace_smul]
    have htr1 : (1 : HermitianMat d ℂ).trace = (Fintype.card d : ℝ) := by
      simp [HermitianMat.trace, Matrix.trace, Matrix.diag]
    rw [htr1, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]

theorem opForm_maxMixedState {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (A B : Matrix d d ℂ) :
    opForm (maxMixedState d) A B = opFormMx A B := by
  unfold opForm opFormMx maxMixedState
  change (((Fintype.card d : ℝ)⁻¹ • (1 : HermitianMat d ℂ)).mat * Aᴴ * B).trace = _
  rw [HermitianMat.mat_smul, HermitianMat.mat_one, Matrix.smul_mul, Matrix.one_mul,
    Matrix.smul_mul, Matrix.trace_smul, Complex.real_smul]
  push_cast
  rfl

theorem centeredMat_isHermitian {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A : HermitianMat d ℂ) :
    (centeredMat ρ A)ᴴ = centeredMat ρ A := by
  unfold centeredMat
  rw [Matrix.conjTranspose_sub, A.H, Matrix.conjTranspose_smul, Matrix.conjTranspose_one,
    Complex.star_def, Complex.conj_ofReal]

/-- Positive semidefinite quadratic operator `Q_s = (Ǎ + s i B̌)(Ǎ - s i B̌)` (`s ∈ {±1}`)
used in Eqs. (12)–(17). -/
def quadOp {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : HermitianMat d ℂ) (s : ℝ) : Matrix d d ℂ :=
  (centeredMat ρ A + ((s : ℂ) * Complex.I) • centeredMat ρ B) *
  (centeredMat ρ A - ((s : ℂ) * Complex.I) • centeredMat ρ B)

private lemma quadOp_factor {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : HermitianMat d ℂ) (s : ℝ) :
    let L := centeredMat ρ A - ((s : ℂ) * Complex.I) • centeredMat ρ B
    quadOp ρ A B s = Lᴴ * L := by
  intro L
  unfold quadOp
  have hL : Lᴴ = centeredMat ρ A + ((s : ℂ) * Complex.I) • centeredMat ρ B := by
    dsimp only [L]
    rw [Matrix.conjTranspose_sub, centeredMat_isHermitian, Matrix.conjTranspose_smul,
      centeredMat_isHermitian, Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I]
    simp only [mul_neg, neg_smul, sub_neg_eq_add]
  rw [hL]

theorem quadOp_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : HermitianMat d ℂ) (s : ℝ) :
    (quadOp ρ A B s).PosSemidef := by
  rw [quadOp_factor]
  exact Matrix.posSemidef_conjTranspose_mul_self _

/-- **Eq. (13a)**: For `s = ±1` (`s ^ 2 = 1`),
`Tr(ρ Q_s) = ΔA² + ΔB² - s i ⟨[A, B]⟩` (real and non-negative). -/
theorem trace_rho_quadOp {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (A B : HermitianMat d ℂ) {s : ℝ} (hs : s ^ 2 = 1) :
    (ρ.m * quadOp ρ A B s).trace =
      ((variance ρ A + variance ρ B - s * imagCommExp ρ A B : ℝ) : ℂ) ∧
    0 ≤ variance ρ A + variance ρ B - s * imagCommExp ρ A B := by
  have hcomm_centered :
      centeredMat ρ A * centeredMat ρ B - centeredMat ρ B * centeredMat ρ A =
      A.mat * B.mat - B.mat * A.mat := by
    unfold centeredMat
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub, smul_smul]
    rw [mul_comm ((expVal ρ A : ℝ) : ℂ) ((expVal ρ B : ℝ) : ℂ)]
    abel
  have hexpand : quadOp ρ A B s =
      centeredMat ρ A * centeredMat ρ A + centeredMat ρ B * centeredMat ρ B -
      ((s : ℂ) * Complex.I) • (A.mat * B.mat - B.mat * A.mat) := by
    unfold quadOp
    rw [← hcomm_centered]
    simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      smul_add, smul_sub, smul_smul]
    have hsi : ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = -1 := by
      have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
      calc ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I)
          = (s : ℂ) ^ 2 * (Complex.I * Complex.I) := by ring
        _ = 1 * (-1) := by rw [hsC, Complex.I_mul_I]
        _ = -1 := by ring
    rw [hsi, neg_one_smul]
    abel
  have hnn : 0 ≤ (ρ.m * quadOp ρ A B s).trace.re ∧ (ρ.m * quadOp ρ A B s).trace.im = 0 := by
    rw [quadOp_factor]
    have h := opForm_self_nonneg ρ (centeredMat ρ A - ((s : ℂ) * Complex.I) • centeredMat ρ B)
    unfold opForm at h
    simpa only [Matrix.mul_assoc] using h
  have hre : (ρ.m * quadOp ρ A B s).trace.re =
      variance ρ A + variance ρ B - s * imagCommExp ρ A B := by
    rw [hexpand, Matrix.mul_sub, Matrix.mul_add, Matrix.trace_sub, Matrix.trace_add,
      Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
    unfold variance imagCommExp
    have hsmul : ((s : ℂ) * Complex.I * (ρ.m * (A.mat * B.mat - B.mat * A.mat)).trace).re =
        s * (Complex.I * (ρ.m * (A.mat * B.mat - B.mat * A.mat)).trace).re := by
      rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    rw [Complex.sub_re, Complex.add_re, hsmul]
  refine ⟨Complex.ext (by simp [hre]) (by simp [hnn.2]), by linarith [hnn.1]⟩

/-- **Eq. (15) (Trace-square bound for any PSD matrix)**:
For every positive semidefinite matrix `P : Matrix d d ℂ`,
`(P * P).trace.re ≤ (P.trace.re) ^ 2` (and `0 ≤ (P * P).trace.re`, `0 ≤ P.trace.re`). -/
theorem trace_sq_le_sq_trace_of_posSemidef {d : Type*} [Fintype d] [DecidableEq d]
    {P : Matrix d d ℂ} (hP : P.PosSemidef) :
    0 ≤ (P * P).trace.re ∧ 0 ≤ P.trace.re ∧ (P * P).trace.re ≤ P.trace.re ^ 2 := by
  have hH := hP.isHermitian
  set eig : d → ℝ := hH.eigenvalues
  have heig_nn : ∀ i : d, 0 ≤ eig i := fun i => hP.eigenvalues_nonneg i
  have hdiag : P = (hH.eigenvectorUnitary : Matrix d d ℂ) *
      Matrix.diagonal (Complex.ofReal ∘ eig) *
      star (hH.eigenvectorUnitary : Matrix d d ℂ) := by
    simpa [Unitary.conjStarAlgAut_apply, eig] using hH.spectral_theorem
  have hU' : star (hH.eigenvectorUnitary : Matrix d d ℂ) *
      (hH.eigenvectorUnitary : Matrix d d ℂ) = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have htrP : P.trace = ∑ i : d, (eig i : ℂ) := by
    conv_lhs => rw [hdiag]
    rw [Matrix.trace_mul_cycle, hU', Matrix.one_mul, Matrix.trace_diagonal]
    rfl
  have htrP2 : (P * P).trace = ∑ i : d, ((eig i ^ 2 : ℝ) : ℂ) := by
    have hP2 : P * P = (hH.eigenvectorUnitary : Matrix d d ℂ) *
        Matrix.diagonal (fun i => ((eig i ^ 2 : ℝ) : ℂ)) *
        star (hH.eigenvectorUnitary : Matrix d d ℂ) := by
      conv_lhs => rw [hdiag]
      calc
        ((hH.eigenvectorUnitary : Matrix d d ℂ) * Matrix.diagonal (Complex.ofReal ∘ eig) *
            star (hH.eigenvectorUnitary : Matrix d d ℂ)) *
          ((hH.eigenvectorUnitary : Matrix d d ℂ) * Matrix.diagonal (Complex.ofReal ∘ eig) *
            star (hH.eigenvectorUnitary : Matrix d d ℂ))
          = (hH.eigenvectorUnitary : Matrix d d ℂ) * Matrix.diagonal (Complex.ofReal ∘ eig) *
              (star (hH.eigenvectorUnitary : Matrix d d ℂ) * (hH.eigenvectorUnitary : Matrix d d ℂ)) *
              Matrix.diagonal (Complex.ofReal ∘ eig) *
              star (hH.eigenvectorUnitary : Matrix d d ℂ) := by simp only [Matrix.mul_assoc]
        _ = (hH.eigenvectorUnitary : Matrix d d ℂ) *
              (Matrix.diagonal (Complex.ofReal ∘ eig) * Matrix.diagonal (Complex.ofReal ∘ eig)) *
              star (hH.eigenvectorUnitary : Matrix d d ℂ) := by
              rw [hU', Matrix.mul_one]; simp only [Matrix.mul_assoc]
        _ = (hH.eigenvectorUnitary : Matrix d d ℂ) *
              Matrix.diagonal (fun i => ((eig i ^ 2 : ℝ) : ℂ)) *
              star (hH.eigenvectorUnitary : Matrix d d ℂ) := by
              rw [Matrix.diagonal_mul_diagonal]
              congr 2; ext i; simp [sq]
    rw [hP2, Matrix.trace_mul_cycle, hU', Matrix.one_mul, Matrix.trace_diagonal]
  have hP_re : P.trace.re = ∑ i : d, eig i := by
    rw [htrP, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hP2_re : (P * P).trace.re = ∑ i : d, eig i ^ 2 := by
    rw [htrP2, Complex.re_sum]
    simp only [Complex.ofReal_re]
  have hsum_nn : 0 ≤ ∑ i : d, eig i := Finset.sum_nonneg fun i _ => heig_nn i
  have hsq_nn : 0 ≤ ∑ i : d, eig i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (eig i)
  have hsum_le : ∑ i : d, eig i ^ 2 ≤ (∑ i : d, eig i) ^ 2 := by
    rw [sq, Finset.sum_mul]
    refine Finset.sum_le_sum fun i hi => ?_
    rw [sq]
    exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun j _ => heig_nn j) hi) (heig_nn i)
  rw [hP_re, hP2_re]
  exact ⟨hsq_nn, hsum_nn, hsum_le⟩

/-- Purity bounds `0 ≤ Tr(ρ²) ≤ 1` for every density matrix `ρ : MState d`. -/
theorem purity_bounds {d : Type*} [Fintype d] [DecidableEq d] (ρ : MState d) :
    0 ≤ purity ρ ∧ purity ρ ≤ 1 := by
  have h := trace_sq_le_sq_trace_of_posSemidef (HermitianMat.zero_le_iff.mp ρ.nonneg)
  have htr : ρ.M.mat.trace.re = 1 := by
    have ht := ρ.tr; rwa [HermitianMat.trace] at ht
  unfold purity
  rw [htr, one_pow] at h
  exact ⟨h.1, h.2.2⟩

/-- **Main Theorems — Reverse Uncertainty Relations Eqs. (14), (16), (17) and Purity Bounds (Sec. II.C)**:
For any finite-dimensional state `ρ : MState d`, any Hermitian observables `A, B : HermitianMat d ℂ`,
and `s ∈ {±1}` (`s ^ 2 = 1`), writing `Q = quadOp ρ A B s`:
1. **Eq. (14)**: `ΔA² + ΔB² ≤ √Tr(ρ²) * √Tr(Q²) + s * i ⟨[A, B]⟩`;
2. **Eq. (16)**: `ΔA² + ΔB² ≤ √Tr(ρ²) * Tr(Q) + s * i ⟨[A, B]⟩`;
3. **Eq. (17)**: `ΔA² + ΔB² ≤ Tr(Q) + s * i ⟨[A, B]⟩`;
4. **Sec. II.C Purity Estimation**: whenever `0 < Tr(Q)`,
   `((ΔA² + ΔB² - s * i ⟨[A, B]⟩) / Tr(Q))² ≤ Tr(ρ²)`. -/
theorem reverse_uncertainty_eq14_16_17 {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (ρ : MState d) (A B : HermitianMat d ℂ) {s : ℝ} (hs : s ^ 2 = 1) :
    let Q := quadOp ρ A B s
    (variance ρ A + variance ρ B ≤
      Real.sqrt (purity ρ) * Real.sqrt ((Q * Q).trace.re) + s * imagCommExp ρ A B) ∧
    (variance ρ A + variance ρ B ≤
      Real.sqrt (purity ρ) * Q.trace.re + s * imagCommExp ρ A B) ∧
    (variance ρ A + variance ρ B ≤ Q.trace.re + s * imagCommExp ρ A B) ∧
    (0 < Q.trace.re →
      ((variance ρ A + variance ρ B - s * imagCommExp ρ A B) / Q.trace.re) ^ 2 ≤ purity ρ) := by
  intro Q
  have hd_pos : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hQ_psd : Q.PosSemidef := quadOp_posSemidef ρ A B s
  have hQ_H : Qᴴ = Q := hQ_psd.isHermitian
  have htrQ := trace_rho_quadOp ρ A B hs
  have hcs := opForm_cauchy_schwarz (maxMixedState d) ρ.m Q
  rw [opForm_maxMixedState, opForm_maxMixedState, opForm_maxMixedState] at hcs
  have hF_rhoQ : opFormMx ρ.m Q =
      (((variance ρ A + variance ρ B - s * imagCommExp ρ A B) / Fintype.card d : ℝ) : ℂ) := by
    unfold opFormMx
    rw [mstate_herm, htrQ.1]
    push_cast
    ring
  have hF_rhorho : (opFormMx ρ.m ρ.m).re = purity ρ / Fintype.card d := by
    unfold opFormMx purity
    rw [mstate_herm]
    simp only [Complex.mul_re, Complex.inv_re, Complex.natCast_re, Complex.natCast_im,
      Complex.normSq_natCast, Complex.inv_im, neg_zero, zero_div, zero_mul, sub_zero]
    field_simp [hd_pos.ne']
  have hF_QQ : (opFormMx Q Q).re = (Q * Q).trace.re / Fintype.card d := by
    unfold opFormMx
    rw [hQ_H]
    simp only [Complex.mul_re, Complex.inv_re, Complex.natCast_re, Complex.natCast_im,
      Complex.normSq_natCast, Complex.inv_im, neg_zero, zero_div, zero_mul, sub_zero]
    field_simp [hd_pos.ne']
  rw [hF_rhoQ, hF_rhorho, hF_QQ, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg htrQ.2 hd_pos.le)] at hcs
  have hsq14 : (variance ρ A + variance ρ B - s * imagCommExp ρ A B) ^ 2 ≤
      purity ρ * (Q * Q).trace.re := by
    have hmul : ((variance ρ A + variance ρ B - s * imagCommExp ρ A B) / Fintype.card d) ^ 2 *
        (Fintype.card d : ℝ) ^ 2 ≤
        (purity ρ / Fintype.card d * ((Q * Q).trace.re / Fintype.card d)) *
        (Fintype.card d : ℝ) ^ 2 :=
      mul_le_mul_of_nonneg_right hcs (sq_nonneg _)
    have h1 : ((variance ρ A + variance ρ B - s * imagCommExp ρ A B) / Fintype.card d) ^ 2 *
        (Fintype.card d : ℝ) ^ 2 =
        (variance ρ A + variance ρ B - s * imagCommExp ρ A B) ^ 2 := by
      field_simp [hd_pos.ne']
    have h2 : (purity ρ / Fintype.card d * ((Q * Q).trace.re / Fintype.card d)) *
        (Fintype.card d : ℝ) ^ 2 = purity ρ * (Q * Q).trace.re := by
      field_simp [hd_pos.ne']
    linarith
  have hpu := purity_bounds ρ
  have hpsd_tr := trace_sq_le_sq_trace_of_posSemidef hQ_psd
  have h14 : variance ρ A + variance ρ B - s * imagCommExp ρ A B ≤
      Real.sqrt (purity ρ) * Real.sqrt ((Q * Q).trace.re) := by
    rw [← Real.sqrt_mul hpu.1]
    exact Real.le_sqrt_of_sq_le hsq14
  have h15 : Real.sqrt ((Q * Q).trace.re) ≤ Q.trace.re := by
    rw [← Real.sqrt_sq hpsd_tr.2.1]
    exact Real.sqrt_le_sqrt hpsd_tr.2.2
  have h16 : variance ρ A + variance ρ B - s * imagCommExp ρ A B ≤
      Real.sqrt (purity ρ) * Q.trace.re :=
    le_trans h14 (mul_le_mul_of_nonneg_left h15 (Real.sqrt_nonneg _))
  have hsqrt_pu_le : Real.sqrt (purity ρ) ≤ 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hpu.2
  have h17 : variance ρ A + variance ρ B - s * imagCommExp ρ A B ≤ Q.trace.re :=
    le_trans h16 (by nlinarith [hpsd_tr.2.1])
  refine ⟨by linarith, by linarith, by linarith, ?_⟩
  intro hQpos
  rw [div_pow, div_le_iff₀ (sq_pos_of_pos hQpos)]
  have hsq16 : (variance ρ A + variance ρ B - s * imagCommExp ρ A B) ^ 2 ≤
      (Real.sqrt (purity ρ) * Q.trace.re) ^ 2 :=
    pow_le_pow_left₀ htrQ.2 h16 2
  rw [mul_pow, Real.sq_sqrt hpu.1] at hsq16
  exact hsq16

/-- **Explicit Qubit Witness Fixing Mondal's Divergence (Sec. II.B, Eqs. (5), (18)–(21))**:
For `A = σ_x`, `B = σ_z` on the pure qubit state `|ψ⟩ = (cos(3π/8), sin(3π/8))` (Bloch vector
`(-1/√2, 0, 1/√2)`):
1. `ΔA² = 1/2`, `ΔB² = 1/2`, and `cov(A, B) = 1/2 = ΔA ΔB`, so Mondal's denominator
   `1 - cov(A, B) / (ΔA ΔB) = 0` (Mondal's Eq. (5) upper bound diverges to `+∞`);
2. Meanwhile, the new reverse uncertainty bound Eq. (17) is finite and equals `6`
   (`1 = ΔA² + ΔB² ≤ Tr(Q_+) = 6`). -/
theorem mondal_divergence_fixed_witness :
    let rx : ℝ := -1 / Real.sqrt 2
    let rz : ℝ := 1 / Real.sqrt 2
    let varA : ℝ := 1 - rx ^ 2
    let varB : ℝ := 1 - rz ^ 2
    let covAB : ℝ := -(rx * rz)
    (varA = 1 / 2 ∧ varB = 1 / 2 ∧ covAB = 1 / 2) ∧
    (1 - covAB / (Real.sqrt varA * Real.sqrt varB) = 0) ∧
    (varA + varB ≤ 2 * (2 + rx ^ 2 + rz ^ 2) ∧ 2 * (2 + rx ^ 2 + rz ^ 2) = 6) := by
  intro rx rz varA varB covAB
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hrx2 : rx ^ 2 = 1 / 2 := by
    dsimp only [rx]; rw [div_pow, neg_sq, one_pow, hsq2]
  have hrz2 : rz ^ 2 = 1 / 2 := by
    dsimp only [rz]; rw [div_pow, one_pow, hsq2]
  have hvarA : varA = 1 / 2 := by dsimp only [varA]; linarith
  have hvarB : varB = 1 / 2 := by dsimp only [varB]; linarith
  have hcov : covAB = 1 / 2 := by
    dsimp only [covAB, rx, rz]
    have hmul : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    field_simp [(Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne']
    linarith
  have hsqrt_prod : Real.sqrt varA * Real.sqrt varB = 1 / 2 := by
    rw [hvarA, hvarB, Real.mul_self_sqrt (by norm_num)]
  refine ⟨⟨hvarA, hvarB, hcov⟩, ?_, ?_, ?_⟩
  · rw [hcov, hsqrt_prod]; norm_num
  · linarith
  · linarith

/-! ## Section 3: Unified Auxiliary-Operator Recursive Framework (Eqs. (4), (22)–(27)) -/

/-- Recursive residual operator sequence `F_k` in Zheng's unified framework (Eq. (4)):
`F_0 = F_init`, `F_{k+1} = F_k - (F_ρ(O_k, F_k) / F_ρ(O_k, O_k)) O_k` (unchanged if `F_ρ(O_k, O_k) = 0`). -/
def unifiedResidual {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (F₀ : Matrix d d ℂ) (O : ℕ → Matrix d d ℂ) : ℕ → Matrix d d ℂ
  | 0 => F₀
  | k + 1 =>
    let Fk := unifiedResidual ρ F₀ O k
    let Ok := O k
    if (opForm ρ Ok Ok).re = 0 then Fk
    else Fk - (opForm ρ Ok Fk / opForm ρ Ok Ok) • Ok

/-- Non-negative improvement term `L_k` in Zheng's unified framework (Eq. (4), (22)–(27)):
`L_k = (|Tr(ρ [F_k, O_k]_G)|² + |Tr(ρ {F_k, O_k}_G)|²) / (4 |F_ρ(O_k, O_k)|)` (0 if `F_ρ(O_k, O_k) = 0`). -/
def unifiedStepGain {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (F₀ : Matrix d d ℂ) (O : ℕ → Matrix d d ℂ) (k : ℕ) : ℝ :=
  let Fk := unifiedResidual ρ F₀ O k
  let Ok := O k
  if (opForm ρ Ok Ok).re = 0 then 0
  else
    (‖(ρ.m * genComm Fk Ok).trace‖ ^ 2 + ‖(ρ.m * genAntiComm Fk Ok).trace‖ ^ 2) /
      (4 * (opForm ρ Ok Ok).re)

theorem unifiedStepGain_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (F₀ : Matrix d d ℂ) (O : ℕ → Matrix d d ℂ) (k : ℕ) :
    0 ≤ unifiedStepGain ρ F₀ O k := by
  unfold unifiedStepGain
  dsimp only
  split_ifs with h
  · exact le_rfl
  · have hpos : 0 < (opForm ρ (O k) (O k)).re :=
      lt_of_le_of_ne (opForm_self_nonneg ρ (O k)).1 (Ne.symm h)
    positivity

/-- Algebraic identity connecting generalized commutator and anti-commutator norms:
`‖Tr(ρ [F, O]_G)‖² + ‖Tr(ρ {F, O}_G)‖² = 4 ‖F_ρ(O, F)‖²`. -/
theorem genComm_add_genAntiComm_norm_sq {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (F O : Matrix d d ℂ) :
    ‖(ρ.m * genComm F O).trace‖ ^ 2 + ‖(ρ.m * genAntiComm F O).trace‖ ^ 2 =
      4 * ‖opForm ρ O F‖ ^ 2 := by
  have hc : (ρ.m * genComm F O).trace = opForm ρ F O - opForm ρ O F := by
    unfold genComm opForm
    rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc, Matrix.mul_assoc]
  have ha : (ρ.m * genAntiComm F O).trace = opForm ρ F O + opForm ρ O F := by
    unfold genAntiComm opForm
    rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_assoc, Matrix.mul_assoc]
  rw [hc, ha]
  set z : ℂ := opForm ρ O F
  have hconj : opForm ρ F O = starRingEnd ℂ z := (opForm_conj_symm ρ O F).symm
  rw [hconj]
  rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re, Complex.add_im,
    Complex.conj_re, Complex.conj_im]
  ring

/-- **Exact Single-Step Pythagorean Identity for the Unified Framework (Eq. (4))**:
`F_ρ(F_k, F_k) = L_k + F_ρ(F_{k+1}, F_{k+1})`. -/
theorem unified_step_identity {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (F₀ : Matrix d d ℂ) (O : ℕ → Matrix d d ℂ) (k : ℕ) :
    (opForm ρ (unifiedResidual ρ F₀ O k) (unifiedResidual ρ F₀ O k)).re =
      unifiedStepGain ρ F₀ O k +
      (opForm ρ (unifiedResidual ρ F₀ O (k + 1)) (unifiedResidual ρ F₀ O (k + 1))).re := by
  set Fk := unifiedResidual ρ F₀ O k
  set Ok := O k
  by_cases h0 : (opForm ρ Ok Ok).re = 0
  · have hres : unifiedResidual ρ F₀ O (k + 1) = Fk := by
      simp [unifiedResidual, Fk, Ok, h0]
    have hgain : unifiedStepGain ρ F₀ O k = 0 := by
      simp [unifiedStepGain, Ok, h0]
    rw [hres, hgain, zero_add]
  · have hpos : 0 < (opForm ρ Ok Ok).re :=
      lt_of_le_of_ne (opForm_self_nonneg ρ Ok).1 (Ne.symm h0)
    have hOO_ne : opForm ρ Ok Ok ≠ 0 := fun h => h0 (by rw [h]; simp)
    have hgain : unifiedStepGain ρ F₀ O k = ‖opForm ρ Ok Fk‖ ^ 2 / (opForm ρ Ok Ok).re := by
      unfold unifiedStepGain
      change (if (opForm ρ Ok Ok).re = 0 then 0 else
        (‖(ρ.m * genComm Fk Ok).trace‖ ^ 2 + ‖(ρ.m * genAntiComm Fk Ok).trace‖ ^ 2) /
          (4 * (opForm ρ Ok Ok).re)) = _
      simp only [h0, ↓reduceIte, genComm_add_genAntiComm_norm_sq]
      field_simp [hpos.ne']
    let c : ℂ := opForm ρ Ok Fk / opForm ρ Ok Ok
    have hres : unifiedResidual ρ F₀ O (k + 1) = Fk - c • Ok := by
      change (if (opForm ρ Ok Ok).re = 0 then Fk else Fk - c • Ok) = Fk - c • Ok
      simp only [h0, ↓reduceIte]
    set Fn := Fk - c • Ok
    have hFn_orth : opForm ρ Ok Fn = 0 := by
      dsimp only [Fn, c]
      rw [opForm_sub_right, opForm_smul_right, div_mul_cancel₀ _ hOO_ne, sub_self]
    have hFn_orth' : opForm ρ Fn Ok = 0 := by
      rw [← opForm_conj_symm, hFn_orth, map_zero]
    have hpyth : opForm ρ Fk Fk = opForm ρ Fn Fn + (starRingEnd ℂ c * c) * opForm ρ Ok Ok := by
      have hFk_eq : Fk = Fn + c • Ok := by dsimp only [Fn]; abel
      conv_lhs => rw [hFk_eq]
      rw [opForm_add_right, opForm_smul_right]
      have hleft : ∀ X, opForm ρ (Fn + c • Ok) X = opForm ρ Fn X + starRingEnd ℂ c * opForm ρ Ok X := by
        intro X
        have h1 : Fn + c • Ok = Fn - (-c) • Ok := by simp [sub_eq_add_neg]
        rw [h1, opForm_sub_left, opForm_smul_left, map_neg]
        ring
      rw [hleft Fn, hleft Ok, hFn_orth, hFn_orth']
      ring
    have hcc : starRingEnd ℂ c * c * opForm ρ Ok Ok =
        ((‖opForm ρ Ok Fk‖ ^ 2 / (opForm ρ Ok Ok).re : ℝ) : ℂ) := by
      dsimp only [c]
      set rO : ℝ := (opForm ρ Ok Ok).re
      have hOO_eq : opForm ρ Ok Ok = (rO : ℂ) := opForm_self_eq_ofReal ρ Ok
      rw [hOO_eq, map_div₀, Complex.conj_ofReal]
      have hnorm : starRingEnd ℂ (opForm ρ Ok Fk) * opForm ρ Ok Fk =
          ((‖opForm ρ Ok Fk‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.conj_mul']
        push_cast; rfl
      have hneC : (rO : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hpos.ne'
      have hmul : starRingEnd ℂ (opForm ρ Ok Fk) / (rO : ℂ) * (opForm ρ Ok Fk / (rO : ℂ)) * (rO : ℂ) =
          (starRingEnd ℂ (opForm ρ Ok Fk) * opForm ρ Ok Fk) / (rO : ℂ) := by
        field_simp [hneC]
      rw [hmul, hnorm]
      push_cast
      rfl
    rw [hcc] at hpyth
    have hre := congrArg Complex.re hpyth
    simp only [Complex.add_re, Complex.ofReal_re] at hre
    rw [hgain, hres]
    linarith

/-- **Main Theorem — Unified Recursive Uncertainty Identity & Bound (Eq. (4), Eq. (22))**:
For any state `ρ : MState d`, initial operator `F₀`, auxiliary operator sequence `O : ℕ → Matrix d d ℂ`,
and any number of auxiliary steps `m : ℕ`:
1. Exact identity: `F_ρ(F₀, F₀) = ∑_{k=0}^{m-1} L_k + F_ρ(F_m, F_m)`;
2. Inequality: `∑_{k=0}^{m-1} L_k ≤ F_ρ(F₀, F₀)`, monotonically tightening with `m`. -/
theorem unified_framework_eq4 {d : Type*} [Fintype d] [DecidableEq d]
    (ρ : MState d) (F₀ : Matrix d d ℂ) (O : ℕ → Matrix d d ℂ) (m : ℕ) :
    (opForm ρ F₀ F₀).re =
      (∑ k ∈ Finset.range m, unifiedStepGain ρ F₀ O k) +
      (opForm ρ (unifiedResidual ρ F₀ O m) (unifiedResidual ρ F₀ O m)).re ∧
    ∑ k ∈ Finset.range m, unifiedStepGain ρ F₀ O k ≤ (opForm ρ F₀ F₀).re := by
  have hid : (opForm ρ F₀ F₀).re =
      (∑ k ∈ Finset.range m, unifiedStepGain ρ F₀ O k) +
      (opForm ρ (unifiedResidual ρ F₀ O m) (unifiedResidual ρ F₀ O m)).re := by
    induction m with
    | zero => simp [unifiedResidual]
    | succ k ih =>
      rw [Finset.sum_range_succ, add_assoc, ← unified_step_identity ρ F₀ O k]
      exact ih
  refine ⟨hid, ?_⟩
  have hnn := (opForm_self_nonneg ρ (unifiedResidual ρ F₀ O m)).1
  linarith

/-- **General `m`-Auxiliary Reverse Uncertainty Relation for Any Positive Operator `F₀` (Eqs. (23)–(26))**:
With `ρ_mx = I / d`, `O 0 = ρ`, and arbitrary additional auxiliary operators `O 1, ..., O (m - 1)`
(`m ≥ 1`), for any positive semidefinite operator `F₀` (`F₀.PosSemidef`):
`Tr(ρ F₀) ≤ √(d * Tr(ρ²) * (F_mx(F₀, F₀) - ∑_{k=1}^{m-1} L_k^{mx}))`,
where the inner sum `∑_{k=1}^{m-1} L_k^{mx} ≥ 0` monotonically tightens the upper bound. -/
theorem unified_reverse_bound_general {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (ρ : MState d) (F₀ : Matrix d d ℂ) (hF₀ : F₀.PosSemidef)
    (O : ℕ → Matrix d d ℂ) (hO0 : O 0 = ρ.m) {m : ℕ} (hm : 1 ≤ m) :
    let ρmx := maxMixedState d
    let tail := ∑ k ∈ Finset.Ico 1 m, unifiedStepGain ρmx F₀ O k
    (0 ≤ tail) ∧
    (tail ≤ (opFormMx F₀ F₀).re) ∧
    ((ρ.m * F₀).trace.re ≤
      Real.sqrt ((Fintype.card d : ℝ) * purity ρ * ((opFormMx F₀ F₀).re - tail))) := by
  intro ρmx tail
  have hd_pos : (0 : ℝ) < Fintype.card d := Nat.cast_pos.mpr Fintype.card_pos
  have hpu := purity_bounds ρ
  have hpu_pos : 0 < purity ρ := by
    -- `Tr(ρ²) ≥ (Tr ρ)² / d = 1 / d > 0` by Cauchy–Schwarz on `F_mx(ρ, I)`.
    have hcs := opForm_cauchy_schwarz ρmx ρ.m 1
    rw [opForm_maxMixedState, opForm_maxMixedState, opForm_maxMixedState] at hcs
    have h1 : opFormMx ρ.m 1 = ((1 / Fintype.card d : ℝ) : ℂ) := by
      unfold opFormMx
      rw [mstate_herm, Matrix.mul_one]
      have htr : ρ.m.trace = 1 := by
        have hre : ρ.m.trace.re = 1 := by have ht := ρ.tr; rwa [HermitianMat.trace] at ht
        have him : ρ.m.trace.im = 0 := by
          have := (opForm_self_nonneg ρ 1).2
          unfold opForm at this
          simp only [Matrix.conjTranspose_one, Matrix.mul_one] at this
          exact this
        exact Complex.ext (by rw [Complex.one_re]; exact hre) (by rw [Complex.one_im]; exact him)
      rw [htr]; push_cast; ring
    have h2 : (opFormMx ρ.m ρ.m).re = purity ρ / Fintype.card d := by
      unfold opFormMx purity; rw [mstate_herm]
      simp only [Complex.mul_re, Complex.inv_re, Complex.natCast_re, Complex.natCast_im,
        Complex.normSq_natCast, Complex.inv_im, neg_zero, zero_div, zero_mul, sub_zero]
      field_simp [hd_pos.ne']
    have h3 : (opFormMx (1 : Matrix d d ℂ) 1).re = 1 := by
      unfold opFormMx
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.trace_one, inv_mul_cancel₀
        (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)]
      simp
    rw [h1, h2, h3, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (div_pos one_pos hd_pos)] at hcs
    have hpos_sq : 0 < (1 / (Fintype.card d : ℝ)) ^ 2 := by positivity
    have hlt : 0 < purity ρ / Fintype.card d := lt_of_lt_of_le hpos_sq hcs
    exact (div_pos_iff_of_pos_right hd_pos).mp hlt
  have huf := (unified_framework_eq4 ρmx F₀ O m).2
  have hsplit : ∑ k ∈ Finset.range m, unifiedStepGain ρmx F₀ O k =
      unifiedStepGain ρmx F₀ O 0 + tail := by
    have hrange : Finset.range m = insert 0 (Finset.Ico 1 m) := by
      ext k; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
    rw [hrange, Finset.sum_insert (by simp)]
  rw [hsplit, opForm_maxMixedState] at huf
  have htail_nn : 0 ≤ tail :=
    Finset.sum_nonneg fun k _ => unifiedStepGain_nonneg ρmx F₀ O k
  have hL0_nn : 0 ≤ unifiedStepGain ρmx F₀ O 0 := unifiedStepGain_nonneg ρmx F₀ O 0
  have hOO : (opForm ρmx (O 0) (O 0)).re = purity ρ / Fintype.card d := by
    rw [hO0, opForm_maxMixedState]
    unfold opFormMx purity; rw [mstate_herm]
    simp only [Complex.mul_re, Complex.inv_re, Complex.natCast_re, Complex.natCast_im,
      Complex.normSq_natCast, Complex.inv_im, neg_zero, zero_div, zero_mul, sub_zero]
    field_simp [hd_pos.ne']
  have hOO_pos : 0 < (opForm ρmx (O 0) (O 0)).re := by
    rw [hOO]; exact div_pos hpu_pos hd_pos
  have hL0_eq : unifiedStepGain ρmx F₀ O 0 =
      ‖opFormMx ρ.m F₀‖ ^ 2 / (purity ρ / Fintype.card d) := by
    unfold unifiedStepGain
    change (if (opForm ρmx (O 0) (O 0)).re = 0 then 0 else
      (‖(ρmx.m * genComm F₀ (O 0)).trace‖ ^ 2 + ‖(ρmx.m * genAntiComm F₀ (O 0)).trace‖ ^ 2) /
        (4 * (opForm ρmx (O 0) (O 0)).re)) = _
    have hne0 : (opForm ρmx (O 0) (O 0)).re ≠ 0 := hOO_pos.ne'
    simp only [hne0, ↓reduceIte]
    rw [genComm_add_genAntiComm_norm_sq, hOO, hO0, opForm_maxMixedState]
    field_simp [(div_pos hpu_pos hd_pos).ne']
  have hF0_real : (ρ.m * F₀).trace.im = 0 ∧ 0 ≤ (ρ.m * F₀).trace.re := by
    let F0H : HermitianMat d ℂ := ⟨F₀, hF₀.isHermitian⟩
    have hnn : 0 ≤ ⟪F0H, ρ.M⟫ := HermitianMat.inner_ge_zero (HermitianMat.zero_le_iff.mpr hF₀) ρ.nonneg
    have htr_conj : starRingEnd ℂ (ρ.m * F₀).trace = (ρ.m * F₀).trace := by
      rw [← Complex.star_def, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
        hF₀.isHermitian, mstate_herm, Matrix.trace_mul_comm]
    have him : (ρ.m * F₀).trace.im = 0 := by
      have h := congrArg Complex.im htr_conj
      simp only [Complex.conj_im] at h
      linarith
    have hre : 0 ≤ (ρ.m * F₀).trace.re := by
      rw [HermitianMat.inner_eq_re_trace] at hnn
      change 0 ≤ (F₀ * ρ.m).trace.re at hnn
      rwa [Matrix.trace_mul_comm] at hnn
    exact ⟨him, hre⟩
  have hnorm_rhoF0 : ‖opFormMx ρ.m F₀‖ = (ρ.m * F₀).trace.re / Fintype.card d := by
    set val : ℝ := (ρ.m * F₀).trace.re
    have htr_c : (ρ.m * F₀).trace = (val : ℂ) :=
      Complex.ext rfl (by simp [hF0_real.1])
    unfold opFormMx
    rw [mstate_herm, htr_c]
    have hEq : ((Fintype.card d : ℂ)⁻¹) * (val : ℂ) = (((val / Fintype.card d : ℝ) : ℂ)) := by
      push_cast; ring
    rw [hEq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hF0_real.2 hd_pos.le)]
  have hL0_le : unifiedStepGain ρmx F₀ O 0 ≤ (opFormMx F₀ F₀).re - tail := by linarith
  rw [hL0_eq, hnorm_rhoF0, div_le_iff₀ (div_pos hpu_pos hd_pos)] at hL0_le
  have hsq : (ρ.m * F₀).trace.re ^ 2 ≤
      (Fintype.card d : ℝ) * purity ρ * ((opFormMx F₀ F₀).re - tail) := by
    have hmul := mul_le_mul_of_nonneg_right hL0_le (sq_nonneg (Fintype.card d : ℝ))
    have h1 : ((ρ.m * F₀).trace.re / Fintype.card d) ^ 2 * (Fintype.card d : ℝ) ^ 2 =
        (ρ.m * F₀).trace.re ^ 2 := by field_simp [hd_pos.ne']
    have h2 : ((opFormMx F₀ F₀).re - tail) * (purity ρ / Fintype.card d) *
        (Fintype.card d : ℝ) ^ 2 =
        (Fintype.card d : ℝ) * purity ρ * ((opFormMx F₀ F₀).re - tail) := by
      field_simp [hd_pos.ne']
    linarith
  refine ⟨htail_nn, by linarith, Real.le_sqrt_of_sq_le hsq⟩

/-- **Main Theorem — Two-Observable `m`-Auxiliary Reverse Uncertainty Relation (Eq. (26))**:
For `m ≥ 1` auxiliary operators with `O 0 = ρ` and `s ∈ {±1}` (`s ^ 2 = 1`),
`ΔA² + ΔB² ≤ √(d * Tr(ρ²) * (F_mx(Q_s, Q_s) - ∑_{k=1}^{m-1} L_k^{mx})) + s * i ⟨[A, B]⟩`. -/
theorem reverse_uncertainty_eq26 {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (ρ : MState d) (A B : HermitianMat d ℂ) {s : ℝ} (hs : s ^ 2 = 1)
    (O : ℕ → Matrix d d ℂ) (hO0 : O 0 = ρ.m) {m : ℕ} (hm : 1 ≤ m) :
    let Q := quadOp ρ A B s
    let tail := ∑ k ∈ Finset.Ico 1 m, unifiedStepGain (maxMixedState d) Q O k
    0 ≤ tail ∧
    variance ρ A + variance ρ B ≤
      Real.sqrt ((Fintype.card d : ℝ) * purity ρ * ((opFormMx Q Q).re - tail)) +
      s * imagCommExp ρ A B := by
  intro Q tail
  have hgen := unified_reverse_bound_general ρ Q (quadOp_posSemidef ρ A B s) O hO0 hm
  have htrQ := trace_rho_quadOp ρ A B hs
  have hre : (ρ.m * Q).trace.re = variance ρ A + variance ρ B - s * imagCommExp ρ A B := by
    rw [htrQ.1, Complex.ofReal_re]
  refine ⟨hgen.1, ?_⟩
  linarith [hgen.2.2]

/-- Multi-observable phased sum operator `S(θ) = ∑_{j : Fin N} e^{i θ_j} Ǎ_j` (Sec. III, Eq. (27)). -/
def multiPhaseSum {d : Type*} [Fintype d] [DecidableEq d] {N : ℕ}
    (ρ : MState d) (A : Fin N → HermitianMat d ℂ) (θ : Fin N → ℝ) : Matrix d d ℂ :=
  ∑ j : Fin N, Complex.exp ((θ j : ℂ) * Complex.I) • centeredMat ρ (A j)

/-- Positive semidefinite multi-observable quadratic operator `F₀ = S(θ)† S(θ)` (Eq. (27)). -/
def multiQuadOp {d : Type*} [Fintype d] [DecidableEq d] {N : ℕ}
    (ρ : MState d) (A : Fin N → HermitianMat d ℂ) (θ : Fin N → ℝ) : Matrix d d ℂ :=
  (multiPhaseSum ρ A θ)ᴴ * multiPhaseSum ρ A θ

/-- **Main Theorem — `N`-Observable `m`-Auxiliary Reverse Uncertainty Relation (Sec. III, Eq. (27))**:
For any `N` Hermitian observables `A : Fin N → HermitianMat d ℂ`, arbitrary phases `θ : Fin N → ℝ`,
and `m ≥ 1` auxiliary operators with `O 0 = ρ`:
`∑_{j=0}^{N-1} ΔA_j² ≤ -∑_{k < l} Re Tr(ρ {e^{i θ_k} Ǎ_k, e^{i θ_l} Ǎ_l}_G) + √(d * Tr(ρ²) * (F_mx(F₀, F₀) - ∑_{r=1}^{m-1} L_r^{mx}))`,
where `F₀ = (∑_k e^{-i θ_k} Ǎ_k)(∑_l e^{i θ_l} Ǎ_l)` and `∑_{r=1}^{m-1} L_r^{mx} ≥ 0`. -/
theorem reverse_uncertainty_multi_eq27 {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d] {N : ℕ}
    (ρ : MState d) (A : Fin N → HermitianMat d ℂ) (θ : Fin N → ℝ)
    (O : ℕ → Matrix d d ℂ) (hO0 : O 0 = ρ.m) {m : ℕ} (hm : 1 ≤ m) :
    let F₀ := multiQuadOp ρ A θ
    let tail := ∑ r ∈ Finset.Ico 1 m, unifiedStepGain (maxMixedState d) F₀ O r
    let cross := ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N => k < l),
      (ρ.m * genAntiComm
        (Complex.exp ((θ k : ℂ) * Complex.I) • centeredMat ρ (A k))
        (Complex.exp ((θ l : ℂ) * Complex.I) • centeredMat ρ (A l))).trace.re
    0 ≤ tail ∧
    ∑ j : Fin N, variance ρ (A j) ≤
      -cross + Real.sqrt ((Fintype.card d : ℝ) * purity ρ * ((opFormMx F₀ F₀).re - tail)) := by
  intro F₀ tail cross
  have hF0_psd : F₀.PosSemidef := Matrix.posSemidef_conjTranspose_mul_self _
  have hgen := unified_reverse_bound_general ρ F₀ hF0_psd O hO0 hm
  -- Decompose `F₀ = ∑_k Ǎ_k² + ∑_{k < l} {e^{i θ_k} Ǎ_k, e^{i θ_l} Ǎ_l}_G`.
  let X : Fin N → Matrix d d ℂ := fun j =>
    Complex.exp ((θ j : ℂ) * Complex.I) • centeredMat ρ (A j)
  have hdiag : ∀ k : Fin N, (X k)ᴴ * X k = centeredMat ρ (A k) * centeredMat ρ (A k) := by
    intro k
    dsimp only [X]
    rw [Matrix.conjTranspose_smul, centeredMat_isHermitian, Matrix.smul_mul, Matrix.mul_smul,
      smul_smul, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add]
    have h0 : (θ k : ℂ) * (-Complex.I) + (θ k : ℂ) * Complex.I = 0 := by ring
    rw [h0, Complex.exp_zero, one_smul]
  have hF0_expand : F₀ =
      (∑ j : Fin N, centeredMat ρ (A j) * centeredMat ρ (A j)) +
      ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N => k < l),
        genAntiComm (X k) (X l) := by
    change (∑ k : Fin N, X k)ᴴ * (∑ l : Fin N, X l) = _
    rw [Matrix.conjTranspose_sum, Finset.sum_mul]
    simp_rw [Finset.mul_sum]
    have hsplit_inner : ∀ k : Fin N,
        ∑ l : Fin N, (X k)ᴴ * X l =
        (X k)ᴴ * X k +
        (∑ l ∈ Finset.univ.filter (fun l : Fin N => k < l), (X k)ᴴ * X l) +
        (∑ l ∈ Finset.univ.filter (fun l : Fin N => l < k), (X k)ᴴ * X l) := by
      intro k
      have h1 := (Finset.add_sum_erase Finset.univ (fun l : Fin N => (X k)ᴴ * X l) (Finset.mem_univ k)).symm
      rw [h1]
      have hpart := (Finset.sum_filter_add_sum_filter_not (Finset.univ.erase k)
        (fun l : Fin N => k < l) (fun l : Fin N => (X k)ᴴ * X l)).symm
      have hf1 : (Finset.univ.erase k).filter (fun l : Fin N => k < l) =
          Finset.univ.filter (fun l : Fin N => k < l) := by
        ext l; simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        exact ⟨fun h => h.2, fun hlt => ⟨ne_of_gt hlt, hlt⟩⟩
      have hf2 : (Finset.univ.erase k).filter (fun l : Fin N => ¬ k < l) =
          Finset.univ.filter (fun l : Fin N => l < k) := by
        ext l
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and, not_lt]
        exact ⟨fun ⟨hne, hle⟩ => lt_of_le_of_ne hle hne, fun hlt => ⟨ne_of_lt hlt, le_of_lt hlt⟩⟩
      rw [hf1, hf2] at hpart
      rw [hpart, add_assoc]
    simp_rw [hsplit_inner, Finset.sum_add_distrib, hdiag]
    -- Swap indices `(k, l)` in the lower-triangular sum `∑_k ∑_{l < k} (X k)ᴴ * X l`
    have hswap :
        ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N => l < k), (X k)ᴴ * X l =
        ∑ k : Fin N, ∑ l ∈ Finset.univ.filter (fun l : Fin N => k < l), (X l)ᴴ * X k := by
      have h1 : ∀ k : Fin N,
          ∑ l ∈ Finset.univ.filter (fun l : Fin N => l < k), (X k)ᴴ * X l =
          ∑ l : Fin N, if l < k then (X k)ᴴ * X l else 0 := fun k => Finset.sum_filter _ _
      have h2 : ∀ k : Fin N,
          ∑ l ∈ Finset.univ.filter (fun l : Fin N => k < l), (X l)ᴴ * X k =
          ∑ l : Fin N, if k < l then (X l)ᴴ * X k else 0 := fun k => Finset.sum_filter _ _
      simp_rw [h1, h2]
      rw [Finset.sum_comm]
    rw [add_assoc, hswap, ← Finset.sum_add_distrib]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← Finset.sum_add_distrib]
    rfl
  have htr_expand : (ρ.m * F₀).trace.re = (∑ j : Fin N, variance ρ (A j)) + cross := by
    rw [hF0_expand, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
    congr 1
    · rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      rfl
    · rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum]
  refine ⟨hgen.1, ?_⟩
  linarith [hgen.2.2]

end QatlibQuantumInformation.Papers.RevMultiUR23

end
