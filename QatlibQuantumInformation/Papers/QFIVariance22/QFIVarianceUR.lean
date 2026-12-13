module

public import QatlibQuantumInformation.Papers.GenMandelTamm96.GeneralizedMandelstamTamm
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Uncertainty relations with the variance and the quantum Fisher information based on convex decompositions of density matrices

Formalization of the main mathematical results of:
Géza Tóth and Florian Fröwis,
"Uncertainty relations with the variance and the quantum Fisher information based on convex
decompositions of density matrices", Phys. Rev. Research 4, 013075 (2022), arXiv:2109.06893v5.

The quantum Fisher information (QFI) infrastructure (SLD `sldOp`, Lyapunov equation, spectral
QFI formula, pure-state saturation) is reused from `GenMandelTamm96.GeneralizedMandelstamTamm`.

## Main results

- **Eq. (8)**: `F_Q[ϱ, B] ≤ 4(∆B)²_ϱ` (`qfi_le_four_var_eq8`), with equality for pure states
  (`qfi_pure_eq_four_var`).
- **Eqs. (13)–(14)**: `F_Q[ϱ, B] = (∆L)²_ϱ` and `⟨L⟩_ϱ = 0` for the SLD generator `L`
  (`sld_mean_zero_eq14`, `qfi_eq_var_sld_eq13`).
- **Eq. (24)**: `L_ϱ = √( |⟨{A,B}⟩_ϱ - 2⟨A⟩_ϱ⟨B⟩_ϱ|² + ⟨C⟩_ϱ² )` in expectation-value form
  (`rsBound_eq_eq24`), `C = i[A,B]`.
- **Eq. (23) (Robertson–Schrödinger)** for mixed states: `(∆A)²_ϱ(∆B)²_ϱ ≥ (1/4)L_ϱ²`
  (`robertson_schrodinger_eq23`).
- **Eq. (38) (improved Heisenberg–Robertson)**: `(∆A)²_ϱ F_Q[ϱ, B] ≥ ⟨C⟩_ϱ²`
  (`improved_heisenberg_robertson_eq38`), proved via the SLD Lyapunov equation and a
  `ϱ`-weighted Cauchy–Schwarz inequality.
- **Observation 2 (Eqs. 50–52)**: if `i[ϱ, B] = (1/2){ϱ, cA}` (`c ≠ 0` real), then
  `F_Q[ϱ, B] = c²(∆A)²_ϱ`, `⟨A⟩_ϱ = 0` and Eq. (38) is saturated
  (`obs2_sufficient_condition_eq51`).
- **Eq. (31) / Eq. (22)**: concavity of the variance over finite decompositions
  (`genVar_deco_le_eq31`) and **Appendix A** weighted Cauchy–Schwarz (`weighted_cs_sqrt_appendixA`).
- **Eqs. (57)–(58) (concave-roof improvement)**: for any finite decomposition `ϱ = ∑_k p_k ϱ_k`,
  `(∆A)²_ϱ(∆B)²_ϱ ≥ (1/4)(∑_k p_k L_{ϱ_k})²` (`concave_roof_bound_eq57_eq58`); the trivial
  decomposition of Eq. (64) recovers Eq. (23) (`concave_roof_ge_robertson_eq64`); equality
  criterion of Eq. (63) (`concave_roof_eq_of_eq63`).
- **Eqs. (99)–(101)**: `α(∆A)² + β(∆B)² ≥ √(αβ) L_ϱ ≥ √(αβ) ∑_k p_k L_{ϱ_k}` (`weighted_sum_eq99_eq101`).
- **Single-qubit saturation (Eqs. 59–65)**: all pure qubit states saturate Eq. (23) for
  `A = σ_x`, `B = cos α σ_x + sin α σ_y` (`pure_qubit_saturates_eq62`), every single-qubit mixed
  state saturates Eq. (58) via the vertical-line decomposition (`qubit_concave_roof_eq58`), and the
  completely mixed state separates Eq. (58) from Eq. (23) (`completely_mixed_separates_eq65`).

## Scope note

The convex-roof representation `F_Q = 4 min_{decomp} ∑ p_k (∆B)²_{ψ_k}` (Eq. (16), joint convexity
of the QFI) and the spin-`j` inequalities (Eqs. (78)–(95)) are not formalized here.
With `C = i[A,B]` as defined in Eq. (25), the paper's Eq. (52) reads `⟨C⟩ = c(∆A)²`; the sign
following from Eqs. (25) and (50) is `⟨C⟩ = -c(∆A)²` (only `⟨C⟩²` enters Eq. (38)).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.QFIVariance22

open QatlibQuantumInformation.Papers.GenMandelTamm96
open scoped BigOperators ComplexOrder Matrix

variable {d : Type} [Fintype d] [DecidableEq d]

private theorem mstate_herm' (ρ : MState d) : ρ.mᴴ = ρ.m := ρ.M.H.eq

/-! ### Section 1: Expectation values, QFI and the bound `L_ϱ` -/

/-- Complex expectation value `⟨A⟩_ϱ = Tr(ϱA)`. -/
def expC (ρ : MState d) (A : Matrix d d ℂ) : ℂ := (ρ.m * A).trace

/-- Quantum Fisher information `F_Q[ϱ, A]` of the unitary family `e^{-iAθ} ϱ e^{iAθ}`. -/
def qfi (ρ : MState d) (A : Matrix d d ℂ) : ℝ := qfiLineElement ρ (unitaryTangent ρ A)

/-- Expectation of the commutator observable `C = i[A, B]` (Eq. 25). -/
def commExp (ρ : MState d) (A B : Matrix d d ℂ) : ℝ :=
  (ρ.m * (Complex.I • (A * B - B * A))).trace.re

/-- Robertson–Schrödinger bound `L_ϱ` (Eq. 24), in centered form
`L_ϱ = √( (2 Re⟨∆A ϱ ∆B⟩)² + (2 Im⟨∆A ϱ ∆B⟩)² )`; see `rsBound_eq_eq24`. -/
def rsBound (ρ : MState d) (A B : Matrix d d ℂ) : ℝ :=
  Real.sqrt ((2 * (centeredGen ρ A * ρ.m * centeredGen ρ B).trace.re) ^ 2 +
    (2 * (centeredGen ρ A * ρ.m * centeredGen ρ B).trace.im) ^ 2)

theorem expC_smul (ρ : MState d) (A : Matrix d d ℂ) (c : ℂ) :
    expC ρ (c • A) = c * expC ρ A := by
  simp only [expC, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]

theorem expC_add (ρ : MState d) (A B : Matrix d d ℂ) :
    expC ρ (A + B) = expC ρ A + expC ρ B := by
  simp only [expC, Matrix.mul_add, Matrix.trace_add]

theorem expC_one (ρ : MState d) : expC ρ 1 = 1 := by
  simp only [expC, Matrix.mul_one, ρ.tr']

theorem expC_herm_real {ρ : MState d} {A : Matrix d d ℂ} (hA : Aᴴ = A) :
    (expC ρ A).im = 0 := by
  have hconj : star (expC ρ A) = expC ρ A := by
    show star ((ρ.m * A).trace) = (ρ.m * A).trace
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, mstate_herm',
      Matrix.trace_mul_comm]
  have h : -(expC ρ A).im = (expC ρ A).im := by
    rw [← Complex.conj_im]
    exact congrArg Complex.im hconj
  linarith

theorem expC_conj {ρ : MState d} {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    star (expC ρ (A * B)) = expC ρ (B * A) := by
  show star ((ρ.m * (A * B)).trace) = (ρ.m * (B * A)).trace
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hB, hA,
    mstate_herm']
  exact Matrix.trace_mul_comm (B * A) ρ.m

theorem centeredGen_herm (ρ : MState d) {A : Matrix d d ℂ} (hA : Aᴴ = A) :
    (centeredGen ρ A)ᴴ = centeredGen ρ A := by
  rw [centeredGen, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA,
    Matrix.conjTranspose_one, Complex.star_def, Complex.conj_ofReal]

theorem genVar_eq_expC (ρ : MState d) {A : Matrix d d ℂ} (hA : Aᴴ = A) :
    genVar ρ A = (expC ρ (A * A)).re - (expC ρ A).re ^ 2 := by
  have hsq : ∀ e : ℝ, (A - (e : ℂ) • (1 : Matrix d d ℂ)) * (A - (e : ℂ) • (1 : Matrix d d ℂ)) =
      A * A - ((2 * e : ℝ) : ℂ) • A + ((e ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
    intro e
    have h2 : ((2 * e : ℝ) : ℂ) • A = (e : ℂ) • A + (e : ℂ) • A := by
      rw [show ((2 * e : ℝ) : ℂ) = (e : ℂ) + (e : ℂ) by push_cast; ring, add_smul]
    have h3 : ((e ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) = ((e : ℂ) * (e : ℂ)) • (1 : Matrix d d ℂ) := by
      rw [← pow_two, ← Complex.ofReal_pow]
    have e1 : A * ((e : ℂ) • (1 : Matrix d d ℂ)) = (e : ℂ) • A := by
      rw [Matrix.mul_smul, Matrix.mul_one]
    have e2 : ((e : ℂ) • (1 : Matrix d d ℂ)) * A = (e : ℂ) • A := by
      rw [Matrix.smul_mul, Matrix.one_mul]
    have e3 : ((e : ℂ) • (1 : Matrix d d ℂ)) * ((e : ℂ) • (1 : Matrix d d ℂ)) =
        ((e ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
      rw [Matrix.smul_mul, Matrix.one_mul, smul_smul, h3]
    rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, e1, e2, e3, h2]
    abel
  unfold genVar
  rw [centeredGen, hsq, Matrix.mul_add, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_smul,
    Matrix.mul_one, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    ρ.tr', smul_eq_mul, smul_eq_mul]
  have hre : ((ρ.m * A).trace).im = 0 := expC_herm_real hA
  simp only [expC, Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, Complex.one_re, Complex.one_im, hre]
  ring

private theorem genVar_eq_weighted (ρ : MState d) (X : Matrix d d ℂ) :
    (ρ.m * (X * X)).trace = (X * ρ.m * X).trace := by
  rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ.m * X) X, Matrix.mul_assoc]

/-- Weighted norm `⟨X†X⟩_ϱ = Re Tr(X†ϱX)` is nonnegative. -/
private theorem sqrt_key (ρ : MState d) (Z W : Matrix d d ℂ) :
    (ρ.M.sqrt.mat * Z)ᴴ * (ρ.M.sqrt.mat * W) = Zᴴ * ρ.m * W := by
  have hS2 : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := HermitianMat.sqrt_sq ρ.nonneg
  rw [Matrix.conjTranspose_mul, ρ.M.sqrt.H.eq]
  conv_rhs => rw [← hS2]
  simp only [Matrix.mul_assoc]

theorem rho_weighted_norm_nonneg (ρ : MState d) (X : Matrix d d ℂ) :
    0 ≤ (Xᴴ * ρ.m * X).trace.re := by
  rw [← sqrt_key ρ X X]
  have hpsd : ((ρ.M.sqrt.mat * X)ᴴ * (ρ.M.sqrt.mat * X)).PosSemidef :=
    Matrix.posSemidef_conjTranspose_mul_self _
  simp only [Matrix.trace, Matrix.diag_apply, Complex.re_sum]
  exact Finset.sum_nonneg fun i _ => (RCLike.nonneg_iff.mp (hpsd.diag_nonneg (i := i))).1

theorem genVar_nonneg (ρ : MState d) {A : Matrix d d ℂ} (hA : Aᴴ = A) : 0 ≤ genVar ρ A := by
  have h : (centeredGen ρ A)ᴴ * ρ.m * centeredGen ρ A = centeredGen ρ A * ρ.m * centeredGen ρ A := by
    rw [centeredGen_herm ρ hA]
  unfold genVar
  rw [genVar_eq_weighted, ← h]
  exact rho_weighted_norm_nonneg ρ (centeredGen ρ A)

/-- `ϱ`-weighted Cauchy–Schwarz (real part):
`(Re Tr(X†ϱY))² ≤ Re Tr(X†ϱX) · Re Tr(Y†ϱY)`. -/
theorem rho_weighted_cs (ρ : MState d) (X Y : Matrix d d ℂ) :
    ((Xᴴ * ρ.m * Y).trace.re) ^ 2 ≤ (Xᴴ * ρ.m * X).trace.re * (Yᴴ * ρ.m * Y).trace.re := by
  have hcs := trace_re_cauchy_schwarz (ρ.M.sqrt.mat * X) (ρ.M.sqrt.mat * Y)
  rw [sqrt_key ρ X X, sqrt_key ρ Y Y, sqrt_key ρ X Y] at hcs
  exact hcs

/-- `ϱ`-weighted Cauchy–Schwarz (complex modulus):
`|Tr(X†ϱY)|² ≤ Re Tr(X†ϱX) · Re Tr(Y†ϱY)`. -/
theorem rho_weighted_cs_complex (ρ : MState d) (X Y : Matrix d d ℂ) :
    ‖(Xᴴ * ρ.m * Y).trace‖ ^ 2 ≤ (Xᴴ * ρ.m * X).trace.re * (Yᴴ * ρ.m * Y).trace.re := by
  have hcs := rho_weighted_cs ρ X (star (Xᴴ * ρ.m * Y).trace • Y)
  have hleft : ((Xᴴ * ρ.m * (star (Xᴴ * ρ.m * Y).trace • Y)).trace).re =
      ‖(Xᴴ * ρ.m * Y).trace‖ ^ 2 := by
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm, Complex.star_def,
      Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  have hscale : ((star (Xᴴ * ρ.m * Y).trace • Y)ᴴ * ρ.m *
      (star (Xᴴ * ρ.m * Y).trace • Y)) =
      (((Xᴴ * ρ.m * Y).trace * star (Xᴴ * ρ.m * Y).trace) • (Yᴴ * ρ.m * Y)) := by
    rw [Matrix.conjTranspose_smul, star_star, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      smul_smul]
    conv_lhs => rw [mul_comm]
  have hright : (((star (Xᴴ * ρ.m * Y).trace • Y)ᴴ * ρ.m *
      (star (Xᴴ * ρ.m * Y).trace • Y)).trace).re =
      ‖(Xᴴ * ρ.m * Y).trace‖ ^ 2 * (Yᴴ * ρ.m * Y).trace.re := by
    rw [hscale, Matrix.trace_smul, smul_eq_mul, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, ← Complex.real_smul, Complex.smul_re, smul_eq_mul]
  rw [hleft, hright] at hcs
  have hAB : 0 ≤ (Xᴴ * ρ.m * X).trace.re * (Yᴴ * ρ.m * Y).trace.re :=
    mul_nonneg (rho_weighted_norm_nonneg ρ X) (rho_weighted_norm_nonneg ρ Y)
  by_cases hx0 : ‖(Xᴴ * ρ.m * Y).trace‖ ^ 2 = 0
  · rw [hx0]
    exact hAB
  · have hpos : 0 < ‖(Xᴴ * ρ.m * Y).trace‖ ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm hx0)
    refine le_of_mul_le_mul_left ?_ hpos
    have h3 : ‖(Xᴴ * ρ.m * Y).trace‖ ^ 2 *
        ((Xᴴ * ρ.m * X).trace.re * (Yᴴ * ρ.m * Y).trace.re) =
        (Xᴴ * ρ.m * X).trace.re *
          (‖(Xᴴ * ρ.m * Y).trace‖ ^ 2 * (Yᴴ * ρ.m * Y).trace.re) := by ring
    rw [h3]
    nlinarith [hcs]

/-! ### Section 2: SLD, Eqs. (8), (13), (14) -/

/-- **Eq. (14)**: the SLD generator of a unitary family has zero mean, `⟨L⟩_ϱ = 0`. -/
theorem sld_mean_zero_eq14 (ρ : MState d) (B : Matrix d d ℂ) :
    (ρ.m * sldOp ρ (unitaryTangent ρ B)).trace = 0 := by
  have hlyap := sldOp_lyapunov ρ (unitaryTangent ρ B) (unitaryTangent_hasSupport ρ B)
  have htr := congrArg Matrix.trace hlyap
  rw [Matrix.trace_smul, Matrix.trace_add, unitaryTangent_trace_zero, smul_eq_mul,
    Matrix.trace_mul_comm (sldOp ρ (unitaryTangent ρ B)) ρ.m] at htr
  have ht : (2 : ℂ) * (ρ.m * sldOp ρ (unitaryTangent ρ B)).trace = 0 := by
    push_cast at htr
    linear_combination (2 : ℂ) * htr
  exact (mul_eq_zero.mp ht).resolve_left (by norm_num)

/-- **Eq. (13)**: `F_Q[ϱ, B] = (∆L)²_ϱ` for the SLD generator `L` (Hermitian `B`). -/
theorem qfi_eq_var_sld_eq13 (ρ : MState d) {B : Matrix d d ℂ} (hB : Bᴴ = B) :
    qfi ρ B = genVar ρ (sldOp ρ (unitaryTangent ρ B)) := by
  have hLh : (sldOp ρ (unitaryTangent ρ B))ᴴ = sldOp ρ (unitaryTangent ρ B) :=
    sldOp_herm ρ _ (unitaryTangent_herm ρ B hB)
  have h1 := (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ B)
    (unitaryTangent_herm ρ B hB) (unitaryTangent_hasSupport ρ B)).1
  have hmean := sld_mean_zero_eq14 ρ B
  rw [qfi, h1, genVar_eq_expC ρ hLh]
  simp only [expC]
  rw [hmean, Complex.zero_re]
  ring

/-- **Eq. (8)**: `F_Q[ϱ, B] ≤ 4(∆B)²_ϱ`. -/
theorem qfi_le_four_var_eq8 (ρ : MState d) {B : Matrix d d ℂ} (hB : Bᴴ = B) :
    qfi ρ B ≤ 4 * genVar ρ B := (qfi_unitary_formula_and_bound_eq17 ρ B hB).2.2

/-- **Eq. (8), equality for pure states**. -/
theorem qfi_pure_eq_four_var (ρ : MState d) (hpure : ρ.m * ρ.m = ρ.m)
    {B : Matrix d d ℂ} (hB : Bᴴ = B) :
    qfi ρ B = 4 * genVar ρ B := qfi_pure_state_eq25_26 ρ hpure B hB

/-! ### Section 3: Robertson–Schrödinger (Eq. 23) and the bound `L_ϱ` (Eq. 24) -/

private theorem sub_smul_one_mul (A R B : Matrix d d ℂ) (a b : ℝ) :
    (A - (a : ℂ) • 1) * R * (B - (b : ℂ) • 1) =
      A * R * B - (b : ℂ) • (A * R) - (a : ℂ) • (R * B) + ((a : ℂ) * (b : ℂ)) • R := by
  have h1 : (A - (a : ℂ) • 1) * R = A * R - (a : ℂ) • R := by
    rw [Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul]
  have h2 : ∀ X : Matrix d d ℂ, X * (B - (b : ℂ) • 1) = X * B - (b : ℂ) • X := by
    intro X
    rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one]
  rw [h1, h2, Matrix.sub_mul, Matrix.smul_mul, smul_sub, smul_smul]
  have hba : ((b : ℂ) * (a : ℂ)) • R = ((a : ℂ) * (b : ℂ)) • R := by rw [mul_comm]
  rw [hba]
  abel

theorem centered_cov_expansion (ρ : MState d) {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (centeredGen ρ A * ρ.m * centeredGen ρ B).trace =
      expC ρ (B * A) - (expC ρ A).re * (expC ρ B).re := by
  have himA : ((ρ.m * A).trace).im = 0 := expC_herm_real hA
  have himB : ((ρ.m * B).trace).im = 0 := expC_herm_real hB
  have hreal : ∀ z : ℂ, z.im = 0 → ((z.re : ℝ) : ℂ) = z := by
    intro z hz
    have h := Complex.re_add_im z
    rw [hz] at h
    simp at h
    exact h
  have hA' : (((ρ.m * A).trace.re : ℝ) : ℂ) = (ρ.m * A).trace := hreal _ himA
  have hB' : (((ρ.m * B).trace.re : ℝ) : ℂ) = (ρ.m * B).trace := hreal _ himB
  have hident : centeredGen ρ A * ρ.m * centeredGen ρ B =
      A * ρ.m * B - (((ρ.m * B).trace.re : ℝ) : ℂ) • (A * ρ.m) -
        (((ρ.m * A).trace.re : ℝ) : ℂ) • (ρ.m * B) +
        ((((ρ.m * A).trace.re : ℝ) : ℂ) * (((ρ.m * B).trace.re : ℝ) : ℂ)) • ρ.m := by
    rw [centeredGen, centeredGen]
    exact sub_smul_one_mul A ρ.m B _ _
  rw [hident]
  simp only [Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, smul_eq_mul, expC]
  have eBA : (A * ρ.m * B).trace = (ρ.m * (B * A)).trace := by
    rw [Matrix.trace_mul_comm (A * ρ.m) B, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (B * A) ρ.m]
  have eA : (A * ρ.m).trace = (ρ.m * A).trace := Matrix.trace_mul_comm A ρ.m
  rw [eBA, eA, ρ.tr', hA', hB']
  ring

/-- **Eq. (24) in expectation-value form** (Hermitian `A, B`):
`L_ϱ = √( (⟨{A,B}⟩_ϱ - 2⟨A⟩_ϱ⟨B⟩_ϱ)² + ⟨C⟩_ϱ² )`. -/
theorem rsBound_eq_eq24 (ρ : MState d) {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    rsBound ρ A B =
      Real.sqrt (((expC ρ (A * B + B * A)).re - 2 * (expC ρ A).re * (expC ρ B).re) ^ 2 +
        commExp ρ A B ^ 2) := by
  have hcov := centered_cov_expansion ρ hA hB
  have hcov' : expC ρ (B * A) = (centeredGen ρ A * ρ.m * centeredGen ρ B).trace +
      (expC ρ A).re * (expC ρ B).re := by rw [hcov]; ring
  have hconj : expC ρ (A * B) = star (expC ρ (B * A)) := by
    rw [← expC_conj hA hB, star_star]
  have hanti : expC ρ (A * B + B * A) = star (expC ρ (B * A)) + expC ρ (B * A) := by
    rw [expC_add, hconj]
  have hre : (expC ρ (A * B + B * A)).re - 2 * (expC ρ A).re * (expC ρ B).re =
      2 * (centeredGen ρ A * ρ.m * centeredGen ρ B).trace.re := by
    rw [hanti, hcov', Complex.add_re, Complex.star_def, Complex.conj_re, Complex.add_re]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  have him : commExp ρ A B = 2 * (centeredGen ρ A * ρ.m * centeredGen ρ B).trace.im := by
    have h1 : (ρ.m * (Complex.I • (A * B - B * A))).trace =
        Complex.I * (expC ρ (A * B) - expC ρ (B * A)) := by
      rw [Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
        expC, expC]
    rw [commExp, h1, hconj, hcov', mul_comm, Complex.mul_I_re]
    simp only [Complex.sub_im, Complex.star_def, Complex.conj_im, Complex.add_im,
      Complex.mul_im, Complex.ofReal_im]
    ring
  rw [rsBound, hre, him]

/-- **Eq. (23): Robertson–Schrödinger uncertainty relation** for mixed states (Hermitian `A, B`):
`(∆A)²_ϱ(∆B)²_ϱ ≥ (1/4)L_ϱ²`. -/
theorem robertson_schrodinger_eq23 (ρ : MState d) {A B : Matrix d d ℂ} (hA : Aᴴ = A)
    (hB : Bᴴ = B) :
    (1 / 4 : ℝ) * rsBound ρ A B ^ 2 ≤ genVar ρ A * genVar ρ B := by
  have hcs := rho_weighted_cs_complex ρ (centeredGen ρ A) (centeredGen ρ B)
  rw [centeredGen_herm ρ hA, centeredGen_herm ρ hB] at hcs
  have hXn : (centeredGen ρ A * ρ.m * centeredGen ρ A).trace.re = genVar ρ A := by
    rw [← genVar_eq_weighted ρ (centeredGen ρ A)]; rfl
  have hYn : (centeredGen ρ B * ρ.m * centeredGen ρ B).trace.re = genVar ρ B := by
    rw [← genVar_eq_weighted ρ (centeredGen ρ B)]; rfl
  rw [hXn, hYn] at hcs
  rw [rsBound, Real.sq_sqrt (by positivity)]
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply] at hcs
  nlinarith [hcs]

theorem rsBound_nonneg (ρ : MState d) (A B : Matrix d d ℂ) : 0 ≤ rsBound ρ A B :=
  Real.sqrt_nonneg _

private theorem le_two_mul_of_quarter_sq_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y)
    (h : (1 / 4 : ℝ) * x ^ 2 ≤ y ^ 2) : x ≤ 2 * y := by
  have h' : x ^ 2 ≤ (2 * y) ^ 2 := by nlinarith
  rw [← Real.sqrt_sq hx, ← Real.sqrt_sq (by positivity : 0 ≤ 2 * y)]
  exact Real.sqrt_le_sqrt h'

/-- Consequence of Eq. (23): `L_ϱ ≤ 2(∆A)_ϱ(∆B)_ϱ`. -/
theorem rsBound_le_two_sqrt (ρ : MState d) {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    rsBound ρ A B ≤ 2 * Real.sqrt (genVar ρ A * genVar ρ B) :=
  le_two_mul_of_quarter_sq_le (rsBound_nonneg ρ A B) (Real.sqrt_nonneg _)
    (by
      rw [Real.sq_sqrt (mul_nonneg (genVar_nonneg ρ hA) (genVar_nonneg ρ hB))]
      exact robertson_schrodinger_eq23 ρ hA hB)

/-- Trace identity `(X ϱ Y).trace.re = (ϱ X Y).trace.re` for Hermitian `X, Y`. -/
theorem weighted_re_comm (ρ : MState d) {X Y : Matrix d d ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    (ρ.m * (X * Y)).trace.re = (ρ.m * (Y * X)).trace.re := by
  have h2 : star ((ρ.m * (X * Y)).trace) = (ρ.m * (Y * X)).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hY, hX,
      mstate_herm', Matrix.trace_mul_comm (Y * X) ρ.m]
  have h := congrArg Complex.re h2
  rw [Complex.star_def, Complex.conj_re] at h
  exact h

theorem weighted_cross_re (ρ : MState d) {X Y : Matrix d d ℂ} (hX : Xᴴ = X) (hY : Yᴴ = Y) :
    (X * ρ.m * Y).trace.re = (ρ.m * (X * Y)).trace.re := by
  have h1 : (X * ρ.m * Y).trace = (ρ.m * (Y * X)).trace := by
    rw [Matrix.trace_mul_comm (X * ρ.m) Y, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (Y * X) ρ.m]
  rw [h1, weighted_re_comm ρ hY hX]

/-- Cross-moment identity for any solution `N` of the Lyapunov equation
`(1/2)(ϱN + Nϱ) = ρ'`: `Tr(ϱ(NA + AN)) = 2 Tr(Aρ')`. -/
theorem lyapunov_cross_moment (ρ : MState d) {N ρ' : Matrix d d ℂ}
    (hlyap : ((1 / 2 : ℝ) : ℂ) • (ρ.m * N + N * ρ.m) = ρ') (A : Matrix d d ℂ) :
    (ρ.m * (N * A + A * N)).trace = ((2 : ℝ) : ℂ) * (A * ρ').trace := by
  have e1 : (A * (ρ.m * N)).trace = (ρ.m * (N * A)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * ρ.m) N, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (N * A) ρ.m]
  have e2 : (A * (N * ρ.m)).trace = (ρ.m * (A * N)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * N) ρ.m]
  have h := congrArg (fun M : Matrix d d ℂ => (A * M).trace) hlyap
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.trace_smul, Matrix.trace_add, smul_eq_mul, e1, e2] at h
  push_cast at h
  rw [Matrix.mul_add, Matrix.trace_add]
  push_cast
  linear_combination (2 : ℂ) * h

/-- Key SLD identity: for Hermitian `A, B` with SLD generator `L` of the `B`-family,
`⟨i[A,B]⟩_ϱ = -Re Tr(ϱ L A)`. -/
theorem comm_sld_identity (ρ : MState d) {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    commExp ρ A B = -((ρ.m * (sldOp ρ (unitaryTangent ρ B) * A)).trace).re := by
  have hLh : (sldOp ρ (unitaryTangent ρ B))ᴴ = sldOp ρ (unitaryTangent ρ B) :=
    sldOp_herm ρ _ (unitaryTangent_herm ρ B hB)
  have hUT : unitaryTangent ρ B = Complex.I • (ρ.m * B - B * ρ.m) := by
    rw [unitaryTangent, neg_smul, smul_sub, neg_sub, ← smul_sub]
  have eBA : (A * (ρ.m * B)).trace = (ρ.m * (B * A)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * ρ.m) B, ← Matrix.mul_assoc,
      Matrix.trace_mul_comm (B * A) ρ.m]
  have eAB : (A * (B * ρ.m)).trace = (ρ.m * (A * B)).trace := by
    rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (A * B) ρ.m]
  have hconj : star ((ρ.m * (sldOp ρ (unitaryTangent ρ B) * A)).trace) =
      (ρ.m * (A * sldOp ρ (unitaryTangent ρ B))).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA, hLh,
      mstate_herm', Matrix.trace_mul_comm (A * sldOp ρ (unitaryTangent ρ B)) ρ.m]
  have hz := sldOp_lyapunov ρ (unitaryTangent ρ B) (unitaryTangent_hasSupport ρ B)
  have hz := lyapunov_cross_moment ρ hz A
  rw [Matrix.mul_add, Matrix.trace_add] at hz
  have hsum_re : ((ρ.m * (sldOp ρ (unitaryTangent ρ B) * A)).trace).re =
      ((A * unitaryTangent ρ B).trace).re := by
    have h := congrArg Complex.re hz
    rw [← hconj, Complex.add_re, Complex.star_def, Complex.conj_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero] at h
    linarith
  have hw : (A * unitaryTangent ρ B).trace = -(ρ.m * (Complex.I • (A * B - B * A))).trace := by
    rw [hUT, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul,
      eBA, eAB, Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
      smul_eq_mul]
    ring
  rw [hw, Complex.neg_re] at hsum_re
  rw [commExp]
  linarith

/-! ### Section 4: Eq. (38) — improved Heisenberg–Robertson via SLD -/

/-- **Eq. (38): improved Heisenberg–Robertson uncertainty relation**:
For Hermitian `A, B` and `C = i[A,B]`, `(∆A)²_ϱ F_Q[ϱ, B] ≥ ⟨C⟩²_ϱ`. -/
theorem improved_heisenberg_robertson_eq38 (ρ : MState d) {A B : Matrix d d ℂ}
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    commExp ρ A B ^ 2 ≤ genVar ρ A * qfi ρ B := by
  have hident := comm_sld_identity ρ hA hB
  have hLh : (sldOp ρ (unitaryTangent ρ B))ᴴ = sldOp ρ (unitaryTangent ρ B) :=
    sldOp_herm ρ _ (unitaryTangent_herm ρ B hB)
  have hmean := sld_mean_zero_eq14 ρ B
  have e1 : (ρ.m * (sldOp ρ (unitaryTangent ρ B) * A)).trace =
      (ρ.m * (sldOp ρ (unitaryTangent ρ B) * centeredGen ρ A)).trace := by
    rw [centeredGen, Matrix.mul_sub, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one,
      Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul, hmean, smul_eq_mul, mul_zero,
      sub_zero]
  have hcs := rho_weighted_cs ρ (sldOp ρ (unitaryTangent ρ B)) (centeredGen ρ A)
  rw [hLh, centeredGen_herm ρ hA, weighted_cross_re ρ hLh (centeredGen_herm ρ hA), ← e1] at hcs
  have hLn : (sldOp ρ (unitaryTangent ρ B) * ρ.m * sldOp ρ (unitaryTangent ρ B)).trace.re =
      qfi ρ B := by
    rw [qfi, (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ B)
      (unitaryTangent_herm ρ B hB) (unitaryTangent_hasSupport ρ B)).1, ← genVar_eq_weighted]
  have hYn : (centeredGen ρ A * ρ.m * centeredGen ρ A).trace.re = genVar ρ A := by
    rw [← genVar_eq_weighted ρ (centeredGen ρ A)]; rfl
  rw [hLn, hYn] at hcs
  rw [hident, neg_sq]
  nlinarith [hcs]

/-! ### Section 4C: Observation 2 — sufficient condition for saturation (Eqs. 50–52) -/

/-- Uniqueness of the SLD second moment: any solution `N` (Hermiticity is not needed) of the
Lyapunov equation `(1/2)(ϱN + Nϱ) = ρ'` has the same `ϱ`-weighted second moment as
`L = sldOp ρ ρ'`. -/
theorem sld_second_moment_unique (ρ : MState d) (ρ' : Matrix d d ℂ)
    (hsupp : HasSupportOnState ρ ρ') {N : Matrix d d ℂ}
    (hlyapN : ((1 / 2 : ℝ) : ℂ) • (ρ.m * N + N * ρ.m) = ρ') :
    (ρ.m * (sldOp ρ ρ' * sldOp ρ ρ')).trace = (ρ.m * (N * N)).trace := by
  have hlyapL := sldOp_lyapunov ρ ρ' hsupp
  have h2 : ((1 / 2 : ℝ) : ℂ) • (ρ.m * sldOp ρ ρ' + sldOp ρ ρ' * ρ.m) =
      ((1 / 2 : ℝ) : ℂ) • (ρ.m * N + N * ρ.m) := hlyapL.trans hlyapN.symm
  have hS : ρ.m * (sldOp ρ ρ' - N) + (sldOp ρ ρ' - N) * ρ.m = 0 := by
    have h4 := congrArg (fun M : Matrix d d ℂ => ((2 : ℝ) : ℂ) • M) h2
    simp only [smul_smul] at h4
    have h1c : (((2 : ℝ) : ℂ) * ((1 / 2 : ℝ) : ℂ)) = 1 := by push_cast; ring
    rw [h1c, one_smul, one_smul] at h4
    rw [Matrix.mul_sub, Matrix.sub_mul]
    calc (ρ.m * sldOp ρ ρ' - ρ.m * N) + (sldOp ρ ρ' * ρ.m - N * ρ.m)
        = (ρ.m * sldOp ρ ρ' + sldOp ρ ρ' * ρ.m) - (ρ.m * N + N * ρ.m) := by abel
      _ = 0 := sub_eq_zero_of_eq h4
  have hzero : (ρ.m * ((sldOp ρ ρ' - N) * (sldOp ρ ρ' - N))).trace = 0 := by
    have hneg : (sldOp ρ ρ' - N) * ρ.m = -(ρ.m * (sldOp ρ ρ' - N)) :=
      eq_neg_of_add_eq_zero_right hS
    have h1 : ((sldOp ρ ρ' - N) * ρ.m * (sldOp ρ ρ' - N)).trace =
        (ρ.m * ((sldOp ρ ρ' - N) * (sldOp ρ ρ' - N))).trace :=
      (genVar_eq_weighted ρ (sldOp ρ ρ' - N)).symm
    have h2 : ((sldOp ρ ρ' - N) * ρ.m * (sldOp ρ ρ' - N)).trace =
        -(ρ.m * ((sldOp ρ ρ' - N) * (sldOp ρ ρ' - N))).trace := by
      rw [hneg, Matrix.neg_mul, ← Matrix.mul_assoc, Matrix.trace_neg]
    have h3 : (ρ.m * ((sldOp ρ ρ' - N) * (sldOp ρ ρ' - N))).trace =
        -(ρ.m * ((sldOp ρ ρ' - N) * (sldOp ρ ρ' - N))).trace := h1.symm.trans h2
    linear_combination ((1 / 2 : ℂ)) * h3
  have hcross : (ρ.m * (N * (sldOp ρ ρ' - N) + (sldOp ρ ρ' - N) * N)).trace = 0 := by
    have e1 : (ρ.m * ((sldOp ρ ρ' - N) * N)).trace = (N * (ρ.m * (sldOp ρ ρ' - N))).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ.m * (sldOp ρ ρ' - N)) N]
    have e2 : (ρ.m * (N * (sldOp ρ ρ' - N))).trace = (N * ((sldOp ρ ρ' - N) * ρ.m)).trace := by
      rw [← Matrix.mul_assoc, Matrix.trace_mul_comm (ρ.m * N) (sldOp ρ ρ' - N),
        ← Matrix.mul_assoc, Matrix.trace_mul_comm ((sldOp ρ ρ' - N) * ρ.m) N]
    rw [Matrix.mul_add, Matrix.trace_add, e1, e2]
    have hS' : (sldOp ρ ρ' - N) * ρ.m + ρ.m * (sldOp ρ ρ' - N) = 0 := by
      rw [add_comm]
      exact hS
    calc (N * ((sldOp ρ ρ' - N) * ρ.m)).trace + (N * (ρ.m * (sldOp ρ ρ' - N))).trace
        = (N * ((sldOp ρ ρ' - N) * ρ.m + ρ.m * (sldOp ρ ρ' - N))).trace := by
          rw [Matrix.mul_add, Matrix.trace_add]
      _ = (N * (0 : Matrix d d ℂ)).trace := by rw [hS']
      _ = 0 := by simp
  have hMN : (ρ.m * (N * (sldOp ρ ρ' - N))).trace +
      (ρ.m * ((sldOp ρ ρ' - N) * N)).trace = 0 := by
    rw [← Matrix.trace_add, ← Matrix.mul_add]
    exact hcross
  have hL : sldOp ρ ρ' - N + N = sldOp ρ ρ' := sub_add_cancel _ _
  conv_lhs => rw [← hL]
  simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]
  linear_combination hzero + hMN

/-- **Observation 2 (Eqs. 50–52)**: if `i[ϱ, B] = (1/2){ϱ, cA}` with a real constant `c ≠ 0`,
then `F_Q[ϱ, B] = c²(∆A)²_ϱ` (Eq. 51), `⟨A⟩_ϱ = 0`, and Eq. (38) is saturated. -/
theorem obs2_sufficient_condition_eq51 (ρ : MState d) {A B : Matrix d d ℂ} (hA : Aᴴ = A)
    (hB : Bᴴ = B) {c : ℝ} (hc : c ≠ 0)
    (hcond : unitaryTangent ρ B =
      ((1 / 2 : ℝ) : ℂ) • (ρ.m * ((c : ℝ) : ℂ) • A + ((c : ℝ) : ℂ) • A * ρ.m)) :
    qfi ρ B = c ^ 2 * genVar ρ A ∧ (expC ρ A).re = 0 ∧
      commExp ρ A B ^ 2 = genVar ρ A * qfi ρ B := by
  have hNh : (((c : ℝ) : ℂ) • A)ᴴ = ((c : ℝ) : ℂ) • A := by
    rw [Matrix.conjTranspose_smul, hA, Complex.star_def, Complex.conj_ofReal]
  -- Mean of `A` vanishes (trace of Eq. 50).
  have htr := congrArg Matrix.trace hcond
  rw [unitaryTangent_trace_zero, Matrix.trace_smul, Matrix.trace_add, Matrix.mul_smul,
    Matrix.smul_mul, Matrix.trace_smul, Matrix.trace_smul, Matrix.trace_mul_comm A ρ.m,
    smul_eq_mul, smul_eq_mul] at htr
  push_cast at htr
  have hz : ((c : ℝ) : ℂ) * (ρ.m * A).trace = 0 := by linear_combination (-1 : ℂ) * htr
  have hmeanC : (ρ.m * A).trace = 0 :=
    (mul_eq_zero.mp hz).resolve_left (Complex.ofReal_ne_zero.mpr hc)
  have hmean : (expC ρ A).re = 0 := by
    show ((ρ.m * A).trace).re = 0
    rw [hmeanC, Complex.zero_re]
  -- Second moment: `cA` solves the Lyapunov equation.
  have hlyapN : ((1 / 2 : ℝ) : ℂ) • (ρ.m * ((c : ℝ) : ℂ) • A + ((c : ℝ) : ℂ) • A * ρ.m) =
      unitaryTangent ρ B := hcond.symm
  have huniq := sld_second_moment_unique ρ (unitaryTangent ρ B)
    (unitaryTangent_hasSupport ρ B) hlyapN
  have hNN : ((c : ℝ) : ℂ) • A * ((c : ℝ) : ℂ) • A = ((c ^ 2 : ℝ) : ℂ) • (A * A) := by
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, ← pow_two, ← Complex.ofReal_pow]
  have hAA : (A * A)ᴴ = A * A := by rw [Matrix.conjTranspose_mul, hA]
  have himAA : ((ρ.m * (A * A)).trace).im = 0 := expC_herm_real hAA
  have h1 := (qfiLineElement_eq_sld_second_moment ρ (unitaryTangent ρ B)
    (unitaryTangent_herm ρ B hB) (unitaryTangent_hasSupport ρ B)).1
  have hqfi : qfi ρ B = c ^ 2 * genVar ρ A := by
    rw [qfi, h1, huniq, hNN, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      genVar_eq_expC ρ hA, hmean]
    simp only [expC, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, himAA, mul_zero,
      sub_zero]
    ring
  -- Saturation of Eq. (38): `⟨C⟩ = -c (∆A)²`.
  have hLh : (sldOp ρ (unitaryTangent ρ B))ᴴ = sldOp ρ (unitaryTangent ρ B) :=
    sldOp_herm ρ _ (unitaryTangent_herm ρ B hB)
  have hLc := lyapunov_cross_moment ρ (sldOp_lyapunov ρ (unitaryTangent ρ B)
    (unitaryTangent_hasSupport ρ B)) A
  have hNc := lyapunov_cross_moment ρ hlyapN A
  have hEq : (ρ.m * (sldOp ρ (unitaryTangent ρ B) * A + A * sldOp ρ (unitaryTangent ρ B))).trace =
      (ρ.m * (((c : ℝ) : ℂ) • A * A + A * ((c : ℝ) : ℂ) • A)).trace := by
    rw [hLc, hNc]
  have hEq' := congrArg Complex.re hEq
  rw [Matrix.mul_add, Matrix.trace_add, Matrix.mul_add, Matrix.trace_add] at hEq'
  simp only [Complex.add_re] at hEq'
  rw [weighted_re_comm ρ hA hNh] at hEq'
  have hLA : (ρ.m * (sldOp ρ (unitaryTangent ρ B) * A)).trace.re =
      (ρ.m * (A * sldOp ρ (unitaryTangent ρ B))).trace.re := weighted_re_comm ρ hLh hA
  rw [hLA] at hEq'
  have hLc' : (ρ.m * (sldOp ρ (unitaryTangent ρ B) * A)).trace.re =
      (ρ.m * (((c : ℝ) : ℂ) • A * A)).trace.re := by rw [hLA]; linarith
  have hNval : (ρ.m * (((c : ℝ) : ℂ) • A * A)).trace = ((c : ℝ) : ℂ) * (ρ.m * (A * A)).trace := by
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  have hident := comm_sld_identity ρ hA hB
  have hC : commExp ρ A B = -(((c : ℝ) : ℂ) * (ρ.m * (A * A)).trace).re := by
    rw [hident, hLc', hNval]
  refine ⟨hqfi, hmean, ?_⟩
  rw [hC, hqfi, genVar_eq_expC ρ hA, hmean]
  simp only [expC]
  have hcreal : (((c : ℝ) : ℂ) * (ρ.m * (A * A)).trace).re = c * (ρ.m * (A * A)).trace.re := by
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, himAA, mul_zero, sub_zero]
  rw [hcreal]
  ring

/-! ### Section 5: Concavity of the variance (Eq. 31) and Appendix A -/

private theorem weighted_sq_sum_ge_sq_sum {ι : Type} [Fintype ι] (p x : ι → ℝ)
    (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    (∑ k, p k * x k) ^ 2 ≤ ∑ k, p k * x k ^ 2 := by
  have hsum : ∑ k, p k * (x k - (∑ j, p j * x j)) ^ 2 =
      (∑ k, p k * x k ^ 2) - (∑ j, p j * x j) ^ 2 := by
    have hterm : ∀ k, p k * (x k - (∑ j, p j * x j)) ^ 2 =
        p k * x k ^ 2 - 2 * (∑ j, p j * x j) * (p k * x k) + p k * (∑ j, p j * x j) ^ 2 := by
      intro k; ring
    rw [Finset.sum_congr rfl (fun k _ => hterm k), Finset.sum_add_distrib,
      Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul, hp1, one_mul]
    ring
  have hnn : 0 ≤ ∑ k, p k * (x k - (∑ j, p j * x j)) ^ 2 :=
    Finset.sum_nonneg fun k _ => mul_nonneg (hp0 k) (sq_nonneg _)
  rw [hsum] at hnn
  linarith

/-- **Eq. (31) / Eq. (22) (right inequality)**: for any finite decomposition
`ϱ = ∑_k p_k ϱ_k` (`p_k ≥ 0`, `∑ p_k = 1`), `∑_k p_k (∆A)²_{ϱ_k} ≤ (∆A)²_ϱ`. -/
theorem genVar_deco_le_eq31 (ρ : MState d) {ι : Type} [Fintype ι] (p : ι → ℝ)
    (states : ι → MState d) (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1)
    (hmix : ∑ k, (p k : ℂ) • (states k).m = ρ.m) (A : Matrix d d ℂ) (hA : Aᴴ = A) :
    ∑ k, p k * genVar (states k) A ≤ genVar ρ A := by
  have hexp : ∀ X : Matrix d d ℂ, expC ρ X = ∑ k, p k * expC (states k) X := by
    intro X
    rw [expC, ← hmix, Matrix.sum_mul, Matrix.trace_sum]
    exact Finset.sum_congr rfl fun k _ => by
      rw [expC, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul]
  have hexp_re : ∀ X : Matrix d d ℂ, (expC ρ X).re = ∑ k, p k * (expC (states k) X).re := by
    intro X
    rw [hexp X]
    simp only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero]
  have hvar_k : ∀ k, genVar (states k) A = (expC (states k) (A * A)).re - (expC (states k) A).re ^ 2 :=
    fun k => genVar_eq_expC (states k) hA
  simp only [hvar_k]
  rw [genVar_eq_expC ρ hA, hexp_re (A * A), hexp_re A]
  have hsplit : ∑ k, p k * ((expC (states k) (A * A)).re - (expC (states k) A).re ^ 2) =
      (∑ k, p k * (expC (states k) (A * A)).re) - ∑ k, p k * (expC (states k) A).re ^ 2 := by
    simp only [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  have hj := weighted_sq_sum_ge_sq_sum p (fun k => (expC (states k) A).re) hp0 hp1
  linarith

/-- **Appendix A (Eq. 29 / Eq. 22)**: for nonnegative weights `p_k ≥ 0` and `a_k, b_k ≥ 0`,
`(∑_k p_k √(a_k b_k))² ≤ (∑_k p_k a_k)(∑_k p_k b_k)`. -/
theorem weighted_cs_sqrt_appendixA {ι : Type} [Fintype ι] (p a b : ι → ℝ) (hp : ∀ k, 0 ≤ p k)
    (ha : ∀ k, 0 ≤ a k) (hb : ∀ k, 0 ≤ b k) :
    (∑ k, p k * Real.sqrt (a k * b k)) ^ 2 ≤ (∑ k, p k * a k) * (∑ k, p k * b k) := by
  have huv : ∀ k, Real.sqrt (p k * a k) * Real.sqrt (p k * b k) = p k * Real.sqrt (a k * b k) := by
    intro k
    calc Real.sqrt (p k * a k) * Real.sqrt (p k * b k)
        = (Real.sqrt (p k) * Real.sqrt (a k)) * (Real.sqrt (p k) * Real.sqrt (b k)) := by
          rw [Real.sqrt_mul (hp k), Real.sqrt_mul (hp k)]
      _ = (Real.sqrt (p k) * Real.sqrt (p k)) * (Real.sqrt (a k) * Real.sqrt (b k)) := by ring
      _ = p k * Real.sqrt (a k * b k) := by
          rw [Real.mul_self_sqrt (hp k), Real.sqrt_mul (ha k)]
  have hu2 : ∀ k, Real.sqrt (p k * a k) ^ 2 = p k * a k := fun k => Real.sq_sqrt (mul_nonneg (hp k) (ha k))
  have hv2 : ∀ k, Real.sqrt (p k * b k) ^ 2 = p k * b k := fun k => Real.sq_sqrt (mul_nonneg (hp k) (hb k))
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι)
    (fun k => Real.sqrt (p k * a k)) (fun k => Real.sqrt (p k * b k))
  simp only [huv, hu2, hv2] at hcs
  exact hcs

/-! ### Section 6: Concave roof over decompositions (Eqs. 57–58, 63–65, 99–101) -/

/-- A finite mixed-state decomposition `ϱ = ∑_k p_k ϱ_k`. -/
structure Deco (d : Type) [Fintype d] [DecidableEq d] (ι : Type) [Fintype ι] (ρ : MState d) where
  prob : ι → ℝ
  state : ι → MState d
  prob_nonneg : ∀ k, 0 ≤ prob k
  prob_sum : ∑ k, prob k = 1
  mix : ∑ k, (prob k : ℂ) • (state k).m = ρ.m

/-- The trivial decomposition `p₁ = 1, ϱ₁ = ϱ` (Eq. 64). -/
def trivialDeco (ρ : MState d) : Deco d (Fin 1) ρ where
  prob := fun _ => 1
  state := fun _ => ρ
  prob_nonneg := fun _ => zero_le_one
  prob_sum := by simp
  mix := by simp

/-- **Eqs. (57)–(58): concave-roof improvement of Robertson–Schrödinger**:
For any finite decomposition `ϱ = ∑_k p_k ϱ_k` (Hermitian `A, B`),
`(∆A)²_ϱ(∆B)²_ϱ ≥ (1/4)(∑_k p_k L_{ϱ_k})²`. -/
theorem concave_roof_bound_eq57_eq58 {d : Type} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι]
    (ρ : MState d) (D : Deco d ι ρ) {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    (1 / 4 : ℝ) * (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 ≤ genVar ρ A * genVar ρ B := by
  have hAvar := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix A hA
  have hBvar := genVar_deco_le_eq31 ρ D.prob D.state D.prob_nonneg D.prob_sum D.mix B hB
  have ha : ∀ k, 0 ≤ genVar (D.state k) A := fun k => genVar_nonneg (D.state k) hA
  have hb : ∀ k, 0 ≤ genVar (D.state k) B := fun k => genVar_nonneg (D.state k) hB
  have hrs : ∀ k, rsBound (D.state k) A B ≤ 2 * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) :=
    fun k => rsBound_le_two_sqrt (D.state k) hA hB
  have hsum_le : (∑ k, D.prob k * rsBound (D.state k) A B) ≤
      2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) := by
    calc (∑ k, D.prob k * rsBound (D.state k) A B)
        ≤ ∑ k, D.prob k * (2 * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B)) :=
          Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hrs k) (D.prob_nonneg k)
      _ = 2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B) := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun k _ => by ring
  have hcs := weighted_cs_sqrt_appendixA D.prob (fun k => genVar (D.state k) A)
    (fun k => genVar (D.state k) B) D.prob_nonneg ha hb
  have hprod : (∑ k, D.prob k * genVar (D.state k) A) * (∑ k, D.prob k * genVar (D.state k) B) ≤
      genVar ρ A * genVar ρ B :=
    mul_le_mul hAvar hBvar (Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (hb k))
      (genVar_nonneg ρ hA)
  have hnn1 : 0 ≤ ∑ k, D.prob k * rsBound (D.state k) A B :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (rsBound_nonneg _ _ _)
  have hsquare : (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 ≤
      (2 * ∑ k, D.prob k * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B)) ^ 2 :=
    pow_le_pow_left₀ hnn1 hsum_le 2
  rw [mul_pow] at hsquare
  nlinarith [hcs, hprod]

/-- **Eq. (64)**: the trivial decomposition `p₁ = 1, ϱ₁ = ϱ` is admissible, and its bound
coincides with the Robertson–Schrödinger bound (23); hence the decomposition-optimized bound
(58) is never smaller than Eq. (23). -/
theorem concave_roof_ge_robertson_eq64 (ρ : MState d) {A B : Matrix d d ℂ} :
    ∑ k, (trivialDeco ρ).prob k * rsBound ((trivialDeco ρ).state k) A B = rsBound ρ A B := by
  simp [trivialDeco]

/-- **Eq. (63): equality criterion for Eq. (58)**. If a decomposition has constant variances
`(∆X)²_{ϱ_k} = (∆X)²_ϱ` for `X = A, B` and every component saturates Robertson–Schrödinger,
then Eq. (58) is an equality. -/
theorem concave_roof_eq_of_eq63 {d : Type} [Fintype d] [DecidableEq d] {ι : Type} [Fintype ι]
    (ρ : MState d) (D : Deco d ι ρ) {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B)
    (hvA : ∀ k, genVar (D.state k) A = genVar ρ A)
    (hvB : ∀ k, genVar (D.state k) B = genVar ρ B)
    (hsat : ∀ k, rsBound (D.state k) A B =
      2 * Real.sqrt (genVar (D.state k) A * genVar (D.state k) B)) :
    (1 / 4 : ℝ) * (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 = genVar ρ A * genVar ρ B := by
  have hsum : ∑ k, D.prob k * rsBound (D.state k) A B =
      2 * Real.sqrt (genVar ρ A * genVar ρ B) := by
    calc ∑ k, D.prob k * rsBound (D.state k) A B
        = ∑ k, D.prob k * (2 * Real.sqrt (genVar ρ A * genVar ρ B)) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hsat k, hvA k, hvB k]
      _ = 2 * Real.sqrt (genVar ρ A * genVar ρ B) := by rw [← Finset.sum_mul, D.prob_sum, one_mul]
  rw [hsum, mul_pow, Real.sq_sqrt (mul_nonneg (genVar_nonneg ρ hA) (genVar_nonneg ρ hB))]
  ring

/-- **Eqs. (99)–(101)**: for `α, β ≥ 0`, `α(∆A)² + β(∆B)² ≥ 2√(αβ)(∆A)(∆B) ≥ √(αβ) L_ϱ`, and
`α(∆A)² + β(∆B)² ≥ √(αβ) ∑_k p_k L_{ϱ_k}` for every finite decomposition `D`. -/
theorem weighted_sum_eq99_eq101 {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d)
    {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) {α β : ℝ} (hα : 0 ≤ α) (hβ : 0 ≤ β)
    {ι : Type} [Fintype ι] (D : Deco d ι ρ) :
    Real.sqrt (α * β) * (2 * Real.sqrt (genVar ρ A * genVar ρ B)) ≤ α * genVar ρ A + β * genVar ρ B ∧
      Real.sqrt (α * β) * rsBound ρ A B ≤ α * genVar ρ A + β * genVar ρ B ∧
      Real.sqrt (α * β) * (∑ k, D.prob k * rsBound (D.state k) A B) ≤
        α * genVar ρ A + β * genVar ρ B := by
  have hAvar : 0 ≤ genVar ρ A := genVar_nonneg ρ hA
  have hBvar : 0 ≤ genVar ρ B := genVar_nonneg ρ hB
  have hu := Real.sq_sqrt (mul_nonneg hα hAvar)
  have hv := Real.sq_sqrt (mul_nonneg hβ hBvar)
  have huv : Real.sqrt (α * genVar ρ A) * Real.sqrt (β * genVar ρ B) =
      Real.sqrt (α * β) * Real.sqrt (genVar ρ A * genVar ρ B) := by
    rw [Real.sqrt_mul hα, Real.sqrt_mul hβ, Real.sqrt_mul hα, Real.sqrt_mul hAvar]
    ring
  have hsq := sq_nonneg (Real.sqrt (α * genVar ρ A) - Real.sqrt (β * genVar ρ B))
  rw [sub_sq, hu, hv] at hsq
  have hsq' : 0 ≤ α * genVar ρ A -
      2 * (Real.sqrt (α * β) * Real.sqrt (genVar ρ A * genVar ρ B)) + β * genVar ρ B := by
    rw [← huv]
    nlinarith [hsq]
  have hnn : 0 ≤ Real.sqrt (α * β) := Real.sqrt_nonneg _
  have hRS := mul_le_mul_of_nonneg_left (rsBound_le_two_sqrt ρ hA hB) hnn
  have hnnS : 0 ≤ ∑ k, D.prob k * rsBound (D.state k) A B :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (rsBound_nonneg _ _ _)
  have hS := le_two_mul_of_quarter_sq_le hnnS (Real.sqrt_nonneg _)
    (show (1 / 4 : ℝ) * (∑ k, D.prob k * rsBound (D.state k) A B) ^ 2 ≤
        Real.sqrt (genVar ρ A * genVar ρ B) ^ 2 by
      rw [Real.sq_sqrt (mul_nonneg hAvar hBvar)]
      exact concave_roof_bound_eq57_eq58 ρ D hA hB)
  have hS' := mul_le_mul_of_nonneg_left hS hnn
  have h99 : Real.sqrt (α * β) * (2 * Real.sqrt (genVar ρ A * genVar ρ B)) ≤
      α * genVar ρ A + β * genVar ρ B := by linarith
  exact ⟨h99, by linarith, by linarith⟩

/-! ### Single-qubit states (Eqs. 59–65) -/

/-- Pauli matrix `σ_x`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]

/-- Pauli matrix `σ_y`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]

/-- Pauli matrix `σ_z`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauliX_herm : pauliXᴴ = pauliX := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

theorem pauliY_herm : pauliYᴴ = pauliY := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

theorem pauliZ_herm : pauliZᴴ = pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_sq : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliX_mul_pauliY : pauliX * pauliY = Complex.I • pauliZ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.smul_apply]

theorem pauliY_mul_pauliX : pauliY * pauliX = -(Complex.I • pauliZ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two, Matrix.neg_apply]

/-- The observable `B = cos α σ_x + sin α σ_y` (Eq. 59). -/
def Bmat (α : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (Real.cos α : ℂ) • pauliX + (Real.sin α : ℂ) • pauliY

theorem Bmat_herm (α : ℝ) : (Bmat α)ᴴ = Bmat α := by
  rw [Bmat, Matrix.conjTranspose_add, Matrix.conjTranspose_smul, Matrix.conjTranspose_smul,
    pauliX_herm, pauliY_herm]
  rw [Complex.star_def, Complex.conj_ofReal, Complex.conj_ofReal]

theorem Bmat_sq (α : ℝ) : Bmat α * Bmat α = 1 := by
  have hcs' : ((Real.cos α : ℂ)) ^ 2 + ((Real.sin α : ℂ)) ^ 2 = 1 :=
    by exact_mod_cast Real.cos_sq_add_sin_sq α
  calc Bmat α * Bmat α = (((Real.cos α : ℂ)) ^ 2 + ((Real.sin α : ℂ)) ^ 2) •
      (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        simp only [Bmat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
          smul_smul, pauliX_sq, pauliY_sq, pauliX_mul_pauliY, pauliY_mul_pauliX]
        module
    _ = 1 := by rw [hcs']; simp

/-- Pauli anticommutator: `{σ_x, B} = 2 cos α · 𝟙`. -/
theorem pauliX_anticommutator_Bmat (α : ℝ) :
    pauliX * Bmat α + Bmat α * pauliX = ((2 * Real.cos α : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have h : pauliX * Bmat α + Bmat α * pauliX =
      (2 * (Real.cos α : ℂ)) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    simp only [Bmat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pauliX_sq, pauliX_mul_pauliY, pauliY_mul_pauliX]
    module
  rw [h]
  congr 1
  push_cast
  ring

/-- Pauli commutator observable: `i[σ_x, B] = -2 sin α · σ_z`. -/
private theorem comm_scaling (s : ℝ) :
    Complex.I * (2 * (s : ℂ) * Complex.I) = ((-2 * s : ℝ) : ℂ) := by
  have hs : Complex.I * (2 * (s : ℂ) * Complex.I) = (2 * (s : ℂ)) * (Complex.I * Complex.I) := by
    ring
  rw [hs, Complex.I_mul_I, mul_neg, mul_one]
  push_cast
  ring

theorem pauliX_commutator_Bmat (α : ℝ) :
    Complex.I • (pauliX * Bmat α - Bmat α * pauliX) = ((-2 * Real.sin α : ℝ) : ℂ) • pauliZ := by
  have h : pauliX * Bmat α - Bmat α * pauliX = (2 * (Real.sin α : ℂ) * Complex.I) • pauliZ := by
    simp only [Bmat, Matrix.add_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
      pauliX_sq, pauliX_mul_pauliY, pauliY_mul_pauliX]
    module
  rw [h, smul_smul]
  congr 1
  exact comm_scaling (Real.sin α)

/-- Bloch-vector qubit density matrix `(1 + r·σ)/2`. -/
def blochMat (r₀ r₁ r₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![(1 + (r₂ : ℂ)) / 2, ((r₀ : ℂ) - (r₁ : ℂ) * Complex.I) / 2;
     ((r₀ : ℂ) + (r₁ : ℂ) * Complex.I) / 2, (1 - (r₂ : ℂ)) / 2]

theorem blochMat_herm (r₀ r₁ r₂ : ℝ) : (blochMat r₀ r₁ r₂)ᴴ = blochMat r₀ r₁ r₂ := by
  ext i j
  fin_cases i <;> fin_cases j
  all_goals simp [blochMat, Matrix.conjTranspose_apply]
  all_goals ring

/-- Convex combinations of Bloch matrices correspond to convex combinations of Bloch vectors. -/
theorem blochMat_combination (a b r₀ r₁ s t w : ℝ) (hab : a + b = 1) (hw : a * s + b * t = w) :
    ((a : ℝ) : ℂ) • blochMat r₀ r₁ s + ((b : ℝ) : ℂ) • blochMat r₀ r₁ t = blochMat r₀ r₁ w := by
  have hab' : ((a : ℝ) : ℂ) + ((b : ℝ) : ℂ) = 1 := by exact_mod_cast hab
  have hw' : ((a : ℝ) : ℂ) * ((s : ℝ) : ℂ) + ((b : ℝ) : ℂ) * ((t : ℝ) : ℂ) = ((w : ℝ) : ℂ) := by
    exact_mod_cast hw
  ext i j
  fin_cases i <;> fin_cases j <;> simp [blochMat, Matrix.add_apply]
  · linear_combination (1 / 2 : ℂ) * hab' + (1 / 2 : ℂ) * hw'
  · linear_combination (((r₀ : ℂ) - (r₁ : ℂ) * Complex.I) / 2) * hab'
  · linear_combination (((r₀ : ℂ) + (r₁ : ℂ) * Complex.I) / 2) * hab'
  · linear_combination (1 / 2 : ℂ) * hab' - (1 / 2 : ℂ) * hw'

theorem blochMat_psd {r₀ r₁ r₂ : ℝ} (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1) :
    (blochMat r₀ r₁ r₂).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨blochMat_herm r₀ r₁ r₂, fun x => ?_⟩
  have hquad : star x ⬝ᵥ blochMat r₀ r₁ r₂ *ᵥ x =
      star (x 0) * ((1 + (r₂ : ℂ)) / 2 * x 0 + ((r₀ : ℂ) - (r₁ : ℂ) * Complex.I) / 2 * x 1) +
      star (x 1) * (((r₀ : ℂ) + (r₁ : ℂ) * Complex.I) / 2 * x 0 + (1 - (r₂ : ℂ)) / 2 * x 1) := by
    simp [dotProduct, Matrix.mulVec, blochMat, Fin.sum_univ_two]
  rw [hquad]
  set a := (x 0).re
  set b := (x 0).im
  set c := (x 1).re
  set e := (x 1).im
  have him : (star (x 0) * ((1 + (r₂ : ℂ)) / 2 * x 0 + ((r₀ : ℂ) - (r₁ : ℂ) * Complex.I) / 2 * x 1) +
      star (x 1) * (((r₀ : ℂ) + (r₁ : ℂ) * Complex.I) / 2 * x 0 + (1 - (r₂ : ℂ)) / 2 * x 1)).im = 0 := by
    simp
    ring
  have hre_eq : (star (x 0) * ((1 + (r₂ : ℂ)) / 2 * x 0 + ((r₀ : ℂ) - (r₁ : ℂ) * Complex.I) / 2 * x 1) +
      star (x 1) * (((r₀ : ℂ) + (r₁ : ℂ) * Complex.I) / 2 * x 0 + (1 - (r₂ : ℂ)) / 2 * x 1)).re =
      (1 / 2 : ℝ) * ((a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) +
        (r₀ * (2 * (a * c + b * e)) + r₁ * (2 * (a * e - b * c)) +
          r₂ * ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2)))) := by
    simp [a, b, c, e]
    ring
  have hge : 0 ≤ (star (x 0) * ((1 + (r₂ : ℂ)) / 2 * x 0 + ((r₀ : ℂ) - (r₁ : ℂ) * Complex.I) / 2 * x 1) +
      star (x 1) * (((r₀ : ℂ) + (r₁ : ℂ) * Complex.I) / 2 * x 0 + (1 - (r₂ : ℂ)) / 2 * x 1)).re := by
    rw [hre_eq]
    have hid : (2 * (a * c + b * e)) ^ 2 + (2 * (a * e - b * c)) ^ 2 +
        ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2)) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) ^ 2 := by
      ring
    have hdot : (r₀ * (2 * (a * c + b * e)) + r₁ * (2 * (a * e - b * c)) +
        r₂ * ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2))) ^ 2 ≤
        (r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) ^ 2 := by
      nlinarith [sq_nonneg (r₀ * (2 * (a * e - b * c)) - r₁ * (2 * (a * c + b * e))),
        sq_nonneg (r₀ * ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2)) - r₂ * (2 * (a * c + b * e))),
        sq_nonneg (r₁ * ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2)) - r₂ * (2 * (a * e - b * c))),
        hid]
    have hcs : (r₀ * (2 * (a * c + b * e)) + r₁ * (2 * (a * e - b * c)) +
        r₂ * ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2))) ^ 2 ≤
        (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) ^ 2 :=
      hdot.trans (by nlinarith [sq_nonneg (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2)])
    have hsum_nn : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 := by positivity
    nlinarith [hcs, hsum_nn]
  exact Complex.nonneg_iff.mpr ⟨hge, him.symm⟩

/-- Qubit state with Bloch vector `(r₀, r₁, r₂)`. -/
def blochState (r₀ r₁ r₂ : ℝ) (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1) : MState (Fin 2) where
  M := ⟨blochMat r₀ r₁ r₂, blochMat_herm r₀ r₁ r₂⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact blochMat_psd hr
  tr := by
    change (blochMat r₀ r₁ r₂).trace.re = 1
    simp [Matrix.trace, Matrix.diag, blochMat, Fin.sum_univ_two]
    ring

/-- Expectation values of the Pauli matrices in a Bloch state: `⟨σ_j⟩ = r_j`. -/
theorem blochState_exp_pauli (r₀ r₁ r₂ : ℝ) (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1) :
    expC (blochState r₀ r₁ r₂ hr) pauliX = (r₀ : ℂ) ∧
      expC (blochState r₀ r₁ r₂ hr) pauliY = (r₁ : ℂ) ∧
      expC (blochState r₀ r₁ r₂ hr) pauliZ = (r₂ : ℂ) := by
  have hX : (blochMat r₀ r₁ r₂ * pauliX).trace = (r₀ : ℂ) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliX, blochMat]
    ring
  have hY : (blochMat r₀ r₁ r₂ * pauliY).trace = (r₁ : ℂ) := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliY, blochMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_zero, zero_add, add_zero]
    apply Complex.ext
    · simp
      ring
    · simp
  have hZ : (blochMat r₀ r₁ r₂ * pauliZ).trace = (r₂ : ℂ) := by
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, pauliZ, blochMat]
    ring
  exact ⟨hX, hY, hZ⟩

/-- Variance of `σ_x` in a Bloch state: `(∆σ_x)² = 1 - r_x²`. -/
theorem blochState_var_pauliX (r₀ r₁ r₂ : ℝ) (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1) :
    genVar (blochState r₀ r₁ r₂ hr) pauliX = 1 - r₀ ^ 2 := by
  rw [genVar_eq_expC _ pauliX_herm, pauliX_sq, expC_one, (blochState_exp_pauli r₀ r₁ r₂ hr).1,
    Complex.one_re, Complex.ofReal_re]

theorem blochState_exp_B (r₀ r₁ r₂ : ℝ) (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1) (α : ℝ) :
    expC (blochState r₀ r₁ r₂ hr) (Bmat α) = ((Real.cos α * r₀ + Real.sin α * r₁ : ℝ) : ℂ) := by
  rw [Bmat, expC_add, expC_smul, expC_smul, (blochState_exp_pauli r₀ r₁ r₂ hr).1,
    (blochState_exp_pauli r₀ r₁ r₂ hr).2.1]
  push_cast
  ring

/-- Variance of `B = cos α σ_x + sin α σ_y` in a Bloch state. -/
theorem blochState_var_B (r₀ r₁ r₂ : ℝ) (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1) (α : ℝ) :
    genVar (blochState r₀ r₁ r₂ hr) (Bmat α) = 1 - (Real.cos α * r₀ + Real.sin α * r₁) ^ 2 := by
  rw [genVar_eq_expC _ (Bmat_herm α), Bmat_sq, expC_one, blochState_exp_B, Complex.one_re,
    Complex.ofReal_re]

/-- **Eq. (60)**: for a Bloch state and the operators (59),
`(1/4)L² = [cos α (∆σ_x)² - sin α ⟨σ_x⟩⟨σ_y⟩]² + sin²α ⟨σ_z⟩²`,
where `(∆σ_x)² = 1 - r_x²`; the right-hand side reads
`[cos α (1 - r_x²) - sin α r_x r_y]² + sin²α r_z²`. -/
theorem blochState_rsBound_sq (r₀ r₁ r₂ : ℝ) (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1) (α : ℝ) :
    rsBound (blochState r₀ r₁ r₂ hr) pauliX (Bmat α) ^ 2 =
      4 * ((Real.cos α * (1 - r₀ ^ 2) - Real.sin α * r₀ * r₁) ^ 2 + Real.sin α ^ 2 * r₂ ^ 2) := by
  have hcomm : commExp (blochState r₀ r₁ r₂ hr) pauliX (Bmat α) = -(2 * Real.sin α * r₂) := by
    rw [commExp, pauliX_commutator_Bmat]
    change ((blochMat r₀ r₁ r₂ * (((-2 * Real.sin α : ℝ) : ℂ) • pauliZ)).trace).re = _
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      show (blochMat r₀ r₁ r₂ * pauliZ).trace = expC (blochState r₀ r₁ r₂ hr) pauliZ from rfl,
      (blochState_exp_pauli r₀ r₁ r₂ hr).2.2]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero]
    ring
  rw [rsBound_eq_eq24 (blochState r₀ r₁ r₂ hr) pauliX_herm (Bmat_herm α),
    Real.sq_sqrt (by positivity), pauliX_anticommutator_Bmat, expC_smul, expC_one, mul_one,
    (blochState_exp_pauli r₀ r₁ r₂ hr).1, blochState_exp_B, hcomm]
  simp only [Complex.ofReal_re]
  ring

/-- **Eq. (62)**: all pure qubit states saturate the Robertson–Schrödinger inequality (23) for
the operators (59): `(1/4)L_ψ² = (∆A)²_ψ(∆B)²_ψ`. -/
theorem pure_qubit_saturates_eq62 {r₀ r₁ r₂ : ℝ} (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1)
    (hpure : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 = 1) (α : ℝ) :
    rsBound (blochState r₀ r₁ r₂ hr) pauliX (Bmat α) ^ 2 =
      4 * genVar (blochState r₀ r₁ r₂ hr) pauliX * genVar (blochState r₀ r₁ r₂ hr) (Bmat α) := by
  rw [blochState_rsBound_sq r₀ r₁ r₂ hr α, blochState_var_pauliX r₀ r₁ r₂ hr,
    blochState_var_B r₀ r₁ r₂ hr α]
  have hc1 : (1 - r₀ ^ 2) * (Real.cos α ^ 2 + Real.sin α ^ 2 - 1) = 0 := by
    rw [Real.cos_sq_add_sin_sq α]; ring
  have hp1 : Real.sin α ^ 2 * (r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 - 1) = 0 := by rw [hpure]; ring
  nlinarith [hc1, hp1]

private theorem rsBound_eq_two_sqrt_of_sq {σ : MState d} {A B : Matrix d d ℂ} (hA : Aᴴ = A)
    (hB : Bᴴ = B) (h : rsBound σ A B ^ 2 = 4 * genVar σ A * genVar σ B) :
    rsBound σ A B = 2 * Real.sqrt (genVar σ A * genVar σ B) := by
  have hnn : 0 ≤ genVar σ A * genVar σ B := mul_nonneg (genVar_nonneg σ hA) (genVar_nonneg σ hB)
  calc rsBound σ A B = Real.sqrt (rsBound σ A B ^ 2) := (Real.sqrt_sq (rsBound_nonneg σ A B)).symm
    _ = Real.sqrt ((2 * Real.sqrt (genVar σ A * genVar σ B)) ^ 2) := by
        rw [h]
        congr 1
        rw [mul_pow, Real.sq_sqrt hnn]
        ring
    _ = 2 * Real.sqrt (genVar σ A * genVar σ B) := Real.sqrt_sq (by positivity)

/-- **Eqs. (63) + vertical-line decomposition**: every single-qubit mixed state saturates the
concave-roof inequality (58) for the operators (59). The decomposition is given by the two pure
states where the line through the Bloch vector parallel to the `z` axis meets the Bloch sphere. -/
theorem qubit_concave_roof_eq58 {r₀ r₁ r₂ : ℝ} (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1) (α : ℝ) :
    ∃ (ι : Type) (_ : Fintype ι) (D : Deco (Fin 2) ι (blochState r₀ r₁ r₂ hr)),
      (1 / 4 : ℝ) * (∑ k, D.prob k * rsBound (D.state k) pauliX (Bmat α)) ^ 2 =
        genVar (blochState r₀ r₁ r₂ hr) pauliX * genVar (blochState r₀ r₁ r₂ hr) (Bmat α) := by
  have hnn : 0 ≤ 1 - r₀ ^ 2 - r₁ ^ 2 := by nlinarith [sq_nonneg (r₂)]
  set z : ℝ := Real.sqrt (1 - r₀ ^ 2 - r₁ ^ 2)
  have hz0 : 0 ≤ z := Real.sqrt_nonneg _
  have hzsq : z ^ 2 = 1 - r₀ ^ 2 - r₁ ^ 2 := Real.sq_sqrt hnn
  have hz2 : r₂ ^ 2 ≤ z ^ 2 := by rw [hzsq]; nlinarith
  have habs : |r₂| ≤ z := (sq_le_sq₀ (abs_nonneg (r₂)) hz0).mp (by rw [sq_abs]; exact hz2)
  obtain ⟨hr2neg, hr2le⟩ := abs_le.mp habs
  have hpurez : r₀ ^ 2 + r₁ ^ 2 + z ^ 2 ≤ 1 := by rw [hzsq]; nlinarith
  have hpurez' : r₀ ^ 2 + r₁ ^ 2 + (-z) ^ 2 ≤ 1 := by simpa [sq] using hpurez
  have hzz : r₀ ^ 2 + r₁ ^ 2 + z ^ 2 = 1 := by rw [hzsq]; nlinarith
  have hzz' : r₀ ^ 2 + r₁ ^ 2 + (-z) ^ 2 = 1 := by simpa [sq] using hzz
  set pPos : ℝ := if z = 0 then 1 else (z + r₂) / (2 * z) with hpPos
  set pNeg : ℝ := if z = 0 then 0 else (z - r₂) / (2 * z) with hpNeg
  have hr2z0 : z = 0 → r₂ = 0 := by
    intro hz
    rw [hz] at hz2
    have hr2sq : r₂ ^ 2 ≤ 0 := by simpa using hz2
    exact sq_eq_zero_iff.mp (le_antisymm hr2sq (sq_nonneg _))
  have hpsum : pNeg + pPos = 1 := by
    rcases eq_or_ne z 0 with hz | hz
    · simp [hpPos, hpNeg, hz]
    · rw [hpPos, hpNeg, ite_eq_right hz, ite_eq_right hz]
      field_simp
      ring
  have hpdiff : pNeg * (-z) + pPos * z = r₂ := by
    rcases eq_or_ne z 0 with hz | hz
    · simp [hpPos, hpNeg, hz, hr2z0 hz]
    · rw [hpPos, hpNeg, ite_eq_right hz, ite_eq_right hz]
      field_simp
      ring
  have hp0 : ∀ k : Bool, 0 ≤ (if k then pPos else pNeg) := by
    intro k
    cases k
    · show 0 ≤ pNeg
      rcases eq_or_ne z 0 with hz | hz
      · simp [hpNeg, hz]
      · rw [hpNeg, ite_eq_right hz]
        exact div_nonneg (by linarith) (by linarith)
    · show 0 ≤ pPos
      rcases eq_or_ne z 0 with hz | hz
      · simp [hpPos, hz]
      · rw [hpPos, ite_eq_right hz]
        exact div_nonneg (by linarith) (by linarith)
  have hhp1 : ∑ k : Bool, (if k then pPos else pNeg) = 1 := by
    rw [Fintype.sum_bool, add_comm]
    exact hpsum
  have hhmix : ∑ k : Bool, ((if k then pPos else pNeg : ℝ) : ℂ) •
      (if k then blochState r₀ r₁ z hpurez else blochState r₀ r₁ (-z) hpurez').m =
      (blochState r₀ r₁ r₂ hr).m := by
    rw [Fintype.sum_bool]
    change ((pPos : ℝ) : ℂ) • blochMat r₀ r₁ z + ((pNeg : ℝ) : ℂ) • blochMat r₀ r₁ (-z) =
      blochMat r₀ r₁ r₂
    exact blochMat_combination pPos pNeg r₀ r₁ z (-z) r₂ (by rw [add_comm]; exact hpsum)
      (by rw [add_comm]; exact hpdiff)
  have hvarA : ∀ k : Bool,
      genVar (if k then blochState r₀ r₁ z hpurez else blochState r₀ r₁ (-z) hpurez') pauliX =
        genVar (blochState r₀ r₁ r₂ hr) pauliX := by
    intro k
    cases k
    · show genVar (blochState r₀ r₁ (-z) hpurez') pauliX = _
      rw [blochState_var_pauliX, blochState_var_pauliX]
    · show genVar (blochState r₀ r₁ z hpurez) pauliX = _
      rw [blochState_var_pauliX, blochState_var_pauliX]
  have hvarB : ∀ k : Bool,
      genVar (if k then blochState r₀ r₁ z hpurez else blochState r₀ r₁ (-z) hpurez') (Bmat α) =
        genVar (blochState r₀ r₁ r₂ hr) (Bmat α) := by
    intro k
    cases k
    · show genVar (blochState r₀ r₁ (-z) hpurez') (Bmat α) = _
      rw [blochState_var_B, blochState_var_B]
    · show genVar (blochState r₀ r₁ z hpurez) (Bmat α) = _
      rw [blochState_var_B, blochState_var_B]
  have hsat : ∀ k : Bool,
      rsBound (if k then blochState r₀ r₁ z hpurez else blochState r₀ r₁ (-z) hpurez') pauliX
        (Bmat α) = 2 * Real.sqrt
          (genVar (if k then blochState r₀ r₁ z hpurez else blochState r₀ r₁ (-z) hpurez') pauliX *
            genVar (if k then blochState r₀ r₁ z hpurez else blochState r₀ r₁ (-z) hpurez') (Bmat α)) := by
    intro k
    cases k
    · show rsBound (blochState r₀ r₁ (-z) hpurez') pauliX (Bmat α) = _
      exact rsBound_eq_two_sqrt_of_sq pauliX_herm (Bmat_herm α)
        (pure_qubit_saturates_eq62 hpurez' hzz' α)
    · show rsBound (blochState r₀ r₁ z hpurez) pauliX (Bmat α) = _
      exact rsBound_eq_two_sqrt_of_sq pauliX_herm (Bmat_herm α)
        (pure_qubit_saturates_eq62 hpurez hzz α)
  let D : Deco (Fin 2) Bool (blochState r₀ r₁ r₂ hr) :=
    ⟨fun k => if k then pPos else pNeg,
      fun k => if k then blochState r₀ r₁ z hpurez else blochState r₀ r₁ (-z) hpurez',
      hp0, hhp1, hhmix⟩
  exact ⟨Bool, inferInstance, D,
    concave_roof_eq_of_eq63 _ D pauliX_herm (Bmat_herm α) hvarA hvarB hsat⟩

/-- **Eq. (65)**: for the completely mixed state `ϱ = 𝟙/2` and the operators (59) with
`α = π/2` (`B = σ_y`), the Robertson–Schrödinger bound (23) vanishes while the
decomposition bound (58) is strictly positive:
`(1/4)L_ϱ² = 0 < 1 = (∆A)²(∆B)² = (1/4)(∑_k p_k L_k)²` with `∑_k p_k L_k = 2`. -/
theorem completely_mixed_separates_eq65 :
    genVar (blochState 0 0 0 (by norm_num)) pauliX *
        genVar (blochState 0 0 0 (by norm_num)) (Bmat (Real.pi / 2)) = 1 ∧
      rsBound (blochState 0 0 0 (by norm_num)) pauliX (Bmat (Real.pi / 2)) = 0 ∧
      ∃ (ι : Type) (_ : Fintype ι) (D : Deco (Fin 2) ι (blochState 0 0 0 (by norm_num))),
        ∑ k, D.prob k * rsBound (D.state k) pauliX (Bmat (Real.pi / 2)) = 2 := by
  have hvarX : genVar (blochState 0 0 0 (by norm_num)) pauliX = 1 := by
    rw [blochState_var_pauliX]
    norm_num
  have hvarB : genVar (blochState 0 0 0 (by norm_num)) (Bmat (Real.pi / 2)) = 1 := by
    rw [blochState_var_B]
    norm_num
  have hrs : rsBound (blochState 0 0 0 (by norm_num)) pauliX (Bmat (Real.pi / 2)) = 0 := by
    have h := blochState_rsBound_sq 0 0 0 (by norm_num) (Real.pi / 2)
    norm_num at h
    exact h
  obtain ⟨ι, hι, D, hD⟩ := qubit_concave_roof_eq58 (r₀ := 0) (r₁ := 0) (r₂ := 0) (by norm_num)
    (Real.pi / 2)
  rw [hvarX, hvarB] at hD
  have hnn : 0 ≤ ∑ k, D.prob k * rsBound (D.state k) pauliX (Bmat (Real.pi / 2)) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (D.prob_nonneg k) (rsBound_nonneg _ _ _)
  refine ⟨by rw [hvarX, hvarB, one_mul], hrs, ι, hι, D, ?_⟩
  have hSq : (∑ k, D.prob k * rsBound (D.state k) pauliX (Bmat (Real.pi / 2))) ^ 2 = (2 : ℝ) ^ 2 := by
    nlinarith [hD]
  exact le_antisymm ((sq_le_sq₀ hnn (zero_le_two)).mp hSq.le)
    ((sq_le_sq₀ (zero_le_two) hnn).mp hSq.ge)

end QatlibQuantumInformation.Papers.QFIVariance22

end
