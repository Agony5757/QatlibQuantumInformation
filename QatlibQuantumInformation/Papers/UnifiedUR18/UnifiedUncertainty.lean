module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumInfo.States.Mixed.MState

/-!
# A Unified and Strengthened Framework for the Uncertainty Relation

Formalizes X. Zheng, S.-Q. Ma, G.-F. Zhang, H. Fan, and W.-M. Liu,
*A Unified and Strengthened Framework for the Uncertainty Relation*,
arXiv:1803.08720v3 (2018).

## Main Results

- `genComm`, `genAntiComm`, `genComm_mul_I_herm`, `genAntiComm_herm`: Generalized commutator
  `[A, B]_G = Aᴴ B - Bᴴ A` and anticommutator `{A, B}_G = Aᴴ B + Bᴴ A` (Eq. (3)), which
  produce Hermitian observables `i[A, B]_G` and `{A, B}_G` even for non-Hermitian `A, B`.
- `unified_uncertainty_equality_eq4` & `unified_uncertainty_inequality_eq4`: Exact unified
  second-moment equality
  `⟨Aᴴ A⟩ ⟨Bᴴ B⟩ = |⟨[A, B]_G⟩|²/4 + |⟨{A, B}_G⟩|²/4 + ⟨Cᴴ C⟩ ⟨Bᴴ B⟩` (Eq. (4))
  valid for arbitrary (possibly non-Hermitian) operators on arbitrary mixed states `ρ`.
- `schrodinger_from_unified_eq1` & `maccone_pati_from_unified_eq2`: Exact unification of the
  product-form Schrödinger uncertainty relation (Eq. (1)) and the sum-form Maccone–Pati
  uncertainty relation (Eq. (2)) as special cases of Eq. (4).
- `gramMat_posSemidef_eq5`: Positivity `D ≥ 0` of the `N × N` operator Gram matrix
  `D(m, n) = ⟨A_mᴴ A_n⟩` (Eq. (5)).
- `infoOp_moment_bound_eq6` & `gramMat_sub_infoMat_posSemidef_eq7`: Single information-operator
  strengthening `⟨Fᴴ F⟩ ≥ (|⟨i[F, O]_G⟩|² + |⟨{F, O}_G⟩|²) / (4 ⟨Oᴴ O⟩)` (Eq. (6)) and
  matrix inequality `D ≥ V` (Eq. (7)).
- `two_infoOp_sum_ur_eq8` & `two_infoOp_sum_ur_eq8_saturation`: Strengthened two-information-operator
  sum uncertainty relation (Eq. (8)) and its exact saturation condition `R = λ₁ Ǎ + λ₂ B̌`
  with `|λ₁| = |λ₂| ≠ 0`.
- `bessel_gramMat_sub_sum_posSemidef`, `gramMat_eq_sum_infoMat_eq9`, and
  `orthogonal_infoOps_card_bound`: Monotone Bessel hierarchy `D ≥ ∑_{k=1}^K V_k`, exact
  matrix decomposition equality `D = ∑_{k=1}^r V_k` (Eq. (9)), and rank bounds `r ≤ d²`
  (and `r ≤ d` for pure states).
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace QatlibQuantumInformation.Papers.UnifiedUR18

open Matrix Complex
open scoped ComplexOrder

variable {d : Type} [Fintype d]

/-- **Eq. (3)**: Generalized commutator `[A, B]_G = Aᴴ B - Bᴴ A`. -/
def genComm (A B : Matrix d d ℂ) : Matrix d d ℂ :=
  Aᴴ * B - Bᴴ * A

/-- **Eq. (3)**: Generalized anticommutator `{A, B}_G = Aᴴ B + Bᴴ A`. -/
def genAntiComm (A B : Matrix d d ℂ) : Matrix d d ℂ :=
  Aᴴ * B + Bᴴ * A

theorem genComm_mul_I_herm (A B : Matrix d d ℂ) :
    (Complex.I • genComm A B)ᴴ = Complex.I • genComm A B := by
  simp only [genComm, Matrix.conjTranspose_smul, Matrix.conjTranspose_sub,
    Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Complex.star_def,
    Complex.conj_I, neg_smul, smul_sub]
  abel

theorem genAntiComm_herm (A B : Matrix d d ℂ) :
    (genAntiComm A B)ᴴ = genAntiComm A B := by
  simp only [genAntiComm, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, add_comm]

theorem genComm_of_herm {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    genComm A B = A * B - B * A := by
  simp [genComm, hA, hB]

theorem genAntiComm_of_herm {A B : Matrix d d ℂ} (hA : Aᴴ = A) (hB : Bᴴ = B) :
    genAntiComm A B = A * B + B * A := by
  simp [genAntiComm, hA, hB]

variable [DecidableEq d]

/-- Complex expectation value `⟨X⟩_ρ = Tr(ρ X)`. -/
def expVal (ρ : MState d) (X : Matrix d d ℂ) : ℂ :=
  (ρ.m * X).trace

/-- State-induced sesquilinear form `⟨A, B⟩_ρ = Tr(ρ Aᴴ B)` (linear in `B`, conjugate-linear
in `A`). -/
def gInner (ρ : MState d) (A B : Matrix d d ℂ) : ℂ :=
  (ρ.m * (Aᴴ * B)).trace

/-- Second-order origin moment `⟨Aᴴ A⟩_ρ = Re Tr(ρ Aᴴ A)`. -/
def secondMoment (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  (gInner ρ A A).re

/-- Centered operator `Ǎ = A - ⟨A⟩_ρ I`. -/
def centeredOp (ρ : MState d) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  A - expVal ρ A • (1 : Matrix d d ℂ)

/-- Variance `Δ_ρ(A)² = ⟨Ǎᴴ Ǎ⟩_ρ` (footnote [40], valid for both Hermitian and non-Hermitian
operators). -/
def opVar (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  secondMoment ρ (centeredOp ρ A)

/-- Helper: trace of the product of two PSD matrices has nonnegative real part and zero
imaginary part. -/
theorem trace_mul_psd_nonneg_and_im_zero (P Q : Matrix d d ℂ)
    (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace.re ∧ (P * Q).trace.im = 0 := by
  have hPe : P.IsHermitian := hP.isHermitian
  let U := (hPe.eigenvectorUnitary : Matrix d d ℂ)
  have hPspec : P = U * Matrix.diagonal (RCLike.ofReal ∘ hPe.eigenvalues) * Uᴴ :=
    hPe.spectral_theorem
  have htr : (P * Q).trace =
      ∑ i : d, ((hPe.eigenvalues i : ℝ) : ℂ) * (Uᴴ * Q * U) i i := by
    conv_lhs => rw [hPspec]
    rw [Matrix.mul_assoc U, Matrix.mul_assoc U, Matrix.trace_mul_comm U,
      Matrix.mul_assoc (Matrix.diagonal _), Matrix.mul_assoc (Matrix.diagonal _)]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.diagonal_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hj; simp [Ne.symm hj]
    · simp
  have hQconj : (Uᴴ * Q * U).PosSemidef := hQ.conjTranspose_mul_mul_same U
  have hdiag : ∀ i : d, 0 ≤ ((Uᴴ * Q * U) i i).re ∧ ((Uᴴ * Q * U) i i).im = 0 := by
    intro i
    have hv := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hQconj).2 (Pi.single i 1)
    have heq : star (Pi.single i (1 : ℂ)) ⬝ᵥ (Uᴴ * Q * U).mulVec (Pi.single i 1) =
        (Uᴴ * Q * U) i i := by
      simp [dotProduct, Matrix.mulVec, Pi.single_apply]
    rw [heq, RCLike.nonneg_iff] at hv
    exact ⟨hv.1, hv.2⟩
  have hlam : ∀ i : d, 0 ≤ hPe.eigenvalues i := hP.eigenvalues_nonneg
  rw [htr]
  constructor
  · rw [Complex.re_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    exact mul_nonneg (hlam i) (hdiag i).1
  · rw [Complex.im_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [(hdiag i).2, mul_zero]

theorem gInner_self_im_zero (ρ : MState d) (A : Matrix d d ℂ) :
    (gInner ρ A A).im = 0 := by
  classical
  exact (trace_mul_psd_nonneg_and_im_zero ρ.m (Aᴴ * A) ρ.psd
    (Matrix.posSemidef_conjTranspose_mul_self A)).2

theorem gInner_self_eq_ofReal (ρ : MState d) (A : Matrix d d ℂ) :
    gInner ρ A A = (secondMoment ρ A : ℂ) := by
  apply Complex.ext
  · rfl
  · simp [gInner_self_im_zero]

theorem secondMoment_nonneg (ρ : MState d) (A : Matrix d d ℂ) :
    0 ≤ secondMoment ρ A := by
  classical
  exact (trace_mul_psd_nonneg_and_im_zero ρ.m (Aᴴ * A) ρ.psd
    (Matrix.posSemidef_conjTranspose_mul_self A)).1

theorem gInner_conj_symm (ρ : MState d) (A B : Matrix d d ℂ) :
    gInner ρ B A = star (gInner ρ A B) := by
  unfold gInner
  have hρh : ρ.mᴴ = ρ.m := ρ.psd.isHermitian.eq
  have hstar : star (ρ.m * (Aᴴ * B)).trace = ((ρ.m * (Aᴴ * B))ᴴ).trace := by
    rw [Matrix.trace_conjTranspose]
  rw [hstar, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose, hρh, Matrix.trace_mul_comm, Matrix.mul_assoc]

theorem gInner_add_left (ρ : MState d) (A₁ A₂ B : Matrix d d ℂ) :
    gInner ρ (A₁ + A₂) B = gInner ρ A₁ B + gInner ρ A₂ B := by
  simp [gInner, Matrix.conjTranspose_add, Matrix.add_mul, Matrix.mul_add, Matrix.trace_add]

theorem gInner_add_right (ρ : MState d) (A B₁ B₂ : Matrix d d ℂ) :
    gInner ρ A (B₁ + B₂) = gInner ρ A B₁ + gInner ρ A B₂ := by
  simp [gInner, Matrix.mul_add, Matrix.trace_add]

theorem gInner_sub_left (ρ : MState d) (A₁ A₂ B : Matrix d d ℂ) :
    gInner ρ (A₁ - A₂) B = gInner ρ A₁ B - gInner ρ A₂ B := by
  simp [gInner, Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub]

theorem gInner_sub_right (ρ : MState d) (A B₁ B₂ : Matrix d d ℂ) :
    gInner ρ A (B₁ - B₂) = gInner ρ A B₁ - gInner ρ A B₂ := by
  simp [gInner, Matrix.mul_sub, Matrix.trace_sub]

theorem gInner_smul_left (ρ : MState d) (c : ℂ) (A B : Matrix d d ℂ) :
    gInner ρ (c • A) B = star c * gInner ρ A B := by
  simp [gInner, Matrix.conjTranspose_smul, Matrix.trace_smul]

theorem gInner_smul_right (ρ : MState d) (c : ℂ) (A B : Matrix d d ℂ) :
    gInner ρ A (c • B) = c * gInner ρ A B := by
  simp [gInner, Matrix.trace_smul]

theorem gInner_sum_left {ι : Type*} (s : Finset ι) (ρ : MState d)
    (f : ι → Matrix d d ℂ) (B : Matrix d d ℂ) :
    gInner ρ (∑ i ∈ s, f i) B = ∑ i ∈ s, gInner ρ (f i) B := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, gInner_add_left, ih, Finset.sum_insert ha]

theorem gInner_sum_right {ι : Type*} (s : Finset ι) (ρ : MState d)
    (A : Matrix d d ℂ) (f : ι → Matrix d d ℂ) :
    gInner ρ A (∑ i ∈ s, f i) = ∑ i ∈ s, gInner ρ A (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [gInner]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, gInner_add_right, ih, Finset.sum_insert ha]

/-- Relating generalized commutator/anticommutator expectations to the sesquilinear form
`gInner ρ A B`. -/
theorem norm_sq_genComm_add_genAntiComm (ρ : MState d) (A B : Matrix d d ℂ) :
    ‖expVal ρ (genComm A B)‖ ^ 2 / 4 + ‖expVal ρ (genAntiComm A B)‖ ^ 2 / 4 =
      ‖gInner ρ A B‖ ^ 2 := by
  have hc : expVal ρ (genComm A B) = gInner ρ A B - star (gInner ρ A B) := by
    rw [← gInner_conj_symm]
    simp [expVal, genComm, gInner, Matrix.mul_sub, Matrix.trace_sub]
  have ha : expVal ρ (genAntiComm A B) = gInner ρ A B + star (gInner ρ A B) := by
    rw [← gInner_conj_symm]
    simp [expVal, genAntiComm, gInner, Matrix.mul_add, Matrix.trace_add]
  rw [hc, ha]
  set z : ℂ := gInner ρ A B
  have h1 : z - star z = Complex.I * ((2 * z.im : ℝ) : ℂ) := by
    apply Complex.ext
    · simp
    · simp; ring
  have h2 : z + star z = ((2 * z.re : ℝ) : ℂ) := by
    apply Complex.ext
    · simp; ring
    · simp
  rw [h1, h2, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, ← Complex.normSq_eq_norm_sq,
    Complex.normSq_apply]
  ring

/-!
## Section 1: Unified Uncertainty Relation (Eq. (4)) and Unification of Eqs. (1) & (2)
-/

/-- **Eq. (4) (Unified Uncertainty Equality)**:
For any finite-dimensional state `ρ` and any operators `A, B : Matrix d d ℂ` with
`⟨Bᴴ B⟩_ρ > 0`, letting `C = A - (⟨Bᴴ A⟩_ρ / ⟨Bᴴ B⟩_ρ) B`, we have the exact identity
`⟨Aᴴ A⟩_ρ ⟨Bᴴ B⟩_ρ = |⟨[A, B]_G⟩_ρ|² / 4 + |⟨{A, B}_G⟩_ρ|² / 4 + ⟨Cᴴ C⟩_ρ ⟨Bᴴ B⟩_ρ`,
with nonnegative remainder `⟨Cᴴ C⟩_ρ ⟨Bᴴ B⟩_ρ ≥ 0`. -/
theorem unified_uncertainty_equality_eq4 (ρ : MState d) (A B : Matrix d d ℂ)
    (hB : 0 < secondMoment ρ B) :
    let C := A - (gInner ρ B A / (secondMoment ρ B : ℂ)) • B
    secondMoment ρ A * secondMoment ρ B =
      ‖expVal ρ (genComm A B)‖ ^ 2 / 4 + ‖expVal ρ (genAntiComm A B)‖ ^ 2 / 4 +
        secondMoment ρ C * secondMoment ρ B ∧
    0 ≤ secondMoment ρ C * secondMoment ρ B := by
  dsimp only
  set β : ℝ := secondMoment ρ B
  have hβne : (β : ℂ) ≠ 0 := by exact_mod_cast hB.ne'
  set z : ℂ := gInner ρ A B
  set c : ℂ := star z / (β : ℂ)
  have hc_eq : gInner ρ B A / (β : ℂ) = c := by rw [gInner_conj_symm]
  rw [hc_eq]
  set C : Matrix d d ℂ := A - c • B
  have hnorm : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
  have hCC : gInner ρ C C =
      (secondMoment ρ A : ℂ) - ((‖z‖ ^ 2 / β : ℝ) : ℂ) := by
    rw [gInner_sub_left, gInner_sub_right, gInner_sub_right, gInner_smul_left,
      gInner_smul_right, gInner_smul_left, gInner_smul_right, gInner_self_eq_ofReal,
      gInner_self_eq_ofReal, gInner_conj_symm ρ A B]
    have hstar_c : star c = z / (β : ℂ) := by
      rw [show star c = star (star z) / star (β : ℂ) from star_div₀ _ _, star_star]
      simp
    rw [hstar_c]
    change (secondMoment ρ A : ℂ) - (star z / (β : ℂ)) * z -
        ((z / (β : ℂ)) * star z - (z / (β : ℂ)) * ((star z / (β : ℂ)) * (β : ℂ))) =
        (secondMoment ρ A : ℂ) - ((‖z‖ ^ 2 / β : ℝ) : ℂ)
    rw [Complex.ofReal_div]
    field_simp [hβne]
    linear_combination -hnorm
  have hCC_re : secondMoment ρ C = secondMoment ρ A - ‖z‖ ^ 2 / β := by
    change (gInner ρ C C).re = secondMoment ρ A - ‖z‖ ^ 2 / β
    rw [hCC, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
  rw [norm_sq_genComm_add_genAntiComm]
  constructor
  · rw [hCC_re]
    field_simp [hB.ne']
    ring
  · exact mul_nonneg (secondMoment_nonneg ρ C) hB.le

/-- **Eq. (4) (Unified Uncertainty Inequality — unconditional, no `⟨Bᴴ B⟩ > 0` hypothesis)**:
`⟨Aᴴ A⟩_ρ ⟨Bᴴ B⟩_ρ ≥ |⟨[A, B]_G⟩_ρ|² / 4 + |⟨{A, B}_G⟩_ρ|² / 4` for all operators `A, B`
and all mixed states `ρ`. -/
theorem unified_uncertainty_inequality_eq4 (ρ : MState d) (A B : Matrix d d ℂ) :
    ‖expVal ρ (genComm A B)‖ ^ 2 / 4 + ‖expVal ρ (genAntiComm A B)‖ ^ 2 / 4 ≤
      secondMoment ρ A * secondMoment ρ B := by
  by_cases hB : 0 < secondMoment ρ B
  · obtain ⟨heq, hrem⟩ := unified_uncertainty_equality_eq4 ρ A B hB
    linarith
  · have hB0 : secondMoment ρ B = 0 := le_antisymm (not_lt.mp hB) (secondMoment_nonneg ρ B)
    rw [norm_sq_genComm_add_genAntiComm, hB0, mul_zero]
    have hz : gInner ρ A B = 0 := by
      by_contra hne
      set z : ℂ := gInner ρ A B
      have hpos : 0 < ‖z‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
      let t : ℝ := (secondMoment ρ A + 1) / (2 * ‖z‖ ^ 2)
      have hnn := secondMoment_nonneg ρ (A - ((t : ℂ) * star z) • B)
      have hnorm : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      have hexp : gInner ρ (A - ((t : ℂ) * star z) • B) (A - ((t : ℂ) * star z) • B) =
          (secondMoment ρ A : ℂ) - ((2 * t * ‖z‖ ^ 2 : ℝ) : ℂ) := by
        rw [gInner_sub_left, gInner_sub_right, gInner_sub_right, gInner_smul_left,
          gInner_smul_right, gInner_smul_left, gInner_smul_right, gInner_self_eq_ofReal,
          gInner_self_eq_ofReal, hB0, gInner_conj_symm ρ A B]
        rw [star_mul', star_star]
        have hst : star (t : ℂ) = (t : ℂ) := by simp
        rw [hst, Complex.ofReal_zero, mul_zero, mul_zero, sub_zero]
        change (secondMoment ρ A : ℂ) - (t : ℂ) * star z * z -
            (t : ℂ) * z * star z = (secondMoment ρ A : ℂ) - ((2 * t * ‖z‖ ^ 2 : ℝ) : ℂ)
        rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
        linear_combination (-2 * (t : ℂ)) * hnorm
      have hre : secondMoment ρ (A - ((t : ℂ) * star z) • B) =
          secondMoment ρ A - 2 * t * ‖z‖ ^ 2 := by
        change (gInner ρ (A - ((t : ℂ) * star z) • B) (A - ((t : ℂ) * star z) • B)).re = _
        rw [hexp, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_re]
      rw [hre] at hnn
      have hval : 2 * t * ‖z‖ ^ 2 = secondMoment ρ A + 1 := by
        dsimp [t]; field_simp [hpos.ne']
      linarith
    rw [hz, norm_zero, zero_pow (by norm_num)]

/-- **Unification 1 — Eq. (1) (Schrödinger Uncertainty Relation from Eq. (4))**:
Replacing `A, B` by centered Hermitian operators `Ǎ, B̌` in Eq. (4) recovers the product-form
Schrödinger uncertainty relation
`ΔA² ΔB² ≥ |⟨[A, B]⟩|² / 4 + |⟨{Ǎ, B̌}⟩|² / 4`. -/
theorem schrodinger_from_unified_eq1 (ρ : MState d) (A B : Matrix d d ℂ)
    (hA : Aᴴ = A) (hB : Bᴴ = B) :
    ‖expVal ρ (A * B - B * A)‖ ^ 2 / 4 +
      ‖expVal ρ (centeredOp ρ A * centeredOp ρ B + centeredOp ρ B * centeredOp ρ A)‖ ^ 2 / 4 ≤
      opVar ρ A * opVar ρ B := by
  have hρh : ρ.mᴴ = ρ.m := ρ.psd.isHermitian.eq
  have hA_im : (expVal ρ A).im = 0 := by
    have hstar : star (expVal ρ A) = expVal ρ A := by
      unfold expVal
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hρh,
        Matrix.trace_mul_comm]
    have him := congrArg Complex.im hstar
    simp at him; linarith
  have hB_im : (expVal ρ B).im = 0 := by
    have hstar : star (expVal ρ B) = expVal ρ B := by
      unfold expVal
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB, hρh,
        Matrix.trace_mul_comm]
    have him := congrArg Complex.im hstar
    simp at him; linarith
  have hAc : (centeredOp ρ A)ᴴ = centeredOp ρ A := by
    simp only [centeredOp, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA]
    congr 1
    apply congrArg (· • (1 : Matrix d d ℂ))
    apply Complex.ext <;> simp [hA_im]
  have hBc : (centeredOp ρ B)ᴴ = centeredOp ρ B := by
    simp only [centeredOp, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hB]
    congr 1
    apply congrArg (· • (1 : Matrix d d ℂ))
    apply Complex.ext <;> simp [hB_im]
  have hcomm : genComm (centeredOp ρ A) (centeredOp ρ B) = A * B - B * A := by
    rw [genComm_of_herm hAc hBc]
    simp only [centeredOp, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_sub]
    rw [smul_comm (expVal ρ A) (expVal ρ B)]
    abel
  have hanti : genAntiComm (centeredOp ρ A) (centeredOp ρ B) =
      centeredOp ρ A * centeredOp ρ B + centeredOp ρ B * centeredOp ρ A :=
    genAntiComm_of_herm hAc hBc
  have h := unified_uncertainty_inequality_eq4 ρ (centeredOp ρ A) (centeredOp ρ B)
  rwa [hcomm, hanti] at h

/-- Rank-1 outer product `|u⟩⟨v|` on `d → ℂ`. -/
def ketBra (u v : d → ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j => u i * star (v j)

omit [DecidableEq d] in
/-- Positive semidefiniteness of the rank-1 outer product `|ψ⟩⟨ψ|`. -/
theorem ketBra_posSemidef (ψ : d → ℂ) : (ketBra ψ ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    ext i j
    change star (ψ j * star (ψ i)) = ψ i * star (ψ j)
    rw [star_mul', star_star, mul_comm], fun w => ?_⟩
  have heq : star w ⬝ᵥ (ketBra ψ ψ).mulVec w =
      ((‖∑ i : d, star (ψ i) * w i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, ketBra, Matrix.of_apply]
    have hfac : (∑ i : d, star (w i) * ∑ j : d, ψ i * star (ψ j) * w j) =
        star (∑ i : d, star (ψ i) * w i) * (∑ j : d, star (ψ j) * w j) := by
      rw [star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [star_mul', star_star, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => by ring
    rw [hfac, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  rw [heq, RCLike.nonneg_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sq_nonneg _, trivial⟩

noncomputable def pureState (ψ : d → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1) : MState d where
  M := ⟨ketBra ψ ψ, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact (ketBra_posSemidef ψ).isHermitian.eq⟩
  nonneg := HermitianMat.zero_le_iff.mpr (ketBra_posSemidef ψ)
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (ketBra ψ ψ).trace.re = 1
    have htr : (ketBra ψ ψ).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag_apply, ketBra, Matrix.of_apply]
      have : (∑ i : d, ψ i * star (ψ i)) = star ψ ⬝ᵥ ψ := by
        simp only [dotProduct, Pi.star_apply]
        refine Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [this, hψ]
    rw [htr, Complex.one_re]

/-- **Unification 2 — Eq. (2) (Maccone–Pati Sum Uncertainty Relation from Eq. (4))**:
On any pure state `ρ = |ψ⟩⟨ψ|` and any orthogonal unit state `|ψ⊥⟩` (`⟨ψ|ψ⊥⟩ = 0`),
substituting the non-Hermitian operators `A'' = Ǎ - s • i B̌` (`s ∈ {+1, -1}`) and
`B' = |ψ⊥⟩⟨ψ|` into Eq. (4) yields
`ΔA² + ΔB² ≥ |⟨ψ | (A + s i B) | ψ⊥⟩|² + s * (i ⟨[A, B]⟩).re`. -/
theorem maccone_pati_from_unified_eq2 (ψ ψPerp : d → ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hPerp : star ψPerp ⬝ᵥ ψPerp = 1)
    (horth : star ψ ⬝ᵥ ψPerp = 0)
    (A B : Matrix d d ℂ) (hA : Aᴴ = A) (hB : Bᴴ = B)
    (s : ℝ) (hs : s ^ 2 = 1) :
    let ρ := pureState ψ hψ
    ‖star ψ ⬝ᵥ (A + ((s : ℂ) * Complex.I) • B).mulVec ψPerp‖ ^ 2 +
      s * (Complex.I * expVal ρ (A * B - B * A)).re ≤
      opVar ρ A + opVar ρ B := by
  set ρ := pureState ψ hψ
  have hρh : ρ.mᴴ = ρ.m := ρ.psd.isHermitian.eq
  have htr_pure : ∀ X : Matrix d d ℂ, (ρ.m * X).trace = star ψ ⬝ᵥ X.mulVec ψ := by
    intro X
    change (ketBra ψ ψ * X).trace = star ψ ⬝ᵥ X.mulVec ψ
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
      Pi.star_apply, ketBra, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  have hA_im : (expVal ρ A).im = 0 := by
    have hstar : star (expVal ρ A) = expVal ρ A := by
      unfold expVal
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA, hρh,
        Matrix.trace_mul_comm]
    have him := congrArg Complex.im hstar
    simp at him; linarith
  have hB_im : (expVal ρ B).im = 0 := by
    have hstar : star (expVal ρ B) = expVal ρ B := by
      unfold expVal
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hB, hρh,
        Matrix.trace_mul_comm]
    have him := congrArg Complex.im hstar
    simp at him; linarith
  have hAc : (centeredOp ρ A)ᴴ = centeredOp ρ A := by
    simp only [centeredOp, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hA]
    congr 1; apply congrArg (· • (1 : Matrix d d ℂ))
    apply Complex.ext <;> simp [hA_im]
  have hBc : (centeredOp ρ B)ᴴ = centeredOp ρ B := by
    simp only [centeredOp, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
      Matrix.conjTranspose_one, hB]
    congr 1; apply congrArg (· • (1 : Matrix d d ℂ))
    apply Complex.ext <;> simp [hB_im]
  let A'' : Matrix d d ℂ := centeredOp ρ A + (((-s : ℝ) : ℂ) * Complex.I) • centeredOp ρ B
  let B' : Matrix d d ℂ := ketBra ψPerp ψ
  have hB'mom : secondMoment ρ B' = 1 := by
    unfold secondMoment gInner
    rw [htr_pure]
    have hB'vec : B'.mulVec ψ = ψPerp := by
      ext i
      simp only [Matrix.mulVec, dotProduct, B', ketBra, Matrix.of_apply]
      calc (∑ j, ψPerp i * star (ψ j) * ψ j)
          = ψPerp i * (star ψ ⬝ᵥ ψ) := by
            simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ψPerp i := by rw [hψ, mul_one]
    have hB'hvec : B'ᴴ.mulVec ψPerp = ψ := by
      ext i
      simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, B', ketBra,
        Matrix.of_apply, star_mul', star_star]
      calc (∑ j, star (ψPerp j) * ψ i * ψPerp j)
          = ψ i * (star ψPerp ⬝ᵥ ψPerp) := by
            simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ψ i := by rw [hPerp, mul_one]
    rw [← Matrix.mulVec_mulVec, hB'vec, hB'hvec, hψ]
    simp
  have hA''mom : secondMoment ρ A'' =
      opVar ρ A + opVar ρ B - s * (Complex.I * expVal ρ (A * B - B * A)).re := by
    unfold secondMoment opVar secondMoment
    have hAB : gInner ρ A'' A'' =
        gInner ρ (centeredOp ρ A) (centeredOp ρ A) +
        ((s ^ 2 : ℝ) : ℂ) * gInner ρ (centeredOp ρ B) (centeredOp ρ B) -
        ((s : ℂ) * Complex.I) * (gInner ρ (centeredOp ρ A) (centeredOp ρ B) -
          gInner ρ (centeredOp ρ B) (centeredOp ρ A)) := by
      simp only [A'', gInner_add_left, gInner_add_right, gInner_smul_left, gInner_smul_right,
        star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
      linear_combination (-(s : ℂ) ^ 2 * gInner ρ (centeredOp ρ B) (centeredOp ρ B)) * hI2
    have hcomm_c : gInner ρ (centeredOp ρ A) (centeredOp ρ B) -
        gInner ρ (centeredOp ρ B) (centeredOp ρ A) = expVal ρ (A * B - B * A) := by
      have h1 : gInner ρ (centeredOp ρ A) (centeredOp ρ B) -
          gInner ρ (centeredOp ρ B) (centeredOp ρ A) =
          expVal ρ (genComm (centeredOp ρ A) (centeredOp ρ B)) := by
        simp [expVal, genComm, gInner, Matrix.mul_sub, Matrix.trace_sub]
      rw [h1, genComm_of_herm hAc hBc]
      congr 1
      simp only [centeredOp, Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, smul_sub]
      rw [smul_comm (expVal ρ A) (expVal ρ B)]
      abel
    rw [hAB, hs, hcomm_c]
    simp [Complex.ofReal_one, mul_assoc]
  have hinner : gInner ρ A'' B' = star ψ ⬝ᵥ (A + ((s : ℂ) * Complex.I) • B).mulVec ψPerp := by
    unfold gInner
    rw [htr_pure]
    have hA''h : A''ᴴ = centeredOp ρ A + ((s : ℂ) * Complex.I) • centeredOp ρ B := by
      simp only [A'', Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hAc, hBc,
        star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
      push_cast
      congr 1; congr 1; ring
    have hB'vec : B'.mulVec ψ = ψPerp := by
      ext i
      simp only [Matrix.mulVec, dotProduct, B', ketBra, Matrix.of_apply]
      calc (∑ j, ψPerp i * star (ψ j) * ψ j)
          = ψPerp i * (star ψ ⬝ᵥ ψ) := by
            simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = ψPerp i := by rw [hψ, mul_one]
    rw [← Matrix.mulVec_mulVec, hB'vec, hA''h]
    simp only [centeredOp, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec,
      Matrix.one_mulVec, dotProduct_add, dotProduct_sub, dotProduct_smul, smul_eq_mul,
      horth, mul_zero, sub_zero]
  have hu := unified_uncertainty_inequality_eq4 ρ A'' B'
  rw [norm_sq_genComm_add_genAntiComm, hinner, hB'mom, mul_one, hA''mom] at hu
  linarith

/-!
## Section 2: Gram Matrix Positivity (Eq. (5)) and Information Operators (Eqs. (6)–(9))
-/

/-- **Eq. (5)**: The `N × N` operator Gram matrix `D(m, n) = ⟨A_mᴴ A_n⟩_ρ`. -/
def gramMat {N : ℕ} (ρ : MState d) (As : Fin N → Matrix d d ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n => gInner ρ (As m) (As n)

/-- **Eq. (5) (`D ≥ 0`)**: For any `N` arbitrary (possibly non-Hermitian) operators `As` and any
state `ρ`, the Gram matrix `D` is positive semidefinite. -/
theorem gramMat_posSemidef_eq5 {N : ℕ} (ρ : MState d) (As : Fin N → Matrix d d ℂ) :
    (gramMat ρ As).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    ext m n
    simp only [Matrix.conjTranspose_apply, gramMat, Matrix.of_apply]
    exact (gInner_conj_symm ρ (As n) (As m)).symm, fun x => ?_⟩
  let F : Matrix d d ℂ := ∑ n : Fin N, x n • As n
  have heq : star x ⬝ᵥ (gramMat ρ As).mulVec x = gInner ρ F F := by
    rw [show gInner ρ F F = ∑ m : Fin N, ∑ n : Fin N, star (x m) * (x n * gInner ρ (As m) (As n)) by
      dsimp only [F]
      rw [gInner_sum_left]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [gInner_sum_right]
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [gInner_smul_left, gInner_smul_right]]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, gramMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [heq, gInner_self_eq_ofReal, RCLike.nonneg_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨secondMoment_nonneg ρ F, trivial⟩

/-- **Eq. (6) (Information Operator Lower Bound)**:
For any operator `F` and any information operator `O` with `⟨Oᴴ O⟩_ρ > 0`,
`⟨Fᴴ F⟩_ρ ≥ (|⟨i[F, O]_G⟩_ρ|² + |⟨{F, O}_G⟩_ρ|²) / (4 ⟨Oᴴ O⟩_ρ) = |⟨Fᴴ O⟩_ρ|² / ⟨Oᴴ O⟩_ρ`. -/
theorem infoOp_moment_bound_eq6 (ρ : MState d) (F O : Matrix d d ℂ)
    (hO : 0 < secondMoment ρ O) :
    (‖expVal ρ (Complex.I • genComm F O)‖ ^ 2 + ‖expVal ρ (genAntiComm F O)‖ ^ 2) /
      (4 * secondMoment ρ O) ≤ secondMoment ρ F ∧
    ‖gInner ρ F O‖ ^ 2 / secondMoment ρ O ≤ secondMoment ρ F := by
  have h4 := unified_uncertainty_inequality_eq4 ρ F O
  have hI : ‖expVal ρ (Complex.I • genComm F O)‖ = ‖expVal ρ (genComm F O)‖ := by
    simp [expVal, Matrix.trace_smul]
  have hmain : ‖gInner ρ F O‖ ^ 2 / secondMoment ρ O ≤ secondMoment ρ F := by
    rw [norm_sq_genComm_add_genAntiComm] at h4
    exact (div_le_iff₀ hO).mpr h4
  refine ⟨?_, hmain⟩
  rw [hI]
  have hrew : (‖expVal ρ (genComm F O)‖ ^ 2 + ‖expVal ρ (genAntiComm F O)‖ ^ 2) /
      (4 * secondMoment ρ O) =
      (‖expVal ρ (genComm F O)‖ ^ 2 / 4 + ‖expVal ρ (genAntiComm F O)‖ ^ 2 / 4) /
        secondMoment ρ O := by ring
  rw [hrew, norm_sq_genComm_add_genAntiComm]
  exact hmain

/-- **Eq. (7)**: The rank-1 information-operator matrix
`V_O(m, n) = ⟨A_mᴴ O⟩_ρ ⟨Oᴴ A_n⟩_ρ / ⟨Oᴴ O⟩_ρ`. -/
noncomputable def infoMat {N : ℕ} (ρ : MState d) (As : Fin N → Matrix d d ℂ)
    (O : Matrix d d ℂ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun m n => gInner ρ (As m) O * gInner ρ O (As n) / (secondMoment ρ O : ℂ)

/-- Helper: Hermiticity of `infoMat ρ As O`. -/
theorem infoMat_herm {N : ℕ} (ρ : MState d) (As : Fin N → Matrix d d ℂ)
    (O : Matrix d d ℂ) :
    (infoMat ρ As O)ᴴ = infoMat ρ As O := by
  ext m n
  simp only [Matrix.conjTranspose_apply, infoMat, Matrix.of_apply, star_div₀, star_mul']
  rw [← gInner_conj_symm ρ (As n) O, ← gInner_conj_symm ρ O (As m),
    Complex.star_def, Complex.conj_ofReal, mul_comm]

/-- Helper: quadratic form of `infoMat ρ As O` on `x` equals `‖⟨F, O⟩_ρ‖² / ⟨O, O⟩_ρ`. -/
theorem quadForm_infoMat {N : ℕ} (ρ : MState d) (As : Fin N → Matrix d d ℂ)
    (O : Matrix d d ℂ) (x : Fin N → ℂ) :
    star x ⬝ᵥ (infoMat ρ As O).mulVec x =
      ((‖gInner ρ (∑ n : Fin N, x n • As n) O‖ ^ 2 / secondMoment ρ O : ℝ) : ℂ) := by
  let F : Matrix d d ℂ := ∑ n : Fin N, x n • As n
  have hFO : gInner ρ F O = ∑ m : Fin N, star (x m) * gInner ρ (As m) O := by
    simp [F, gInner_sum_left, gInner_smul_left]
  have hOF : star (gInner ρ F O) = ∑ n : Fin N, x n * gInner ρ O (As n) := by
    rw [← gInner_conj_symm]
    simp [F, gInner_sum_right, gInner_smul_right]
  have hfac : star x ⬝ᵥ (infoMat ρ As O).mulVec x =
      (gInner ρ F O * star (gInner ρ F O)) / (secondMoment ρ O : ℂ) := by
    rw [hOF, hFO, Finset.sum_mul, Finset.sum_div]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, infoMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [hfac, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_div]

/-- **Eq. (7) (`D ≥ V`)**: For any information operator `O` with `⟨Oᴴ O⟩_ρ > 0`, the matrix
`D - V_O` is positive semidefinite (and `V_O` is itself positive semidefinite). -/
theorem gramMat_sub_infoMat_posSemidef_eq7 {N : ℕ} (ρ : MState d)
    (As : Fin N → Matrix d d ℂ) (O : Matrix d d ℂ) (hO : 0 < secondMoment ρ O) :
    (infoMat ρ As O).PosSemidef ∧
    (gramMat ρ As - infoMat ρ As O).PosSemidef := by
  have hVpsd : (infoMat ρ As O).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨infoMat_herm ρ As O, fun x => ?_⟩
    rw [quadForm_infoMat, RCLike.nonneg_iff]
    simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
    exact ⟨div_nonneg (sq_nonneg _) hO.le, trivial⟩
  refine ⟨hVpsd, ?_⟩
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    change (gramMat ρ As - infoMat ρ As O)ᴴ = gramMat ρ As - infoMat ρ As O
    rw [Matrix.conjTranspose_sub, (gramMat_posSemidef_eq5 ρ As).isHermitian.eq, infoMat_herm],
    fun x => ?_⟩
  let F : Matrix d d ℂ := ∑ n : Fin N, x n • As n
  have hD : star x ⬝ᵥ (gramMat ρ As).mulVec x = (secondMoment ρ F : ℂ) := by
    rw [← gInner_self_eq_ofReal,
      show gInner ρ F F = ∑ m : Fin N, ∑ n : Fin N, star (x m) * (x n * gInner ρ (As m) (As n)) by
        dsimp only [F]
        rw [gInner_sum_left]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [gInner_sum_right]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [gInner_smul_left, gInner_smul_right]]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, gramMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  rw [Matrix.sub_mulVec, dotProduct_sub, hD, quadForm_infoMat, ← Complex.ofReal_sub,
    RCLike.nonneg_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨sub_nonneg.mpr (infoOp_moment_bound_eq6 ρ F O hO).2, trivial⟩

/-- **Eq. (8) (Two-Information-Operator Sum Uncertainty Relation)**:
For any state `ρ`, any two operators `A, B`, any phase `θ : ℝ`, and any two information
operators `R, S` with `⟨Rᴴ R⟩_ρ > 0` and `⟨Sᴴ S⟩_ρ > 0`:
`ΔA² + ΔB² ≥ max (|⟨Rᴴ (Ǎ + e^{iθ} B̌)⟩|² / ⟨Rᴴ R⟩, |⟨Sᴴ (Ǎ + e^{iθ} B̌)⟩|² / ⟨Sᴴ S⟩) - Re⟨{Ǎ, e^{iθ} B̌}_G⟩`. -/
theorem two_infoOp_sum_ur_eq8 (ρ : MState d) (A B R S : Matrix d d ℂ) (θ : ℝ)
    (hR : 0 < secondMoment ρ R) (hS : 0 < secondMoment ρ S) :
    let eθ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
    let F := centeredOp ρ A + eθ • centeredOp ρ B
    max (‖gInner ρ R F‖ ^ 2 / secondMoment ρ R) (‖gInner ρ S F‖ ^ 2 / secondMoment ρ S) -
      (expVal ρ (genAntiComm (centeredOp ρ A) (eθ • centeredOp ρ B))).re ≤
      opVar ρ A + opVar ρ B := by
  dsimp only
  set eθ : ℂ := Complex.exp (Complex.I * (θ : ℂ))
  set F : Matrix d d ℂ := centeredOp ρ A + eθ • centeredOp ρ B
  have he_norm : star eθ * eθ = 1 := by
    simp only [eθ, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal, ← Complex.exp_add]
    simp
  have hFmom : secondMoment ρ F =
      opVar ρ A + opVar ρ B +
        (expVal ρ (genAntiComm (centeredOp ρ A) (eθ • centeredOp ρ B))).re := by
    unfold secondMoment opVar secondMoment
    have h1 : gInner ρ F F =
        gInner ρ (centeredOp ρ A) (centeredOp ρ A) +
        gInner ρ (centeredOp ρ B) (centeredOp ρ B) +
        expVal ρ (genAntiComm (centeredOp ρ A) (eθ • centeredOp ρ B)) := by
      have hanti : expVal ρ (genAntiComm (centeredOp ρ A) (eθ • centeredOp ρ B)) =
          gInner ρ (centeredOp ρ A) (eθ • centeredOp ρ B) +
          gInner ρ (eθ • centeredOp ρ B) (centeredOp ρ A) := by
        simp [expVal, genAntiComm, gInner, Matrix.mul_add, Matrix.trace_add]
      rw [hanti]
      simp only [F, gInner_add_left, gInner_add_right, gInner_smul_left, gInner_smul_right]
      linear_combination (gInner ρ (centeredOp ρ B) (centeredOp ρ B)) * he_norm
    rw [h1]
    simp only [Complex.add_re]
  have hR' : ‖gInner ρ R F‖ ^ 2 / secondMoment ρ R ≤ secondMoment ρ F := by
    have h := (infoOp_moment_bound_eq6 ρ F R hR).2
    rw [gInner_conj_symm ρ F R, norm_star]
    exact h
  have hS' : ‖gInner ρ S F‖ ^ 2 / secondMoment ρ S ≤ secondMoment ρ F := by
    have h := (infoOp_moment_bound_eq6 ρ F S hS).2
    rw [gInner_conj_symm ρ F S, norm_star]
    exact h
  have hmax : max (‖gInner ρ R F‖ ^ 2 / secondMoment ρ R)
      (‖gInner ρ S F‖ ^ 2 / secondMoment ρ S) ≤ secondMoment ρ F :=
    max_le hR' hS'
  linarith

/-- **Eq. (8) Saturation Condition (p. 4)**:
Whenever the information operator `R = λ₁ Ǎ + λ₂ B̌` satisfies `‖λ₁‖ = ‖λ₂‖ > 0` and
`⟨Rᴴ R⟩_ρ > 0`, choosing the matching phase `e^{iθ} = λ₂ / λ₁` saturates Eq. (8) with exact
equality:
`ΔA² + ΔB² = |⟨Rᴴ (Ǎ + (λ₂ / λ₁) B̌)⟩|² / ⟨Rᴴ R⟩ - Re⟨{Ǎ, (λ₂ / λ₁) B̌}_G⟩`. -/
theorem two_infoOp_sum_ur_eq8_saturation (ρ : MState d) (A B : Matrix d d ℂ)
    (lam1 lam2 : ℂ) (hlam1 : lam1 ≠ 0) (hmag : ‖lam1‖ = ‖lam2‖)
    (hR : 0 < secondMoment ρ (lam1 • centeredOp ρ A + lam2 • centeredOp ρ B)) :
    let eθ : ℂ := lam2 / lam1
    let R := lam1 • centeredOp ρ A + lam2 • centeredOp ρ B
    let F := centeredOp ρ A + eθ • centeredOp ρ B
    ‖gInner ρ R F‖ ^ 2 / secondMoment ρ R -
      (expVal ρ (genAntiComm (centeredOp ρ A) (eθ • centeredOp ρ B))).re =
      opVar ρ A + opVar ρ B := by
  dsimp only
  set eθ : ℂ := lam2 / lam1
  set R : Matrix d d ℂ := lam1 • centeredOp ρ A + lam2 • centeredOp ρ B
  set F : Matrix d d ℂ := centeredOp ρ A + eθ • centeredOp ρ B
  have hR_eq : R = lam1 • F := by
    simp only [R, F, smul_add, smul_smul, eθ]
    rw [mul_div_cancel₀ _ hlam1]
  have he_norm : star eθ * eθ = 1 := by
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
    have hnorm1 : ‖eθ‖ = 1 := by
      have hlam2_ne : ‖lam2‖ ≠ 0 := by
        rw [← hmag]; exact norm_ne_zero_iff.mpr hlam1
      simp only [eθ, norm_div, hmag, div_self hlam2_ne]
    rw [hnorm1]; simp
  have hFmom : secondMoment ρ F =
      opVar ρ A + opVar ρ B +
        (expVal ρ (genAntiComm (centeredOp ρ A) (eθ • centeredOp ρ B))).re := by
    unfold secondMoment opVar secondMoment
    have h1 : gInner ρ F F =
        gInner ρ (centeredOp ρ A) (centeredOp ρ A) +
        gInner ρ (centeredOp ρ B) (centeredOp ρ B) +
        expVal ρ (genAntiComm (centeredOp ρ A) (eθ • centeredOp ρ B)) := by
      have hanti : expVal ρ (genAntiComm (centeredOp ρ A) (eθ • centeredOp ρ B)) =
          gInner ρ (centeredOp ρ A) (eθ • centeredOp ρ B) +
          gInner ρ (eθ • centeredOp ρ B) (centeredOp ρ A) := by
        simp [expVal, genAntiComm, gInner, Matrix.mul_add, Matrix.trace_add]
      rw [hanti]
      simp only [F, gInner_add_left, gInner_add_right, gInner_smul_left, gInner_smul_right]
      linear_combination (gInner ρ (centeredOp ρ B) (centeredOp ρ B)) * he_norm
    rw [h1]; simp only [Complex.add_re]
  have hRF : gInner ρ R F = star lam1 * (secondMoment ρ F : ℂ) := by
    rw [hR_eq, gInner_smul_left, gInner_self_eq_ofReal]
  have hRR : secondMoment ρ R = ‖lam1‖ ^ 2 * secondMoment ρ F := by
    change (gInner ρ R R).re = ‖lam1‖ ^ 2 * secondMoment ρ F
    rw [hR_eq, gInner_smul_left, gInner_smul_right, gInner_self_eq_ofReal, ← mul_assoc,
      Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul,
      Complex.ofReal_re]
  have hFpos : 0 < secondMoment ρ F := by
    have hlam_pos : 0 < ‖lam1‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hlam1)
    rw [hRR] at hR
    nlinarith
  have hratio : ‖gInner ρ R F‖ ^ 2 / secondMoment ρ R = secondMoment ρ F := by
    rw [hRF, hRR, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg hFpos.le, mul_pow]
    have hne : ‖lam1‖ ^ 2 ≠ 0 := (sq_pos_of_pos (norm_pos_iff.mpr hlam1)).ne'
    field_simp [hne, hFpos.ne']
  rw [hratio, hFmom]; ring

/-!
## Section 3: Orthogonal Information Operator Hierarchy and Exact Matrix Equality (Eq. (9))
-/

/-- A family `Os : Fin r → Matrix d d ℂ` is `ρ`-orthogonal and non-degenerate if
`⟨O_iᴴ O_j⟩_ρ = 0` for `i ≠ j` and `⟨O_kᴴ O_k⟩_ρ > 0` for all `k`. -/
def IsRhoOrthogonal {r : ℕ} (ρ : MState d) (Os : Fin r → Matrix d d ℂ) : Prop :=
  (∀ i j, i ≠ j → gInner ρ (Os i) (Os j) = 0) ∧
  (∀ k, 0 < secondMoment ρ (Os k))

/-- **Bessel Matrix Inequality (Fig. 2 & Eq. (9) monotonicity)**:
For any `ρ`-orthogonal family of `r` information operators `Os`, the residual matrix
`D - ∑_{k=1}^r V_k` is positive semidefinite. -/
theorem bessel_gramMat_sub_sum_posSemidef {N r : ℕ} (ρ : MState d)
    (As : Fin N → Matrix d d ℂ) (Os : Fin r → Matrix d d ℂ)
    (horth : IsRhoOrthogonal ρ Os) :
    (gramMat ρ As - ∑ k : Fin r, infoMat ρ As (Os k)).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨by
    change (gramMat ρ As - ∑ k : Fin r, infoMat ρ As (Os k))ᴴ =
      gramMat ρ As - ∑ k : Fin r, infoMat ρ As (Os k)
    rw [Matrix.conjTranspose_sub, (gramMat_posSemidef_eq5 ρ As).isHermitian.eq,
      Matrix.conjTranspose_sum]
    congr 1
    exact Finset.sum_congr rfl fun k _ => infoMat_herm ρ As (Os k), fun x => ?_⟩
  let F : Matrix d d ℂ := ∑ n : Fin N, x n • As n
  let P : Matrix d d ℂ :=
    ∑ k : Fin r, (gInner ρ (Os k) F / (secondMoment ρ (Os k) : ℂ)) • Os k
  have hF_sub_P : gInner ρ (F - P) (F - P) =
      (secondMoment ρ F : ℂ) -
        ∑ k : Fin r, ((‖gInner ρ F (Os k)‖ ^ 2 / secondMoment ρ (Os k) : ℝ) : ℂ) := by
    rw [gInner_sub_left, gInner_sub_right, gInner_sub_right, gInner_self_eq_ofReal]
    have hFP : gInner ρ F P =
        ∑ k : Fin r, ((‖gInner ρ F (Os k)‖ ^ 2 / secondMoment ρ (Os k) : ℝ) : ℂ) := by
      simp only [P, gInner_sum_right, gInner_smul_right]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gInner_conj_symm ρ F (Os k), mul_comm, ← mul_div_assoc,
        Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_div]
    have hPF : gInner ρ P F =
        ∑ k : Fin r, ((‖gInner ρ F (Os k)‖ ^ 2 / secondMoment ρ (Os k) : ℝ) : ℂ) := by
      rw [gInner_conj_symm, hFP, star_sum]
      refine Finset.sum_congr rfl fun k _ => by simp
    have hPP : gInner ρ P P =
        ∑ k : Fin r, ((‖gInner ρ F (Os k)‖ ^ 2 / secondMoment ρ (Os k) : ℝ) : ℂ) := by
      dsimp only [P]
      rw [gInner_sum_left]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [gInner_sum_right, Finset.sum_eq_single k]
      · have hne : (secondMoment ρ (Os k) : ℂ) ≠ 0 := by exact_mod_cast (horth.2 k).ne'
        rw [gInner_smul_left, gInner_smul_right, gInner_self_eq_ofReal, star_div₀,
          gInner_conj_symm ρ F (Os k), star_star]
        have hst : star (secondMoment ρ (Os k) : ℂ) = (secondMoment ρ (Os k) : ℂ) := by simp
        rw [hst]
        have hnorm : gInner ρ F (Os k) * star (gInner ρ F (Os k)) =
            ((‖gInner ρ F (Os k)‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
        rw [Complex.ofReal_div]
        field_simp [hne]
        linear_combination hnorm
      · intro j _ hjk
        rw [gInner_smul_left, gInner_smul_right, horth.1 k j (Ne.symm hjk), mul_zero, mul_zero]
      · simp
    rw [hFP, hPF, hPP]; ring
  have hD : star x ⬝ᵥ (gramMat ρ As).mulVec x = (secondMoment ρ F : ℂ) := by
    rw [← gInner_self_eq_ofReal,
      show gInner ρ F F = ∑ m : Fin N, ∑ n : Fin N, star (x m) * (x n * gInner ρ (As m) (As n)) by
        dsimp only [F]
        rw [gInner_sum_left]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [gInner_sum_right]
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [gInner_smul_left, gInner_smul_right]]
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, gramMat, Matrix.of_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hSumV : star x ⬝ᵥ (∑ k : Fin r, infoMat ρ As (Os k)).mulVec x =
      ∑ k : Fin r, ((‖gInner ρ F (Os k)‖ ^ 2 / secondMoment ρ (Os k) : ℝ) : ℂ) := by
    have hmul : (∑ k : Fin r, infoMat ρ As (Os k)).mulVec x =
        ∑ k : Fin r, (infoMat ρ As (Os k)).mulVec x := by
      ext m
      simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Finset.sum_apply, Finset.sum_mul]
      rw [Finset.sum_comm]
    rw [hmul, dotProduct_sum]
    refine Finset.sum_congr rfl fun k _ => quadForm_infoMat ρ As (Os k) x
  rw [Matrix.sub_mulVec, dotProduct_sub, hD, hSumV, ← hF_sub_P, gInner_self_eq_ofReal,
    RCLike.nonneg_iff]
  simp only [RCLike.re_to_complex, RCLike.im_to_complex, Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨secondMoment_nonneg ρ (F - P), trivial⟩

/-- **Eq. (9) (Exact Matrix Uncertainty Equality `D = ∑_{k=1}^r V_k`)**:
Whenever the `ρ`-orthogonal information operators `{O_1, …, O_r}` span `{A_1, …, A_N}` modulo
the null space of `⟨·, ·⟩_ρ` (i.e. each `A_m` has a linear combination `∑_k c_{mk} O_k` with
`⟨(A_m - ∑_k c_{mk} O_k)ᴴ (A_m - ∑_k c_{mk} O_k)⟩_ρ = 0`), the uncertainty inequality becomes
the exact matrix equality `D = ∑_{k=1}^r V_k`. -/
theorem gramMat_eq_sum_infoMat_eq9 {N r : ℕ} (ρ : MState d)
    (As : Fin N → Matrix d d ℂ) (Os : Fin r → Matrix d d ℂ)
    (horth : IsRhoOrthogonal ρ Os)
    (hspan : ∀ m : Fin N, ∃ c : Fin r → ℂ,
      secondMoment ρ (As m - ∑ k : Fin r, c k • Os k) = 0) :
    gramMat ρ As = ∑ k : Fin r, infoMat ρ As (Os k) := by
  have hnull_left : ∀ Z X : Matrix d d ℂ, secondMoment ρ Z = 0 → gInner ρ Z X = 0 := by
    intro Z X hZ
    have h := unified_uncertainty_inequality_eq4 ρ Z X
    rw [norm_sq_genComm_add_genAntiComm, hZ, zero_mul] at h
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm h (sq_nonneg _)))
  have hnull_right : ∀ Z X : Matrix d d ℂ, secondMoment ρ Z = 0 → gInner ρ X Z = 0 := by
    intro Z X hZ
    rw [gInner_conj_symm, hnull_left Z X hZ, star_zero]
  ext m n
  obtain ⟨cm, hcm⟩ := hspan m
  obtain ⟨cn, hcn⟩ := hspan n
  set Pm : Matrix d d ℂ := ∑ k : Fin r, cm k • Os k
  set Pn : Matrix d d ℂ := ∑ k : Fin r, cn k • Os k
  have hDm : gInner ρ (As m) (As n) = gInner ρ Pm Pn := by
    have h1 : gInner ρ (As m) (As n) - gInner ρ Pm (As n) = 0 := by
      rw [← gInner_sub_left]; exact hnull_left _ _ hcm
    have h2 : gInner ρ Pm (As n) - gInner ρ Pm Pn = 0 := by
      rw [← gInner_sub_right]; exact hnull_right _ _ hcn
    linear_combination h1 + h2
  have hAmO : ∀ k : Fin r, gInner ρ (As m) (Os k) = star (cm k) * (secondMoment ρ (Os k) : ℂ) := by
    intro k
    have h1 : gInner ρ (As m) (Os k) - gInner ρ Pm (Os k) = 0 := by
      rw [← gInner_sub_left]; exact hnull_left _ _ hcm
    have h2 : gInner ρ Pm (Os k) = star (cm k) * (secondMoment ρ (Os k) : ℂ) := by
      simp only [Pm, gInner_sum_left, gInner_smul_left]
      rw [Finset.sum_eq_single k]
      · rw [gInner_self_eq_ofReal]
      · intro j _ hjk; rw [horth.1 j k hjk, mul_zero]
      · simp
    linear_combination h1 + h2
  have hOAn : ∀ k : Fin r, gInner ρ (Os k) (As n) = cn k * (secondMoment ρ (Os k) : ℂ) := by
    intro k
    have h1 : gInner ρ (Os k) (As n) - gInner ρ (Os k) Pn = 0 := by
      rw [← gInner_sub_right]; exact hnull_right _ _ hcn
    have h2 : gInner ρ (Os k) Pn = cn k * (secondMoment ρ (Os k) : ℂ) := by
      simp only [Pn, gInner_sum_right, gInner_smul_right]
      rw [Finset.sum_eq_single k]
      · rw [gInner_self_eq_ofReal]
      · intro j _ hjk; rw [horth.1 k j (Ne.symm hjk), mul_zero]
      · simp
    linear_combination h1 + h2
  have hPP : gInner ρ Pm Pn = ∑ k : Fin r, star (cm k) * cn k * (secondMoment ρ (Os k) : ℂ) := by
    dsimp only [Pm, Pn]
    rw [gInner_sum_left]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [gInner_sum_right, Finset.sum_eq_single k]
    · rw [gInner_smul_left, gInner_smul_right, gInner_self_eq_ofReal]; ring
    · intro j _ hjk; rw [gInner_smul_left, gInner_smul_right, horth.1 k j (Ne.symm hjk), mul_zero, mul_zero]
    · simp
  simp only [gramMat, Matrix.of_apply, Matrix.sum_apply, infoMat]
  rw [hDm, hPP]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [hAmO k, hOAn k]
  have hne : (secondMoment ρ (Os k) : ℂ) ≠ 0 := by exact_mod_cast (horth.2 k).ne'
  field_simp [hne]

/-- **Rank Bound on Orthogonal Information Operators (p. 4)**:
Any `ρ`-orthogonal non-degenerate family `{O_1, …, O_r}` on a `d`-dimensional Hilbert space
is linearly independent over `ℂ` and therefore has cardinality `r ≤ (Fintype.card d)²`;
moreover, for any pure state `ρ = |ψ⟩⟨ψ|`, the map `O ↦ O |ψ⟩` is injective on `span {O_k}`,
so `r ≤ Fintype.card d`. -/
theorem orthogonal_infoOps_card_bound {r : ℕ} (ρ : MState d) (Os : Fin r → Matrix d d ℂ)
    (horth : IsRhoOrthogonal ρ Os) :
    r ≤ Fintype.card d * Fintype.card d ∧
    (∀ (ψ : d → ℂ) (hψ : star ψ ⬝ᵥ ψ = 1), ρ = pureState ψ hψ → r ≤ Fintype.card d) := by
  have hlin : LinearIndependent ℂ Os := by
    rw [Fintype.linearIndependent_iff]
    intro c hc k
    have h0 : gInner ρ (Os k) (∑ j : Fin r, c j • Os j) = 0 := by
      rw [hc]; simp [gInner]
    rw [gInner_sum_right] at h0
    simp only [gInner_smul_right] at h0
    rw [Finset.sum_eq_single k] at h0
    · rw [gInner_self_eq_ofReal] at h0
      have hne : (secondMoment ρ (Os k) : ℂ) ≠ 0 := by exact_mod_cast (horth.2 k).ne'
      exact (mul_eq_zero.mp h0).resolve_right hne
    · intro j _ hjk; rw [horth.1 k j (Ne.symm hjk), mul_zero]
    · simp
  constructor
  · have hle := hlin.fintype_card_le_finrank
    simpa [Module.finrank_matrix, Fintype.card_fin] using hle
  · intro ψ hψ hρ
    let vs : Fin r → (d → ℂ) := fun k => (Os k).mulVec ψ
    have hlin_v : LinearIndependent ℂ vs := by
      rw [Fintype.linearIndependent_iff]
      intro c hc k
      have hsum : (∑ j : Fin r, c j • Os j).mulVec ψ = 0 := by
        have : (∑ j : Fin r, c j • Os j).mulVec ψ = ∑ j : Fin r, c j • vs j := by
          ext i
          simp only [Matrix.mulVec, dotProduct, Matrix.sum_apply, Matrix.smul_apply,
            Finset.sum_apply, Pi.smul_apply, smul_eq_mul, vs, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun l _ => by ring
        rw [this, hc]
      have h0 : gInner ρ (Os k) (∑ j : Fin r, c j • Os j) = 0 := by
        unfold gInner
        rw [hρ]
        have htr : ((pureState ψ hψ).m * ((Os k)ᴴ * ∑ j : Fin r, c j • Os j)).trace =
            star ψ ⬝ᵥ ((Os k)ᴴ * ∑ j : Fin r, c j • Os j).mulVec ψ := by
          change (ketBra ψ ψ * ((Os k)ᴴ * ∑ j : Fin r, c j • Os j)).trace = _
          simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, dotProduct, Matrix.mulVec,
            Pi.star_apply, ketBra, Matrix.of_apply]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [htr, ← Matrix.mulVec_mulVec, hsum, Matrix.mulVec_zero, dotProduct_zero]
      rw [gInner_sum_right] at h0
      simp only [gInner_smul_right] at h0
      rw [Finset.sum_eq_single k] at h0
      · rw [gInner_self_eq_ofReal] at h0
        have hne : (secondMoment ρ (Os k) : ℂ) ≠ 0 := by exact_mod_cast (horth.2 k).ne'
        exact (mul_eq_zero.mp h0).resolve_right hne
      · intro j _ hjk; rw [horth.1 k j (Ne.symm hjk), mul_zero]
      · simp
    have hle := hlin_v.fintype_card_le_finrank
    simpa [Module.finrank_pi, Fintype.card_fin] using hle

end QatlibQuantumInformation.Papers.UnifiedUR18
