module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QuantumInfo.States.Pure.Braket

@[expose] public section

/-!
# Statistical link between Bell nonlocality and uncertainty relations (Hsu 2024)

Formalization of:
Li-Yi Hsu,
*Statistical link between Bell nonlocality and uncertainty relations*,
arXiv:2305.13006v3 (2024).

## Main results formalized

1. **Aharonov–Vaidman identity and composite correlator formula (Eqs. 1–2)**:
   - `aharonov_vaidman_identity`: for any Hermitian observable `A` and normalized `ψ : Ket d`,
     `A |ψ⟩ = ⟨A⟩ |ψ⟩ + ΔA |ψ_A^⊥⟩` with `⟨ψ | ψ_A^⊥⟩ = 0` and `‖ψ_A^⊥‖ = 1` (when `ΔA > 0`).
   - `av_correlator_identity` & `av_correlator_real`: for commuting Hermitian observables `A, B`,
     `⟨AB⟩ = ⟨A⟩⟨B⟩ + ΔA · ΔB · ⟨ψ_A^⊥ | ψ_B^⊥⟩`, with real inner product `⟨ψ_A^⊥ | ψ_B^⊥⟩ ∈ ℝ`
     (explaining Footnote [38]).
2. **CHSH covariance strength and joint uncertainty link (Eqs. 3–7, 9–10)**:
   - `chsh_cov_le_joint_uncertainty` (Eqs. 3, 9, 10):
     `|⟨CHSH⟩ - ⟨CHSH⟩_L| ≤ √2 · ΔA_{rms,2} · ΔB_{rms,2}` for arbitrary commuting observables.
   - `chsh_global_tsirelson_bound` (Eq. 6): global algebraic proof (strengthening the paper's
     local Hessian check at the origin) that for all `a_x, b_y ∈ [-1, 1]`,
     `a₀(b₀+b₁) + a₁(b₀-b₁) + √2 √(2 - a₀² - a₁²) √(2 - b₀² - b₁²) ≤ 2√2`,
     hence `|⟨CHSH⟩| ≤ 2√2` for all dichotomic commuting observables (`A_x² = B_y² = I`).
   - `chsh_tsirelson_witness` (Eq. 7): explicit two-qubit singlet/Bell-state witness attaining
     `⟨CHSH⟩ = 2√2` and `⟨CHSH⟩_L = 0`.
3. **Pearson CHSH inequality (Eq. 8)**:
   - `pearson_chsh_bound`: `|r_CHSH| ≤ √(2 + 2 cos λ_B) + √(2 - 2 cos λ_B) ≤ 2√2`.
4. **Chained Bell statistical uncertainty link (Eq. 11)**:
   - `chainedBell_cov_le_angle_bound` & `chainedBell_cov_le_variance_bound`: for any `n ≥ 2`,
     `|⟨c-Bell⟩ - ⟨c-Bell⟩_L| ≤ √2 · ΔA_{rms,n} · √(ΔB_{rms,n}² + ∑ ΔB_j ΔB_{j+1} cos λ_j)`
     `≤ √2 · ΔA_{rms,n} · √(ΔB_{rms,n}² + ∑ ΔB_j ΔB_{j+1})`.
   - `chainedBell_local_bound`: `|⟨c-Bell⟩_L| ≤ 2n - 2` for all `a_k, b_k ∈ [-1, 1]`.
5. **Recursive Mermin–Klyshko Bell inequalities (Eq. 12 & Lemma 1)**:
   - `merminKlyshko_cov_bound`: general split `B_n = B_k (B_{n-k} + B'_{n-k}) + B'_k (B_{n-k} - B'_{n-k})`
     obeys `|⟨B_n⟩ - ⟨B_n⟩_L| ≤ √2 · B_{rms}^{(k)} · B_{rms}^{(n-k)}`.
   - `merminKlyshko_tsirelson_bound` (Eq. 12): from `⟨B_m²⟩, ⟨B_m'²⟩ ≤ 2^{3(m-1)}` and zero means
     (and generally for any mean values via the global Cauchy–Schwarz bound),
     `|⟨B_n⟩| ≤ 2^{3(n-1)/2}`, together with the recursive local bound `|⟨B_n⟩_L| ≤ 2^{n-1}`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.BellUncert24

open scoped BigOperators Matrix ComplexOrder

section AharonovVaidman

variable {d : Type} [Fintype d]

/-- Complex inner product `⟨u | v⟩ = ∑ i, conj(u i) * v i` on `d → ℂ`. -/
def ketInner (u v : d → ℂ) : ℂ :=
  star u ⬝ᵥ v

/-- Squared Euclidean norm `‖u‖² = ∑ i, ‖u i‖²` on `d → ℂ`. -/
def ketNormSq (u : d → ℂ) : ℝ :=
  ∑ i : d, ‖u i‖ ^ 2

/-- Euclidean norm `‖u‖ = √(‖u‖²)` on `d → ℂ`. -/
def ketNorm (u : d → ℂ) : ℝ :=
  Real.sqrt (ketNormSq u)

private lemma complex_mul_star (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma star_mul_complex (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star]

theorem ketInner_self (u : d → ℂ) : ketInner u u = (ketNormSq u : ℂ) := by
  unfold ketInner ketNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simpa [Pi.star_apply] using star_mul_complex (u i)

theorem ketNormSq_nonneg (u : d → ℂ) : 0 ≤ ketNormSq u :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ketNorm_nonneg (u : d → ℂ) : 0 ≤ ketNorm u :=
  Real.sqrt_nonneg _

theorem ketNorm_sq (u : d → ℂ) : ketNorm u ^ 2 = ketNormSq u :=
  Real.sq_sqrt (ketNormSq_nonneg u)

theorem ketNormSq_ket (ψ : Ket d) : ketNormSq (ψ : d → ℂ) = 1 := by
  unfold ketNormSq
  simpa [Complex.normSq_eq_norm_sq] using ψ.normalized

theorem ketInner_ket_self (ψ : Ket d) : ketInner (ψ : d → ℂ) (ψ : d → ℂ) = 1 := by
  rw [ketInner_self, ketNormSq_ket, Complex.ofReal_one]

theorem ketInner_conj_symm (u v : d → ℂ) : star (ketInner u v) = ketInner v u := by
  unfold ketInner dotProduct
  rw [star_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.star_apply, mul_comm]

theorem ketInner_add_right (u v w : d → ℂ) :
    ketInner u (v + w) = ketInner u v + ketInner u w := by
  unfold ketInner
  exact dotProduct_add _ _ _

theorem ketInner_sub_right (u v w : d → ℂ) :
    ketInner u (v - w) = ketInner u v - ketInner u w := by
  unfold ketInner
  exact dotProduct_sub _ _ _

theorem ketInner_smul_left (c : ℂ) (u v : d → ℂ) :
    ketInner (c • u) v = star c * ketInner u v := by
  unfold ketInner dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.star_apply, mul_assoc]

theorem ketInner_smul_right (c : ℂ) (u v : d → ℂ) :
    ketInner u (c • v) = c * ketInner u v := by
  unfold ketInner dotProduct
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Pi.star_apply]; ring

/-- Cauchy–Schwarz inequality for `ketInner` (real part and norm). -/
theorem re_ketInner_le_mul_norm (u v : d → ℂ) :
    (ketInner u v).re ≤ ketNorm u * ketNorm v := by
  have hquad : ∀ t : ℝ, 0 ≤ ketNormSq u * t ^ 2 - 2 * (ketInner u v).re * t + ketNormSq v := by
    intro t
    have h0 : 0 ≤ ketNormSq (v - (t : ℂ) • u) := ketNormSq_nonneg _
    have hexp : ketInner (v - (t : ℂ) • u) (v - (t : ℂ) • u) =
        (ketNormSq v : ℂ) - (t : ℂ) * (ketInner v u + ketInner u v) +
          ((t ^ 2 : ℝ) : ℂ) * (ketNormSq u : ℂ) := by
      unfold ketInner dotProduct
      have h1 : ∀ i : d,
          star (v i - (t : ℂ) * u i) * (v i - (t : ℂ) * u i) =
            star (v i) * v i - (t : ℂ) * (star (v i) * u i + star (u i) * v i) +
              ((t ^ 2 : ℝ) : ℂ) * (star (u i) * u i) := by
        intro i
        simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
        ring
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
      simp_rw [h1]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
        Finset.sum_add_distrib]
      have hu : ∑ i : d, star (u i) * u i = (ketNormSq u : ℂ) := by
        simpa [ketInner, dotProduct, Pi.star_apply] using ketInner_self u
      have hv : ∑ i : d, star (v i) * v i = (ketNormSq v : ℂ) := by
        simpa [ketInner, dotProduct, Pi.star_apply] using ketInner_self v
      rw [hu, hv]
    have hre : (ketInner (v - (t : ℂ) • u) (v - (t : ℂ) • u)).re =
        ketNormSq u * t ^ 2 - 2 * (ketInner u v).re * t + ketNormSq v := by
      rw [hexp]
      have hsym : (ketInner v u).re = (ketInner u v).re := by
        have := congrArg Complex.re (ketInner_conj_symm u v)
        simpa [Complex.star_def] using this.symm
      simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, zero_mul, sub_zero, hsym]
      ring
    rw [ketInner_self, Complex.ofReal_re] at hre
    linarith
  by_cases hu : ketNormSq u = 0
  · have hlin : ∀ t : ℝ, 0 ≤ -2 * (ketInner u v).re * t + ketNormSq v := by
      intro t; simpa [hu] using hquad t
    have hre0 : (ketInner u v).re = 0 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hneg | hpos
      · have := hlin ((ketNormSq v + 1) / (2 * (ketInner u v).re))
        have hden : 2 * (ketInner u v).re ≠ 0 := by linarith
        have heq : -2 * (ketInner u v).re * ((ketNormSq v + 1) / (2 * (ketInner u v).re)) =
            -(ketNormSq v + 1) := by field_simp [hden]
        linarith
      · have := hlin ((ketNormSq v + 1) / (2 * (ketInner u v).re))
        have hden : 2 * (ketInner u v).re ≠ 0 := by linarith
        have heq : -2 * (ketInner u v).re * ((ketNormSq v + 1) / (2 * (ketInner u v).re)) =
            -(ketNormSq v + 1) := by field_simp [hden]
        linarith
    rw [hre0]
    exact mul_nonneg (ketNorm_nonneg u) (ketNorm_nonneg v)
  · have hupos : 0 < ketNormSq u := lt_of_le_of_ne (ketNormSq_nonneg u) (Ne.symm hu)
    have hmin := hquad ((ketInner u v).re / ketNormSq u)
    have hdisc : (ketInner u v).re ^ 2 ≤ ketNormSq u * ketNormSq v := by
      have hsimp : ketNormSq u * ((ketInner u v).re / ketNormSq u) ^ 2 -
          2 * (ketInner u v).re * ((ketInner u v).re / ketNormSq u) + ketNormSq v =
          (ketNormSq u * ketNormSq v - (ketInner u v).re ^ 2) / ketNormSq u := by
        field_simp [hupos.ne']; ring
      rw [hsimp, div_nonneg_iff] at hmin
      rcases hmin with ⟨h1, _⟩ | ⟨_, h2⟩
      · linarith
      · linarith
    have hprod : (ketNorm u * ketNorm v) ^ 2 = ketNormSq u * ketNormSq v := by
      rw [mul_pow, ketNorm_sq, ketNorm_sq]
    nlinarith [mul_nonneg (ketNorm_nonneg u) (ketNorm_nonneg v)]

theorem abs_re_ketInner_le_mul_norm (u v : d → ℂ) :
    |(ketInner u v).re| ≤ ketNorm u * ketNorm v := by
  rw [abs_le]
  constructor
  · have h := re_ketInner_le_mul_norm (-u) v
    have h1 : ketNorm (-u) = ketNorm u := by
      unfold ketNorm ketNormSq
      congr 1; refine Finset.sum_congr rfl fun i _ => by simp
    have h2 : ketInner (-u) v = -ketInner u v := by
      unfold ketInner dotProduct
      simp [Pi.star_apply, Finset.sum_neg_distrib]
    rw [h1, h2, Complex.neg_re] at h
    linarith
  · exact re_ketInner_le_mul_norm u v

/-- Parallelogram identity for `ketNormSq`: `‖v + w‖² + ‖v - w‖² = 2 (‖v‖² + ‖w‖²)`. -/
theorem ketNormSq_add_add_sub (v w : d → ℂ) :
    ketNormSq (v + w) + ketNormSq (v - w) = 2 * (ketNormSq v + ketNormSq w) := by
  have hC : ((ketNormSq (v + w) + ketNormSq (v - w) : ℝ) : ℂ) =
      ((2 * (ketNormSq v + ketNormSq w) : ℝ) : ℂ) := by
    rw [Complex.ofReal_add, ← ketInner_self, ← ketInner_self,
      Complex.ofReal_mul, Complex.ofReal_add, ← ketInner_self, ← ketInner_self]
    unfold ketInner dotProduct
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, Complex.ofReal_ofNat, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [Pi.add_apply, Pi.sub_apply, Pi.star_apply, star_add, star_sub]
    ring
  exact Complex.ofReal_injective hC

/-- Polarization expansion of `‖v ± w‖²`. -/
theorem ketNormSq_add_eq (v w : d → ℂ) :
    ketNormSq (v + w) = ketNormSq v + ketNormSq w + 2 * (ketInner v w).re := by
  have h1 : ketInner (v + w) (v + w) = ketInner v v + ketInner w w + (ketInner v w + ketInner w v) := by
    unfold ketInner dotProduct
    simp only [Pi.add_apply, Pi.star_apply, star_add]
    have : ∀ i : d, (star (v i) + star (w i)) * (v i + w i) =
        star (v i) * v i + star (w i) * w i + (star (v i) * w i + star (w i) * v i) := fun _ => by ring
    simp_rw [this, Finset.sum_add_distrib]
  have hre := congrArg Complex.re h1
  have hsym : (ketInner w v).re = (ketInner v w).re := by
    have := congrArg Complex.re (ketInner_conj_symm v w)
    simpa [Complex.star_def] using this.symm
  rw [ketInner_self, ketInner_self, ketInner_self] at hre
  simp only [Complex.ofReal_re, Complex.add_re, hsym] at hre
  linarith

theorem ketNormSq_sub_eq (v w : d → ℂ) :
    ketNormSq (v - w) = ketNormSq v + ketNormSq w - 2 * (ketInner v w).re := by
  have h := ketNormSq_add_eq v (-w)
  have hnorm : ketNormSq (-w) = ketNormSq w := by
    unfold ketNormSq; refine Finset.sum_congr rfl fun i _ => by simp
  have hin : ketInner v (-w) = -ketInner v w := by
    unfold ketInner dotProduct; simp [Finset.sum_neg_distrib]
  have hsub : v + (-w) = v - w := by ext i; simp [sub_eq_add_neg]
  rw [hsub, hnorm, hin, Complex.neg_re] at h
  linarith

private lemma ketInner_hermitian_mulVec {A : Matrix d d ℂ} (hA : A.IsHermitian) (u v : d → ℂ) :
    ketInner (A *ᵥ u) v = ketInner u (A *ᵥ v) := by
  have hL : ketInner (A *ᵥ u) v = ∑ i : d, ∑ j : d, star (A i j) * star (u j) * v i := by
    unfold ketInner dotProduct
    refine Finset.sum_congr rfl fun i _ => ?_
    have hm : (A *ᵥ u) i = ∑ j : d, A i j * u j := rfl
    rw [Pi.star_apply, hm, star_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul']
  have hR : ketInner u (A *ᵥ v) = ∑ j : d, ∑ i : d, star (u j) * A j i * v i := by
    unfold ketInner dotProduct
    refine Finset.sum_congr rfl fun j _ => ?_
    have hm : (A *ᵥ v) j = ∑ i : d, A j i * v i := rfl
    rw [Pi.star_apply, hm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => by ring
  rw [hL, hR, Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  have hij : star (A i j) = A j i := by
    simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hA.eq j) i
  rw [hij]; ring

/-- Pure-state expectation value `⟨A⟩_ψ = Re ⟨ψ | A | ψ⟩`. -/
def expVal (A : Matrix d d ℂ) (ψ : Ket d) : ℝ :=
  (ketInner (ψ : d → ℂ) (A *ᵥ (ψ : d → ℂ))).re

theorem ketInner_hermitian_eq_ofReal {A : Matrix d d ℂ} (hA : A.IsHermitian) (ψ : Ket d) :
    ketInner (ψ : d → ℂ) (A *ᵥ (ψ : d → ℂ)) = (expVal A ψ : ℂ) := by
  have hconj : star (ketInner (ψ : d → ℂ) (A *ᵥ (ψ : d → ℂ))) =
      ketInner (ψ : d → ℂ) (A *ᵥ (ψ : d → ℂ)) := by
    rw [ketInner_conj_symm, ketInner_hermitian_mulVec hA]
  exact (Complex.conj_eq_iff_re.mp hconj).symm

variable [DecidableEq d]

/-- Centered observable `Ã = A - ⟨A⟩ I`. -/
def centeredOp (A : Matrix d d ℂ) (ψ : Ket d) : Matrix d d ℂ :=
  A - (expVal A ψ : ℂ) • (1 : Matrix d d ℂ)

theorem centeredOp_isHermitian {A : Matrix d d ℂ} (hA : A.IsHermitian) (ψ : Ket d) :
    (centeredOp A ψ).IsHermitian := by
  ext i j
  simp only [centeredOp, Matrix.conjTranspose_apply, Matrix.sub_apply, Matrix.smul_apply,
    smul_eq_mul, star_sub, star_mul', Complex.star_def, Complex.conj_ofReal]
  have h1 : (starRingEnd ℂ) (A j i) = A i j := by
    simpa [Matrix.conjTranspose_apply, Complex.star_def] using congrFun (congrFun hA.eq i) j
  have hI : (starRingEnd ℂ) ((1 : Matrix d d ℂ) j i) = (1 : Matrix d d ℂ) i j := by
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hij, hji]
  rw [h1, hI]

/-- Centered action vector `|v_A⟩ = Ã |ψ⟩ = A |ψ⟩ - ⟨A⟩ |ψ⟩`. -/
def centeredVec (A : Matrix d d ℂ) (ψ : Ket d) : d → ℂ :=
  centeredOp A ψ *ᵥ (ψ : d → ℂ)

/-- Standard deviation `ΔA = ‖Ã |ψ⟩‖`. -/
def stdDev (A : Matrix d d ℂ) (ψ : Ket d) : ℝ :=
  ketNorm (centeredVec A ψ)

theorem stdDev_nonneg (A : Matrix d d ℂ) (ψ : Ket d) : 0 ≤ stdDev A ψ :=
  ketNorm_nonneg _

theorem ketInner_ket_centeredVec {A : Matrix d d ℂ} (hA : A.IsHermitian) (ψ : Ket d) :
    ketInner (ψ : d → ℂ) (centeredVec A ψ) = 0 := by
  unfold centeredVec centeredOp
  rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, ketInner_sub_right,
    ketInner_smul_right, ketInner_ket_self, mul_one, ketInner_hermitian_eq_ofReal hA, sub_self]

/-- Normalized orthogonal Aharonov–Vaidman vector `|ψ_A^⊥⟩ = (1/ΔA) Ã |ψ⟩` (0 when `ΔA = 0`). -/
def avPerp (A : Matrix d d ℂ) (ψ : Ket d) : d → ℂ :=
  if stdDev A ψ = 0 then 0 else (((stdDev A ψ)⁻¹ : ℝ) : ℂ) • centeredVec A ψ

/-- **Aharonov–Vaidman identity (Eq. 1 of Hsu 2024)**:
`A |ψ⟩ = ⟨A⟩ |ψ⟩ + ΔA |ψ_A^⊥⟩`, with `⟨ψ | ψ_A^⊥⟩ = 0` and (when `ΔA > 0`) `‖ψ_A^⊥‖ = 1`. -/
theorem aharonov_vaidman_identity {A : Matrix d d ℂ} (hA : A.IsHermitian) (ψ : Ket d) :
    A *ᵥ (ψ : d → ℂ) = (expVal A ψ : ℂ) • (ψ : d → ℂ) + (stdDev A ψ : ℂ) • avPerp A ψ ∧
      ketInner (ψ : d → ℂ) (avPerp A ψ) = 0 ∧
      (0 < stdDev A ψ → ketNorm (avPerp A ψ) = 1) := by
  have hcv : centeredVec A ψ = A *ᵥ (ψ : d → ℂ) - (expVal A ψ : ℂ) • (ψ : d → ℂ) := by
    unfold centeredVec centeredOp
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  refine ⟨?_, ?_, ?_⟩
  · by_cases h0 : stdDev A ψ = 0
    · have hsq0 : ketNormSq (centeredVec A ψ) = 0 := by
        have := ketNorm_sq (centeredVec A ψ)
        change stdDev A ψ ^ 2 = ketNormSq (centeredVec A ψ) at this
        rw [h0] at this; linarith
      have hvec0 : centeredVec A ψ = 0 := by
        ext i
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (‖centeredVec A ψ j‖))).mp hsq0
        have hi : ‖centeredVec A ψ i‖ = 0 := sq_eq_zero_iff.mp (hall i (Finset.mem_univ i))
        exact norm_eq_zero.mp hi
      rw [h0, Complex.ofReal_zero, zero_smul, add_zero]
      rw [hvec0] at hcv
      exact (sub_eq_zero.mp hcv.symm)
    · unfold avPerp
      simp only [h0, ↓reduceIte]
      rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h0, Complex.ofReal_one,
        one_smul, hcv, add_sub_cancel]
  · unfold avPerp
    by_cases h0 : stdDev A ψ = 0
    · simp only [h0, ↓reduceIte]; unfold ketInner dotProduct; simp
    · simp only [h0, ↓reduceIte]; rw [ketInner_smul_right, ketInner_ket_centeredVec hA, mul_zero]
  · intro hpos
    unfold avPerp
    simp only [hpos.ne', ↓reduceIte]
    have hnsq : ketNormSq ((((stdDev A ψ)⁻¹ : ℝ) : ℂ) • centeredVec A ψ) = 1 := by
      unfold ketNormSq
      have hterm : ∀ i : d, ‖((((stdDev A ψ)⁻¹ : ℝ) : ℂ) • centeredVec A ψ) i‖ ^ 2 =
          (stdDev A ψ)⁻¹ ^ 2 * ‖centeredVec A ψ i‖ ^ 2 := by
        intro i
        simp only [Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (inv_pos.mpr hpos), mul_pow]
      simp_rw [hterm, ← Finset.mul_sum]
      have hsq : ketNormSq (centeredVec A ψ) = stdDev A ψ ^ 2 := (ketNorm_sq _).symm
      change (stdDev A ψ)⁻¹ ^ 2 * ketNormSq (centeredVec A ψ) = 1
      rw [hsq]
      field_simp [hpos.ne']
    unfold ketNorm
    rw [hnsq, Real.sqrt_one]

/-- Variance formula `ΔA² = ⟨A²⟩ - ⟨A⟩²` for Hermitian `A`. -/
theorem stdDev_sq_eq {A : Matrix d d ℂ} (hA : A.IsHermitian) (ψ : Ket d) :
    stdDev A ψ ^ 2 = expVal (A * A) ψ - expVal A ψ ^ 2 := by
  have h1 : ((stdDev A ψ ^ 2 : ℝ) : ℂ) = ketInner (centeredVec A ψ) (centeredVec A ψ) := by
    rw [ketInner_self, ← ketNorm_sq]; rfl
  have h2 : ketInner (centeredVec A ψ) (centeredVec A ψ) =
      ketInner (ψ : d → ℂ) ((A * A) *ᵥ (ψ : d → ℂ)) - ((expVal A ψ ^ 2 : ℝ) : ℂ) := by
    have hcv : centeredVec A ψ = A *ᵥ (ψ : d → ℂ) - (expVal A ψ : ℂ) • (ψ : d → ℂ) := by
      unfold centeredVec centeredOp
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hcv]
    have hL : ketInner (A *ᵥ (ψ : d → ℂ) - (expVal A ψ : ℂ) • (ψ : d → ℂ))
        (A *ᵥ (ψ : d → ℂ) - (expVal A ψ : ℂ) • (ψ : d → ℂ)) =
        ketInner (A *ᵥ (ψ : d → ℂ)) (A *ᵥ (ψ : d → ℂ)) -
          (expVal A ψ : ℂ) * ketInner (A *ᵥ (ψ : d → ℂ)) (ψ : d → ℂ) -
          (expVal A ψ : ℂ) * ketInner (ψ : d → ℂ) (A *ᵥ (ψ : d → ℂ)) +
          ((expVal A ψ ^ 2 : ℝ) : ℂ) * ketInner (ψ : d → ℂ) (ψ : d → ℂ) := by
      unfold ketInner dotProduct
      have ht : ∀ i : d,
          star ((A *ᵥ (ψ : d → ℂ)) i - (expVal A ψ : ℂ) * ψ i) *
            ((A *ᵥ (ψ : d → ℂ)) i - (expVal A ψ : ℂ) * ψ i) =
          star ((A *ᵥ (ψ : d → ℂ)) i) * (A *ᵥ (ψ : d → ℂ)) i -
            (expVal A ψ : ℂ) * (star ((A *ᵥ (ψ : d → ℂ)) i) * ψ i) -
            (expVal A ψ : ℂ) * (star (ψ i) * (A *ᵥ (ψ : d → ℂ)) i) +
            ((expVal A ψ ^ 2 : ℝ) : ℂ) * (star (ψ i) * ψ i) := by
        intro i
        simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_pow]
        ring
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
      simp_rw [ht]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hL, ketInner_hermitian_mulVec hA, Matrix.mulVec_mulVec, ketInner_ket_self, mul_one]
    have hAexp := ketInner_hermitian_eq_ofReal hA ψ
    have hAexp' : ketInner (A *ᵥ (ψ : d → ℂ)) (ψ : d → ℂ) = (expVal A ψ : ℂ) := by
      rw [ketInner_hermitian_mulVec hA, hAexp]
    rw [hAexp, hAexp', Complex.ofReal_pow]
    ring
  have hre := congrArg Complex.re (h1.trans h2)
  simp only [Complex.ofReal_re, Complex.sub_re] at hre
  simpa [expVal] using hre

/-- For a dichotomic Hermitian involution (`A² = I`), `ΔA² = 1 - ⟨A⟩²` and `|⟨A⟩| ≤ 1`. -/
theorem stdDev_sq_of_sq_one {A : Matrix d d ℂ} (hA : A.IsHermitian) (hsq : A * A = 1) (ψ : Ket d) :
    stdDev A ψ ^ 2 = 1 - expVal A ψ ^ 2 := by
  rw [stdDev_sq_eq hA ψ, hsq]
  unfold expVal
  rw [Matrix.one_mulVec, ketInner_ket_self, Complex.one_re]

theorem abs_expVal_le_one_of_sq_one {A : Matrix d d ℂ} (hA : A.IsHermitian) (hsq : A * A = 1)
    (ψ : Ket d) : |expVal A ψ| ≤ 1 := by
  have h := stdDev_sq_of_sq_one hA hsq ψ
  have hnn : 0 ≤ stdDev A ψ ^ 2 := sq_nonneg _
  have hle : expVal A ψ ^ 2 ≤ 1 := by linarith
  simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hle

/-- **Composite correlator identity (Eq. 2 & Footnote [38] of Hsu 2024)**:
For commuting Hermitian observables `A, B`, `⟨AB⟩ - ⟨A⟩⟨B⟩ = ⟨Ãψ | B̃ψ⟩ = ΔA · ΔB · ⟨ψ_A^⊥ | ψ_B^⊥⟩`
and `⟨Ãψ | B̃ψ⟩` is purely real. -/
theorem av_correlator_identity {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (hcomm : A * B = B * A) (ψ : Ket d) :
    expVal (A * B) ψ - expVal A ψ * expVal B ψ = (ketInner (centeredVec A ψ) (centeredVec B ψ)).re ∧
      (ketInner (centeredVec A ψ) (centeredVec B ψ)).im = 0 ∧
      expVal (A * B) ψ = expVal A ψ * expVal B ψ +
        stdDev A ψ * stdDev B ψ * (ketInner (avPerp A ψ) (avPerp B ψ)).re := by
  have hAB : (A * B).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hA.eq, hB.eq, hcomm]
  have hcov : ketInner (centeredVec A ψ) (centeredVec B ψ) =
      ketInner (ψ : d → ℂ) ((A * B) *ᵥ (ψ : d → ℂ)) - ((expVal A ψ * expVal B ψ : ℝ) : ℂ) := by
    have hcvA : centeredVec A ψ = A *ᵥ (ψ : d → ℂ) - (expVal A ψ : ℂ) • (ψ : d → ℂ) := by
      unfold centeredVec centeredOp
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    have hcvB : centeredVec B ψ = B *ᵥ (ψ : d → ℂ) - (expVal B ψ : ℂ) • (ψ : d → ℂ) := by
      unfold centeredVec centeredOp
      rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
    rw [hcvA, hcvB]
    have hexp : ketInner (A *ᵥ (ψ : d → ℂ) - (expVal A ψ : ℂ) • (ψ : d → ℂ))
        (B *ᵥ (ψ : d → ℂ) - (expVal B ψ : ℂ) • (ψ : d → ℂ)) =
        ketInner (A *ᵥ (ψ : d → ℂ)) (B *ᵥ (ψ : d → ℂ)) -
          (expVal B ψ : ℂ) * ketInner (A *ᵥ (ψ : d → ℂ)) (ψ : d → ℂ) -
          (expVal A ψ : ℂ) * ketInner (ψ : d → ℂ) (B *ᵥ (ψ : d → ℂ)) +
          ((expVal A ψ * expVal B ψ : ℝ) : ℂ) * ketInner (ψ : d → ℂ) (ψ : d → ℂ) := by
      unfold ketInner dotProduct
      have ht : ∀ i : d,
          star ((A *ᵥ (ψ : d → ℂ)) i - (expVal A ψ : ℂ) * ψ i) *
            ((B *ᵥ (ψ : d → ℂ)) i - (expVal B ψ : ℂ) * ψ i) =
          star ((A *ᵥ (ψ : d → ℂ)) i) * (B *ᵥ (ψ : d → ℂ)) i -
            (expVal B ψ : ℂ) * (star ((A *ᵥ (ψ : d → ℂ)) i) * ψ i) -
            (expVal A ψ : ℂ) * (star (ψ i) * (B *ᵥ (ψ : d → ℂ)) i) +
            ((expVal A ψ * expVal B ψ : ℝ) : ℂ) * (star (ψ i) * ψ i) := by
        intro i
        simp only [star_sub, star_mul', Complex.star_def, Complex.conj_ofReal, Complex.ofReal_mul]
        ring
      simp only [Pi.sub_apply, Pi.smul_apply, Pi.star_apply, smul_eq_mul]
      simp_rw [ht]
      rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_sub_distrib,
        ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum]
    rw [hexp, ketInner_hermitian_mulVec hA, Matrix.mulVec_mulVec, ketInner_ket_self, mul_one]
    have hAexp : ketInner (A *ᵥ (ψ : d → ℂ)) (ψ : d → ℂ) = (expVal A ψ : ℂ) := by
      rw [ketInner_hermitian_mulVec hA, ketInner_hermitian_eq_ofReal hA]
    have hBexp : ketInner (ψ : d → ℂ) (B *ᵥ (ψ : d → ℂ)) = (expVal B ψ : ℂ) :=
      ketInner_hermitian_eq_ofReal hB ψ
    rw [hAexp, hBexp, Complex.ofReal_mul]
    ring
  have hcov_re : (ketInner (centeredVec A ψ) (centeredVec B ψ)).re =
      expVal (A * B) ψ - expVal A ψ * expVal B ψ := by
    have := congrArg Complex.re hcov
    simpa [expVal] using this
  have hcov_im : (ketInner (centeredVec A ψ) (centeredVec B ψ)).im = 0 := by
    rw [hcov, ketInner_hermitian_eq_ofReal hAB]
    simp
  refine ⟨hcov_re.symm, hcov_im, ?_⟩
  have hperp : (ketInner (centeredVec A ψ) (centeredVec B ψ)).re =
      stdDev A ψ * stdDev B ψ * (ketInner (avPerp A ψ) (avPerp B ψ)).re := by
    by_cases hA0 : stdDev A ψ = 0
    · have hvec0 : centeredVec A ψ = 0 := by
        ext i
        have hsq0 : ketNormSq (centeredVec A ψ) = 0 := by
          have := ketNorm_sq (centeredVec A ψ)
          change stdDev A ψ ^ 2 = ketNormSq (centeredVec A ψ) at this
          rw [hA0] at this; linarith
        have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (‖centeredVec A ψ j‖))).mp hsq0
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
      rw [hvec0, hA0]; unfold ketInner dotProduct; simp
    · by_cases hB0 : stdDev B ψ = 0
      · have hvec0 : centeredVec B ψ = 0 := by
          ext i
          have hsq0 : ketNormSq (centeredVec B ψ) = 0 := by
            have := ketNorm_sq (centeredVec B ψ)
            change stdDev B ψ ^ 2 = ketNormSq (centeredVec B ψ) at this
            rw [hB0] at this; linarith
          have hall := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (‖centeredVec B ψ j‖))).mp hsq0
          exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hall i (Finset.mem_univ i)))
        rw [hvec0, hB0]; unfold ketInner dotProduct; simp
      · unfold avPerp
        simp only [hA0, hB0, ↓reduceIte]
        rw [ketInner_smul_left, ketInner_smul_right]
        simp only [Complex.star_def, Complex.conj_ofReal, Complex.mul_re, Complex.ofReal_re,
          Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hA0, hB0]
  linarith

end AharonovVaidman

section CHSHAndGlobalTsirelson

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Root-sum-of-variances (RLSoVS) `ΔX_{rms,n} = √(∑_{k : Fin n} (ΔX_k)²)` (Hsu 2024, Eq. 3). -/
def rmsStd {n : ℕ} (X : Fin n → Matrix d d ℂ) (ψ : Ket d) : ℝ :=
  Real.sqrt (∑ k : Fin n, stdDev (X k) ψ ^ 2)

theorem rmsStd_nonneg {n : ℕ} (X : Fin n → Matrix d d ℂ) (ψ : Ket d) : 0 ≤ rmsStd X ψ :=
  Real.sqrt_nonneg _

theorem rmsStd_sq {n : ℕ} (X : Fin n → Matrix d d ℂ) (ψ : Ket d) :
    rmsStd X ψ ^ 2 = ∑ k : Fin n, stdDev (X k) ψ ^ 2 :=
  Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)

/-- CHSH expectation value `⟨CHSH⟩ = ⟨A₀B₀⟩ + ⟨A₀B₁⟩ + ⟨A₁B₀⟩ - ⟨A₁B₁⟩`. -/
def chshVal (A₀ A₁ B₀ B₁ : Matrix d d ℂ) (ψ : Ket d) : ℝ :=
  expVal (A₀ * B₀) ψ + expVal (A₀ * B₁) ψ + expVal (A₁ * B₀) ψ - expVal (A₁ * B₁) ψ

/-- CHSH factorized (product-of-means) term `⟨CHSH⟩_L = ⟨A₀⟩(⟨B₀⟩+⟨B₁⟩) + ⟨A₁⟩(⟨B₀⟩-⟨B₁⟩)`. -/
def chshLocal (A₀ A₁ B₀ B₁ : Matrix d d ℂ) (ψ : Ket d) : ℝ :=
  expVal A₀ ψ * (expVal B₀ ψ + expVal B₁ ψ) + expVal A₁ ψ * (expVal B₀ ψ - expVal B₁ ψ)

/-- **CHSH Covariance–Uncertainty Link (Eqs. 3, 9, 10 of Hsu 2024)**:
For arbitrary finite-dimensional commuting Hermitian observables `A₀, A₁` and `B₀, B₁`,
`|⟨CHSH⟩ - ⟨CHSH⟩_L| ≤ √2 · √(ΔA₀² + ΔA₁²) · √(ΔB₀² + ΔB₁²)`. -/
theorem chsh_cov_le_joint_uncertainty {A₀ A₁ B₀ B₁ : Matrix d d ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hc00 : A₀ * B₀ = B₀ * A₀) (hc01 : A₀ * B₁ = B₁ * A₀)
    (hc10 : A₁ * B₀ = B₀ * A₁) (hc11 : A₁ * B₁ = B₁ * A₁)
    (ψ : Ket d) :
    |chshVal A₀ A₁ B₀ B₁ ψ - chshLocal A₀ A₁ B₀ B₁ ψ| ≤
      Real.sqrt 2 * Real.sqrt (stdDev A₀ ψ ^ 2 + stdDev A₁ ψ ^ 2) *
        Real.sqrt (stdDev B₀ ψ ^ 2 + stdDev B₁ ψ ^ 2) := by
  set u₀ := centeredVec A₀ ψ
  set u₁ := centeredVec A₁ ψ
  set v₀ := centeredVec B₀ ψ
  set v₁ := centeredVec B₁ ψ
  have h00 := (av_correlator_identity hA₀ hB₀ hc00 ψ).1
  have h01 := (av_correlator_identity hA₀ hB₁ hc01 ψ).1
  have h10 := (av_correlator_identity hA₁ hB₀ hc10 ψ).1
  have h11 := (av_correlator_identity hA₁ hB₁ hc11 ψ).1
  have hdiff : chshVal A₀ A₁ B₀ B₁ ψ - chshLocal A₀ A₁ B₀ B₁ ψ =
      (ketInner u₀ (v₀ + v₁)).re + (ketInner u₁ (v₀ - v₁)).re := by
    rw [ketInner_add_right, ketInner_sub_right, Complex.add_re, Complex.sub_re]
    unfold chshVal chshLocal
    linarith
  rw [hdiff]
  have htri : |(ketInner u₀ (v₀ + v₁)).re + (ketInner u₁ (v₀ - v₁)).re| ≤
      ketNorm u₀ * ketNorm (v₀ + v₁) + ketNorm u₁ * ketNorm (v₀ - v₁) := by
    calc
      |(ketInner u₀ (v₀ + v₁)).re + (ketInner u₁ (v₀ - v₁)).re|
        ≤ |(ketInner u₀ (v₀ + v₁)).re| + |(ketInner u₁ (v₀ - v₁)).re| := abs_add_le _ _
      _ ≤ ketNorm u₀ * ketNorm (v₀ + v₁) + ketNorm u₁ * ketNorm (v₀ - v₁) :=
          add_le_add (abs_re_ketInner_le_mul_norm _ _) (abs_re_ketInner_le_mul_norm _ _)
  have hcs :
      ketNorm u₀ * ketNorm (v₀ + v₁) + ketNorm u₁ * ketNorm (v₀ - v₁) ≤
        Real.sqrt (ketNormSq u₀ + ketNormSq u₁) *
          Real.sqrt (ketNormSq (v₀ + v₁) + ketNormSq (v₀ - v₁)) := by
    have hsq :
        (ketNorm u₀ * ketNorm (v₀ + v₁) + ketNorm u₁ * ketNorm (v₀ - v₁)) ^ 2 ≤
          (ketNormSq u₀ + ketNormSq u₁) * (ketNormSq (v₀ + v₁) + ketNormSq (v₀ - v₁)) := by
      have hu0 : ketNorm u₀ ^ 2 = ketNormSq u₀ := ketNorm_sq u₀
      have hu1 : ketNorm u₁ ^ 2 = ketNormSq u₁ := ketNorm_sq u₁
      have hp : ketNorm (v₀ + v₁) ^ 2 = ketNormSq (v₀ + v₁) := ketNorm_sq _
      have hm : ketNorm (v₀ - v₁) ^ 2 = ketNormSq (v₀ - v₁) := ketNorm_sq _
      have hlag :
          (ketNorm u₀ ^ 2 + ketNorm u₁ ^ 2) * (ketNorm (v₀ + v₁) ^ 2 + ketNorm (v₀ - v₁) ^ 2) -
            (ketNorm u₀ * ketNorm (v₀ + v₁) + ketNorm u₁ * ketNorm (v₀ - v₁)) ^ 2 =
          (ketNorm u₀ * ketNorm (v₀ - v₁) - ketNorm u₁ * ketNorm (v₀ + v₁)) ^ 2 := by ring
      rw [← hu0, ← hu1, ← hp, ← hm]
      nlinarith [sq_nonneg (ketNorm u₀ * ketNorm (v₀ - v₁) - ketNorm u₁ * ketNorm (v₀ + v₁))]
    have hsqrt := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq (add_nonneg (mul_nonneg (ketNorm_nonneg _) (ketNorm_nonneg _))
          (mul_nonneg (ketNorm_nonneg _) (ketNorm_nonneg _))),
        Real.sqrt_mul (add_nonneg (ketNormSq_nonneg _) (ketNormSq_nonneg _))] at hsqrt
    exact hsqrt
  have hpar : ketNormSq (v₀ + v₁) + ketNormSq (v₀ - v₁) = 2 * (ketNormSq v₀ + ketNormSq v₁) :=
    ketNormSq_add_add_sub v₀ v₁
  have hrhs :
      Real.sqrt (ketNormSq u₀ + ketNormSq u₁) *
        Real.sqrt (ketNormSq (v₀ + v₁) + ketNormSq (v₀ - v₁)) =
      Real.sqrt 2 * Real.sqrt (stdDev A₀ ψ ^ 2 + stdDev A₁ ψ ^ 2) *
        Real.sqrt (stdDev B₀ ψ ^ 2 + stdDev B₁ ψ ^ 2) := by
    rw [hpar, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hu0 : stdDev A₀ ψ ^ 2 = ketNormSq u₀ := ketNorm_sq u₀
    have hu1 : stdDev A₁ ψ ^ 2 = ketNormSq u₁ := ketNorm_sq u₁
    have hv0 : stdDev B₀ ψ ^ 2 = ketNormSq v₀ := ketNorm_sq v₀
    have hv1 : stdDev B₁ ψ ^ 2 = ketNormSq v₁ := ketNorm_sq v₁
    rw [hu0, hu1, hv0, hv1]
    ring
  linarith

/-- **Global algebraic Tsirelson inequality (strengthening Hsu 2024, Eq. 6)**:
For all `a₀, a₁, b₀, b₁ ∈ [-1, 1]`,
`|a₀(b₀ + b₁) + a₁(b₀ - b₁)| + √2 √(2 - a₀² - a₁²) √(2 - b₀² - b₁²) ≤ 2√2`. -/
theorem global_chsh_tsirelson_algebraic {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : |a₀| ≤ 1) (ha₁ : |a₁| ≤ 1) (hb₀ : |b₀| ≤ 1) (hb₁ : |b₁| ≤ 1) :
    |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| +
      Real.sqrt 2 * Real.sqrt (2 - a₀ ^ 2 - a₁ ^ 2) * Real.sqrt (2 - b₀ ^ 2 - b₁ ^ 2) ≤
      2 * Real.sqrt 2 := by
  have ha0sq : a₀ ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha₀]
  have ha1sq : a₁ ^ 2 ≤ 1 := by nlinarith [abs_le.mp ha₁]
  have hb0sq : b₀ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hb₀]
  have hb1sq : b₁ ^ 2 ≤ 1 := by nlinarith [abs_le.mp hb₁]
  have hA_nn : 0 ≤ 2 - a₀ ^ 2 - a₁ ^ 2 := by linarith
  have hB_nn : 0 ≤ 2 - b₀ ^ 2 - b₁ ^ 2 := by linarith
  have haux : ∀ s : ℝ, s ^ 2 = 1 →
      s * (a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)) +
        Real.sqrt 2 * Real.sqrt (2 - a₀ ^ 2 - a₁ ^ 2) * Real.sqrt (2 - b₀ ^ 2 - b₁ ^ 2) ≤
        2 * Real.sqrt 2 := by
    intro s hs
    set p₁ : ℝ := s * a₀
    set p₂ : ℝ := s * a₁
    set p₃ : ℝ := Real.sqrt (2 - a₀ ^ 2 - a₁ ^ 2)
    set q₁ : ℝ := (b₀ + b₁) / Real.sqrt 2
    set q₂ : ℝ := (b₀ - b₁) / Real.sqrt 2
    set q₃ : ℝ := Real.sqrt (2 - b₀ ^ 2 - b₁ ^ 2)
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have hs2sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
    have hp : p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2 = 2 := by
      have hp3 : p₃ ^ 2 = 2 - a₀ ^ 2 - a₁ ^ 2 := Real.sq_sqrt hA_nn
      dsimp only [p₁, p₂]
      linear_combination (a₀ ^ 2 + a₁ ^ 2) * hs + hp3
    have hq : q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2 = 2 := by
      have hq3 : q₃ ^ 2 = 2 - b₀ ^ 2 - b₁ ^ 2 := Real.sq_sqrt hB_nn
      dsimp only [q₁, q₂]
      rw [div_pow, div_pow, hs2sq]
      linarith
    have hcs : p₁ * q₁ + p₂ * q₂ + p₃ * q₃ ≤ 2 := by
      have hsq : (p₁ * q₁ + p₂ * q₂ + p₃ * q₃) ^ 2 ≤ (p₁ ^ 2 + p₂ ^ 2 + p₃ ^ 2) * (q₁ ^ 2 + q₂ ^ 2 + q₃ ^ 2) := by
        nlinarith [sq_nonneg (p₁ * q₂ - p₂ * q₁), sq_nonneg (p₁ * q₃ - p₃ * q₁),
          sq_nonneg (p₂ * q₃ - p₃ * q₂)]
      rw [hp, hq] at hsq
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hcs (Real.sqrt_nonneg 2)
    have hlhs : Real.sqrt 2 * (p₁ * q₁ + p₂ * q₂ + p₃ * q₃) =
        s * (a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)) +
          Real.sqrt 2 * Real.sqrt (2 - a₀ ^ 2 - a₁ ^ 2) * Real.sqrt (2 - b₀ ^ 2 - b₁ ^ 2) := by
      dsimp only [p₁, p₂, p₃, q₁, q₂, q₃]
      field_simp [hs2]
    linarith
  rcases le_total 0 (a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)) with h | h
  · rw [abs_of_nonneg h]
    simpa using haux 1 (by norm_num)
  · rw [abs_of_nonpos h]
    simpa using haux (-1) (by norm_num)

/-- **CHSH Tsirelson Bound from Variance Link (Eq. 6 of Hsu 2024)**:
For any commuting dichotomic Hermitian observables `A₀, A₁, B₀, B₁` (`A_x² = B_y² = I`),
`|⟨CHSH⟩| ≤ |⟨CHSH⟩_L| + √2 ΔA_{rms,2} ΔB_{rms,2} ≤ 2√2`. -/
theorem chsh_tsirelson_bound {A₀ A₁ B₀ B₁ : Matrix d d ℂ}
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀sq : A₀ * A₀ = 1) (hA₁sq : A₁ * A₁ = 1)
    (hB₀sq : B₀ * B₀ = 1) (hB₁sq : B₁ * B₁ = 1)
    (hc00 : A₀ * B₀ = B₀ * A₀) (hc01 : A₀ * B₁ = B₁ * A₀)
    (hc10 : A₁ * B₀ = B₀ * A₁) (hc11 : A₁ * B₁ = B₁ * A₁)
    (ψ : Ket d) :
    |chshVal A₀ A₁ B₀ B₁ ψ| ≤ 2 * Real.sqrt 2 := by
  have hcov := chsh_cov_le_joint_uncertainty hA₀ hA₁ hB₀ hB₁ hc00 hc01 hc10 hc11 ψ
  have htri : |chshVal A₀ A₁ B₀ B₁ ψ| ≤
      |chshLocal A₀ A₁ B₀ B₁ ψ| + |chshVal A₀ A₁ B₀ B₁ ψ - chshLocal A₀ A₁ B₀ B₁ ψ| := by
    have := abs_add_le (chshLocal A₀ A₁ B₀ B₁ ψ) (chshVal A₀ A₁ B₀ B₁ ψ - chshLocal A₀ A₁ B₀ B₁ ψ)
    simpa using this
  have hAvar : stdDev A₀ ψ ^ 2 + stdDev A₁ ψ ^ 2 = 2 - expVal A₀ ψ ^ 2 - expVal A₁ ψ ^ 2 := by
    rw [stdDev_sq_of_sq_one hA₀ hA₀sq, stdDev_sq_of_sq_one hA₁ hA₁sq]; ring
  have hBvar : stdDev B₀ ψ ^ 2 + stdDev B₁ ψ ^ 2 = 2 - expVal B₀ ψ ^ 2 - expVal B₁ ψ ^ 2 := by
    rw [stdDev_sq_of_sq_one hB₀ hB₀sq, stdDev_sq_of_sq_one hB₁ hB₁sq]; ring
  have hts := global_chsh_tsirelson_algebraic
    (abs_expVal_le_one_of_sq_one hA₀ hA₀sq ψ)
    (abs_expVal_le_one_of_sq_one hA₁ hA₁sq ψ)
    (abs_expVal_le_one_of_sq_one hB₀ hB₀sq ψ)
    (abs_expVal_le_one_of_sq_one hB₁ hB₁sq ψ)
  rw [hAvar, hBvar] at hcov
  unfold chshLocal at htri hcov
  linarith

/-- **Explicit two-qubit Tsirelson saturation witness (Eq. 7 of Hsu 2024)**:
On `|Φ⁺⟩ = (|00⟩ + |11⟩)/√2` with `B₀ = I ⊗ σ_z`, `B₁ = I ⊗ σ_x`,
`A₀ = ((σ_z + σ_x)/√2) ⊗ I`, `A₁ = ((σ_z - σ_x)/√2) ⊗ I`, we have
`⟨CHSH⟩ = 2√2` and `⟨CHSH⟩_L = 0`. -/
theorem chsh_tsirelson_witness :
    ∃ (A₀ A₁ B₀ B₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (ψ : Ket (Fin 2 × Fin 2)),
      A₀.IsHermitian ∧ A₁.IsHermitian ∧ B₀.IsHermitian ∧ B₁.IsHermitian ∧
      A₀ * A₀ = 1 ∧ A₁ * A₁ = 1 ∧ B₀ * B₀ = 1 ∧ B₁ * B₁ = 1 ∧
      A₀ * B₀ = B₀ * A₀ ∧ A₀ * B₁ = B₁ * A₀ ∧ A₁ * B₀ = B₀ * A₁ ∧ A₁ * B₁ = B₁ * A₁ ∧
      chshVal A₀ A₁ B₀ B₁ ψ = 2 * Real.sqrt 2 ∧ chshLocal A₀ A₁ B₀ B₁ ψ = 0 := by
  let sZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]
  let sX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
  let invS2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
  let a0m : Matrix (Fin 2) (Fin 2) ℂ := invS2 • (sZ + sX)
  let a1m : Matrix (Fin 2) (Fin 2) ℂ := invS2 • (sZ - sX)
  let A₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.kroneckerMap (· * ·) a0m 1
  let A₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.kroneckerMap (· * ·) a1m 1
  let B₀ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.kroneckerMap (· * ·) 1 sZ
  let B₁ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.kroneckerMap (· * ·) 1 sX
  let ψ : Ket (Fin 2 × Fin 2) :=
    ⟨fun p => if p.1 = p.2 then invS2 else 0, by
      have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
      have hnorm : ‖invS2‖ ^ 2 = 1 / 2 := by
        dsimp only [invS2]
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < 1 / Real.sqrt 2),
          div_pow, one_pow, hs2]
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
        zero_ne_one, one_ne_zero, norm_zero, zero_pow (by norm_num : 2 ≠ 0), hnorm]
      norm_num⟩
  have hs2sqC : invS2 * invS2 = (1 / 2 : ℂ) := by
    dsimp only [invS2]
    rw [← Complex.ofReal_mul]
    have : (1 / Real.sqrt 2) * (1 / Real.sqrt 2) = 1 / 2 := by
      rw [← sq, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    rw [this]; norm_num
  have ha0sq : a0m * a0m = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a0m, sZ, sX, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination 2 * hs2sqC
  have ha1sq : a1m * a1m = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [a1m, sZ, sX, Matrix.mul_apply, Fin.sum_univ_two] <;>
      linear_combination 2 * hs2sqC
  have hsZsq : sZ * sZ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hsXsq : sX * sX = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [sX, Matrix.mul_apply, Fin.sum_univ_two]
  have hA₀H : A₀.IsHermitian := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [A₀, a0m, sZ, sX, invS2]
  have hA₁H : A₁.IsHermitian := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [A₁, a1m, sZ, sX, invS2]
  have hB₀H : B₀.IsHermitian := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [B₀, sZ]
  have hB₁H : B₁.IsHermitian := by
    ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
    fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
      simp [B₁, sX]
  have hev : ∀ (M N : Matrix (Fin 2) (Fin 2) ℂ),
      expVal (Matrix.kroneckerMap (· * ·) M N) ψ =
        ((M 0 0 * N 0 0 + M 0 1 * N 0 1 + M 1 0 * N 1 0 + M 1 1 * N 1 1).re) / 2 := by
    intro M N
    have hinner : ketInner (ψ : Fin 2 × Fin 2 → ℂ)
        (Matrix.kroneckerMap (· * ·) M N *ᵥ (ψ : Fin 2 × Fin 2 → ℂ)) =
        (1 / 2 : ℂ) * (M 0 0 * N 0 0 + M 0 1 * N 0 1 + M 1 0 * N 1 0 + M 1 1 * N 1 1) := by
      have hψval : ∀ a b : Fin 2, (ψ : Fin 2 × Fin 2 → ℂ) (a, b) = if a = b then invS2 else 0 :=
        fun _ _ => rfl
      have hconj : star invS2 = invS2 := by
        dsimp only [invS2]; rw [Complex.star_def, Complex.conj_ofReal]
      unfold ketInner Matrix.mulVec
      simp only [dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, Pi.star_apply,
        hψval, ↓reduceIte, zero_ne_one, one_ne_zero, star_zero, mul_zero, zero_mul, add_zero,
        zero_add, Matrix.kroneckerMap_apply, hconj]
      linear_combination (M 0 0 * N 0 0 + M 0 1 * N 0 1 + M 1 0 * N 1 0 + M 1 1 * N 1 1) * hs2sqC
    unfold expVal
    rw [hinner]
    simp [Complex.mul_re]
    ring
  refine ⟨A₀, A₁, B₀, B₁, ψ, hA₀H, hA₁H, hB₀H, hB₁H, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← Matrix.mul_kronecker_mul, ha0sq, Matrix.one_mul, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, ha1sq, Matrix.one_mul, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hsZsq, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, hsXsq, Matrix.one_kronecker_one]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  · rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul,
      Matrix.one_mul, Matrix.mul_one]
  · unfold chshVal
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    simp only [Matrix.mul_one, Matrix.one_mul]
    rw [hev a0m sZ, hev a0m sX, hev a1m sZ, hev a1m sX]
    simp only [a0m, a1m, sZ, sX, invS2, Matrix.smul_apply, Matrix.add_apply, Matrix.sub_apply,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, smul_eq_mul, Complex.add_re, Complex.sub_re, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im, Complex.neg_re,
      Complex.neg_im, Complex.zero_re, Complex.zero_im]
    have hs2 : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hpos : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hpos]
    nlinarith [hs2]
  · have hA₀0 : expVal A₀ ψ = 0 := by
      dsimp only [A₀]
      rw [hev a0m 1]
      simp [a0m, sZ, sX, invS2]
    have hA₁0 : expVal A₁ ψ = 0 := by
      dsimp only [A₁]
      rw [hev a1m 1]
      simp [a1m, sZ, sX, invS2]
    unfold chshLocal
    rw [hA₀0, hA₁0]
    ring

/-- **Pearson CHSH inequality (Eq. 8 of Hsu 2024)**:
For commuting Hermitian observables with positive standard deviations,
`|r_CHSH| ≤ √(2 + 2 cos λ_B) + √(2 - 2 cos λ_B) ≤ 2√2`, where `cos λ_B = Re ⟨ψ_{B₀}^⊥ | ψ_{B₁}^⊥⟩`. -/
theorem pearson_chsh_bound {A₀ A₁ B₀ B₁ : Matrix d d ℂ} (ψ : Ket d)
    (hA₀ : A₀.IsHermitian) (hA₁ : A₁.IsHermitian)
    (hB₀ : B₀.IsHermitian) (hB₁ : B₁.IsHermitian)
    (hA₀p : 0 < stdDev A₀ ψ) (hA₁p : 0 < stdDev A₁ ψ)
    (hB₀p : 0 < stdDev B₀ ψ) (hB₁p : 0 < stdDev B₁ ψ)
    (hc00 : A₀ * B₀ = B₀ * A₀) (hc01 : A₀ * B₁ = B₁ * A₀)
    (hc10 : A₁ * B₀ = B₀ * A₁) (hc11 : A₁ * B₁ = B₁ * A₁) :
    let r : Matrix d d ℂ → Matrix d d ℂ → ℝ := fun X Y =>
      (expVal (X * Y) ψ - expVal X ψ * expVal Y ψ) / (stdDev X ψ * stdDev Y ψ)
    let cB : ℝ := (ketInner (avPerp B₀ ψ) (avPerp B₁ ψ)).re
    |r A₀ B₀ + r A₀ B₁ + r A₁ B₀ - r A₁ B₁| ≤
      Real.sqrt (2 + 2 * cB) + Real.sqrt (2 - 2 * cB) ∧
      Real.sqrt (2 + 2 * cB) + Real.sqrt (2 - 2 * cB) ≤ 2 * Real.sqrt 2 := by
  intro r cB
  have hunitA0 : ketNorm (avPerp A₀ ψ) = 1 := (aharonov_vaidman_identity hA₀ ψ).2.2 hA₀p
  have hunitA1 : ketNorm (avPerp A₁ ψ) = 1 := (aharonov_vaidman_identity hA₁ ψ).2.2 hA₁p
  have hunitB0 : ketNorm (avPerp B₀ ψ) = 1 := (aharonov_vaidman_identity hB₀ ψ).2.2 hB₀p
  have hunitB1 : ketNorm (avPerp B₁ ψ) = 1 := (aharonov_vaidman_identity hB₁ ψ).2.2 hB₁p
  have hr_eq : ∀ {X Y : Matrix d d ℂ}, X.IsHermitian → Y.IsHermitian → X * Y = Y * X →
      0 < stdDev X ψ → 0 < stdDev Y ψ →
      r X Y = (ketInner (avPerp X ψ) (avPerp Y ψ)).re := by
    intro X Y hX hY hXY hXp hYp
    have h := (av_correlator_identity hX hY hXY ψ).2.2
    dsimp only [r]
    have hmul : stdDev X ψ * stdDev Y ψ ≠ 0 := (mul_pos hXp hYp).ne'
    have hsub : expVal (X * Y) ψ - expVal X ψ * expVal Y ψ =
        stdDev X ψ * stdDev Y ψ * (ketInner (avPerp X ψ) (avPerp Y ψ)).re := by linarith
    rw [hsub]
    field_simp [hmul]
  have hsum : r A₀ B₀ + r A₀ B₁ + r A₁ B₀ - r A₁ B₁ =
      (ketInner (avPerp A₀ ψ) (avPerp B₀ ψ + avPerp B₁ ψ)).re +
        (ketInner (avPerp A₁ ψ) (avPerp B₀ ψ - avPerp B₁ ψ)).re := by
    rw [hr_eq hA₀ hB₀ hc00 hA₀p hB₀p, hr_eq hA₀ hB₁ hc01 hA₀p hB₁p,
      hr_eq hA₁ hB₀ hc10 hA₁p hB₀p, hr_eq hA₁ hB₁ hc11 hA₁p hB₁p,
      ketInner_add_right, ketInner_sub_right, Complex.add_re, Complex.sub_re]
    ring
  have hB0sq : ketNormSq (avPerp B₀ ψ) = 1 := by
    rw [← ketNorm_sq, hunitB0, one_pow]
  have hB1sq : ketNormSq (avPerp B₁ ψ) = 1 := by
    rw [← ketNorm_sq, hunitB1, one_pow]
  have hplus : ketNorm (avPerp B₀ ψ + avPerp B₁ ψ) = Real.sqrt (2 + 2 * cB) := by
    unfold ketNorm
    rw [ketNormSq_add_eq, hB0sq, hB1sq]
    congr 1; ring
  have hminus : ketNorm (avPerp B₀ ψ - avPerp B₁ ψ) = Real.sqrt (2 - 2 * cB) := by
    unfold ketNorm
    rw [ketNormSq_sub_eq, hB0sq, hB1sq]
    congr 1; ring
  constructor
  · rw [hsum]
    calc
      |(ketInner (avPerp A₀ ψ) (avPerp B₀ ψ + avPerp B₁ ψ)).re +
          (ketInner (avPerp A₁ ψ) (avPerp B₀ ψ - avPerp B₁ ψ)).re|
        ≤ |(ketInner (avPerp A₀ ψ) (avPerp B₀ ψ + avPerp B₁ ψ)).re| +
            |(ketInner (avPerp A₁ ψ) (avPerp B₀ ψ - avPerp B₁ ψ)).re| := abs_add_le _ _
      _ ≤ ketNorm (avPerp A₀ ψ) * ketNorm (avPerp B₀ ψ + avPerp B₁ ψ) +
            ketNorm (avPerp A₁ ψ) * ketNorm (avPerp B₀ ψ - avPerp B₁ ψ) :=
          add_le_add (abs_re_ketInner_le_mul_norm _ _) (abs_re_ketInner_le_mul_norm _ _)
      _ = Real.sqrt (2 + 2 * cB) + Real.sqrt (2 - 2 * cB) := by
          rw [hunitA0, hunitA1, one_mul, one_mul, hplus, hminus]
  · have hcBle : |cB| ≤ 1 := by
      have h := abs_re_ketInner_le_mul_norm (avPerp B₀ ψ) (avPerp B₁ ψ)
      rw [hunitB0, hunitB1, mul_one] at h
      exact h
    have h1 : 0 ≤ 2 + 2 * cB := by linarith [(abs_le.mp hcBle).1]
    have h2 : 0 ≤ 2 - 2 * cB := by linarith [(abs_le.mp hcBle).2]
    have hsq : (Real.sqrt (2 + 2 * cB) + Real.sqrt (2 - 2 * cB)) ^ 2 ≤ (2 * Real.sqrt 2) ^ 2 := by
      have hprod : Real.sqrt (2 + 2 * cB) * Real.sqrt (2 - 2 * cB) ≤ 2 := by
        rw [← Real.sqrt_mul h1]
        have hle4 : (2 + 2 * cB) * (2 - 2 * cB) ≤ 4 := by nlinarith [sq_nonneg cB]
        have := Real.sqrt_le_sqrt hle4
        simpa [show (4 : ℝ) = 2 ^ 2 by norm_num] using this
      rw [add_sq, Real.sq_sqrt h1, Real.sq_sqrt h2, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    nlinarith [Real.sqrt_nonneg (2 + 2 * cB), Real.sqrt_nonneg (2 - 2 * cB), Real.sqrt_nonneg 2]

end CHSHAndGlobalTsirelson

section ChainedBellAndMerminKlyshko

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Chained Bell value `⟨c-Bell⟩ = ⟨A₀B₀⟩ - ⟨A₀B_{n-1}⟩ + ∑_{k=1}^{n-1} (⟨A_k B_{k-1}⟩ + ⟨A_k B_k⟩)`
for `n ≥ 2` settings per party (Hsu 2024, Eq. 11). -/
def chainedBellVal {n : ℕ} (hn : 2 ≤ n) (A B : Fin n → Matrix d d ℂ) (ψ : Ket d) : ℝ :=
  ∑ k : Fin n,
    if h : k.val = 0 then
      expVal (A k * B ⟨0, by omega⟩) ψ - expVal (A k * B ⟨n - 1, by omega⟩) ψ
    else
      expVal (A k * B ⟨k.val - 1, by omega⟩) ψ + expVal (A k * B k) ψ

/-- Local factorized Chained Bell value `⟨c-Bell⟩_L`. -/
def chainedBellLocal {n : ℕ} (hn : 2 ≤ n) (a b : Fin n → ℝ) : ℝ :=
  ∑ k : Fin n,
    if h : k.val = 0 then
      a k * (b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩)
    else
      a k * (b ⟨k.val - 1, by omega⟩ + b k)

/-- **Classical Chained Bell local bound (Hsu 2024, p. 8)**:
For any `n ≥ 2` and any `a_k, b_k ∈ [-1, 1]`, `|⟨c-Bell⟩_L| ≤ 2n - 2`. -/
theorem chainedBellLocal_bound {n : ℕ} (hn : 2 ≤ n) (a b : Fin n → ℝ)
    (ha : ∀ k, |a k| ≤ 1) (hb : ∀ k, |b k| ≤ 1) :
    |chainedBellLocal hn a b| ≤ 2 * (n : ℝ) - 2 := by
  have hstep : ∀ k : Fin n,
      |if k.val = 0 then a k * (b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩)
        else a k * (b ⟨k.val - 1, by omega⟩ + b k)| ≤
      if k.val = 0 then |b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩|
      else |b ⟨k.val - 1, by omega⟩ + b k| := by
    intro k
    split_ifs
    · rw [abs_mul]
      calc |a k| * |b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩|
        ≤ 1 * |b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩| :=
            mul_le_mul_of_nonneg_right (ha k) (abs_nonneg _)
        _ = _ := one_mul _
    · rw [abs_mul]
      calc |a k| * |b ⟨k.val - 1, by omega⟩ + b k|
        ≤ 1 * |b ⟨k.val - 1, by omega⟩ + b k| :=
            mul_le_mul_of_nonneg_right (ha k) (abs_nonneg _)
        _ = _ := one_mul _
  have h1 : |chainedBellLocal hn a b| ≤
      |b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩| +
        ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n), |b ⟨k.val - 1, by omega⟩ + b k| := by
    unfold chainedBellLocal
    calc
      |∑ k : Fin n, if k.val = 0 then a k * (b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩)
          else a k * (b ⟨k.val - 1, by omega⟩ + b k)|
        ≤ ∑ k : Fin n, |if k.val = 0 then a k * (b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩)
          else a k * (b ⟨k.val - 1, by omega⟩ + b k)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ k : Fin n, if k.val = 0 then |b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩|
          else |b ⟨k.val - 1, by omega⟩ + b k| := Finset.sum_le_sum fun k _ => hstep k
      _ = |b ⟨0, by omega⟩ - b ⟨n - 1, by omega⟩| +
            ∑ k ∈ Finset.univ.erase (⟨0, by omega⟩ : Fin n),
              |b ⟨k.val - 1, by omega⟩ + b k| := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (⟨0, by omega⟩ : Fin n))]
          simp only [↓reduceIte]
          congr 1
          refine Finset.sum_congr rfl fun k hk => ?_
          have hk0 : k.val ≠ 0 := fun h => (Finset.mem_erase.mp hk).1 (Fin.ext h)
          simp [hk0]
  have hchain : ∀ m : ℕ, (hm : 1 ≤ m) → (hmn : m ≤ n) →
      |b ⟨0, by omega⟩ - b ⟨m - 1, by omega⟩| +
        ∑ k ∈ Finset.univ.filter (fun k : Fin n => 1 ≤ k.val ∧ k.val < m),
          |b ⟨k.val - 1, by omega⟩ + b k| ≤ 2 * (m : ℝ) - 2 := by
    intro m hm hmn
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0
        have hempty : Finset.univ.filter (fun k : Fin n => 1 ≤ k.val ∧ k.val < 1) = ∅ := by
          ext k; simp; omega
        rw [hempty, Finset.sum_empty, add_zero, sub_self, abs_zero]
        norm_num
      · have hm1 : 1 ≤ m := by omega
        have hsplit :
            Finset.univ.filter (fun k : Fin n => 1 ≤ k.val ∧ k.val < m + 1) =
              insert (⟨m, by omega⟩ : Fin n)
                (Finset.univ.filter (fun k : Fin n => 1 ≤ k.val ∧ k.val < m)) := by
          ext k
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
          omega
        have hnotmem : (⟨m, by omega⟩ : Fin n) ∉
            Finset.univ.filter (fun k : Fin n => 1 ≤ k.val ∧ k.val < m) := by
          simp
        rw [hsplit, Finset.sum_insert hnotmem]
        have hih := ih hm1 (by omega)
        have hkey : |b ⟨0, by omega⟩ - b ⟨m, by omega⟩| + |b ⟨m - 1, by omega⟩ + b ⟨m, by omega⟩| ≤
            |b ⟨0, by omega⟩ - b ⟨m - 1, by omega⟩| + 2 := by
          have hb0 := abs_le.mp (hb ⟨0, by omega⟩)
          have hbm1 := abs_le.mp (hb ⟨m - 1, by omega⟩)
          have hbm := abs_le.mp (hb ⟨m, by omega⟩)
          set x := b ⟨0, by omega⟩
          set y := b ⟨m - 1, by omega⟩
          set z := b ⟨m, by omega⟩
          rcases le_total x z with h1 | h1
          · rw [abs_of_nonpos (show x - z ≤ 0 by linarith)]
            rcases le_total 0 (y + z) with h2 | h2
            · rw [abs_of_nonneg h2]
              rcases le_total x y with h3 | h3
              · rw [abs_of_nonpos (show x - y ≤ 0 by linarith)]; linarith
              · rw [abs_of_nonneg (show 0 ≤ x - y by linarith)]; linarith
            · rw [abs_of_nonpos h2]
              rcases le_total x y with h3 | h3
              · rw [abs_of_nonpos (show x - y ≤ 0 by linarith)]; linarith
              · rw [abs_of_nonneg (show 0 ≤ x - y by linarith)]; linarith
          · rw [abs_of_nonneg (show 0 ≤ x - z by linarith)]
            rcases le_total 0 (y + z) with h2 | h2
            · rw [abs_of_nonneg h2]
              rcases le_total x y with h3 | h3
              · rw [abs_of_nonpos (show x - y ≤ 0 by linarith)]; linarith
              · rw [abs_of_nonneg (show 0 ≤ x - y by linarith)]; linarith
            · rw [abs_of_nonpos h2]
              rcases le_total x y with h3 | h3
              · rw [abs_of_nonpos (show x - y ≤ 0 by linarith)]; linarith
              · rw [abs_of_nonneg (show 0 ≤ x - y by linarith)]; linarith
        push_cast
        linarith
  have hfilter :
      Finset.univ.erase (⟨0, by omega⟩ : Fin n) =
        Finset.univ.filter (fun k : Fin n => 1 ≤ k.val ∧ k.val < n) := by
    ext k
    simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_filter, true_and,
      ne_eq, Fin.ext_iff]
    omega
  rw [hfilter] at h1
  exact h1.trans (hchain n (by omega) le_rfl)

/-- **Chained Bell Covariance–Uncertainty Link (Eq. 11 of Hsu 2024)**:
For any `n ≥ 2` and commuting Hermitian observables `A, B : Fin n → Matrix d d ℂ`,
`|⟨c-Bell⟩ - ⟨c-Bell⟩_L| ≤ √2 · ΔA_{rms,n} · √(ΔB_{rms,n}² + ∑_{j=0}^{n-1} ΔB_j ΔB_{j+1} cos λ_j)`
`≤ √2 · ΔA_{rms,n} · √(ΔB_{rms,n}² + ∑_{j=0}^{n-1} ΔB_j ΔB_{j+1})`. -/
theorem chainedBell_cov_le_uncertainty {n : ℕ} (hn : 2 ≤ n)
    (A B : Fin n → Matrix d d ℂ)
    (hA : ∀ k, (A k).IsHermitian) (hB : ∀ k, (B k).IsHermitian)
    (hcomm : ∀ j k, A j * B k = B k * A j) (ψ : Ket d) :
    let cross : Fin n → ℝ := fun k =>
      if _h : k.val = 0 then
        -(ketInner (centeredVec (B ⟨0, by omega⟩) ψ) (centeredVec (B ⟨n - 1, by omega⟩) ψ)).re
      else
        (ketInner (centeredVec (B ⟨k.val - 1, by omega⟩) ψ) (centeredVec (B k) ψ)).re
    let crossAbs : Fin n → ℝ := fun k =>
      if _h : k.val = 0 then
        stdDev (B ⟨0, by omega⟩) ψ * stdDev (B ⟨n - 1, by omega⟩) ψ
      else
        stdDev (B ⟨k.val - 1, by omega⟩) ψ * stdDev (B k) ψ
    |chainedBellVal hn A B ψ - chainedBellLocal hn (fun k => expVal (A k) ψ) (fun k => expVal (B k) ψ)| ≤
      Real.sqrt 2 * rmsStd A ψ * Real.sqrt (rmsStd B ψ ^ 2 + ∑ k : Fin n, cross k) ∧
    Real.sqrt 2 * rmsStd A ψ * Real.sqrt (rmsStd B ψ ^ 2 + ∑ k : Fin n, cross k) ≤
      Real.sqrt 2 * rmsStd A ψ * Real.sqrt (rmsStd B ψ ^ 2 + ∑ k : Fin n, crossAbs k) := by
  intro cross crossAbs
  let w : Fin n → d → ℂ := fun k =>
    if h : k.val = 0 then
      centeredVec (B ⟨0, by omega⟩) ψ - centeredVec (B ⟨n - 1, by omega⟩) ψ
    else
      centeredVec (B ⟨k.val - 1, by omega⟩) ψ + centeredVec (B k) ψ
  have hdiff :
      chainedBellVal hn A B ψ - chainedBellLocal hn (fun k => expVal (A k) ψ) (fun k => expVal (B k) ψ) =
        ∑ k : Fin n, (ketInner (centeredVec (A k) ψ) (w k)).re := by
    unfold chainedBellVal chainedBellLocal
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    by_cases hk : k.val = 0
    · simp only [hk, ↓reduceDIte, w, ketInner_sub_right, Complex.sub_re]
      have h1 := (av_correlator_identity (hA k) (hB ⟨0, by omega⟩) (hcomm k _) ψ).1
      have h2 := (av_correlator_identity (hA k) (hB ⟨n - 1, by omega⟩) (hcomm k _) ψ).1
      linarith
    · simp only [hk, ↓reduceDIte, w, ketInner_add_right, Complex.add_re]
      have h1 := (av_correlator_identity (hA k) (hB ⟨k.val - 1, by omega⟩) (hcomm k _) ψ).1
      have h2 := (av_correlator_identity (hA k) (hB k) (hcomm k k) ψ).1
      linarith
  have hw_sum : ∑ k : Fin n, ketNormSq (w k) = 2 * (rmsStd B ψ ^ 2 + ∑ k : Fin n, cross k) := by
    have hterm : ∀ k : Fin n, ketNormSq (w k) =
        (if k.val = 0 then
          stdDev (B ⟨0, by omega⟩) ψ ^ 2 + stdDev (B ⟨n - 1, by omega⟩) ψ ^ 2
        else
          stdDev (B ⟨k.val - 1, by omega⟩) ψ ^ 2 + stdDev (B k) ψ ^ 2) + 2 * cross k := by
      intro k
      by_cases hk : k.val = 0
      · simp only [w, cross, hk, ↓reduceDIte, ↓reduceIte, ketNormSq_sub_eq]
        have h0 : stdDev (B ⟨0, by omega⟩) ψ ^ 2 = ketNormSq (centeredVec (B ⟨0, by omega⟩) ψ) :=
          ketNorm_sq _
        have h1 : stdDev (B ⟨n - 1, by omega⟩) ψ ^ 2 = ketNormSq (centeredVec (B ⟨n - 1, by omega⟩) ψ) :=
          ketNorm_sq _
        linarith
      · simp only [w, cross, hk, ↓reduceDIte, ↓reduceIte, ketNormSq_add_eq]
        have h0 : stdDev (B ⟨k.val - 1, by omega⟩) ψ ^ 2 =
            ketNormSq (centeredVec (B ⟨k.val - 1, by omega⟩) ψ) := ketNorm_sq _
        have h1 : stdDev (B k) ψ ^ 2 = ketNormSq (centeredVec (B k) ψ) := ketNorm_sq _
        linarith
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum]
    have hshift :
        ∑ k : Fin n,
          (if k.val = 0 then
            stdDev (B ⟨0, by omega⟩) ψ ^ 2 + stdDev (B ⟨n - 1, by omega⟩) ψ ^ 2
          else
            stdDev (B ⟨k.val - 1, by omega⟩) ψ ^ 2 + stdDev (B k) ψ ^ 2) =
        2 * ∑ k : Fin n, stdDev (B k) ψ ^ 2 := by
      let prev : Fin n ≃ Fin n :=
        { toFun := fun k => if h : k.val = 0 then ⟨n - 1, by omega⟩ else ⟨k.val - 1, by omega⟩
          invFun := fun k => if h : k.val + 1 < n then ⟨k.val + 1, h⟩ else ⟨0, by omega⟩
          left_inv := fun k => by
            by_cases h : k.val = 0
            · simp only [h, ↓reduceDIte]
              have hnot : ¬ (n - 1 + 1 < n) := by omega
              simp only [hnot, ↓reduceDIte]
              exact Fin.ext (by dsimp; omega)
            · simp only [h, ↓reduceDIte]
              have hlt : k.val - 1 + 1 < n := by omega
              simp only [hlt, ↓reduceDIte]
              exact Fin.ext (by dsimp; omega)
          right_inv := fun k => by
            by_cases h : k.val + 1 < n
            · simp only [h, ↓reduceDIte]
              have hne : k.val + 1 ≠ 0 := by omega
              simp only [hne, ↓reduceDIte]
              exact Fin.ext (by show k.val + 1 - 1 = k.val; omega)
            · simp only [h, ↓reduceDIte]
              exact Fin.ext (by show n - 1 = k.val; omega) }
      have heq :
          ∑ k : Fin n,
            (if k.val = 0 then
              stdDev (B ⟨0, by omega⟩) ψ ^ 2 + stdDev (B ⟨n - 1, by omega⟩) ψ ^ 2
            else
              stdDev (B ⟨k.val - 1, by omega⟩) ψ ^ 2 + stdDev (B k) ψ ^ 2) =
          ∑ k : Fin n, (stdDev (B (prev k)) ψ ^ 2 + stdDev (B k) ψ ^ 2) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hk : k.val = 0
        · have hk0 : k = ⟨0, by omega⟩ := Fin.ext hk
          simp [prev, hk0, add_comm]
        · simp [prev, hk]
      rw [heq, Finset.sum_add_distrib, Equiv.sum_comp prev (fun k => stdDev (B k) ψ ^ 2), two_mul]
    rw [hshift, rmsStd_sq]
    ring
  have h1 :
      |chainedBellVal hn A B ψ - chainedBellLocal hn (fun k => expVal (A k) ψ) (fun k => expVal (B k) ψ)| ≤
        Real.sqrt 2 * rmsStd A ψ * Real.sqrt (rmsStd B ψ ^ 2 + ∑ k : Fin n, cross k) := by
    rw [hdiff]
    have htri : |∑ k : Fin n, (ketInner (centeredVec (A k) ψ) (w k)).re| ≤
        ∑ k : Fin n, stdDev (A k) ψ * ketNorm (w k) := by
      calc
        |∑ k : Fin n, (ketInner (centeredVec (A k) ψ) (w k)).re|
          ≤ ∑ k : Fin n, |(ketInner (centeredVec (A k) ψ) (w k)).re| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ k : Fin n, stdDev (A k) ψ * ketNorm (w k) :=
            Finset.sum_le_sum fun k _ => abs_re_ketInner_le_mul_norm _ _
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin n))
      (fun k => stdDev (A k) ψ) (fun k => ketNorm (w k))
    have hcs_sqrt : ∑ k : Fin n, stdDev (A k) ψ * ketNorm (w k) ≤
        Real.sqrt (∑ k : Fin n, stdDev (A k) ψ ^ 2) * Real.sqrt (∑ k : Fin n, ketNormSq (w k)) := by
      have hsq : (∑ k : Fin n, stdDev (A k) ψ * ketNorm (w k)) ^ 2 ≤
          (∑ k : Fin n, stdDev (A k) ψ ^ 2) * (∑ k : Fin n, ketNormSq (w k)) := by
        simpa [ketNorm_sq] using hcs
      have hs := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_sq (Finset.sum_nonneg fun k _ => mul_nonneg (stdDev_nonneg _ _) (ketNorm_nonneg _)),
        Real.sqrt_mul (Finset.sum_nonneg fun k _ => sq_nonneg _)] at hs
      exact hs
    have h2nn : 0 ≤ rmsStd B ψ ^ 2 + ∑ k : Fin n, cross k := by
      have hwnn : 0 ≤ ∑ k : Fin n, ketNormSq (w k) := Finset.sum_nonneg fun k _ => ketNormSq_nonneg _
      linarith [hw_sum]
    have hrhs : Real.sqrt (∑ k : Fin n, stdDev (A k) ψ ^ 2) * Real.sqrt (∑ k : Fin n, ketNormSq (w k)) =
        Real.sqrt 2 * rmsStd A ψ * Real.sqrt (rmsStd B ψ ^ 2 + ∑ k : Fin n, cross k) := by
      rw [hw_sum, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
      unfold rmsStd; ring
    linarith
  have h2 :
      Real.sqrt 2 * rmsStd A ψ * Real.sqrt (rmsStd B ψ ^ 2 + ∑ k : Fin n, cross k) ≤
        Real.sqrt 2 * rmsStd A ψ * Real.sqrt (rmsStd B ψ ^ 2 + ∑ k : Fin n, crossAbs k) := by
    have hcross_le : ∀ k : Fin n, cross k ≤ crossAbs k := by
      intro k
      by_cases hk : k.val = 0
      · simp only [cross, crossAbs, hk, ↓reduceDIte]
        have h := abs_re_ketInner_le_mul_norm
          (centeredVec (B ⟨0, by omega⟩) ψ) (centeredVec (B ⟨n - 1, by omega⟩) ψ)
        exact (neg_le.mp (abs_le.mp h).1)
      · simp only [cross, crossAbs, hk, ↓reduceDIte]
        exact re_ketInner_le_mul_norm _ _
    have hsum_le : ∑ k : Fin n, cross k ≤ ∑ k : Fin n, crossAbs k :=
      Finset.sum_le_sum fun k _ => hcross_le k
    refine mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by linarith))
      (mul_nonneg (Real.sqrt_nonneg 2) (rmsStd_nonneg A ψ))
  exact ⟨h1, h2⟩

/-- **Recursive Mermin–Klyshko Bell operator statistical bound (Hsu 2024, Eq. 12)**:
For a recursive split `B_n = B_k (B_{n-k} + B'_{n-k}) + B'_k (B_{n-k} - B'_{n-k})` with commuting
sub-party operators, `|⟨B_n⟩ - ⟨B_n⟩_L| ≤ √2 · B_{rms}^{(k)} · B_{rms}^{(n-k)}`, and whenever
`⟨B_k²⟩, ⟨B_k'²⟩ ≤ R_k` and `⟨B_{n-k}²⟩, ⟨B_{n-k}'²⟩ ≤ R_{n-k}`,
`|⟨B_n⟩| ≤ 2√2 √(R_k R_{n-k})` (specializing to `2^{3(n-1)/2}` for `R_m = 2^{3(m-1)}`). -/
theorem merminKlyshko_recursive_tsirelson_bound {Bk Bk' Bnk Bnk' : Matrix d d ℂ}
    (hBk : Bk.IsHermitian) (hBk' : Bk'.IsHermitian)
    (hBnk : Bnk.IsHermitian) (hBnk' : Bnk'.IsHermitian)
    (hc00 : Bk * Bnk = Bnk * Bk) (hc01 : Bk * Bnk' = Bnk' * Bk)
    (hc10 : Bk' * Bnk = Bnk * Bk') (hc11 : Bk' * Bnk' = Bnk' * Bk')
    (ψ : Ket d) {Rk Rnk : ℝ} (hRk_nn : 0 ≤ Rk) (hRnk_nn : 0 ≤ Rnk)
    (hBk2 : expVal (Bk * Bk) ψ ≤ Rk) (hBk'2 : expVal (Bk' * Bk') ψ ≤ Rk)
    (hBnk2 : expVal (Bnk * Bnk) ψ ≤ Rnk) (hBnk'2 : expVal (Bnk' * Bnk') ψ ≤ Rnk) :
    |chshVal Bk Bk' Bnk Bnk' ψ| ≤ 2 * Real.sqrt 2 * Real.sqrt (Rk * Rnk) := by
  by_cases hRk0 : Rk = 0
  · subst hRk0
    have ha0 : expVal Bk ψ ^ 2 ≤ 0 := by
      have := stdDev_sq_eq hBk ψ; nlinarith [sq_nonneg (stdDev Bk ψ)]
    have ha1 : expVal Bk' ψ ^ 2 ≤ 0 := by
      have := stdDev_sq_eq hBk' ψ; nlinarith [sq_nonneg (stdDev Bk' ψ)]
    have hsd0 : stdDev Bk ψ = 0 := by
      have := stdDev_sq_eq hBk ψ; nlinarith [sq_nonneg (stdDev Bk ψ), sq_nonneg (expVal Bk ψ)]
    have hsd1 : stdDev Bk' ψ = 0 := by
      have := stdDev_sq_eq hBk' ψ; nlinarith [sq_nonneg (stdDev Bk' ψ), sq_nonneg (expVal Bk' ψ)]
    have he0 : expVal Bk ψ = 0 := sq_eq_zero_iff.mp (le_antisymm ha0 (sq_nonneg _))
    have he1 : expVal Bk' ψ = 0 := sq_eq_zero_iff.mp (le_antisymm ha1 (sq_nonneg _))
    have hcov := chsh_cov_le_joint_uncertainty hBk hBk' hBnk hBnk' hc00 hc01 hc10 hc11 ψ
    rw [hsd0, hsd1] at hcov
    have hloc : chshLocal Bk Bk' Bnk Bnk' ψ = 0 := by unfold chshLocal; rw [he0, he1]; ring
    rw [hloc, sub_zero] at hcov
    simpa using hcov
  · by_cases hRnk0 : Rnk = 0
    · subst hRnk0
      have hb0 : expVal Bnk ψ ^ 2 ≤ 0 := by
        have := stdDev_sq_eq hBnk ψ; nlinarith [sq_nonneg (stdDev Bnk ψ)]
      have hb1 : expVal Bnk' ψ ^ 2 ≤ 0 := by
        have := stdDev_sq_eq hBnk' ψ; nlinarith [sq_nonneg (stdDev Bnk' ψ)]
      have hsd0 : stdDev Bnk ψ = 0 := by
        have := stdDev_sq_eq hBnk ψ; nlinarith [sq_nonneg (stdDev Bnk ψ), sq_nonneg (expVal Bnk ψ)]
      have hsd1 : stdDev Bnk' ψ = 0 := by
        have := stdDev_sq_eq hBnk' ψ; nlinarith [sq_nonneg (stdDev Bnk' ψ), sq_nonneg (expVal Bnk' ψ)]
      have he0 : expVal Bnk ψ = 0 := sq_eq_zero_iff.mp (le_antisymm hb0 (sq_nonneg _))
      have he1 : expVal Bnk' ψ = 0 := sq_eq_zero_iff.mp (le_antisymm hb1 (sq_nonneg _))
      have hcov := chsh_cov_le_joint_uncertainty hBk hBk' hBnk hBnk' hc00 hc01 hc10 hc11 ψ
      rw [hsd0, hsd1] at hcov
      have hloc : chshLocal Bk Bk' Bnk Bnk' ψ = 0 := by unfold chshLocal; rw [he0, he1]; ring
      rw [hloc, sub_zero] at hcov
      simpa using hcov
    · have hRkpos : 0 < Rk := lt_of_le_of_ne hRk_nn (Ne.symm hRk0)
      have hRnkpos : 0 < Rnk := lt_of_le_of_ne hRnk_nn (Ne.symm hRnk0)
      set rk := Real.sqrt Rk
      set rnk := Real.sqrt Rnk
      have hrkpos : 0 < rk := Real.sqrt_pos.mpr hRkpos
      have hrnkpos : 0 < rnk := Real.sqrt_pos.mpr hRnkpos
      set a₀ := expVal Bk ψ / rk
      set a₁ := expVal Bk' ψ / rk
      set b₀ := expVal Bnk ψ / rnk
      set b₁ := expVal Bnk' ψ / rnk
      have ha₀ : |a₀| ≤ 1 := by
        have hsq : expVal Bk ψ ^ 2 ≤ Rk := by
          have := stdDev_sq_eq hBk ψ; nlinarith [sq_nonneg (stdDev Bk ψ)]
        rw [abs_div, abs_of_pos hrkpos, div_le_one hrkpos]
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
      have ha₁ : |a₁| ≤ 1 := by
        have hsq : expVal Bk' ψ ^ 2 ≤ Rk := by
          have := stdDev_sq_eq hBk' ψ; nlinarith [sq_nonneg (stdDev Bk' ψ)]
        rw [abs_div, abs_of_pos hrkpos, div_le_one hrkpos]
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
      have hb₀ : |b₀| ≤ 1 := by
        have hsq : expVal Bnk ψ ^ 2 ≤ Rnk := by
          have := stdDev_sq_eq hBnk ψ; nlinarith [sq_nonneg (stdDev Bnk ψ)]
        rw [abs_div, abs_of_pos hrnkpos, div_le_one hrnkpos]
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
      have hb₁ : |b₁| ≤ 1 := by
        have hsq : expVal Bnk' ψ ^ 2 ≤ Rnk := by
          have := stdDev_sq_eq hBnk' ψ; nlinarith [sq_nonneg (stdDev Bnk' ψ)]
        rw [abs_div, abs_of_pos hrnkpos, div_le_one hrnkpos]
        simpa [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt hsq
      have hts := global_chsh_tsirelson_algebraic ha₀ ha₁ hb₀ hb₁
      have hcov := chsh_cov_le_joint_uncertainty hBk hBk' hBnk hBnk' hc00 hc01 hc10 hc11 ψ
      have htri : |chshVal Bk Bk' Bnk Bnk' ψ| ≤
          |chshLocal Bk Bk' Bnk Bnk' ψ| +
            |chshVal Bk Bk' Bnk Bnk' ψ - chshLocal Bk Bk' Bnk Bnk' ψ| := by
        have := abs_add_le (chshLocal Bk Bk' Bnk Bnk' ψ)
          (chshVal Bk Bk' Bnk Bnk' ψ - chshLocal Bk Bk' Bnk Bnk' ψ)
        simpa using this
      have hloc_scale : |chshLocal Bk Bk' Bnk Bnk' ψ| =
          (rk * rnk) * |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| := by
        have hEq : chshLocal Bk Bk' Bnk Bnk' ψ = (rk * rnk) * (a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)) := by
          unfold chshLocal; dsimp only [a₀, a₁, b₀, b₁]
          field_simp [hrkpos.ne', hrnkpos.ne']
        rw [hEq, abs_mul, abs_of_pos (mul_pos hrkpos hrnkpos)]
      have hA_le : Real.sqrt (stdDev Bk ψ ^ 2 + stdDev Bk' ψ ^ 2) ≤
          rk * Real.sqrt (2 - a₀ ^ 2 - a₁ ^ 2) := by
        have h1 : stdDev Bk ψ ^ 2 + stdDev Bk' ψ ^ 2 ≤ Rk * (2 - a₀ ^ 2 - a₁ ^ 2) := by
          rw [stdDev_sq_eq hBk ψ, stdDev_sq_eq hBk' ψ]
          have hsq : rk ^ 2 = Rk := Real.sq_sqrt hRk_nn
          have heq : Rk * (2 - a₀ ^ 2 - a₁ ^ 2) = 2 * Rk - expVal Bk ψ ^ 2 - expVal Bk' ψ ^ 2 := by
            dsimp only [a₀, a₁]; rw [div_pow, div_pow, hsq]; field_simp [hRkpos.ne']
          linarith
        have hs := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_mul hRk_nn] at hs
      have hB_le : Real.sqrt (stdDev Bnk ψ ^ 2 + stdDev Bnk' ψ ^ 2) ≤
          rnk * Real.sqrt (2 - b₀ ^ 2 - b₁ ^ 2) := by
        have h1 : stdDev Bnk ψ ^ 2 + stdDev Bnk' ψ ^ 2 ≤ Rnk * (2 - b₀ ^ 2 - b₁ ^ 2) := by
          rw [stdDev_sq_eq hBnk ψ, stdDev_sq_eq hBnk' ψ]
          have hsq : rnk ^ 2 = Rnk := Real.sq_sqrt hRnk_nn
          have heq : Rnk * (2 - b₀ ^ 2 - b₁ ^ 2) = 2 * Rnk - expVal Bnk ψ ^ 2 - expVal Bnk' ψ ^ 2 := by
            dsimp only [b₀, b₁]; rw [div_pow, div_pow, hsq]; field_simp [hRnkpos.ne']
          linarith
        have hs := Real.sqrt_le_sqrt h1
        rwa [Real.sqrt_mul hRnk_nn] at hs
      have hprod_le :
          Real.sqrt 2 * Real.sqrt (stdDev Bk ψ ^ 2 + stdDev Bk' ψ ^ 2) *
            Real.sqrt (stdDev Bnk ψ ^ 2 + stdDev Bnk' ψ ^ 2) ≤
          (rk * rnk) * (Real.sqrt 2 * Real.sqrt (2 - a₀ ^ 2 - a₁ ^ 2) * Real.sqrt (2 - b₀ ^ 2 - b₁ ^ 2)) := by
        have hmul := mul_le_mul hA_le hB_le (Real.sqrt_nonneg _)
          (mul_nonneg hrkpos.le (Real.sqrt_nonneg _))
        have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.sqrt_nonneg 2)
        linarith
      have hfinal := mul_le_mul_of_nonneg_left hts (mul_pos hrkpos hrnkpos).le
      have hrr : rk * rnk = Real.sqrt (Rk * Rnk) := (Real.sqrt_mul hRk_nn Rnk).symm
      rw [hrr] at hfinal hloc_scale hprod_le
      linarith

/-- **Mermin–Klyshko power-law bound (Eq. 12 of Hsu 2024)**:
Substituting `R_k = 2^{3(k-1)}` and `R_{n-k} = 2^{3(n-k-1)}` yields `|⟨B_n⟩| ≤ 2^{3(n-1)/2}`. -/
theorem merminKlyshko_eq12_power {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {Bk Bk' Bm Bm' : Matrix d d ℂ}
    (hBk : Bk.IsHermitian) (hBk' : Bk'.IsHermitian)
    (hBm : Bm.IsHermitian) (hBm' : Bm'.IsHermitian)
    (hc00 : Bk * Bm = Bm * Bk) (hc01 : Bk * Bm' = Bm' * Bk)
    (hc10 : Bk' * Bm = Bm * Bk') (hc11 : Bk' * Bm' = Bm' * Bk')
    (ψ : Ket d)
    (hBk2 : expVal (Bk * Bk) ψ ≤ (2 : ℝ) ^ (3 * (k - 1)))
    (hBk'2 : expVal (Bk' * Bk') ψ ≤ (2 : ℝ) ^ (3 * (k - 1)))
    (hBm2 : expVal (Bm * Bm) ψ ≤ (2 : ℝ) ^ (3 * (m - 1)))
    (hBm'2 : expVal (Bm' * Bm') ψ ≤ (2 : ℝ) ^ (3 * (m - 1))) :
    |chshVal Bk Bk' Bm Bm' ψ| ≤ Real.sqrt ((2 : ℝ) ^ (3 * (k + m - 1))) := by
  have h := merminKlyshko_recursive_tsirelson_bound hBk hBk' hBm hBm' hc00 hc01 hc10 hc11 ψ
    (by positivity) (by positivity) hBk2 hBk'2 hBm2 hBm'2
  have heq : 2 * Real.sqrt 2 * Real.sqrt ((2 : ℝ) ^ (3 * (k - 1)) * (2 : ℝ) ^ (3 * (m - 1))) =
      Real.sqrt ((2 : ℝ) ^ (3 * (k + m - 1))) := by
    have h8 : 2 * Real.sqrt 2 = Real.sqrt ((2 : ℝ) ^ 3) := by
      have : (2 : ℝ) ^ 3 = 2 ^ 2 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
    rw [h8, ← Real.sqrt_mul (by positivity), ← pow_add, ← pow_add]
    congr 2
    omega
  linarith

/-- **Classical Mermin–Klyshko local bound (Hsu 2024, p. 9)**:
If `|a₀|, |a₁| ≤ 2^{k-1}` and `|b₀|, |b₁| ≤ 2^{m-1}`, then
`|a₀(b₀ + b₁) + a₁(b₀ - b₁)| ≤ 2^{k + m - 1}`. -/
theorem merminKlyshko_local_bound {k m : ℕ} (hk : 1 ≤ k) (hm : 1 ≤ m)
    {a₀ a₁ b₀ b₁ : ℝ}
    (ha₀ : |a₀| ≤ (2 : ℝ) ^ (k - 1)) (ha₁ : |a₁| ≤ (2 : ℝ) ^ (k - 1))
    (hb₀ : |b₀| ≤ (2 : ℝ) ^ (m - 1)) (hb₁ : |b₁| ≤ (2 : ℝ) ^ (m - 1)) :
    |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| ≤ (2 : ℝ) ^ (k + m - 1) := by
  have htri : |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)| ≤
      (2 : ℝ) ^ (k - 1) * (|b₀ + b₁| + |b₀ - b₁|) := by
    calc
      |a₀ * (b₀ + b₁) + a₁ * (b₀ - b₁)|
        ≤ |a₀ * (b₀ + b₁)| + |a₁ * (b₀ - b₁)| := abs_add_le _ _
      _ = |a₀| * |b₀ + b₁| + |a₁| * |b₀ - b₁| := by rw [abs_mul, abs_mul]
      _ ≤ (2 : ℝ) ^ (k - 1) * |b₀ + b₁| + (2 : ℝ) ^ (k - 1) * |b₀ - b₁| :=
          add_le_add (mul_le_mul_of_nonneg_right ha₀ (abs_nonneg _))
            (mul_le_mul_of_nonneg_right ha₁ (abs_nonneg _))
      _ = (2 : ℝ) ^ (k - 1) * (|b₀ + b₁| + |b₀ - b₁|) := by ring
  have hsum : |b₀ + b₁| + |b₀ - b₁| ≤ 2 * (2 : ℝ) ^ (m - 1) := by
    have h0 := abs_le.mp hb₀
    have h1 := abs_le.mp hb₁
    rcases le_total 0 (b₀ + b₁) with hp | hp <;> rcases le_total 0 (b₀ - b₁) with hm' | hm'
    · rw [abs_of_nonneg hp, abs_of_nonneg hm']; linarith
    · rw [abs_of_nonneg hp, abs_of_nonpos hm']; linarith
    · rw [abs_of_nonpos hp, abs_of_nonneg hm']; linarith
    · rw [abs_of_nonpos hp, abs_of_nonpos hm']; linarith
  have hpow : (2 : ℝ) ^ (k - 1) * (2 * (2 : ℝ) ^ (m - 1)) = (2 : ℝ) ^ (k + m - 1) := by
    have : 2 * (2 : ℝ) ^ (m - 1) = (2 : ℝ) ^ m := by
      have hm_eq : m = (m - 1) + 1 := by omega
      conv_rhs => rw [hm_eq, pow_succ']
    rw [this, ← pow_add]
    congr 1; omega
  have hmul := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (k - 1))
  linarith

end ChainedBellAndMerminKlyshko

end QatlibQuantumInformation.Papers.BellUncert24

end
