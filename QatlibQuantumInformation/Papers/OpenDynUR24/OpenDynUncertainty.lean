module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.LinearAlgebra.Matrix.PosDef

/-!
# Tradeoff Relations in Open Quantum Dynamics via Robertson, Maccone–Pati, and Robertson–Schrödinger Uncertainty Relations

Formalization of Tomohiro Nishiyama and Yoshihiko Hasegawa,
*"Tradeoff Relations in Open Quantum Dynamics via Robertson, Maccone-Pati, and
Robertson-Schrödinger Uncertainty Relations"*,
J. Phys. A: Math. Theor. 57, 415301 (2024), `arXiv:2402.09680v2`.

## Main Results Formalized

1. **Pure-state uncertainty relations** (arbitrary finite-dimensional Hermitian observables
   `A, B : Matrix d d ℂ`, unit state `ψ`, orthogonal unit state `ψ⊥`):
   - `robertson_schrodinger_eq36` (**Eq. (36)**): Robertson–Schrödinger uncertainty relation.
   - `robertson_eq1` (**Eq. (1)**): Robertson uncertainty relation.
   - `maccone_pati_sum_eq21` (**Eq. (21)**): Maccone–Pati sum-type uncertainty relation (`±`).
   - `maccone_pati_prod_eq22` (**Eq. (22)**) and `maccone_pati_prod_tighter_than_robertson`:
     Maccone–Pati product-type uncertainty relation and its tightening of Eq. (1).
2. **Projector & Ehrenfest identities** for `P₀ = |Ψ(0)⟩⟨Ψ(0)|` and any observable `A`:
   - `proj_expectation_variance`: `⟨P₀⟩ = |γ|²`, `Var(P₀) = |γ|²(1 - |γ|²)`,
     `⟨Ψ|P₀|Ψ⊥⟩ = γ ⟨Ψ(0)|Ψ⊥⟩`, `⟨{P₀, H}⟩ = 2 Re(γ ⟨Ψ(0)|H|Ψ⟩)` (**Eq. (41)**).
3. **Open Quantum Dynamics TURs and QSLs** via the scaled cMPS unitary dilation (Table 1):
   - `robertson_tur_eq18` (**Eq. (18)**) & `robertson_qsl_eq19` (**Eq. (19)**).
   - `maccone_pati_sum_tur_eq30` (**Eq. (30)**) & `maccone_pati_prod_tur_eq31` (**Eq. (31)**),
     plus `maccone_pati_prod_tur_tighter_eq18`.
   - `maccone_pati_qsl_rate_eq34`, `maccone_pati_qsl_eq34` (**Eqs. (34)–(35)**),
     plus `maccone_pati_qsl_tighter_eq19`.
   - `robertson_schrodinger_sys_tur_eq38` (**Eq. (38)**) &
     `robertson_schrodinger_field_tur_eq40` (**Eq. (40)**),
     plus `robertson_schrodinger_field_tur_tighter_eq18`.
   - `robertson_schrodinger_qsl_rate_eq42`, `robertson_schrodinger_qsl_eq42` (**Eqs. (42)–(43)**),
     plus `robertson_schrodinger_qsl_tighter_eq19`.
4. **Closed-System Limit & Mandelstam–Tamm Bound** (**Eqs. (2) and (44)**):
   - `closed_limit_mandelstam_tamm_eq2_eq44`: with `B(t) = 4 t² Var(H_S)`, Eq. (19) reduces to
     `τ J H_S K ≥ arccos(|⟨ψ(τ)|ψ(0)⟩|)` and `τ ≥ π / (2 J H_S K)` for orthogonal states.
-/

@[expose] public section

namespace QatlibQuantumInformation.Papers.OpenDynUR24

open scoped Matrix BigOperators

section PureStateUR

variable {d : Type} [Fintype d]

/-- Inner product `⟨φ | ψ⟩ = ∑_i conj(φ_i) * ψ_i` on `ℂ^d`. -/
def ketInner (φ ψ : d → ℂ) : ℂ := star φ ⬝ᵥ ψ

/-- A state vector `ψ : d → ℂ` is normalized if `⟨ψ | ψ⟩ = 1`. -/
def IsUnitKet (ψ : d → ℂ) : Prop := ketInner ψ ψ = 1

/-- Complex expectation value `⟨ψ | A | ψ⟩`. -/
def expValC (A : Matrix d d ℂ) (ψ : d → ℂ) : ℂ := ketInner ψ (A.mulVec ψ)

/-- Real expectation value `Re ⟨ψ | A | ψ⟩` (equals `⟨ψ | A | ψ⟩` for Hermitian `A`). -/
def expVal (A : Matrix d d ℂ) (ψ : d → ℂ) : ℝ := (expValC A ψ).re

/-- Commutator `[A, B] = A B - B A`. -/
def comm (A B : Matrix d d ℂ) : Matrix d d ℂ := A * B - B * A

/-- Anticommutator `{A, B} = A B + B A`. -/
def antiComm (A B : Matrix d d ℂ) : Matrix d d ℂ := A * B + B * A

/-- Centered observable `ΔA = A - ⟨A⟩ I`. -/
def centered [DecidableEq d] (A : Matrix d d ℂ) (ψ : d → ℂ) : Matrix d d ℂ :=
  A - (expVal A ψ : ℂ) • (1 : Matrix d d ℂ)

/-- Variance `⟦A⟧² = ⟨A²⟩ - ⟨A⟩²` of an observable `A` in state `ψ`. -/
def variance (A : Matrix d d ℂ) (ψ : d → ℂ) : ℝ :=
  expVal (A * A) ψ - expVal A ψ ^ 2

/-- Standard deviation `⟦A⟧ = √(variance A ψ)`. -/
noncomputable def stdDev (A : Matrix d d ℂ) (ψ : d → ℂ) : ℝ :=
  Real.sqrt (variance A ψ)

/-- Rank-1 ket-bra projector `|φ⟩⟨φ|`. -/
def ketProj (φ : d → ℂ) : Matrix d d ℂ :=
  Matrix.of fun i j => φ i * star (φ j)

theorem ketInner_conj_symm (φ ψ : d → ℂ) : star (ketInner φ ψ) = ketInner ψ φ := by
  simp only [ketInner, dotProduct, Pi.star_apply, star_sum, star_mul', star_star]
  refine Finset.sum_congr rfl fun i _ => mul_comm _ _

theorem ketInner_self_eq_sum_norm_sq (φ : d → ℂ) :
    ketInner φ φ = ((∑ i : d, ‖φ i‖ ^ 2 : ℝ) : ℂ) := by
  simp only [ketInner, dotProduct, Pi.star_apply]
  push_cast
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

theorem ketInner_self_re_nonneg (φ : d → ℂ) : 0 ≤ (ketInner φ φ).re := by
  rw [ketInner_self_eq_sum_norm_sq, Complex.ofReal_re]
  exact Finset.sum_nonneg fun i _ => sq_nonneg _

theorem ketInner_self_im_zero (φ : d → ℂ) : (ketInner φ φ).im = 0 := by
  rw [ketInner_self_eq_sum_norm_sq, Complex.ofReal_im]

theorem ketInner_add_left (x y z : d → ℂ) :
    ketInner (x + y) z = ketInner x z + ketInner y z := by
  simp [ketInner, dotProduct, add_mul, Finset.sum_add_distrib]

theorem ketInner_add_right (x y z : d → ℂ) :
    ketInner x (y + z) = ketInner x y + ketInner x z := by
  simp [ketInner, dotProduct, mul_add, Finset.sum_add_distrib]

theorem ketInner_sub_left (x y z : d → ℂ) :
    ketInner (x - y) z = ketInner x z - ketInner y z := by
  simp [ketInner, dotProduct, sub_mul, Finset.sum_sub_distrib]

theorem ketInner_sub_right (x y z : d → ℂ) :
    ketInner x (y - z) = ketInner x y - ketInner x z := by
  simp [ketInner, dotProduct, mul_sub, Finset.sum_sub_distrib]

theorem ketInner_smul_left (c : ℂ) (x y : d → ℂ) :
    ketInner (c • x) y = star c * ketInner x y := by
  simp only [ketInner, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, star_mul',
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem ketInner_smul_right (c : ℂ) (x y : d → ℂ) :
    ketInner x (c • y) = c * ketInner x y := by
  simp only [ketInner, dotProduct, Pi.star_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => by ring

theorem ketInner_mulVec_adj (M : Matrix d d ℂ) (φ ψ : d → ℂ) :
    ketInner (M.mulVec φ) ψ = ketInner φ (Mᴴ.mulVec ψ) := by
  simp only [ketInner, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
    Pi.star_apply, star_sum, star_mul', Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem ketInner_herm_mulVec {A : Matrix d d ℂ} (hA : A.IsHermitian) (φ ψ : d → ℂ) :
    ketInner (A.mulVec φ) ψ = ketInner φ (A.mulVec ψ) := by
  rw [ketInner_mulVec_adj, hA.eq]

theorem expValC_eq_ofReal {A : Matrix d d ℂ} (hA : A.IsHermitian) (ψ : d → ℂ) :
    expValC A ψ = (expVal A ψ : ℂ) := by
  have hstar : star (expValC A ψ) = expValC A ψ := by
    unfold expValC
    rw [ketInner_conj_symm, ketInner_herm_mulVec hA]
  have him : (expValC A ψ).im = 0 := by
    rw [Complex.star_def, Complex.conj_eq_iff_im] at hstar
    exact hstar
  exact Complex.ext (by simp [expVal]) (by simp [him])

/-- Cauchy–Schwarz inequality for `ketInner`: `‖⟨φ | ψ⟩‖² ≤ ⟨φ | φ⟩.re * ⟨ψ | ψ⟩.re`. -/
theorem ketInner_cauchy_schwarz (φ ψ : d → ℂ) :
    ‖ketInner φ ψ‖ ^ 2 ≤ (ketInner φ φ).re * (ketInner ψ ψ).re := by
  rw [ketInner_self_eq_sum_norm_sq φ, ketInner_self_eq_sum_norm_sq ψ,
    Complex.ofReal_re, Complex.ofReal_re]
  have h1 : ‖ketInner φ ψ‖ ≤ ∑ i : d, ‖φ i‖ * ‖ψ i‖ := by
    calc ‖∑ i : d, star (φ i) * ψ i‖
        ≤ ∑ i : d, ‖star (φ i) * ψ i‖ := norm_sum_le _ _
      _ = ∑ i : d, ‖φ i‖ * ‖ψ i‖ := by
            refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
  have h2 : (∑ i : d, ‖φ i‖ * ‖ψ i‖) ^ 2 ≤ (∑ i : d, ‖φ i‖ ^ 2) * (∑ i : d, ‖ψ i‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖φ i‖) (fun i => ‖ψ i‖)
  exact le_trans (pow_le_pow_left₀ (norm_nonneg _) h1 2) h2

/-- Bessel inequality against a single unit vector `e`: `‖⟨e | v⟩‖² ≤ ⟨v | v⟩.re`. -/
theorem ketInner_bessel_unit {e : d → ℂ} (he : IsUnitKet e) (v : d → ℂ) :
    ‖ketInner e v‖ ^ 2 ≤ (ketInner v v).re := by
  have hcs := ketInner_cauchy_schwarz e v
  rw [he, Complex.one_re, one_mul] at hcs
  exact hcs

section CenteredAndUR

variable [DecidableEq d]

theorem centered_isHermitian {A : Matrix d d ℂ} (hA : A.IsHermitian) (ψ : d → ℂ) :
    (centered A ψ).IsHermitian := by
  unfold centered
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_smul,
    Matrix.conjTranspose_one, hA.eq, Complex.star_def, Complex.conj_ofReal]

theorem variance_eq_centered_norm_sq {A : Matrix d d ℂ} (hA : A.IsHermitian)
    {ψ : d → ℂ} (hψ : IsUnitKet ψ) :
    variance A ψ = (ketInner ((centered A ψ).mulVec ψ) ((centered A ψ).mulVec ψ)).re := by
  have hAeq : expValC A ψ = (expVal A ψ : ℂ) := expValC_eq_ofReal hA ψ
  have hsq : ketInner ((centered A ψ).mulVec ψ) ((centered A ψ).mulVec ψ) =
      expValC (A * A) ψ - ((expVal A ψ : ℂ) ^ 2) := by
    rw [ketInner_herm_mulVec (centered_isHermitian hA ψ), Matrix.mulVec_mulVec]
    have hmul : centered A ψ * centered A ψ =
        A * A - (2 * (expVal A ψ : ℂ)) • A + ((expVal A ψ : ℂ) ^ 2) • (1 : Matrix d d ℂ) := by
      unfold centered
      ext i j
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [hmul]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ketInner_add_right, ketInner_sub_right, ketInner_smul_right]
    change expValC (A * A) ψ - 2 * (expVal A ψ : ℂ) * expValC A ψ +
      (expVal A ψ : ℂ) ^ 2 * ketInner ψ ψ = _
    rw [hAeq, hψ]; ring
  rw [hsq, Complex.sub_re]
  unfold variance expVal
  simp [sq]

theorem variance_nonneg {A : Matrix d d ℂ} (hA : A.IsHermitian)
    {ψ : d → ℂ} (hψ : IsUnitKet ψ) : 0 ≤ variance A ψ := by
  rw [variance_eq_centered_norm_sq hA hψ]
  exact ketInner_self_re_nonneg _

theorem stdDev_sq {A : Matrix d d ℂ} (hA : A.IsHermitian)
    {ψ : d → ℂ} (hψ : IsUnitKet ψ) : stdDev A ψ ^ 2 = variance A ψ :=
  Real.sq_sqrt (variance_nonneg hA hψ)

theorem centered_comm_eq {A B : Matrix d d ℂ} (ψ : d → ℂ) :
    comm (centered A ψ) (centered B ψ) = comm A B := by
  unfold comm centered
  ext i j
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
  ring

theorem centered_inner_decomp {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ψ : d → ℂ} (hψ : IsUnitKet ψ) :
    ketInner ((centered A ψ).mulVec ψ) ((centered B ψ).mulVec ψ) =
      (((expVal (antiComm A B) ψ / 2 - expVal A ψ * expVal B ψ) : ℝ) : ℂ) +
        expValC (comm A B) ψ / 2 := by
  have hAB : ketInner ((centered A ψ).mulVec ψ) ((centered B ψ).mulVec ψ) =
      expValC (A * B) ψ - (expVal A ψ : ℂ) * (expVal B ψ : ℂ) := by
    rw [ketInner_herm_mulVec (centered_isHermitian hA ψ), Matrix.mulVec_mulVec]
    have hmul : centered A ψ * centered B ψ =
        A * B - (expVal A ψ : ℂ) • B - (expVal B ψ : ℂ) • A +
          ((expVal A ψ : ℂ) * (expVal B ψ : ℂ)) • (1 : Matrix d d ℂ) := by
      unfold centered
      ext i j
      simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
        smul_eq_mul]
      ring
    rw [hmul]
    simp only [Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
      ketInner_add_right, ketInner_sub_right, ketInner_smul_right]
    change expValC (A * B) ψ - (expVal A ψ : ℂ) * expValC B ψ -
      (expVal B ψ : ℂ) * expValC A ψ + (expVal A ψ : ℂ) * (expVal B ψ : ℂ) * ketInner ψ ψ = _
    rw [expValC_eq_ofReal hA ψ, expValC_eq_ofReal hB ψ, hψ]; ring
  have hantiH : (antiComm A B).IsHermitian := by
    rw [Matrix.IsHermitian, antiComm, Matrix.conjTranspose_add, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_mul, hA.eq, hB.eq, add_comm]
  have hsplit : A * B = ((1 / 2 : ℂ)) • antiComm A B + ((1 / 2 : ℂ)) • comm A B := by
    unfold antiComm comm
    ext i j
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  have hAB_split : expValC (A * B) ψ = expValC (antiComm A B) ψ / 2 + expValC (comm A B) ψ / 2 := by
    unfold expValC
    rw [hsplit, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      ketInner_add_right, ketInner_smul_right, ketInner_smul_right]
    ring
  rw [hAB, hAB_split, expValC_eq_ofReal hantiH ψ]
  push_cast; ring

omit [DecidableEq d] in
theorem comm_expValC_re_zero {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (ψ : d → ℂ) : (expValC (comm A B) ψ).re = 0 := by
  have hskew : (comm A B)ᴴ = -(comm A B) := by
    unfold comm
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hA.eq, hB.eq]
    abel
  have hstar : star (expValC (comm A B) ψ) = -expValC (comm A B) ψ := by
    unfold expValC
    rw [ketInner_conj_symm, ketInner_mulVec_adj, hskew, Matrix.neg_mulVec]
    have hneg : ketInner ψ (-((comm A B).mulVec ψ)) = -ketInner ψ ((comm A B).mulVec ψ) := by
      simp [ketInner, dotProduct, Finset.sum_neg_distrib]
    exact hneg
  have hre := congrArg Complex.re hstar
  simp only [Complex.star_def, Complex.conj_re, Complex.neg_re] at hre
  linarith

/-- **Eq. (36) (Robertson–Schrödinger Uncertainty Relation)**:
`⟦A⟧² ⟦B⟧² ≥ (½ ⟨{A, B}⟩ - ⟨A⟩⟨B⟩)² + ¼ |⟨[A, B]⟩|²`. -/
theorem robertson_schrodinger_eq36 {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ψ : d → ℂ} (hψ : IsUnitKet ψ) :
    (expVal (antiComm A B) ψ / 2 - expVal A ψ * expVal B ψ) ^ 2 +
      ‖expValC (comm A B) ψ‖ ^ 2 / 4 ≤ variance A ψ * variance B ψ := by
  have hcs := ketInner_cauchy_schwarz ((centered A ψ).mulVec ψ) ((centered B ψ).mulVec ψ)
  rw [← variance_eq_centered_norm_sq hA hψ, ← variance_eq_centered_norm_sq hB hψ,
    centered_inner_decomp hA hB hψ] at hcs
  set x : ℝ := expVal (antiComm A B) ψ / 2 - expVal A ψ * expVal B ψ
  set z : ℂ := expValC (comm A B) ψ
  have hzre : z.re = 0 := comm_expValC_re_zero hA hB ψ
  have hnorm : ‖(x : ℂ) + z / 2‖ ^ 2 = x ^ 2 + ‖z‖ ^ 2 / 4 := by
    rw [Complex.sq_norm, Complex.normSq_apply, Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.div_ofNat_re, Complex.div_ofNat_im, hzre, zero_div, add_zero, zero_add]
    ring
  rw [hnorm] at hcs
  exact hcs

/-- **Eq. (1) (Robertson Uncertainty Relation)**:
`⟦A⟧² ⟦B⟧² ≥ ¼ |⟨[A, B]⟩|²`. -/
theorem robertson_eq1 {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) {ψ : d → ℂ} (hψ : IsUnitKet ψ) :
    ‖expValC (comm A B) ψ‖ ^ 2 / 4 ≤ variance A ψ * variance B ψ := by
  have hrs := robertson_schrodinger_eq36 hA hB hψ
  linarith [sq_nonneg (expVal (antiComm A B) ψ / 2 - expVal A ψ * expVal B ψ)]

/-- **Eq. (21) (Maccone–Pati Sum-Type Uncertainty Relation)**:
For any Hermitian `A, B`, unit state `ψ`, orthogonal unit state `ψ⊥` (`⟨ψ | ψ⊥⟩ = 0`), and
sign `s ∈ {-1, +1}` (encoded via `s : ℝ` with `s ^ 2 = 1`),
`⟦A⟧² + ⟦B⟧² ≥ s · Re(i ⟨[A, B]⟩) + |⟨ψ | (A + s i B) | ψ⊥⟩|²`. -/
theorem maccone_pati_sum_eq21 {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ψ ψ_perp : d → ℂ} (hψ : IsUnitKet ψ) (hperp : IsUnitKet ψ_perp)
    (horth : ketInner ψ ψ_perp = 0) {s : ℝ} (hs : s ^ 2 = 1) :
    s * (Complex.I * expValC (comm A B) ψ).re +
      ‖ketInner ψ ((A + ((s : ℂ) * Complex.I) • B).mulVec ψ_perp)‖ ^ 2 ≤
      variance A ψ + variance B ψ := by
  let u : d → ℂ := (centered A ψ).mulVec ψ
  let v : d → ℂ := (centered B ψ).mulVec ψ
  let w : d → ℂ := u - ((s : ℂ) * Complex.I) • v
  have hw_norm : (ketInner w w).re =
      variance A ψ + variance B ψ - s * (Complex.I * expValC (comm A B) ψ).re := by
    have hww : ketInner w w =
        ketInner u u + ketInner v v -
          ((s : ℂ) * Complex.I) * ketInner u v +
          ((s : ℂ) * Complex.I) * ketInner v u := by
      have hsc : star ((s : ℂ) * Complex.I) = -((s : ℂ) * Complex.I) := by
        simp [Complex.conj_I]
      have hmul : star ((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I) = 1 := by
        rw [hsc]
        have hsC : (s : ℂ) ^ 2 = 1 := by exact_mod_cast hs
        calc -((s : ℂ) * Complex.I) * ((s : ℂ) * Complex.I)
            = -((s : ℂ) ^ 2 * Complex.I ^ 2) := by ring
          _ = 1 := by rw [hsC, Complex.I_sq]; ring
      calc ketInner (u - ((s : ℂ) * Complex.I) • v) (u - ((s : ℂ) * Complex.I) • v)
          = ketInner u u - ((s : ℂ) * Complex.I) * ketInner u v -
              star ((s : ℂ) * Complex.I) * ketInner v u +
              star ((s : ℂ) * Complex.I) * (((s : ℂ) * Complex.I) * ketInner v v) := by
            simp only [ketInner_sub_left, ketInner_sub_right, ketInner_smul_left,
              ketInner_smul_right]
            ring
        _ = ketInner u u + ketInner v v -
              ((s : ℂ) * Complex.I) * ketInner u v +
              ((s : ℂ) * Complex.I) * ketInner v u := by
            rw [← mul_assoc, hmul, one_mul, hsc]; ring
    have hdiff : ketInner u v - ketInner v u = expValC (comm A B) ψ := by
      have hvu : ketInner v u = star (ketInner u v) := (ketInner_conj_symm u v).symm
      rw [hvu, centered_inner_decomp hA hB hψ]
      have hzre : (expValC (comm A B) ψ).re = 0 := comm_expValC_re_zero hA hB ψ
      have hzstar : star (expValC (comm A B) ψ) = -expValC (comm A B) ψ := by
        apply Complex.ext
        · simp [hzre]
        · simp
      simp only [map_add, map_div₀, Complex.star_def, Complex.conj_ofReal, map_ofNat]
      rw [← Complex.star_def, hzstar]; ring
    have hww' : ketInner w w =
        ketInner u u + ketInner v v - ((s : ℂ) * Complex.I) * expValC (comm A B) ψ := by
      rw [hww, ← hdiff]; ring
    rw [hww', Complex.sub_re, Complex.add_re, ← variance_eq_centered_norm_sq hA hψ,
      ← variance_eq_centered_norm_sq hB hψ]
    congr 1
    rw [mul_assoc, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  have hproj : ketInner w ψ_perp = ketInner ψ ((A + ((s : ℂ) * Complex.I) • B).mulVec ψ_perp) := by
    have hsc : star ((s : ℂ) * Complex.I) = -((s : ℂ) * Complex.I) := by
      simp [Complex.conj_I]
    have h1 : ketInner u ψ_perp = ketInner ψ (A.mulVec ψ_perp) := by
      unfold u
      rw [ketInner_herm_mulVec (centered_isHermitian hA ψ)]
      simp only [centered, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ketInner_sub_right, ketInner_smul_right, horth, mul_zero, sub_zero]
    have h2 : ketInner v ψ_perp = ketInner ψ (B.mulVec ψ_perp) := by
      unfold v
      rw [ketInner_herm_mulVec (centered_isHermitian hB ψ)]
      simp only [centered, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        ketInner_sub_right, ketInner_smul_right, horth, mul_zero, sub_zero]
    simp only [w, ketInner_sub_left, ketInner_smul_left, hsc, h1, h2, Matrix.add_mulVec,
      Matrix.smul_mulVec, ketInner_add_right, ketInner_smul_right]
    ring
  have hbessel : ‖ketInner w ψ_perp‖ ^ 2 ≤ (ketInner w w).re := by
    have h := ketInner_bessel_unit hperp w
    rw [← ketInner_conj_symm w ψ_perp, norm_star] at h
    exact h
  rw [hproj, hw_norm] at hbessel
  linarith

/-- **Eq. (22) (Maccone–Pati Product-Type Uncertainty Relation)** and its tightening over
Robertson's Eq. (1):
For `⟦A⟧ > 0`, `⟦B⟧ > 0`, `s ∈ {-1, +1}`, let
`p = |⟨ψ | (A/⟦A⟧ + s i B/⟦B⟧) | ψ⊥⟩|² / 2`. Then
`(1 - p) ⟦A⟧ ⟦B⟧ ≥ (s / 2) Re(i ⟨[A, B]⟩)`, and `p ≥ 0` (with `1 - p ≥ 0` whenever
`s Re(i ⟨[A, B]⟩) ≥ 0`). When `1 - p > 0`, dividing by `1 - p` yields Eq. (22) verbatim:
`⟦A⟧ ⟦B⟧ ≥ (s / 2) Re(i ⟨[A, B]⟩) / (1 - p) ≥ (s / 2) Re(i ⟨[A, B]⟩)`. -/
theorem maccone_pati_prod_eq22 {A B : Matrix d d ℂ}
    (hA : A.IsHermitian) (hB : B.IsHermitian)
    {ψ ψ_perp : d → ℂ} (hψ : IsUnitKet ψ) (hperp : IsUnitKet ψ_perp)
    (horth : ketInner ψ ψ_perp = 0)
    (hσA : 0 < stdDev A ψ) (hσB : 0 < stdDev B ψ)
    {s : ℝ} (hs : s ^ 2 = 1) :
    let p : ℝ :=
      ‖ketInner ψ (((((stdDev A ψ)⁻¹ : ℝ) : ℂ) • A +
        (((s * (stdDev B ψ)⁻¹ : ℝ) : ℂ) * Complex.I) • B).mulVec ψ_perp)‖ ^ 2 / 2
    0 ≤ p ∧
    s * (Complex.I * expValC (comm A B) ψ).re / 2 ≤ (1 - p) * (stdDev A ψ * stdDev B ψ) ∧
    (0 < 1 - p →
      s * (Complex.I * expValC (comm A B) ψ).re / 2 / (1 - p) ≤ stdDev A ψ * stdDev B ψ) := by
  intro p
  let A' : Matrix d d ℂ := (((stdDev A ψ)⁻¹ : ℝ) : ℂ) • A
  let B' : Matrix d d ℂ := (((stdDev B ψ)⁻¹ : ℝ) : ℂ) • B
  have hA' : A'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hA.eq, Complex.star_def, Complex.conj_ofReal]
  have hB' : B'.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, hB.eq, Complex.star_def, Complex.conj_ofReal]
  have hvar_smul : ∀ (c : ℝ) (M : Matrix d d ℂ),
      variance ((c : ℂ) • M) ψ = c ^ 2 * variance M ψ := by
    intro c M
    unfold variance expVal expValC
    have h1 : (((c : ℂ) • M) * ((c : ℂ) • M)) = ((c ^ 2 : ℝ) : ℂ) • (M * M) := by
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]; push_cast; rw [sq]
    rw [h1, Matrix.smul_mulVec, Matrix.smul_mulVec, ketInner_smul_right, ketInner_smul_right]
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    ring
  have hvarA' : variance A' ψ = 1 := by
    rw [hvar_smul, ← stdDev_sq hA hψ]
    field_simp [hσA.ne']
  have hvarB' : variance B' ψ = 1 := by
    rw [hvar_smul, ← stdDev_sq hB hψ]
    field_simp [hσB.ne']
  have hcomm : expValC (comm A' B') ψ =
      (((stdDev A ψ * stdDev B ψ)⁻¹ : ℝ) : ℂ) * expValC (comm A B) ψ := by
    have hc : comm A' B' = (((stdDev A ψ * stdDev B ψ)⁻¹ : ℝ) : ℂ) • comm A B := by
      unfold comm A' B'
      ext i j
      simp only [Matrix.smul_mul, Matrix.mul_smul, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast; ring
    unfold expValC
    rw [hc, Matrix.smul_mulVec, ketInner_smul_right]
  have hmp := maccone_pati_sum_eq21 hA' hB' hψ hperp horth hs
  rw [hvarA', hvarB', hcomm] at hmp
  have hre_comm : (Complex.I * ((((stdDev A ψ * stdDev B ψ)⁻¹ : ℝ) : ℂ) *
      expValC (comm A B) ψ)).re =
      (stdDev A ψ * stdDev B ψ)⁻¹ * (Complex.I * expValC (comm A B) ψ).re := by
    have hmul : Complex.I * ((((stdDev A ψ * stdDev B ψ)⁻¹ : ℝ) : ℂ) * expValC (comm A B) ψ) =
        (((stdDev A ψ * stdDev B ψ)⁻¹ : ℝ) : ℂ) * (Complex.I * expValC (comm A B) ψ) := by ring
    rw [hmul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  rw [hre_comm] at hmp
  have hnorm_eq :
      ‖ketInner ψ ((A' + ((s : ℂ) * Complex.I) • B').mulVec ψ_perp)‖ ^ 2 = 2 * p := by
    have hmat : A' + ((s : ℂ) * Complex.I) • B' =
        (((stdDev A ψ)⁻¹ : ℝ) : ℂ) • A + (((s * (stdDev B ψ)⁻¹ : ℝ) : ℂ) * Complex.I) • B := by
      unfold A' B'
      rw [smul_smul]
      congr 2
      push_cast; ring
    rw [hmat]; simp only [p]; ring
  rw [hnorm_eq] at hmp
  have hσ_pos : 0 < stdDev A ψ * stdDev B ψ := mul_pos hσA hσB
  have hcore : s * (Complex.I * expValC (comm A B) ψ).re / 2 ≤
      (1 - p) * (stdDev A ψ * stdDev B ψ) := by
    have h1 : s * ((stdDev A ψ * stdDev B ψ)⁻¹ * (Complex.I * expValC (comm A B) ψ).re) / 2 ≤ 1 - p := by
      linarith
    have h2 := mul_le_mul_of_nonneg_right h1 hσ_pos.le
    have hsimp : s * ((stdDev A ψ * stdDev B ψ)⁻¹ * (Complex.I * expValC (comm A B) ψ).re) / 2 *
        (stdDev A ψ * stdDev B ψ) = s * (Complex.I * expValC (comm A B) ψ).re / 2 := by
      field_simp [hσ_pos.ne']
    linarith
  refine ⟨div_nonneg (sq_nonneg _) (by norm_num), hcore, fun hpos => ?_⟩
  exact (div_le_iff₀ hpos).mpr (by linarith)

omit [DecidableEq d] in
/-- **Projector Identities for `P₀ = |Ψ₀⟩⟨Ψ₀|`** (used in QSLs Eqs. (19), (34)–(35), (41)–(43)):
Let `γ = ⟨Ψ | Ψ₀⟩` for unit vectors `Ψ, Ψ₀` and unit `Ψ⊥` orthogonal to `Ψ`. Then:
1. `P₀` is Hermitian;
2. `⟨Ψ | P₀ | Ψ⟩ = |γ|²`;
3. `Var_Ψ(P₀) = |γ|² (1 - |γ|²)`;
4. `⟨Ψ | P₀ | Ψ⊥⟩ = γ ⟨Ψ₀ | Ψ⊥⟩`;
5. `⟨Ψ | {P₀, H} | Ψ⟩ = 2 Re(γ ⟨Ψ₀ | H | Ψ⟩)` (**Eq. (41)**). -/
theorem ketProj_identities {Ψ₀ Ψ Ψ_perp : d → ℂ}
    (hΨ₀ : IsUnitKet Ψ₀) {H : Matrix d d ℂ} (hH : H.IsHermitian) :
    let P₀ := ketProj Ψ₀
    let γ := ketInner Ψ Ψ₀
    P₀.IsHermitian ∧
    expVal P₀ Ψ = ‖γ‖ ^ 2 ∧
    variance P₀ Ψ = ‖γ‖ ^ 2 * (1 - ‖γ‖ ^ 2) ∧
    ketInner Ψ (P₀.mulVec Ψ_perp) = γ * ketInner Ψ₀ Ψ_perp ∧
    expVal (antiComm P₀ H) Ψ = 2 * (γ * ketInner Ψ₀ (H.mulVec Ψ)).re := by
  intro P₀ γ
  have hP₀H : P₀.IsHermitian := by
    ext i j
    simp [P₀, ketProj, Matrix.conjTranspose_apply, mul_comm]
  have hmulVec : ∀ v : d → ℂ, P₀.mulVec v = (ketInner Ψ₀ v) • Ψ₀ := by
    intro v
    ext i
    simp only [P₀, ketProj, Matrix.mulVec, dotProduct, Matrix.of_apply, ketInner,
      Pi.smul_apply, smul_eq_mul, Pi.star_apply, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => by ring
  have hP₀_sq : P₀ * P₀ = P₀ := by
    ext i j
    simp only [P₀, ketProj, Matrix.mul_apply, Matrix.of_apply]
    have hfact : (∑ k : d, Ψ₀ i * star (Ψ₀ k) * (Ψ₀ k * star (Ψ₀ j))) =
        Ψ₀ i * star (Ψ₀ j) * ketInner Ψ₀ Ψ₀ := by
      simp only [ketInner, dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hfact, hΨ₀, mul_one]
  have hexpC : expValC P₀ Ψ = ((‖γ‖ ^ 2 : ℝ) : ℂ) := by
    unfold expValC
    rw [hmulVec, ketInner_smul_right, ← ketInner_conj_symm Ψ Ψ₀]
    change star γ * γ = _
    rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  have hexp : expVal P₀ Ψ = ‖γ‖ ^ 2 := by
    unfold expVal; rw [hexpC, Complex.ofReal_re]
  have hvar : variance P₀ Ψ = ‖γ‖ ^ 2 * (1 - ‖γ‖ ^ 2) := by
    unfold variance; rw [hP₀_sq, hexp]; ring
  have hperp_eq : ketInner Ψ (P₀.mulVec Ψ_perp) = γ * ketInner Ψ₀ Ψ_perp := by
    rw [hmulVec, ketInner_smul_right]; ring
  have hanti : expVal (antiComm P₀ H) Ψ = 2 * (γ * ketInner Ψ₀ (H.mulVec Ψ)).re := by
    unfold expVal expValC antiComm
    rw [Matrix.add_mulVec, ketInner_add_right, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      hmulVec (H.mulVec Ψ), ketInner_smul_right]
    have h2 : ketInner Ψ (H.mulVec (P₀.mulVec Ψ)) = star (ketInner Ψ₀ (H.mulVec Ψ) * γ) := by
      rw [hmulVec Ψ, Matrix.mulVec_smul, ketInner_smul_right, ← ketInner_herm_mulVec hH,
        ← ketInner_conj_symm Ψ₀ (H.mulVec Ψ), ← ketInner_conj_symm Ψ Ψ₀, star_mul']
      ring
    rw [h2, Complex.add_re, Complex.star_def, Complex.conj_re]
    have hcomm : ketInner Ψ₀ (H.mulVec Ψ) * γ = γ * ketInner Ψ₀ (H.mulVec Ψ) := mul_comm _ _
    rw [hcomm]; ring
  exact ⟨hP₀H, hexp, hvar, hperp_eq, hanti⟩

end CenteredAndUR

end PureStateUR

section OpenQuantumDynamics

/-!
## Section 2: Scaled cMPS Unitary Dilation & Open Quantum Dynamics TURs and QSLs (Table 1)

Following Sections 2.3 and 3 of Nishiyama–Hasegawa (2024), the scaled cMPS representation
maps Markovian open quantum dynamics onto closed unitary evolution `i ∂_t |Ψ(t)⟩ = H(t) |Ψ(t)⟩`
with induced Hamiltonian `H(t)` whose variance equals `B(t) / (4 t²)`, where `B(t)` is the
quantum dynamical activity (Eqs. (14)–(17)).
-/

/-- Abstract scaled cMPS unitary dilation at time `t > 0` for a finite-dimensional system+field
pure state `Ψ(t)` with induced Hermitian Hamiltonian `H(t)` and quantum dynamical activity `B(t)`. -/
structure ScaledCMPSInstant (d : Type) [Fintype d] [DecidableEq d] where
  t : ℝ
  ht_pos : 0 < t
  Ψ : d → ℂ
  hΨ : IsUnitKet Ψ
  H : Matrix d d ℂ
  hH : H.IsHermitian
  B : ℝ
  hB_nonneg : 0 ≤ B
  /-- **Eq. (14)**: `Var_{Ψ(t)}(H(t)) = B(t) / (4 t²)`. -/
  hVarH : variance H Ψ = B / (4 * t ^ 2)

/-- Standard deviation of the induced Hamiltonian `H(t)`: `⟦H(t)⟧ = √B(t) / (2 t)`. -/
theorem ScaledCMPSInstant.stdDev_H {d : Type} [Fintype d] [DecidableEq d]
    (m : ScaledCMPSInstant d) :
    stdDev m.H m.Ψ = Real.sqrt m.B / (2 * m.t) := by
  unfold stdDev
  rw [m.hVarH, Real.sqrt_div m.hB_nonneg]
  have hden : Real.sqrt (4 * m.t ^ 2) = 2 * m.t := by
    rw [show 4 * m.t ^ 2 = (2 * m.t) ^ 2 by ring, Real.sqrt_sq (by linarith [m.ht_pos])]
  rw [hden]

/-- **Eq. (18) (Quantum TUR from Robertson Uncertainty Relation)**:
For any time-independent observable `C` (system or field) whose Ehrenfest derivative satisfies
`d⟨C⟩/dt = Re(i ⟨[H(t), C]⟩)` (equivalently `|⟨[C, H(t)]⟩| = |∂_t ⟨C⟩|`),
`B(t) ⟦C⟧² ≥ t² (∂_t ⟨C⟩)²`, and when `∂_t ⟨C⟩ ≠ 0` and `B(t) > 0`,
`⟦C⟧² / (t ∂_t ⟨C⟩)² ≥ 1 / B(t)`. -/
theorem robertson_tur_eq18 {d : Type} [Fintype d] [DecidableEq d]
    (m : ScaledCMPSInstant d) {C : Matrix d d ℂ} (hC : C.IsHermitian)
    (dC : ℝ) (hEhrenfest : (Complex.I * expValC (comm C m.H) m.Ψ).re = -dC) :
    m.t ^ 2 * dC ^ 2 ≤ m.B * variance C m.Ψ ∧
    (0 < m.B → dC ≠ 0 → 1 / m.B ≤ variance C m.Ψ / (m.t ^ 2 * dC ^ 2)) := by
  have hrob := robertson_eq1 hC m.hH m.hΨ
  rw [m.hVarH] at hrob
  have hre0 : (expValC (comm C m.H) m.Ψ).re = 0 := comm_expValC_re_zero hC m.hH m.Ψ
  have hnorm : ‖expValC (comm C m.H) m.Ψ‖ ^ 2 = dC ^ 2 := by
    have him : (expValC (comm C m.H) m.Ψ).im = dC := by
      have h := hEhrenfest
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
      linarith
    rw [Complex.sq_norm, Complex.normSq_apply, hre0, him]; ring
  rw [hnorm] at hrob
  have hprod : m.t ^ 2 * dC ^ 2 ≤ m.B * variance C m.Ψ := by
    have ht2 : 0 < 4 * m.t ^ 2 := mul_pos (by norm_num) (pow_pos m.ht_pos 2)
    have h1 := mul_le_mul_of_nonneg_right hrob ht2.le
    have hL : dC ^ 2 / 4 * (4 * m.t ^ 2) = m.t ^ 2 * dC ^ 2 := by ring
    have hR : variance C m.Ψ * (m.B / (4 * m.t ^ 2)) * (4 * m.t ^ 2) = m.B * variance C m.Ψ := by
      field_simp [m.ht_pos.ne']
    linarith
  refine ⟨hprod, fun hB hdC => ?_⟩
  have hden : 0 < m.t ^ 2 * dC ^ 2 := mul_pos (pow_pos m.ht_pos 2) (sq_pos_of_ne_zero hdC)
  rw [div_le_div_iff₀ hB hden, one_mul]
  linarith

/-- **Eq. (30) (Sum-Type TUR from Maccone–Pati Uncertainty Relation)**:
For any observable `C` (either `I_S ⊗ C_F` or `C_S ⊗ I_F`), orthogonal scaled cMPS state `Ψ⊥`,
and sign `s ∈ {-1, +1}`, with `intHsChi = ∫₀^t ds Tr_S[H_S χ_S(s)] = t ⟨Ψ | H(t) | Ψ⊥⟩` (Eq. (25))
and `cChi = ⟨Ψ | C | Ψ⊥⟩` (Eqs. (28)–(29)):
`B(t)/4 + t² ⟦C⟧² ≥ s · t² ∂_t ⟨C⟩ + |intHsChi + s i t · cChi|²`. -/
theorem maccone_pati_sum_tur_eq30 {d : Type} [Fintype d] [DecidableEq d]
    (m : ScaledCMPSInstant d) {C : Matrix d d ℂ} (hC : C.IsHermitian)
    {Ψ_perp : d → ℂ} (hperp : IsUnitKet Ψ_perp) (horth : ketInner m.Ψ Ψ_perp = 0)
    (dC : ℝ) (hEhrenfest : (Complex.I * expValC (comm C m.H) m.Ψ).re = -dC)
    (intHsChi cChi : ℂ)
    (hEq25 : ketInner m.Ψ (m.H.mulVec Ψ_perp) = intHsChi / (m.t : ℂ))
    (hEq28 : ketInner m.Ψ (C.mulVec Ψ_perp) = cChi)
    {s : ℝ} (hs : s ^ 2 = 1) :
    s * (m.t ^ 2 * dC) + ‖intHsChi + ((s * m.t : ℝ) : ℂ) * Complex.I * cChi‖ ^ 2 ≤
      m.B / 4 + m.t ^ 2 * variance C m.Ψ := by
  -- Apply Eq. (21) with `A = H(t)`, `B = C`, sign `s` (note `[H, C] = -[C, H]`, so `Re(i ⟨[H, C]⟩) = dC`).
  have hmp := maccone_pati_sum_eq21 m.hH hC m.hΨ hperp horth hs
  have hcomm_HC : expValC (comm m.H C) m.Ψ = -expValC (comm C m.H) m.Ψ := by
    have hc : comm m.H C = -comm C m.H := by unfold comm; abel
    unfold expValC
    rw [hc, Matrix.neg_mulVec]
    simp [ketInner, dotProduct, Finset.sum_neg_distrib]
  have hre_HC : (Complex.I * expValC (comm m.H C) m.Ψ).re = dC := by
    rw [hcomm_HC, mul_neg, Complex.neg_re, hEhrenfest, neg_neg]
  rw [m.hVarH, hre_HC] at hmp
  -- Multiply by `t² > 0` and identify `t * ⟨Ψ | (H + s i C) | Ψ⊥⟩ = intHsChi + s i t cChi`.
  have hproj : ketInner m.Ψ ((m.H + ((s : ℂ) * Complex.I) • C).mulVec Ψ_perp) =
      (intHsChi + ((s * m.t : ℝ) : ℂ) * Complex.I * cChi) / (m.t : ℂ) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, ketInner_add_right, ketInner_smul_right,
      hEq25, hEq28]
    have htC : (m.t : ℂ) ≠ 0 := by exact_mod_cast m.ht_pos.ne'
    field_simp [htC]
    push_cast; ring
  rw [hproj, norm_div, div_pow, Complex.norm_real, Real.norm_of_nonneg m.ht_pos.le] at hmp
  have ht2 : 0 < m.t ^ 2 := pow_pos m.ht_pos 2
  have hscaled := mul_le_mul_of_nonneg_left hmp ht2.le
  have hL : m.t ^ 2 * (s * dC + ‖intHsChi + ((s * m.t : ℝ) : ℂ) * Complex.I * cChi‖ ^ 2 / m.t ^ 2) =
      s * (m.t ^ 2 * dC) + ‖intHsChi + ((s * m.t : ℝ) : ℂ) * Complex.I * cChi‖ ^ 2 := by
    field_simp [m.ht_pos.ne']
  have hR : m.t ^ 2 * (m.B / (4 * m.t ^ 2) + variance C m.Ψ) = m.B / 4 + m.t ^ 2 * variance C m.Ψ := by
    field_simp [m.ht_pos.ne']
  linarith

/-- **Eq. (31) (Product-Type TUR from Maccone–Pati Uncertainty Relation)** and its tightening
over Robertson's TUR Eq. (18):
Let `q = ½ | 2 intHsChi / √B(t) + s i cChi / ⟦C⟧ |² ≥ 0`.
Then `(1 - q) √B(t) ⟦C⟧ ≥ s t ∂_t ⟨C⟩`; and whenever `1 - q > 0`,
`√B(t) ⟦C⟧ ≥ (s t ∂_t ⟨C⟩) / (1 - q) ≥ s t ∂_t ⟨C⟩` (tighter than Eq. (18)). -/
theorem maccone_pati_prod_tur_eq31 {d : Type} [Fintype d] [DecidableEq d]
    (m : ScaledCMPSInstant d) {C : Matrix d d ℂ} (hC : C.IsHermitian)
    {Ψ_perp : d → ℂ} (hperp : IsUnitKet Ψ_perp) (horth : ketInner m.Ψ Ψ_perp = 0)
    (hB_pos : 0 < m.B) (hσC_pos : 0 < stdDev C m.Ψ)
    (dC : ℝ) (hEhrenfest : (Complex.I * expValC (comm C m.H) m.Ψ).re = -dC)
    (intHsChi cChi : ℂ)
    (hEq25 : ketInner m.Ψ (m.H.mulVec Ψ_perp) = intHsChi / (m.t : ℂ))
    (hEq28 : ketInner m.Ψ (C.mulVec Ψ_perp) = cChi)
    {s : ℝ} (hs : s ^ 2 = 1) :
    let q : ℝ :=
      ‖(2 : ℂ) * intHsChi / (Real.sqrt m.B : ℂ) +
        ((s : ℂ) * Complex.I) * cChi / (stdDev C m.Ψ : ℂ)‖ ^ 2 / 2
    0 ≤ q ∧
    s * (m.t * dC) ≤ (1 - q) * (Real.sqrt m.B * stdDev C m.Ψ) ∧
    (0 < 1 - q →
      (s * (m.t * dC)) / (1 - q) ≤ Real.sqrt m.B * stdDev C m.Ψ) ∧
    (0 < 1 - q → 0 ≤ s * (m.t * dC) →
      s * (m.t * dC) ≤ (s * (m.t * dC)) / (1 - q)) := by
  intro q
  have hσH_pos : 0 < stdDev m.H m.Ψ := by
    rw [m.stdDev_H]; exact div_pos (Real.sqrt_pos.mpr hB_pos) (by linarith [m.ht_pos])
  obtain ⟨hp_nn, hcore, _⟩ :=
    maccone_pati_prod_eq22 m.hH hC m.hΨ hperp horth hσH_pos hσC_pos hs
  have hcomm_HC : expValC (comm m.H C) m.Ψ = -expValC (comm C m.H) m.Ψ := by
    have hc : comm m.H C = -comm C m.H := by unfold comm; abel
    unfold expValC
    rw [hc, Matrix.neg_mulVec]
    simp [ketInner, dotProduct, Finset.sum_neg_distrib]
  have hre_HC : (Complex.I * expValC (comm m.H C) m.Ψ).re = dC := by
    rw [hcomm_HC, mul_neg, Complex.neg_re, hEhrenfest, neg_neg]
  -- Identify the normalized orthogonal amplitude with `q`.
  have hq_eq :
      ‖ketInner m.Ψ (((((stdDev m.H m.Ψ)⁻¹ : ℝ) : ℂ) • m.H +
        (((s * (stdDev C m.Ψ)⁻¹ : ℝ) : ℂ) * Complex.I) • C).mulVec Ψ_perp)‖ ^ 2 / 2 = q := by
    have hinner :
        ketInner m.Ψ (((((stdDev m.H m.Ψ)⁻¹ : ℝ) : ℂ) • m.H +
          (((s * (stdDev C m.Ψ)⁻¹ : ℝ) : ℂ) * Complex.I) • C).mulVec Ψ_perp) =
        (2 : ℂ) * intHsChi / (Real.sqrt m.B : ℂ) +
          ((s : ℂ) * Complex.I) * cChi / (stdDev C m.Ψ : ℂ) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ketInner_add_right,
        ketInner_smul_right, ketInner_smul_right, hEq25, hEq28, m.stdDev_H]
      have htC : (m.t : ℂ) ≠ 0 := by exact_mod_cast m.ht_pos.ne'
      have hBC : (Real.sqrt m.B : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hB_pos).ne'
      have hCC : (stdDev C m.Ψ : ℂ) ≠ 0 := by exact_mod_cast hσC_pos.ne'
      push_cast
      field_simp [htC, hBC, hCC]
    rw [hinner]
  rw [hq_eq] at hp_nn hcore
  rw [hre_HC, m.stdDev_H] at hcore
  -- Multiply `s * dC / 2 ≤ (1 - q) * (√B / (2 t) * σ_C)` by `2 t > 0`.
  have h2t : 0 < 2 * m.t := by linarith [m.ht_pos]
  have hmain : s * (m.t * dC) ≤ (1 - q) * (Real.sqrt m.B * stdDev C m.Ψ) := by
    have h1 := mul_le_mul_of_nonneg_right hcore h2t.le
    have hL : s * dC / 2 * (2 * m.t) = s * (m.t * dC) := by ring
    have hR : (1 - q) * (Real.sqrt m.B / (2 * m.t) * stdDev C m.Ψ) * (2 * m.t) =
        (1 - q) * (Real.sqrt m.B * stdDev C m.Ψ) := by
      field_simp [m.ht_pos.ne']
    linarith
  refine ⟨hp_nn, hmain, fun h1q => (div_le_iff₀ h1q).mpr (by linarith), fun h1q hnn => ?_⟩
  rw [le_div_iff₀ h1q]
  nlinarith

/-- **Eq. (38) (System-Operator TUR from Robertson–Schrödinger Uncertainty Relation)** and
**Eq. (40) (Field-Operator TUR from Robertson–Schrödinger Uncertainty Relation)**:
For any Hermitian observable `C` with `⟨Ψ | {C, H(t)} | Ψ⟩ = (2/t) · antiTerm`
(Eq. (37) for `C_S`, Eq. (39) for `C_F`), `⟨Ψ | H(t) | Ψ⟩ = (1/t) · meanH` (Eq. (24)),
and Ehrenfest derivative `dC`:
`B(t) ⟦C⟧² ≥ 4 (antiTerm - ⟨C⟩ · meanH)² + t² dC²`,
which is always at least as tight as Robertson's TUR Eq. (18). -/
theorem robertson_schrodinger_tur_eq38_eq40 {d : Type} [Fintype d] [DecidableEq d]
    (m : ScaledCMPSInstant d) {C : Matrix d d ℂ} (hC : C.IsHermitian)
    (dC antiTerm meanH : ℝ)
    (hEhrenfest : (Complex.I * expValC (comm C m.H) m.Ψ).re = -dC)
    (hAnti : expVal (antiComm C m.H) m.Ψ = 2 * antiTerm / m.t)
    (hMeanH : expVal m.H m.Ψ = meanH / m.t) :
    4 * (antiTerm - expVal C m.Ψ * meanH) ^ 2 + m.t ^ 2 * dC ^ 2 ≤ m.B * variance C m.Ψ ∧
    m.t ^ 2 * dC ^ 2 ≤ 4 * (antiTerm - expVal C m.Ψ * meanH) ^ 2 + m.t ^ 2 * dC ^ 2 := by
  have hrs := robertson_schrodinger_eq36 hC m.hH m.hΨ
  rw [m.hVarH, hAnti, hMeanH] at hrs
  have hre0 : (expValC (comm C m.H) m.Ψ).re = 0 := comm_expValC_re_zero hC m.hH m.Ψ
  have hnorm : ‖expValC (comm C m.H) m.Ψ‖ ^ 2 = dC ^ 2 := by
    have him : (expValC (comm C m.H) m.Ψ).im = dC := by
      have h := hEhrenfest
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
      linarith
    rw [Complex.sq_norm, Complex.normSq_apply, hre0, him]; ring
  rw [hnorm] at hrs
  have ht2 : 0 < 4 * m.t ^ 2 := mul_pos (by norm_num) (pow_pos m.ht_pos 2)
  have h1 := mul_le_mul_of_nonneg_right hrs ht2.le
  have hL :
      (((2 * antiTerm / m.t) / 2 - expVal C m.Ψ * (meanH / m.t)) ^ 2 + dC ^ 2 / 4) *
        (4 * m.t ^ 2) =
      4 * (antiTerm - expVal C m.Ψ * meanH) ^ 2 + m.t ^ 2 * dC ^ 2 := by
    field_simp [m.ht_pos.ne']
  have hR : variance C m.Ψ * (m.B / (4 * m.t ^ 2)) * (4 * m.t ^ 2) = m.B * variance C m.Ψ := by
    field_simp [m.ht_pos.ne']
  refine ⟨by linarith, by linarith [sq_nonneg (antiTerm - expVal C m.Ψ * meanH)]⟩

/-- **Instantaneous QSL Rates for All Three Uncertainty Relations** (Eqs. (19), (34)–(35), (42)–(43)):
At time `t > 0`, let `P₀ = |Ψ₀⟩⟨Ψ₀|`, `γ = ⟨Ψ(t) | Ψ₀⟩` with `0 < |γ| < 1`, and let `vAngle` be
the instantaneous Bures-angle speed `d/dt arccos(|γ(t)|) = -∂_t(|γ(t)|²) / (2 |γ| √(1 - |γ|²))`,
where `∂_t ⟨P₀⟩ = -Re(i ⟨[P₀, H(t)]⟩)` by Ehrenfest's theorem. Then:
1. **Robertson rate (Eq. (19))**: `|vAngle| ≤ √B(t) / (2 t)`.
2. **Maccone–Pati rate (Eqs. (34)–(35))**: with `R(t) ≥ 0` given by Eq. (35),
   `vAngle ≤ (1 - R(t)) · √B(t) / (2 t) ≤ √B(t) / (2 t)`.
3. **Robertson–Schrödinger rate (Eqs. (42)–(43))**: with `S(t) ≥ 0` given by Eq. (43),
   `S(t) ≤ B(t) / (4 t²)` and `|vAngle| ≤ √(B(t) / (4 t²) - S(t)) ≤ √B(t) / (2 t)`. -/
theorem qsl_instantaneous_rates_eq19_eq34_eq42 {d : Type} [Fintype d] [DecidableEq d]
    (m : ScaledCMPSInstant d)
    {Ψ₀ Ψ_perp : d → ℂ} (hΨ₀ : IsUnitKet Ψ₀)
    (hperp : IsUnitKet Ψ_perp) (horth : ketInner m.Ψ Ψ_perp = 0)
    (hB_pos : 0 < m.B)
    (hγ_pos : 0 < ‖ketInner m.Ψ Ψ₀‖) (hγ_lt : ‖ketInner m.Ψ Ψ₀‖ < 1)
    (dP₀ : ℝ) (hEhrenfest : (Complex.I * expValC (comm (ketProj Ψ₀) m.H) m.Ψ).re = -dP₀)
    (intHsChi : ℂ) (hEq25 : ketInner m.Ψ (m.H.mulVec Ψ_perp) = intHsChi / (m.t : ℂ))
    (meanH : ℝ) (hMeanH : expVal m.H m.Ψ = meanH / m.t) :
    let γ : ℂ := ketInner m.Ψ Ψ₀
    let σP : ℝ := ‖γ‖ * Real.sqrt (1 - ‖γ‖ ^ 2)
    let vAngle : ℝ := -dP₀ / (2 * σP)
    let R : ℝ :=
      ‖γ * ketInner Ψ₀ Ψ_perp / (σP : ℂ) +
        Complex.I * ((2 : ℂ) * intHsChi / (Real.sqrt m.B : ℂ))‖ ^ 2 / 2
    let β : ℂ := ketInner Ψ₀ (m.H.mulVec m.Ψ)
    let S : ℝ :=
      ((γ * β).re - ‖γ‖ ^ 2 * meanH / m.t) ^ 2 / (‖γ‖ ^ 2 * (1 - ‖γ‖ ^ 2))
    0 ≤ R ∧
    0 ≤ S ∧
    S ≤ m.B / (4 * m.t ^ 2) ∧
    |vAngle| ≤ Real.sqrt m.B / (2 * m.t) ∧
    vAngle ≤ (1 - R) * (Real.sqrt m.B / (2 * m.t)) ∧
    |vAngle| ≤ Real.sqrt (m.B / (4 * m.t ^ 2) - S) ∧
    Real.sqrt (m.B / (4 * m.t ^ 2) - S) ≤ Real.sqrt m.B / (2 * m.t) := by
  intro γ σP vAngle R β S
  obtain ⟨hP₀H, hexpP, hvarP, hperpP, hantiP⟩ :=
    ketProj_identities (Ψ := m.Ψ) (Ψ_perp := Ψ_perp) hΨ₀ m.hH
  have h1mγ_pos : 0 < 1 - ‖γ‖ ^ 2 := by nlinarith
  have hvarP_pos : 0 < variance (ketProj Ψ₀) m.Ψ := by
    rw [hvarP]; exact mul_pos (sq_pos_of_pos hγ_pos) h1mγ_pos
  have hσP_eq : stdDev (ketProj Ψ₀) m.Ψ = σP := by
    unfold stdDev
    rw [hvarP, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg _)]
  have hσP_pos : 0 < σP := by
    rw [← hσP_eq]; exact Real.sqrt_pos.mpr hvarP_pos
  have hσH_pos : 0 < stdDev m.H m.Ψ := by
    rw [m.stdDev_H]; exact div_pos (Real.sqrt_pos.mpr hB_pos) (by linarith [m.ht_pos])
  -- 1. Robertson–Schrödinger instant rate (gives both Eq. (42) and Eq. (19)).
  have hrs := robertson_schrodinger_eq36 hP₀H m.hH m.hΨ
  rw [m.hVarH, hvarP, hexpP, hantiP, hMeanH] at hrs
  have hre0 : (expValC (comm (ketProj Ψ₀) m.H) m.Ψ).re = 0 :=
    comm_expValC_re_zero hP₀H m.hH m.Ψ
  have hnorm_comm : ‖expValC (comm (ketProj Ψ₀) m.H) m.Ψ‖ ^ 2 = dP₀ ^ 2 := by
    have him : (expValC (comm (ketProj Ψ₀) m.H) m.Ψ).im = dP₀ := by
      have h := hEhrenfest
      simp only [Complex.mul_re, Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub] at h
      linarith
    rw [Complex.sq_norm, Complex.normSq_apply, hre0, him]; ring
  rw [hnorm_comm] at hrs
  have hden_pos : 0 < ‖γ‖ ^ 2 * (1 - ‖γ‖ ^ 2) := mul_pos (sq_pos_of_pos hγ_pos) h1mγ_pos
  have hσP_sq : σP ^ 2 = ‖γ‖ ^ 2 * (1 - ‖γ‖ ^ 2) := by
    rw [← hσP_eq, stdDev_sq hP₀H m.hΨ, hvarP]
  have hS_add : S + vAngle ^ 2 ≤ m.B / (4 * m.t ^ 2) := by
    have hdiv := div_le_div_of_nonneg_right hrs hden_pos.le
    have hL : ((2 * (γ * β).re / 2 - ‖γ‖ ^ 2 * (meanH / m.t)) ^ 2 + dP₀ ^ 2 / 4) /
        (‖γ‖ ^ 2 * (1 - ‖γ‖ ^ 2)) = S + vAngle ^ 2 := by
      simp only [S, vAngle]
      have h1 : 2 * (γ * β).re / 2 - ‖γ‖ ^ 2 * (meanH / m.t) =
          (γ * β).re - ‖γ‖ ^ 2 * meanH / m.t := by ring
      rw [h1, add_div, div_pow, neg_sq, mul_pow, hσP_sq]
      field_simp [hden_pos.ne', hγ_pos.ne', h1mγ_pos.ne']
      ring
    have hR : ‖γ‖ ^ 2 * (1 - ‖γ‖ ^ 2) * (m.B / (4 * m.t ^ 2)) / (‖γ‖ ^ 2 * (1 - ‖γ‖ ^ 2)) =
        m.B / (4 * m.t ^ 2) := by
      exact mul_div_cancel_left₀ _ hden_pos.ne'
    linarith
  have hS_nn : 0 ≤ S := div_nonneg (sq_nonneg _) hden_pos.le
  have hS_le : S ≤ m.B / (4 * m.t ^ 2) := by linarith [sq_nonneg vAngle]
  have hv_rs : |vAngle| ≤ Real.sqrt (m.B / (4 * m.t ^ 2) - S) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith)
  have hrs_le_rob : Real.sqrt (m.B / (4 * m.t ^ 2) - S) ≤ Real.sqrt m.B / (2 * m.t) := by
    rw [← m.stdDev_H, stdDev, m.hVarH]
    exact Real.sqrt_le_sqrt (by linarith)
  have hv_rob : |vAngle| ≤ Real.sqrt m.B / (2 * m.t) := le_trans hv_rs hrs_le_rob
  -- 2. Maccone–Pati instant rate (Eqs. (34)–(35), selecting the `+` sign in Eq. (21) on `A/σP, H/σH`).
  have hσP_pos' : 0 < stdDev (ketProj Ψ₀) m.Ψ := by rwa [hσP_eq]
  obtain ⟨hR_nn', hmp_core, _⟩ :=
    maccone_pati_prod_eq22 hP₀H m.hH m.hΨ hperp horth hσP_pos' hσH_pos (s := 1) (by norm_num)
  have hR_eq :
      ‖ketInner m.Ψ (((((stdDev (ketProj Ψ₀) m.Ψ)⁻¹ : ℝ) : ℂ) • ketProj Ψ₀ +
        (((1 * (stdDev m.H m.Ψ)⁻¹ : ℝ) : ℂ) * Complex.I) • m.H).mulVec Ψ_perp)‖ ^ 2 / 2 = R := by
    have hinner :
        ketInner m.Ψ (((((stdDev (ketProj Ψ₀) m.Ψ)⁻¹ : ℝ) : ℂ) • ketProj Ψ₀ +
          (((1 * (stdDev m.H m.Ψ)⁻¹ : ℝ) : ℂ) * Complex.I) • m.H).mulVec Ψ_perp) =
        γ * ketInner Ψ₀ Ψ_perp / (σP : ℂ) +
          Complex.I * ((2 : ℂ) * intHsChi / (Real.sqrt m.B : ℂ)) := by
      rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec, ketInner_add_right,
        ketInner_smul_right, ketInner_smul_right, hperpP, hEq25, hσP_eq, m.stdDev_H]
      have htC : (m.t : ℂ) ≠ 0 := by exact_mod_cast m.ht_pos.ne'
      have hBC : (Real.sqrt m.B : ℂ) ≠ 0 := by exact_mod_cast (Real.sqrt_pos.mpr hB_pos).ne'
      have hσC : (σP : ℂ) ≠ 0 := by exact_mod_cast hσP_pos.ne'
      push_cast
      field_simp [htC, hBC, hσC]
      dsimp only [γ]; ring
    rw [hinner]
  rw [hR_eq] at hR_nn' hmp_core
  rw [hEhrenfest, hσP_eq, m.stdDev_H] at hmp_core
  -- `hmp_core : 1 * (-dP₀) / 2 ≤ (1 - R) * (σP * (√B / (2 t)))`. Divide by `σP > 0`!
  have hv_mp : vAngle ≤ (1 - R) * (Real.sqrt m.B / (2 * m.t)) := by
    have hdiv := div_le_div_of_nonneg_right hmp_core hσP_pos.le
    have hL : 1 * (-dP₀) / 2 / σP = vAngle := by simp only [vAngle]; ring
    have hR : (1 - R) * (σP * (Real.sqrt m.B / (2 * m.t))) / σP =
        (1 - R) * (Real.sqrt m.B / (2 * m.t)) := by
      field_simp [hσP_pos.ne']
    linarith
  exact ⟨hR_nn', hS_nn, hS_le, hv_rob, hv_mp, hv_rs, hrs_le_rob⟩

/-- **Integrated QSL Theorem for Eqs. (19), (34), and (42)**:
Let `θ : ℝ → ℝ` be the pure-state Bures angle `θ(t) = L_D(|Ψ(t)⟩, |Ψ(0)⟩)` with `θ(0) = 0`,
differentiable on `[0, τ]` (`0 ≤ τ`) with continuous derivative `v(t)` on `[0, τ]`.
If `v(t) ≤ g(t)` on `[0, τ]` for any integrable speed bound `g` (instantiated by
`g_Rob(t) = √B(t) / (2 t)`, `g_MP(t) = (1 - R(t)) √B(t) / (2 t)`, or
`g_RS(t) = √(B(t) / (4 t²) - S(t))`), and `L_D(ρ_S(τ), ρ_S(0)) ≤ θ(τ)` (monotonicity of Bures
angle under partial trace `Tr_F`), then
`L_D(ρ_S(τ), ρ_S(0)) ≤ θ(τ) ≤ ∫ t in (0 : ℝ)..τ, g t`. -/
theorem integrated_qsl_from_rate {τ : ℝ} (hτ : 0 ≤ τ)
    {θ v g : ℝ → ℝ}
    (hθ0 : θ 0 = 0)
    (hderiv : ∀ t ∈ Set.uIcc 0 τ, HasDerivAt θ (v t) t)
    (hv_int : IntervalIntegrable v MeasureTheory.volume 0 τ)
    (hg_int : IntervalIntegrable g MeasureTheory.volume 0 τ)
    (hbound : ∀ t ∈ Set.Icc 0 τ, v t ≤ g t)
    {LD_sys : ℝ} (hmono : LD_sys ≤ θ τ) :
    LD_sys ≤ θ τ ∧ θ τ ≤ ∫ t in (0 : ℝ)..τ, g t := by
  have hftc : ∫ t in (0 : ℝ)..τ, v t = θ τ - θ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hv_int
  have hle : ∫ t in (0 : ℝ)..τ, v t ≤ ∫ t in (0 : ℝ)..τ, g t :=
    intervalIntegral.integral_mono_on hτ hv_int hg_int hbound
  rw [hθ0, sub_zero] at hftc
  exact ⟨hmono, by linarith⟩

/-- **Tightening Hierarchy of Integrated QSLs (Eqs. (19), (34), (42))**:
Whenever `R(t) ≥ 0`, `B(t) ≥ 0`, and `0 ≤ S(t) ≤ B(t) / (4 t²)` on `[0, τ]`:
- Maccone–Pati QSL integral Eq. (34) `≤` Robertson QSL integral Eq. (19);
- Robertson–Schrödinger QSL integral Eq. (42) `≤` Robertson QSL integral Eq. (19). -/
theorem qsl_integral_tightening_eq34_eq42 {τ : ℝ} (hτ : 0 ≤ τ)
    {B R S : ℝ → ℝ}
    (hB : ∀ t ∈ Set.Icc 0 τ, 0 ≤ B t)
    (hR : ∀ t ∈ Set.Icc 0 τ, 0 ≤ R t)
    (hS : ∀ t ∈ Set.Icc 0 τ, 0 ≤ S t)
    (hIntRob : IntervalIntegrable (fun t => Real.sqrt (B t) / (2 * t)) MeasureTheory.volume 0 τ)
    (hIntMP : IntervalIntegrable (fun t => (1 - R t) * (Real.sqrt (B t) / (2 * t)))
      MeasureTheory.volume 0 τ)
    (hIntRS : IntervalIntegrable (fun t => Real.sqrt (B t / (4 * t ^ 2) - S t))
      MeasureTheory.volume 0 τ) :
    (∫ t in (0 : ℝ)..τ, (1 - R t) * (Real.sqrt (B t) / (2 * t))) ≤
      (∫ t in (0 : ℝ)..τ, Real.sqrt (B t) / (2 * t)) ∧
    (∫ t in (0 : ℝ)..τ, Real.sqrt (B t / (4 * t ^ 2) - S t)) ≤
      (∫ t in (0 : ℝ)..τ, Real.sqrt (B t) / (2 * t)) := by
  refine ⟨intervalIntegral.integral_mono_on hτ hIntMP hIntRob fun t ht => ?_,
    intervalIntegral.integral_mono_on hτ hIntRS hIntRob fun t ht => ?_⟩
  · have hnn : 0 ≤ Real.sqrt (B t) / (2 * t) :=
      div_nonneg (Real.sqrt_nonneg _) (by linarith [ht.1])
    have h1R : 1 - R t ≤ 1 := by linarith [hR t ht]
    nlinarith
  · by_cases ht0 : t = 0
    · subst ht0
      simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, div_zero,
        zero_sub]
      rw [Real.sqrt_eq_zero_of_nonpos (by linarith [hS 0 ht])]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      have hsq : Real.sqrt (B t / (4 * t ^ 2)) = Real.sqrt (B t) / (2 * t) := by
        rw [Real.sqrt_div (hB t ht), show 4 * t ^ 2 = (2 * t) ^ 2 by ring,
          Real.sqrt_sq (by linarith)]
      rw [← hsq]
      exact Real.sqrt_le_sqrt (by linarith [hS t ht])

/-- **Eqs. (44) and (2) (Closed-System Limit & Mandelstam–Tamm Bound Recovery)**:
In the closed quantum limit (`L_m = 0`), `B(t) = 4 t² ⟦H_S⟧²` (Eq. (44)). Substituting this into
the Robertson QSL integral Eq. (19) gives `(1/2) ∫₀^τ (√B(t) / t) dt = τ ⟦H_S⟧`.
Hence for any evolution with `L_D(|ψ(τ)⟩, |ψ(0)⟩) ≤ ∫₀^τ (√B(t) / (2 t)) dt`,
`τ ⟦H_S⟧ ≥ arccos(|⟨ψ(τ)|ψ(0)⟩|)`, and in particular for an orthogonal final state
(`⟨ψ(τ)|ψ(0)⟩ = 0`, Bures angle `π / 2`) with `⟦H_S⟧ > 0`, `τ ≥ π / (2 ⟦H_S⟧)` (**Eq. (2)**). -/
theorem closed_limit_mandelstam_tamm_eq2_eq44 {τ σH : ℝ} (hτ : 0 ≤ τ) (hσH : 0 ≤ σH)
    {LD : ℝ} (hQSL : LD ≤ ∫ t in (0 : ℝ)..τ, Real.sqrt (4 * t ^ 2 * σH ^ 2) / (2 * t)) :
    LD ≤ τ * σH ∧
    (LD = Real.pi / 2 → 0 < σH → Real.pi / (2 * σH) ≤ τ) := by
  have hint : ∫ t in (0 : ℝ)..τ, Real.sqrt (4 * t ^ 2 * σH ^ 2) / (2 * t) = τ * σH := by
    have heq : ∫ t in (0 : ℝ)..τ, Real.sqrt (4 * t ^ 2 * σH ^ 2) / (2 * t) =
        ∫ _t in (0 : ℝ)..τ, σH := by
      apply intervalIntegral.integral_congr_ae
      refine Filter.Eventually.of_forall fun t ht => ?_
      rw [Set.uIoc_of_le hτ] at ht
      have ht_pos : 0 < t := ht.1
      rw [show 4 * t ^ 2 * σH ^ 2 = (2 * t * σH) ^ 2 by ring,
        Real.sqrt_sq (mul_nonneg (by linarith) hσH)]
      field_simp [ht_pos.ne']
    rw [heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
  rw [hint] at hQSL
  refine ⟨hQSL, fun hpi hpos => ?_⟩
  rw [hpi] at hQSL
  rw [div_le_iff₀ (by linarith)]
  linarith

/-- Concrete non-vacuous witness: any closed finite-dimensional quantum system `(H_S, ψ)`
with `t > 0` instantiates `ScaledCMPSInstant` with `B(t) = 4 t² Var_ψ(H_S)` (Eq. (44)). -/
def closedSystemCMPS {d : Type} [Fintype d] [DecidableEq d]
    (t : ℝ) (ht : 0 < t) (HS : Matrix d d ℂ) (hHS : HS.IsHermitian)
    (ψ : d → ℂ) (hψ : IsUnitKet ψ) : ScaledCMPSInstant d where
  t := t
  ht_pos := ht
  Ψ := ψ
  hΨ := hψ
  H := HS
  hH := hHS
  B := 4 * t ^ 2 * variance HS ψ
  hB_nonneg := mul_nonneg (by positivity) (variance_nonneg hHS hψ)
  hVarH := by field_simp [ht.ne']

end OpenQuantumDynamics

end QatlibQuantumInformation.Papers.OpenDynUR24
