module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Uncertainty Relations for Any Multi Observables (Hou & He 2016)

Formalization of the main mathematical results of:
Jinchuan Hou and Kan He, "Uncertainty relations for any multi observables",
arXiv:1601.06338v1 (2016).

## Main results

- **Lemma 2.1 (`lemma2_1_stdDev_eq_opNorm_eq_numRadius`)**: For any unit pure state `|x⟩`
  and Hermitian observable `A`, `ΔA = ‖[A, |x⟩⟨x|]‖_op = w([A, |x⟩⟨x|])`.
- **Operator Product & Permutation Bounds (Eqs. 2.1–2.2)**:
  `∏ ΔA_j = ∏ ‖[A_j, |x⟩⟨x|]‖_op ≥ ‖∏ [A_j, |x⟩⟨x|]‖_op ≥ w(∏ [A_j, |x⟩⟨x|])`,
  and permutation-maximized strengthening `∏ ΔA_j ≥ max_π w(∏ [A_{π(j)}, |x⟩⟨x|])`.
- **Lemma A1 (`lemmaA1_E1_numRadius`, `lemmaA1_E2_numRadius`)**:
  Exact numerical radii `w(E₁) = (1/2) √(|b|² + (|a| + |c|)²)` and `w(E₂) = (1/2)(|a| + |c|)`.
- **Hilbert–Schmidt Purification Lift (Sec. 2)**:
  For any density matrix `ρ`, `√ρ` is a unit vector in Hilbert–Schmidt space and
  `Tr(ρ A) = ⟨√ρ, A √ρ⟩_HS`, `Tr(ρ A B) = ⟨√ρ, A B √ρ⟩_HS`.
- **Theorem 3.1 (Eqs. 3.1–3.2)**:
  `ΔA ΔB ≥ |⟨AB⟩ - ⟨A⟩⟨B⟩| = √((1/4)|⟨[A,B]⟩|² + |(1/2)⟨{A,B}⟩ - ⟨A⟩⟨B⟩|²) ≥ (1/2)|⟨[A,B]⟩|`.
- **Theorem 2.2 (Eqs. 2.4–2.5)**:
  Universal product uncertainty relations for any `k = 2n` (even) and `k = 2n + 1` (odd)
  Hermitian observables and any density matrix `ρ`, together with comparison bounds (Eqs. 3.3–3.4).
- **Theorems 4.1 & 4.3 (Eqs. 4.1–4.2, 4.7)**:
  Three- and four-observable product uncertainty relations for any density matrix `ρ`.
- **Example 4.2 (Pauli matrices, Eqs. 1.6, 4.3–4.6)**:
  Explicit Bloch-vector verification of Eqs. (4.3), (4.5), (4.6), and (1.6) together with
  tightness witnesses at `(1/√2, 0, 1/√2)` and `(1/√3, 1/√3, 1/√3)`, plus correction of the
  `8/27` extremum direction on pure states.
-/

open scoped Matrix ComplexOrder BigOperators

namespace QatlibQuantumInformation.Papers.NumRadiusUR16

@[expose] public section

/-! ### Section 1: Pure states, operator norm, numerical radius, and Lemma 2.1 -/

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complex_star_mul_self (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [mul_comm, complex_mul_star_self]

/-- Squared Euclidean norm `∑_i ‖v_i‖²` of a vector `v : Fin d → ℂ`. -/
noncomputable def vecNormSq {d : ℕ} (v : Fin d → ℂ) : ℝ :=
  ∑ i : Fin d, ‖v i‖ ^ 2

theorem vecNormSq_nonneg {d : ℕ} (v : Fin d → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem dot_self_eq_vecNormSq {d : ℕ} (v : Fin d → ℂ) :
    star v ⬝ᵥ v = ((vecNormSq v : ℝ) : ℂ) := by
  simp only [dotProduct, Pi.star_apply, vecNormSq]
  simp_rw [complex_star_mul_self, ← Complex.ofReal_sum]

/-- Cauchy–Schwarz inequality for finite complex vectors: `‖⟨u|v⟩‖² ≤ ‖u‖² ‖v‖²`. -/
theorem dot_cauchy_schwarz {d : ℕ} (u v : Fin d → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  have htri : ‖star u ⬝ᵥ v‖ ≤ ∑ i : Fin d, ‖u i‖ * ‖v i‖ := by
    calc ‖star u ⬝ᵥ v‖
        = ‖∑ i : Fin d, star (u i) * v i‖ := rfl
      _ ≤ ∑ i : Fin d, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : Fin d, ‖u i‖ * ‖v i‖ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [norm_mul, norm_star]
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i : Fin d => ‖u i‖) (fun i => ‖v i‖)
  have hsq : ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ i : Fin d, ‖u i‖ * ‖v i‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  exact hsq.trans hcs

/-- Rank-1 projector `|x⟩⟨x|`. -/
def projOf {d : ℕ} (x : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec x (star x)

/-- Matrix commutator `[A, B] = AB - BA`. -/
def comm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A * B - B * A

/-- Matrix anticommutator `{A, B} = AB + BA`. -/
def anticomm {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  A * B + B * A

/-- Induced Euclidean operator norm `‖T‖_op = sup_{‖v‖ = 1} ‖T v‖`. -/
noncomputable def opNorm {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin d → ℂ, vecNormSq v = 1 ∧ r = Real.sqrt (vecNormSq (T.mulVec v))}

/-- Numerical radius `w(T) = sup_{‖v‖ = 1} |⟨v|T|v⟩|`. -/
noncomputable def numRadius {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  sSup {r : ℝ | ∃ v : Fin d → ℂ, vecNormSq v = 1 ∧ r = ‖star v ⬝ᵥ T.mulVec v‖}

/-- Frobenius upper bound on `‖T v‖` showing `opNorm` and `numRadius` sets are bounded above. -/
private lemma vecNormSq_mulVec_le_frob {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    vecNormSq (T.mulVec v) ≤ (∑ i : Fin d, ∑ j : Fin d, ‖T i j‖ ^ 2) * vecNormSq v := by
  unfold vecNormSq
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ => ?_
  have hcs := dot_cauchy_schwarz (fun j => star (T i j)) v
  have hlhs : star (fun j => star (T i j)) ⬝ᵥ v = T.mulVec v i := by
    simp [dotProduct, Matrix.mulVec, Pi.star_apply]
  have hrhs : vecNormSq (fun j => star (T i j)) = ∑ j : Fin d, ‖T i j‖ ^ 2 := by
    simp [vecNormSq]
  rw [hlhs, hrhs] at hcs
  exact hcs

theorem opNorm_bddAbove {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) :
    BddAbove {r : ℝ | ∃ v : Fin d → ℂ, vecNormSq v = 1 ∧
      r = Real.sqrt (vecNormSq (T.mulVec v))} := by
  refine ⟨Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖T i j‖ ^ 2), ?_⟩
  rintro r ⟨v, hv, rfl⟩
  exact Real.sqrt_le_sqrt (by simpa [hv] using vecNormSq_mulVec_le_frob T v)

theorem numRadius_bddAbove {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) :
    BddAbove {r : ℝ | ∃ v : Fin d → ℂ, vecNormSq v = 1 ∧ r = ‖star v ⬝ᵥ T.mulVec v‖} := by
  refine ⟨Real.sqrt (∑ i : Fin d, ∑ j : Fin d, ‖T i j‖ ^ 2), ?_⟩
  rintro r ⟨v, hv, rfl⟩
  have h1 : ‖star v ⬝ᵥ T.mulVec v‖ ≤ Real.sqrt (vecNormSq (T.mulVec v)) := by
    have hcs := dot_cauchy_schwarz v (T.mulVec v)
    rw [hv, one_mul] at hcs
    calc ‖star v ⬝ᵥ T.mulVec v‖
        = Real.sqrt (‖star v ⬝ᵥ T.mulVec v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (vecNormSq (T.mulVec v)) := Real.sqrt_le_sqrt hcs
  exact h1.trans (Real.sqrt_le_sqrt (by simpa [hv] using vecNormSq_mulVec_le_frob T v))

/-- Existence of a unit vector when `0 < d`. -/
private lemma exists_unit_vec {d : ℕ} (hd : 0 < d) : ∃ v : Fin d → ℂ, vecNormSq v = 1 := by
  let k0 : Fin d := ⟨0, hd⟩
  refine ⟨Pi.single k0 1, ?_⟩
  unfold vecNormSq
  rw [Finset.sum_eq_single k0]
  · simp
  · intro j _ hjk; simp [hjk]
  · intro h; exact absurd (Finset.mem_univ k0) h

theorem opNorm_nonneg {d : ℕ} (hd : 0 < d) (T : Matrix (Fin d) (Fin d) ℂ) :
    0 ≤ opNorm T := by
  obtain ⟨v, hv⟩ := exists_unit_vec hd
  exact (Real.sqrt_nonneg _).trans (le_csSup (opNorm_bddAbove T) ⟨v, hv, rfl⟩)

theorem numRadius_le_opNorm {d : ℕ} (hd : 0 < d) (T : Matrix (Fin d) (Fin d) ℂ) :
    numRadius T ≤ opNorm T := by
  obtain ⟨v₀, hv₀⟩ := exists_unit_vec hd
  apply csSup_le
  · exact ⟨‖star v₀ ⬝ᵥ T.mulVec v₀‖, v₀, hv₀, rfl⟩
  · rintro r ⟨v, hv, rfl⟩
    have hcs := dot_cauchy_schwarz v (T.mulVec v)
    rw [hv, one_mul] at hcs
    have hle : ‖star v ⬝ᵥ T.mulVec v‖ ≤ Real.sqrt (vecNormSq (T.mulVec v)) := by
      calc ‖star v ⬝ᵥ T.mulVec v‖
          = Real.sqrt (‖star v ⬝ᵥ T.mulVec v‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
        _ ≤ Real.sqrt (vecNormSq (T.mulVec v)) := Real.sqrt_le_sqrt hcs
    exact hle.trans (le_csSup (opNorm_bddAbove T) ⟨v, hv, rfl⟩)

/-- Scaling property `‖T v‖ ≤ ‖T‖_op ‖v‖` for all `v : Fin d → ℂ`. -/
theorem mulVec_norm_le_opNorm {d : ℕ} (T : Matrix (Fin d) (Fin d) ℂ) (v : Fin d → ℂ) :
    Real.sqrt (vecNormSq (T.mulVec v)) ≤ opNorm T * Real.sqrt (vecNormSq v) := by
  rcases eq_or_lt_of_le (vecNormSq_nonneg v) with hv0 | hvpos
  · have hvzero : v = 0 := by
      ext i
      have hi : ‖v i‖ ^ 2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg _)).mp hv0.symm i (Finset.mem_univ i)
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hi)
    simp [hvzero, vecNormSq]
  · let r : ℝ := Real.sqrt (vecNormSq v)
    have hr : 0 < r := Real.sqrt_pos.mpr hvpos
    let u : Fin d → ℂ := ((1 / r : ℝ) : ℂ) • v
    have hu : vecNormSq u = 1 := by
      simp only [vecNormSq, u, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
        Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr), mul_pow, ← Finset.mul_sum]
      change (1 / r) ^ 2 * vecNormSq v = 1
      have hr2 : r ^ 2 = vecNormSq v := Real.sq_sqrt hvpos.le
      rw [← hr2]; field_simp [hr.ne']
    have hTu : Real.sqrt (vecNormSq (T.mulVec u)) ≤ opNorm T :=
      le_csSup (opNorm_bddAbove T) ⟨u, hu, rfl⟩
    have hscale : vecNormSq (T.mulVec u) = (1 / r) ^ 2 * vecNormSq (T.mulVec v) := by
      simp only [u, Matrix.mulVec_smul, vecNormSq, Pi.smul_apply, smul_eq_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr), mul_pow,
        ← Finset.mul_sum]
    rw [hscale, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (one_div_pos.mpr hr).le] at hTu
    have hmul := mul_le_mul_of_nonneg_right hTu hr.le
    calc Real.sqrt (vecNormSq (T.mulVec v))
        = (1 / r * Real.sqrt (vecNormSq (T.mulVec v))) * r := by field_simp [hr.ne']
      _ ≤ opNorm T * r := hmul

/-- Submultiplicativity of operator norm: `‖S * T‖_op ≤ ‖S‖_op ‖T‖_op`. -/
theorem opNorm_mul_le {d : ℕ} (hd : 0 < d) (S T : Matrix (Fin d) (Fin d) ℂ) :
    opNorm (S * T) ≤ opNorm S * opNorm T := by
  obtain ⟨v₀, hv₀⟩ := exists_unit_vec hd
  apply csSup_le
  · exact ⟨Real.sqrt (vecNormSq ((S * T).mulVec v₀)), v₀, hv₀, rfl⟩
  · rintro r ⟨v, hv, rfl⟩
    rw [← Matrix.mulVec_mulVec]
    calc Real.sqrt (vecNormSq (S.mulVec (T.mulVec v)))
        ≤ opNorm S * Real.sqrt (vecNormSq (T.mulVec v)) := mulVec_norm_le_opNorm S (T.mulVec v)
      _ ≤ opNorm S * (opNorm T * Real.sqrt (vecNormSq v)) :=
          mul_le_mul_of_nonneg_left (mulVec_norm_le_opNorm T v) (opNorm_nonneg hd S)
      _ = opNorm S * opNorm T := by rw [hv, Real.sqrt_one, mul_one]

/-- Pure-state expectation value `⟨x|A|x⟩`. -/
def pureExp {d : ℕ} (x : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  star x ⬝ᵥ A.mulVec x

/-- Pure-state variance `ΔA² = ‖A x - ⟨A⟩ x‖²`. -/
noncomputable def pureVar {d : ℕ} (x : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  vecNormSq (A.mulVec x - pureExp x A • x)

/-- Pure-state standard deviation `ΔA = √(ΔA²)`. -/
noncomputable def pureStdDev {d : ℕ} (x : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (pureVar x A)

theorem pureExp_hermitian_conj {d : ℕ} {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian)
    (x : Fin d → ℂ) : star (pureExp x A) = pureExp x A := by
  unfold pureExp
  simp only [dotProduct, Matrix.mulVec, star_sum, star_mul', star_star, Pi.star_apply,
    Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hij : star (A j i) = A i j := by
    have := congrFun (congrFun hA.eq i) j
    simpa [Matrix.conjTranspose_apply] using this
  rw [hij]
  ring

theorem pureVar_eq_exp_sq_sub {d : ℕ} {x : Fin d → ℂ} (hx : vecNormSq x = 1)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    pureVar x A = (pureExp x (A * A) - pureExp x A ^ 2).re := by
  let u := A.mulVec x - pureExp x A • x
  have hu : ((pureVar x A : ℝ) : ℂ) = star u ⬝ᵥ u := (dot_self_eq_vecNormSq u).symm
  have hAxA : star (A.mulVec x) ⬝ᵥ A.mulVec x = pureExp x (A * A) := by
    have h1 : star (A.mulVec x) = star x ᵥ* A := by
      ext j
      simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
      refine Finset.sum_congr rfl fun i _ => ?_
      have hij : star (A j i) = A i j := by
        have := congrFun (congrFun hA.eq i) j
        simpa [Matrix.conjTranspose_apply] using this
      rw [hij, mul_comm]
    rw [h1, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
    rfl
  have hAxx : star (A.mulVec x) ⬝ᵥ x = pureExp x A := by
    rw [← star_star (star (A.mulVec x) ⬝ᵥ x)]
    have hstar : star (star (A.mulVec x) ⬝ᵥ x) = pureExp x A := by
      simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply, pureExp]
      refine Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [hstar, pureExp_hermitian_conj hA x]
  have hxx : star x ⬝ᵥ x = 1 := by rw [dot_self_eq_vecNormSq, hx, Complex.ofReal_one]
  have hexp : star u ⬝ᵥ u = pureExp x (A * A) - pureExp x A ^ 2 := by
    simp only [u, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
      dotProduct_smul, smul_eq_mul, pureExp_hermitian_conj hA x, hAxA, hAxx, hxx]
    have hAx : star x ⬝ᵥ A.mulVec x = pureExp x A := rfl
    rw [hAx]
    ring
  have hre := congrArg Complex.re (hu.trans hexp)
  simpa using hre

/-- Key rank-2 action formula: `[A, |x⟩⟨x|] v = ⟨x|v⟩ u - ⟨u|v⟩ x` where `u = A x - ⟨A⟩ x`. -/
theorem comm_proj_mulVec {d : ℕ} {x : Fin d → ℂ} (hx : vecNormSq x = 1)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) (v : Fin d → ℂ) :
    (comm A (projOf x)).mulVec v =
      (star x ⬝ᵥ v) • (A.mulVec x - pureExp x A • x) -
        (star (A.mulVec x - pureExp x A • x) ⬝ᵥ v) • x := by
  ext i
  have h1 : (A * projOf x).mulVec v i = (star x ⬝ᵥ v) * (A.mulVec x i) := by
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, projOf, Matrix.vecMulVec_apply,
      Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have h2 : (projOf x * A).mulVec v i = (star (A.mulVec x) ⬝ᵥ v) * x i := by
    have hst : star (A.mulVec x) ⬝ᵥ v = ∑ j : Fin d, ∑ k : Fin d, star (x j) * A j k * v k := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      have hjk : star (A k j) = A j k := by
        have := congrFun (congrFun hA.eq j) k
        simpa [Matrix.conjTranspose_apply] using this
      rw [hjk]; ring
    rw [hst]
    simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, projOf, Matrix.vecMulVec_apply,
      Pi.star_apply, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have h3 : star (A.mulVec x - pureExp x A • x) ⬝ᵥ v =
      star (A.mulVec x) ⬝ᵥ v - pureExp x A * (star x ⬝ᵥ v) := by
    rw [star_sub, star_smul, sub_dotProduct, smul_dotProduct, smul_eq_mul,
      pureExp_hermitian_conj hA x]
  simp only [comm, Matrix.sub_mulVec, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, h1, h2, h3]
  have _ := hx
  ring

/-- Bessel inequality for two orthogonal vectors `x, u` with `‖x‖ = 1`:
`|⟨x|v⟩|² ‖u‖² + |⟨u|v⟩|² ≤ ‖u‖² ‖v‖²`. -/
private lemma bessel_two_orth {d : ℕ} {x u : Fin d → ℂ} (hx : vecNormSq x = 1)
    (horth : star x ⬝ᵥ u = 0) (v : Fin d → ℂ) :
    ‖star x ⬝ᵥ v‖ ^ 2 * vecNormSq u + ‖star u ⬝ᵥ v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  let w := v - (star x ⬝ᵥ v) • x
  have huw : star u ⬝ᵥ w = star u ⬝ᵥ v := by
    have hux : star u ⬝ᵥ x = 0 := by
      have hst : star (star x ⬝ᵥ u) = star u ⬝ᵥ x := by
        simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      rw [← hst, horth, star_zero]
    simp only [w, dotProduct_sub, dotProduct_smul, smul_eq_mul, hux, mul_zero, sub_zero]
  have hpyth : vecNormSq w = vecNormSq v - ‖star x ⬝ᵥ v‖ ^ 2 := by
    have h2 : star w ⬝ᵥ w = star v ⬝ᵥ v - star (star x ⬝ᵥ v) * (star x ⬝ᵥ v) := by
      have hwx : star v ⬝ᵥ x = star (star x ⬝ᵥ v) := by
        simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
        exact Finset.sum_congr rfl fun i _ => mul_comm _ _
      simp only [w, star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
        dotProduct_smul, smul_eq_mul, dot_self_eq_vecNormSq x, hx, Complex.ofReal_one, mul_one, hwx]
      ring
    rw [dot_self_eq_vecNormSq w, dot_self_eq_vecNormSq v, complex_star_mul_self,
      ← Complex.ofReal_sub] at h2
    exact Complex.ofReal_injective h2
  have hcs := dot_cauchy_schwarz u w
  rw [huw, hpyth] at hcs
  linarith

/-- **Lemma 2.1 of Hou & He 2016**:
For any unit pure state `|x⟩` and Hermitian observable `A`,
`ΔA = ‖[A, |x⟩⟨x|]‖_op = w([A, |x⟩⟨x|])`. -/
theorem lemma2_1_stdDev_eq_opNorm_eq_numRadius {d : ℕ} (hd : 0 < d)
    {x : Fin d → ℂ} (hx : vecNormSq x = 1)
    {A : Matrix (Fin d) (Fin d) ℂ} (hA : A.IsHermitian) :
    pureStdDev x A = opNorm (comm A (projOf x)) ∧
    opNorm (comm A (projOf x)) = numRadius (comm A (projOf x)) := by
  let u := A.mulVec x - pureExp x A • x
  have horth : star x ⬝ᵥ u = 0 := by
    simp only [u, dotProduct_sub, dotProduct_smul, smul_eq_mul, dot_self_eq_vecNormSq, hx,
      Complex.ofReal_one, mul_one]
    exact sub_self _
  have hux : star u ⬝ᵥ x = 0 := by
    have hst : star (star x ⬝ᵥ u) = star u ⬝ᵥ x := by
      simp only [dotProduct, star_sum, star_mul', star_star, Pi.star_apply]
      exact Finset.sum_congr rfl fun i _ => mul_comm _ _
    rw [← hst, horth, star_zero]
  have hop_le : opNorm (comm A (projOf x)) ≤ pureStdDev x A := by
    apply csSup_le
    · exact ⟨Real.sqrt (vecNormSq ((comm A (projOf x)).mulVec x)), x, hx, rfl⟩
    · rintro r ⟨v, hv, rfl⟩
      rw [comm_proj_mulVec hx hA v]
      have hnsq : vecNormSq ((star x ⬝ᵥ v) • u - (star u ⬝ᵥ v) • x) =
          ‖star x ⬝ᵥ v‖ ^ 2 * vecNormSq u + ‖star u ⬝ᵥ v‖ ^ 2 := by
        have h2 : star ((star x ⬝ᵥ v) • u - (star u ⬝ᵥ v) • x) ⬝ᵥ
            ((star x ⬝ᵥ v) • u - (star u ⬝ᵥ v) • x) =
            (star (star x ⬝ᵥ v) * (star x ⬝ᵥ v)) * (star u ⬝ᵥ u) +
            (star (star u ⬝ᵥ v) * (star u ⬝ᵥ v)) * (star x ⬝ᵥ x) := by
          simp only [star_sub, star_smul, sub_dotProduct, dotProduct_sub, smul_dotProduct,
            dotProduct_smul, smul_eq_mul, horth, hux, mul_zero, sub_zero, zero_sub]
          ring
        rw [dot_self_eq_vecNormSq, complex_star_mul_self, complex_star_mul_self,
          dot_self_eq_vecNormSq u, dot_self_eq_vecNormSq x, hx, Complex.ofReal_one, mul_one,
          ← Complex.ofReal_mul, ← Complex.ofReal_add] at h2
        exact Complex.ofReal_injective h2
      rw [hnsq]
      have hb := bessel_two_orth hx horth v
      rw [hv, mul_one] at hb
      exact Real.sqrt_le_sqrt hb
  have hsd_le_nr : pureStdDev x A ≤ numRadius (comm A (projOf x)) := by
    rcases eq_or_lt_of_le (vecNormSq_nonneg u) with hu0 | hupos
    · have hsd0 : pureStdDev x A = 0 := by
        change Real.sqrt (vecNormSq u) = 0
        rw [← hu0, Real.sqrt_zero]
      rw [hsd0]
      exact (norm_nonneg _).trans (le_csSup (numRadius_bddAbove _) ⟨x, hx, rfl⟩)
    · let r : ℝ := Real.sqrt (vecNormSq u)
      have hr : 0 < r := Real.sqrt_pos.mpr hupos
      have hr2 : r ^ 2 = vecNormSq u := Real.sq_sqrt hupos.le
      let y : Fin d → ℂ := ((1 / r : ℝ) : ℂ) • u
      have hy : vecNormSq y = 1 := by
        simp only [vecNormSq, y, Pi.smul_apply, smul_eq_mul, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos (one_div_pos.mpr hr), mul_pow, ← Finset.mul_sum]
        change (1 / r) ^ 2 * vecNormSq u = 1
        rw [← hr2]; field_simp [hr.ne']
      have hxy : star x ⬝ᵥ y = 0 := by simp [y, dotProduct_smul, horth]
      have hyx : star y ⬝ᵥ x = 0 := by simp [y, star_smul, smul_dotProduct, hux]
      have huy : star u ⬝ᵥ y = ((r : ℝ) : ℂ) := by
        simp only [y, dotProduct_smul, smul_eq_mul, dot_self_eq_vecNormSq u, ← hr2]
        push_cast; field_simp [hr.ne']
      have hyu : star y ⬝ᵥ u = ((r : ℝ) : ℂ) := by
        simp only [y, star_smul, smul_dotProduct, smul_eq_mul, Complex.star_def,
          Complex.conj_ofReal, dot_self_eq_vecNormSq u, ← hr2]
        push_cast; field_simp [hr.ne']
      let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
      let v : Fin d → ℂ := c • (x + Complex.I • y)
      have hc2 : (1 / Real.sqrt 2 : ℝ) ^ 2 = 1 / 2 := by
        rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      have hv : vecNormSq v = 1 := by
        have h2 : star v ⬝ᵥ v =
            (star c * c) * ((star x ⬝ᵥ x) + (star Complex.I * Complex.I) * (star y ⬝ᵥ y)) := by
          simp only [v, star_smul, star_add, smul_dotProduct, dotProduct_smul, add_dotProduct,
            dotProduct_add, smul_eq_mul, hxy, hyx, mul_zero, add_zero, zero_add]
          ring
        have hsc : star c * c = ((1 / 2 : ℝ) : ℂ) := by
          simp only [c, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, ← sq, hc2]
        have hI : star Complex.I * Complex.I = 1 := by simp
        rw [dot_self_eq_vecNormSq v, hsc, hI, one_mul, dot_self_eq_vecNormSq x,
          dot_self_eq_vecNormSq y, hx, hy, Complex.ofReal_one] at h2
        have hre := congrArg Complex.re h2
        norm_num at hre
        exact hre
      have hquad : star v ⬝ᵥ (comm A (projOf x)).mulVec v = - (Complex.I * ((r : ℝ) : ℂ)) := by
        rw [comm_proj_mulVec hx hA v]
        change star v ⬝ᵥ ((star x ⬝ᵥ v) • u - (star u ⬝ᵥ v) • x) = _
        have hxv : star x ⬝ᵥ v = c := by
          simp [v, dotProduct_smul, dotProduct_add, hxy, dot_self_eq_vecNormSq x, hx]
        have huv : star u ⬝ᵥ v = c * Complex.I * ((r : ℝ) : ℂ) := by
          simp only [v, dotProduct_smul, dotProduct_add, smul_eq_mul, hux, huy, zero_add]
          ring
        have hvu : star v ⬝ᵥ u = star c * (-Complex.I) * ((r : ℝ) : ℂ) := by
          simp only [v, star_smul, star_add, smul_dotProduct, add_dotProduct, smul_eq_mul,
            horth, hyu, zero_add, Complex.star_def, Complex.conj_I]
          ring
        have hvx : star v ⬝ᵥ x = star c := by
          simp [v, star_smul, star_add, smul_dotProduct, add_dotProduct, hyx,
            dot_self_eq_vecNormSq x, hx]
        have hsc : star c * c = ((1 / 2 : ℝ) : ℂ) := by
          simp only [c, Complex.star_def, Complex.conj_ofReal]
          rw [← Complex.ofReal_mul, ← sq, hc2]
        rw [dotProduct_sub, hxv, huv, dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul,
          hvu, hvx]
        calc c * (star c * -Complex.I * ↑r) - c * Complex.I * ↑r * star c
            = - (2 * (star c * c) * Complex.I * ↑r) := by ring
          _ = - (Complex.I * ↑r) := by rw [hsc]; push_cast; ring
      have hnorm : ‖star v ⬝ᵥ (comm A (projOf x)).mulVec v‖ = pureStdDev x A := by
        rw [hquad, norm_neg, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hr]
        rfl
      rw [← hnorm]
      exact le_csSup (numRadius_bddAbove _) ⟨v, hv, rfl⟩
  have hnr_le_op := numRadius_le_opNorm hd (comm A (projOf x))
  exact ⟨le_antisymm (hsd_le_nr.trans hnr_le_op) hop_le,
         le_antisymm (hop_le.trans hsd_le_nr) hnr_le_op⟩

/-- Ordered matrix product `∏_{j=0}^{k-1} M_j`. -/
def matProd {d : ℕ} : {k : ℕ} → (Fin k → Matrix (Fin d) (Fin d) ℂ) → Matrix (Fin d) (Fin d) ℂ
  | 0, _ => 1
  | _ + 1, M => M 0 * matProd (fun j => M j.succ)

theorem opNorm_matProd_le {d : ℕ} (hd : 0 < d) :
    ∀ {k : ℕ}, 0 < k → (M : Fin k → Matrix (Fin d) (Fin d) ℂ) →
      opNorm (matProd M) ≤ ∏ j : Fin k, opNorm (M j)
  | 0, hk, _ => absurd hk (Nat.lt_irrefl 0)
  | 1, _, M => by
    have h1 : matProd M = M 0 := by simp [matProd]
    rw [h1, Fin.prod_univ_one]
  | k + 2, _, M => by
    rw [Fin.prod_univ_succ]
    change opNorm (M 0 * matProd (fun j : Fin (k + 1) => M j.succ)) ≤ _
    exact (opNorm_mul_le hd (M 0) _).trans
      (mul_le_mul_of_nonneg_left (opNorm_matProd_le hd (Nat.succ_pos k) _) (opNorm_nonneg hd _))

/-- **Eq. (2.1) of Hou & He 2016**:
For `k > 0` Hermitian observables `A_1, …, A_k` and a unit pure state `|x⟩`,
`∏ ΔA_j = ∏ ‖[A_j, |x⟩⟨x|]‖_op ≥ ‖∏ [A_j, |x⟩⟨x|]‖_op ≥ w(∏ [A_j, |x⟩⟨x|])`. -/
theorem eq2_1_prod_stdDev_ge_numRadius {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {x : Fin d → ℂ} (hx : vecNormSq x = 1)
    {A : Fin k → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ j, (A j).IsHermitian) :
    numRadius (matProd fun j => comm (A j) (projOf x)) ≤
      opNorm (matProd fun j => comm (A j) (projOf x)) ∧
    opNorm (matProd fun j => comm (A j) (projOf x)) ≤
      ∏ j : Fin k, pureStdDev x (A j) := by
  refine ⟨numRadius_le_opNorm hd _, ?_⟩
  have heq : ∏ j : Fin k, pureStdDev x (A j) =
      ∏ j : Fin k, opNorm (comm (A j) (projOf x)) :=
    Finset.prod_congr rfl fun j _ => (lemma2_1_stdDev_eq_opNorm_eq_numRadius hd hx (hA j)).1
  rw [heq]
  exact opNorm_matProd_le hd hk _

/-- **Eq. (2.2) of Hou & He 2016**:
Permutation-maximized numerical-radius lower bound `∏ ΔA_j ≥ max_π w(∏ [A_{π(j)}, |x⟩⟨x|])`. -/
theorem eq2_2_prod_stdDev_ge_perm_max {d k : ℕ} (hd : 0 < d) (hk : 0 < k)
    {x : Fin d → ℂ} (hx : vecNormSq x = 1)
    {A : Fin k → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ j, (A j).IsHermitian) :
    Finset.univ.sup' Finset.univ_nonempty
      (fun π : Equiv.Perm (Fin k) =>
        numRadius (matProd fun j => comm (A (π j)) (projOf x))) ≤
      ∏ j : Fin k, pureStdDev x (A j) := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun π _ => ?_
  have h1 := eq2_1_prod_stdDev_ge_numRadius hd hk hx (fun j => hA (π j))
  have hperm : ∏ j : Fin k, pureStdDev x (A (π j)) = ∏ j : Fin k, pureStdDev x (A j) :=
    Equiv.prod_comp π (fun j => pureStdDev x (A j))
  rw [← hperm]
  exact h1.1.trans h1.2

/-! ### Section 2: Lemma A1 — Exact numerical radii of `E₁` and `E₂` -/

/-- The `2 × 2` matrix `E₂ = [[0, a], [c, 0]]` in Lemma A1. -/
def matE2 (a c : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, a; c, 0]

/-- The `3 × 3` matrix `E₁ = [[0, a, b], [c, 0, 0], [0, 0, 0]]` in Lemma A1. -/
def matE1 (a b c : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  !![0, a, b; c, 0, 0; 0, 0, 0]

/-- Existence of unit complex numbers `z, w` aligning `a z`, `c z*`, and `b w` onto the same ray. -/
private lemma exists_aligned_phases (a b c : ℂ) :
    ∃ z w : ℂ, ‖z‖ = 1 ∧ ‖w‖ = 1 ∧
      ‖a * z + c * star z‖ = ‖a‖ + ‖c‖ ∧
      ∃ φ : ℂ, ‖φ‖ = 1 ∧ a * z + c * star z = φ * ((‖a‖ + ‖c‖ : ℝ) : ℂ) ∧
        b * w = φ * ((‖b‖ : ℝ) : ℂ) := by
  have unit_polar : ∀ s : ℂ, ∃ θ : ℝ, s = Complex.exp (Complex.I * (θ : ℂ)) * ((‖s‖ : ℝ) : ℂ) := by
    intro s
    refine ⟨Complex.arg s, ?_⟩
    calc s = ((‖s‖ : ℝ) : ℂ) * Complex.exp ((Complex.arg s : ℂ) * Complex.I) :=
          (Complex.norm_mul_exp_arg_mul_I s).symm
      _ = Complex.exp (Complex.I * (Complex.arg s : ℂ)) * ((‖s‖ : ℝ) : ℂ) := by
          rw [mul_comm Complex.I, mul_comm]
  obtain ⟨θa, ha⟩ := unit_polar a
  obtain ⟨θc, hc⟩ := unit_polar c
  obtain ⟨θb, hb⟩ := unit_polar b
  let ψ : ℝ := (θc - θa) / 2
  let φθ : ℝ := (θa + θc) / 2
  let z : ℂ := Complex.exp (Complex.I * (ψ : ℂ))
  let φ : ℂ := Complex.exp (Complex.I * (φθ : ℂ))
  let w : ℂ := Complex.exp (Complex.I * ((φθ - θb : ℝ) : ℂ))
  have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := fun t => by
    rw [mul_comm]; exact Complex.norm_exp_ofReal_mul_I t
  have hstar_z : star z = Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ)) := by
    simp only [z, Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I,
      Complex.conj_ofReal]
    congr 1; push_cast; ring
  have haz : a * z = φ * ((‖a‖ : ℝ) : ℂ) := by
    have hexp : Complex.exp (Complex.I * (θa : ℂ)) * z = φ := by
      simp only [z, φ, ← Complex.exp_add]
      congr 1; push_cast [ψ, φθ]; ring
    calc a * z = (Complex.exp (Complex.I * (θa : ℂ)) * ↑‖a‖) * z := by rw [← ha]
      _ = (Complex.exp (Complex.I * (θa : ℂ)) * z) * ↑‖a‖ := by ring
      _ = φ * ↑‖a‖ := by rw [hexp]
  have hcz : c * star z = φ * ((‖c‖ : ℝ) : ℂ) := by
    have hexp : Complex.exp (Complex.I * (θc : ℂ)) * Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ)) = φ := by
      rw [← Complex.exp_add]
      congr 1; push_cast [ψ, φθ]; ring
    calc c * star z = (Complex.exp (Complex.I * (θc : ℂ)) * ↑‖c‖) *
            Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ)) := by rw [← hc, hstar_z]
      _ = (Complex.exp (Complex.I * (θc : ℂ)) * Complex.exp (Complex.I * ((-ψ : ℝ) : ℂ))) * ↑‖c‖ := by ring
      _ = φ * ↑‖c‖ := by rw [hexp]
  have hbw : b * w = φ * ((‖b‖ : ℝ) : ℂ) := by
    have hexp : Complex.exp (Complex.I * (θb : ℂ)) * w = φ := by
      simp only [w, φ, ← Complex.exp_add]
      congr 1; push_cast; ring
    calc b * w = (Complex.exp (Complex.I * (θb : ℂ)) * ↑‖b‖) * w := by rw [← hb]
      _ = (Complex.exp (Complex.I * (θb : ℂ)) * w) * ↑‖b‖ := by ring
      _ = φ * ↑‖b‖ := by rw [hexp]
  have hsum : a * z + c * star z = φ * ((‖a‖ + ‖c‖ : ℝ) : ℂ) := by
    rw [haz, hcz]; push_cast; ring
  refine ⟨z, w, hnorm_exp ψ, hnorm_exp (φθ - θb), ?_, φ, hnorm_exp φθ, hsum, hbw⟩
  rw [hsum, norm_mul, hnorm_exp φθ, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (add_nonneg (norm_nonneg a) (norm_nonneg c))]

/-- **Lemma A1 (Part 2) of Hou & He 2016**:
`w(E₂) = (1/2) (|a| + |c|)`. -/
theorem lemmaA1_E2_numRadius (a c : ℂ) :
    numRadius (matE2 a c) = (‖a‖ + ‖c‖) / 2 := by
  apply le_antisymm
  · obtain ⟨v₀, hv₀⟩ := exists_unit_vec (by decide : 0 < 2)
    apply csSup_le
    · exact ⟨‖star v₀ ⬝ᵥ (matE2 a c).mulVec v₀‖, v₀, hv₀, rfl⟩
    · rintro r ⟨v, hv, rfl⟩
      have hq : star v ⬝ᵥ (matE2 a c).mulVec v =
          star (v 0) * (a * v 1) + star (v 1) * (c * v 0) := by
        simp [dotProduct, Matrix.mulVec, matE2, Fin.sum_univ_two]
      rw [hq]
      have h1 : ‖star (v 0) * (a * v 1) + star (v 1) * (c * v 0)‖ ≤
          (‖a‖ + ‖c‖) * (‖v 0‖ * ‖v 1‖) := by
        calc ‖star (v 0) * (a * v 1) + star (v 1) * (c * v 0)‖
            ≤ ‖star (v 0) * (a * v 1)‖ + ‖star (v 1) * (c * v 0)‖ := norm_add_le _ _
          _ = (‖a‖ + ‖c‖) * (‖v 0‖ * ‖v 1‖) := by
            simp only [norm_mul, norm_star]; ring
      have hv2 : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 = 1 := by simpa [vecNormSq, Fin.sum_univ_two] using hv
      have hamgm : ‖v 0‖ * ‖v 1‖ ≤ 1 / 2 := by nlinarith [sq_nonneg (‖v 0‖ - ‖v 1‖)]
      have hnn : 0 ≤ ‖a‖ + ‖c‖ := add_nonneg (norm_nonneg a) (norm_nonneg c)
      nlinarith
  · obtain ⟨z, _, hz, _, halign, _⟩ := exists_aligned_phases a 0 c
    let s : ℝ := 1 / Real.sqrt 2
    have hs : 0 < s := by positivity
    have hs2 : s ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
    let v : Fin 2 → ℂ := ![((s : ℝ) : ℂ), ((s : ℝ) : ℂ) * z]
    have hv : vecNormSq v = 1 := by
      simp only [vecNormSq, Fin.sum_univ_two, v, Matrix.cons_val_zero, Matrix.cons_val_one,
        norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs, hz, mul_one]
      linarith
    have hq : star v ⬝ᵥ (matE2 a c).mulVec v = ((1 / 2 : ℝ) : ℂ) * (a * z + c * star z) := by
      simp only [dotProduct, Matrix.mulVec, matE2, v, Fin.sum_univ_two, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.of_apply, Pi.star_apply,
        zero_mul, zero_add, add_zero, Complex.star_def, map_mul, Complex.conj_ofReal]
      have hs2c : ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, ← sq, hs2]
      calc ↑s * (a * (↑s * z)) + ↑s * (starRingEnd ℂ) z * (c * ↑s)
          = (↑s * ↑s) * (a * z + c * starRingEnd ℂ z) := by ring
        _ = ((1 / 2 : ℝ) : ℂ) * (a * z + c * star z) := by rw [hs2c]; rfl
    have hval : ‖star v ⬝ᵥ (matE2 a c).mulVec v‖ = (‖a‖ + ‖c‖) / 2 := by
      rw [hq, norm_mul, halign, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      ring
    rw [← hval]
    exact le_csSup (numRadius_bddAbove _) ⟨v, hv, rfl⟩

/-- **Lemma A1 (Part 1) of Hou & He 2016**:
`w(E₁) = (1/2) √(|b|² + (|a| + |c|)²)`. -/
theorem lemmaA1_E1_numRadius (a b c : ℂ) :
    numRadius (matE1 a b c) = Real.sqrt (‖b‖ ^ 2 + (‖a‖ + ‖c‖) ^ 2) / 2 := by
  let R : ℝ := Real.sqrt (‖b‖ ^ 2 + (‖a‖ + ‖c‖) ^ 2)
  have hR_nn : 0 ≤ R := Real.sqrt_nonneg _
  have hR2 : R ^ 2 = ‖b‖ ^ 2 + (‖a‖ + ‖c‖) ^ 2 := Real.sq_sqrt (by positivity)
  apply le_antisymm
  · obtain ⟨v₀, hv₀⟩ := exists_unit_vec (by decide : 0 < 3)
    apply csSup_le
    · exact ⟨‖star v₀ ⬝ᵥ (matE1 a b c).mulVec v₀‖, v₀, hv₀, rfl⟩
    · rintro r ⟨v, hv, rfl⟩
      have hq : star v ⬝ᵥ (matE1 a b c).mulVec v =
          star (v 0) * (a * v 1) + star (v 0) * (b * v 2) + star (v 1) * (c * v 0) := by
        simp [dotProduct, Matrix.mulVec, matE1, Fin.sum_univ_three]
        ring
      rw [hq]
      have h1 : ‖star (v 0) * (a * v 1) + star (v 0) * (b * v 2) + star (v 1) * (c * v 0)‖ ≤
          ‖v 0‖ * ((‖a‖ + ‖c‖) * ‖v 1‖ + ‖b‖ * ‖v 2‖) := by
        calc ‖star (v 0) * (a * v 1) + star (v 0) * (b * v 2) + star (v 1) * (c * v 0)‖
            ≤ ‖star (v 0) * (a * v 1) + star (v 0) * (b * v 2)‖ + ‖star (v 1) * (c * v 0)‖ :=
              norm_add_le _ _
          _ ≤ ‖star (v 0) * (a * v 1)‖ + ‖star (v 0) * (b * v 2)‖ + ‖star (v 1) * (c * v 0)‖ := by
              linarith [norm_add_le (star (v 0) * (a * v 1)) (star (v 0) * (b * v 2))]
          _ = ‖v 0‖ * ((‖a‖ + ‖c‖) * ‖v 1‖ + ‖b‖ * ‖v 2‖) := by
              simp only [norm_mul, norm_star]; ring
      have hv3 : ‖v 0‖ ^ 2 + ‖v 1‖ ^ 2 + ‖v 2‖ ^ 2 = 1 := by
        simpa [vecNormSq, Fin.sum_univ_three] using hv
      have hcs : ((‖a‖ + ‖c‖) * ‖v 1‖ + ‖b‖ * ‖v 2‖) ^ 2 ≤
          R ^ 2 * (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) := by
        rw [hR2]
        nlinarith [sq_nonneg ((‖a‖ + ‖c‖) * ‖v 2‖ - ‖b‖ * ‖v 1‖)]
      have hprod : (‖v 0‖ * ((‖a‖ + ‖c‖) * ‖v 1‖ + ‖b‖ * ‖v 2‖)) ^ 2 ≤ (R / 2) ^ 2 := by
        have h0 : ‖v 0‖ ^ 2 * (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2) ≤ 1 / 4 := by
          nlinarith [sq_nonneg (‖v 0‖ ^ 2 - (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2))]
        calc (‖v 0‖ * ((‖a‖ + ‖c‖) * ‖v 1‖ + ‖b‖ * ‖v 2‖)) ^ 2
            = ‖v 0‖ ^ 2 * ((‖a‖ + ‖c‖) * ‖v 1‖ + ‖b‖ * ‖v 2‖) ^ 2 := by ring
          _ ≤ ‖v 0‖ ^ 2 * (R ^ 2 * (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2)) :=
              mul_le_mul_of_nonneg_left hcs (sq_nonneg _)
          _ = R ^ 2 * (‖v 0‖ ^ 2 * (‖v 1‖ ^ 2 + ‖v 2‖ ^ 2)) := by ring
          _ ≤ R ^ 2 * (1 / 4) := mul_le_mul_of_nonneg_left h0 (sq_nonneg R)
          _ = (R / 2) ^ 2 := by ring
      have h2 : ‖v 0‖ * ((‖a‖ + ‖c‖) * ‖v 1‖ + ‖b‖ * ‖v 2‖) ≤ R / 2 := by
        have hnn : 0 ≤ ‖v 0‖ * ((‖a‖ + ‖c‖) * ‖v 1‖ + ‖b‖ * ‖v 2‖) := by positivity
        nlinarith [hprod, hR_nn]
      exact h1.trans h2
  · rcases eq_or_lt_of_le hR_nn with hR0 | hRpos
    · change R / 2 ≤ numRadius (matE1 a b c)
      rw [← hR0, zero_div]
      obtain ⟨v₀, hv₀⟩ := exists_unit_vec (by decide : 0 < 3)
      exact (norm_nonneg _).trans (le_csSup (numRadius_bddAbove _) ⟨v₀, hv₀, rfl⟩)
    · obtain ⟨z, w, hz, hw, _, φ, hφ, hsum, hbw⟩ := exists_aligned_phases a b c
      let s : ℝ := 1 / Real.sqrt 2
      have hs : 0 < s := by positivity
      have hs2 : s ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      let t1 : ℝ := (‖a‖ + ‖c‖) / R
      let t2 : ℝ := ‖b‖ / R
      have ht1 : 0 ≤ t1 := by positivity
      have ht2 : 0 ≤ t2 := by positivity
      have ht_sq : t1 ^ 2 + t2 ^ 2 = 1 := by
        simp only [t1, t2, div_pow]
        rw [← add_div, add_comm, ← hR2, div_self (pow_ne_zero 2 hRpos.ne')]
      let v : Fin 3 → ℂ := ![((s : ℝ) : ℂ), ((s * t1 : ℝ) : ℂ) * z, ((s * t2 : ℝ) : ℂ) * w]
      have hv : vecNormSq v = 1 := by
        simp only [vecNormSq, Fin.sum_univ_three, v, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, norm_mul, Complex.norm_real,
          Real.norm_eq_abs, abs_of_pos hs, abs_of_nonneg ht1, abs_of_nonneg ht2, hz, hw, mul_one]
        have : s ^ 2 + (s * t1) ^ 2 + (s * t2) ^ 2 = s ^ 2 * (1 + (t1 ^ 2 + t2 ^ 2)) := by ring
        rw [this, ht_sq, hs2]; norm_num
      have hq : star v ⬝ᵥ (matE1 a b c).mulVec v = φ * ((R / 2 : ℝ) : ℂ) := by
        have hq0 : star v ⬝ᵥ (matE1 a b c).mulVec v =
            star (v 0) * (a * v 1) + star (v 0) * (b * v 2) + star (v 1) * (c * v 0) := by
          simp [dotProduct, Matrix.mulVec, matE1, Fin.sum_univ_three]; ring
        rw [hq0]
        simp only [v, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.tail_cons, Matrix.head_cons, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hs2c : ((s : ℝ) : ℂ) * ((s : ℝ) : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, ← sq, hs2]
        have h1' : ↑s * (a * (↑(s * t1) * z)) + ↑s * (b * (↑(s * t2) * w)) +
            ↑(s * t1) * (starRingEnd ℂ) z * (c * ↑s) =
            (↑s * ↑s) * (↑t1 * (a * z + c * star z) + ↑t2 * (b * w)) := by
          simp only [Complex.ofReal_mul, Complex.star_def]; ring
        rw [h1', hs2c, hsum, hbw]
        have hRalg : (1 / 2 : ℝ) * (t1 * (‖a‖ + ‖c‖) + t2 * ‖b‖) = R / 2 := by
          simp only [t1, t2]
          have : (‖a‖ + ‖c‖) / R * (‖a‖ + ‖c‖) + ‖b‖ / R * ‖b‖ = R ^ 2 / R := by
            rw [hR2]; ring
          rw [this, sq, mul_div_cancel_right₀ R hRpos.ne']; ring
        have hRalgC : (((1 / 2 : ℝ) : ℂ) * (↑t1 * (φ * ↑(‖a‖ + ‖c‖)) + ↑t2 * (φ * ↑‖b‖))) =
            φ * (((1 / 2 : ℝ) * (t1 * (‖a‖ + ‖c‖) + t2 * ‖b‖) : ℝ) : ℂ) := by
          push_cast; ring
        rw [hRalgC, hRalg]
      have hval : ‖star v ⬝ᵥ (matE1 a b c).mulVec v‖ = R / 2 := by
        rw [hq, norm_mul, hφ, one_mul, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (div_pos hRpos two_pos)]
      rw [← hval]
      exact le_csSup (numRadius_bddAbove _) ⟨v, hv, rfl⟩

/-! ### Section 3: Density matrices, Hilbert–Schmidt lift, and Theorem 3.1 (Eqs. 3.1–3.2) -/

/-- A density matrix on `ℂ^d`: positive semidefinite with unit trace. -/
def IsDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Complex expectation value `⟨A⟩_ρ = Tr(ρ A)`. -/
def mixedExpC {d : ℕ} (ρ A : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  (ρ * A).trace

/-- Real expectation value `⟨A⟩_ρ = Re Tr(ρ A)`. -/
def mixedExp {d : ℕ} (ρ A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (mixedExpC ρ A).re

/-- Covariance `Cov_ρ(A, B) = ⟨AB⟩_ρ - ⟨A⟩_ρ ⟨B⟩_ρ`. -/
def mixedCov {d : ℕ} (ρ A B : Matrix (Fin d) (Fin d) ℂ) : ℂ :=
  mixedExpC ρ (A * B) - mixedExpC ρ A * mixedExpC ρ B

/-- Mixed-state variance `Δ_ρ²(A) = Re(⟨A²⟩_ρ - ⟨A⟩_ρ²)`. -/
def mixedVar {d : ℕ} (ρ A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (mixedCov ρ A A).re

/-- Mixed-state standard deviation `Δ_ρ(A) = √(Δ_ρ²(A))`. -/
noncomputable def mixedStdDev {d : ℕ} (ρ A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  Real.sqrt (mixedVar ρ A)

/-- Positive semidefinite square root `√ρ` of a PSD matrix `ρ` via spectral decomposition. -/
noncomputable def matSqrt {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    Matrix (Fin d) (Fin d) ℂ :=
  let U : Matrix (Fin d) (Fin d) ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  U * Matrix.diagonal (fun k => ((Real.sqrt (hρ.isHermitian.eigenvalues k) : ℝ) : ℂ)) * star U

theorem matSqrt_isHermitian {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    (matSqrt hρ).IsHermitian := by
  unfold matSqrt
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set D := Matrix.diagonal (fun k => ((Real.sqrt (hρ.isHermitian.eigenvalues k) : ℝ) : ℂ))
  have hD : Dᴴ = D := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [D, Matrix.conjTranspose_apply]
    · simp [D, Matrix.conjTranspose_apply, hij, Ne.symm hij]
  rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    show (star U)ᴴ = U from Matrix.conjTranspose_conjTranspose U, hD, Matrix.mul_assoc]
  rfl

theorem matSqrt_mul_self {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : ρ.PosSemidef) :
    matSqrt hρ * matSqrt hρ = ρ := by
  unfold matSqrt
  set U : Matrix (Fin d) (Fin d) ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  set D := Matrix.diagonal (fun k => ((Real.sqrt (hρ.isHermitian.eigenvalues k) : ℝ) : ℂ))
  have hstarU : star U * U = 1 := Unitary.coe_star_mul_self hρ.isHermitian.eigenvectorUnitary
  have hD2 : D * D = Matrix.diagonal (fun k => ((hρ.isHermitian.eigenvalues k : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_mul_diagonal]
    congr 1; ext k
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hρ.eigenvalues_nonneg k)]
  have hspec : ρ = U * Matrix.diagonal (fun k => ((hρ.isHermitian.eigenvalues k : ℝ) : ℂ)) * star U := by
    simpa [Unitary.conjStarAlgAut_apply, U, Function.comp_def] using hρ.isHermitian.spectral_theorem
  calc (U * D * star U) * (U * D * star U)
      = U * D * (star U * U) * D * star U := by simp only [Matrix.mul_assoc]
    _ = U * (D * D) * star U := by rw [hstarU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    _ = ρ := by rw [hD2, ← hspec]

/-- **Hilbert–Schmidt Purification Lift (Sec. 2 of Hou & He 2016)**:
`Tr((√ρ)† (M √ρ)) = Tr(ρ M)` and `Tr((√ρ)† √ρ) = 1`. -/
theorem hs_lift_exp {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    (M : Matrix (Fin d) (Fin d) ℂ) :
    ((matSqrt hρ.1)ᴴ * (M * matSqrt hρ.1)).trace = mixedExpC ρ M := by
  rw [(matSqrt_isHermitian hρ.1).eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (matSqrt hρ.1 * M),
    ← Matrix.mul_assoc, matSqrt_mul_self hρ.1]
  rfl

theorem hs_lift_unit {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    ((matSqrt hρ.1)ᴴ * matSqrt hρ.1).trace = 1 := by
  rw [(matSqrt_isHermitian hρ.1).eq, matSqrt_mul_self hρ.1, hρ.2]

/-- Hilbert–Schmidt inner product `Tr(Xᴴ Y)` Cauchy–Schwarz: `‖Tr(Xᴴ Y)‖² ≤ Re Tr(Xᴴ X) · Re Tr(Yᴴ Y)`. -/
private lemma hs_cauchy_schwarz {d : ℕ} (X Y : Matrix (Fin d) (Fin d) ℂ) :
    ‖(Xᴴ * Y).trace‖ ^ 2 ≤ (Xᴴ * X).trace.re * (Yᴴ * Y).trace.re := by
  let x : Fin d × Fin d → ℂ := fun p => X p.1 p.2
  let y : Fin d × Fin d → ℂ := fun p => Y p.1 p.2
  have hXY : (Xᴴ * Y).trace = ∑ p : Fin d × Fin d, star (x p) * y p := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fintype.sum_prod_type, x, y]
    exact Finset.sum_comm
  have hXX : (Xᴴ * X).trace.re = ∑ p : Fin d × Fin d, ‖x p‖ ^ 2 := by
    have h1 : (Xᴴ * X).trace = ∑ p : Fin d × Fin d, ((‖x p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, x]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => complex_star_mul_self _
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  have hYY : (Yᴴ * Y).trace.re = ∑ p : Fin d × Fin d, ‖y p‖ ^ 2 := by
    have h1 : (Yᴴ * Y).trace = ∑ p : Fin d × Fin d, ((‖y p‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, y]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => complex_star_mul_self _
    rw [h1, ← Complex.ofReal_sum, Complex.ofReal_re]
  rw [hXY, hXX, hYY]
  have htri : ‖∑ p : Fin d × Fin d, star (x p) * y p‖ ≤ ∑ p : Fin d × Fin d, ‖x p‖ * ‖y p‖ := by
    calc ‖∑ p, star (x p) * y p‖
        ≤ ∑ p, ‖star (x p) * y p‖ := norm_sum_le _ _
      _ = ∑ p, ‖x p‖ * ‖y p‖ := Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
  exact (pow_le_pow_left₀ (norm_nonneg _) htri 2).trans
    (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun p => ‖x p‖) (fun p => ‖y p‖))

theorem mixedExpC_hermitian_conj {d : ℕ} {ρ A : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hA : A.IsHermitian) :
    star (mixedExpC ρ A) = mixedExpC ρ A := by
  unfold mixedExpC
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hρ.1.isHermitian.eq,
    Matrix.trace_mul_comm]

theorem mixedExpC_hermitian_mul_conj {d : ℕ} {ρ A B : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    star (mixedExpC ρ (A * B)) = mixedExpC ρ (B * A) := by
  unfold mixedExpC
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
    hB.eq, hA.eq, hρ.1.isHermitian.eq, ← Matrix.mul_assoc, Matrix.trace_mul_comm (B * A)]
  simp only [Matrix.mul_assoc]

theorem mixedVar_nonneg {d : ℕ} {ρ A : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hA : A.IsHermitian) :
    0 ≤ mixedVar ρ A := by
  let S := matSqrt hρ.1
  let X := (A - mixedExpC ρ A • (1 : Matrix (Fin d) (Fin d) ℂ)) * S
  have hXX : (Xᴴ * X).trace = mixedCov ρ A A := by
    have hAh : (A - mixedExpC ρ A • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ =
        A - mixedExpC ρ A • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.eq, Matrix.conjTranspose_one,
        mixedExpC_hermitian_conj hρ hA]
    have hmul : Xᴴ * X = Sᴴ * ((A - mixedExpC ρ A • 1) * (A - mixedExpC ρ A • 1) * S) := by
      simp only [X, Matrix.conjTranspose_mul, hAh, Matrix.mul_assoc]
    rw [hmul, hs_lift_exp hρ]
    simp only [mixedCov, mixedExpC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hρ.2, smul_eq_mul, mul_one]
    ring
  have hre : 0 ≤ (Xᴴ * X).trace.re := by
    have h2 : (Xᴴ * X).trace = ∑ i : Fin d, ∑ j : Fin d, ((‖X i j‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => complex_star_mul_self _
    have h1 : (Xᴴ * X).trace.re = ∑ i : Fin d, ∑ j : Fin d, ‖X i j‖ ^ 2 := by
      rw [h2, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => Complex.ofReal_re _
    rw [h1]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  rw [mixedVar, ← hXX]
  exact hre

theorem mixedStdDev_sq {d : ℕ} {ρ A : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hA : A.IsHermitian) :
    mixedStdDev ρ A ^ 2 = mixedVar ρ A :=
  Real.sq_sqrt (mixedVar_nonneg hρ hA)

/-- **Theorem 3.1 (Eq. 3.1 of Hou & He 2016)**:
For any density matrix `ρ` and Hermitian observables `A, B`,
`ΔA ΔB ≥ |⟨AB⟩ - ⟨A⟩⟨B⟩|`. -/
theorem theorem3_1_schrodinger_eq3_1 {d : ℕ} {ρ A B : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖mixedCov ρ A B‖ ≤ mixedStdDev ρ A * mixedStdDev ρ B := by
  let S := matSqrt hρ.1
  let X := (A - mixedExpC ρ A • (1 : Matrix (Fin d) (Fin d) ℂ)) * S
  let Y := (B - mixedExpC ρ B • (1 : Matrix (Fin d) (Fin d) ℂ)) * S
  have hXY : (Xᴴ * Y).trace = mixedCov ρ A B := by
    have hAh : (A - mixedExpC ρ A • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ =
        A - mixedExpC ρ A • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.eq, Matrix.conjTranspose_one,
        mixedExpC_hermitian_conj hρ hA]
    have hmul : Xᴴ * Y = Sᴴ * ((A - mixedExpC ρ A • 1) * (B - mixedExpC ρ B • 1) * S) := by
      simp only [X, Y, Matrix.conjTranspose_mul, hAh, Matrix.mul_assoc]
    rw [hmul, hs_lift_exp hρ]
    simp only [mixedCov, mixedExpC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hρ.2, smul_eq_mul, mul_one]
    ring
  have hXX : (Xᴴ * X).trace = mixedCov ρ A A := by
    have hAh : (A - mixedExpC ρ A • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ =
        A - mixedExpC ρ A • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.eq, Matrix.conjTranspose_one,
        mixedExpC_hermitian_conj hρ hA]
    have hmul : Xᴴ * X = Sᴴ * ((A - mixedExpC ρ A • 1) * (A - mixedExpC ρ A • 1) * S) := by
      simp only [X, Matrix.conjTranspose_mul, hAh, Matrix.mul_assoc]
    rw [hmul, hs_lift_exp hρ]
    simp only [mixedCov, mixedExpC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hρ.2, smul_eq_mul, mul_one]
    ring
  have hYY : (Yᴴ * Y).trace = mixedCov ρ B B := by
    have hBh : (B - mixedExpC ρ B • (1 : Matrix (Fin d) (Fin d) ℂ))ᴴ =
        B - mixedExpC ρ B • (1 : Matrix (Fin d) (Fin d) ℂ) := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hB.eq, Matrix.conjTranspose_one,
        mixedExpC_hermitian_conj hρ hB]
    have hmul : Yᴴ * Y = Sᴴ * ((B - mixedExpC ρ B • 1) * (B - mixedExpC ρ B • 1) * S) := by
      simp only [Y, Matrix.conjTranspose_mul, hBh, Matrix.mul_assoc]
    rw [hmul, hs_lift_exp hρ]
    simp only [mixedCov, mixedExpC, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul,
      Matrix.smul_mul, Matrix.one_mul, Matrix.trace_sub, Matrix.trace_smul,
      hρ.2, smul_eq_mul, mul_one]
    ring
  have hcs := hs_cauchy_schwarz X Y
  rw [hXY, hXX, hYY] at hcs
  have hsq : ‖mixedCov ρ A B‖ ^ 2 ≤ (mixedStdDev ρ A * mixedStdDev ρ B) ^ 2 := by
    rw [mul_pow, mixedStdDev_sq hρ hA, mixedStdDev_sq hρ hB]
    exact hcs
  have hnn : 0 ≤ mixedStdDev ρ A * mixedStdDev ρ B :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  nlinarith [norm_nonneg (mixedCov ρ A B), hsq]

/-- **Equivalence with Schrödinger's Uncertainty Principle (Eq. 3.2 of Hou & He 2016)**:
`|⟨AB⟩ - ⟨A⟩⟨B⟩| = √((1/4)|⟨[A,B]⟩|² + |(1/2)⟨{A,B}⟩ - ⟨A⟩⟨B⟩|²) ≥ (1/2)|⟨[A,B]⟩|`. -/
theorem theorem3_1_equiv_schrodinger_eq3_2 {d : ℕ} {ρ A B : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hA : A.IsHermitian) (hB : B.IsHermitian) :
    ‖mixedCov ρ A B‖ =
      Real.sqrt ((1 / 4 : ℝ) * ‖mixedExpC ρ (comm A B)‖ ^ 2 +
        ‖((1 / 2 : ℝ) : ℂ) * mixedExpC ρ (anticomm A B) - mixedExpC ρ A * mixedExpC ρ B‖ ^ 2) ∧
    (1 / 2 : ℝ) * ‖mixedExpC ρ (comm A B)‖ ≤ ‖mixedCov ρ A B‖ := by
  have hAB : mixedExpC ρ (B * A) = star (mixedExpC ρ (A * B)) :=
    (mixedExpC_hermitian_mul_conj hρ hA hB).symm
  have hA_im : (mixedExpC ρ A).im = 0 := by
    have := congrArg Complex.im (mixedExpC_hermitian_conj hρ hA)
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  have hB_im : (mixedExpC ρ B).im = 0 := by
    have := congrArg Complex.im (mixedExpC_hermitian_conj hρ hB)
    simp only [Complex.star_def, Complex.conj_im] at this; linarith
  have hcomm : mixedExpC ρ (comm A B) =
      ((2 * (mixedExpC ρ (A * B)).im : ℝ) : ℂ) * Complex.I := by
    have h1 : mixedExpC ρ (comm A B) = mixedExpC ρ (A * B) - mixedExpC ρ (B * A) := by
      simp [comm, mixedExpC, Matrix.mul_sub, Matrix.trace_sub]
    rw [h1, hAB]
    apply Complex.ext
    · simp
    · simp; ring
  have hanti : ((1 / 2 : ℝ) : ℂ) * mixedExpC ρ (anticomm A B) - mixedExpC ρ A * mixedExpC ρ B =
      (((mixedExpC ρ (A * B)).re - (mixedExpC ρ A).re * (mixedExpC ρ B).re : ℝ) : ℂ) := by
    have h1 : mixedExpC ρ (anticomm A B) = mixedExpC ρ (A * B) + mixedExpC ρ (B * A) := by
      simp [anticomm, mixedExpC, Matrix.mul_add, Matrix.trace_add]
    rw [h1, hAB]
    apply Complex.ext
    · simp [hA_im, hB_im]; ring
    · simp [hA_im, hB_im]
  have hcov_sq : ‖mixedCov ρ A B‖ ^ 2 =
      ((mixedExpC ρ (A * B)).re - (mixedExpC ρ A).re * (mixedExpC ρ B).re) ^ 2 +
      ((mixedExpC ρ (A * B)).im) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [mixedCov, hA_im, hB_im]; ring
  have hrhs_sq : (1 / 4 : ℝ) * ‖mixedExpC ρ (comm A B)‖ ^ 2 +
      ‖((1 / 2 : ℝ) : ℂ) * mixedExpC ρ (anticomm A B) - mixedExpC ρ A * mixedExpC ρ B‖ ^ 2 =
      ‖mixedCov ρ A B‖ ^ 2 := by
    rw [hcomm, hanti, norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs, hcov_sq]
    ring
  constructor
  · rw [hrhs_sq, Real.sqrt_sq (norm_nonneg _)]
  · have hge : ((1 / 2 : ℝ) * ‖mixedExpC ρ (comm A B)‖) ^ 2 ≤ ‖mixedCov ρ A B‖ ^ 2 := by
      rw [← hrhs_sq]
      nlinarith [sq_nonneg ‖((1 / 2 : ℝ) : ℂ) * mixedExpC ρ (anticomm A B) -
        mixedExpC ρ A * mixedExpC ρ B‖]
    nlinarith [norm_nonneg (mixedCov ρ A B), norm_nonneg (mixedExpC ρ (comm A B))]

/-! ### Section 4: Theorem 2.2 (Universal Multi-Observable URs, Eqs. 2.4–2.5, 3.3–3.4) -/

private lemma prod_range_pairs (n : ℕ) (f : ℕ → ℝ) :
    ∏ j ∈ Finset.range n, (f (2 * j) * f (2 * j + 1)) = ∏ i ∈ Finset.range (2 * n), f i := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.prod_range_succ, ih, show 2 * (k + 1) = 2 * k + 1 + 1 by omega,
      Finset.prod_range_succ, Finset.prod_range_succ, mul_assoc]

private lemma prod_range_even_split {n : ℕ} (hn : 1 ≤ n) (f : ℕ → ℝ) :
    (∏ j ∈ Finset.range (n - 1), (f (2 * j + 1) * f (2 * j + 2))) * (f 0 * f (2 * n - 1)) =
      ∏ i ∈ Finset.range (2 * n), f i := by
  have h1 : ∏ j ∈ Finset.range (n - 1), (f (2 * j + 1) * f (2 * j + 2)) =
      ∏ i ∈ Finset.range (2 * (n - 1)), f (i + 1) := by
    simpa [Nat.add_assoc] using prod_range_pairs (n - 1) (fun t => f (t + 1))
  have h2 : ∏ i ∈ Finset.range (2 * n), f i =
      f 0 * (∏ i ∈ Finset.range (2 * (n - 1)), f (i + 1)) * f (2 * n - 1) := by
    have hsplit : 2 * n = (2 * n - 1) + 1 := by omega
    conv_lhs => rw [hsplit]
    rw [Finset.prod_range_succ]
    have hsplit2 : 2 * n - 1 = 2 * (n - 1) + 1 := by omega
    rw [hsplit2, Finset.prod_range_succ']
    ring
  rw [h1, h2]
  ring

private lemma prod_range_odd_split_left (n : ℕ) (f : ℕ → ℝ) :
    (∏ j ∈ Finset.range n, (f (2 * j) * f (2 * j + 1))) * f (2 * n) =
      ∏ i ∈ Finset.range (2 * n + 1), f i := by
  rw [prod_range_pairs, Finset.prod_range_succ]

private lemma prod_range_odd_split_right (n : ℕ) (f : ℕ → ℝ) :
    f 0 * (∏ j ∈ Finset.range n, (f (2 * j + 1) * f (2 * j + 2))) =
      ∏ i ∈ Finset.range (2 * n + 1), f i := by
  have h1 : ∏ j ∈ Finset.range n, (f (2 * j + 1) * f (2 * j + 2)) =
      ∏ i ∈ Finset.range (2 * n), f (i + 1) := by
    simpa [Nat.add_assoc] using prod_range_pairs n (fun t => f (t + 1))
  rw [h1, Finset.prod_range_succ', mul_comm]

/-- **Theorem 2.2 (1) — Even `k = 2n` Universal Uncertainty Relation (Eq. 2.4 of Hou & He 2016)**:
For `n ≥ 1`, any density matrix `ρ`, and `2n` Hermitian observables `A_0, …, A_{2n-1}`:
`∏_{j=0}^{2n-1} ΔA_j ≥ (1/2) (∏_{j=0}^{n-2} |⟨A_{2j+1} A_{2j+2}⟩ - ⟨A_{2j+1}⟩⟨A_{2j+2}⟩|)
  · (|⟨A_0 A_{2n-1}⟩ - ⟨A_0⟩⟨A_{2n-1}⟩| + ΔA_0 ΔA_{2n-1})`. -/
theorem theorem2_2_even_eq2_4 {d n : ℕ} (hn : 1 ≤ n)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    {A : Fin (2 * n) → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ j, (A j).IsHermitian) :
    (1 / 2 : ℝ) *
      (∏ j : Fin (n - 1),
        ‖mixedCov ρ (A ⟨2 * j.val + 1, by omega⟩) (A ⟨2 * j.val + 2, by omega⟩)‖) *
      (‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n - 1, by omega⟩)‖ +
        mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩)) ≤
      ∏ j : Fin (2 * n), mixedStdDev ρ (A j) := by
  have hmid : ∏ j : Fin (n - 1),
      ‖mixedCov ρ (A ⟨2 * j.val + 1, by omega⟩) (A ⟨2 * j.val + 2, by omega⟩)‖ ≤
      ∏ j : Fin (n - 1),
        (mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩) *
          mixedStdDev ρ (A ⟨2 * j.val + 2, by omega⟩)) :=
    Finset.prod_le_prod₀ (fun j _ => norm_nonneg _)
      (fun j _ => theorem3_1_schrodinger_eq3_1 hρ (hA _) (hA _))
  have hend : (1 / 2 : ℝ) *
      (‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n - 1, by omega⟩)‖ +
        mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩)) ≤
      mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩) := by
    have h0 := theorem3_1_schrodinger_eq3_1 hρ (hA ⟨0, by omega⟩) (hA ⟨2 * n - 1, by omega⟩)
    linarith
  let f : ℕ → ℝ := fun i => if h : i < 2 * n then mixedStdDev ρ (A ⟨i, h⟩) else 1
  have hprod_eq :
      (∏ j : Fin (n - 1),
        (mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩) *
          mixedStdDev ρ (A ⟨2 * j.val + 2, by omega⟩))) *
      (mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩)) =
      ∏ j : Fin (2 * n), mixedStdDev ρ (A j) := by
    have hlhs : ∏ j : Fin (n - 1),
        (mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩) *
          mixedStdDev ρ (A ⟨2 * j.val + 2, by omega⟩)) =
        ∏ j ∈ Finset.range (n - 1), (f (2 * j + 1) * f (2 * j + 2)) := by
      rw [← Fin.prod_univ_eq_prod_range (fun j => f (2 * j + 1) * f (2 * j + 2)) (n - 1)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [f, dite_eq_left (show 2 * j.val + 1 < 2 * n by omega),
        dite_eq_left (show 2 * j.val + 2 < 2 * n by omega)]
    have hrhs : ∏ j : Fin (2 * n), mixedStdDev ρ (A j) = ∏ i ∈ Finset.range (2 * n), f i := by
      rw [← Fin.prod_univ_eq_prod_range f (2 * n)]
      refine Finset.prod_congr rfl fun j _ => ?_
      simp only [f, dite_eq_left j.isLt, Fin.eta]
    have h0 : mixedStdDev ρ (A ⟨0, by omega⟩) = f 0 := by
      simp only [f, dite_eq_left (show 0 < 2 * n by omega)]
    have hlast : mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩) = f (2 * n - 1) := by
      simp only [f, dite_eq_left (show 2 * n - 1 < 2 * n by omega)]
    rw [hlhs, hrhs, h0, hlast]
    exact prod_range_even_split hn f
  have hend_nn : 0 ≤ (1 / 2 : ℝ) * (‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n - 1, by omega⟩)‖ +
      mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩)) := by
    have hsd1 : 0 ≤ mixedStdDev ρ (A ⟨0, by omega⟩) := Real.sqrt_nonneg _
    have hsd2 : 0 ≤ mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩) := Real.sqrt_nonneg _
    have hnc : 0 ≤ ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n - 1, by omega⟩)‖ := norm_nonneg _
    nlinarith
  calc (1 / 2 : ℝ) *
        (∏ j : Fin (n - 1),
          ‖mixedCov ρ (A ⟨2 * j.val + 1, by omega⟩) (A ⟨2 * j.val + 2, by omega⟩)‖) *
        (‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n - 1, by omega⟩)‖ +
          mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩))
      = (∏ j : Fin (n - 1),
          ‖mixedCov ρ (A ⟨2 * j.val + 1, by omega⟩) (A ⟨2 * j.val + 2, by omega⟩)‖) *
        ((1 / 2 : ℝ) * (‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n - 1, by omega⟩)‖ +
          mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩))) := by ring
    _ ≤ (∏ j : Fin (n - 1),
          (mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩) *
            mixedStdDev ρ (A ⟨2 * j.val + 2, by omega⟩))) *
        (mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩)) :=
        mul_le_mul hmid hend hend_nn (Finset.prod_nonneg fun _ _ =>
          mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    _ = ∏ j : Fin (2 * n), mixedStdDev ρ (A j) := hprod_eq

/-- **Theorem 2.2 (2) — Odd `k = 2n + 1` Universal Uncertainty Relation (Eq. 2.5 of Hou & He 2016)**:
For any `n`, density matrix `ρ`, and `2n + 1` Hermitian observables `A_0, …, A_{2n}`:
`∏_{j=0}^{2n} ΔA_j ≥ (1/2) √(2 π₁ π₂ |Cov(A_0, A_{2n})| + ΔA_0² π₂² + ΔA_{2n}² π₁²)`,
where `π₁ = ∏_{j=0}^{n-1} |Cov(A_{2j}, A_{2j+1})|` and
`π₂ = ∏_{j=0}^{n-1} |Cov(A_{2j+1}, A_{2j+2})|`. -/
theorem theorem2_2_odd_eq2_5 {d n : ℕ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    {A : Fin (2 * n + 1) → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ j, (A j).IsHermitian) :
    let π₁ := ∏ j : Fin n, ‖mixedCov ρ (A ⟨2 * j.val, by omega⟩) (A ⟨2 * j.val + 1, by omega⟩)‖
    let π₂ := ∏ j : Fin n, ‖mixedCov ρ (A ⟨2 * j.val + 1, by omega⟩) (A ⟨2 * j.val + 2, by omega⟩)‖
    (1 / 2 : ℝ) * Real.sqrt (
      2 * π₁ * π₂ * ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n, by omega⟩)‖ +
      mixedVar ρ (A ⟨0, by omega⟩) * π₂ ^ 2 +
      mixedVar ρ (A ⟨2 * n, by omega⟩) * π₁ ^ 2) ≤
      ∏ j : Fin (2 * n + 1), mixedStdDev ρ (A j) := by
  intro π₁ π₂
  let P := ∏ j : Fin (2 * n + 1), mixedStdDev ρ (A j)
  have hP_nn : 0 ≤ P := Finset.prod_nonneg fun _ _ => Real.sqrt_nonneg _
  have hπ₁_nn : 0 ≤ π₁ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hπ₂_nn : 0 ≤ π₂ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  let f : ℕ → ℝ := fun i => if h : i < 2 * n + 1 then mixedStdDev ρ (A ⟨i, h⟩) else 1
  have hP_range : P = ∏ i ∈ Finset.range (2 * n + 1), f i := by
    rw [← Fin.prod_univ_eq_prod_range f (2 * n + 1)]
    refine Finset.prod_congr rfl fun j _ => by simp only [f, dite_eq_left j.isLt, Fin.eta]
  have hπ₁_le : π₁ * mixedStdDev ρ (A ⟨2 * n, by omega⟩) ≤ P := by
    have h1 : π₁ ≤ ∏ j : Fin n,
        (mixedStdDev ρ (A ⟨2 * j.val, by omega⟩) *
          mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => theorem3_1_schrodinger_eq3_1 hρ (hA _) (hA _))
    have h2 : (∏ j : Fin n,
        (mixedStdDev ρ (A ⟨2 * j.val, by omega⟩) *
          mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩))) *
        mixedStdDev ρ (A ⟨2 * n, by omega⟩) = P := by
      have ha : ∏ j : Fin n,
          (mixedStdDev ρ (A ⟨2 * j.val, by omega⟩) *
            mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩)) =
          ∏ j ∈ Finset.range n, (f (2 * j) * f (2 * j + 1)) := by
        rw [← Fin.prod_univ_eq_prod_range (fun j => f (2 * j) * f (2 * j + 1)) n]
        refine Finset.prod_congr rfl fun j _ => by
          simp only [f, dite_eq_left (show 2 * j.val < 2 * n + 1 by omega),
            dite_eq_left (show 2 * j.val + 1 < 2 * n + 1 by omega)]
      have hb : mixedStdDev ρ (A ⟨2 * n, by omega⟩) = f (2 * n) := by
        simp only [f, dite_eq_left (show 2 * n < 2 * n + 1 by omega)]
      rw [ha, hb, hP_range]
      exact prod_range_odd_split_left n f
    calc π₁ * mixedStdDev ρ (A ⟨2 * n, by omega⟩)
        ≤ (∏ j : Fin n,
            (mixedStdDev ρ (A ⟨2 * j.val, by omega⟩) *
              mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩))) *
          mixedStdDev ρ (A ⟨2 * n, by omega⟩) :=
          mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
      _ = P := h2
  have hπ₂_le : mixedStdDev ρ (A ⟨0, by omega⟩) * π₂ ≤ P := by
    have h1 : π₂ ≤ ∏ j : Fin n,
        (mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩) *
          mixedStdDev ρ (A ⟨2 * j.val + 2, by omega⟩)) :=
      Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _)
        (fun j _ => theorem3_1_schrodinger_eq3_1 hρ (hA _) (hA _))
    have h2 : mixedStdDev ρ (A ⟨0, by omega⟩) *
        (∏ j : Fin n,
          (mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩) *
            mixedStdDev ρ (A ⟨2 * j.val + 2, by omega⟩))) = P := by
      have ha : ∏ j : Fin n,
          (mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩) *
            mixedStdDev ρ (A ⟨2 * j.val + 2, by omega⟩)) =
          ∏ j ∈ Finset.range n, (f (2 * j + 1) * f (2 * j + 2)) := by
        rw [← Fin.prod_univ_eq_prod_range (fun j => f (2 * j + 1) * f (2 * j + 2)) n]
        refine Finset.prod_congr rfl fun j _ => by
          simp only [f, dite_eq_left (show 2 * j.val + 1 < 2 * n + 1 by omega),
            dite_eq_left (show 2 * j.val + 2 < 2 * n + 1 by omega)]
      have hb : mixedStdDev ρ (A ⟨0, by omega⟩) = f 0 := by
        simp only [f, dite_eq_left (show 0 < 2 * n + 1 by omega)]
      rw [ha, hb, hP_range]
      exact prod_range_odd_split_right n f
    calc mixedStdDev ρ (A ⟨0, by omega⟩) * π₂
        ≤ mixedStdDev ρ (A ⟨0, by omega⟩) *
          (∏ j : Fin n,
            (mixedStdDev ρ (A ⟨2 * j.val + 1, by omega⟩) *
              mixedStdDev ρ (A ⟨2 * j.val + 2, by omega⟩))) :=
          mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg _)
      _ = P := h2
  have hcov0 : ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n, by omega⟩)‖ ≤
      mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n, by omega⟩) :=
    theorem3_1_schrodinger_eq3_1 hρ (hA _) (hA _)
  have hvar0 : mixedVar ρ (A ⟨0, by omega⟩) = mixedStdDev ρ (A ⟨0, by omega⟩) ^ 2 :=
    (mixedStdDev_sq hρ (hA _)).symm
  have hvarN : mixedVar ρ (A ⟨2 * n, by omega⟩) = mixedStdDev ρ (A ⟨2 * n, by omega⟩) ^ 2 :=
    (mixedStdDev_sq hρ (hA _)).symm
  have hrad_le :
      2 * π₁ * π₂ * ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n, by omega⟩)‖ +
      mixedVar ρ (A ⟨0, by omega⟩) * π₂ ^ 2 +
      mixedVar ρ (A ⟨2 * n, by omega⟩) * π₁ ^ 2 ≤ (2 * P) ^ 2 := by
    rw [hvar0, hvarN]
    have hcross : 2 * π₁ * π₂ * ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n, by omega⟩)‖ ≤
        2 * (mixedStdDev ρ (A ⟨0, by omega⟩) * π₂) *
          (π₁ * mixedStdDev ρ (A ⟨2 * n, by omega⟩)) := by
      have hnn : 0 ≤ 2 * π₁ * π₂ := by positivity
      calc 2 * π₁ * π₂ * ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n, by omega⟩)‖
          ≤ 2 * π₁ * π₂ * (mixedStdDev ρ (A ⟨0, by omega⟩) *
              mixedStdDev ρ (A ⟨2 * n, by omega⟩)) :=
            mul_le_mul_of_nonneg_left hcov0 hnn
        _ = 2 * (mixedStdDev ρ (A ⟨0, by omega⟩) * π₂) *
              (π₁ * mixedStdDev ρ (A ⟨2 * n, by omega⟩)) := by ring
    have hsq1 : (mixedStdDev ρ (A ⟨0, by omega⟩) * π₂ +
        π₁ * mixedStdDev ρ (A ⟨2 * n, by omega⟩)) ^ 2 ≤ (2 * P) ^ 2 := by
      have ha : 0 ≤ mixedStdDev ρ (A ⟨0, by omega⟩) * π₂ :=
        mul_nonneg (Real.sqrt_nonneg _) hπ₂_nn
      have hb : 0 ≤ π₁ * mixedStdDev ρ (A ⟨2 * n, by omega⟩) :=
        mul_nonneg hπ₁_nn (Real.sqrt_nonneg _)
      nlinarith
    nlinarith
  have hsqrt : Real.sqrt (
      2 * π₁ * π₂ * ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n, by omega⟩)‖ +
      mixedVar ρ (A ⟨0, by omega⟩) * π₂ ^ 2 +
      mixedVar ρ (A ⟨2 * n, by omega⟩) * π₁ ^ 2) ≤ 2 * P := by
    calc Real.sqrt _ ≤ Real.sqrt ((2 * P) ^ 2) := Real.sqrt_le_sqrt hrad_le
      _ = 2 * P := Real.sqrt_sq (by linarith)
  linarith

/-- **Comparison with Iterated Schrödinger Bound for Even `k = 2n` (Eq. 3.3)**:
The RHS of Theorem 2.2 (1) dominates the iterated Schrödinger product bound. -/
theorem theorem2_2_even_dominates_eq3_3 {d n : ℕ} (hn : 1 ≤ n)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    {A : Fin (2 * n) → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ j, (A j).IsHermitian) :
    (∏ j : Fin (n - 1),
        ‖mixedCov ρ (A ⟨2 * j.val + 1, by omega⟩) (A ⟨2 * j.val + 2, by omega⟩)‖) *
      ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n - 1, by omega⟩)‖ ≤
    (1 / 2 : ℝ) *
      (∏ j : Fin (n - 1),
        ‖mixedCov ρ (A ⟨2 * j.val + 1, by omega⟩) (A ⟨2 * j.val + 2, by omega⟩)‖) *
      (‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n - 1, by omega⟩)‖ +
        mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n - 1, by omega⟩)) := by
  have h0 := theorem3_1_schrodinger_eq3_1 hρ (hA ⟨0, by omega⟩) (hA ⟨2 * n - 1, by omega⟩)
  have hprod_nn : 0 ≤ ∏ j : Fin (n - 1),
      ‖mixedCov ρ (A ⟨2 * j.val + 1, by omega⟩) (A ⟨2 * j.val + 2, by omega⟩)‖ :=
    Finset.prod_nonneg fun _ _ => norm_nonneg _
  nlinarith

/-- **Comparison with Iterated Schrödinger Bound for Odd `k = 2n + 1` (Eq. 3.4)**:
The square of the RHS of Theorem 2.2 (2) dominates `π₁ π₂ |Cov(A_0, A_{2n})|`. -/
theorem theorem2_2_odd_dominates_eq3_4 {d n : ℕ}
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    {A : Fin (2 * n + 1) → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ j, (A j).IsHermitian) :
    let π₁ := ∏ j : Fin n, ‖mixedCov ρ (A ⟨2 * j.val, by omega⟩) (A ⟨2 * j.val + 1, by omega⟩)‖
    let π₂ := ∏ j : Fin n, ‖mixedCov ρ (A ⟨2 * j.val + 1, by omega⟩) (A ⟨2 * j.val + 2, by omega⟩)‖
    π₁ * π₂ * ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n, by omega⟩)‖ ≤
    (1 / 4 : ℝ) * (
      2 * π₁ * π₂ * ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n, by omega⟩)‖ +
      mixedVar ρ (A ⟨0, by omega⟩) * π₂ ^ 2 +
      mixedVar ρ (A ⟨2 * n, by omega⟩) * π₁ ^ 2) := by
  intro π₁ π₂
  have hπ₁_nn : 0 ≤ π₁ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hπ₂_nn : 0 ≤ π₂ := Finset.prod_nonneg fun _ _ => norm_nonneg _
  have h0 := theorem3_1_schrodinger_eq3_1 hρ (hA ⟨0, by omega⟩) (hA ⟨2 * n, by omega⟩)
  have hvar0 : mixedVar ρ (A ⟨0, by omega⟩) = mixedStdDev ρ (A ⟨0, by omega⟩) ^ 2 :=
    (mixedStdDev_sq hρ (hA _)).symm
  have hvarN : mixedVar ρ (A ⟨2 * n, by omega⟩) = mixedStdDev ρ (A ⟨2 * n, by omega⟩) ^ 2 :=
    (mixedStdDev_sq hρ (hA _)).symm
  rw [hvar0, hvarN]
  have hamgm : 2 * (mixedStdDev ρ (A ⟨0, by omega⟩) * π₂) *
      (mixedStdDev ρ (A ⟨2 * n, by omega⟩) * π₁) ≤
      (mixedStdDev ρ (A ⟨0, by omega⟩) * π₂) ^ 2 +
      (mixedStdDev ρ (A ⟨2 * n, by omega⟩) * π₁) ^ 2 := by
    nlinarith [sq_nonneg (mixedStdDev ρ (A ⟨0, by omega⟩) * π₂ -
      mixedStdDev ρ (A ⟨2 * n, by omega⟩) * π₁)]
  have hcov : π₁ * π₂ * ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n, by omega⟩)‖ ≤
      (mixedStdDev ρ (A ⟨0, by omega⟩) * π₂) * (mixedStdDev ρ (A ⟨2 * n, by omega⟩) * π₁) := by
    calc π₁ * π₂ * ‖mixedCov ρ (A ⟨0, by omega⟩) (A ⟨2 * n, by omega⟩)‖
        ≤ π₁ * π₂ * (mixedStdDev ρ (A ⟨0, by omega⟩) * mixedStdDev ρ (A ⟨2 * n, by omega⟩)) :=
          mul_le_mul_of_nonneg_left h0 (mul_nonneg hπ₁_nn hπ₂_nn)
      _ = (mixedStdDev ρ (A ⟨0, by omega⟩) * π₂) * (mixedStdDev ρ (A ⟨2 * n, by omega⟩) * π₁) := by
          ring
  nlinarith

/-! ### Section 5: Theorems 4.1, 4.3 & Example 4.2 (Pauli Matrices) -/

/-- **Theorem 4.1 (Eq. 4.1 of Hou & He 2016)**:
For any three Hermitian observables `A, B, C` and density matrix `ρ`,
`ΔA² ΔB² ΔC² ≥ (1/4)(ΔC² |Cov(A,B)|² + ΔA² |Cov(B,C)|²) + (1/2) |Cov(A,B) Cov(B,C) Cov(A,C)|`. -/
theorem theorem4_1_three_obs_eq4_1 {d : ℕ} {ρ A B C : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    (1 / 4 : ℝ) * (mixedVar ρ C * ‖mixedCov ρ A B‖ ^ 2 + mixedVar ρ A * ‖mixedCov ρ B C‖ ^ 2) +
      (1 / 2 : ℝ) * ‖mixedCov ρ A B * mixedCov ρ B C * mixedCov ρ A C‖ ≤
      mixedVar ρ A * mixedVar ρ B * mixedVar ρ C := by
  have hAB := theorem3_1_schrodinger_eq3_1 hρ hA hB
  have hBC := theorem3_1_schrodinger_eq3_1 hρ hB hC
  have hAC := theorem3_1_schrodinger_eq3_1 hρ hA hC
  have hsA : 0 ≤ mixedStdDev ρ A := Real.sqrt_nonneg _
  have hsB : 0 ≤ mixedStdDev ρ B := Real.sqrt_nonneg _
  have hsC : 0 ≤ mixedStdDev ρ C := Real.sqrt_nonneg _
  have hvA : mixedVar ρ A = mixedStdDev ρ A ^ 2 := (mixedStdDev_sq hρ hA).symm
  have hvB : mixedVar ρ B = mixedStdDev ρ B ^ 2 := (mixedStdDev_sq hρ hB).symm
  have hvC : mixedVar ρ C = mixedStdDev ρ C ^ 2 := (mixedStdDev_sq hρ hC).symm
  rw [hvA, hvB, hvC, norm_mul, norm_mul]
  have h1 : mixedStdDev ρ C * ‖mixedCov ρ A B‖ ≤
      mixedStdDev ρ A * mixedStdDev ρ B * mixedStdDev ρ C := by nlinarith
  have h2 : mixedStdDev ρ A * ‖mixedCov ρ B C‖ ≤
      mixedStdDev ρ A * mixedStdDev ρ B * mixedStdDev ρ C := by nlinarith
  have h3 : ‖mixedCov ρ A B‖ * ‖mixedCov ρ B C‖ * ‖mixedCov ρ A C‖ ≤
      (mixedStdDev ρ C * ‖mixedCov ρ A B‖) * (mixedStdDev ρ A * ‖mixedCov ρ B C‖) := by
    have hnn : 0 ≤ ‖mixedCov ρ A B‖ * ‖mixedCov ρ B C‖ := by positivity
    calc ‖mixedCov ρ A B‖ * ‖mixedCov ρ B C‖ * ‖mixedCov ρ A C‖
        ≤ ‖mixedCov ρ A B‖ * ‖mixedCov ρ B C‖ * (mixedStdDev ρ A * mixedStdDev ρ C) :=
          mul_le_mul_of_nonneg_left hAC hnn
      _ = (mixedStdDev ρ C * ‖mixedCov ρ A B‖) * (mixedStdDev ρ A * ‖mixedCov ρ B C‖) := by ring
  have hsq : (mixedStdDev ρ C * ‖mixedCov ρ A B‖ + mixedStdDev ρ A * ‖mixedCov ρ B C‖) ^ 2 ≤
      (2 * (mixedStdDev ρ A * mixedStdDev ρ B * mixedStdDev ρ C)) ^ 2 := by
    have hnn1 : 0 ≤ mixedStdDev ρ C * ‖mixedCov ρ A B‖ := mul_nonneg hsC (norm_nonneg _)
    have hnn2 : 0 ≤ mixedStdDev ρ A * ‖mixedCov ρ B C‖ := mul_nonneg hsA (norm_nonneg _)
    nlinarith
  nlinarith

/-- **Theorem 4.1 (Eq. 4.2 of Hou & He 2016)**:
For any three Hermitian observables `A, B, C` and density matrix `ρ`,
`ΔA ΔB ΔC ≥ (1/2) (ΔA |Cov(B,C)| + ΔC |Cov(A,B)|)`. -/
theorem theorem4_1_three_obs_eq4_2 {d : ℕ} {ρ A B C : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hA : A.IsHermitian) (hB : B.IsHermitian) (hC : C.IsHermitian) :
    (1 / 2 : ℝ) * (mixedStdDev ρ A * ‖mixedCov ρ B C‖ + mixedStdDev ρ C * ‖mixedCov ρ A B‖) ≤
      mixedStdDev ρ A * mixedStdDev ρ B * mixedStdDev ρ C := by
  have hAB := theorem3_1_schrodinger_eq3_1 hρ hA hB
  have hBC := theorem3_1_schrodinger_eq3_1 hρ hB hC
  have hA_nn : 0 ≤ mixedStdDev ρ A := Real.sqrt_nonneg _
  have hC_nn : 0 ≤ mixedStdDev ρ C := Real.sqrt_nonneg _
  nlinarith

/-- **Theorem 4.3 (Eq. 4.7 of Hou & He 2016)**:
For any four Hermitian observables `A₁, A₂, A₃, A₄` and density matrix `ρ`,
`ΔA₁ ΔA₂ ΔA₃ ΔA₄ ≥ (1/2) |Cov(A₂, A₃)| (|Cov(A₁, A₄)| + ΔA₁ ΔA₄)`. -/
theorem theorem4_3_four_obs_eq4_7 {d : ℕ} {ρ A₁ A₂ A₃ A₄ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (h1 : A₁.IsHermitian) (h2 : A₂.IsHermitian)
    (h3 : A₃.IsHermitian) (h4 : A₄.IsHermitian) :
    (1 / 2 : ℝ) * ‖mixedCov ρ A₂ A₃‖ *
      (‖mixedCov ρ A₁ A₄‖ + mixedStdDev ρ A₁ * mixedStdDev ρ A₄) ≤
      mixedStdDev ρ A₁ * mixedStdDev ρ A₂ * mixedStdDev ρ A₃ * mixedStdDev ρ A₄ := by
  have h23 := theorem3_1_schrodinger_eq3_1 hρ h2 h3
  have h14 := theorem3_1_schrodinger_eq3_1 hρ h1 h4
  have hnn1 : 0 ≤ mixedStdDev ρ A₁ := Real.sqrt_nonneg _
  have hnn4 : 0 ≤ mixedStdDev ρ A₄ := Real.sqrt_nonneg _
  have hnn23 : 0 ≤ ‖mixedCov ρ A₂ A₃‖ := norm_nonneg _
  have hnn14 : 0 ≤ ‖mixedCov ρ A₁ A₄‖ := norm_nonneg _
  nlinarith

/-! ### Example 4.2: Pauli Matrices (Eqs. 1.6, 4.3–4.6) -/

/-- Pauli `X` matrix. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := !![0, 1; 1, 0]
/-- Pauli `Y` matrix. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
/-- Pauli `Z` matrix. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, -1]

theorem pauliX_isHermitian : pauliX.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.conjTranspose_apply]

theorem pauliY_isHermitian : pauliY.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.conjTranspose_apply]

theorem pauliZ_isHermitian : pauliZ.IsHermitian := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.conjTranspose_apply]

/-- Qubit Bloch state `ρ(r₁, r₂, r₃) = (1/2)(I + r₁ X + r₂ Y + r₃ Z)`. -/
noncomputable def blochDensity (r₁ r₂ r₃ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) •
    ((1 : Matrix (Fin 2) (Fin 2) ℂ) + (r₁ : ℂ) • pauliX + (r₂ : ℂ) • pauliY + (r₃ : ℂ) • pauliZ)

private lemma blochDensity_entries (r₁ r₂ r₃ : ℝ) :
    blochDensity r₁ r₂ r₃ 0 0 = (((1 + r₃) / 2 : ℝ) : ℂ) ∧
    blochDensity r₁ r₂ r₃ 0 1 = ((r₁ / 2 : ℝ) : ℂ) - ((r₂ / 2 : ℝ) : ℂ) * Complex.I ∧
    blochDensity r₁ r₂ r₃ 1 0 = ((r₁ / 2 : ℝ) : ℂ) + ((r₂ / 2 : ℝ) : ℂ) * Complex.I ∧
    blochDensity r₁ r₂ r₃ 1 1 = (((1 - r₃) / 2 : ℝ) : ℂ) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    (simp [blochDensity, pauliX, pauliY, pauliZ]; ring)

theorem blochDensity_isDensityMatrix {r₁ r₂ r₃ : ℝ} (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) :
    IsDensityMatrix (blochDensity r₁ r₂ r₃) := by
  obtain ⟨h00, h01, h10, h11⟩ := blochDensity_entries r₁ r₂ r₃
  refine ⟨?_, ?_⟩
  · rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext i j; fin_cases i <;> fin_cases j <;>
        (simp [Matrix.conjTranspose_apply, h00, h01, h10, h11]; try ring)
    · intro x
      have hquad : star x ⬝ᵥ (blochDensity r₁ r₂ r₃).mulVec x =
          star (x 0) * (blochDensity r₁ r₂ r₃ 0 0 * x 0 + blochDensity r₁ r₂ r₃ 0 1 * x 1) +
          star (x 1) * (blochDensity r₁ r₂ r₃ 1 0 * x 0 + blochDensity r₁ r₂ r₃ 1 1 * x 1) := by
        simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two]
      rw [hquad, h00, h01, h10, h11]
      set a := (x 0).re
      set b := (x 0).im
      set c := (x 1).re
      set e := (x 1).im
      have him : (star (x 0) * (↑((1 + r₃) / 2) * x 0 + (↑(r₁ / 2) - ↑(r₂ / 2) * Complex.I) * x 1) +
          star (x 1) * ((↑(r₁ / 2) + ↑(r₂ / 2) * Complex.I) * x 0 + ↑((1 - r₃) / 2) * x 1)).im = 0 := by
        simp; ring
      have hre_eq : (star (x 0) * (↑((1 + r₃) / 2) * x 0 + (↑(r₁ / 2) - ↑(r₂ / 2) * Complex.I) * x 1) +
          star (x 1) * ((↑(r₁ / 2) + ↑(r₂ / 2) * Complex.I) * x 0 + ↑((1 - r₃) / 2) * x 1)).re =
          (1 / 2 : ℝ) * ((a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) +
            (r₁ * (2 * (a * c + b * e)) + r₂ * (2 * (a * e - b * c)) +
              r₃ * ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2)))) := by
        simp [a, b, c, e]; ring
      have hge : 0 ≤ (star (x 0) * (↑((1 + r₃) / 2) * x 0 + (↑(r₁ / 2) - ↑(r₂ / 2) * Complex.I) * x 1) +
          star (x 1) * ((↑(r₁ / 2) + ↑(r₂ / 2) * Complex.I) * x 0 + ↑((1 - r₃) / 2) * x 1)).re := by
        rw [hre_eq]
        have hid : (2 * (a * c + b * e)) ^ 2 + (2 * (a * e - b * c)) ^ 2 +
            ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2)) ^ 2 = (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) ^ 2 := by
          ring
        have hdot : (r₁ * (2 * (a * c + b * e)) + r₂ * (2 * (a * e - b * c)) +
            r₃ * ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2))) ^ 2 ≤
            (r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2) * (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) ^ 2 := by
          nlinarith [sq_nonneg (r₁ * (2 * (a * e - b * c)) - r₂ * (2 * (a * c + b * e))),
            sq_nonneg (r₁ * ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2)) - r₃ * (2 * (a * c + b * e))),
            sq_nonneg (r₂ * ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2)) - r₃ * (2 * (a * e - b * c))),
            hid]
        have hcs : (r₁ * (2 * (a * c + b * e)) + r₂ * (2 * (a * e - b * c)) +
            r₃ * ((a ^ 2 + b ^ 2) - (c ^ 2 + e ^ 2))) ^ 2 ≤
            (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2) ^ 2 :=
          hdot.trans (by nlinarith [sq_nonneg (a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2)])
        have hsum_nn : 0 ≤ a ^ 2 + b ^ 2 + c ^ 2 + e ^ 2 := by positivity
        nlinarith [hcs, hsum_nn]
      exact Complex.nonneg_iff.mpr ⟨hge, him.symm⟩
  · simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two, h00, h11]
    ring

theorem bloch_pauli_expectations (r₁ r₂ r₃ : ℝ) :
    mixedExpC (blochDensity r₁ r₂ r₃) pauliX = (r₁ : ℂ) ∧
    mixedExpC (blochDensity r₁ r₂ r₃) pauliY = (r₂ : ℂ) ∧
    mixedExpC (blochDensity r₁ r₂ r₃) pauliZ = (r₃ : ℂ) ∧
    mixedVar (blochDensity r₁ r₂ r₃) pauliX = 1 - r₁ ^ 2 ∧
    mixedVar (blochDensity r₁ r₂ r₃) pauliY = 1 - r₂ ^ 2 ∧
    mixedVar (blochDensity r₁ r₂ r₃) pauliZ = 1 - r₃ ^ 2 := by
  obtain ⟨h00, h01, h10, h11⟩ := blochDensity_entries r₁ r₂ r₃
  have hX : mixedExpC (blochDensity r₁ r₂ r₃) pauliX = (r₁ : ℂ) := by
    simp [mixedExpC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      pauliX, h01, h10]
  have hY : mixedExpC (blochDensity r₁ r₂ r₃) pauliY = (r₂ : ℂ) := by
    simp only [mixedExpC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      pauliY, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, h01, h10,
      mul_zero, zero_add, add_zero]
    apply Complex.ext
    · simp
    · simp
  have hZ : mixedExpC (blochDensity r₁ r₂ r₃) pauliZ = (r₃ : ℂ) := by
    simp [mixedExpC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two,
      pauliZ, h00, h11]; ring
  have hX2 : pauliX * pauliX = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]
  have hY2 : pauliY * pauliY = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]
  have hZ2 : pauliZ * pauliZ = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have htr : mixedExpC (blochDensity r₁ r₂ r₃) 1 = 1 := by
    simp [mixedExpC, Matrix.trace, Matrix.diag, Fin.sum_univ_two, h00, h11]; ring
  refine ⟨hX, hY, hZ, ?_, ?_, ?_⟩
  · rw [mixedVar, mixedCov, hX2, htr, hX]; simp [sq]
  · rw [mixedVar, mixedCov, hY2, htr, hY]; simp [sq]
  · rw [mixedVar, mixedCov, hZ2, htr, hZ]; simp [sq]

/-- **Example 4.2 (Eq. 4.3 of Hou & He 2016) & Tightness Witness**:
For any qubit state with Bloch vector `(r₁, r₂, r₃)`,
`ΔX ΔY ΔZ ≥ (1/2) (√((1 - r₁²)(r₁² + r₂² r₃²)) + √((1 - r₃²)(r₃² + r₁² r₂²)))`,
with exact equality at `r₁ = 1/√2, r₂ = 0, r₃ = 1/√2`. -/
theorem example4_2_pauli_eq4_3 {r₁ r₂ r₃ : ℝ} (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) :
    (1 / 2 : ℝ) * (Real.sqrt ((1 - r₁ ^ 2) * (r₁ ^ 2 + r₂ ^ 2 * r₃ ^ 2)) +
      Real.sqrt ((1 - r₃ ^ 2) * (r₃ ^ 2 + r₁ ^ 2 * r₂ ^ 2))) ≤
      mixedStdDev (blochDensity r₁ r₂ r₃) pauliX *
      mixedStdDev (blochDensity r₁ r₂ r₃) pauliY *
      mixedStdDev (blochDensity r₁ r₂ r₃) pauliZ := by
  have h42 := theorem4_1_three_obs_eq4_2 (blochDensity_isDensityMatrix hr)
    pauliX_isHermitian pauliY_isHermitian pauliZ_isHermitian
  have hexp := bloch_pauli_expectations r₁ r₂ r₃
  have hXY_mat : pauliX * pauliY = Complex.I • pauliZ := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hYZ_mat : pauliY * pauliZ = Complex.I • pauliX := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [pauliX, pauliY, pauliZ, Matrix.mul_apply, Fin.sum_univ_two]
  have hcovXY : ‖mixedCov (blochDensity r₁ r₂ r₃) pauliX pauliY‖ =
      Real.sqrt (r₃ ^ 2 + r₁ ^ 2 * r₂ ^ 2) := by
    have hc : mixedCov (blochDensity r₁ r₂ r₃) pauliX pauliY =
        ((- (r₁ * r₂) : ℝ) : ℂ) + (r₃ : ℂ) * Complex.I := by
      simp only [mixedCov, hXY_mat, mixedExpC, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      change Complex.I * mixedExpC (blochDensity r₁ r₂ r₃) pauliZ -
        mixedExpC (blochDensity r₁ r₂ r₃) pauliX * mixedExpC (blochDensity r₁ r₂ r₃) pauliY = _
      rw [hexp.1, hexp.2.1, hexp.2.2.1]
      push_cast; ring
    rw [hc, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    congr 1; simp; ring
  have hcovYZ : ‖mixedCov (blochDensity r₁ r₂ r₃) pauliY pauliZ‖ =
      Real.sqrt (r₁ ^ 2 + r₂ ^ 2 * r₃ ^ 2) := by
    have hc : mixedCov (blochDensity r₁ r₂ r₃) pauliY pauliZ =
        ((- (r₂ * r₃) : ℝ) : ℂ) + (r₁ : ℂ) * Complex.I := by
      simp only [mixedCov, hYZ_mat, mixedExpC, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
      change Complex.I * mixedExpC (blochDensity r₁ r₂ r₃) pauliX -
        mixedExpC (blochDensity r₁ r₂ r₃) pauliY * mixedExpC (blochDensity r₁ r₂ r₃) pauliZ = _
      rw [hexp.1, hexp.2.1, hexp.2.2.1]
      push_cast; ring
    rw [hc, ← Real.sqrt_sq (norm_nonneg _), ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    congr 1; simp; ring
  have h1r1 : 0 ≤ 1 - r₁ ^ 2 := by nlinarith
  have h1r3 : 0 ≤ 1 - r₃ ^ 2 := by nlinarith
  rw [hcovXY, hcovYZ] at h42
  simp only [mixedStdDev, hexp.2.2.2.1, hexp.2.2.2.2.2] at h42
  rw [← Real.sqrt_mul h1r1, ← Real.sqrt_mul h1r3] at h42
  simpa only [mixedStdDev, hexp.2.2.2.1, hexp.2.2.2.2.1, hexp.2.2.2.2.2] using h42

/-- Tightness of Eq. (4.3) at Bloch vector `(1/√2, 0, 1/√2)`. -/
theorem example4_2_pauli_eq4_3_tight :
    let r := 1 / Real.sqrt 2
    (1 / 2 : ℝ) * (Real.sqrt ((1 - r ^ 2) * (r ^ 2 + 0 ^ 2 * r ^ 2)) +
      Real.sqrt ((1 - r ^ 2) * (r ^ 2 + r ^ 2 * 0 ^ 2))) =
      mixedStdDev (blochDensity r 0 r) pauliX *
      mixedStdDev (blochDensity r 0 r) pauliY *
      mixedStdDev (blochDensity r 0 r) pauliZ := by
  intro r
  have hr2 : r ^ 2 = 1 / 2 := by
    simp only [r, div_pow, one_pow]
    rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  have hexp := bloch_pauli_expectations r 0 r
  simp only [mixedStdDev, hexp.2.2.2.1, hexp.2.2.2.2.1, hexp.2.2.2.2.2, hr2]
  have h14 : Real.sqrt ((1 - 1 / 2 : ℝ) * (1 / 2 + 0 ^ 2 * (1 / 2))) = 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) * (1 / 2 + 0 ^ 2 * (1 / 2)) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h14' : Real.sqrt ((1 - 1 / 2 : ℝ) * (1 / 2 + 1 / 2 * 0 ^ 2)) = 1 / 2 := by
    rw [show (1 - 1 / 2 : ℝ) * (1 / 2 + 1 / 2 * 0 ^ 2) = (1 / 2) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  have h10 : Real.sqrt (1 - (0 : ℝ) ^ 2) = 1 := by norm_num
  have hsq : Real.sqrt (1 - 1 / 2 : ℝ) * 1 * Real.sqrt (1 - 1 / 2 : ℝ) = 1 / 2 := by
    rw [mul_one, Real.mul_self_sqrt (by norm_num)]; norm_num
  rw [h14, h14', h10, hsq]
  norm_num

/-- **Example 4.2 (Eqs. 1.6, 4.5–4.6 of Hou & He 2016)**:
For any qubit Bloch vector with `r₁² + r₂² + r₃² ≤ 1`,
`2√2 |r₁ r₂ r₃|^(3/2) ≤ (8 · 3^(1/4) / 3) |r₁ r₂ r₃|^(3/2) ≤ (8 / (3√3)) |r₁ r₂ r₃|
  ≤ (1 - r₁²)(1 - r₂²)(1 - r₃²) = ΔX² ΔY² ΔZ²`. -/
theorem example4_2_pauli_bounds_eq4_6 {r₁ r₂ r₃ : ℝ} (hr : r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 ≤ 1) :
    2 * Real.sqrt 2 * |r₁ * r₂ * r₃| ^ ((3 : ℝ) / 2) ≤
      (8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3) * |r₁ * r₂ * r₃| ^ ((3 : ℝ) / 2) ∧
    (8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3) * |r₁ * r₂ * r₃| ^ ((3 : ℝ) / 2) ≤
      (8 / (3 * Real.sqrt 3)) * |r₁ * r₂ * r₃| ∧
    (8 / (3 * Real.sqrt 3)) * |r₁ * r₂ * r₃| ≤
      (1 - r₁ ^ 2) * (1 - r₂ ^ 2) * (1 - r₃ ^ 2) := by
  let x := r₁ ^ 2
  let y := r₂ ^ 2
  let z := r₃ ^ 2
  have hx : 0 ≤ x := sq_nonneg r₁
  have hy : 0 ≤ y := sq_nonneg r₂
  have hz : 0 ≤ z := sq_nonneg r₃
  have h1x : 0 ≤ 1 - x := by dsimp [x]; nlinarith
  have h1y : 0 ≤ 1 - y := by dsimp [y]; nlinarith
  have h1z : 0 ≤ 1 - z := by dsimp [z]; nlinarith
  have habs : |r₁ * r₂ * r₃| ^ 2 = x * y * z := by
    rw [sq_abs]; simp only [x, y, z]; ring
  have hamgm_xyz : 27 * (x * y * z) ≤ (x + y + z) ^ 3 := by
    let a := x ^ ((1 : ℝ) / 3)
    let b := y ^ ((1 : ℝ) / 3)
    let c := z ^ ((1 : ℝ) / 3)
    have ha : 0 ≤ a := Real.rpow_nonneg hx _
    have hb : 0 ≤ b := Real.rpow_nonneg hy _
    have hc : 0 ≤ c := Real.rpow_nonneg hz _
    have ha3 : a ^ 3 = x := by rw [← Real.rpow_natCast a 3, ← Real.rpow_mul hx]; norm_num
    have hb3 : b ^ 3 = y := by rw [← Real.rpow_natCast b 3, ← Real.rpow_mul hy]; norm_num
    have hc3 : c ^ 3 = z := by rw [← Real.rpow_natCast c 3, ← Real.rpow_mul hz]; norm_num
    have h1 : 3 * (a * b * c) ≤ a ^ 3 + b ^ 3 + c ^ 3 := by
      have hid : a ^ 3 + b ^ 3 + c ^ 3 - 3 * (a * b * c) =
          (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * (a + b + c) * ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) := by
        positivity
      linarith
    have hpow : (3 * (a * b * c)) ^ 3 ≤ (a ^ 3 + b ^ 3 + c ^ 3) ^ 3 :=
      pow_le_pow_left₀ (by positivity) h1 3
    calc 27 * (x * y * z) = (3 * (a * b * c)) ^ 3 := by rw [← ha3, ← hb3, ← hc3]; ring
      _ ≤ (a ^ 3 + b ^ 3 + c ^ 3) ^ 3 := hpow
      _ = (x + y + z) ^ 3 := by rw [ha3, hb3, hc3]
  have hxyz_le : 27 * (x * y * z) ≤ 1 := by
    have hs3 : (x + y + z) ^ 3 ≤ 1 ^ 3 := pow_le_pow_left₀ (by linarith) hr 3
    linarith
  have hpart1 : 2 * Real.sqrt 2 * |r₁ * r₂ * r₃| ^ ((3 : ℝ) / 2) ≤
      (8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3) * |r₁ * r₂ * r₃| ^ ((3 : ℝ) / 2) := by
    have hconst : 2 * Real.sqrt 2 ≤ 8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3 := by
      have h4 : (2 * Real.sqrt 2) ^ 4 ≤ (8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3) ^ 4 := by
        have hsqrt4 : (Real.sqrt 2) ^ 4 = 4 := by
          have : (Real.sqrt 2) ^ 4 = ((Real.sqrt 2) ^ 2) ^ 2 := by ring
          rw [this, Real.sq_sqrt (by norm_num)]; norm_num
        have h34 : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 := by
          rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
        rw [mul_pow, hsqrt4, div_pow, mul_pow, h34]
        norm_num
      have hnn2 : 0 ≤ 8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3 := by positivity
      by_contra hlt
      push Not at hlt
      have : (8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3) ^ 4 < (2 * Real.sqrt 2) ^ 4 :=
        pow_lt_pow_left₀ hlt hnn2 (by decide)
      linarith
    exact mul_le_mul_of_nonneg_right hconst (Real.rpow_nonneg (abs_nonneg _) _)
  have hpart2 : (8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3) * |r₁ * r₂ * r₃| ^ ((3 : ℝ) / 2) ≤
      (8 / (3 * Real.sqrt 3)) * |r₁ * r₂ * r₃| := by
    rcases eq_or_lt_of_le (abs_nonneg (r₁ * r₂ * r₃)) with hab0 | habpos
    · rw [← hab0, Real.zero_rpow (by norm_num), mul_zero, mul_zero]
    · have hhalf : |r₁ * r₂ * r₃| ^ ((3 : ℝ) / 2) =
          |r₁ * r₂ * r₃| * |r₁ * r₂ * r₃| ^ ((1 : ℝ) / 2) := by
        rw [show (3 : ℝ) / 2 = 1 + (1 : ℝ) / 2 by norm_num, Real.rpow_add habpos, Real.rpow_one]
      rw [hhalf]
      have hroot : (3 : ℝ) ^ ((1 : ℝ) / 4) * |r₁ * r₂ * r₃| ^ ((1 : ℝ) / 2) ≤
          1 / Real.sqrt 3 := by
        have h4 : ((3 : ℝ) ^ ((1 : ℝ) / 4) * |r₁ * r₂ * r₃| ^ ((1 : ℝ) / 2)) ^ 4 ≤
            (1 / Real.sqrt 3) ^ 4 := by
          have h34 : ((3 : ℝ) ^ ((1 : ℝ) / 4)) ^ 4 = 3 := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (by norm_num)]; norm_num
          have hr4 : (|r₁ * r₂ * r₃| ^ ((1 : ℝ) / 2)) ^ 4 = x * y * z := by
            rw [← Real.rpow_natCast _ 4, ← Real.rpow_mul (abs_nonneg _),
              show ((1 : ℝ) / 2) * (4 : ℕ) = (2 : ℕ) by norm_num, Real.rpow_natCast, habs]
          have hs4 : (1 / Real.sqrt 3) ^ 4 = 1 / 9 := by
            rw [div_pow, one_pow, show (Real.sqrt 3) ^ 4 = ((Real.sqrt 3) ^ 2) ^ 2 by ring,
              Real.sq_sqrt (by norm_num)]; norm_num
          rw [mul_pow, h34, hr4, hs4]
          linarith
        have hnn2 : 0 ≤ 1 / Real.sqrt 3 := by positivity
        by_contra hlt
        push Not at hlt
        have : (1 / Real.sqrt 3) ^ 4 <
            ((3 : ℝ) ^ ((1 : ℝ) / 4) * |r₁ * r₂ * r₃| ^ ((1 : ℝ) / 2)) ^ 4 :=
          pow_lt_pow_left₀ hlt hnn2 (by decide)
        linarith
      have hmul := mul_le_mul_of_nonneg_left hroot (show (0 : ℝ) ≤ 8 / 3 * |r₁ * r₂ * r₃| by positivity)
      calc (8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3) * (|r₁ * r₂ * r₃| * |r₁ * r₂ * r₃| ^ ((1 : ℝ) / 2))
          = (8 / 3 * |r₁ * r₂ * r₃|) * ((3 : ℝ) ^ ((1 : ℝ) / 4) * |r₁ * r₂ * r₃| ^ ((1 : ℝ) / 2)) := by
            ring
        _ ≤ (8 / 3 * |r₁ * r₂ * r₃|) * (1 / Real.sqrt 3) := hmul
        _ = (8 / (3 * Real.sqrt 3)) * |r₁ * r₂ * r₃| := by ring
  have hpart3 : (8 / (3 * Real.sqrt 3)) * |r₁ * r₂ * r₃| ≤ (1 - x) * (1 - y) * (1 - z) := by
    let s := x + y + z
    rcases eq_or_lt_of_le (show 0 ≤ s by dsimp [s]; linarith) with hs0 | hspos
    · have hx0 : x = 0 := by dsimp [s] at hs0; linarith
      have hr10 : r₁ = 0 := sq_eq_zero_iff.mp hx0
      simp only [hr10, zero_mul, abs_zero, mul_zero]
      exact mul_nonneg (mul_nonneg h1x h1y) h1z
    · let X := x / s
      let Y := y / s
      let Z := z / s
      have hX : 0 ≤ X := div_nonneg hx hspos.le
      have hY : 0 ≤ Y := div_nonneg hy hspos.le
      have hZ : 0 ≤ Z := div_nonneg hz hspos.le
      have hsum1 : X + Y + Z = 1 := by
        calc X + Y + Z = (x + y + z) / s := by simp only [X, Y, Z, ← add_div]
          _ = s / s := rfl
          _ = 1 := div_self hspos.ne'
      have hscale : (1 - X) * (1 - Y) * (1 - Z) ≤ (1 - x) * (1 - y) * (1 - z) := by
        have hs1 : s ≤ 1 := hr
        have hxle : 1 - X ≤ 1 - x := by
          have : x ≤ X := by rw [le_div_iff₀ hspos]; nlinarith
          linarith
        have hyle : 1 - Y ≤ 1 - y := by
          have : y ≤ Y := by rw [le_div_iff₀ hspos]; nlinarith
          linarith
        have hzle : 1 - Z ≤ 1 - z := by
          have : z ≤ Z := by rw [le_div_iff₀ hspos]; nlinarith
          linarith
        have h1Y : 0 ≤ 1 - Y := by linarith
        have h1Z : 0 ≤ 1 - Z := by linarith
        exact mul_le_mul (mul_le_mul hxle hyle h1Y h1x) hzle h1Z (mul_nonneg h1x h1y)
      have hhom : (8 / (3 * Real.sqrt 3)) * Real.sqrt (X * Y * Z) ≤ (1 - X) * (1 - Y) * (1 - Z) := by
        have h1 : 1 - X = Y + Z := by linarith
        have h2 : 1 - Y = Z + X := by linarith
        have h3 : 1 - Z = X + Y := by linarith
        rw [h1, h2, h3]
        have hschur : (8 / 9 : ℝ) * (X * Y + Y * Z + Z * X) ≤ (Y + Z) * (Z + X) * (X + Y) := by
          have hid : 9 * ((Y + Z) * (Z + X) * (X + Y)) - 8 * (X * Y + Y * Z + Z * X) * (X + Y + Z) =
              X * (Y - Z) ^ 2 + Y * (Z - X) ^ 2 + Z * (X - Y) ^ 2 := by ring
          rw [hsum1, mul_one] at hid
          have hnn : 0 ≤ X * (Y - Z) ^ 2 + Y * (Z - X) ^ 2 + Z * (X - Y) ^ 2 := by positivity
          linarith
        have hcs3 : 3 * (X * Y * Z) ≤ (X * Y + Y * Z + Z * X) ^ 2 := by
          have hid : (X * Y + Y * Z + Z * X) ^ 2 - 3 * (X * Y * Z) * (X + Y + Z) =
              (1 / 2 : ℝ) * ((X * Y - Y * Z) ^ 2 + (Y * Z - Z * X) ^ 2 + (Z * X - X * Y) ^ 2) := by
            ring
          rw [hsum1, mul_one] at hid
          have hnn : 0 ≤ (1 / 2 : ℝ) * ((X * Y - Y * Z) ^ 2 + (Y * Z - Z * X) ^ 2 +
              (Z * X - X * Y) ^ 2) := by positivity
          linarith
        have h1sq : ((8 / 9 : ℝ) * (X * Y + Y * Z + Z * X)) ^ 2 ≤
            ((Y + Z) * (Z + X) * (X + Y)) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hschur 2
        have hsq : ((8 / (3 * Real.sqrt 3)) * Real.sqrt (X * Y * Z)) ^ 2 ≤
            ((Y + Z) * (Z + X) * (X + Y)) ^ 2 := by
          rw [mul_pow, div_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3),
            Real.sq_sqrt (by positivity)]
          have hmid : (8 ^ 2 / (3 ^ 2 * 3)) * (X * Y * Z) ≤
              ((8 / 9 : ℝ) * (X * Y + Y * Z + Z * X)) ^ 2 := by
            have h64 : (8 ^ 2 / (3 ^ 2 * 3) : ℝ) * (X * Y * Z) =
                (64 / 81 : ℝ) * (3 * (X * Y * Z)) := by ring
            have h81 : ((8 / 9 : ℝ) * (X * Y + Y * Z + Z * X)) ^ 2 =
                (64 / 81 : ℝ) * (X * Y + Y * Z + Z * X) ^ 2 := by ring
            rw [h64, h81]
            exact mul_le_mul_of_nonneg_left hcs3 (by norm_num)
          exact hmid.trans h1sq
        have hnn1 : 0 ≤ (8 / (3 * Real.sqrt 3)) * Real.sqrt (X * Y * Z) := by positivity
        have hnn2 : 0 ≤ (Y + Z) * (Z + X) * (X + Y) := by positivity
        nlinarith
      have hXYZ_ge : |r₁ * r₂ * r₃| ≤ Real.sqrt (X * Y * Z) := by
        have hsq : |r₁ * r₂ * r₃| ^ 2 ≤ X * Y * Z := by
          rw [habs]
          have hs3 : s ^ 3 ≤ 1 := by
            have := pow_le_pow_left₀ hspos.le hr 3; linarith
          have hXYZ : X * Y * Z = (x * y * z) / s ^ 3 := by
            simp only [X, Y, Z]; field_simp [hspos.ne']
          rw [hXYZ, le_div_iff₀ (pow_pos hspos 3)]
          have hxyz_nn : 0 ≤ x * y * z := mul_nonneg (mul_nonneg hx hy) hz
          nlinarith
        calc |r₁ * r₂ * r₃| = Real.sqrt (|r₁ * r₂ * r₃| ^ 2) := (Real.sqrt_sq (abs_nonneg _)).symm
          _ ≤ Real.sqrt (X * Y * Z) := Real.sqrt_le_sqrt hsq
      have hmul := mul_le_mul_of_nonneg_left hXYZ_ge (show 0 ≤ 8 / (3 * Real.sqrt 3) by positivity)
      exact (hmul.trans hhom).trans hscale
  exact ⟨hpart1, hpart2, hpart3⟩

/-- On pure states `r₁² + r₂² + r₃² = 1`, `(1 - r₁²)(1 - r₂²)(1 - r₃²) ≤ 8/27`,
with equality at `r₁ = r₂ = r₃ = 1/√3` where Eq. (4.6) and Eq. (1.6) are simultaneously tight. -/
theorem example4_2_pauli_pure_max_and_tight :
    (∀ r₁ r₂ r₃ : ℝ, r₁ ^ 2 + r₂ ^ 2 + r₃ ^ 2 = 1 →
      (1 - r₁ ^ 2) * (1 - r₂ ^ 2) * (1 - r₃ ^ 2) ≤ 8 / 27) ∧
    (let r := 1 / Real.sqrt 3
     (8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3) * |r * r * r| ^ ((3 : ℝ) / 2) =
       (1 - r ^ 2) * (1 - r ^ 2) * (1 - r ^ 2) ∧
     (8 / (3 * Real.sqrt 3)) * |r * r * r| =
       (1 - r ^ 2) * (1 - r ^ 2) * (1 - r ^ 2)) := by
  constructor
  · intro r₁ r₂ r₃ h1
    let a := 1 - r₁ ^ 2
    let b := 1 - r₂ ^ 2
    let c := 1 - r₃ ^ 2
    have ha : 0 ≤ a := by dsimp [a]; nlinarith
    have hb : 0 ≤ b := by dsimp [b]; nlinarith
    have hc : 0 ≤ c := by dsimp [c]; nlinarith
    have hsum : a + b + c = 2 := by dsimp [a, b, c]; linarith
    let u := a ^ ((1 : ℝ) / 3)
    let v := b ^ ((1 : ℝ) / 3)
    let w := c ^ ((1 : ℝ) / 3)
    have hu : 0 ≤ u := Real.rpow_nonneg ha _
    have hv : 0 ≤ v := Real.rpow_nonneg hb _
    have hw : 0 ≤ w := Real.rpow_nonneg hc _
    have hu3 : u ^ 3 = a := by rw [← Real.rpow_natCast u 3, ← Real.rpow_mul ha]; norm_num
    have hv3 : v ^ 3 = b := by rw [← Real.rpow_natCast v 3, ← Real.rpow_mul hb]; norm_num
    have hw3 : w ^ 3 = c := by rw [← Real.rpow_natCast w 3, ← Real.rpow_mul hc]; norm_num
    have ham : 3 * (u * v * w) ≤ u ^ 3 + v ^ 3 + w ^ 3 := by
      have hid : u ^ 3 + v ^ 3 + w ^ 3 - 3 * (u * v * w) =
          (1 / 2 : ℝ) * (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by ring
      have hnn : 0 ≤ (1 / 2 : ℝ) * (u + v + w) * ((u - v) ^ 2 + (v - w) ^ 2 + (w - u) ^ 2) := by
        positivity
      linarith
    have hpow : (3 * (u * v * w)) ^ 3 ≤ (u ^ 3 + v ^ 3 + w ^ 3) ^ 3 :=
      pow_le_pow_left₀ (by positivity) ham 3
    have h27 : 27 * (a * b * c) ≤ (a + b + c) ^ 3 := by
      calc 27 * (a * b * c) = (3 * (u * v * w)) ^ 3 := by rw [← hu3, ← hv3, ← hw3]; ring
        _ ≤ (u ^ 3 + v ^ 3 + w ^ 3) ^ 3 := hpow
        _ = (a + b + c) ^ 3 := by rw [hu3, hv3, hw3]
    rw [hsum] at h27
    linarith
  · intro r
    have hr_pos : 0 < r := by positivity
    have hr2 : r ^ 2 = 1 / 3 := by
      simp only [r, div_pow, one_pow]
      rw [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
    have hprod : (1 - r ^ 2) * (1 - r ^ 2) * (1 - r ^ 2) = 8 / 27 := by rw [hr2]; norm_num
    have habs : |r * r * r| = (3 : ℝ) ^ (-(3 : ℝ) / 2) := by
      rw [abs_of_pos (by positivity)]
      have hr_pow : r = (3 : ℝ) ^ (-(1 : ℝ) / 2) := by
        simp only [r, Real.sqrt_eq_rpow, one_div, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3)]
        congr 1; norm_num
      rw [hr_pow, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3),
        ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
      congr 1; norm_num
    constructor
    · rw [hprod, habs, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 3)]
      have hexp : (3 : ℝ) ^ ((1 : ℝ) / 4) * (3 : ℝ) ^ (-(3 : ℝ) / 2 * ((3 : ℝ) / 2)) = 1 / 9 := by
        rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]
        rw [show (1 : ℝ) / 4 + -(3 : ℝ) / 2 * ((3 : ℝ) / 2) = -(2 : ℕ) by norm_num,
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 3), Real.rpow_natCast]
        norm_num
      calc (8 * (3 : ℝ) ^ ((1 : ℝ) / 4) / 3) * (3 : ℝ) ^ (-(3 : ℝ) / 2 * ((3 : ℝ) / 2))
          = (8 / 3) * ((3 : ℝ) ^ ((1 : ℝ) / 4) * (3 : ℝ) ^ (-(3 : ℝ) / 2 * ((3 : ℝ) / 2))) := by ring
        _ = (8 / 3) * (1 / 9) := by rw [hexp]
        _ = 8 / 27 := by norm_num
    · rw [hprod, abs_of_pos (by positivity)]
      have h3 : r * r * r = 1 / (3 * Real.sqrt 3) := by
        have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        simp only [r]
        field_simp
        nlinarith [hsq]
      rw [h3]
      have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      field_simp
      nlinarith [hsq]

end

end QatlibQuantumInformation.Papers.NumRadiusUR16
