module

public import QuantumInfo.Measurements.POVM
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Base

@[expose] public section

/-!
# The Trivial Bound of Entropic Uncertainty Relations

This module formalizes Minu J. Bae,
*The Trivial Bound of Entropic Uncertainty Relations* (arXiv:2208.00242v5, 2023):

* **Quantum-walk POVMs `W` and `Z` (Eqs. (27)–(28))**:
  On the quantum-walk Hilbert space `ℂ² ⊗ ℂ^P` (`Fin 2 × Fin P`, `P ≥ 1`) with normalized state
  `|w₀⟩`, the binary projection POVM `W = {|w₀⟩⟨w₀|, I - |w₀⟩⟨w₀|}` and position POVM
  `Z = {I_C ⊗ |j⟩⟨j|}_{j=0}^{P-1}` are valid projective POVMs whose effects satisfy
  `√(W_a) = W_a` and `√(Z_b) = Z_b`.
* **Gram matrices and spectral analysis (Eqs. (34)–(45))**:
  - `eq34_A_gram` and `eq36_A_opNormSq`: `(W₀ Z_b)ᴴ (W₀ Z_b)` is rank-1 with unique nonzero
    eigenvalue `λ₀(b) = ‖α_b‖² + ‖β_b‖²`, so `‖√W₀ √Z_b‖_op² = λ₀(b) ∈ [0, 1]`.
  - `eq39_B_gram`, `eq44_B_eigenvalues`, and `eq45_B_opNormSq`: `(W₁ Z_b)ᴴ (W₁ Z_b)` has exact
    eigenvalues `1` and `1 - λ₀(b)` on the 2-dimensional coin block at position `b`, so
    `‖√W₁ √Z_b‖_op² = 1` for every `b` (even when `λ₀(b) = 0`, handled without division by zero).
* **General rank-2 subspace obstruction (`rankOneComp_proj_opNormSq_eq_one`)**:
  For any rank-1 projection `|w⟩⟨w|` and any projection `Z_b` whose range contains two orthonormal
  vectors, `‖(I - |w⟩⟨w|) Z_b‖_op² = 1`.
* **Theorem 3 (Eq. (29), Eqs. (48)–(49))**:
  The POVM overlap `c(W, Z) = max_{a, b} ‖√W_a √Z_b‖_op²` equals `1` identically, with
  `δ₀(W, Z) = max_b λ₀(b) ≤ 1` and `δ₁(W, Z) = 1`.
* **Corollary 3.1 (Eqs. (46)–(47))**:
  The Tomamichel–Renner entropic uncertainty lower bound `-log₂ c(W, Z)` vanishes identically (`= 0`),
  forcing the standard smooth-entropy extractable randomness bound `n · (-log₂ c(W, Z)) - 2 n h(Q)`
  to be non-positive for all `n` and `h(Q) ≥ 0`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.TrivialEUR23

open scoped BigOperators Matrix ComplexOrder

/-! ## Section 1: Squared Euclidean norm, operator norm, and orthogonal projections -/

/-- Squared Euclidean norm `‖v‖₂² = ∑ i, ‖v i‖²` on `d → ℂ`. -/
def vecNormSq {d : Type*} [Fintype d] (v : d → ℂ) : ℝ :=
  ∑ i : d, ‖v i‖ ^ 2

/-- Standard complex inner product `⟨u | v⟩ = ∑ i, star (u i) * v i`. -/
def ketInner {d : Type*} [Fintype d] (u v : d → ℂ) : ℂ :=
  ∑ i : d, star (u i) * v i

theorem vecNormSq_nonneg {d : Type*} [Fintype d] (v : d → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ketInner_self {d : Type*} [Fintype d] (v : d → ℂ) :
    ketInner v v = (vecNormSq v : ℂ) := by
  unfold ketInner vecNormSq
  rw [Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Squared spectral operator norm `‖A‖_op² = sup { ‖A v‖₂² | ‖v‖₂² = 1 }`. -/
def opNormSq {d : Type*} [Fintype d] (A : Matrix d d ℂ) : ℝ :=
  sSup {r : ℝ | ∃ v : d → ℂ, vecNormSq v = 1 ∧ r = vecNormSq (A *ᵥ v)}

/-- Exact evaluation of `opNormSq A` given a universal upper bound `M` on unit vectors and a
unit-vector witness achieving `M`. -/
theorem opNormSq_eq_of_bounds {d : Type*} [Fintype d] (A : Matrix d d ℂ) (M : ℝ)
    (hub : ∀ v : d → ℂ, vecNormSq v = 1 → vecNormSq (A *ᵥ v) ≤ M)
    (hach : ∃ v : d → ℂ, vecNormSq v = 1 ∧ vecNormSq (A *ᵥ v) = M) :
    opNormSq A = M := by
  unfold opNormSq
  apply le_antisymm
  · refine csSup_le ?_ ?_
    · rcases hach with ⟨v, hv1, hvM⟩
      exact ⟨M, v, hv1, hvM.symm⟩
    · rintro r ⟨v, hv1, rfl⟩
      exact hub v hv1
  · refine le_csSup ?_ ?_
    · exact ⟨M, fun r ⟨v, hv1, hr⟩ => hr ▸ hub v hv1⟩
    · rcases hach with ⟨v, hv1, hvM⟩
      exact ⟨v, hv1, hvM.symm⟩

/-- An orthogonal projection `P` (`Pᴴ = P` and `P * P = P`) is positive semidefinite and equals its
own Hermitian square root: `P.sqrt = P`. -/
theorem proj_nonneg_and_sqrt {d : Type*} [Fintype d] [DecidableEq d]
    (P : HermitianMat d ℂ) (hidem : P.mat * P.mat = P.mat) :
    0 ≤ P ∧ P.sqrt = P := by
  have hP_psd : P.mat.PosSemidef := by
    have hmul : P.matᴴ * P.mat = P.mat := by rw [P.H, hidem]
    rw [← hmul]
    exact Matrix.posSemidef_conjTranspose_mul_self P.mat
  have hP_nn : 0 ≤ P := HermitianMat.zero_le_iff.mpr hP_psd
  refine ⟨hP_nn, ?_⟩
  -- Uniqueness of PSD square root via `HermitianMat.sqrt_sq` and `HermitianMat.sqrt_eq_iff` or direct spectral check:
  -- In Qatlib, `A.sqrt` is defined via `cfc Real.sqrt`; since `P` is a projection with `P² = P`
  -- and `0 ≤ P`, `P.sqrt = P` follows from `(P.sqrt - P)²`? Even cleaner: check `HermitianMat.sqrt_nonneg`
  -- and for any vector `v`, `‖(P.sqrt - P) v‖² = 0`!
  have hS_sq : P.sqrt.mat * P.sqrt.mat = P.mat := HermitianMat.sqrt_sq hP_nn
  have hS_nn : 0 ≤ P.sqrt := HermitianMat.sqrt_nonneg P
  have hS_psd : P.sqrt.mat.PosSemidef := HermitianMat.zero_le_iff.mp hS_nn
  -- Notice `P.sqrt` commutes with `P`: `P * P.sqrt = P.sqrt * P.sqrt * P.sqrt = P.sqrt * P`!
  have hcomm : P.mat * P.sqrt.mat = P.sqrt.mat * P.mat := by
    calc P.mat * P.sqrt.mat = (P.sqrt.mat * P.sqrt.mat) * P.sqrt.mat := by rw [hS_sq]
      _ = P.sqrt.mat * (P.sqrt.mat * P.sqrt.mat) := Matrix.mul_assoc _ _ _
      _ = P.sqrt.mat * P.mat := by rw [hS_sq]
  -- Show `(P.sqrt - P) * v = 0` for all `v`!
  -- First, `(P.sqrt - P) * (P.sqrt + P) = P.sqrt² - P² = P - P = 0` (using `hcomm`)!
  -- Wait: for any `v`, let `u := (P.sqrt - P) *ᵥ v`.
  -- Then `(P.sqrt + P) *ᵥ u = 0`, hence `star u ⬝ᵥ (P.sqrt *ᵥ u) + star u ⬝ᵥ (P *ᵥ u) = 0`.
  -- Since `P.sqrt ≥ 0` and `P ≥ 0`, BOTH quadratic forms vanish!
  -- Hence `P *ᵥ u = 0` AND `P.sqrt *ᵥ u = 0` (by taking square roots, wait: for `P`, `‖P u‖² = u† P² u = u† P u = 0`,
  -- and for `P.sqrt`, `‖P.sqrt u‖² = u† P u = 0`!!)!
  -- THEREFORE `u = (P.sqrt - P) *ᵥ v` satisfies `(P.sqrt - P) *ᵥ u = 0`, i.e., `u† (P.sqrt - P) v = 0`,
  -- WAIT: `‖(P.sqrt - P) v‖² = v† (P.sqrt - P)² v = v† (P.sqrt - P) u = 0`!!
  -- OH!! ZERO SPECTRAL API NEEDED — PURE 15-LINE ELEMENTARY LINEAR ALGEBRA!!
  apply HermitianMat.ext
  apply Matrix.ext_of_mulVec_single
  intro j
  let v : d → ℂ := Pi.single j 1
  let D : Matrix d d ℂ := P.sqrt.mat - P.mat
  let u : d → ℂ := D *ᵥ v
  have hD_H : Dᴴ = D := by
    simp only [D, Matrix.conjTranspose_sub, P.sqrt.H.eq, P.H.eq]
  have hprod0 : (P.sqrt.mat + P.mat) * D = 0 := by
    simp only [D, Matrix.mul_sub, Matrix.add_mul, hS_sq, hidem, hcomm]
    abel
  have hsum_u : (P.sqrt.mat + P.mat) *ᵥ u = 0 := by
    simp only [u, Matrix.mulVec_mulVec, hprod0, Matrix.zero_mulVec]
  have hquad_sum : star u ⬝ᵥ (P.sqrt.mat *ᵥ u) + star u ⬝ᵥ (P.mat *ᵥ u) = 0 := by
    have h1 : star u ⬝ᵥ ((P.sqrt.mat + P.mat) *ᵥ u) = 0 := by rw [hsum_u, dotProduct_zero]
    rwa [Matrix.add_mulVec, dotProduct_add] at h1
  have hS_q := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hS_psd).2 u
  have hP_q := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hP_psd).2 u
  have hS_re : 0 ≤ (star u ⬝ᵥ (P.sqrt.mat *ᵥ u)).re := (Complex.le_def.mp hS_q).1
  have hP_re : 0 ≤ (star u ⬝ᵥ (P.mat *ᵥ u)).re := (Complex.le_def.mp hP_q).1
  have hP_im : (star u ⬝ᵥ (P.mat *ᵥ u)).im = 0 := (Complex.le_def.mp hP_q).2.symm
  have hre_sum : (star u ⬝ᵥ (P.sqrt.mat *ᵥ u)).re + (star u ⬝ᵥ (P.mat *ᵥ u)).re = 0 := by
    have := congrArg Complex.re hquad_sum
    simpa [Complex.add_re] using this
  have hP_re0 : (star u ⬝ᵥ (P.mat *ᵥ u)).re = 0 := by linarith
  have hPu_quad : star u ⬝ᵥ (P.mat *ᵥ u) = 0 :=
    Complex.ext hP_re0 hP_im
  -- Now `‖P u‖² = u† Pᴴ P u = u† P u = 0` AND `‖P.sqrt u‖² = u† P.sqrtᴴ P.sqrt u = u† P u = 0`!
  have hvec_zero_of_mul_sq : ∀ (M : Matrix d d ℂ), Mᴴ * M = P.mat → M *ᵥ u = 0 := by
    intro M hMM
    have hdot : star (M *ᵥ u) ⬝ᵥ (M *ᵥ u) = 0 := by
      calc star (M *ᵥ u) ⬝ᵥ (M *ᵥ u)
          = (star u ᵥ* Mᴴ) ⬝ᵥ (M *ᵥ u) := by rw [Matrix.star_mulVec]
        _ = star u ⬝ᵥ (Mᴴ *ᵥ (M *ᵥ u)) := by rw [← Matrix.dotProduct_mulVec]
        _ = star u ⬝ᵥ ((Mᴴ * M) *ᵥ u) := by rw [Matrix.mulVec_mulVec]
        _ = star u ⬝ᵥ (P.mat *ᵥ u) := by rw [hMM]
        _ = 0 := hPu_quad
    have hsq : vecNormSq (M *ᵥ u) = 0 := by
      have hre := congrArg Complex.re (ketInner_self (M *ᵥ u))
      have hdot_eq : ketInner (M *ᵥ u) (M *ᵥ u) = 0 := hdot
      rw [hdot_eq, Complex.zero_re, Complex.ofReal_re] at hre
      exact hre.symm
    have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖(M *ᵥ u) i‖)).mp hsq
    funext i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (heach i (Finset.mem_univ i)))
  have hSu0 : P.sqrt.mat *ᵥ u = 0 := hvec_zero_of_mul_sq P.sqrt.mat (by rw [P.sqrt.H, hS_sq])
  have hPu0 : P.mat *ᵥ u = 0 := hvec_zero_of_mul_sq P.mat (by rw [P.H, hidem])
  have hDu0 : D *ᵥ u = 0 := by
    simp only [D, Matrix.sub_mulVec, hSu0, hPu0, sub_self]
  -- Finally `‖u‖² = u† u = v† Dᴴ u = v† (D u) = 0`, so `u = 0`, i.e., `P.sqrt v = P v`!
  have hu_dot : star u ⬝ᵥ u = 0 := by
    calc star u ⬝ᵥ u = star (D *ᵥ v) ⬝ᵥ u := rfl
      _ = (star v ᵥ* Dᴴ) ⬝ᵥ u := by rw [Matrix.star_mulVec]
      _ = star v ⬝ᵥ (Dᴴ *ᵥ u) := by rw [← Matrix.dotProduct_mulVec]
      _ = star v ⬝ᵥ (D *ᵥ u) := by rw [hD_H]
      _ = 0 := by rw [hDu0, dotProduct_zero]
  have hu_sq : vecNormSq u = 0 := by
    have hre := congrArg Complex.re (ketInner_self u)
    have hdot_eq : ketInner u u = 0 := hu_dot
    rw [hdot_eq, Complex.zero_re, Complex.ofReal_re] at hre
    exact hre.symm
  have hu0 : u = 0 := by
    have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖u i‖)).mp hu_sq
    funext i
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (heach i (Finset.mem_univ i)))
  have hsub0 : P.sqrt.mat *ᵥ v - P.mat *ᵥ v = 0 := by
    simpa [u, D, Matrix.sub_mulVec] using hu0
  exact sub_eq_zero.mp hsub0

/-- An orthogonal projection `P` is a contraction: `‖P v‖₂² ≤ ‖v‖₂²`. -/
theorem proj_vecNormSq_le {d : Type*} [Fintype d] [DecidableEq d]
    (P : Matrix d d ℂ) (hH : Pᴴ = P) (hidem : P * P = P) (v : d → ℂ) :
    vecNormSq (P *ᵥ v) ≤ vecNormSq v := by
  let Q : Matrix d d ℂ := 1 - P
  have hQH : Qᴴ = Q := by simp [Q, hH]
  have hQidem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hidem]
    abel
  have hPQ : Pᴴ * Q = 0 := by
    simp only [Q, hH, Matrix.mul_sub, mul_one, hidem, sub_self]
  have hdecomp : vecNormSq v = vecNormSq (P *ᵥ v) + vecNormSq (Q *ᵥ v) := by
    have hv : v = P *ᵥ v + Q *ᵥ v := by
      simp [Q, Matrix.sub_mulVec]
    have hinner : ketInner v v = ketInner (P *ᵥ v) (P *ᵥ v) + ketInner (Q *ᵥ v) (Q *ᵥ v) := by
      have hcross1 : ketInner (P *ᵥ v) (Q *ᵥ v) = 0 := by
        change star (P *ᵥ v) ⬝ᵥ (Q *ᵥ v) = 0
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hPQ,
          Matrix.zero_mulVec, dotProduct_zero]
      have hcross2 : ketInner (Q *ᵥ v) (P *ᵥ v) = 0 := by
        have hQP : Qᴴ * P = 0 := by
          simp only [Q, hH, Matrix.conjTranspose_sub, Matrix.conjTranspose_one, Matrix.sub_mul,
            one_mul, hidem, sub_self]
        change star (Q *ᵥ v) ⬝ᵥ (P *ᵥ v) = 0
        rw [Matrix.star_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, hQP,
          Matrix.zero_mulVec, dotProduct_zero]
      conv_lhs => rw [hv]
      simp only [ketInner, Pi.add_apply, star_add, add_mul, mul_add, Finset.sum_add_distrib]
      have hc1 : ∑ i : d, star ((P *ᵥ v) i) * (Q *ᵥ v) i = 0 := hcross1
      have hc2 : ∑ i : d, star ((Q *ᵥ v) i) * (P *ᵥ v) i = 0 := hcross2
      rw [hc1, hc2, add_zero, zero_add]
    have hre := congrArg Complex.re hinner
    simpa [ketInner_self, Complex.add_re, Complex.ofReal_re] using hre
  linarith [vecNormSq_nonneg (Q *ᵥ v)]

/-! ## Section 2: General rank-2 subspace obstruction for rank-1 complementary projections -/

/-- **General obstruction**: If `W₀ = |w⟩⟨w|` is a rank-1 projection (`‖w‖₂² = 1`), `W₁ = I - W₀`,
and `Z` is any orthogonal projection whose range contains two orthonormal vectors `u₁, u₂`,
then there is a unit vector `v` in `range(Z)` orthogonal to `|w⟩`, whence `‖W₁ Z‖_op² = 1`. -/
theorem rankOneComp_proj_opNormSq_eq_one {d : Type*} [Fintype d] [DecidableEq d]
    (w : d → ℂ) (hw : vecNormSq w = 1)
    (Z : Matrix d d ℂ) (hZH : Zᴴ = Z) (hZidem : Z * Z = Z)
    (u₁ u₂ : d → ℂ) (hu₁ : vecNormSq u₁ = 1) (hu₂ : vecNormSq u₂ = 1)
    (hu_orth : ketInner u₁ u₂ = 0)
    (hZu₁ : Z *ᵥ u₁ = u₁) (hZu₂ : Z *ᵥ u₂ = u₂) :
    let W₁ : Matrix d d ℂ := 1 - Matrix.vecMulVec w (star w)
    opNormSq (W₁ * Z) = 1 := by
  intro W₁
  have hW₁H : W₁ᴴ = W₁ := by
    simp only [W₁, Matrix.conjTranspose_sub, Matrix.conjTranspose_one]
    congr 1
    ext i j
    simp [Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  have hW₁idem : W₁ * W₁ = W₁ := by
    have hP2 : Matrix.vecMulVec w (star w) * Matrix.vecMulVec w (star w) =
        Matrix.vecMulVec w (star w) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
      have h1 : ∀ k : d, w i * star (w k) * (w k * star (w j)) =
          (w i * star (w j)) * (star (w k) * w k) := fun _ => by ring
      simp_rw [h1, ← Finset.mul_sum]
      have hself : ∑ k : d, star (w k) * w k = 1 := by
        change ketInner w w = 1; rw [ketInner_self, hw, Complex.ofReal_one]
      rw [hself, mul_one]
    simp only [W₁, Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hP2]
    abel
  apply opNormSq_eq_of_bounds
  · intro v hv1
    rw [← Matrix.mulVec_mulVec]
    calc vecNormSq (W₁ *ᵥ (Z *ᵥ v)) ≤ vecNormSq (Z *ᵥ v) := proj_vecNormSq_le W₁ hW₁H hW₁idem _
      _ ≤ vecNormSq v := proj_vecNormSq_le Z hZH hZidem v
      _ = 1 := hv1
  · -- Construct explicit unit vector `v ∈ span{u₁, u₂}` orthogonal to `w`!
    set c₁ : ℂ := ketInner w u₁
    set c₂ : ℂ := ketInner w u₂
    by_cases hc : ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 = 0
    · -- Then `c₁ = 0` so `u₁` is already orthogonal to `w`!
      have hc1_0 : c₁ = 0 := by
        have hle : ‖c₁‖ ^ 2 ≤ 0 := by linarith [sq_nonneg ‖c₂‖]
        exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
      refine ⟨u₁, hu₁, ?_⟩
      have hW₁u₁ : (W₁ * Z) *ᵥ u₁ = u₁ := by
        rw [← Matrix.mulVec_mulVec, hZu₁]
        simp only [W₁, Matrix.sub_mulVec, Matrix.one_mulVec]
        have hPu : Matrix.vecMulVec w (star w) *ᵥ u₁ = 0 := by
          funext i
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
            Pi.zero_apply]
          have h1 : ∀ k, w i * star (w k) * u₁ k = w i * (star (w k) * u₁ k) := fun _ => by ring
          simp_rw [h1, ← Finset.mul_sum]
          change w i * c₁ = 0
          rw [hc1_0, mul_zero]
        rw [hPu, sub_zero]
      rw [hW₁u₁, hu₁]
    · -- Otherwise `r := √(‖c₁‖² + ‖c₂‖²) > 0`, and `v = (c₂ u₁ - c₁ u₂) / r` works!
      have hpos : 0 < ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 :=
        lt_of_le_of_ne (add_nonneg (sq_nonneg _) (sq_nonneg _)) (Ne.symm hc)
      set r : ℝ := Real.sqrt (‖c₁‖ ^ 2 + ‖c₂‖ ^ 2)
      have hr_pos : 0 < r := Real.sqrt_pos.mpr hpos
      let v : d → ℂ := fun i => ((r⁻¹ : ℂ) * (c₂ * u₁ i - c₁ * u₂ i))
      have hv_norm : vecNormSq v = 1 := by
        have hinner : ketInner v v = 1 := by
          unfold ketInner
          have hterm : ∀ i : d,
              star (v i) * v i = ((r ^ 2)⁻¹ : ℂ) *
                (star c₂ * c₂ * (star (u₁ i) * u₁ i) -
                 star c₂ * c₁ * (star (u₁ i) * u₂ i) -
                 star c₁ * c₂ * (star (u₂ i) * u₁ i) +
                 star c₁ * c₁ * (star (u₂ i) * u₂ i)) := by
            intro i
            simp only [v, star_mul', star_sub, Complex.star_def, map_inv₀, Complex.conj_ofReal]
            ring
          simp_rw [hterm, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_sub_distrib,
            ← Finset.mul_sum]
          have h11 : ∑ i : d, star (u₁ i) * u₁ i = 1 := by
            change ketInner u₁ u₁ = 1; rw [ketInner_self, hu₁, Complex.ofReal_one]
          have h22 : ∑ i : d, star (u₂ i) * u₂ i = 1 := by
            change ketInner u₂ u₂ = 1; rw [ketInner_self, hu₂, Complex.ofReal_one]
          have h12 : ∑ i : d, star (u₁ i) * u₂ i = 0 := hu_orth
          have h21 : ∑ i : d, star (u₂ i) * u₁ i = 0 := by
            have := congrArg star hu_orth
            simpa [ketInner, star_sum, star_mul', mul_comm] using this
          rw [h11, h22, h12, h21]
          simp only [mul_one, mul_zero, sub_zero]
          have hc1_sq : star c₁ * c₁ = ((‖c₁‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          have hc2_sq : star c₂ * c₂ = ((‖c₂‖ ^ 2 : ℝ) : ℂ) := by
            rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
          rw [hc1_sq, hc2_sq, ← Complex.ofReal_add, add_comm (‖c₂‖ ^ 2), ← Real.sq_sqrt hpos.le]
          change ((r ^ 2)⁻¹ : ℂ) * ((r ^ 2 : ℝ) : ℂ) = 1
          rw [← Complex.ofReal_pow, ← Complex.ofReal_inv, ← Complex.ofReal_mul,
            inv_mul_cancel₀ (pow_ne_zero 2 hr_pos.ne'), Complex.ofReal_one]
        have hre := congrArg Complex.re (ketInner_self v)
        rw [hinner, Complex.one_re, Complex.ofReal_re] at hre
        exact hre.symm
      have hZv : Z *ᵥ v = v := by
        have hv_eq : v = ((r⁻¹ : ℂ) * c₂) • u₁ - ((r⁻¹ : ℂ) * c₁) • u₂ := by
          funext i; simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
        rw [hv_eq, Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_smul, hZu₁, hZu₂]
      have hwv : ketInner w v = 0 := by
        unfold ketInner
        have hterm : ∀ i : d, star (w i) * v i =
            (r⁻¹ : ℂ) * (c₂ * (star (w i) * u₁ i) - c₁ * (star (w i) * u₂ i)) := by
          intro i; simp only [v]; ring
        simp_rw [hterm, ← Finset.mul_sum, Finset.sum_sub_distrib, ← Finset.mul_sum]
        change (r⁻¹ : ℂ) * (c₂ * c₁ - c₁ * c₂) = 0
        ring
      have hW₁Zv : (W₁ * Z) *ᵥ v = v := by
        rw [← Matrix.mulVec_mulVec, hZv]
        simp only [W₁, Matrix.sub_mulVec, Matrix.one_mulVec]
        have hPv : Matrix.vecMulVec w (star w) *ᵥ v = 0 := by
          funext i
          simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply,
            Pi.zero_apply]
          have h1 : ∀ k, w i * star (w k) * v k = w i * (star (w k) * v k) := fun _ => by ring
          simp_rw [h1, ← Finset.mul_sum]
          change w i * ketInner w v = 0
          rw [hwv, mul_zero]
        rw [hPv, sub_zero]
      refine ⟨v, hv_norm, ?_⟩
      rw [hW₁Zv, hv_norm]

/-! ## Section 3: Quantum-walk POVMs `W` and `Z`, Eqs. (27)–(45), Theorem 3, and Corollary 3.1 -/

/-- Rank-1 projector `W₀ = |w₀⟩⟨w₀|` on `Fin 2 × Fin P` (Eq. (27)). -/
def qwProjW0 {P : ℕ} (w₀ : Fin 2 × Fin P → ℂ) : HermitianMat (Fin 2 × Fin P) ℂ :=
  ⟨Matrix.vecMulVec w₀ (star w₀), by
    ext i j
    simp [Matrix.star_apply, Matrix.vecMulVec_apply, mul_comm]⟩

/-- Complementary projector `W₁ = I - |w₀⟩⟨w₀|` on `Fin 2 × Fin P` (Eq. (27)). -/
def qwProjW1 {P : ℕ} (w₀ : Fin 2 × Fin P → ℂ) : HermitianMat (Fin 2 × Fin P) ℂ :=
  1 - qwProjW0 w₀

/-- Position projector `Z_b = I_C ⊗ |b⟩⟨b|` on `Fin 2 × Fin P` (Eq. (28)). -/
def qwProjZ {P : ℕ} (b : Fin P) : HermitianMat (Fin 2 × Fin P) ℂ :=
  ⟨Matrix.of fun i j => if i.1 = j.1 ∧ i.2 = b ∧ j.2 = b then 1 else 0, by
    ext i j
    simp only [Matrix.star_apply, Matrix.of_apply]
    by_cases h : i.1 = j.1 ∧ i.2 = b ∧ j.2 = b
    · have h' : j.1 = i.1 ∧ j.2 = b ∧ i.2 = b := ⟨h.1.symm, h.2.2, h.2.1⟩
      have h1 : (if j.1 = i.1 ∧ j.2 = b ∧ i.2 = b then (1 : ℂ) else 0) = 1 := by simp [h']
      have h2 : (if i.1 = j.1 ∧ i.2 = b ∧ j.2 = b then (1 : ℂ) else 0) = 1 := by simp [h]
      rw [h1, h2, star_one]
    · have h' : ¬ (j.1 = i.1 ∧ j.2 = b ∧ i.2 = b) := fun hh => h ⟨hh.1.symm, hh.2.2, hh.2.1⟩
      have h1 : (if j.1 = i.1 ∧ j.2 = b ∧ i.2 = b then (1 : ℂ) else 0) = 0 := by simp [h']
      have h2 : (if i.1 = j.1 ∧ i.2 = b ∧ j.2 = b then (1 : ℂ) else 0) = 0 := by simp [h]
      rw [h1, h2, star_zero]⟩

private lemma qwProjW0_mat {P : ℕ} (w₀ : Fin 2 × Fin P → ℂ) :
    (qwProjW0 w₀).mat = Matrix.vecMulVec w₀ (star w₀) := rfl

private lemma qwProjZ_mat {P : ℕ} (b : Fin P) :
    (qwProjZ b).mat = Matrix.of fun i j => if i.1 = j.1 ∧ i.2 = b ∧ j.2 = b then 1 else 0 := rfl

/-- Idempotence of `W₀`, `W₁`, and `Z_b`, establishing `√W_a = W_a` and `√Z_b = Z_b`. -/
theorem qwProj_idem_and_sqrt {P : ℕ} (w₀ : Fin 2 × Fin P → ℂ) (hw : vecNormSq w₀ = 1)
    (b : Fin P) :
    ((qwProjW0 w₀).mat * (qwProjW0 w₀).mat = (qwProjW0 w₀).mat ∧
      0 ≤ qwProjW0 w₀ ∧ (qwProjW0 w₀).sqrt = qwProjW0 w₀) ∧
    ((qwProjW1 w₀).mat * (qwProjW1 w₀).mat = (qwProjW1 w₀).mat ∧
      0 ≤ qwProjW1 w₀ ∧ (qwProjW1 w₀).sqrt = qwProjW1 w₀) ∧
    ((qwProjZ b).mat * (qwProjZ b).mat = (qwProjZ b).mat ∧
      0 ≤ qwProjZ b ∧ (qwProjZ b).sqrt = qwProjZ b) := by
  have hW0_idem : (qwProjW0 w₀).mat * (qwProjW0 w₀).mat = (qwProjW0 w₀).mat := by
    rw [qwProjW0_mat]
    ext i j
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have h1 : ∀ k, w₀ i * star (w₀ k) * (w₀ k * star (w₀ j)) =
        (w₀ i * star (w₀ j)) * (star (w₀ k) * w₀ k) := fun _ => by ring
    simp_rw [h1, ← Finset.mul_sum]
    have hself : ∑ k, star (w₀ k) * w₀ k = 1 := by
      change ketInner w₀ w₀ = 1; rw [ketInner_self, hw, Complex.ofReal_one]
    rw [hself, mul_one]
  have hW1_idem : (qwProjW1 w₀).mat * (qwProjW1 w₀).mat = (qwProjW1 w₀).mat := by
    change (1 - (qwProjW0 w₀).mat) * (1 - (qwProjW0 w₀).mat) = 1 - (qwProjW0 w₀).mat
    simp only [Matrix.sub_mul, Matrix.mul_sub, one_mul, mul_one, hW0_idem]
    abel
  have hZ_idem : (qwProjZ b).mat * (qwProjZ b).mat = (qwProjZ b).mat := by
    rw [qwProjZ_mat]
    ext ⟨c₁, p₁⟩ ⟨c₂, p₂⟩
    simp only [Matrix.mul_apply, Matrix.of_apply, Fintype.sum_prod_type]
    have hstep : ∀ c : Fin 2,
        (∑ p : Fin P, (if c₁ = c ∧ p₁ = b ∧ p = b then (1 : ℂ) else 0) *
          (if c = c₂ ∧ p = b ∧ p₂ = b then (1 : ℂ) else 0)) =
        if c = c₁ then (if c₁ = c₂ ∧ p₁ = b ∧ p₂ = b then 1 else 0) else 0 := by
      intro c
      have hp : ∀ p : Fin P,
          (if c₁ = c ∧ p₁ = b ∧ p = b then (1 : ℂ) else 0) *
            (if c = c₂ ∧ p = b ∧ p₂ = b then (1 : ℂ) else 0) =
          if p = b then (if c = c₁ then (if c₁ = c₂ ∧ p₁ = b ∧ p₂ = b then 1 else 0) else 0) else 0 := by
        intro p
        by_cases hpb : p = b
        · subst hpb
          by_cases hcc : c = c₁
          · subst hcc
            by_cases hfull : c = c₂ ∧ p₁ = p ∧ p₂ = p
            · simp [hfull]
            · simp only [↓reduceIte, true_and, hfull]
              split_ifs with h1 h2
              · exact absurd ⟨h2.1, h1.1, h2.2⟩ hfull
              · simp
              · simp
              · simp
          · have hcc' : c₁ ≠ c := Ne.symm hcc
            simp [hcc, hcc']
        · simp [hpb]
      simp_rw [hp]; simp
    simp_rw [hstep]; simp
  obtain ⟨h0nn, h0sq⟩ := proj_nonneg_and_sqrt (qwProjW0 w₀) hW0_idem
  obtain ⟨h1nn, h1sq⟩ := proj_nonneg_and_sqrt (qwProjW1 w₀) hW1_idem
  obtain ⟨hZnn, hZsq⟩ := proj_nonneg_and_sqrt (qwProjZ b) hZ_idem
  exact ⟨⟨hW0_idem, h0nn, h0sq⟩, ⟨hW1_idem, h1nn, h1sq⟩, ⟨hZ_idem, hZnn, hZsq⟩⟩

/-- Quantum-walk binary POVM `W = {|w₀⟩⟨w₀|, I - |w₀⟩⟨w₀|}` (Eq. (27)). -/
def qwPOVM_W {P : ℕ} (hP : 0 < P) (w₀ : Fin 2 × Fin P → ℂ) (hw : vecNormSq w₀ = 1) :
    POVM (Fin 2) (Fin 2 × Fin P) where
  mats a := if a = 0 then qwProjW0 w₀ else qwProjW1 w₀
  nonneg a := by
    have h := qwProj_idem_and_sqrt w₀ hw ⟨0, hP⟩
    split_ifs
    · exact h.1.2.1
    · exact h.2.1.2.1
  normalized := by
    rw [Fin.sum_univ_two]
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp only [↓reduceIte, h10, qwProjW1, add_sub_cancel]

/-- Position measurement POVM `Z = {I_C ⊗ |b⟩⟨b|}_{b=0}^{P-1}` (Eq. (28)). -/
def qwPOVM_Z (P : ℕ) (w₀ : Fin 2 × Fin P → ℂ) (hw : vecNormSq w₀ = 1) :
    POVM (Fin P) (Fin 2 × Fin P) where
  mats b := qwProjZ b
  nonneg b := (qwProj_idem_and_sqrt w₀ hw b).2.2.2.1
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum]
    simp_rw [qwProjZ_mat]
    ext ⟨c₁, p₁⟩ ⟨c₂, p₂⟩
    simp only [Matrix.sum_apply, Matrix.of_apply, HermitianMat.mat_one, Matrix.one_apply,
      Prod.mk.injEq]
    have ht : ∀ b : Fin P,
        (if c₁ = c₂ ∧ p₁ = b ∧ p₂ = b then (1 : ℂ) else 0) =
        if b = p₁ then (if c₁ = c₂ ∧ p₁ = p₂ then 1 else 0) else 0 := by
      intro b
      by_cases hbp : b = p₁
      · subst hbp
        by_cases h12 : c₁ = c₂ ∧ b = p₂
        · simp [h12]
        · have h12' : ¬ (c₁ = c₂ ∧ p₂ = b) := fun h => h12 ⟨h.1, h.2.symm⟩
          simp [h12, h12']
      · have hbp' : p₁ ≠ b := Ne.symm hbp
        simp [hbp, hbp']
    simp_rw [ht]; simp

/-- Position marginal probability `λ₀^(b) = ‖w₀(0, b)‖² + ‖w₀(1, b)‖²` (Eq. (36)). -/
def posProb {P : ℕ} (w₀ : Fin 2 × Fin P → ℂ) (b : Fin P) : ℝ :=
  ‖w₀ (0, b)‖ ^ 2 + ‖w₀ (1, b)‖ ^ 2

theorem posProb_props {P : ℕ} (w₀ : Fin 2 × Fin P → ℂ) (hw : vecNormSq w₀ = 1) :
    (∀ b, 0 ≤ posProb w₀ b) ∧ (∑ b : Fin P, posProb w₀ b = 1) ∧ (∀ b, posProb w₀ b ≤ 1) := by
  have hnn : ∀ b, 0 ≤ posProb w₀ b := fun b => add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hsum : ∑ b : Fin P, posProb w₀ b = 1 := by
    unfold posProb
    rw [Finset.sum_add_distrib]
    have htot : vecNormSq w₀ = (∑ b : Fin P, ‖w₀ (0, b)‖ ^ 2) + ∑ b : Fin P, ‖w₀ (1, b)‖ ^ 2 := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    linarith [hw]
  have hle : ∀ b, posProb w₀ b ≤ 1 := fun b => by
    rw [← hsum]
    exact Finset.single_le_sum (fun b' _ => hnn b') (Finset.mem_univ b)
  exact ⟨hnn, hsum, hle⟩

/-- **Eqs. (34)–(36)**: Explicit Gram matrix `(W₀ Z_b)ᴴ (W₀ Z_b)` and its exact squared operator
norm `‖√W₀ √Z_b‖_op² = λ₀^(b) = ‖α_b‖² + ‖β_b‖²`. -/
theorem eq34_36_A_gram_and_opNormSq {P : ℕ} (w₀ : Fin 2 × Fin P → ℂ) (hw : vecNormSq w₀ = 1)
    (b : Fin P) :
    let Ab := (qwProjW0 w₀).mat * (qwProjZ b).mat
    (∀ i j : Fin 2 × Fin P,
      (Abᴴ * Ab) i j = if i.2 = b ∧ j.2 = b then w₀ i * star (w₀ j) else 0) ∧
    opNormSq Ab = posProb w₀ b := by
  intro Ab
  have hgram : ∀ i j : Fin 2 × Fin P,
      (Abᴴ * Ab) i j = if i.2 = b ∧ j.2 = b then w₀ i * star (w₀ j) else 0 := by
    intro i j
    have hZ_idem := (qwProj_idem_and_sqrt w₀ hw b).2.2.1
    have hW0_idem := (qwProj_idem_and_sqrt w₀ hw b).1.1
    have hsimp : Abᴴ * Ab = (qwProjZ b).mat * (qwProjW0 w₀).mat * (qwProjZ b).mat := by
      simp only [Ab, Matrix.conjTranspose_mul, (qwProjZ b).H.eq, (qwProjW0 w₀).H.eq]
      calc (qwProjZ b).mat * (qwProjW0 w₀).mat * ((qwProjW0 w₀).mat * (qwProjZ b).mat)
          = (qwProjZ b).mat * ((qwProjW0 w₀).mat * (qwProjW0 w₀).mat) * (qwProjZ b).mat := by
            simp only [Matrix.mul_assoc]
        _ = (qwProjZ b).mat * (qwProjW0 w₀).mat * (qwProjZ b).mat := by rw [hW0_idem]
    rw [hsimp, qwProjZ_mat, qwProjW0_mat]
    simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    have ht1 : ∀ k : Fin 2 × Fin P,
        (∑ l : Fin 2 × Fin P,
          (if i.1 = l.1 ∧ i.2 = b ∧ l.2 = b then (1 : ℂ) else 0) * (w₀ l * star (w₀ k))) *
          (if k.1 = j.1 ∧ k.2 = b ∧ j.2 = b then (1 : ℂ) else 0) =
        if k = j then (if i.2 = b ∧ j.2 = b then w₀ i * star (w₀ j) else 0) else 0 := by
      intro k
      by_cases hkj : k = j
      · subst hkj
        by_cases hij : i.2 = b ∧ k.2 = b
        · simp only [hij, and_self, ↓reduceIte, mul_one]
          have hl : ∀ l : Fin 2 × Fin P,
              (if i.1 = l.1 ∧ l.2 = b then (1 : ℂ) else 0) * (w₀ l * star (w₀ k)) =
              if l = i then w₀ i * star (w₀ k) else 0 := by
            intro l
            by_cases hli : l = i
            · subst hli; simp [hij.1]
            · have hne : ¬ (i.1 = l.1 ∧ l.2 = b) := fun h =>
                hli (Prod.ext h.1.symm (h.2.trans hij.1.symm))
              simp [hli, hne]
          simp only [true_and]
          simp_rw [hl]; simp
        · simp only [↓reduceIte, hij]
          by_cases hkb : k.2 = b
          · have hib : i.2 ≠ b := fun h => hij ⟨h, hkb⟩
            simp [hib]
          · simp only [hkb, and_false, ↓reduceIte, mul_zero]
      · have hne : ¬ (k.1 = j.1 ∧ k.2 = b ∧ j.2 = b) := fun h =>
          hkj (Prod.ext h.1 (h.2.1.trans h.2.2.symm))
        simp [hkj, hne]
    simp_rw [ht1]; simp
  refine ⟨hgram, ?_⟩
  -- For any `v`, `‖Ab v‖² = v† (Abᴴ Ab) v = |⟨w₀_b | v⟩|² ≤ (‖α_b‖² + ‖β_b‖²) ‖v‖²`!
  let wb : Fin 2 × Fin P → ℂ := fun i => if i.2 = b then w₀ i else 0
  have hwb_norm : vecNormSq wb = posProb w₀ b := by
    unfold vecNormSq posProb
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hs : ∀ c : Fin 2, ∑ p : Fin P, ‖wb (c, p)‖ ^ 2 = ‖w₀ (c, b)‖ ^ 2 := by
      intro c
      have ht : ∀ p : Fin P, ‖wb (c, p)‖ ^ 2 = if p = b then ‖w₀ (c, b)‖ ^ 2 else 0 := by
        intro p; by_cases h : p = b <;> simp [wb, h]
      simp_rw [ht]; simp
    rw [hs 0, hs 1]
  have hAb_norm : ∀ v : Fin 2 × Fin P → ℂ, vecNormSq (Ab *ᵥ v) = ‖ketInner wb v‖ ^ 2 := by
    intro v
    have hdot : ketInner (Ab *ᵥ v) (Ab *ᵥ v) = star (ketInner wb v) * ketInner wb v := by
      calc ketInner (Ab *ᵥ v) (Ab *ᵥ v)
          = star (Ab *ᵥ v) ⬝ᵥ (Ab *ᵥ v) := rfl
        _ = (star v ᵥ* Abᴴ) ⬝ᵥ (Ab *ᵥ v) := by rw [Matrix.star_mulVec]
        _ = star v ⬝ᵥ (Abᴴ *ᵥ (Ab *ᵥ v)) := by rw [← Matrix.dotProduct_mulVec]
        _ = star v ⬝ᵥ ((Abᴴ * Ab) *ᵥ v) := by rw [Matrix.mulVec_mulVec]
        _ = ∑ i, ∑ j, star (v i) * (wb i * star (wb j)) * v j := by
          simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hgram i j]
          dsimp only [wb]
          by_cases hi : i.2 = b <;> by_cases hj : j.2 = b <;> simp [hi, hj, mul_assoc]
        _ = (∑ i, star (v i) * wb i) * (∑ j, star (wb j) * v j) := by
          rw [Finset.sum_mul_sum]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
        _ = star (ketInner wb v) * ketInner wb v := by
          congr 1
          simp only [ketInner, star_sum, star_mul', star_star, mul_comm]
    have hre := congrArg Complex.re hdot
    rw [ketInner_self, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re, Complex.ofReal_re] at hre
    exact hre
  apply opNormSq_eq_of_bounds
  · intro v hv1
    rw [hAb_norm v]
    -- Cauchy-Schwarz: `‖ketInner wb v‖² ≤ vecNormSq wb * vecNormSq v`!
    have hcs : ‖ketInner wb v‖ ^ 2 ≤ vecNormSq wb * vecNormSq v := by
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (s := Finset.univ)
        (f := fun i : Fin 2 × Fin P => ‖wb i‖) (g := fun i => ‖v i‖)
      have htri : ‖ketInner wb v‖ ≤ ∑ i : Fin 2 × Fin P, ‖wb i‖ * ‖v i‖ := by
        unfold ketInner
        calc ‖∑ i, star (wb i) * v i‖ ≤ ∑ i, ‖star (wb i) * v i‖ := norm_sum_le _ _
          _ = ∑ i, ‖wb i‖ * ‖v i‖ := by
            refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
      have hsq_le : ‖ketInner wb v‖ ^ 2 ≤ (∑ i, ‖wb i‖ * ‖v i‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      exact hsq_le.trans h1
    rw [hwb_norm, hv1, mul_one] at hcs
    exact hcs
  · by_cases h0 : posProb w₀ b = 0
    · refine ⟨Pi.single (0, b) 1, by
        unfold vecNormSq
        have ht : ∀ i : Fin 2 × Fin P, ‖(Pi.single (0, b) (1 : ℂ) : Fin 2 × Fin P → ℂ) i‖ ^ 2 =
            if i = (0, b) then 1 else 0 := by
          intro i; by_cases hi : i = (0, b) <;> simp [hi]
        simp_rw [ht]; simp, ?_⟩
      rw [hAb_norm, h0]
      have hwb0 : wb = 0 := by
        have hsq : vecNormSq wb = 0 := by rw [hwb_norm, h0]
        have heach := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg ‖wb i‖)).mp hsq
        funext i; exact norm_eq_zero.mp (sq_eq_zero_iff.mp (heach i (Finset.mem_univ i)))
      simp [ketInner, hwb0]
    · have hpos : 0 < posProb w₀ b :=
        lt_of_le_of_ne ((posProb_props w₀ hw).1 b) (Ne.symm h0)
      set r := Real.sqrt (posProb w₀ b)
      have hr : 0 < r := Real.sqrt_pos.mpr hpos
      let v : Fin 2 × Fin P → ℂ := fun i => (r⁻¹ : ℂ) * wb i
      have hv1 : vecNormSq v = 1 := by
        unfold vecNormSq
        have ht : ∀ i, ‖v i‖ ^ 2 = (r ^ 2)⁻¹ * ‖wb i‖ ^ 2 := by
          intro i
          simp only [v, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hr.le]
          ring
        simp_rw [ht, ← Finset.mul_sum]
        change (r ^ 2)⁻¹ * vecNormSq wb = 1
        rw [hwb_norm, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
      refine ⟨v, hv1, ?_⟩
      rw [hAb_norm]
      have hk : ketInner wb v = (r : ℂ) := by
        unfold ketInner
        have ht : ∀ i, star (wb i) * v i = (r⁻¹ : ℂ) * (star (wb i) * wb i) := fun _ => by
          simp only [v]; ring
        simp_rw [ht, ← Finset.mul_sum]
        change (r⁻¹ : ℂ) * ketInner wb wb = (r : ℂ)
        rw [ketInner_self, hwb_norm, ← Real.sq_sqrt hpos.le]
        rw [← Complex.ofReal_inv, ← Complex.ofReal_mul]
        congr 1
        dsimp only [r]
        field_simp [hr.ne']
      rw [hk, Complex.norm_real, Real.norm_of_nonneg hr.le, Real.sq_sqrt hpos.le]

/-- **Eqs. (39)–(45)**: Explicit Gram matrix `(W₁ Z_b)ᴴ (W₁ Z_b)`, its exact eigenvalues
`{1, 1 - λ₀^(b)}` on the 2-dimensional coin block at position `b`, and exact squared operator norm
`‖√W₁ √Z_b‖_op² = 1`. -/
theorem eq39_45_B_gram_eigenvalues_and_opNormSq {P : ℕ} (w₀ : Fin 2 × Fin P → ℂ)
    (hw : vecNormSq w₀ = 1) (b : Fin P) :
    let Bb := (qwProjW1 w₀).mat * (qwProjZ b).mat
    (∀ i j : Fin 2 × Fin P,
      (Bbᴴ * Bb) i j =
        (if i.1 = j.1 ∧ i.2 = b ∧ j.2 = b then (1 : ℂ) else 0) -
        (if i.2 = b ∧ j.2 = b then w₀ i * star (w₀ j) else 0)) ∧
    (∃ v₁ v₂ : Fin 2 × Fin P → ℂ,
      vecNormSq v₁ = 1 ∧
      (Bbᴴ * Bb) *ᵥ v₁ = v₁ ∧
      (Bbᴴ * Bb) *ᵥ v₂ = ((1 - posProb w₀ b : ℝ) : ℂ) • v₂ ∧
      ketInner v₁ v₂ = 0 ∧
      (0 < posProb w₀ b → vecNormSq v₂ = 1)) ∧
    opNormSq Bb = 1 := by
  intro Bb
  have hZ_idem := (qwProj_idem_and_sqrt w₀ hw b).2.2.1
  have hW1_idem := (qwProj_idem_and_sqrt w₀ hw b).2.1.1
  have hA_gram := (eq34_36_A_gram_and_opNormSq w₀ hw b).1
  have hgram : ∀ i j : Fin 2 × Fin P,
      (Bbᴴ * Bb) i j =
        (if i.1 = j.1 ∧ i.2 = b ∧ j.2 = b then (1 : ℂ) else 0) -
        (if i.2 = b ∧ j.2 = b then w₀ i * star (w₀ j) else 0) := by
    intro i j
    have hsimp : Bbᴴ * Bb = (qwProjZ b).mat - ((qwProjW0 w₀).mat * (qwProjZ b).mat)ᴴ *
        ((qwProjW0 w₀).mat * (qwProjZ b).mat) := by
      have h1 : Bbᴴ * Bb = (qwProjZ b).mat * (qwProjW1 w₀).mat * (qwProjZ b).mat := by
        simp only [Bb, Matrix.conjTranspose_mul, (qwProjZ b).H.eq, (qwProjW1 w₀).H.eq]
        calc (qwProjZ b).mat * (qwProjW1 w₀).mat * ((qwProjW1 w₀).mat * (qwProjZ b).mat)
            = (qwProjZ b).mat * ((qwProjW1 w₀).mat * (qwProjW1 w₀).mat) * (qwProjZ b).mat := by
              simp only [Matrix.mul_assoc]
          _ = (qwProjZ b).mat * (qwProjW1 w₀).mat * (qwProjZ b).mat := by rw [hW1_idem]
      have h2 : ((qwProjW0 w₀).mat * (qwProjZ b).mat)ᴴ * ((qwProjW0 w₀).mat * (qwProjZ b).mat) =
          (qwProjZ b).mat * (qwProjW0 w₀).mat * (qwProjZ b).mat := by
        have hW0_idem := (qwProj_idem_and_sqrt w₀ hw b).1.1
        simp only [Matrix.conjTranspose_mul, (qwProjZ b).H.eq, (qwProjW0 w₀).H.eq]
        calc (qwProjZ b).mat * (qwProjW0 w₀).mat * ((qwProjW0 w₀).mat * (qwProjZ b).mat)
            = (qwProjZ b).mat * ((qwProjW0 w₀).mat * (qwProjW0 w₀).mat) * (qwProjZ b).mat := by
              simp only [Matrix.mul_assoc]
          _ = (qwProjZ b).mat * (qwProjW0 w₀).mat * (qwProjZ b).mat := by rw [hW0_idem]
      rw [h1, h2]
      have hW1_def : (qwProjW1 w₀).mat = 1 - (qwProjW0 w₀).mat := rfl
      rw [hW1_def, Matrix.mul_sub, mul_one, Matrix.sub_mul, hZ_idem]
    rw [hsimp, Matrix.sub_apply, hA_gram i j]
    rfl
  -- Two orthonormal coin basis vectors `|0, b⟩, |1, b⟩` in `range(Z_b)`
  let e0 : Fin 2 × Fin P → ℂ := Pi.single (0, b) 1
  let e1 : Fin 2 × Fin P → ℂ := Pi.single (1, b) 1
  have he0_norm : vecNormSq e0 = 1 := by
    unfold vecNormSq
    have ht : ∀ i : Fin 2 × Fin P, ‖e0 i‖ ^ 2 = if i = (0, b) then 1 else 0 := by
      intro i; by_cases hi : i = (0, b) <;> simp [e0, hi]
    simp_rw [ht]; simp
  have he1_norm : vecNormSq e1 = 1 := by
    unfold vecNormSq
    have ht : ∀ i : Fin 2 × Fin P, ‖e1 i‖ ^ 2 = if i = (1, b) then 1 else 0 := by
      intro i; by_cases hi : i = (1, b) <;> simp [e1, hi]
    simp_rw [ht]; simp
  have he01_orth : ketInner e0 e1 = 0 := by
    unfold ketInner
    refine Finset.sum_eq_zero fun i _ => ?_
    by_cases h0 : i = (0, b)
    · subst h0; simp [e1]
    · simp [e0, h0]
  have hZe0 : (qwProjZ b).mat *ᵥ e0 = e0 := by
    rw [qwProjZ_mat]
    funext ⟨c, p⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, e0]
    have ht : ∀ k : Fin 2 × Fin P,
        (if c = k.1 ∧ p = b ∧ k.2 = b then (1 : ℂ) else 0) *
          (Pi.single (0, b) (1 : ℂ) : Fin 2 × Fin P → ℂ) k =
        if k = (0, b) then (if (c, p) = (0, b) then 1 else 0) else 0 := by
      intro k
      by_cases hk : k = (0, b)
      · subst hk
        by_cases hcp : (c, p) = (0, b)
        · cases hcp; simp
        · have hne : ¬ (c = 0 ∧ p = b) := fun h => hcp (Prod.ext h.1 h.2)
          simp [hcp, hne]
      · simp [hk]
    simp_rw [ht]
    simp [Pi.single_apply]
  have hZe1 : (qwProjZ b).mat *ᵥ e1 = e1 := by
    rw [qwProjZ_mat]
    funext ⟨c, p⟩
    simp only [Matrix.mulVec, dotProduct, Matrix.of_apply, e1]
    have ht : ∀ k : Fin 2 × Fin P,
        (if c = k.1 ∧ p = b ∧ k.2 = b then (1 : ℂ) else 0) *
          (Pi.single (1, b) (1 : ℂ) : Fin 2 × Fin P → ℂ) k =
        if k = (1, b) then (if (c, p) = (1, b) then 1 else 0) else 0 := by
      intro k
      by_cases hk : k = (1, b)
      · subst hk
        by_cases hcp : (c, p) = (1, b)
        · cases hcp; simp
        · have hne : ¬ (c = 1 ∧ p = b) := fun h => hcp (Prod.ext h.1 h.2)
          simp [hcp, hne]
      · simp [hk]
    simp_rw [ht]
    simp [Pi.single_apply]
  have hop1 : opNormSq Bb = 1 :=
    rankOneComp_proj_opNormSq_eq_one w₀ hw (qwProjZ b).mat (qwProjZ b).H hZ_idem
      e0 e1 he0_norm he1_norm he01_orth hZe0 hZe1
  -- Explicit eigenvectors `v₁` (eigenvalue `1`) and `v₂` (eigenvalue `1 - λ₀^(b)`), Eq. (44)!
  refine ⟨hgram, ?_, hop1⟩
  set α : ℂ := w₀ (0, b)
  set β : ℂ := w₀ (1, b)
  by_cases h0 : posProb w₀ b = 0
  · have hα0 : α = 0 := by
      have hle : ‖α‖ ^ 2 ≤ 0 := by unfold posProb at h0; linarith [sq_nonneg ‖β‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    have hβ0 : β = 0 := by
      have hle : ‖β‖ ^ 2 ≤ 0 := by unfold posProb at h0; linarith [sq_nonneg ‖α‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hle (sq_nonneg _)))
    refine ⟨e0, e1, he0_norm, ?_, ?_, he01_orth, fun hlt => (lt_irrefl 0 (h0 ▸ hlt)).elim⟩
    · funext ⟨c, p⟩
      simp only [Matrix.mulVec, dotProduct, hgram]
      have ht : ∀ j : Fin 2 × Fin P,
          ((if c = j.1 ∧ p = b ∧ j.2 = b then (1 : ℂ) else 0) -
           (if p = b ∧ j.2 = b then w₀ (c, p) * star (w₀ j) else 0)) * e0 j =
          if j = (0, b) then e0 (c, p) else 0 := by
        intro j
        by_cases hj : j = (0, b)
        · subst hj
          have hw0 : w₀ (0, b) = 0 := hα0
          by_cases hcp : (c, p) = (0, b)
          · cases hcp; simp [e0, hw0]
          · have hne : ¬ (c = 0 ∧ p = b) := fun h => hcp (Prod.ext h.1 h.2)
            simp [e0, hcp, hne, hw0]
        · simp [e0, hj]
      simp_rw [ht]; simp
    · rw [h0, sub_zero, Complex.ofReal_one, one_smul]
      funext ⟨c, p⟩
      simp only [Matrix.mulVec, dotProduct, hgram]
      have ht : ∀ j : Fin 2 × Fin P,
          ((if c = j.1 ∧ p = b ∧ j.2 = b then (1 : ℂ) else 0) -
           (if p = b ∧ j.2 = b then w₀ (c, p) * star (w₀ j) else 0)) * e1 j =
          if j = (1, b) then e1 (c, p) else 0 := by
        intro j
        by_cases hj : j = (1, b)
        · subst hj
          have hw1 : w₀ (1, b) = 0 := hβ0
          by_cases hcp : (c, p) = (1, b)
          · cases hcp; simp [e1, hw1]
          · have hne : ¬ (c = 1 ∧ p = b) := fun h => hcp (Prod.ext h.1 h.2)
            simp [e1, hcp, hne, hw1]
        · simp [e1, hj]
      simp_rw [ht]; simp
  · have hpos : 0 < posProb w₀ b := lt_of_le_of_ne ((posProb_props w₀ hw).1 b) (Ne.symm h0)
    set r : ℝ := Real.sqrt (posProb w₀ b)
    have hr : 0 < r := Real.sqrt_pos.mpr hpos
    -- `v₁ = r⁻¹ (star β |0, b⟩ - star α |1, b⟩)` (eigenvalue `1`),
    -- `v₂ = r⁻¹ (α |0, b⟩ + β |1, b⟩)` (eigenvalue `1 - posProb w₀ b`).
    let v₁ : Fin 2 × Fin P → ℂ := fun i =>
      if i.2 = b then (r⁻¹ : ℂ) * (if i.1 = 0 then star β else -star α) else 0
    let v₂ : Fin 2 × Fin P → ℂ := fun i =>
      if i.2 = b then (r⁻¹ : ℂ) * w₀ i else 0
    have hv1_norm : vecNormSq v₁ = 1 := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0s : ∑ p : Fin P, ‖v₁ (0, p)‖ ^ 2 = (r ^ 2)⁻¹ * ‖β‖ ^ 2 := by
        have ht : ∀ p : Fin P, ‖v₁ (0, p)‖ ^ 2 = if p = b then (r ^ 2)⁻¹ * ‖β‖ ^ 2 else 0 := by
          intro p; by_cases hp : p = b
          · subst hp
            simp only [v₁, ↓reduceIte, norm_mul, norm_inv, norm_star, Complex.norm_real,
              Real.norm_of_nonneg hr.le]; ring
          · simp [v₁, hp]
        simp_rw [ht]; simp
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h1s : ∑ p : Fin P, ‖v₁ (1, p)‖ ^ 2 = (r ^ 2)⁻¹ * ‖α‖ ^ 2 := by
        have ht : ∀ p : Fin P, ‖v₁ (1, p)‖ ^ 2 = if p = b then (r ^ 2)⁻¹ * ‖α‖ ^ 2 else 0 := by
          intro p; by_cases hp : p = b
          · subst hp
            simp only [v₁, ↓reduceIte, h10, norm_mul, norm_inv, norm_neg, norm_star,
              Complex.norm_real, Real.norm_of_nonneg hr.le]; ring
          · simp [v₁, hp]
        simp_rw [ht]; simp
      rw [h0s, h1s, ← mul_add, add_comm (‖β‖ ^ 2)]
      change (r ^ 2)⁻¹ * posProb w₀ b = 1
      rw [Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hv2_norm : vecNormSq v₂ = 1 := by
      unfold vecNormSq
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0s : ∑ p : Fin P, ‖v₂ (0, p)‖ ^ 2 = (r ^ 2)⁻¹ * ‖α‖ ^ 2 := by
        have ht : ∀ p : Fin P, ‖v₂ (0, p)‖ ^ 2 = if p = b then (r ^ 2)⁻¹ * ‖α‖ ^ 2 else 0 := by
          intro p; by_cases hp : p = b
          · subst hp
            simp only [v₂, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hr.le, α]; ring
          · simp [v₂, hp]
        simp_rw [ht]; simp
      have h1s : ∑ p : Fin P, ‖v₂ (1, p)‖ ^ 2 = (r ^ 2)⁻¹ * ‖β‖ ^ 2 := by
        have ht : ∀ p : Fin P, ‖v₂ (1, p)‖ ^ 2 = if p = b then (r ^ 2)⁻¹ * ‖β‖ ^ 2 else 0 := by
          intro p; by_cases hp : p = b
          · subst hp
            simp only [v₂, ↓reduceIte, norm_mul, norm_inv, Complex.norm_real,
              Real.norm_of_nonneg hr.le, β]; ring
          · simp [v₂, hp]
        simp_rw [ht]; simp
      rw [h0s, h1s, ← mul_add]
      change (r ^ 2)⁻¹ * posProb w₀ b = 1
      rw [Real.sq_sqrt hpos.le, inv_mul_cancel₀ hpos.ne']
    have hv12_orth : ketInner v₁ v₂ = 0 := by
      unfold ketInner
      rw [Fintype.sum_prod_type, Fin.sum_univ_two]
      have h10 : (1 : Fin 2) ≠ 0 := by decide
      have h0s : ∑ p : Fin P, star (v₁ (0, p)) * v₂ (0, p) = ((r ^ 2)⁻¹ : ℂ) * (β * α) := by
        have ht : ∀ p : Fin P, star (v₁ (0, p)) * v₂ (0, p) =
            if p = b then ((r ^ 2)⁻¹ : ℂ) * (β * α) else 0 := by
          intro p; by_cases hp : p = b
          · subst hp
            simp only [v₁, v₂, ↓reduceIte, star_mul', Complex.star_def, map_inv₀,
              Complex.conj_ofReal, starRingEnd_self_apply, α, β]
            ring
          · simp [v₁, v₂, hp]
        simp_rw [ht]; simp
      have h1s : ∑ p : Fin P, star (v₁ (1, p)) * v₂ (1, p) = -(((r ^ 2)⁻¹ : ℂ) * (β * α)) := by
        have ht : ∀ p : Fin P, star (v₁ (1, p)) * v₂ (1, p) =
            if p = b then -(((r ^ 2)⁻¹ : ℂ) * (β * α)) else 0 := by
          intro p; by_cases hp : p = b
          · subst hp
            simp only [v₁, v₂, ↓reduceIte, h10, star_mul', star_neg, Complex.star_def,
              map_inv₀, Complex.conj_ofReal, starRingEnd_self_apply, α, β]
            ring
          · simp [v₁, v₂, hp]
        simp_rw [ht]; simp
      rw [h0s, h1s, add_neg_cancel]
    have hmul_v1 : (Bbᴴ * Bb) *ᵥ v₁ = v₁ := by
      funext ⟨c, p⟩
      simp only [Matrix.mulVec, dotProduct, hgram]
      by_cases hp : p = b
      · subst hp
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        have hs0 : ∀ c' : Fin 2,
            (∑ p' : Fin P, ((if c = c' ∧ p = p ∧ p' = p then (1 : ℂ) else 0) -
              (if p = p ∧ p' = p then w₀ (c, p) * star (w₀ (c', p')) else 0)) * v₁ (c', p')) =
            ((if c = c' then (1 : ℂ) else 0) - w₀ (c, p) * star (w₀ (c', p))) * v₁ (c', p) := by
          intro c'
          have ht : ∀ p' : Fin P,
              ((if c = c' ∧ p = p ∧ p' = p then (1 : ℂ) else 0) -
                (if p = p ∧ p' = p then w₀ (c, p) * star (w₀ (c', p')) else 0)) * v₁ (c', p') =
              if p' = p then ((if c = c' then (1 : ℂ) else 0) -
                w₀ (c, p) * star (w₀ (c', p))) * v₁ (c', p) else 0 := by
            intro p'; by_cases hpp : p' = p
            · subst hpp; simp
            · simp [hpp]
          rw [Finset.sum_congr rfl fun p' _ => ht p']; simp
        rw [hs0 0, hs0 1]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        fin_cases c <;>
        · simp only [Fin.zero_eta, Fin.mk_one, h10, h01, ↓reduceIte, v₁, α, β]
          ring
      · simp only [hp, false_and, and_false, ↓reduceIte, sub_self, zero_mul, Finset.sum_const_zero,
          v₁]
    have hmul_v2 : (Bbᴴ * Bb) *ᵥ v₂ = ((1 - posProb w₀ b : ℝ) : ℂ) • v₂ := by
      funext ⟨c, p⟩
      simp only [Matrix.mulVec, dotProduct, hgram, Pi.smul_apply, smul_eq_mul]
      by_cases hp : p = b
      · subst hp
        rw [Fintype.sum_prod_type, Fin.sum_univ_two]
        have hs0 : ∀ c' : Fin 2,
            (∑ p' : Fin P, ((if c = c' ∧ p = p ∧ p' = p then (1 : ℂ) else 0) -
              (if p = p ∧ p' = p then w₀ (c, p) * star (w₀ (c', p')) else 0)) * v₂ (c', p')) =
            ((if c = c' then (1 : ℂ) else 0) - w₀ (c, p) * star (w₀ (c', p))) * v₂ (c', p) := by
          intro c'
          have ht : ∀ p' : Fin P,
              ((if c = c' ∧ p = p ∧ p' = p then (1 : ℂ) else 0) -
                (if p = p ∧ p' = p then w₀ (c, p) * star (w₀ (c', p')) else 0)) * v₂ (c', p') =
              if p' = p then ((if c = c' then (1 : ℂ) else 0) -
                w₀ (c, p) * star (w₀ (c', p))) * v₂ (c', p) else 0 := by
            intro p'; by_cases hpp : p' = p
            · subst hpp; simp
            · simp [hpp]
          rw [Finset.sum_congr rfl fun p' _ => ht p']; simp
        rw [hs0 0, hs0 1]
        have hα_sq : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have hβ_sq : star β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]
        have h10 : (1 : Fin 2) ≠ 0 := by decide
        have h01 : (0 : Fin 2) ≠ 1 := by decide
        fin_cases c <;>
        · simp only [Fin.zero_eta, Fin.mk_one, h10, h01, ↓reduceIte, v₂, posProb,
            Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_add]
          change ((_ - _ * star α) * ((r⁻¹ : ℂ) * α) + (_ - _ * star β) * ((r⁻¹ : ℂ) * β)) =
            (1 - (((‖α‖ ^ 2 : ℝ) : ℂ) + ((‖β‖ ^ 2 : ℝ) : ℂ))) * ((r⁻¹ : ℂ) * _)
          rw [← hα_sq, ← hβ_sq]
          ring
      · simp only [hp, false_and, and_false, ↓reduceIte, sub_self, zero_mul, Finset.sum_const_zero,
          v₂, mul_zero]
    exact ⟨v₁, v₂, hv1_norm, hmul_v1, hmul_v2, hv12_orth, fun _ => hv2_norm⟩

/-- Maximum overlap `δ₀(W, Z) = max_b ‖√W₀ √Z_b‖_op²` (Eq. (48)). -/
def delta0 {P : ℕ} (hP : 0 < P) (w₀ : Fin 2 × Fin P → ℂ) (hw : vecNormSq w₀ = 1) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩
    (fun b : Fin P => opNormSq (((qwPOVM_W hP w₀ hw).mats 0).sqrt.mat *
      ((qwPOVM_Z P w₀ hw).mats b).sqrt.mat))

/-- Maximum overlap `δ₁(W, Z) = max_b ‖√W₁ √Z_b‖_op²` (Eq. (49)). -/
def delta1 {P : ℕ} (hP : 0 < P) (w₀ : Fin 2 × Fin P → ℂ) (hw : vecNormSq w₀ = 1) : ℝ :=
  Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩
    (fun b : Fin P => opNormSq (((qwPOVM_W hP w₀ hw).mats 1).sqrt.mat *
      ((qwPOVM_Z P w₀ hw).mats b).sqrt.mat))

/-- POVM overlap `c(W, Z) = max_{a, b} ‖√W_a √Z_b‖_op² = max(δ₀, δ₁)` (Eqs. (20), (29)). -/
def povmOverlap {P : ℕ} (hP : 0 < P) (w₀ : Fin 2 × Fin P → ℂ) (hw : vecNormSq w₀ = 1) : ℝ :=
  max (delta0 hP w₀ hw) (delta1 hP w₀ hw)

/-- **Theorem 3 (Eq. (29) and Eqs. (48)–(49))**:
For any normalized quantum-walk state `|w₀⟩` on `ℂ² ⊗ ℂ^P` (`P ≥ 1`), the POVMs
`W = {|w₀⟩⟨w₀|, I - |w₀⟩⟨w₀|}` and `Z = {I_C ⊗ |b⟩⟨b|}_{b=0}^{P-1}` satisfy:
1. `δ₀(W, Z) = max_b λ₀^(b) ≤ 1`,
2. `δ₁(W, Z) = 1`,
3. `c(W, Z) = max_{a, b} ‖√W_a √Z_b‖_op² = 1`. -/
theorem theorem3_povm_overlap_eq_one {P : ℕ} (hP : 0 < P) (w₀ : Fin 2 × Fin P → ℂ)
    (hw : vecNormSq w₀ = 1) :
    delta0 hP w₀ hw =
      Finset.univ.sup' ⟨⟨0, hP⟩, Finset.mem_univ _⟩ (fun b : Fin P => posProb w₀ b) ∧
    delta0 hP w₀ hw ≤ 1 ∧
    delta1 hP w₀ hw = 1 ∧
    povmOverlap hP w₀ hw = 1 := by
  have hne : (Finset.univ : Finset (Fin P)).Nonempty := ⟨⟨0, hP⟩, Finset.mem_univ _⟩
  have hδ0 : delta0 hP w₀ hw =
      Finset.univ.sup' hne (fun b : Fin P => posProb w₀ b) := by
    unfold delta0
    refine Finset.sup'_congr hne rfl fun b _ => ?_
    have hsq := qwProj_idem_and_sqrt w₀ hw b
    simp only [qwPOVM_W, qwPOVM_Z, ↓reduceIte, hsq.1.2.2, hsq.2.2.2.2]
    exact (eq34_36_A_gram_and_opNormSq w₀ hw b).2
  have hδ0_le : delta0 hP w₀ hw ≤ 1 := by
    rw [hδ0]
    exact Finset.sup'_le _ _ fun b _ => (posProb_props w₀ hw).2.2 b
  have hδ1 : delta1 hP w₀ hw = 1 := by
    unfold delta1
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    have hconst : ∀ b : Fin P,
        opNormSq (((qwPOVM_W hP w₀ hw).mats 1).sqrt.mat *
          ((qwPOVM_Z P w₀ hw).mats b).sqrt.mat) = 1 := by
      intro b
      have hsq := qwProj_idem_and_sqrt w₀ hw b
      simp only [qwPOVM_W, qwPOVM_Z, h10, ↓reduceIte, hsq.2.1.2.2, hsq.2.2.2.2]
      exact (eq39_45_B_gram_eigenvalues_and_opNormSq w₀ hw b).2.2
    rw [Finset.sup'_congr hne rfl fun b _ => hconst b]
    exact Finset.sup'_const _ _
  have hc : povmOverlap hP w₀ hw = 1 := by
    unfold povmOverlap
    rw [hδ1, max_eq_right hδ0_le]
  exact ⟨hδ0, hδ0_le, hδ1, hc⟩

/-- **Corollary 3.1 (Eqs. (46)–(47))**:
Because `c(W, Z) = 1`, the standard entropic uncertainty lower bound `-log₂ c(W, Z)` vanishes
identically (`= 0`), and the resulting extractable random-bit length estimate
`n · (-log₂ c(W, Z)) - 2 n h(Q)` is always non-positive for any `n : ℕ` and `h(Q) ≥ 0`. -/
theorem corollary3_1_trivial_eur_bound {P : ℕ} (hP : 0 < P) (w₀ : Fin 2 × Fin P → ℂ)
    (hw : vecNormSq w₀ = 1) :
    -Real.logb 2 (povmOverlap hP w₀ hw) = 0 ∧
    ∀ (n : ℕ) (hQ : ℝ), 0 ≤ hQ →
      (n : ℝ) * (-Real.logb 2 (povmOverlap hP w₀ hw)) - 2 * (n : ℝ) * hQ ≤ 0 := by
  have hc : povmOverlap hP w₀ hw = 1 := (theorem3_povm_overlap_eq_one hP w₀ hw).2.2.2
  have hlog : -Real.logb 2 (povmOverlap hP w₀ hw) = 0 := by
    rw [hc, Real.logb_one, neg_zero]
  refine ⟨hlog, fun n hQ hhQ => ?_⟩
  rw [hlog, mul_zero, zero_sub]
  have hn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  nlinarith

end QatlibQuantumInformation.Papers.TrivialEUR23
