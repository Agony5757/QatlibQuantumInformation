module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Fintype.Perm
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
# Improved Unitary Uncertainty Relations (Hu & Jing 2022)

Formalization of:
  Xiaoli Hu and Naihuan Jing,
  "Improved unitary uncertainty relations",
  Quantum Information Processing 21, 52 (2022), arXiv:2201.08886v1.

## Main Results Formalized
1. **Bracket Cauchy–Schwarz Strengthening (Eq. 6)** (`bracket_cauchy_schwarz_eq6`):
   For nonnegative real vectors `x, y : Fin n → ℝ` and any index subset `S : Finset (Fin n)`,
   `(∑ i, x i * y i)² ≤ (√(∑_{i ∈ S} x_i²) √(∑_{i ∈ S} y_i²) + √(∑_{i ∉ S} x_i²) √(∑_{i ∉ S} y_i²))²
     ≤ (∑ i, x_i²)(∑ i, y_i²)`.
2. **Theorem 1 (Eq. 7)** (`theorem1_improved_uur_eq7`):
   For any pure state `ψ` and operators (in particular unitaries) `A, B`,
   `|⟨A† B⟩ - ⟨A†⟩⟨B⟩|² ≤ K_m ≤ K_m^v ≤ ΔA² ΔB²` for all `v ∈ [0, 1]` and `m`.
3. **Theorem 2 (Eqs. 8–10)** (`theorem2_perm_symm_uur_eq9`, `permMaxBound_symm`):
   Permutation-symmetrized bounds `K̃_m = max_{σ ∈ S_n} σ(K_m)` and `K̃ = max_m K̃_m` satisfy
   `K̃_m = K̃_{n - m}` and `|⟨A† B⟩ - ⟨A†⟩⟨B⟩|² ≤ K_m ≤ K̃_m ≤ K̃ ≤ ΔA² ΔB²`, as well as
   `K̃_m ≤ K̃_m^v ≤ ΔA² ΔB²` for `v ∈ [0, 1]`.
4. **Lemma 1 (Pure State Lemma, Sec. 3, Eqs. 11–17)** (`lemma1_pure_state_product_eq15`,
   `lemma1_pure_state_sum_eq16`):
   For any density matrix `ρ` (`ρ ≥ 0`, `Tr(ρ) = 1`) and any two operators `A, B`, there exist
   eigenstates `u, v` of `ρ` such that `ΔA_ρ² ΔB_ρ² ≥ ΔA_u² ΔB_u²` and
   `ΔA_ρ² + ΔB_ρ² ≥ ΔA_v² + ΔB_v²`.
   (Note: the paper's intermediate line Eq. (14) drops off-diagonal terms to `∑ λ_j² ΔA_{u_j}² ΔB_{u_j}²`,
   which cannot be bounded below by `min_j` since `∑ λ_j² < 1` for mixed states; our proof establishes
   Eq. (15) unconditionally via Cauchy–Schwarz `(∑ λ_j a_j)(∑ λ_k b_k) ≥ (∑ λ_j √(a_j b_j))²`.)
5. **Propositions 1–2 (Eqs. 23–24)** (`prop1_three_unitary_uur_eq23`,
   `prop2_three_unitary_perm_uur_eq24`):
   Three-unitary bounds `ΔA² ΔB² ΔC² ≥ (K_m^v (K_m^v)' (K_m^v)'')^(1/2) ≥ (K_m K_m' K_m'')^(1/2)`
   and `ΔA² ΔB² ΔC² ≥ (K̃_m K̃_m' K̃_m'')^(1/2)`.
6. **Theorem 3 (Eq. 25)** (`theorem3_multi_unitary_uur_eq25`,
   `theorem3_multi_unitary_perm_uur_eq25`):
   Multi-operator generalization for any `l ≥ 2` operators `A_1, …, A_l`:
   `(∏_{i < j} K_m^{ij})^(1 / (l - 1)) ≤ ∏_i Δ(A_i)²` and the same for `K̃_m^{ij}`.
-/

@[expose] public section

namespace QatlibQuantumInformation.Papers.ImprovedUUR22

open scoped BigOperators Matrix ComplexOrder

/-!
## Section 1: Bracket Cauchy–Schwarz Inequality (Eq. 6)
-/

/-- Squared Euclidean norm of a real vector restricted to a subset `S`. -/
def subNormSq {ι : Type*} [Fintype ι] (S : Finset ι) (x : ι → ℝ) : ℝ :=
  ∑ i ∈ S, (x i) ^ 2

theorem subNormSq_nonneg {ι : Type*} [Fintype ι] (S : Finset ι) (x : ι → ℝ) :
    0 ≤ subNormSq S x :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem subNormSq_add_compl {ι : Type*} [Fintype ι] [DecidableEq ι] (S : Finset ι) (x : ι → ℝ) :
    subNormSq S x + subNormSq Sᶜ x = ∑ i : ι, (x i) ^ 2 := by
  simp only [subNormSq]
  exact Finset.sum_add_sum_compl S (fun i => (x i) ^ 2)

/-- Bracket bound `K_S(x, y) = (‖x_S‖ ‖y_S‖ + ‖x_{Sᶜ}‖ ‖y_{Sᶜ}‖)²` associated with index subset `S`. -/
noncomputable def bracketBound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x y : ι → ℝ) : ℝ :=
  (Real.sqrt (subNormSq S x) * Real.sqrt (subNormSq S y) +
    Real.sqrt (subNormSq Sᶜ x) * Real.sqrt (subNormSq Sᶜ y)) ^ 2

theorem bracketBound_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x y : ι → ℝ) :
    0 ≤ bracketBound S x y :=
  sq_nonneg _

theorem bracketBound_compl {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x y : ι → ℝ) :
    bracketBound Sᶜ x y = bracketBound S x y := by
  simp only [bracketBound, compl_compl, add_comm]

/-- **Eq. (6) of Hu & Jing 2022 (Bracket Cauchy–Schwarz Strengthening)**:
For any real vectors `x, y : ι → ℝ` and subset `S`,
`(∑ i, |x i| |y i|)² ≤ bracketBound S x y ≤ (∑ i, x_i²)(∑ i, y_i²)`. -/
theorem bracket_cauchy_schwarz_eq6 {ι : Type*} [Fintype ι] [DecidableEq ι]
    (S : Finset ι) (x y : ι → ℝ) :
    (∑ i : ι, |x i| * |y i|) ^ 2 ≤ bracketBound S x y ∧
    bracketBound S x y ≤ (∑ i : ι, (x i) ^ 2) * (∑ i : ι, (y i) ^ 2) := by
  have hcs_sub : ∀ T : Finset ι,
      ∑ i ∈ T, |x i| * |y i| ≤ Real.sqrt (subNormSq T x) * Real.sqrt (subNormSq T y) := by
    intro T
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq T (fun i => |x i|) (fun i => |y i|)
    simp only [sq_abs] at hcs
    have hnn : 0 ≤ ∑ i ∈ T, |x i| * |y i| :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    rw [← Real.sqrt_mul (subNormSq_nonneg T x)]
    calc ∑ i ∈ T, |x i| * |y i|
        = Real.sqrt ((∑ i ∈ T, |x i| * |y i|) ^ 2) := (Real.sqrt_sq hnn).symm
      _ ≤ Real.sqrt (subNormSq T x * subNormSq T y) := Real.sqrt_le_sqrt hcs
  constructor
  · have hsum : ∑ i : ι, |x i| * |y i| =
        (∑ i ∈ S, |x i| * |y i|) + (∑ i ∈ Sᶜ, |x i| * |y i|) :=
      (Finset.sum_add_sum_compl S (fun i => |x i| * |y i|)).symm
    have hnn : 0 ≤ ∑ i : ι, |x i| * |y i| :=
      Finset.sum_nonneg fun i _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)
    have hle : ∑ i : ι, |x i| * |y i| ≤
        Real.sqrt (subNormSq S x) * Real.sqrt (subNormSq S y) +
          Real.sqrt (subNormSq Sᶜ x) * Real.sqrt (subNormSq Sᶜ y) := by
      rw [hsum]
      exact add_le_add (hcs_sub S) (hcs_sub Sᶜ)
    simpa only [bracketBound] using sq_le_sq' (by linarith) hle
  · -- Lagrange identity: `(a² + b²)(c² + d²) - (ac + bd)² = (ad - bc)² ≥ 0`.
    set a := Real.sqrt (subNormSq S x)
    set b := Real.sqrt (subNormSq Sᶜ x)
    set c := Real.sqrt (subNormSq S y)
    set d := Real.sqrt (subNormSq Sᶜ y)
    have ha : a ^ 2 = subNormSq S x := Real.sq_sqrt (subNormSq_nonneg S x)
    have hb : b ^ 2 = subNormSq Sᶜ x := Real.sq_sqrt (subNormSq_nonneg Sᶜ x)
    have hc : c ^ 2 = subNormSq S y := Real.sq_sqrt (subNormSq_nonneg S y)
    have hd : d ^ 2 = subNormSq Sᶜ y := Real.sq_sqrt (subNormSq_nonneg Sᶜ y)
    have hx : ∑ i : ι, (x i) ^ 2 = a ^ 2 + b ^ 2 := by
      rw [ha, hb, subNormSq_add_compl]
    have hy : ∑ i : ι, (y i) ^ 2 = c ^ 2 + d ^ 2 := by
      rw [hc, hd, subNormSq_add_compl]
    rw [hx, hy]
    change (a * c + b * d) ^ 2 ≤ (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)
    nlinarith [sq_nonneg (a * d - b * c)]

/-!
## Section 2: Pure-State Unitary Variance, Theorems 1 & 2 (Eqs. 3–10)
-/

/-- Normalized pure state vector `|ψ⟩ ∈ ℂ^n`. -/
structure PureState (n : ℕ) where
  vec : Fin n → ℂ
  norm_sq : ∑ i : Fin n, ‖vec i‖ ^ 2 = 1

/-- Pure-state expectation value `⟨ψ | A | ψ⟩`. -/
def pureExp {n : ℕ} (ψ : PureState n) (A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  dotProduct (star ψ.vec) (Matrix.mulVec A ψ.vec)

/-- Centered operator `δA = A - ⟨A⟩ I` for a pure state `ψ`. -/
def centeredPure {n : ℕ} (ψ : PureState n) (A : Matrix (Fin n) (Fin n) ℂ) :
    Matrix (Fin n) (Fin n) ℂ :=
  A - pureExp ψ A • (1 : Matrix (Fin n) (Fin n) ℂ)

/-- Coordinate vector `α = δA |ψ⟩` of `A` on `|ψ⟩`. -/
def deltaVec {n : ℕ} (ψ : PureState n) (A : Matrix (Fin n) (Fin n) ℂ) : Fin n → ℂ :=
  Matrix.mulVec (centeredPure ψ A) ψ.vec

/-- Real modulus vector `x_i = |(δA |ψ⟩)_i|` from Section 2. -/
noncomputable def deltaModVec {n : ℕ} (ψ : PureState n) (A : Matrix (Fin n) (Fin n) ℂ) :
    Fin n → ℝ :=
  fun i => ‖deltaVec ψ A i‖

/-- Pure-state operator variance `ΔA² = ⟨ψ | (δA)† (δA) | ψ⟩ = ∑_i |(δA |ψ⟩)_i|²` (Eq. 4). -/
noncomputable def pureVar {n : ℕ} (ψ : PureState n) (A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  ∑ i : Fin n, (deltaModVec ψ A i) ^ 2

theorem pureVar_nonneg {n : ℕ} (ψ : PureState n) (A : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ pureVar ψ A :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Exact covariance identity: `⟨ψ | (δA)† (δB) | ψ⟩ = ⟨A† B⟩ - ⟨A†⟩ ⟨B⟩`. -/
theorem deltaVec_inner_eq_cov {n : ℕ} (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    dotProduct (star (deltaVec ψ A)) (deltaVec ψ B) =
      pureExp ψ (Aᴴ * B) - pureExp ψ Aᴴ * pureExp ψ B := by
  have hnormC : dotProduct (star ψ.vec) ψ.vec = 1 := by
    have h1 : (∑ i : Fin n, ‖ψ.vec i‖ ^ 2 : ℂ) = 1 := by exact_mod_cast ψ.norm_sq
    rw [← h1]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => Complex.conj_mul' (ψ.vec i)
  have hAstar : star (pureExp ψ A) = pureExp ψ Aᴴ := by
    simp only [pureExp, dotProduct, Matrix.mulVec, Matrix.conjTranspose_apply,
      Pi.star_apply, RCLike.star_def, map_sum, map_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
      simp only [starRingEnd_self_apply]
      ring
  have hdelta : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      deltaVec ψ X = Matrix.mulVec X ψ.vec - pureExp ψ X • ψ.vec := fun X => by
    simp [deltaVec, centeredPure, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  rw [hdelta A, hdelta B, star_sub, star_smul, dotProduct_sub, sub_dotProduct, sub_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct,
    hnormC, smul_eq_mul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
    hAstar, mul_one]
  have hAB : dotProduct (star (Matrix.mulVec A ψ.vec)) (Matrix.mulVec B ψ.vec) =
      pureExp ψ (Aᴴ * B) := by
    simp only [pureExp, Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
  have hA1 : dotProduct (star (Matrix.mulVec A ψ.vec)) ψ.vec = pureExp ψ Aᴴ := by
    simp only [pureExp, Matrix.star_mulVec, Matrix.dotProduct_mulVec]
  rw [hAB, hA1]
  change pureExp ψ (Aᴴ * B) - pureExp ψ Aᴴ * pureExp ψ B -
      (pureExp ψ B * pureExp ψ Aᴴ - pureExp ψ B * pureExp ψ Aᴴ) =
    pureExp ψ (Aᴴ * B) - pureExp ψ Aᴴ * pureExp ψ B
  ring

/-- **Eq. (5) sharpened as inequality**: `|⟨A† B⟩ - ⟨A†⟩⟨B⟩|² ≤ (∑_i x_i y_i)²`. -/
theorem cov_norm_sq_le_dot_sq {n : ℕ} (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖pureExp ψ (Aᴴ * B) - pureExp ψ Aᴴ * pureExp ψ B‖ ^ 2 ≤
      (∑ i : Fin n, |deltaModVec ψ A i| * |deltaModVec ψ B i|) ^ 2 := by
  rw [← deltaVec_inner_eq_cov ψ A B]
  have hle : ‖dotProduct (star (deltaVec ψ A)) (deltaVec ψ B)‖ ≤
      ∑ i : Fin n, |deltaModVec ψ A i| * |deltaModVec ψ B i| := by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def, deltaModVec]
    calc ‖∑ i : Fin n, starRingEnd ℂ (deltaVec ψ A i) * deltaVec ψ B i‖
        ≤ ∑ i : Fin n, ‖starRingEnd ℂ (deltaVec ψ A i) * deltaVec ψ B i‖ := norm_sum_le _ _
      _ = ∑ i : Fin n, |‖deltaVec ψ A i‖| * |‖deltaVec ψ B i‖| := by
          refine Finset.sum_congr rfl fun i _ => by
            rw [norm_mul, Complex.norm_conj, abs_of_nonneg (norm_nonneg _),
              abs_of_nonneg (norm_nonneg _)]
  have hnn : 0 ≤ ‖dotProduct (star (deltaVec ψ A)) (deltaVec ψ B)‖ := norm_nonneg _
  exact sq_le_sq' (by linarith) hle

/-- First-`m` index subset `{i : Fin n | i.val < m}`. -/
def prefixSet (n m : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => i.val < m

/-- Bracket lower bound `K_m` from Theorem 1. -/
noncomputable def K_m {n : ℕ} (m : ℕ) (ψ : PureState n) (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  bracketBound (prefixSet n m) (deltaModVec ψ A) (deltaModVec ψ B)

/-- Convex interpolation bound `K_m^v = v K_m + (1 - v) ΔA² ΔB²` from Theorem 1. -/
noncomputable def K_m_v {n : ℕ} (m : ℕ) (v : ℝ) (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  v * K_m m ψ A B + (1 - v) * (pureVar ψ A * pureVar ψ B)

theorem K_m_nonneg {n : ℕ} (m : ℕ) (ψ : PureState n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    0 ≤ K_m m ψ A B :=
  bracketBound_nonneg (prefixSet n m) (deltaModVec ψ A) (deltaModVec ψ B)

theorem K_m_le_var_mul {n : ℕ} (m : ℕ) (ψ : PureState n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    K_m m ψ A B ≤ pureVar ψ A * pureVar ψ B :=
  (bracket_cauchy_schwarz_eq6 (prefixSet n m) (deltaModVec ψ A) (deltaModVec ψ B)).2

/-- **Theorem 1 (Eq. 7) of Hu & Jing 2022**:
For any `m : ℕ`, `v ∈ [0, 1]`, pure state `ψ`, and operators (in particular unitaries) `A, B`:
`|⟨A† B⟩ - ⟨A†⟩⟨B⟩|² ≤ K_m ≤ K_m^v ≤ ΔA² ΔB²`. -/
theorem theorem1_improved_uur_eq7 {n : ℕ} (m : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (ψ : PureState n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖pureExp ψ (Aᴴ * B) - pureExp ψ Aᴴ * pureExp ψ B‖ ^ 2 ≤ K_m m ψ A B ∧
    K_m m ψ A B ≤ K_m_v m v ψ A B ∧
    K_m_v m v ψ A B ≤ pureVar ψ A * pureVar ψ B := by
  have ⟨h1, h2⟩ := bracket_cauchy_schwarz_eq6 (prefixSet n m) (deltaModVec ψ A) (deltaModVec ψ B)
  have hcov := cov_norm_sq_le_dot_sq ψ A B
  have hK_le : K_m m ψ A B ≤ pureVar ψ A * pureVar ψ B := h2
  refine ⟨hcov.trans h1, ?_, ?_⟩
  · simp only [K_m_v]; nlinarith
  · simp only [K_m_v]; nlinarith

/-- Permuted bracket bound `σ(K_m)` (Eq. 8) obtained by permuting coordinates via `σ : Perm (Fin n)`. -/
noncomputable def permBracketBound {n : ℕ} (m : ℕ) (σ : Equiv.Perm (Fin n))
    (ψ : PureState n) (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  bracketBound (Finset.univ.filter fun i : Fin n => (σ.symm i).val < m)
    (deltaModVec ψ A) (deltaModVec ψ B)

theorem permBracketBound_one {n : ℕ} (m : ℕ) (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    permBracketBound m 1 ψ A B = K_m m ψ A B := by
  simp only [permBracketBound, K_m, prefixSet]
  rfl

/-- Permutation-maximized bound `K̃_m = max_{σ ∈ S_n} σ(K_m)` (Theorem 2). -/
noncomputable def K_tilde_m {n : ℕ} (m : ℕ) (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun σ : Equiv.Perm (Fin n) =>
    permBracketBound m σ ψ A B

/-- Global maximized bound `K̃ = max_{m ∈ {0,…,n}} K̃_m` (Theorem 2). -/
noncomputable def K_tilde {n : ℕ} (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun m : Fin (n + 1) => K_tilde_m m.val ψ A B

/-- Symmetry `K̃_m = K̃_{n - m}` (Sec. 2, remark after Theorem 2). -/
theorem K_tilde_m_symm {n m : ℕ} (hm : m ≤ n) (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    K_tilde_m m ψ A B = K_tilde_m (n - m) ψ A B := by
  -- Reversal permutation `rev i = n - 1 - i` maps `{j | j < m}ᶜ` to `{j | j < n - m}`!
  let rev : Equiv.Perm (Fin n) :=
    { toFun := fun i => ⟨n - 1 - i.val, by omega⟩
      invFun := fun i => ⟨n - 1 - i.val, by omega⟩
      left_inv := fun i => Fin.ext (by dsimp only; omega)
      right_inv := fun i => Fin.ext (by dsimp only; omega) }
  have hperm : ∀ σ : Equiv.Perm (Fin n),
      permBracketBound m σ ψ A B = permBracketBound (n - m) (σ * rev) ψ A B := fun σ => by
    have hset : (Finset.univ.filter fun i : Fin n => (σ.symm i).val < m)ᶜ =
        Finset.univ.filter fun i : Fin n => ((σ * rev).symm i).val < n - m := by
      ext i
      rw [Finset.mem_compl, Finset.mem_filter, Finset.mem_filter]
      simp only [Finset.mem_univ, true_and]
      have hrev_val : ((σ * rev).symm i).val = n - 1 - (σ.symm i).val := rfl
      rw [hrev_val]
      have hlt := (σ.symm i).isLt
      omega
    simp only [permBracketBound, ← hset, bracketBound_compl]
  apply le_antisymm
  · refine Finset.sup'_le _ _ fun σ _ => ?_
    rw [hperm σ]
    exact Finset.le_sup' (f := fun τ : Equiv.Perm (Fin n) => permBracketBound (n - m) τ ψ A B)
      (Finset.mem_univ (σ * rev))
  · refine Finset.sup'_le _ _ fun τ _ => ?_
    have hinv : (τ * rev) * rev = τ := by
      ext i
      have hstep : ((τ * rev) * rev) i = τ (rev (rev i)) := rfl
      have hrr : rev (rev i) = i := by
        apply Fin.ext
        change n - 1 - (n - 1 - i.val) = i.val
        have := i.isLt; omega
      rw [hstep, hrr]
    rw [← hinv, ← hperm (τ * rev)]
    exact Finset.le_sup' (f := fun σ : Equiv.Perm (Fin n) => permBracketBound m σ ψ A B)
      (Finset.mem_univ (τ * rev))

private lemma convex_interp_between {a b v : ℝ} (hab : a ≤ b) (hv0 : 0 ≤ v) (hv1 : v ≤ 1) :
    a ≤ v * a + (1 - v) * b ∧ v * a + (1 - v) * b ≤ b :=
  ⟨by nlinarith, by nlinarith⟩

theorem K_tilde_m_le_var_mul {n : ℕ} (m : ℕ) (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    K_tilde_m m ψ A B ≤ pureVar ψ A * pureVar ψ B := by
  unfold K_tilde_m
  refine Finset.sup'_le Finset.univ_nonempty _ fun σ _ => ?_
  exact (bracket_cauchy_schwarz_eq6 _ (deltaModVec ψ A) (deltaModVec ψ B)).2

theorem K_m_le_K_tilde_m {n : ℕ} (m : ℕ) (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    K_m m ψ A B ≤ K_tilde_m m ψ A B := by
  rw [← permBracketBound_one m ψ A B]
  exact Finset.le_sup' (f := fun σ : Equiv.Perm (Fin n) => permBracketBound m σ ψ A B)
    (Finset.mem_univ (1 : Equiv.Perm (Fin n)))

private lemma le_fin_sup' {n m : ℕ} (hm : m ≤ n) (g : ℕ → ℝ) :
    g m ≤ Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (n + 1) => g k.val) :=
  Finset.le_sup' (f := fun k : Fin (n + 1) => g k.val)
    (Finset.mem_univ ⟨m, Nat.lt_succ_of_le hm⟩)

theorem K_tilde_m_le_K_tilde {n m : ℕ} (hm : m ≤ n) (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    K_tilde_m m ψ A B ≤ K_tilde ψ A B :=
  le_fin_sup' hm (fun k => K_tilde_m k ψ A B)

theorem K_tilde_le_var_mul {n : ℕ} (ψ : PureState n)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    K_tilde ψ A B ≤ pureVar ψ A * pureVar ψ B := by
  unfold K_tilde
  exact Finset.sup'_le Finset.univ_nonempty (fun k : Fin (n + 1) => K_tilde_m k.val ψ A B)
    fun k _ => K_tilde_m_le_var_mul k.val ψ A B

/-- **Theorem 2 (Eqs. 9–10) of Hu & Jing 2022**:
For any `m ≤ n`, `v ∈ [0, 1]`, pure state `ψ`, and operators `A, B`:
1. `|⟨A† B⟩ - ⟨A†⟩⟨B⟩|² ≤ K_m ≤ K̃_m ≤ K̃ ≤ ΔA² ΔB²`;
2. `K̃_m ≤ v K̃_m + (1 - v) ΔA² ΔB² ≤ ΔA² ΔB²`. -/
theorem theorem2_perm_symm_uur_eq9 {n m : ℕ} (hm : m ≤ n) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (ψ : PureState n) (A B : Matrix (Fin n) (Fin n) ℂ) :
    ‖pureExp ψ (Aᴴ * B) - pureExp ψ Aᴴ * pureExp ψ B‖ ^ 2 ≤ K_m m ψ A B ∧
    K_m m ψ A B ≤ K_tilde_m m ψ A B ∧
    K_tilde_m m ψ A B ≤ K_tilde ψ A B ∧
    K_tilde ψ A B ≤ pureVar ψ A * pureVar ψ B ∧
    K_tilde_m m ψ A B ≤ v * K_tilde_m m ψ A B + (1 - v) * (pureVar ψ A * pureVar ψ B) ∧
    v * K_tilde_m m ψ A B + (1 - v) * (pureVar ψ A * pureVar ψ B) ≤ pureVar ψ A * pureVar ψ B :=
  have h56 := convex_interp_between (K_tilde_m_le_var_mul m ψ A B) hv0 hv1
  ⟨(theorem1_improved_uur_eq7 m hv0 hv1 ψ A B).1,
   K_m_le_K_tilde_m m ψ A B,
   K_tilde_m_le_K_tilde hm ψ A B,
   K_tilde_le_var_mul ψ A B,
   h56.1, h56.2⟩

/-!
## Section 3: Pure State Lemma (Lemma 1, Eqs. 11–17)
-/

/-- Density matrix predicate `ρ ≥ 0 ∧ Tr(ρ) = 1`. -/
def IsDensityMatrix {n : ℕ} (ρ : Matrix (Fin n) (Fin n) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Mixed-state expectation value `⟨A⟩_ρ = Tr(ρ A)`. -/
def mixedExp {n : ℕ} (ρ A : Matrix (Fin n) (Fin n) ℂ) : ℂ :=
  (ρ * A).trace

/-- Mixed-state operator variance `ΔA_ρ² = Re Tr(ρ (A - ⟨A⟩_ρ I)† (A - ⟨A⟩_ρ I))`. -/
def mixedVar {n : ℕ} (ρ A : Matrix (Fin n) (Fin n) ℂ) : ℝ :=
  let δA := A - mixedExp ρ A • (1 : Matrix (Fin n) (Fin n) ℂ)
  (ρ * (δAᴴ * δA)).trace.re

/-- Spectral concavity of variance (Eq. 13): for every density matrix `ρ = ∑_j λ_j |u_j⟩⟨u_j|`,
`ΔA_ρ² ≥ ∑_j λ_j ΔA_{u_j}²`. -/
theorem mixedVar_ge_spectral_sum {n : ℕ} {ρ : Matrix (Fin n) (Fin n) ℂ}
    (hρ : IsDensityMatrix ρ) :
    ∃ (lam : Fin n → ℝ) (u : Fin n → PureState n),
      (∀ j, 0 ≤ lam j) ∧ (∑ j : Fin n, lam j = 1) ∧
      ∀ A : Matrix (Fin n) (Fin n) ℂ, ∑ j : Fin n, lam j * pureVar (u j) A ≤ mixedVar ρ A := by
  have hH : ρ.IsHermitian := hρ.1.isHermitian
  let lam : Fin n → ℝ := hH.eigenvalues
  let Ue := hH.eigenvectorUnitary
  have hunit : Matrix.conjTranspose Ue.val * Ue.val = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp Ue.2
  have hu_norm : ∀ j : Fin n, ∑ i : Fin n, ‖Ue.val i j‖ ^ 2 = 1 := fun j => by
    have hdiag := congrFun (congrFun hunit j) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      RCLike.star_def] at hdiag
    have hC : (∑ i : Fin n, ‖Ue.val i j‖ ^ 2 : ℂ) = 1 := by
      rw [← hdiag]
      refine Finset.sum_congr rfl fun i _ => (Complex.conj_mul' (Ue.val i j)).symm
    exact_mod_cast hC
  let u : Fin n → PureState n := fun j => ⟨fun i => Ue.val i j, hu_norm j⟩
  have hspec : ρ = Ue.val * Matrix.diagonal (RCLike.ofReal ∘ lam) * Matrix.conjTranspose Ue.val := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Ue, lam] using
      hH.spectral_theorem
  have hlam_sum : ∑ j : Fin n, lam j = 1 := by
    have htrC : ρ.trace = ∑ j : Fin n, (lam j : ℂ) := by
      rw [hspec, Matrix.trace_mul_cycle, hunit, Matrix.one_mul, Matrix.trace_diagonal]; rfl
    have hre : (∑ j : Fin n, (lam j : ℂ)).re = 1 := by rw [← htrC, hρ.2]; simp
    simpa [Complex.re_sum] using hre
  refine ⟨lam, u, hρ.1.eigenvalues_nonneg, hlam_sum, fun A => ?_⟩
  -- For any operator `X`, `Re Tr(ρ Xᴴ X) = ∑_j λ_j ‖X u_j‖²`.
  have hquad : ∀ X : Matrix (Fin n) (Fin n) ℂ,
      (ρ * (Xᴴ * X)).trace.re = ∑ j : Fin n, lam j * ∑ i : Fin n, ‖Matrix.mulVec X (u j).vec i‖ ^ 2 := by
    intro X
    have htr : (ρ * (Xᴴ * X)).trace =
        ∑ j : Fin n, (lam j : ℂ) * dotProduct (star (Matrix.mulVec X (u j).vec)) (Matrix.mulVec X (u j).vec) := by
      rw [hspec]
      have hcyc : ((Ue.val * Matrix.diagonal (RCLike.ofReal ∘ lam) * Matrix.conjTranspose Ue.val) * (Xᴴ * X)).trace =
          (Matrix.diagonal (RCLike.ofReal ∘ lam) * (Matrix.conjTranspose Ue.val * (Xᴴ * X) * Ue.val)).trace := by
        have h1 : (Ue.val * Matrix.diagonal (RCLike.ofReal ∘ lam) * Matrix.conjTranspose Ue.val) * (Xᴴ * X) =
            Ue.val * (Matrix.diagonal (RCLike.ofReal ∘ lam) * Matrix.conjTranspose Ue.val * (Xᴴ * X)) := by
          simp only [Matrix.mul_assoc]
        rw [h1, Matrix.trace_mul_comm]
        simp only [Matrix.mul_assoc]
      rw [hcyc, Matrix.trace]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply]
      change (lam j : ℂ) * _ = (lam j : ℂ) * _
      congr 1
      have heq : (Matrix.conjTranspose Ue.val * (Xᴴ * X) * Ue.val) j j =
          dotProduct (star (Matrix.mulVec X (u j).vec)) (Matrix.mulVec X (u j).vec) := by
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMul,
          dotProduct, Pi.star_apply, RCLike.star_def, u, Finset.sum_mul, Finset.mul_sum]
      exact heq
    rw [htr, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hdot : dotProduct (star (Matrix.mulVec X (u j).vec)) (Matrix.mulVec X (u j).vec) =
        ((∑ i : Fin n, ‖Matrix.mulVec X (u j).vec i‖ ^ 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
    rw [hdot, ← Complex.ofReal_mul, Complex.ofReal_re]
  -- Apply `hquad` to `δA = A - ⟨A⟩_ρ I`, and for each `j`, `‖(A - c I) u_j‖² = ‖(A - ⟨A⟩_{u_j} I) u_j‖² + |⟨A⟩_{u_j} - c|²`.
  simp only [mixedVar]
  rw [hquad (A - mixedExp ρ A • 1)]
  refine Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left ?_ (hρ.1.eigenvalues_nonneg j)
  set c := mixedExp ρ A
  set μ := pureExp (u j) A
  have hnorm_u : dotProduct (star (u j).vec) (u j).vec = 1 := by
    have h1 : (∑ i : Fin n, ‖(u j).vec i‖ ^ 2 : ℂ) = 1 := by exact_mod_cast (u j).norm_sq
    rw [← h1]
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun i _ => Complex.conj_mul' _
  have horth : dotProduct (star (deltaVec (u j) A)) (u j).vec = 0 := by
    have hd : deltaVec (u j) A = Matrix.mulVec A (u j).vec - μ • (u j).vec := by
      simp [deltaVec, centeredPure, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, μ]
    have hstar : star μ = dotProduct (star (Matrix.mulVec A (u j).vec)) (u j).vec := by
      simp only [μ, pureExp, dotProduct, Matrix.mulVec, Pi.star_apply, RCLike.star_def,
        map_sum, map_mul, Finset.mul_sum, Finset.sum_mul, starRingEnd_self_apply]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => by ring
    rw [hd, star_sub, star_smul, sub_dotProduct, smul_dotProduct, hnorm_u, smul_eq_mul, mul_one,
      ← hstar, sub_self]
  have hshift : Matrix.mulVec (A - c • (1 : Matrix (Fin n) (Fin n) ℂ)) (u j).vec =
      deltaVec (u j) A + (μ - c) • (u j).vec := by
    simp only [deltaVec, centeredPure, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, μ]
    ext i; simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]; ring
  have hpyth : (∑ i : Fin n, ‖Matrix.mulVec (A - c • (1 : Matrix (Fin n) (Fin n) ℂ)) (u j).vec i‖ ^ 2 : ℂ) =
      (pureVar (u j) A : ℂ) + ((‖μ - c‖ ^ 2 : ℝ) : ℂ) := by
    have hlhs : (∑ i : Fin n, ‖Matrix.mulVec (A - c • (1 : Matrix (Fin n) (Fin n) ℂ)) (u j).vec i‖ ^ 2 : ℂ) =
        dotProduct (star (deltaVec (u j) A + (μ - c) • (u j).vec))
          (deltaVec (u j) A + (μ - c) • (u j).vec) := by
      rw [hshift]
      simp only [dotProduct, Pi.star_apply, RCLike.star_def]
      refine Finset.sum_congr rfl fun i _ => (Complex.conj_mul' _).symm
    have hvarC : (pureVar (u j) A : ℂ) = dotProduct (star (deltaVec (u j) A)) (deltaVec (u j) A) := by
      simp only [pureVar, deltaModVec, dotProduct, Pi.star_apply, RCLike.star_def,
        Complex.ofReal_sum, Complex.ofReal_pow]
      refine Finset.sum_congr rfl fun i _ => (Complex.conj_mul' _).symm
    have horth' : dotProduct (star (u j).vec) (deltaVec (u j) A) = 0 := by
      have hconj := congrArg (starRingEnd ℂ) horth
      simp only [dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul,
        starRingEnd_self_apply, map_zero] at hconj
      simpa [dotProduct, Pi.star_apply, RCLike.star_def, mul_comm] using hconj
    rw [hlhs, hvarC, star_add, star_smul, add_dotProduct, dotProduct_add, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_dotProduct, smul_dotProduct, horth, horth', hnorm_u]
    simp only [smul_eq_mul, mul_zero, add_zero, zero_add, mul_one,
      RCLike.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hpythR : ∑ i : Fin n, ‖Matrix.mulVec (A - c • (1 : Matrix (Fin n) (Fin n) ℂ)) (u j).vec i‖ ^ 2 =
      pureVar (u j) A + ‖μ - c‖ ^ 2 := by
    exact_mod_cast hpyth
  linarith [sq_nonneg ‖μ - c‖]

/-- **Lemma 1 (Pure State Lemma — Product Form, Eqs. 15 & 17) of Hu & Jing 2022**:
For every density matrix `ρ` (with `n ≥ 1`) and any two operators `A, B`, there exists a pure
state `u` such that `ΔA_u² ΔB_u² ≤ ΔA_ρ² ΔB_ρ²`.
(Unconditional proof via Cauchy–Schwarz `(∑ λ_j a_j)(∑ λ_k b_k) ≥ (∑ λ_j √(a_j b_j))²`.) -/
theorem lemma1_pure_state_product_eq15 {n : ℕ} (hn : 0 < n)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsDensityMatrix ρ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ u : PureState n, pureVar u A * pureVar u B ≤ mixedVar ρ A * mixedVar ρ B := by
  obtain ⟨lam, u, hlam_nn, hlam_sum, hvar⟩ := mixedVar_ge_spectral_sum hρ
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => pureVar (u j) A * pureVar (u j) B) hne
  refine ⟨u j₀, ?_⟩
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun j : Fin n => Real.sqrt (lam j * pureVar (u j) A))
    (fun j : Fin n => Real.sqrt (lam j * pureVar (u j) B))
  have hsqA : ∑ j : Fin n, Real.sqrt (lam j * pureVar (u j) A) ^ 2 =
      ∑ j : Fin n, lam j * pureVar (u j) A :=
    Finset.sum_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (hlam_nn j) (pureVar_nonneg _ _))
  have hsqB : ∑ j : Fin n, Real.sqrt (lam j * pureVar (u j) B) ^ 2 =
      ∑ j : Fin n, lam j * pureVar (u j) B :=
    Finset.sum_congr rfl fun j _ => Real.sq_sqrt (mul_nonneg (hlam_nn j) (pureVar_nonneg _ _))
  have hmid : Real.sqrt (pureVar (u j₀) A * pureVar (u j₀) B) ≤
      ∑ j : Fin n, Real.sqrt (lam j * pureVar (u j) A) * Real.sqrt (lam j * pureVar (u j) B) := by
    calc Real.sqrt (pureVar (u j₀) A * pureVar (u j₀) B)
        = ∑ j : Fin n, lam j * Real.sqrt (pureVar (u j₀) A * pureVar (u j₀) B) := by
          rw [← Finset.sum_mul, hlam_sum, one_mul]
      _ ≤ ∑ j : Fin n, lam j * Real.sqrt (pureVar (u j) A * pureVar (u j) B) :=
          Finset.sum_le_sum fun j _ =>
            mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (hj₀ j (Finset.mem_univ j))) (hlam_nn j)
      _ = ∑ j : Fin n, Real.sqrt (lam j * pureVar (u j) A) * Real.sqrt (lam j * pureVar (u j) B) := by
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Real.sqrt_mul (hlam_nn j), Real.sqrt_mul (hlam_nn j),
            Real.sqrt_mul (pureVar_nonneg _ _)]
          have hlsq : Real.sqrt (lam j) * Real.sqrt (lam j) = lam j := Real.mul_self_sqrt (hlam_nn j)
          calc lam j * (Real.sqrt (pureVar (u j) A) * Real.sqrt (pureVar (u j) B))
              = (Real.sqrt (lam j) * Real.sqrt (lam j)) *
                  (Real.sqrt (pureVar (u j) A) * Real.sqrt (pureVar (u j) B)) := by rw [hlsq]
            _ = Real.sqrt (lam j) * Real.sqrt (pureVar (u j) A) *
                  (Real.sqrt (lam j) * Real.sqrt (pureVar (u j) B)) := by ring
  have hsq_min : pureVar (u j₀) A * pureVar (u j₀) B ≤
      (∑ j : Fin n, Real.sqrt (lam j * pureVar (u j) A) * Real.sqrt (lam j * pureVar (u j) B)) ^ 2 := by
    rw [← Real.sq_sqrt (mul_nonneg (pureVar_nonneg _ _) (pureVar_nonneg _ _))]
    exact sq_le_sq' (by linarith [Real.sqrt_nonneg (pureVar (u j₀) A * pureVar (u j₀) B)]) hmid
  have hsumA_nn : 0 ≤ ∑ j : Fin n, lam j * pureVar (u j) A :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hlam_nn j) (pureVar_nonneg _ _)
  have hsumB_nn : 0 ≤ ∑ j : Fin n, lam j * pureVar (u j) B :=
    Finset.sum_nonneg fun j _ => mul_nonneg (hlam_nn j) (pureVar_nonneg _ _)
  rw [hsqA, hsqB] at hcs
  calc pureVar (u j₀) A * pureVar (u j₀) B
      ≤ (∑ j : Fin n, lam j * pureVar (u j) A) * (∑ j : Fin n, lam j * pureVar (u j) B) :=
        hsq_min.trans hcs
    _ ≤ mixedVar ρ A * mixedVar ρ B :=
        mul_le_mul (hvar A) (hvar B) hsumB_nn (hsumA_nn.trans (hvar A))

/-- **Lemma 1 (Pure State Lemma — Sum Form, Eqs. 16 & 17) of Hu & Jing 2022**:
For every density matrix `ρ` (with `n ≥ 1`) and any two operators `A, B`, there exists a pure
state `v` such that `ΔA_v² + ΔB_v² ≤ ΔA_ρ² + ΔB_ρ²`. -/
theorem lemma1_pure_state_sum_eq16 {n : ℕ} (hn : 0 < n)
    {ρ : Matrix (Fin n) (Fin n) ℂ} (hρ : IsDensityMatrix ρ)
    (A B : Matrix (Fin n) (Fin n) ℂ) :
    ∃ v : PureState n, pureVar v A + pureVar v B ≤ mixedVar ρ A + mixedVar ρ B := by
  obtain ⟨lam, u, hlam_nn, hlam_sum, hvar⟩ := mixedVar_ge_spectral_sum hρ
  have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn⟩, Finset.mem_univ _⟩
  obtain ⟨j₀, _, hj₀⟩ := Finset.exists_min_image Finset.univ (fun j => pureVar (u j) A + pureVar (u j) B) hne
  refine ⟨u j₀, ?_⟩
  calc pureVar (u j₀) A + pureVar (u j₀) B
      = ∑ j : Fin n, lam j * (pureVar (u j₀) A + pureVar (u j₀) B) := by
        rw [← Finset.sum_mul, hlam_sum, one_mul]
    _ ≤ ∑ j : Fin n, lam j * (pureVar (u j) A + pureVar (u j) B) :=
        Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hj₀ j (Finset.mem_univ j)) (hlam_nn j)
    _ = (∑ j : Fin n, lam j * pureVar (u j) A) + (∑ j : Fin n, lam j * pureVar (u j) B) := by
        simp_rw [mul_add, Finset.sum_add_distrib]
    _ ≤ mixedVar ρ A + mixedVar ρ B := add_le_add (hvar A) (hvar B)

/-!
## Section 4: Multiple Unitary Operators — Propositions 1–2 & Theorem 3 (Eqs. 23–25)
-/

/-- **Proposition 1 (Eq. 23) of Hu & Jing 2022**:
For three operators `A, B, C` on `ℂ^n` and `v ∈ [0, 1]`,
`√(K_m(A,B) K_m(A,C) K_m(B,C)) ≤ √(K_m^v(A,B) K_m^v(A,C) K_m^v(B,C)) ≤ ΔA² ΔB² ΔC²`. -/
theorem prop1_three_unitary_uur_eq23 {n : ℕ} (m : ℕ) {v : ℝ} (hv0 : 0 ≤ v) (hv1 : v ≤ 1)
    (ψ : PureState n) (A B C : Matrix (Fin n) (Fin n) ℂ) :
    Real.sqrt (K_m m ψ A B * K_m m ψ A C * K_m m ψ B C) ≤
      Real.sqrt (K_m_v m v ψ A B * K_m_v m v ψ A C * K_m_v m v ψ B C) ∧
    Real.sqrt (K_m_v m v ψ A B * K_m_v m v ψ A C * K_m_v m v ψ B C) ≤
      pureVar ψ A * pureVar ψ B * pureVar ψ C := by
  have ⟨_, hAB1, hAB2⟩ := theorem1_improved_uur_eq7 m hv0 hv1 ψ A B
  have ⟨_, hAC1, hAC2⟩ := theorem1_improved_uur_eq7 m hv0 hv1 ψ A C
  have ⟨_, hBC1, hBC2⟩ := theorem1_improved_uur_eq7 m hv0 hv1 ψ B C
  have hKnn : ∀ X Y, 0 ≤ K_m m ψ X Y := fun X Y => bracketBound_nonneg _ _ _
  have hKv_nn : ∀ X Y, 0 ≤ K_m_v m v ψ X Y := fun X Y =>
    add_nonneg (mul_nonneg hv0 (hKnn X Y))
      (mul_nonneg (by linarith) (mul_nonneg (pureVar_nonneg ψ X) (pureVar_nonneg ψ Y)))
  constructor
  · refine Real.sqrt_le_sqrt ?_
    have h1 := mul_le_mul hAB1 hAC1 (hKnn A C) (hKv_nn A B)
    exact mul_le_mul h1 hBC1 (hKnn B C) (mul_nonneg (hKv_nn A B) (hKv_nn A C))
  · have hprod : K_m_v m v ψ A B * K_m_v m v ψ A C * K_m_v m v ψ B C ≤
        (pureVar ψ A * pureVar ψ B * pureVar ψ C) ^ 2 := by
      have h1 := mul_le_mul hAB2 hAC2 (hKv_nn A C) (mul_nonneg (pureVar_nonneg ψ A) (pureVar_nonneg ψ B))
      have h2 := mul_le_mul h1 hBC2 (hKv_nn B C)
        (mul_nonneg (mul_nonneg (pureVar_nonneg ψ A) (pureVar_nonneg ψ B))
          (mul_nonneg (pureVar_nonneg ψ A) (pureVar_nonneg ψ C)))
      linarith [show (pureVar ψ A * pureVar ψ B) * (pureVar ψ A * pureVar ψ C) *
          (pureVar ψ B * pureVar ψ C) = (pureVar ψ A * pureVar ψ B * pureVar ψ C) ^ 2 by ring]
    calc Real.sqrt (K_m_v m v ψ A B * K_m_v m v ψ A C * K_m_v m v ψ B C)
        ≤ Real.sqrt ((pureVar ψ A * pureVar ψ B * pureVar ψ C) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = pureVar ψ A * pureVar ψ B * pureVar ψ C :=
          Real.sqrt_sq (mul_nonneg (mul_nonneg (pureVar_nonneg ψ A) (pureVar_nonneg ψ B))
            (pureVar_nonneg ψ C))

/-- **Proposition 2 (Eq. 24) of Hu & Jing 2022**:
Permutation-symmetrized three-unitary uncertainty relation
`√(K̃_m(A,B) K̃_m(A,C) K̃_m(B,C)) ≤ ΔA² ΔB² ΔC²`. -/
theorem prop2_three_unitary_perm_uur_eq24 {n m : ℕ} (hm : m ≤ n)
    (ψ : PureState n) (A B C : Matrix (Fin n) (Fin n) ℂ) :
    Real.sqrt (K_tilde_m m ψ A B * K_tilde_m m ψ A C * K_tilde_m m ψ B C) ≤
      pureVar ψ A * pureVar ψ B * pureVar ψ C := by
  have hle : ∀ X Y, K_tilde_m m ψ X Y ≤ pureVar ψ X * pureVar ψ Y := fun X Y =>
    (theorem2_perm_symm_uur_eq9 hm (le_refl 0) (by norm_num) ψ X Y).2.2.1.trans
      (theorem2_perm_symm_uur_eq9 hm (le_refl 0) (by norm_num) ψ X Y).2.2.2.1
  have hnn : ∀ X Y, 0 ≤ K_tilde_m m ψ X Y := fun X Y =>
    (bracketBound_nonneg _ _ _).trans
      (theorem2_perm_symm_uur_eq9 hm (le_refl 0) (by norm_num) ψ X Y).2.1
  have hprod : K_tilde_m m ψ A B * K_tilde_m m ψ A C * K_tilde_m m ψ B C ≤
      (pureVar ψ A * pureVar ψ B * pureVar ψ C) ^ 2 := by
    have h1 := mul_le_mul (hle A B) (hle A C) (hnn A C)
      (mul_nonneg (pureVar_nonneg ψ A) (pureVar_nonneg ψ B))
    have h2 := mul_le_mul h1 (hle B C) (hnn B C)
      (mul_nonneg (mul_nonneg (pureVar_nonneg ψ A) (pureVar_nonneg ψ B))
        (mul_nonneg (pureVar_nonneg ψ A) (pureVar_nonneg ψ C)))
    linarith [show (pureVar ψ A * pureVar ψ B) * (pureVar ψ A * pureVar ψ C) *
        (pureVar ψ B * pureVar ψ C) = (pureVar ψ A * pureVar ψ B * pureVar ψ C) ^ 2 by ring]
  calc Real.sqrt (K_tilde_m m ψ A B * K_tilde_m m ψ A C * K_tilde_m m ψ B C)
      ≤ Real.sqrt ((pureVar ψ A * pureVar ψ B * pureVar ψ C) ^ 2) := Real.sqrt_le_sqrt hprod
    _ = pureVar ψ A * pureVar ψ B * pureVar ψ C :=
        Real.sqrt_sq (mul_nonneg (mul_nonneg (pureVar_nonneg ψ A) (pureVar_nonneg ψ B))
          (pureVar_nonneg ψ C))

/-- Finset of strictly ordered pairs `(i, j)` with `i < j` in `Fin l`. -/
def strictPairs (l : ℕ) : Finset (Fin l × Fin l) :=
  Finset.univ.filter fun p : Fin l × Fin l => p.1 < p.2

/-- Generic pairwise-product aggregation lemma underlying **Theorem 3 (Eq. 25)**:
If `0 ≤ B i j ≤ v i * v j` for all `i < j` in `Fin l` (`l ≥ 2`), then
`(∏_{i < j} B i j)^(1 / (l - 1 : ℝ)) ≤ ∏_i v i`. -/
theorem pairwise_prod_rpow_le {l : ℕ} (hl : 2 ≤ l)
    {v : Fin l → ℝ} (hv : ∀ i, 0 ≤ v i)
    {B : Fin l → Fin l → ℝ} (hB_nn : ∀ i j, i < j → 0 ≤ B i j)
    (hB_le : ∀ i j, i < j → B i j ≤ v i * v j) :
    (∏ p ∈ strictPairs l, B p.1 p.2) ^
        ((1 : ℝ) / (l - 1 : ℕ)) ≤ ∏ i : Fin l, v i := by
  let pairs := strictPairs l
  have hprod_id : ∏ p ∈ pairs, (v p.1 * v p.2) = (∏ i : Fin l, v i) ^ (l - 1) := by
    have hsq : (∏ p ∈ pairs, (v p.1 * v p.2)) ^ 2 =
        ∏ p ∈ Finset.univ.filter (fun p : Fin l × Fin l => p.1 ≠ p.2), (v p.1 * v p.2) := by
      let pairs' := Finset.univ.filter (fun p : Fin l × Fin l => p.2 < p.1)
      have hdisj : Disjoint pairs pairs' := by
        simp only [pairs, strictPairs]
        rw [Finset.disjoint_filter]
        intro p _ h1 h2; exact absurd (lt_trans h1 h2) (lt_irrefl _)
      have hunion : pairs ∪ pairs' = Finset.univ.filter (fun p : Fin l × Fin l => p.1 ≠ p.2) := by
        ext p
        simp only [pairs, strictPairs, pairs', Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and]
        exact ne_iff_lt_or_gt.symm
      have hswap : ∏ p ∈ pairs', (v p.1 * v p.2) = ∏ p ∈ pairs, (v p.1 * v p.2) := by
        refine Finset.prod_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
        · intro p hp
          simp only [pairs, strictPairs, pairs', Finset.mem_filter, Finset.mem_univ,
            true_and] at hp ⊢
          exact hp
        · intro p₁ _ p₂ _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro q hq
          refine ⟨(q.2, q.1), ?_, rfl⟩
          simp only [pairs, strictPairs, pairs', Finset.mem_filter, Finset.mem_univ,
            true_and] at hq ⊢
          exact hq
        · intro p _; exact mul_comm _ _
      rw [← hunion, Finset.prod_union hdisj, hswap, sq]
    have hne_eval : ∏ p ∈ Finset.univ.filter (fun p : Fin l × Fin l => p.1 ≠ p.2), (v p.1 * v p.2) =
        (∏ i : Fin l, v i) ^ (2 * (l - 1)) := by
      have hall : ∏ p : Fin l × Fin l, (v p.1 * v p.2) =
          (∏ p ∈ Finset.univ.filter (fun p : Fin l × Fin l => p.1 ≠ p.2), (v p.1 * v p.2)) *
            (∏ p ∈ Finset.univ.filter (fun p : Fin l × Fin l => p.1 = p.2), (v p.1 * v p.2)) := by
        have hpart := (Finset.prod_filter_mul_prod_filter_not Finset.univ
          (fun p : Fin l × Fin l => p.1 ≠ p.2) (fun p => v p.1 * v p.2)).symm
        simpa only [not_ne_iff] using hpart
      have hfull : ∏ p : Fin l × Fin l, (v p.1 * v p.2) = (∏ i : Fin l, v i) ^ (2 * l) := by
        rw [Fintype.prod_prod_type]
        simp only [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
        rw [Finset.prod_pow, ← pow_add, show l + l = 2 * l by omega]
      have hdiag : ∏ p ∈ Finset.univ.filter (fun p : Fin l × Fin l => p.1 = p.2), (v p.1 * v p.2) =
          (∏ i : Fin l, v i) ^ 2 := by
        have hbij : ∏ p ∈ Finset.univ.filter (fun p : Fin l × Fin l => p.1 = p.2), (v p.1 * v p.2) =
            ∏ i : Fin l, (v i * v i) := by
          refine Finset.prod_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
          · intro _ _; exact Finset.mem_univ _
          · intro p₁ hp₁ p₂ hp₂ h
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
            exact Prod.ext h (hp₁.symm.trans (h.trans hp₂))
          · intro i _
            exact ⟨(i, i), by simp, rfl⟩
          · intro p hp
            simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rw [hp]
        rw [hbij, Finset.prod_mul_distrib, sq]
      by_cases hzero : ∏ i : Fin l, v i = 0
      · obtain ⟨i₀, _, hi₀⟩ := Finset.prod_eq_zero_iff.mp hzero
        obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin l, i₀ ≠ j₀ := by
          by_cases h0 : i₀.val = 0
          · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
            have hval := congrArg Fin.val h; dsimp only at hval; omega
          · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
            have hval := congrArg Fin.val h; dsimp only at hval; omega
        have hlhs0 : ∏ p ∈ Finset.univ.filter (fun p : Fin l × Fin l => p.1 ≠ p.2), (v p.1 * v p.2) = 0 :=
          Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ (i₀, j₀), hj₀⟩) (by simp [hi₀])
        rw [hlhs0, hzero, zero_pow (by omega)]
      · rw [hfull, hdiag] at hall
        have hexp : (∏ i : Fin l, v i) ^ (2 * l) =
            (∏ i : Fin l, v i) ^ (2 * (l - 1)) * (∏ i : Fin l, v i) ^ 2 := by
          rw [← pow_add]; congr 1; omega
        rw [hexp] at hall
        exact (mul_right_cancel₀ (pow_ne_zero 2 hzero) hall).symm
    have hnn_lhs : 0 ≤ ∏ p ∈ pairs, (v p.1 * v p.2) :=
      Finset.prod_nonneg fun p _ => mul_nonneg (hv p.1) (hv p.2)
    have hnn_rhs : 0 ≤ (∏ i : Fin l, v i) ^ (l - 1) :=
      pow_nonneg (Finset.prod_nonneg fun i _ => hv i) _
    rw [hne_eval, show 2 * (l - 1) = (l - 1) * 2 by omega, pow_mul] at hsq
    nlinarith [sq_abs (∏ p ∈ pairs, (v p.1 * v p.2)), sq_abs ((∏ i : Fin l, v i) ^ (l - 1))]
  have hB_prod : ∏ p ∈ pairs, B p.1 p.2 ≤ (∏ i : Fin l, v i) ^ (l - 1) := by
    rw [← hprod_id]
    have hsub : ∀ s : Finset (Fin l × Fin l),
        (∀ p ∈ s, 0 ≤ B p.1 p.2) → (∀ p ∈ s, B p.1 p.2 ≤ v p.1 * v p.2) →
        ∏ p ∈ s, B p.1 p.2 ≤ ∏ p ∈ s, (v p.1 * v p.2) := by
      intro s
      induction s using Finset.induction_on with
      | empty => intro _ _; simp
      | insert a s ha ih =>
        intro hnn hle
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (hle a (Finset.mem_insert_self a s))
          (ih (fun p hp => hnn p (Finset.mem_insert_of_mem hp))
              (fun p hp => hle p (Finset.mem_insert_of_mem hp)))
          (Finset.prod_nonneg fun p hp => hnn p (Finset.mem_insert_of_mem hp))
          (mul_nonneg (hv a.1) (hv a.2))
    exact hsub pairs
      (fun p hp => hB_nn p.1 p.2 (Finset.mem_filter.mp hp).2)
      (fun p hp => hB_le p.1 p.2 (Finset.mem_filter.mp hp).2)
  have hB_prod_nn : 0 ≤ ∏ p ∈ pairs, B p.1 p.2 :=
    Finset.prod_nonneg fun p hp => hB_nn p.1 p.2 (Finset.mem_filter.mp hp).2
  have hv_prod_nn : 0 ≤ ∏ i : Fin l, v i := Finset.prod_nonneg fun i _ => hv i
  have hexp_pos : (0 : ℝ) < ((l - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  calc (∏ p ∈ pairs, B p.1 p.2) ^ ((1 : ℝ) / (l - 1 : ℕ))
      ≤ ((∏ i : Fin l, v i) ^ (l - 1)) ^ ((1 : ℝ) / (l - 1 : ℕ)) :=
        Real.rpow_le_rpow hB_prod_nn hB_prod (by positivity)
    _ = ((∏ i : Fin l, v i) ^ ((l - 1 : ℕ) : ℝ)) ^ ((1 : ℝ) / (l - 1 : ℕ)) := by
        rw [Real.rpow_natCast]
    _ = ∏ i : Fin l, v i := by
        rw [← Real.rpow_mul hv_prod_nn, mul_one_div_cancel (ne_of_gt hexp_pos), Real.rpow_one]

/-- **Theorem 3 (Eq. 25, Part 1 — `K_m`) of Hu & Jing 2022**:
For any `l ≥ 2` operators `A_1, …, A_l` on `ℂ^n` and pure state `ψ`,
`(∏_{i < j} K_m(A_i, A_j))^(1 / (l - 1)) ≤ ∏_i Δ(A_i)²`. -/
theorem theorem3_multi_unitary_uur_eq25 {n l : ℕ} (hl : 2 ≤ l) (m : ℕ)
    (ψ : PureState n) (A : Fin l → Matrix (Fin n) (Fin n) ℂ) :
    (∏ p ∈ strictPairs l, K_m m ψ (A p.1) (A p.2)) ^ ((1 : ℝ) / (l - 1 : ℕ)) ≤
      ∏ i : Fin l, pureVar ψ (A i) :=
  pairwise_prod_rpow_le hl (fun i => pureVar_nonneg ψ (A i))
    (fun i j _ => K_m_nonneg m ψ (A i) (A j))
    (fun i j _ => K_m_le_var_mul m ψ (A i) (A j))

/-- **Theorem 3 (Eq. 25, Part 2 — `K̃_m`) of Hu & Jing 2022**:
For any `l ≥ 2` operators `A_1, …, A_l` on `ℂ^n`, `m ≤ n`, and pure state `ψ`,
`(∏_{i < j} K̃_m(A_i, A_j))^(1 / (l - 1)) ≤ ∏_i Δ(A_i)²`. -/
theorem theorem3_multi_unitary_perm_uur_eq25 {n l m : ℕ} (hl : 2 ≤ l) (hm : m ≤ n)
    (ψ : PureState n) (A : Fin l → Matrix (Fin n) (Fin n) ℂ) :
    (∏ p ∈ strictPairs l, K_tilde_m m ψ (A p.1) (A p.2)) ^ ((1 : ℝ) / (l - 1 : ℕ)) ≤
      ∏ i : Fin l, pureVar ψ (A i) :=
  pairwise_prod_rpow_le hl (fun i => pureVar_nonneg ψ (A i))
    (fun i j _ => (K_m_nonneg m ψ (A i) (A j)).trans
      (theorem2_perm_symm_uur_eq9 hm (le_refl 0) (by norm_num) ψ (A i) (A j)).2.1)
    (fun i j _ => K_tilde_m_le_var_mul m ψ (A i) (A j))

end QatlibQuantumInformation.Papers.ImprovedUUR22
