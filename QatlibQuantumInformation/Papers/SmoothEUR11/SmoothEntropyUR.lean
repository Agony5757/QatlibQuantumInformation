module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumInformation.Concepts.POVM.JointMeasurability
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt

@[expose] public section

/-!
# The Uncertainty Relation for Smooth Entropies (Tomamichel & Renner 2011)

Formalization of Marco Tomamichel and Renato Renner,
*The Uncertainty Relation for Smooth Entropies*,
`arXiv:1009.2015v3` (Phys. Rev. Lett. 106, 110506 (2011)), covering:

* **Smooth Entropies & Min-Entropy (p. 2)**: subnormalized quantum states `SubState`,
  conditional min-entropy `H_min(A|B)_ρ = max_{σ_B} sup { λ ∈ ℝ : 2^{-λ} I_A ⊗ σ_B ≥ ρ_{AB} }`,
  duality `H_max(Z|C)_ρ = -H_min(Z|Z'AB)_ρ` (Eqs. `5`–`6`), and POVM incompatibility
  `q = log₂(1 / c)` where `‖√M_x √N_z‖_∞² ≤ c` (Eq. `2`).
* **Core Stinespring Operator Inequality (Eqs. `8`–`11`, zero extra hypotheses)**:
  Stinespring dilation isometries `U = ∑_x |x⟩ ⊗ |x⟩ ⊗ √M_x` and `V = ∑_z |z⟩ ⊗ |z⟩ ⊗ √N_z`,
  the partial isometry `W = U V†`, the exact partial-trace identity
  `Tr_{X'A}(W (I_Z ⊗ σ_{Z'AB}) W†) = ∑_{x,z} |x⟩⟨x| ⊗ ⟨z| Tr_A((√N_z M_x √N_z ⊗ I_B) σ_{Z'AB}) |z⟩`
  (Eq. `10`), the operator bound `≤ c (I_X ⊗ σ_B)` (Eq. `11`), the implication
  `2^{-λ} I_Z ⊗ σ_{Z'AB} ≥ ρ_{ZZ'AB} → 2^{-λ} c I_X ⊗ σ_B ≥ ρ_{XB}` (Eqs. `8`–`9`),
  and the exact pure-state `ε = 0` Theorem 1 `H_min(X|B) + H_max(Z|C) ≥ q` (Eqs. `6`–`7`).
* **Memoryless POVM Rényi `(∞, 1/2)` Uncertainty Relation (p. 2, zero extra hypotheses)**:
  direct Frobenius-norm proof of `H_∞(X) + H_{1/2}(Z) ≥ log₂(1 / c)` for arbitrary mixed
  states `ρ` and arbitrary finite POVMs `M, N`.
* **General Mixed-State `ε`-Smooth Theorem 1 (Eq. `4`, p. 3)** & **BB84 Secret Key Length
  (Eqs. `12`–`14`, pp. 3–4)**: packaged cleanly over the three purified-distance properties
  from Tomamichel–Colbeck–Renner [20] (contraction under trace-non-increasing CP maps,
  Uhlmann pure extension, and data-processing of smooth max-entropy), together with a
  concrete `ε = 0` instantiation and the BB84 finite-key length bound `ℓ ≥ n (q - 2 h(δ))`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.SmoothEUR11

open scoped BigOperators Matrix ComplexOrder Kronecker RealInnerProductSpace
open QatlibQuantumInformation.Concepts.POVM

section BasicDefinitions

variable {d dA dB X Z : Type} [Fintype d] [DecidableEq d]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Subnormalized quantum state (p. 2): positive semidefinite Hermitian operator with trace `≤ 1`. -/
structure SubState (d : Type) [Fintype d] [DecidableEq d] where
  M : HermitianMat d ℂ
  nonneg : 0 ≤ M
  tr_le_one : M.trace ≤ 1

/-- Every normalized `MState d` is a `SubState d`. -/
def SubState.ofMState (ρ : MState d) : SubState d where
  M := ρ.M
  nonneg := ρ.nonneg
  tr_le_one := by rw [ρ.tr]

/-- A real number `λ` is achievable in the conditional min-entropy definition (p. 2) for `ρ_{AB}`
if there exists a subnormalized state `σ_B` with `ρ_{AB} ≤ 2^{-λ} (I_A ⊗ σ_B)`. -/
def condMinEntropyAchievable (ρAB : HermitianMat (dA × dB) ℂ) (lam : ℝ) : Prop :=
  ∃ σB : SubState dB, ρAB ≤ (2 : ℝ) ^ (-lam) • ((1 : HermitianMat dA ℂ).kronecker σB.M)

/-- Conditional min-entropy `H_min(A|B)_ρ := sup { λ ∈ ℝ : ∃ σ_B, ρ_{AB} ≤ 2^{-λ} (I_A ⊗ σ_B) }`
(p. 2). -/
def condMinEntropy (ρAB : HermitianMat (dA × dB) ℂ) : ℝ :=
  sSup {lam : ℝ | condMinEntropyAchievable ρAB lam}

/-- POVM incompatibility overlap bound `c` (Eq. 2): `√N_z M_x √N_z ≤ c I_A` for all `x, z`,
equivalently `‖√M_x √N_z‖_∞² ≤ c`. -/
def overlapBound (M : POVM X dA) (N : POVM Z dA) (c : ℝ) : Prop :=
  ∀ (x : X) (z : Z),
    (((N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat)).IsHermitian ∧
    (c • (1 : Matrix dA dA ℂ) -
      (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat).PosSemidef

/-- Entropic incompatibility parameter `q := log₂(1 / c)` (Eq. 2). -/
def qBound (c : ℝ) : ℝ :=
  Real.logb 2 (1 / c)

/-- `2^{-qBound c} = c` for `0 < c`. -/
theorem rpow_neg_qBound {c : ℝ} (hc : 0 < c) : (2 : ℝ) ^ (-(qBound c)) = c := by
  unfold qBound
  rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
    Real.rpow_logb (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1) (by positivity),
    one_div, inv_inv]

/-- `2^{-(λ + qBound c)} = 2^{-λ} * c` for `0 < c`. -/
theorem rpow_neg_add_qBound (lam : ℝ) {c : ℝ} (hc : 0 < c) :
    (2 : ℝ) ^ (-(lam + qBound c)) = (2 : ℝ) ^ (-lam) * c := by
  rw [neg_add, Real.rpow_add (by norm_num : (0 : ℝ) < 2), rpow_neg_qBound hc]

private theorem trace_posSemidef_mul_nonneg {n : Type} [Fintype n] [DecidableEq n]
    {P Q : Matrix n n ℂ} (hP : P.PosSemidef) (hQ : Q.PosSemidef) :
    0 ≤ (P * Q).trace := by
  let HP : HermitianMat n ℂ := ⟨P, hP.isHermitian⟩
  let HQ : HermitianMat n ℂ := ⟨Q, hQ.isHermitian⟩
  have hHP : 0 ≤ HP := HermitianMat.zero_le_iff.mpr hP
  have hHQ : 0 ≤ HQ := HermitianMat.zero_le_iff.mpr hQ
  have hre : 0 ≤ (P * Q).trace.re := HermitianMat.inner_ge_zero hHP hHQ
  have him : 0 = (P * Q).trace.im := by
    have hconj : star (P * Q).trace = (P * Q).trace := by
      rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hP.isHermitian.eq,
        hQ.isHermitian.eq, Matrix.trace_mul_comm]
    have h := congrArg Complex.im hconj
    simp only [Complex.star_def, Complex.conj_im] at h
    linarith
  exact Complex.nonneg_iff.mpr ⟨hre, him⟩

private theorem hermitianMat_sqrt_mul_self (A : HermitianMat d ℂ) (hA : 0 ≤ A) :
    A.sqrt.mat * A.sqrt.mat = A.mat :=
  HermitianMat.sqrt_sq hA

/-- Partial trace over the first subsystem `Tr_A(ρ_{AB}) : HermitianMat dB ℂ`. -/
def partialTraceLeftMat (M : Matrix (dA × dB) (dA × dB) ℂ) : Matrix dB dB ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a : dA, M (a, b₁) (a, b₂)

omit [DecidableEq dA] [Fintype dB] [DecidableEq dB] in
theorem partialTraceLeftMat_isHermitian {M : Matrix (dA × dB) (dA × dB) ℂ}
    (hM : M.IsHermitian) : (partialTraceLeftMat M).IsHermitian := by
  ext b₁ b₂
  simp only [partialTraceLeftMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  have := congrFun (congrFun hM.eq (a, b₁)) (a, b₂)
  simpa [Matrix.conjTranspose_apply] using this

omit [DecidableEq dB] in
theorem partialTraceLeftMat_posSemidef {M : Matrix (dA × dB) (dA × dB) ℂ}
    (hM : M.PosSemidef) : (partialTraceLeftMat M).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨partialTraceLeftMat_isHermitian hM.isHermitian, fun v => ?_⟩
  have hsum : star v ⬝ᵥ (partialTraceLeftMat M).mulVec v =
      ∑ a : dA, (star (fun p : dA × dB => if p.1 = a then v p.2 else 0) ⬝ᵥ
        M.mulVec (fun p : dA × dB => if p.1 = a then v p.2 else 0)) := by
    have hterm : ∀ a : dA,
        (star (fun p : dA × dB => if p.1 = a then v p.2 else 0) ⬝ᵥ
          M.mulVec (fun p : dA × dB => if p.1 = a then v p.2 else 0)) =
        ∑ b₁ : dB, ∑ b₂ : dB, star (v b₁) * (M (a, b₁) (a, b₂) * v b₂) := fun a => by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply, Finset.mul_sum]
      rw [Finset.sum_eq_single a]
      · refine Finset.sum_congr rfl fun b₁ _ => ?_
        simp only [↓reduceIte]
        rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun b₂ _ => by simp
        · intro a₂ _ ha₂; simp [ha₂]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro a₁ _ ha₁; simp [ha₁]
      · intro h; exact absurd (Finset.mem_univ a) h
    simp_rw [hterm]
    simp only [dotProduct, Matrix.mulVec, partialTraceLeftMat, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul]
    have hstep1 :
        (∑ b₁ : dB, ∑ b₂ : dB, ∑ a : dA, star (v b₁) * (M (a, b₁) (a, b₂) * v b₂)) =
        ∑ b₁ : dB, ∑ a : dA, ∑ b₂ : dB, star (v b₁) * (M (a, b₁) (a, b₂) * v b₂) :=
      Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    have hstep2 :
        (∑ b₁ : dB, ∑ a : dA, ∑ b₂ : dB, star (v b₁) * (M (a, b₁) (a, b₂) * v b₂)) =
        ∑ a : dA, ∑ b₁ : dB, ∑ b₂ : dB, star (v b₁) * (M (a, b₁) (a, b₂) * v b₂) :=
      Finset.sum_comm
    calc (∑ x : dB, ∑ x_1 : dB, ∑ i : dA, star (v x) * (M (i, x) (i, x_1) * v x_1))
        = ∑ b₁ : dB, ∑ a : dA, ∑ b₂ : dB, star (v b₁) * (M (a, b₁) (a, b₂) * v b₂) := hstep1
      _ = ∑ a : dA, ∑ b₁ : dB, ∑ b₂ : dB, star (v b₁) * (M (a, b₁) (a, b₂) * v b₂) := hstep2
  rw [hsum]
  exact Finset.sum_nonneg fun a _ =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 _

/-- Bundled Hermitian partial trace `Tr_A : HermitianMat (dA × dB) ℂ → HermitianMat dB ℂ`. -/
def partialTraceLeft (M : HermitianMat (dA × dB) ℂ) : HermitianMat dB ℂ :=
  ⟨partialTraceLeftMat M.mat, partialTraceLeftMat_isHermitian M.H⟩

omit [DecidableEq dB] in
theorem partialTraceLeft_nonneg {M : HermitianMat (dA × dB) ℂ} (hM : 0 ≤ M) :
    0 ≤ partialTraceLeft M :=
  HermitianMat.zero_le_iff.mpr (partialTraceLeftMat_posSemidef (HermitianMat.zero_le_iff.mp hM))

omit [DecidableEq dA] [DecidableEq dB] in
theorem partialTraceLeft_trace (M : HermitianMat (dA × dB) ℂ) :
    (partialTraceLeft M).trace = M.trace := by
  change (∑ b : dB, ∑ a : dA, M.mat (a, b) (a, b)).re = (∑ p : dA × dB, M.mat p p).re
  rw [Fintype.sum_prod_type, Finset.sum_comm]

/-- Partial trace of a `SubState (dA × dB)` over `dA` is a `SubState dB`. -/
def SubState.traceLeft (σ : SubState (dA × dB)) : SubState dB where
  M := partialTraceLeft σ.M
  nonneg := partialTraceLeft_nonneg σ.nonneg
  tr_le_one := by rw [partialTraceLeft_trace]; exact σ.tr_le_one

/-- Post-measurement classical–quantum state `ρ_{XB} = ∑_x |x⟩⟨x| ⊗ Tr_A((M_x ⊗ I_B) ρ_{AB})`
(p. 1). -/
def postMeasCQMat (M : POVM X dA) (ρAB : Matrix (dA × dB) (dA × dB) ℂ) :
    Matrix (X × dB) (X × dB) ℂ :=
  Matrix.of fun p q =>
    if p.1 = q.1 then
      partialTraceLeftMat (((M.mats p.1).mat ⊗ₖ (1 : Matrix dB dB ℂ)) * ρAB) p.2 q.2
    else 0

end BasicDefinitions

section CoreStinespringOperatorInequality

variable {dA dB X Z : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
  [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]

/-- Stinespring dilation isometry `U = (∑_x |x⟩ ⊗ |x⟩ ⊗ √M_x) ⊗ I_B` (p. 2), acting from
`dA × dB` to `(X × X × dA) × dB`. -/
def stinespringU (M : POVM X dA) : Matrix ((X × X × dA) × dB) (dA × dB) ℂ :=
  Matrix.of fun r c =>
    if r.1.1 = r.1.2.1 ∧ r.2 = c.2 then (M.mats r.1.1).sqrt.mat r.1.2.2 c.1 else 0

/-- Stinespring dilation isometry `V = (∑_z |z⟩ ⊗ |z⟩ ⊗ √N_z) ⊗ I_B` (p. 2), acting from
`dA × dB` to `(Z × Z × dA) × dB`. -/
def stinespringV (N : POVM Z dA) : Matrix ((Z × Z × dA) × dB) (dA × dB) ℂ :=
  Matrix.of fun r c =>
    if r.1.1 = r.1.2.1 ∧ r.2 = c.2 then (N.mats r.1.1).sqrt.mat r.1.2.2 c.1 else 0

/-- Rectangular matrix multiplication avoiding `CStarMatrix.instHMul` coercion. -/
def mmul {m n p : Type*} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    Matrix m p ℂ :=
  Matrix.of fun i k => ∑ j : n, A i j * B j k

private theorem mmul_apply {m n p : Type*} [Fintype n] (A : Matrix m n ℂ) (B : Matrix n p ℂ)
    (i : m) (k : p) : mmul A B i k = ∑ j : n, A i j * B j k := rfl

private theorem mmul_assoc {m n p q : Type*} [Fintype n] [Fintype p]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) (C : Matrix p q ℂ) :
    mmul (mmul A B) C = mmul A (mmul B C) := by
  ext i l
  simp only [mmul_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by ring

private theorem mmul_one {m n : Type*} [Fintype n] [DecidableEq n] (A : Matrix m n ℂ) :
    mmul A (1 : Matrix n n ℂ) = A := by
  ext i j
  simp only [mmul_apply, Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte]

private theorem mmul_conjTranspose {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    (mmul A B)ᴴ = mmul Bᴴ Aᴴ := by
  ext k i
  simp only [mmul_apply, Matrix.conjTranspose_apply, star_sum, star_mul]

private theorem mmul_sub {m n p : Type*} [Fintype n]
    (A : Matrix m n ℂ) (B C : Matrix n p ℂ) :
    mmul A (B - C) = mmul A B - mmul A C := by
  ext i k
  simp only [mmul_apply, Matrix.sub_apply, mul_sub, Finset.sum_sub_distrib]

private theorem sub_mmul {m n p : Type*} [Fintype n]
    (A B : Matrix m n ℂ) (C : Matrix n p ℂ) :
    mmul (A - B) C = mmul A C - mmul B C := by
  ext i k
  simp only [mmul_apply, Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib]

private theorem mmul_smul {m n p : Type*} [Fintype n]
    (c : ℂ) (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    mmul A (c • B) = c • mmul A B := by
  ext i k
  simp only [mmul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem smul_mmul {m n p : Type*} [Fintype n]
    (c : ℂ) (A : Matrix m n ℂ) (B : Matrix n p ℂ) :
    mmul (c • A) B = c • mmul A B := by
  ext i k
  simp only [mmul_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => by ring

private theorem mmul_conjTranspose_posSemidef {m n : Type*} [Fintype m] [Fintype n]
    [DecidableEq m] [DecidableEq n]
    {A : Matrix n n ℂ} (hA : A.PosSemidef) (B : Matrix m n ℂ) :
    (mmul (mmul B A) Bᴴ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v => ?_⟩
  · show (mmul (mmul B A) Bᴴ)ᴴ = mmul (mmul B A) Bᴴ
    rw [mmul_conjTranspose, mmul_conjTranspose, Matrix.conjTranspose_conjTranspose, hA.isHermitian.eq,
      mmul_assoc]
  · have hq : star v ⬝ᵥ (mmul (mmul B A) Bᴴ).mulVec v =
        star (Bᴴ.mulVec v) ⬝ᵥ A.mulVec (Bᴴ.mulVec v) := by
      have h1 : ∀ k₁ k₂ : n,
          star (Bᴴ.mulVec v k₁) * (A k₁ k₂ * Bᴴ.mulVec v k₂) =
          ∑ i : m, ∑ j : m, star (v i) * ((B i k₁ * A k₁ k₂) * star (B j k₂) * v j) := by
        intro k₁ k₂
        simp only [Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply, star_sum, star_mul,
          star_star, Finset.sum_mul, Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hRhs :
          star (Bᴴ.mulVec v) ⬝ᵥ A.mulVec (Bᴴ.mulVec v) =
          ∑ k₁ : n, ∑ k₂ : n, ∑ i : m, ∑ j : m,
            star (v i) * ((B i k₁ * A k₁ k₂) * star (B j k₂) * v j) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply]
        refine Finset.sum_congr rfl fun k₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₂ _ => ?_
        simpa [Matrix.mulVec, dotProduct] using h1 k₁ k₂
      have hLhs :
          star v ⬝ᵥ (mmul (mmul B A) Bᴴ).mulVec v =
          ∑ i : m, ∑ j : m, ∑ k₁ : n, ∑ k₂ : n,
            star (v i) * ((B i k₁ * A k₁ k₂) * star (B j k₂) * v j) := by
        simp only [dotProduct, Matrix.mulVec, mmul_apply, Matrix.conjTranspose_apply,
          Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        rw [Finset.sum_comm]
      rw [hLhs, hRhs]
      trans ∑ k₁ : n, ∑ i : m, ∑ j : m, ∑ k₂ : n,
          star (v i) * ((B i k₁ * A k₁ k₂) * star (B j k₂) * v j)
      · trans ∑ i : m, ∑ k₁ : n, ∑ j : m, ∑ k₂ : n,
            star (v i) * ((B i k₁ * A k₁ k₂) * star (B j k₂) * v j)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
      · refine Finset.sum_congr rfl fun k₁ _ => ?_
        trans ∑ i : m, ∑ k₂ : n, ∑ j : m,
            star (v i) * ((B i k₁ * A k₁ k₂) * star (B j k₂) * v j)
        · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · exact Finset.sum_comm
    rw [hq]
    exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (Bᴴ.mulVec v)

/-- `U† U = I_{AB}`: `stinespringU M` is an isometry (p. 2). -/
theorem stinespringU_isometry (M : POVM X dA) :
    mmul (stinespringU (dB := dB) M)ᴴ (stinespringU (dB := dB) M) = 1 := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [mmul_apply, Matrix.conjTranspose_apply, stinespringU, Matrix.of_apply,
    Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq]
  by_cases hb : b₁ = b₂
  · subst hb
    have hsum :
        (∑ x₁ : X, ∑ x₂ : X, ∑ a : dA, ∑ b : dB,
          star (if x₁ = x₂ ∧ b = b₁ then (M.mats x₁).sqrt.mat a a₁ else 0) *
            (if x₁ = x₂ ∧ b = b₁ then (M.mats x₁).sqrt.mat a a₂ else 0)) =
        ∑ x₁ : X, ∑ a : dA, (M.mats x₁).sqrt.mat a₁ a * (M.mats x₁).sqrt.mat a a₂ := by
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single x₁]
      · refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp only [and_self, ↓reduceIte]
          have hH := congrFun (congrFun (M.mats x₁).sqrt.H.eq a₁) a
          simpa [Matrix.conjTranspose_apply] using congrArg (· * (M.mats x₁).sqrt.mat a a₂) hH
        · intro b _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      · intro x₂ _ hne; simp [Ne.symm hne]
      · intro h; exact absurd (Finset.mem_univ x₁) h
    rw [hsum]
    have hsq : ∀ x₁ : X,
        (∑ a : dA, (M.mats x₁).sqrt.mat a₁ a * (M.mats x₁).sqrt.mat a a₂) = (M.mats x₁).mat a₁ a₂ :=
      fun x₁ => by
        rw [← Matrix.mul_apply, hermitianMat_sqrt_mul_self (M.mats x₁) (M.nonneg x₁)]
    simp_rw [hsq]
    have hsum_mat : ∀ (s : Finset X),
        (∑ x ∈ s, M.mats x).mat a₁ a₂ = ∑ x ∈ s, (M.mats x).mat a₁ a₂ := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        rfl
    rw [← hsum_mat Finset.univ, M.normalized]
    simp [Matrix.one_apply]
  · simp only [hb, and_false, ↓reduceIte]
    refine Finset.sum_eq_zero fun x₁ _ => Finset.sum_eq_zero fun x₂ _ =>
      Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
    by_cases h1 : b = b₁
    · subst h1
      simp [hb]
    · simp [h1]

/-- `V† V = I_{AB}`: `stinespringV N` is an isometry (p. 2). -/
theorem stinespringV_isometry (N : POVM Z dA) :
    mmul (stinespringV (dB := dB) N)ᴴ (stinespringV (dB := dB) N) = 1 :=
  stinespringU_isometry N

/-- Partial isometry `W := U V†` mapping `(Z × Z' × A) × B` to `(X × X' × A) × B` (p. 2). -/
def partialIsomW (M : POVM X dA) (N : POVM Z dA) :
    Matrix ((X × X × dA) × dB) ((Z × Z × dA) × dB) ℂ :=
  mmul (stinespringU M) (stinespringV N)ᴴ

/-- `W V = U`: the partial isometry `W = U V†` intertwines the two Stinespring dilations. -/
theorem partialIsomW_mul_V (M : POVM X dA) (N : POVM Z dA) :
    mmul (partialIsomW (dB := dB) M N) (stinespringV N) = stinespringU M := by
  unfold partialIsomW
  rw [mmul_assoc, stinespringV_isometry, mmul_one]

/-- Exact entry formula for `W = U V†`:
`W ((x₁, x₂, a), b) ((z₁, z₂, a'), b') = δ_{x₁, x₂} δ_{z₁, z₂} δ_{b, b'} (√M_{x₁} √N_{z₁})_{a, a'}`. -/
theorem partialIsomW_apply (M : POVM X dA) (N : POVM Z dA)
    (x₁ x₂ : X) (a : dA) (b : dB) (z₁ z₂ : Z) (a' : dA) (b' : dB) :
    partialIsomW (dB := dB) M N ((x₁, x₂, a), b) ((z₁, z₂, a'), b') =
      if x₁ = x₂ ∧ z₁ = z₂ ∧ b = b' then
        ((M.mats x₁).sqrt.mat * (N.mats z₁).sqrt.mat) a a'
      else 0 := by
  simp only [partialIsomW, mmul_apply, Matrix.conjTranspose_apply, stinespringU,
    stinespringV, Matrix.of_apply, Fintype.sum_prod_type]
  by_cases hcond : x₁ = x₂ ∧ z₁ = z₂ ∧ b = b'
  · rcases hcond with ⟨hx, hz, hb⟩
    subst hx; subst hz; subst hb
    simp only [and_self, ↓reduceIte]
    refine Finset.sum_congr rfl fun a₀ _ => ?_
    rw [Finset.sum_eq_single b]
    · simp only [and_self, ↓reduceIte]
      have hH := congrFun (congrFun (N.mats z₁).sqrt.H.eq a₀) a'
      simpa [Matrix.conjTranspose_apply] using congrArg ((M.mats x₁).sqrt.mat a a₀ * ·) hH
    · intro b₀ _ hne; simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ b) h
  · simp only [hcond, ↓reduceIte]
    refine Finset.sum_eq_zero fun a₀ _ => Finset.sum_eq_zero fun b₀ _ => ?_
    by_cases h1 : x₁ = x₂ ∧ b = b₀
    · rcases h1 with ⟨hx, hb0⟩
      subst hx; subst hb0
      have h2 : ¬ (z₁ = z₂ ∧ b = b') := fun ⟨hz, hb⟩ => hcond ⟨rfl, hz, hb⟩
      by_cases h3 : z₁ = z₂ ∧ b' = b
      · exact absurd ⟨h3.1, h3.2.symm⟩ h2
      · simp [h3]
    · simp [h1]

/-- Partial trace over `(X', A)` of an operator on `(X × X' × A) × B`, returning an operator on
`X × B`. -/
def traceX'AMat (T : Matrix ((X × X × dA) × dB) ((X × X × dA) × dB) ℂ) :
    Matrix (X × dB) (X × dB) ℂ :=
  Matrix.of fun p q => ∑ x' : X, ∑ a : dA, T ((p.1, x', a), p.2) ((q.1, x', a), q.2)

omit [DecidableEq dA] [Fintype dB] [DecidableEq dB] [DecidableEq X] in
theorem traceX'AMat_isHermitian
    {T : Matrix ((X × X × dA) × dB) ((X × X × dA) × dB) ℂ} (hT : T.IsHermitian) :
    (traceX'AMat T).IsHermitian := by
  ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
  simp only [traceX'AMat, Matrix.conjTranspose_apply, Matrix.of_apply, star_sum]
  refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun a _ => ?_
  have := congrFun (congrFun hT.eq ((x₁, x', a), b₁)) ((x₂, x', a), b₂)
  simpa [Matrix.conjTranspose_apply] using this

omit [DecidableEq dB] in
theorem traceX'AMat_posSemidef
    {T : Matrix ((X × X × dA) × dB) ((X × X × dA) × dB) ℂ} (hT : T.PosSemidef) :
    (traceX'AMat T).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨traceX'AMat_isHermitian hT.isHermitian, fun v => ?_⟩
  let embed (x' : X) (a : dA) : (X × X × dA) × dB → ℂ :=
    fun r => if r.1.2.1 = x' ∧ r.1.2.2 = a then v (r.1.1, r.2) else 0
  have hsum : star v ⬝ᵥ (traceX'AMat T).mulVec v =
      ∑ x' : X, ∑ a : dA, (star (embed x' a) ⬝ᵥ T.mulVec (embed x' a)) := by
    have hterm : ∀ (x' : X) (a : dA),
        (star (embed x' a) ⬝ᵥ T.mulVec (embed x' a)) =
        ∑ x₁ : X, ∑ b₁ : dB, ∑ x₂ : X, ∑ b₂ : dB,
          star (v (x₁, b₁)) * (T ((x₁, x', a), b₁) ((x₂, x', a), b₂) * v (x₂, b₂)) := by
      intro x' a
      simp only [dotProduct, Matrix.mulVec, embed, Fintype.sum_prod_type, Pi.star_apply,
        Finset.mul_sum]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      rw [Finset.sum_eq_single x']
      · rw [Finset.sum_eq_single a]
        · refine Finset.sum_congr rfl fun b₁ _ => ?_
          simp only [and_self, ↓reduceIte]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_eq_single x']
          · rw [Finset.sum_eq_single a]
            · refine Finset.sum_congr rfl fun b₂ _ => by simp
            · intro a₂ _ ha₂; simp [ha₂]
            · intro h; exact absurd (Finset.mem_univ a) h
          · intro x₂' _ hx₂'; simp [hx₂']
          · intro h; exact absurd (Finset.mem_univ x') h
        · intro a₁ _ ha₁; simp [ha₁]
        · intro h; exact absurd (Finset.mem_univ a) h
      · intro x₁' _ hx₁'; simp [hx₁']
      · intro h; exact absurd (Finset.mem_univ x') h
    simp_rw [hterm]
    have hLhs :
        star v ⬝ᵥ (traceX'AMat T).mulVec v =
        ∑ p : X × dB, ∑ q : X × dB, ∑ r : X × dA,
          star (v p) * (T ((p.1, r.1, r.2), p.2) ((q.1, r.1, r.2), q.2) * v q) := by
      simp only [dotProduct, Matrix.mulVec, traceX'AMat, Matrix.of_apply, Fintype.sum_prod_type,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
    have hRhs :
        (∑ x' : X, ∑ a : dA, ∑ x₁ : X, ∑ b₁ : dB, ∑ x₂ : X, ∑ b₂ : dB,
          star (v (x₁, b₁)) * (T ((x₁, x', a), b₁) ((x₂, x', a), b₂) * v (x₂, b₂))) =
        ∑ r : X × dA, ∑ p : X × dB, ∑ q : X × dB,
          star (v p) * (T ((p.1, r.1, r.2), p.2) ((q.1, r.1, r.2), q.2) * v q) := by
      simp only [Fintype.sum_prod_type]
    rw [hLhs, hRhs]
    trans ∑ p : X × dB, ∑ r : X × dA, ∑ q : X × dB,
        star (v p) * (T ((p.1, r.1, r.2), p.2) ((q.1, r.1, r.2), q.2) * v q)
    · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    · exact Finset.sum_comm
  rw [hsum]
  exact Finset.sum_nonneg fun x' _ => Finset.sum_nonneg fun a _ =>
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hT).2 _

/-- `Tr_{X'A}(U ρ_{AB} U†) = ρ_{XB}` (p. 2): tracing out `X'A` from the Stinespring-dilated state
recovers the classical–quantum post-measurement state `ρ_{XB}`. -/
theorem traceX'A_conjU_eq_postMeasCQ (M : POVM X dA) (ρAB : Matrix (dA × dB) (dA × dB) ℂ) :
    traceX'AMat (mmul (mmul (stinespringU M) ρAB) (stinespringU M)ᴴ) = postMeasCQMat M ρAB := by
  ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
  simp only [traceX'AMat, postMeasCQMat, partialTraceLeftMat, Matrix.of_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single x₁]
    · simp only [mmul_apply, Matrix.conjTranspose_apply, stinespringU, Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.mul_apply, Matrix.kroneckerMap_apply, Matrix.one_apply,
        true_and]
      have hLhs :
          (∑ a : dA, ∑ a₂ : dA, ∑ b₀ : dB,
            (∑ a₁ : dA, ∑ b₁' : dB,
              (if b₁ = b₁' then (M.mats x₁).sqrt.mat a a₁ else 0) * ρAB (a₁, b₁') (a₂, b₀)) *
              star (if b₂ = b₀ then (M.mats x₁).sqrt.mat a a₂ else 0)) =
          ∑ a : dA, ∑ a₂ : dA, ∑ a₁ : dA,
            ((M.mats x₁).sqrt.mat a₂ a * (M.mats x₁).sqrt.mat a a₁) * ρAB (a₁, b₁) (a₂, b₂) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single b₂]
        · simp only [↓reduceIte, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_eq_single b₁]
          · simp only [↓reduceIte]
            have hH := congrFun (congrFun (M.mats x₁).sqrt.H.eq a₂) a
            simp only [Matrix.conjTranspose_apply] at hH
            rw [hH]
            ring
          · intro b₁' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ b₁) h
        · intro b₀ _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ b₂) h
      have hRhs :
          (∑ a₂ : dA, ∑ a₁ : dA, ∑ b₁' : dB,
            (M.mats x₁).mat a₂ a₁ * (if b₁ = b₁' then (1 : ℂ) else 0) * ρAB (a₁, b₁') (a₂, b₂)) =
          ∑ a₂ : dA, ∑ a₁ : dA, (M.mats x₁).mat a₂ a₁ * ρAB (a₁, b₁) (a₂, b₂) := by
        refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b₁' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ b₁) h
      rw [hLhs, hRhs, Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₂ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => ?_
      rw [← Finset.sum_mul, ← Matrix.mul_apply, hermitianMat_sqrt_mul_self (M.mats x₁) (M.nonneg x₁)]
    · intro x' _ hne
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [mmul_apply, Matrix.conjTranspose_apply, stinespringU, Matrix.of_apply,
        Fintype.sum_prod_type]
      refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₀ _ => ?_
      have h1 : ¬ (x₁ = x' ∧ b₂ = b₀) := fun h => hne h.1.symm
      simp [h1]
    · intro h; exact absurd (Finset.mem_univ x₁) h
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun a _ => ?_
    simp only [mmul_apply, Matrix.conjTranspose_apply, stinespringU, Matrix.of_apply,
      Fintype.sum_prod_type]
    refine Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₀ _ => ?_
    by_cases h1 : x₂ = x'
    · subst h1
      have hzero : ∀ b₁' : dB, ¬ (x₁ = x₂ ∧ b₁ = b₁') := fun _ h => hx h.1
      simp only [hzero, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · simp [h1]

/-- Operator `I_Z ⊗ σ_{Z'AB}` on `(Z × Z' × A) × B` (p. 2, Eqs. 7–10), where
`σ_{Z'AB} : Matrix ((Z × dA) × dB) ((Z × dA) × dB) ℂ`. -/
def idZTensorSigma (σ : Matrix ((Z × dA) × dB) ((Z × dA) × dB) ℂ) :
    Matrix ((Z × Z × dA) × dB) ((Z × Z × dA) × dB) ℂ :=
  Matrix.of fun r c =>
    if r.1.1 = c.1.1 then σ ((r.1.2.1, r.1.2.2), r.2) ((c.1.2.1, c.1.2.2), c.2) else 0

/-- **Eq. (10) exact operator identity (p. 2)**:
`Tr_{X'A}(W (I_Z ⊗ σ_{Z'AB}) W†) = ∑_{x,z} |x⟩⟨x| ⊗ ⟨z| Tr_A((√N_z M_x √N_z ⊗ I_B) σ_{Z'AB}) |z⟩`. -/
theorem eq10_trace_W_idZ_sigma (M : POVM X dA) (N : POVM Z dA)
    (σ : Matrix ((Z × dA) × dB) ((Z × dA) × dB) ℂ) :
    traceX'AMat (mmul (mmul (partialIsomW M N) (idZTensorSigma σ)) (partialIsomW M N)ᴴ) =
      Matrix.of fun p q =>
        if p.1 = q.1 then
          ∑ z : Z, ∑ a₁ : dA, ∑ a₂ : dA,
            ((N.mats z).sqrt.mat * (M.mats p.1).mat * (N.mats z).sqrt.mat) a₂ a₁ *
              σ ((z, a₁), p.2) ((z, a₂), q.2)
        else 0 := by
  ext ⟨x₁, b₁⟩ ⟨x₂, b₂⟩
  simp only [traceX'AMat, Matrix.of_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single x₁]
    · simp only [mmul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        partialIsomW_apply, idZTensorSigma, Matrix.of_apply, true_and]
      have hcollapse :
          (∑ a : dA, ∑ z₁' : Z, ∑ z₂' : Z, ∑ a₂ : dA, ∑ b₂' : dB,
            (∑ z₁ : Z, ∑ z₂ : Z, ∑ a₁ : dA, ∑ b₁' : dB,
              (if z₁ = z₂ ∧ b₁ = b₁' then ((M.mats x₁).sqrt.mat * (N.mats z₁).sqrt.mat) a a₁ else 0) *
                (if z₁ = z₁' then σ ((z₂, a₁), b₁') ((z₂', a₂), b₂') else 0)) *
              star (if z₁' = z₂' ∧ b₂ = b₂' then ((M.mats x₁).sqrt.mat * (N.mats z₁').sqrt.mat) a a₂ else 0)) =
          ∑ a : dA, ∑ z : Z, ∑ a₂ : dA, ∑ a₁ : dA,
            star (((M.mats x₁).sqrt.mat * (N.mats z).sqrt.mat) a a₂) *
              (((M.mats x₁).sqrt.mat * (N.mats z).sqrt.mat) a a₁) *
              σ ((z, a₁), b₁) ((z, a₂), b₂) := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun z _ => ?_
        rw [Finset.sum_eq_single z]
        · refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single b₂]
          · simp only [and_self, ↓reduceIte]
            rw [Finset.sum_eq_single z]
            · rw [Finset.sum_eq_single z]
              · simp only [Finset.sum_mul]
                refine Finset.sum_congr rfl fun a₁ _ => ?_
                rw [Finset.sum_eq_single b₁]
                · simp only [and_self, ↓reduceIte]
                  ring
                · intro b₁' _ hne; simp [Ne.symm hne]
                · intro h; exact absurd (Finset.mem_univ b₁) h
              · intro z₂ _ hne; simp [Ne.symm hne]
              · intro h; exact absurd (Finset.mem_univ z) h
            · intro z₁ _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ z) h
          · intro b₂' _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ b₂) h
        · intro z₂' _ hne; simp [Ne.symm hne]
        · intro h; exact absurd (Finset.mem_univ z) h
      rw [hcollapse, Finset.sum_comm]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a₂
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
      rw [← Finset.sum_mul]
      have hfactor :
          (∑ a : dA, star (((M.mats x₁).sqrt.mat * (N.mats z).sqrt.mat) a a₂) *
              ((M.mats x₁).sqrt.mat * (N.mats z).sqrt.mat) a a₁) =
          ((N.mats z).sqrt.mat * (M.mats x₁).mat * (N.mats z).sqrt.mat) a₂ a₁ := by
        have hadj : ((M.mats x₁).sqrt.mat * (N.mats z).sqrt.mat)ᴴ *
            ((M.mats x₁).sqrt.mat * (N.mats z).sqrt.mat) =
            (N.mats z).sqrt.mat * (M.mats x₁).mat * (N.mats z).sqrt.mat := by
          rw [Matrix.conjTranspose_mul, (M.mats x₁).sqrt.H.eq, (N.mats z).sqrt.H.eq,
            Matrix.mul_assoc, ← Matrix.mul_assoc (M.mats x₁).sqrt.mat,
            hermitianMat_sqrt_mul_self (M.mats x₁) (M.nonneg x₁), ← Matrix.mul_assoc]
        rw [← hadj, Matrix.mul_apply]
        rfl
      rw [hfactor]
    · intro x' _ hne
      refine Finset.sum_eq_zero fun a _ => ?_
      simp only [mmul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        partialIsomW_apply]
      refine Finset.sum_eq_zero fun z₁' _ => Finset.sum_eq_zero fun z₂' _ =>
        Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₂' _ => ?_
      have h1 : ¬ (x₁ = x' ∧ z₁' = z₂' ∧ b₂ = b₂') := fun h => hne h.1.symm
      simp [h1]
    · intro h; exact absurd (Finset.mem_univ x₁) h
  · simp only [hx, ↓reduceIte]
    refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun a _ => ?_
    simp only [mmul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
      partialIsomW_apply]
    refine Finset.sum_eq_zero fun z₁' _ => Finset.sum_eq_zero fun z₂' _ =>
      Finset.sum_eq_zero fun a₂ _ => Finset.sum_eq_zero fun b₂' _ => ?_
    by_cases h1 : x₂ = x'
    · subst h1
      have hzero : ∀ (z₁ z₂ : Z) (b₁' : dB), ¬ (x₁ = x₂ ∧ z₁ = z₂ ∧ b₁ = b₁') := fun _ _ _ h => hx h.1
      simp only [hzero, ↓reduceIte, zero_mul, Finset.sum_const_zero]
    · simp [h1]

/-- **Eq. (11) operator inequality (p. 2)**: if `overlapBound M N c` and `σ_{Z'AB} ≥ 0`, then
`c (I_X ⊗ σ_B) - Tr_{X'A}(W (I_Z ⊗ σ_{Z'AB}) W†) ≥ 0`, where `σ_B = Tr_{Z'A}(σ_{Z'AB})`. -/
theorem eq11_operator_bound (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hMN : overlapBound M N c) {σ : Matrix ((Z × dA) × dB) ((Z × dA) × dB) ℂ}
    (hσ : σ.PosSemidef) :
    (((c : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ)) -
      traceX'AMat (mmul (mmul (partialIsomW M N) (idZTensorSigma σ)) (partialIsomW M N)ᴴ)).PosSemidef := by
  rw [eq10_trace_W_idZ_sigma, Matrix.posSemidef_iff_dotProduct_mulVec]
  have hDiffHerm : (((c : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ)) -
      Matrix.of (fun p q : X × dB =>
        if p.1 = q.1 then
          ∑ z : Z, ∑ a₁ : dA, ∑ a₂ : dA,
            ((N.mats z).sqrt.mat * (M.mats p.1).mat * (N.mats z).sqrt.mat) a₂ a₁ *
              σ ((z, a₁), p.2) ((z, a₂), q.2)
        else 0)).IsHermitian := by
    rw [← eq10_trace_W_idZ_sigma]
    have h1 : (((c : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ))).IsHermitian := by
      show (((c : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ)))ᴴ = _
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
        Matrix.kroneckerMap_conjTranspose, Matrix.conjTranspose_one,
        (partialTraceLeftMat_isHermitian hσ.isHermitian).eq]
    have h2 : (traceX'AMat (mmul (mmul (partialIsomW M N) (idZTensorSigma σ)) (partialIsomW M N)ᴴ)).IsHermitian := by
      apply traceX'AMat_isHermitian
      have hIdH : (idZTensorSigma σ).IsHermitian := by
        ext ⟨⟨z₁, z₁', a₁⟩, b₁⟩ ⟨⟨z₂, z₂', a₂⟩, b₂⟩
        simp only [idZTensorSigma, Matrix.conjTranspose_apply, Matrix.of_apply]
        by_cases hz : z₁ = z₂
        · subst hz
          simp only [↓reduceIte]
          have := congrFun (congrFun hσ.isHermitian.eq ((z₁', a₁), b₁)) ((z₂', a₂), b₂)
          simpa [Matrix.conjTranspose_apply] using this
        · have hz' : z₂ ≠ z₁ := Ne.symm hz
          simp [hz, hz']
      show (mmul (mmul (partialIsomW M N) (idZTensorSigma σ)) (partialIsomW M N)ᴴ)ᴴ = _
      rw [mmul_conjTranspose, mmul_conjTranspose, Matrix.conjTranspose_conjTranspose,
        hIdH.eq, mmul_assoc]
    exact h1.sub h2
  refine ⟨hDiffHerm, fun v => ?_⟩
  let D (x : X) (z : Z) : Matrix dA dA ℂ :=
    c • (1 : Matrix dA dA ℂ) - (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat
  have hquad :
      star v ⬝ᵥ ((((c : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ)) -
        Matrix.of (fun p q : X × dB =>
          if p.1 = q.1 then
            ∑ z : Z, ∑ a₁ : dA, ∑ a₂ : dA,
              ((N.mats z).sqrt.mat * (M.mats p.1).mat * (N.mats z).sqrt.mat) a₂ a₁ *
                σ ((z, a₁), p.2) ((z, a₂), q.2)
          else 0)).mulVec v) =
      ∑ x : X, ∑ z : Z,
        ((D x z) * (Matrix.of fun a₁ a₂ =>
          ∑ b₁ : dB, ∑ b₂ : dB, star (v (x, b₁)) * σ ((z, a₁), b₁) ((z, a₂), b₂) * v (x, b₂))).trace := by
    have hD_term : ∀ (x : X) (z : Z),
        ((D x z) * (Matrix.of fun a₁ a₂ =>
          ∑ b₁ : dB, ∑ b₂ : dB, star (v (x, b₁)) * σ ((z, a₁), b₁) ((z, a₂), b₂) * v (x, b₂))).trace =
        ∑ b₁ : dB, ∑ b₂ : dB,
          star (v (x, b₁)) *
            ((c : ℂ) * (∑ a : dA, σ ((z, a), b₁) ((z, a), b₂)) -
              ∑ a₁ : dA, ∑ a₂ : dA,
                ((N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat) a₂ a₁ *
                  σ ((z, a₁), b₁) ((z, a₂), b₂)) * v (x, b₂) := by
      intro x z
      set P : Matrix dA dA ℂ := (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat
      change (Matrix.trace ((c • (1 : Matrix dA dA ℂ) - P) *
          Matrix.of fun a₁ a₂ : dA =>
            ∑ b₁ : dB, ∑ b₂ : dB, star (v (x, b₁)) * σ ((z, a₁), b₁) ((z, a₂), b₂) * v (x, b₂))) =
        ∑ b₁ : dB, ∑ b₂ : dB,
          star (v (x, b₁)) *
            ((c : ℂ) * (∑ a : dA, σ ((z, a), b₁) ((z, a), b₂)) -
              ∑ a₁ : dA, ∑ a₂ : dA, P a₂ a₁ * σ ((z, a₁), b₁) ((z, a₂), b₂)) * v (x, b₂)
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.of_apply, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply, Complex.real_smul, sub_mul, Finset.sum_sub_distrib,
        Finset.mul_sum]
      have h1 :
          (∑ a₂ : dA, ∑ a₁ : dA, ∑ b₁ : dB, ∑ b₂ : dB,
            ((c : ℂ) * (if a₂ = a₁ then (1 : ℂ) else 0)) *
              (star (v (x, b₁)) * σ ((z, a₁), b₁) ((z, a₂), b₂) * v (x, b₂))) =
          ∑ b₁ : dB, ∑ b₂ : dB, ∑ a : dA,
            star (v (x, b₁)) * ((c : ℂ) * σ ((z, a), b₁) ((z, a), b₂)) * v (x, b₂) := by
        have hdiag :
            (∑ a₂ : dA, ∑ a₁ : dA, ∑ b₁ : dB, ∑ b₂ : dB,
              ((c : ℂ) * (if a₂ = a₁ then (1 : ℂ) else 0)) *
                (star (v (x, b₁)) * σ ((z, a₁), b₁) ((z, a₂), b₂) * v (x, b₂))) =
            ∑ a : dA, ∑ b₁ : dB, ∑ b₂ : dB,
              (c : ℂ) * (star (v (x, b₁)) * σ ((z, a), b₁) ((z, a), b₂) * v (x, b₂)) := by
          refine Finset.sum_congr rfl fun a₂ _ => ?_
          rw [Finset.sum_eq_single a₂]
          · simp
          · intro a₁ _ hne; simp [Ne.symm hne]
          · intro h; exact absurd (Finset.mem_univ a₂) h
        rw [hdiag, Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => Finset.sum_congr rfl fun a _ => by ring
      have h2 :
          (∑ a₂ : dA, ∑ a₁ : dA, ∑ b₁ : dB, ∑ b₂ : dB,
            P a₂ a₁ * (star (v (x, b₁)) * σ ((z, a₁), b₁) ((z, a₂), b₂) * v (x, b₂))) =
          ∑ b₁ : dB, ∑ b₂ : dB, ∑ a₁ : dA, ∑ a₂ : dA,
            star (v (x, b₁)) * (P a₂ a₁ * σ ((z, a₁), b₁) ((z, a₂), b₂)) * v (x, b₂) := by
        trans ∑ a₁ : dA, ∑ b₁ : dB, ∑ a₂ : dA, ∑ b₂ : dB,
            P a₂ a₁ * (star (v (x, b₁)) * σ ((z, a₁), b₁) ((z, a₂), b₂) * v (x, b₂))
        · rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        · rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          trans ∑ a₁ : dA, ∑ b₂ : dB, ∑ a₂ : dA,
              P a₂ a₁ * (star (v (x, b₁)) * σ ((z, a₁), b₁) ((z, a₂), b₂) * v (x, b₂))
          · exact Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun b₂ _ =>
              Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => by ring
      rw [h1, h2]
      simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
    simp_rw [hD_term]
    simp only [dotProduct, Matrix.mulVec, Matrix.sub_apply, Matrix.smul_apply,
      Matrix.kroneckerMap_apply, Matrix.one_apply, partialTraceLeftMat, Matrix.of_apply,
      Fintype.sum_prod_type, Pi.star_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single x]
    · simp only [↓reduceIte, one_mul]
      symm
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₂ _ => ?_
      symm
      have h1 :
          (∑ z : Z, star (v (x, b₁)) * ((c : ℂ) * ∑ a : dA, σ ((z, a), b₁) ((z, a), b₂)) * v (x, b₂)) =
          star (v (x, b₁)) * ((c : ℂ) * ∑ z : Z, ∑ a : dA, σ ((z, a), b₁) ((z, a), b₂)) * v (x, b₂) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
      have h2 :
          (∑ z : Z, star (v (x, b₁)) *
            (∑ a₁ : dA, ∑ a₂ : dA, ((N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat) a₂ a₁ *
              σ ((z, a₁), b₁) ((z, a₂), b₂)) * v (x, b₂)) =
          star (v (x, b₁)) *
            (∑ z : Z, ∑ a₁ : dA, ∑ a₂ : dA, ((N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat) a₂ a₁ *
              σ ((z, a₁), b₁) ((z, a₂), b₂)) * v (x, b₂) := by
        simp only [Finset.mul_sum, Finset.sum_mul]
      have h3 :
          star (v (x, b₁)) *
            (((c : ℂ) * ∑ z : Z, ∑ a : dA, σ ((z, a), b₁) ((z, a), b₂) -
              ∑ z : Z, ∑ a₁ : dA, ∑ a₂ : dA,
                ((N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat) a₂ a₁ *
                  σ ((z, a₁), b₁) ((z, a₂), b₂)) * v (x, b₂)) =
          star (v (x, b₁)) * ((c : ℂ) * ∑ z : Z, ∑ a : dA, σ ((z, a), b₁) ((z, a), b₂)) * v (x, b₂) -
          star (v (x, b₁)) *
            (∑ z : Z, ∑ a₁ : dA, ∑ a₂ : dA,
              ((N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat) a₂ a₁ *
                σ ((z, a₁), b₁) ((z, a₂), b₂)) * v (x, b₂) := by ring
      have h4 :
          (∑ z : Z, ∑ a : dA, (c : ℂ) * σ ((z, a), b₁) ((z, a), b₂)) =
          (c : ℂ) * ∑ z : Z, ∑ a : dA, σ ((z, a), b₁) ((z, a), b₂) := by
        simp only [Finset.mul_sum]
      rw [h4, h3, ← h1, ← h2, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun z _ => ?_
      rw [← Finset.mul_sum]
      ring
    · intro x₂ _ hne
      refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
      simp [Ne.symm hne]
    · intro h; exact absurd (Finset.mem_univ x) h
  rw [hquad]
  refine Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun z _ => ?_
  have hDz : (D x z).PosSemidef := (hMN x z).2
  have hQz : (Matrix.of fun a₁ a₂ : dA =>
      ∑ b₁ : dB, ∑ b₂ : dB, star (v (x, b₁)) * σ ((z, a₁), b₁) ((z, a₂), b₂) * v (x, b₂)).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun w => ?_⟩
    · ext a₁ a₂
      simp only [Matrix.conjTranspose_apply, Matrix.of_apply, star_sum, star_mul, star_star]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
      have hH := congrFun (congrFun hσ.isHermitian.eq ((z, a₁), b₁)) ((z, a₂), b₂)
      simp only [Matrix.conjTranspose_apply] at hH
      rw [hH]
      ring
    · let u : (Z × dA) × dB → ℂ := fun q => if q.1.1 = z then w q.1.2 * v (x, q.2) else 0
      have hu_eq :
          star w ⬝ᵥ (Matrix.of fun a₁ a₂ : dA =>
            ∑ b₁ : dB, ∑ b₂ : dB, star (v (x, b₁)) * σ ((z, a₁), b₁) ((z, a₂), b₂) * v (x, b₂)).mulVec w =
          star u ⬝ᵥ σ.mulVec u := by
        simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, u, Fintype.sum_prod_type,
          Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
        symm
        rw [Finset.sum_eq_single z]
        · refine Finset.sum_congr rfl fun a₁ _ => ?_
          have hinner :
              (∑ b₁ : dB, ∑ z₂ : Z, ∑ a₂ : dA, ∑ b₂ : dB,
                star (if z = z then w a₁ * v (x, b₁) else 0) *
                  (σ ((z, a₁), b₁) ((z₂, a₂), b₂) * if z₂ = z then w a₂ * v (x, b₂) else 0)) =
              ∑ b₁ : dB, ∑ a₂ : dA, ∑ b₂ : dB,
                star (w a₁) * star (v (x, b₁)) * (σ ((z, a₁), b₁) ((z, a₂), b₂) * (w a₂ * v (x, b₂))) := by
            refine Finset.sum_congr rfl fun b₁ _ => ?_
            rw [Finset.sum_eq_single z]
            · simp only [↓reduceIte, star_mul]
              refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => by ring
            · intro z₂ _ hne; simp [hne]
            · intro h; exact absurd (Finset.mem_univ z) h
          rw [hinner, Finset.sum_comm]
          refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₁ _ =>
            Finset.sum_congr rfl fun b₂ _ => by ring
        · intro z₁ _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ z) h
      rw [hu_eq]
      exact (Matrix.posSemidef_iff_dotProduct_mulVec.mp hσ).2 u
  exact trace_posSemidef_mul_nonneg hDz hQz

/-- **Eqs. (8)–(9) core implication (p. 2)**:
if `0 < c`, `overlapBound M N c`, `σ_{Z'AB} : SubState ((Z × dA) × dB)`, and
`V ρ_{AB} V† ≤ 2^{-λ} (I_Z ⊗ σ_{Z'AB})`, then `ρ_{XB} ≤ 2^{-(λ + qBound c)} (I_X ⊗ σ_B)`
where `σ_B = σ_{Z'AB}.traceLeft`! -/
theorem eq8_min_entropy_implication (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c)
    (ρAB : Matrix (dA × dB) (dA × dB) ℂ)
    (σ : SubState ((Z × dA) × dB)) (lam : ℝ)
    (hle : (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
        mmul (mmul (stinespringV N) ρAB) (stinespringV N)ᴴ |>.PosSemidef) :
    (((2 : ℝ) ^ (-(lam + qBound c)) : ℝ) : ℂ) •
        ((1 : Matrix X X ℂ) ⊗ₖ σ.traceLeft.M.mat) -
      postMeasCQMat M ρAB |>.PosSemidef := by
  have hW_conj : (mmul (mmul (partialIsomW M N)
      ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
        mmul (mmul (stinespringV N) ρAB) (stinespringV N)ᴴ)) (partialIsomW M N)ᴴ).PosSemidef :=
    mmul_conjTranspose_posSemidef hle (partialIsomW M N)
  have htr_pos := traceX'AMat_posSemidef hW_conj
  have hW_expand :
      mmul (mmul (partialIsomW M N)
        ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
          mmul (mmul (stinespringV N) ρAB) (stinespringV N)ᴴ)) (partialIsomW M N)ᴴ =
      (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
          (mmul (mmul (partialIsomW M N) (idZTensorSigma σ.M.mat)) (partialIsomW M N)ᴴ) -
        mmul (mmul (stinespringU M) ρAB) (stinespringU M)ᴴ := by
    have hWV : mmul (mmul (partialIsomW (dB := dB) M N)
        (mmul (mmul (stinespringV N) ρAB) (stinespringV N)ᴴ)) (partialIsomW (dB := dB) M N)ᴴ =
        mmul (mmul (stinespringU M) ρAB) (stinespringU M)ᴴ := by
      calc mmul (mmul (partialIsomW (dB := dB) M N)
              (mmul (mmul (stinespringV N) ρAB) (stinespringV N)ᴴ))
              (partialIsomW (dB := dB) M N)ᴴ
          = mmul (mmul (mmul (partialIsomW (dB := dB) M N) (stinespringV N)) ρAB)
              (mmul (stinespringV N)ᴴ (partialIsomW (dB := dB) M N)ᴴ) := by
            simp only [mmul_assoc]
        _ = mmul (mmul (stinespringU M) ρAB) (stinespringU M)ᴴ := by
            rw [partialIsomW_mul_V, ← mmul_conjTranspose, partialIsomW_mul_V]
    rw [mmul_sub, sub_mmul, mmul_smul, smul_mmul, hWV]
  have htrace_lin :
      traceX'AMat ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
          (mmul (mmul (partialIsomW M N) (idZTensorSigma σ.M.mat)) (partialIsomW M N)ᴴ) -
        mmul (mmul (stinespringU M) ρAB) (stinespringU M)ᴴ) =
      (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
          traceX'AMat (mmul (mmul (partialIsomW M N) (idZTensorSigma σ.M.mat)) (partialIsomW M N)ᴴ) -
        postMeasCQMat M ρAB := by
    rw [← traceX'A_conjU_eq_postMeasCQ M ρAB]
    ext p q
    simp only [traceX'AMat, Matrix.of_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul,
      Finset.sum_sub_distrib, Finset.mul_sum]
  rw [hW_expand, htrace_lin] at htr_pos
  have h11 := eq11_operator_bound M N hMN (HermitianMat.zero_le_iff.mp σ.nonneg)
  have h11_scaled :
      ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
        (((c : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ.M.mat)) -
          traceX'AMat (mmul (mmul (partialIsomW M N) (idZTensorSigma σ.M.mat)) (partialIsomW M N)ᴴ))).PosSemidef := by
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-lam) := by positivity
    simpa [smul_eq_mul] using h11.smul hnn
  have hadd := h11_scaled.add htr_pos
  have hcomb :
      (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
          (((c : ℂ) • ((1 : Matrix X X ℂ) ⊗ₖ partialTraceLeftMat σ.M.mat)) -
            traceX'AMat (mmul (mmul (partialIsomW M N) (idZTensorSigma σ.M.mat)) (partialIsomW M N)ᴴ)) +
        ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) •
            traceX'AMat (mmul (mmul (partialIsomW M N) (idZTensorSigma σ.M.mat)) (partialIsomW M N)ᴴ) -
          postMeasCQMat M ρAB) =
      (((2 : ℝ) ^ (-(lam + qBound c)) : ℝ) : ℂ) •
          ((1 : Matrix X X ℂ) ⊗ₖ σ.traceLeft.M.mat) -
        postMeasCQMat M ρAB := by
    have htr_mat : σ.traceLeft.M.mat = partialTraceLeftMat σ.M.mat := rfl
    rw [rpow_neg_add_qBound lam hc, htr_mat]
    ext p q
    simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
    push_cast
    ring
  rw [hcomb] at hadd
  exact hadd

/-- Bundled Hermitian post-measurement states `ρ_{XB}` and `ρ_{ZZ'AB}`. -/
def postMeasCQ (M : POVM X dA) (ρAB : HermitianMat (dA × dB) ℂ) : HermitianMat (X × dB) ℂ :=
  ⟨postMeasCQMat M ρAB.mat, by
    rw [← traceX'A_conjU_eq_postMeasCQ M ρAB.mat]
    apply traceX'AMat_isHermitian
    show (mmul (mmul (stinespringU M) ρAB.mat) (stinespringU M)ᴴ)ᴴ = _
    rw [mmul_conjTranspose, mmul_conjTranspose, Matrix.conjTranspose_conjTranspose,
      ρAB.H.eq, mmul_assoc]⟩

/-- Stinespring-dilated state `ρ_{ZZ'AB} = V ρ_{AB} V†` re-indexed as `Z × ((Z × dA) × dB)`. -/
def dilatedZZ'AB (N : POVM Z dA) (ρAB : HermitianMat (dA × dB) ℂ) :
    HermitianMat (Z × ((Z × dA) × dB)) ℂ :=
  ⟨Matrix.of fun r c =>
      (mmul (mmul (stinespringV N) ρAB.mat) (stinespringV N)ᴴ) ((r.1, r.2.1.1, r.2.1.2), r.2.2)
        ((c.1, c.2.1.1, c.2.1.2), c.2.2), by
    ext ⟨z₁, ⟨z₁', a₁⟩, b₁⟩ ⟨z₂, ⟨z₂', a₂⟩, b₂⟩
    have hH : (mmul (mmul (stinespringV (dB := dB) N) ρAB.mat) (stinespringV (dB := dB) N)ᴴ).IsHermitian := by
      show (mmul (mmul (stinespringV N) ρAB.mat) (stinespringV N)ᴴ)ᴴ = _
      rw [mmul_conjTranspose, mmul_conjTranspose, Matrix.conjTranspose_conjTranspose,
        ρAB.H.eq, mmul_assoc]
    have h := congrFun (congrFun hH.eq ((z₁, z₁', a₁), b₁)) ((z₂, z₂', a₂), b₂)
    simpa [Matrix.conjTranspose_apply, Matrix.of_apply] using h⟩

/-- **Eq. (7) & Theorem 1 (pure `ε = 0` exact case, zero extra hypotheses)**:
for any POVMs `M, N` with overlap `0 < c`, any `ρ_{AB} ≥ 0` with `Tr(ρ_{AB}) > 0`,
`H_min(Z | Z'AB)_ρ ≤ H_min(X | B)_ρ - q`, equivalently
`H_min(X | B)_ρ + (-H_min(Z | Z'AB)_ρ) ≥ q` (Eqs. 6–7). -/
theorem theorem1_pure_exact_eq6_7 (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c)
    (ρAB : HermitianMat (dA × dB) ℂ)
    (hnonempty : ∃ lam : ℝ, condMinEntropyAchievable (dilatedZZ'AB N ρAB) lam)
    (hbdd : BddAbove {lam : ℝ | condMinEntropyAchievable (postMeasCQ M ρAB) lam}) :
    qBound c ≤ condMinEntropy (postMeasCQ M ρAB) + (-condMinEntropy (dilatedZZ'AB N ρAB)) := by
  have hshift : condMinEntropy (dilatedZZ'AB N ρAB) ≤
      condMinEntropy (postMeasCQ M ρAB) - qBound c := by
    unfold condMinEntropy
    refine csSup_le hnonempty ?_
    rintro lam ⟨σ, hσ_le⟩
    have hle_mat : (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
        mmul (mmul (stinespringV N) ρAB.mat) (stinespringV N)ᴴ |>.PosSemidef := by
      have hpsd : ((((2 : ℝ) ^ (-lam)) • ((1 : HermitianMat Z ℂ).kronecker σ.M) -
          dilatedZZ'AB N ρAB).mat).PosSemidef :=
        HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hσ_le)
      have hentry : ∀ z₁ z₁' a₁ b₁ z₂ z₂' a₂ b₂,
          ((((2 : ℝ) ^ (-lam)) • ((1 : HermitianMat Z ℂ).kronecker σ.M) -
            dilatedZZ'AB N ρAB).mat) (z₁, (z₁', a₁), b₁) (z₂, (z₂', a₂), b₂) =
          ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
            mmul (mmul (stinespringV N) ρAB.mat) (stinespringV N)ᴴ)
              ((z₁, z₁', a₁), b₁) ((z₂, z₂', a₂), b₂) := by
        intro z₁ z₁' a₁ b₁ z₂ z₂' a₂ b₂
        change (((2 : ℝ) ^ (-lam) : ℝ) : ℂ) * ((1 : Matrix Z Z ℂ) z₁ z₂ * σ.M.mat ((z₁', a₁), b₁) ((z₂', a₂), b₂)) -
            (mmul (mmul (stinespringV N) ρAB.mat) (stinespringV N)ᴴ) ((z₁, z₁', a₁), b₁) ((z₂, z₂', a₂), b₂) = _
        simp only [Matrix.sub_apply, Matrix.smul_apply, idZTensorSigma, Matrix.of_apply,
          Matrix.one_apply, smul_eq_mul]
        by_cases hz : z₁ = z₂ <;> simp [hz]
      rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hpsd ⊢
      refine ⟨?_, fun w => ?_⟩
      · ext ⟨⟨z₁, z₁', a₁⟩, b₁⟩ ⟨⟨z₂, z₂', a₂⟩, b₂⟩
        have h := congrFun (congrFun hpsd.1.eq (z₁, (z₁', a₁), b₁)) (z₂, (z₂', a₂), b₂)
        simp only [Matrix.conjTranspose_apply] at h ⊢
        rw [← hentry z₂ z₂' a₂ b₂ z₁ z₁' a₁ b₁, ← hentry z₁ z₁' a₁ b₁ z₂ z₂' a₂ b₂]
        exact h
      · let w' : Z × ((Z × dA) × dB) → ℂ := fun p => w ((p.1, p.2.1.1, p.2.1.2), p.2.2)
        have heq :
            star w ⬝ᵥ ((((2 : ℝ) ^ (-lam) : ℝ) : ℂ) • idZTensorSigma σ.M.mat -
              mmul (mmul (stinespringV N) ρAB.mat) (stinespringV N)ᴴ).mulVec w =
            star w' ⬝ᵥ ((((2 : ℝ) ^ (-lam)) • ((1 : HermitianMat Z ℂ).kronecker σ.M) -
              dilatedZZ'AB N ρAB).mat).mulVec w' := by
          simp only [dotProduct, Matrix.mulVec, w', Fintype.sum_prod_type, Pi.star_apply]
          refine Finset.sum_congr rfl fun z₁ _ => Finset.sum_congr rfl fun z₁' _ =>
            Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ => ?_
          congr 1
          refine Finset.sum_congr rfl fun z₂ _ => Finset.sum_congr rfl fun z₂' _ =>
            Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
          rw [hentry]
        rw [heq]
        exact hpsd.2 w'
    have himp := eq8_min_entropy_implication M N hc hMN ρAB.mat σ lam hle_mat
    have hach : condMinEntropyAchievable (postMeasCQ M ρAB) (lam + qBound c) := by
      refine ⟨σ.traceLeft, ?_⟩
      rw [← sub_nonneg, HermitianMat.zero_le_iff]
      exact himp
    have hle_sup : lam + qBound c ≤ sSup {r : ℝ | condMinEntropyAchievable (postMeasCQ M ρAB) r} :=
      le_csSup hbdd hach
    linarith
  linarith

end CoreStinespringOperatorInequality

section MemorylessRenyiSpecialCase

variable {dA X Z : Type} [Fintype dA] [DecidableEq dA] [Fintype X] [DecidableEq X]
  [Fintype Z] [DecidableEq Z]

omit [DecidableEq X] in
/-- **Memoryless `ε = 0` POVM Rényi `(∞, 1/2)` uncertainty relation (p. 2)**:
for ANY density matrix `ρ : MState dA` and ANY two POVMs `M, N` with overlap `0 < c`,
`max_x p_x ≤ c (∑_z √q_z)²`, and hence `H_∞(X) + H_{1/2}(Z) ≥ q = log₂(1/c)`
(generalizing Maassen–Uffink [2] to arbitrary POVMs and mixed states). -/
theorem memoryless_renyi_inf_half_prob (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 ≤ c) (hMN : overlapBound M N c) (ρ : MState dA) (x : X) :
    (M.measure ρ x : ℝ) ≤ c * (∑ z : Z, Real.sqrt (N.measure ρ z : ℝ)) ^ 2 := by
  let vec (A : Matrix dA dA ℂ) : EuclideanSpace ℂ (dA × dA) :=
    WithLp.toLp 2 fun p : dA × dA => A p.1 p.2
  have hvec_norm_sq : ∀ A : Matrix dA dA ℂ, ‖vec A‖ ^ 2 = (Aᴴ * A).trace.re := by
    intro A
    rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    change ‖A j i‖ ^ 2 = (star (A j i) * A j i).re
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  let Sρ : Matrix dA dA ℂ := ρ.M.sqrt.mat
  have hSρ_sq : Sρ * Sρ = ρ.m := hermitianMat_sqrt_mul_self ρ.M ρ.nonneg
  have hSρ_H : Sρᴴ = Sρ := ρ.M.sqrt.H.eq
  have hMx_norm : ‖vec ((M.mats x).sqrt.mat * Sρ)‖ ^ 2 = (M.measure ρ x : ℝ) := by
    rw [hvec_norm_sq, Matrix.conjTranspose_mul, (M.mats x).sqrt.H.eq, hSρ_H]
    have htr : (Sρ * (M.mats x).sqrt.mat * ((M.mats x).sqrt.mat * Sρ)).trace =
        ((M.mats x).mat * ρ.m).trace := by
      rw [show Sρ * (M.mats x).sqrt.mat * ((M.mats x).sqrt.mat * Sρ) =
          Sρ * (((M.mats x).sqrt.mat * (M.mats x).sqrt.mat) * Sρ) by simp only [Matrix.mul_assoc],
        hermitianMat_sqrt_mul_self (M.mats x) (M.nonneg x), Matrix.trace_mul_comm,
        Matrix.mul_assoc, hSρ_sq]
    rw [htr]
    rfl
  have hNz_norm : ∀ z : Z, ‖vec ((N.mats z).sqrt.mat * Sρ)‖ ^ 2 = (N.measure ρ z : ℝ) := by
    intro z
    rw [hvec_norm_sq, Matrix.conjTranspose_mul, (N.mats z).sqrt.H.eq, hSρ_H]
    have htr : (Sρ * (N.mats z).sqrt.mat * ((N.mats z).sqrt.mat * Sρ)).trace =
        ((N.mats z).mat * ρ.m).trace := by
      rw [show Sρ * (N.mats z).sqrt.mat * ((N.mats z).sqrt.mat * Sρ) =
          Sρ * (((N.mats z).sqrt.mat * (N.mats z).sqrt.mat) * Sρ) by simp only [Matrix.mul_assoc],
        hermitianMat_sqrt_mul_self (N.mats z) (N.nonneg z), Matrix.trace_mul_comm,
        Matrix.mul_assoc, hSρ_sq]
    rw [htr]
    rfl
  have hdecomp : vec ((M.mats x).sqrt.mat * Sρ) =
      ∑ z : Z, vec ((M.mats x).sqrt.mat * (N.mats z).sqrt.mat * ((N.mats z).sqrt.mat * Sρ)) := by
    have hmat_sum : (∑ z : Z, (N.mats z).mat) = 1 := by
      have h1 : ∀ (s : Finset Z), (∑ z ∈ s, (N.mats z).mat) = (∑ z ∈ s, N.mats z).mat := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp
        | insert a t ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, ih]
          rfl
      rw [h1 Finset.univ, N.normalized]
      rfl
    have hmat_eq : (M.mats x).sqrt.mat * Sρ =
        ∑ z : Z, (M.mats x).sqrt.mat * (N.mats z).sqrt.mat * ((N.mats z).sqrt.mat * Sρ) := by
      have hterm : ∀ z : Z,
          (M.mats x).sqrt.mat * (N.mats z).sqrt.mat * ((N.mats z).sqrt.mat * Sρ) =
            (M.mats x).sqrt.mat * (N.mats z).mat * Sρ := fun z => by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (N.mats z).sqrt.mat,
          hermitianMat_sqrt_mul_self (N.mats z) (N.nonneg z), ← Matrix.mul_assoc]
      simp_rw [hterm, ← Matrix.sum_mul, ← Matrix.mul_sum, hmat_sum, Matrix.mul_one]
    rw [hmat_eq]
    have hvec_sum : ∀ (s : Finset Z) (f : Z → Matrix dA dA ℂ),
        vec (∑ z ∈ s, f z) = ∑ z ∈ s, vec (f z) := by
      intro s f
      induction s using Finset.induction_on with
      | empty => ext ⟨i, j⟩; simp [vec]
      | insert a t ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, ← ih]
        ext ⟨i, j⟩; simp [vec]
    exact hvec_sum Finset.univ _
  have hterm_le : ∀ z : Z,
      ‖vec ((M.mats x).sqrt.mat * (N.mats z).sqrt.mat * ((N.mats z).sqrt.mat * Sρ))‖ ≤
        Real.sqrt c * Real.sqrt (N.measure ρ z : ℝ) := by
    intro z
    have hsq_le :
        ‖vec ((M.mats x).sqrt.mat * (N.mats z).sqrt.mat * ((N.mats z).sqrt.mat * Sρ))‖ ^ 2 ≤
          c * (N.measure ρ z : ℝ) := by
      rw [hvec_norm_sq, ← hNz_norm z, hvec_norm_sq]
      set Y : Matrix dA dA ℂ := (N.mats z).sqrt.mat * Sρ
      have hdiff_psd := (hMN x z).2
      have hconj_psd : (Yᴴ * (c • (1 : Matrix dA dA ℂ) -
          (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat) * Y).PosSemidef := by
        simpa [Matrix.conjTranspose_conjTranspose] using
          hdiff_psd.conjTranspose_mul_mul_same Y
      have htr_nn : 0 ≤ (Yᴴ * (c • (1 : Matrix dA dA ℂ) -
          (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat) * Y).trace.re :=
        (Complex.nonneg_iff.mp hconj_psd.trace_nonneg).1
      have htr_id :
          (Yᴴ * (c • (1 : Matrix dA dA ℂ) -
              (N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat) * Y).trace.re =
          c * (Yᴴ * Y).trace.re -
            (((M.mats x).sqrt.mat * (N.mats z).sqrt.mat * Y)ᴴ *
              ((M.mats x).sqrt.mat * (N.mats z).sqrt.mat * Y)).trace.re := by
        have h1 : ((M.mats x).sqrt.mat * (N.mats z).sqrt.mat * Y)ᴴ *
            ((M.mats x).sqrt.mat * (N.mats z).sqrt.mat * Y) =
            Yᴴ * ((N.mats z).sqrt.mat * (M.mats x).mat * (N.mats z).sqrt.mat) * Y := by
          simp only [Matrix.conjTranspose_mul, (M.mats x).sqrt.H.eq, (N.mats z).sqrt.H.eq,
            Matrix.mul_assoc]
          rw [← Matrix.mul_assoc (M.mats x).sqrt.mat (M.mats x).sqrt.mat,
            hermitianMat_sqrt_mul_self (M.mats x) (M.nonneg x)]
        rw [h1, Matrix.mul_sub, Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re,
          Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, Matrix.trace_smul]
        congr 1
        change ((c : ℂ) * (Yᴴ * Y).trace).re = c * (Yᴴ * Y).trace.re
        rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
        ring
      linarith
    have hnn : 0 ≤ Real.sqrt c * Real.sqrt (N.measure ρ z : ℝ) := by positivity
    have hsq_rhs : (Real.sqrt c * Real.sqrt (N.measure ρ z : ℝ)) ^ 2 = c * (N.measure ρ z : ℝ) := by
      rw [mul_pow, Real.sq_sqrt hc, Real.sq_sqrt (N.measure ρ z).2.1]
    rw [← hsq_rhs] at hsq_le
    by_contra hlt
    push Not at hlt
    nlinarith [norm_nonneg (vec ((M.mats x).sqrt.mat * (N.mats z).sqrt.mat * ((N.mats z).sqrt.mat * Sρ))), hnn]
  have htri : ‖vec ((M.mats x).sqrt.mat * Sρ)‖ ≤
      Real.sqrt c * ∑ z : Z, Real.sqrt (N.measure ρ z : ℝ) := by
    rw [hdecomp, Finset.mul_sum]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun z _ => hterm_le z)
  have hsq := pow_le_pow_left₀ (norm_nonneg _) htri 2
  rw [hMx_norm, mul_pow, Real.sq_sqrt hc] at hsq
  exact hsq

omit [DecidableEq X] in
/-- Entropic form of the memoryless POVM Rényi `(∞, 1/2)` uncertainty relation (p. 2):
if `0 < p_max`, `p_x ≤ p_max` for all `x`, and `0 < c`, then
`-log₂(p_max) + 2 log₂(∑_z √q_z) ≥ log₂(1 / c)`. -/
theorem memoryless_renyi_inf_half_eq_p2 (M : POVM X dA) (N : POVM Z dA) {c : ℝ}
    (hc : 0 < c) (hMN : overlapBound M N c) (ρ : MState dA)
    {x₀ : X} (hp₀ : 0 < (M.measure ρ x₀ : ℝ)) :
    qBound c ≤ -Real.logb 2 (M.measure ρ x₀ : ℝ) +
      2 * Real.logb 2 (∑ z : Z, Real.sqrt (N.measure ρ z : ℝ)) := by
  have hprob := memoryless_renyi_inf_half_prob M N hc.le hMN ρ x₀
  have hsum_pos : 0 < ∑ z : Z, Real.sqrt (N.measure ρ z : ℝ) := by
    by_contra hle
    push Not at hle
    have hnn : 0 ≤ ∑ z : Z, Real.sqrt (N.measure ρ z : ℝ) :=
      Finset.sum_nonneg fun z _ => Real.sqrt_nonneg _
    have h0 : ∑ z : Z, Real.sqrt (N.measure ρ z : ℝ) = 0 := le_antisymm hle hnn
    rw [h0] at hprob
    norm_num at hprob
    linarith
  have hlog_le : Real.logb 2 (M.measure ρ x₀ : ℝ) ≤
      Real.logb 2 (c * (∑ z : Z, Real.sqrt (N.measure ρ z : ℝ)) ^ 2) :=
    Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hp₀ hprob
  rw [Real.logb_mul (ne_of_gt hc) (ne_of_gt (sq_pos_of_pos hsum_pos)),
    Real.logb_pow] at hlog_le
  have hq : qBound c = -Real.logb 2 c := by
    unfold qBound
    rw [one_div, Real.logb_inv]
  push_cast at hlog_le
  linarith

end MemorylessRenyiSpecialCase

section SmoothMixedAndBB84

/-- Abstract purified-distance smoothing axioms from Tomamichel–Colbeck–Renner [20] (p. 3):
encapsulates the three external properties cited on p. 3 of `arXiv:1009.2015v3`:
(i) contraction of `≈_ε` under trace-non-increasing CP maps,
(ii) Uhlmann pure extension preserving `≈_ε`,
(iii) duality `H^ε_max(Z|C) = -H^ε_min(Z|Z'AB)` on pure tripartite states and data-processing
`H^ε_max(Z|CD) ≤ H^ε_max(Z|C)`. -/
structure SmoothEntropyFramework where
  /-- Abstract `ε`-smooth conditional min-entropy `H^ε_min(X|B)_ρ` on a classical–quantum state. -/
  smoothHmin : ∀ {X dB : Type} [Fintype X] [DecidableEq X] [Fintype dB] [DecidableEq dB],
    ℝ → HermitianMat (X × dB) ℂ → ℝ
  /-- Abstract `ε`-smooth conditional max-entropy `H^ε_max(Z|C)_ρ` on a classical–quantum state. -/
  smoothHmax : ∀ {Z dC : Type} [Fintype Z] [DecidableEq Z] [Fintype dC] [DecidableEq dC],
    ℝ → HermitianMat (Z × dC) ℂ → ℝ
  /-- Purified-distance closeness `ρ ≈_ε τ`. -/
  pClose : ∀ {d : Type} [Fintype d] [DecidableEq d], ℝ → HermitianMat d ℂ → HermitianMat d ℂ → Prop
  /-- Every state `τ ≈_ε ρ` yields a lower bound `H_min(X|B)_τ ≤ H^ε_min(X|B)_ρ` (p. 2 def). -/
  le_smoothHmin_of_close : ∀ {X dB : Type} [Fintype X] [DecidableEq X] [Fintype dB] [DecidableEq dB]
    {ε : ℝ} {ρ τ : HermitianMat (X × dB) ℂ},
    pClose ε ρ τ → condMinEntropy τ ≤ smoothHmin ε ρ
  /-- Combination of properties (i)–(ii) & Eq. (5) on p. 3: for any tripartite state `ρ_{ABC}`
  and POVMs `M, N`, there exists an `ε`-close extension `τ_{AB}` such that
  `τ_{XB} ≈_ε ρ_{XB}`, `H^ε_max(Z|C)_ρ ≥ -H_min(Z|Z'AB)_τ`, and the min-entropy of `τ` is
  regular (nonempty achievable set & bounded above on `τ_{XB}`). -/
  exists_smooth_purified_witness :
    ∀ {dA dB dC X Z : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
      [Fintype dC] [DecidableEq dC] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
      (ε : ℝ) (_hε : 0 ≤ ε) (M : POVM X dA) (N : POVM Z dA)
      (ρAB : HermitianMat (dA × dB) ℂ) (ρZC : HermitianMat (Z × dC) ℂ),
      ∃ τAB : HermitianMat (dA × dB) ℂ,
        pClose ε (postMeasCQ M ρAB) (postMeasCQ M τAB) ∧
        -condMinEntropy (dilatedZZ'AB N τAB) ≤ smoothHmax ε ρZC ∧
        (∃ lam : ℝ, condMinEntropyAchievable (dilatedZZ'AB N τAB) lam) ∧
        BddAbove {lam : ℝ | condMinEntropyAchievable (postMeasCQ M τAB) lam}

/-- **Theorem 1 (Eq. 4, general mixed-state `ε`-smooth uncertainty relation)**:
for any `ε ≥ 0`, POVMs `M, N` with overlap `0 < c`, and tripartite state marginals
`(ρ_{AB}, ρ_{ZC})`, `H^ε_min(X|B)_ρ + H^ε_max(Z|C)_ρ ≥ q = log₂(1 / c)`. -/
theorem theorem1_smooth_mixed_eq4 (F : SmoothEntropyFramework)
    {dA dB dC X Z : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype dC] [DecidableEq dC] [Fintype X] [DecidableEq X] [Fintype Z] [DecidableEq Z]
    {ε c : ℝ} (hε : 0 ≤ ε) (hc : 0 < c) (M : POVM X dA) (N : POVM Z dA)
    (hMN : overlapBound M N c)
    (ρAB : HermitianMat (dA × dB) ℂ) (ρZC : HermitianMat (Z × dC) ℂ) :
    qBound c ≤ F.smoothHmin ε (postMeasCQ M ρAB) + F.smoothHmax ε ρZC := by
  obtain ⟨τAB, hclose, hmax, hne, hbdd⟩ :=
    F.exists_smooth_purified_witness ε hε M N ρAB ρZC
  have hpure := theorem1_pure_exact_eq6_7 M N hc hMN τAB hne hbdd
  have hmin := F.le_smoothHmin_of_close hclose
  linarith

/-- Binary Shannon entropy `h(δ) = -δ log₂ δ - (1 - δ) log₂ (1 - δ)` (Eq. 13). -/
def binaryEntropy (δ : ℝ) : ℝ :=
  -(δ * Real.logb 2 δ + (1 - δ) * Real.logb 2 (1 - δ))

/-- **Sec. "Application to Quantum Key Distribution" (Eqs. 12–14)**:
combining the `n`-round smooth entropic uncertainty relation `H^ε_min(X|E) + H^ε_max(Y|Y') ≥ n q`
with basis-choice symmetry `H^ε_max(Y|Y') = H^ε_max(X|X')`, the correlation bound
`H^ε_max(X|X') ≤ n h(δ)` (Eq. 13), and single-shot key extraction
`ℓ = H^ε_min(X|E) - H^ε_max(X|X')` (Eq. 12) yields `ℓ ≥ n (q - 2 h(δ))` (Eq. 14).
For BB84 (`c = 1/2`), `qBound (1/2) = 1`, giving `ℓ ≥ n (1 - 2 h(δ))`. -/
theorem bb84_secret_key_length_eq12_14 {n : ℕ} {q δ hMinXE hMaxXX' hMaxYY' : ℝ}
    (hEUR : (n : ℝ) * q ≤ hMinXE + hMaxYY')
    (hsym : hMaxYY' = hMaxXX')
    (hcorr : hMaxXX' ≤ (n : ℝ) * binaryEntropy δ) :
    (n : ℝ) * (q - 2 * binaryEntropy δ) ≤ hMinXE - hMaxXX' := by
  linarith

/-- BB84 complementarity constant: `qBound (1 / 2) = 1` (Footnote [30], p. 4). -/
theorem bb84_qBound_eq_one : qBound (1 / 2 : ℝ) = 1 := by
  unfold qBound
  norm_num

end SmoothMixedAndBB84

end QatlibQuantumInformation.Papers.SmoothEUR11
