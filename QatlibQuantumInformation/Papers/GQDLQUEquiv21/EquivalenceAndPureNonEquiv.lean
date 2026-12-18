module

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Equivalence regimes for geometric quantum discord and local quantum uncertainty

Formalization of Sections I–III (Eqs. (1)–(13), Figs. 1–2) of:
Oscar Cordero, Arturo Villegas, Juan-Rafael Alvarez, Roberto de J. León-Montiel,
M. H. M. Passos, and Juan P. Torres,
*Equivalence regimes for geometric quantum discord and local quantum uncertainty*,
Phys. Rev. A **104**, 042401 (2021), `arXiv:2107.14265v2`.

## Main results
1. **Unique PSD square root & Wigner–Yanase skew information (Eqs. (1)–(3))**:
   `hermitianMat_sqrt_eq_of_sq`, `skewInfo_eq_trace_sub`, `skewInfo_nonneg`,
   `skewInfo_localProj_eq_trace_opV`.
2. **Exact pair-sum decompositions for arbitrary finite `dA × dB` (Eqs. (4)–(7))**:
   `opV_eq_sum_opVjk`, `trace_opVjk_symm`, `quantumUncertaintyQ_eq_sum_pairs`,
   `quantumUncertaintyU_eq_sum_pairs`.
3. **Exact `2 × D` equivalence theorem (Eq. (9))**:
   - `twoByD_trace_opV_eq`: `Tr_B V₀ = Tr_B V₁ = Tr_B V₀₁ = Tr_B V₁₀` for every `2 × D` state.
   - `twoByD_uncertaintyU_eq_scale_Q`: `U(ρ, u, λ) = ((λ₀ - λ₁)² / 2) Q(ρ, u)`.
   - `twoByD_lqu_eq_scale_gqd`: `LQU(ρ, λ) = ((λ₀ - λ₁)² / 2) D_G(ρ)`.
   - `twoByD_lqu_pauli_eq_two_gqd`: for Pauli spectrum `(1, -1)`, `LQU = 2 D_G`.
4. **Confirmed erratum `e001` (`erratum_eq6_eq8_operator_ne`)**:
   Explicit full-rank `2 × 2` density matrix refuting the printed operator equalities
   `V_{jk} = V_{kj}` (below Eq. (6)) and `V_1 = V_2 = V_{12}` (Eq. (8)) as matrices on `H_B`,
   while verifying that their traces coincide (`Tr_B V_1 = Tr_B V_2 = Tr_B V_{12} = 1/18`) so
   the main equivalence Eq. (9) stands intact.
5. **Pure-state exact formulas, rigorous `d × D` proof of Eq. (13), and `3 × D` non-equivalence
   (Sec. III, Eqs. (10)–(13), Figs. 1–2)**:
   - `schmidtPure_trace_opVjk` (Eq. (11)), `schmidtPure_Q_formula`, `schmidtPure_gqd_and_maxQ`
     (`D_G = 2 ∑_{j<k} s_j s_k = 1 - ∑ s_m²` attained at the Schmidt basis, and `max Q = 1 - 1/d`,
     independent of Schmidt coefficients, achieved at the discrete Fourier basis).
   - `schmidtPure_U_formula` (Eq. (12)) and `schmidtPure_lqu_eq_min_perm` (rigorous proof of
     Eq. (13) for ALL dimensions `d × D` via rearrangement for doubly stochastic matrices).
   - `threeByD_lqu_not_proportional_gqd`: proves LQU and GQD are never proportional on `3 × D`
     for ANY pairwise distinct spectrum `(λ₀, λ₁, λ₂)`.
   - `threeByD_maxU_depends_on_schmidt`, `threeByD_fig2_min_regions` (Figs. 1–2).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.GQDLQUEquiv21

open scoped BigOperators ComplexOrder Matrix Kronecker

section CoreDefinitions

variable {d dA dB : Type*} [Fintype d] [DecidableEq d]
  [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]

/-- Uniqueness of the positive semidefinite square root `HermitianMat.sqrt`:
if `R ≥ 0` is Hermitian and `R * R = A`, then `A.sqrt = R`. -/
theorem hermitianMat_sqrt_eq_of_sq {A R : HermitianMat d ℂ} (hR : 0 ≤ R)
    (hsq : R.mat * R.mat = A.mat) : A.sqrt = R := by
  have hA : A = R.cfc (fun x => x * x) := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_cfc_mul_apply, HermitianMat.cfc_id', hsq]
  rw [hA, HermitianMat.sqrt, ← HermitianMat.cfc_comp_apply]
  have hcongr : R.cfc (fun x => Real.sqrt (x * x)) = R.cfc id :=
    HermitianMat.cfc_congr_of_nonneg hR fun x hx => Real.sqrt_mul_self hx
  rw [hcongr, HermitianMat.cfc_id]

/-- Operator commutator `[A, B] = A B - B A`. -/
def matComm (A B : Matrix d d ℂ) : Matrix d d ℂ :=
  A * B - B * A

/-- Wigner–Yanase skew information `I(ρ, A) = -(1/2) Re Tr([ρ^{1/2}, A]²)` (Eqs. (1)–(2)). -/
def skewInfo (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  -(1 / 2 : ℝ) * ((matComm ρ.M.sqrt.mat A * matComm ρ.M.sqrt.mat A).trace).re

/-- Exact trace expansion of Wigner–Yanase skew information:
`I(ρ, A) = Re Tr(ρ A²) - Re Tr(√ρ A √ρ A)`. -/
theorem skewInfo_eq_trace_sub (ρ : MState d) (A : Matrix d d ℂ) :
    skewInfo ρ A = ((ρ.m * (A * A)).trace).re -
      ((ρ.M.sqrt.mat * A * ρ.M.sqrt.mat * A).trace).re := by
  have hsq : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
  set R : Matrix d d ℂ := ρ.M.sqrt.mat
  have hexp :
      matComm R A * matComm R A =
        R * A * R * A - R * A * A * R - A * R * R * A + A * R * A * R := by
    simp only [matComm, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc]
    abel
  have h1 : (R * A * A * R).trace = (ρ.m * (A * A)).trace := by
    calc (R * A * A * R).trace = (R * (R * A * A)).trace := Matrix.trace_mul_comm _ _
      _ = ((R * R) * (A * A)).trace := by simp only [Matrix.mul_assoc]
      _ = (ρ.m * (A * A)).trace := by rw [hsq]
  have h2 : (A * R * R * A).trace = (ρ.m * (A * A)).trace := by
    calc (A * R * R * A).trace = (A * (A * R * R)).trace := Matrix.trace_mul_comm _ _
      _ = ((A * A) * (R * R)).trace := by simp only [Matrix.mul_assoc]
      _ = ((R * R) * (A * A)).trace := Matrix.trace_mul_comm _ _
      _ = (ρ.m * (A * A)).trace := by rw [hsq]
  have h3 : (A * R * A * R).trace = (R * A * R * A).trace := by
    calc (A * R * A * R).trace = (R * (A * R * A)).trace := Matrix.trace_mul_comm _ _
      _ = (R * A * R * A).trace := by simp only [Matrix.mul_assoc]
  have htr :
      (matComm R A * matComm R A).trace =
        2 * (R * A * R * A).trace - 2 * (ρ.m * (A * A)).trace := by
    rw [hexp, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, h1, h2, h3]
    ring
  unfold skewInfo
  rw [htr]
  simp only [Complex.sub_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat]
  ring

/-- Nonnegativity of Wigner–Yanase skew information `I(ρ, A) ≥ 0` for any Hermitian `A`. -/
theorem skewInfo_nonneg (ρ : MState d) {A : Matrix d d ℂ} (hA : A.IsHermitian) :
    0 ≤ skewInfo ρ A := by
  have hR : ρ.M.sqrt.matᴴ = ρ.M.sqrt.mat := ρ.M.sqrt.2
  have hskew : (matComm ρ.M.sqrt.mat A)ᴴ = -matComm ρ.M.sqrt.mat A := by
    simp only [matComm, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hA.eq, hR, neg_sub]
  have htr : -(matComm ρ.M.sqrt.mat A * matComm ρ.M.sqrt.mat A).trace =
      ((matComm ρ.M.sqrt.mat A)ᴴ * matComm ρ.M.sqrt.mat A).trace := by
    rw [hskew, Matrix.neg_mul, Matrix.trace_neg]
  have hre : 0 ≤ (((matComm ρ.M.sqrt.mat A)ᴴ * matComm ρ.M.sqrt.mat A).trace).re := by
    have hsum : (((matComm ρ.M.sqrt.mat A)ᴴ * matComm ρ.M.sqrt.mat A).trace).re =
        ∑ i : d, ∑ j : d, ‖matComm ρ.M.sqrt.mat A j i‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re]
    rw [hsum]
    exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  unfold skewInfo
  have hre' : -((matComm ρ.M.sqrt.mat A * matComm ρ.M.sqrt.mat A).trace).re =
      (((matComm ρ.M.sqrt.mat A)ᴴ * matComm ρ.M.sqrt.mat A).trace).re := by
    simpa [Complex.neg_re] using congrArg Complex.re htr
  linarith

/-- An orthonormal basis `{|u_j⟩}` on subsystem `A`, stored as a unitary matrix whose rows
(indexed by `j`) are the basis kets `u j : dA → ℂ` (equivalently `⟨a | u_j⟩ = u j a`). -/
structure LocalONB (dA : Type*) [Fintype dA] [DecidableEq dA] where
  vec : dA → dA → ℂ
  orthonormal : ∀ j k : dA, ∑ a : dA, star (vec j a) * vec k a = if j = k then 1 else 0
  complete : ∀ a b : dA, ∑ j : dA, vec j a * star (vec j b) = if a = b then 1 else 0

/-- The computational orthonormal basis on `dA`. -/
def LocalONB.std (dA : Type*) [Fintype dA] [DecidableEq dA] : LocalONB dA where
  vec j a := if j = a then 1 else 0
  orthonormal j k := by
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq Finset.univ k]
    simp
  complete a b := by
    simp only [ite_mul, one_mul, zero_mul]
    rw [Finset.sum_ite_eq' Finset.univ a]
    simp

instance LocalONB.instNonempty (dA : Type*) [Fintype dA] [DecidableEq dA] :
    Nonempty (LocalONB dA) := ⟨LocalONB.std dA⟩

/-- Permuting the labels of an orthonormal basis by `σ : Equiv.Perm dA`. -/
def LocalONB.permute (u : LocalONB dA) (σ : Equiv.Perm dA) : LocalONB dA where
  vec j := u.vec (σ j)
  orthonormal j k := by
    rw [u.orthonormal (σ j) (σ k)]
    simp [σ.injective.eq_iff]
  complete a b := by
    have h := Equiv.sum_comp σ (fun j => u.vec j a * star (u.vec j b))
    rw [h, u.complete a b]

/-- Rank-1 projector `Π_j^A = |u_j⟩⟨u_j|` on subsystem `A`. -/
def onbProjector (u : LocalONB dA) (j : dA) : Matrix dA dA ℂ :=
  Matrix.of fun a b => u.vec j a * star (u.vec j b)

theorem onbProjector_isHermitian (u : LocalONB dA) (j : dA) :
    (onbProjector u j).IsHermitian := by
  ext a b
  simp [onbProjector, mul_comm]

theorem onbProjector_mul (u : LocalONB dA) (j k : dA) :
    onbProjector u j * onbProjector u k = if j = k then onbProjector u j else 0 := by
  ext a b
  simp only [Matrix.mul_apply, onbProjector, Matrix.of_apply]
  have hfac : ∑ c : dA, u.vec j a * star (u.vec j c) * (u.vec k c * star (u.vec k b)) =
      u.vec j a * (∑ c : dA, star (u.vec j c) * u.vec k c) * star (u.vec k b) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => by ring
  rw [hfac, u.orthonormal j k]
  split_ifs with h
  · subst h; simp
  · simp

theorem onbProjector_sum (u : LocalONB dA) :
    ∑ j : dA, onbProjector u j = 1 := by
  ext a b
  simp only [onbProjector, Matrix.sum_apply, Matrix.one_apply, Matrix.of_apply]
  exact u.complete a b

/-- Local von Neumann projector `Π_j^A ⊗ I^B`. -/
def localProj (u : LocalONB dA) (j : dA) : Matrix (dA × dB) (dA × dB) ℂ :=
  onbProjector u j ⊗ₖ (1 : Matrix dB dB ℂ)

omit [Fintype dB] in
theorem localProj_isHermitian (u : LocalONB dA) (j : dA) :
    (localProj (dB := dB) u j).IsHermitian := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.conjTranspose_apply, localProj, Matrix.kroneckerMap_apply,
    onbProjector, Matrix.of_apply, Matrix.one_apply, star_mul, star_star]
  by_cases hb : b₁ = b₂
  · subst hb; simp [mul_comm]
  · simp [hb, Ne.symm hb]

theorem localProj_mul (u : LocalONB dA) (j k : dA) :
    localProj (dB := dB) u j * localProj (dB := dB) u k =
      if j = k then localProj (dB := dB) u j else 0 := by
  unfold localProj
  rw [← Matrix.mul_kronecker_mul, onbProjector_mul, Matrix.one_mul]
  split_ifs <;> simp

/-- Local observable `M = ∑_j λ_j Π_j^A ⊗ I^B` with real eigenvalues `λ : dA → ℝ` (Eq. (1)). -/
def localObs (u : LocalONB dA) (lam : dA → ℝ) : Matrix (dA × dB) (dA × dB) ℂ :=
  (∑ j : dA, (lam j : ℂ) • onbProjector u j) ⊗ₖ (1 : Matrix dB dB ℂ)

omit [Fintype dB] in
theorem localObs_eq_sum (u : LocalONB dA) (lam : dA → ℝ) :
    localObs (dB := dB) u lam = ∑ j : dA, (lam j : ℂ) • localProj (dB := dB) u j := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [localObs, localProj, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul,
    mul_assoc]

omit [Fintype dB] in
theorem localObs_isHermitian (u : LocalONB dA) (lam : dA → ℝ) :
    (localObs (dB := dB) u lam).IsHermitian := by
  rw [localObs_eq_sum]
  ext x y
  simp only [Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    star_sum, star_mul]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hH := congrFun (congrFun (localProj_isHermitian (dB := dB) u j).eq x) y
  simp only [Matrix.conjTranspose_apply] at hH
  have hreal : star (lam j : ℂ) = (lam j : ℂ) := by simp
  rw [hH, hreal, mul_comm]

theorem localObs_sq (u : LocalONB dA) (lam : dA → ℝ) :
    localObs (dB := dB) u lam * localObs (dB := dB) u lam =
      ∑ j : dA, ((lam j ^ 2 : ℝ) : ℂ) • localProj (dB := dB) u j := by
  rw [localObs_eq_sum, Finset.sum_mul]
  trans ∑ j : dA, ∑ k : dA, ((lam j : ℂ) * (lam k : ℂ)) •
      (localProj (dB := dB) u j * localProj (dB := dB) u k)
  · refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  · refine Finset.sum_congr rfl fun j _ => ?_
    trans ∑ k : dA, if j = k then ((lam j ^ 2 : ℝ) : ℂ) • localProj (dB := dB) u j else 0
    · refine Finset.sum_congr rfl fun k _ => ?_
      rw [localProj_mul]
      split_ifs with h
      · subst h; push_cast; ring_nf
      · simp
    · simp

/-- Subsystem-`B` matrix block `⟨u_j | M | u_k⟩ ∈ M_{dB}(ℂ)`. -/
def blockMat (M : Matrix (dA × dB) (dA × dB) ℂ) (u : LocalONB dA) (j k : dA) : Matrix dB dB ℂ :=
  Matrix.of fun b₁ b₂ => ∑ a₁ : dA, ∑ a₂ : dA, star (u.vec j a₁) * M (a₁, b₁) (a₂, b₂) * u.vec k a₂

omit [Fintype dB] [DecidableEq dB] in
theorem blockMat_conjTranspose {M : Matrix (dA × dB) (dA × dB) ℂ} (hM : M.IsHermitian)
    (u : LocalONB dA) (j k : dA) :
    (blockMat M u j k)ᴴ = blockMat M u k j := by
  ext b₁ b₂
  simp only [Matrix.conjTranspose_apply, blockMat, Matrix.of_apply, star_sum, star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₁ _ => ?_
  have hH := congrFun (congrFun hM.eq (a₂, b₁)) (a₁, b₂)
  simp only [Matrix.conjTranspose_apply] at hH
  rw [hH]
  ring

omit [DecidableEq dB] in
theorem blockMat_mul_eq_sum (A B : Matrix (dA × dB) (dA × dB) ℂ) (u : LocalONB dA) (j k : dA) :
    blockMat (A * B) u j k = ∑ l : dA, blockMat A u j l * blockMat B u l k := by
  ext b₁ b₂
  simp only [blockMat, Matrix.of_apply, Matrix.mul_apply, Matrix.sum_apply]
  calc ∑ a₁ : dA, ∑ a₂ : dA,
        star (u.vec j a₁) * (∑ p : dA × dB, A (a₁, b₁) p * B p (a₂, b₂)) * u.vec k a₂
      = ∑ a₁ : dA, ∑ a₂ : dA, ∑ c : dA, ∑ b : dB,
          star (u.vec j a₁) * A (a₁, b₁) (c, b) * B (c, b) (a₂, b₂) * u.vec k a₂ := by
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => by ring
    _ = ∑ a₁ : dA, ∑ a₂ : dA, ∑ c₁ : dA, ∑ b : dB, ∑ c₂ : dA,
          (if c₁ = c₂ then (1 : ℂ) else 0) *
          (star (u.vec j a₁) * A (a₁, b₁) (c₁, b) * B (c₂, b) (a₂, b₂) * u.vec k a₂) := by
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
          Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [ite_mul, one_mul, zero_mul]
        rw [Finset.sum_ite_eq Finset.univ c₁]
        simp
    _ = ∑ a₁ : dA, ∑ a₂ : dA, ∑ c₁ : dA, ∑ b : dB, ∑ c₂ : dA, ∑ l : dA,
          (u.vec l c₁ * star (u.vec l c₂)) *
          (star (u.vec j a₁) * A (a₁, b₁) (c₁, b) * B (c₂, b) (a₂, b₂) * u.vec k a₂) := by
        refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ =>
          Finset.sum_congr rfl fun c₁ _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun c₂ _ => ?_
        rw [← Finset.sum_mul, u.complete c₁ c₂]
    _ = ∑ l : dA, ∑ b : dB,
          (∑ a₁ : dA, ∑ c₁ : dA, star (u.vec j a₁) * A (a₁, b₁) (c₁, b) * u.vec l c₁) *
          (∑ c₂ : dA, ∑ a₂ : dA, star (u.vec l c₂) * B (c₂, b) (a₂, b₂) * u.vec k a₂) := by
        trans ∑ l : dA, ∑ b : dB, ∑ a₁ : dA, ∑ c₁ : dA, ∑ c₂ : dA, ∑ a₂ : dA,
            (star (u.vec j a₁) * A (a₁, b₁) (c₁, b) * u.vec l c₁) *
            (star (u.vec l c₂) * B (c₂, b) (a₂, b₂) * u.vec k a₂)
        · -- LHS order: a₁, a₂, c₁, b, c₂, l
          -- swap (c₂, l) -> (l, c₂), then bubble l all the way out
          conv_lhs =>
            arg 2; ext a₁; arg 2; ext a₂; arg 2; ext c₁; arg 2; ext b; rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a₁; arg 2; ext a₂; arg 2; ext c₁; rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a₁; arg 2; ext a₂; rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          -- Remaining LHS order: a₁, a₂, c₁, b, c₂ -> bubble b out
          conv_lhs =>
            arg 2; ext a₁; arg 2; ext a₂; rw [Finset.sum_comm]
          conv_lhs =>
            arg 2; ext a₁; rw [Finset.sum_comm]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b _ => ?_
          -- Remaining LHS order: a₁, a₂, c₁, c₂ -> target: a₁, c₁, c₂, a₂
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun a₂ _ => by ring
        · refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
          simp_rw [Finset.sum_mul, Finset.mul_sum]

theorem trace_mul_localProj (M : Matrix (dA × dB) (dA × dB) ℂ) (u : LocalONB dA) (j : dA) :
    (M * localProj (dB := dB) u j).trace = (blockMat M u j j).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, localProj,
    Matrix.kroneckerMap_apply, onbProjector, Matrix.of_apply, Matrix.one_apply, blockMat]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  trans ∑ a₂ : dA, M (a₁, b₁) (a₂, b₁) * (u.vec j a₂ * star (u.vec j a₁))
  · refine Finset.sum_congr rfl fun a₂ _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ b₁]
    simp
  · refine Finset.sum_congr rfl fun a₂ _ => by ring

theorem trace_localProj_sandwich (M : Matrix (dA × dB) (dA × dB) ℂ) (u : LocalONB dA) (j k : dA) :
    (M * localProj (dB := dB) u j * M * localProj (dB := dB) u k).trace =
      (blockMat M u k j * blockMat M u j k).trace := by
  have h1 : ∀ a₁ a₂ : dA, ∀ b₁ b₂ : dB,
      (M * localProj (dB := dB) u j) (a₁, b₁) (a₂, b₂) =
        (∑ c : dA, M (a₁, b₁) (c, b₂) * u.vec j c) * star (u.vec j a₂) := by
    intro a₁ a₂ b₁ b₂
    simp only [Matrix.mul_apply, Fintype.sum_prod_type, localProj, Matrix.kroneckerMap_apply,
      onbProjector, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [mul_ite, mul_one, mul_zero]
    rw [Finset.sum_ite_eq' Finset.univ b₂]
    simp [mul_assoc]
  set A : Matrix (dA × dB) (dA × dB) ℂ := M * localProj (dB := dB) u j
  have hassoc : M * localProj (dB := dB) u j * M * localProj (dB := dB) u k =
      (A * M) * localProj (dB := dB) u k := by
    simp only [A, Matrix.mul_assoc]
  rw [hassoc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type]
  -- expand both sides explicitly
  trans ∑ b₁ : dB, ∑ b₂ : dB,
      (∑ a₁ : dA, ∑ c₁ : dA, star (u.vec k a₁) * M (a₁, b₁) (c₁, b₂) * u.vec j c₁) *
      (∑ a₂ : dA, ∑ c₂ : dA, star (u.vec j a₂) * M (a₂, b₂) (c₂, b₁) * u.vec k c₂)
  · have hrew :
        (∑ a₁ : dA, ∑ b₁ : dB, ∑ c₂ : dA, ∑ b₃ : dB,
          (∑ a₂ : dA, ∑ b₂ : dB, A (a₁, b₁) (a₂, b₂) * M (a₂, b₂) (c₂, b₃)) *
          localProj (dB := dB) u k (c₂, b₃) (a₁, b₁)) =
        ∑ a₁ : dA, ∑ b₁ : dB, ∑ c₂ : dA, ∑ b₃ : dB,
          (∑ a₂ : dA, ∑ b₂ : dB,
            (∑ c₁ : dA, M (a₁, b₁) (c₁, b₂) * u.vec j c₁) * star (u.vec j a₂) *
            M (a₂, b₂) (c₂, b₃)) *
          (u.vec k c₂ * star (u.vec k a₁) * if b₃ = b₁ then 1 else 0) := by
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun c₂ _ => Finset.sum_congr rfl fun b₃ _ => ?_
      refine congrArg₂ (· * ·) ?_ ?_
      · refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [h1 a₁ a₂ b₁ b₂]
      · simp [localProj, Matrix.kroneckerMap_apply, onbProjector, Matrix.of_apply, Matrix.one_apply]
    rw [hrew]
    -- simplify the inner b sum via delta b₃ = b₁
    have hstep :
        (∑ a₁ : dA, ∑ b₁ : dB, ∑ c₂ : dA, ∑ b₃ : dB,
          (∑ a₂ : dA, ∑ b₂ : dB,
            (∑ c₁ : dA, M (a₁, b₁) (c₁, b₂) * u.vec j c₁) * star (u.vec j a₂) *
            M (a₂, b₂) (c₂, b₃)) *
          (u.vec k c₂ * star (u.vec k a₁) * if b₃ = b₁ then 1 else 0)) =
        ∑ a₁ : dA, ∑ b₁ : dB, ∑ c₂ : dA,
          (∑ a₂ : dA, ∑ b₂ : dB,
            (∑ c₁ : dA, M (a₁, b₁) (c₁, b₂) * u.vec j c₁) * star (u.vec j a₂) *
            M (a₂, b₂) (c₂, b₁)) *
          (u.vec k c₂ * star (u.vec k a₁)) := by
      refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun b₁ _ =>
        Finset.sum_congr rfl fun c₂ _ => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ b₁]
      simp
    rw [hstep]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => ?_
    -- LHS inside b₁ sums over (a₁, c₂, a₂, b₂, c₁); move b₂ to outer slot
    conv_lhs =>
      arg 2; ext a₁; arg 2; ext c₂; rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext a₁; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₂ _ => ?_
    -- LHS sums over (a₁, c₂, a₂, c₁); RHS sums over (a₁, c₁, a₂, c₂)
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    conv_lhs => arg 2; ext c₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun c₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun c₂ _ => by ring
  · simp only [blockMat, Matrix.of_apply]

/-- Operator `V_j = ⟨u_j|ρ|u_j⟩ - ⟨u_j|ρ^{1/2}|u_j⟩²` on subsystem `B` (Eq. (4)). -/
def opV (ρ : MState (dA × dB)) (u : LocalONB dA) (j : dA) : Matrix dB dB ℂ :=
  blockMat ρ.m u j j - blockMat ρ.M.sqrt.mat u j j * blockMat ρ.M.sqrt.mat u j j

/-- Operator `V_{jk} = ⟨u_j|ρ^{1/2}|u_k⟩ ⟨u_k|ρ^{1/2}|u_j⟩` on subsystem `B` (Eq. (6)). -/
def opVjk (ρ : MState (dA × dB)) (u : LocalONB dA) (j k : dA) : Matrix dB dB ℂ :=
  blockMat ρ.M.sqrt.mat u j k * blockMat ρ.M.sqrt.mat u k j

/-- Resolution of identity on subsystem `A` gives `V_j = ∑_{k ≠ j} V_{jk}` as operators on `H_B`. -/
theorem opV_eq_sum_opVjk (ρ : MState (dA × dB)) (u : LocalONB dA) (j : dA) :
    opV ρ u j = ∑ k ∈ Finset.univ.erase j, opVjk ρ u j k := by
  have hsq : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
  unfold opV opVjk
  rw [← hsq, blockMat_mul_eq_sum]
  rw [← Finset.add_sum_erase Finset.univ (fun k => blockMat ρ.M.sqrt.mat u j k * blockMat ρ.M.sqrt.mat u k j) (Finset.mem_univ j)]
  abel

/-- Cyclic trace symmetry `Tr_B V_{jk} = Tr_B V_{kj}` (holds unconditionally even when `V_{jk} ≠ V_{kj}`!). -/
theorem trace_opVjk_symm (ρ : MState (dA × dB)) (u : LocalONB dA) (j k : dA) :
    (opVjk ρ u j k).trace = (opVjk ρ u k j).trace := by
  unfold opVjk
  exact Matrix.trace_mul_comm _ _

/-- `Re Tr_B V_{jk} ≥ 0` and `Im Tr_B V_{jk} = 0` for all `j, k`. -/
theorem trace_opVjk_nonneg (ρ : MState (dA × dB)) (u : LocalONB dA) (j k : dA) :
    0 ≤ ((opVjk ρ u j k).trace).re := by
  unfold opVjk
  have hH : (blockMat ρ.M.sqrt.mat u k j)ᴴ = blockMat ρ.M.sqrt.mat u j k :=
    blockMat_conjTranspose ρ.M.sqrt.2 u k j
  rw [← hH]
  have hsum : (((blockMat ρ.M.sqrt.mat u k j)ᴴ * blockMat ρ.M.sqrt.mat u k j).trace).re =
      ∑ b₁ : dB, ∑ b₂ : dB, ‖blockMat ρ.M.sqrt.mat u k j b₂ b₁‖ ^ 2 := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  rw [hsum]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Eq. (3): `I_j = I(ρ, Π_j^A ⊗ I^B) = Re Tr_B V_j = ∑_{k ≠ j} Re Tr_B V_{jk}`. -/
theorem skewInfo_localProj_eq_trace_opV (ρ : MState (dA × dB)) (u : LocalONB dA) (j : dA) :
    skewInfo ρ (localProj (dB := dB) u j) = ((opV ρ u j).trace).re := by
  rw [skewInfo_eq_trace_sub ρ (localProj (dB := dB) u j)]
  have hidem : localProj (dB := dB) u j * localProj (dB := dB) u j = localProj (dB := dB) u j := by
    rw [localProj_mul]; simp
  rw [hidem, trace_mul_localProj, trace_localProj_sandwich]
  simp [opV]

/-- Quantum uncertainty `Q(ρ, u) = ∑_j I(ρ, Π_j^A ⊗ I^B)` whose infimum is the Hellinger
geometric quantum discord `D_G(ρ)` (Eq. (2) & Eq. (5)). -/
def quantumUncertaintyQ (ρ : MState (dA × dB)) (u : LocalONB dA) : ℝ :=
  ∑ j : dA, skewInfo ρ (localProj (dB := dB) u j)

/-- Quantum uncertainty `U(ρ, u, λ) = I(ρ, ∑_j λ_j Π_j^A ⊗ I^B)` whose infimum is the
local quantum uncertainty `LQU(ρ, λ)` (Eq. (1) & Eq. (7)). -/
def quantumUncertaintyU (ρ : MState (dA × dB)) (u : LocalONB dA) (lam : dA → ℝ) : ℝ :=
  skewInfo ρ (localObs (dB := dB) u lam)

/-- Geometric quantum discord `D_G(ρ) = inf_u Q(ρ, u)` (Chang–Luo [17], Sec. I–III). -/
def geometricDiscord (ρ : MState (dA × dB)) : ℝ :=
  sInf (Set.range (quantumUncertaintyQ ρ))

/-- Local quantum uncertainty `LQU(ρ, λ) = inf_u U(ρ, u, λ)` for fixed spectrum `λ` (Sec. I–III). -/
def localQuantumUncertainty (ρ : MState (dA × dB)) (lam : dA → ℝ) : ℝ :=
  sInf (Set.range fun u => quantumUncertaintyU ρ u lam)

theorem quantumUncertaintyQ_nonneg (ρ : MState (dA × dB)) (u : LocalONB dA) :
    0 ≤ quantumUncertaintyQ ρ u :=
  Finset.sum_nonneg fun j _ => skewInfo_nonneg ρ (localProj_isHermitian (dB := dB) u j)

theorem quantumUncertaintyU_nonneg (ρ : MState (dA × dB)) (u : LocalONB dA) (lam : dA → ℝ) :
    0 ≤ quantumUncertaintyU ρ u lam :=
  skewInfo_nonneg ρ (localObs_isHermitian (dB := dB) u lam)

/-- Eq. (5) in full generality: `Q = ∑_j Re Tr_B V_j = ∑_{j ≠ k} Re Tr_B V_{jk}`. -/
theorem quantumUncertaintyQ_eq_sum_offdiag (ρ : MState (dA × dB)) (u : LocalONB dA) :
    quantumUncertaintyQ ρ u =
      ∑ j : dA, ∑ k ∈ Finset.univ.erase j, ((opVjk ρ u j k).trace).re := by
  unfold quantumUncertaintyQ
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [skewInfo_localProj_eq_trace_opV, opV_eq_sum_opVjk, Matrix.trace_sum, Complex.re_sum]

/-- Eq. (7) in full generality: `U = (1/2) ∑_{j, k} (λ_j - λ_k)² Re Tr_B V_{jk}`. -/
theorem quantumUncertaintyU_eq_half_double_sum (ρ : MState (dA × dB)) (u : LocalONB dA)
    (lam : dA → ℝ) :
    quantumUncertaintyU ρ u lam =
      (1 / 2 : ℝ) * ∑ j : dA, ∑ k : dA, (lam j - lam k) ^ 2 * ((opVjk ρ u j k).trace).re := by
  unfold quantumUncertaintyU
  rw [skewInfo_eq_trace_sub ρ (localObs (dB := dB) u lam), localObs_sq]
  -- Term 1: Re Tr(ρ M²) = ∑_j λ_j² Re Tr_B ⟨u_j|ρ|u_j⟩
  have h1 : ((ρ.m * ∑ j : dA, ((lam j ^ 2 : ℝ) : ℂ) • localProj (dB := dB) u j).trace).re =
      ∑ j : dA, lam j ^ 2 * ((blockMat ρ.m u j j).trace).re := by
    rw [Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, trace_mul_localProj]
    rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  -- Term 2: Re Tr(√ρ M √ρ M) = ∑_{j,k} λ_j λ_k Re Tr_B V_{jk}
  have h2 : ((ρ.M.sqrt.mat * localObs (dB := dB) u lam * ρ.M.sqrt.mat *
      localObs (dB := dB) u lam).trace).re =
      ∑ j : dA, ∑ k : dA, lam j * lam k * ((opVjk ρ u j k).trace).re := by
    rw [localObs_eq_sum]
    have hmul :
        ρ.M.sqrt.mat * (∑ j : dA, (lam j : ℂ) • localProj (dB := dB) u j) * ρ.M.sqrt.mat *
          (∑ k : dA, (lam k : ℂ) • localProj (dB := dB) u k) =
        ∑ j : dA, ∑ k : dA, (((lam j * lam k : ℝ) : ℂ)) •
          (ρ.M.sqrt.mat * localProj (dB := dB) u j * ρ.M.sqrt.mat * localProj (dB := dB) u k) := by
      have hL : ρ.M.sqrt.mat * (∑ j : dA, (lam j : ℂ) • localProj (dB := dB) u j) =
          ∑ j : dA, (lam j : ℂ) • (ρ.M.sqrt.mat * localProj (dB := dB) u j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by rw [Matrix.mul_smul]
      rw [hL, Finset.sum_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Complex.ofReal_mul, mul_comm]
    rw [hmul, Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.trace_sum, Complex.re_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Matrix.trace_smul, smul_eq_mul, trace_localProj_sandwich]
    have hsym : (blockMat ρ.M.sqrt.mat u k j * blockMat ρ.M.sqrt.mat u j k).trace =
        (opVjk ρ u j k).trace := Matrix.trace_mul_comm _ _
    rw [hsym, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]; ring
  -- Expand ⟨u_j|ρ|u_j⟩ = ∑_k V_{jk}
  have h1' : ∑ j : dA, lam j ^ 2 * ((blockMat ρ.m u j j).trace).re =
      ∑ j : dA, ∑ k : dA, lam j ^ 2 * ((opVjk ρ u j k).trace).re := by
    have hsq : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← hsq, blockMat_mul_eq_sum, Matrix.trace_sum, Complex.re_sum, Finset.mul_sum]
    rfl
  rw [h1, h1', h2]
  have hsym_sum :
      ∑ j : dA, ∑ k : dA, lam k ^ 2 * ((opVjk ρ u j k).trace).re =
      ∑ j : dA, ∑ k : dA, lam j ^ 2 * ((opVjk ρ u j k).trace).re := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [trace_opVjk_symm ρ u k j]
  have hcomb :
      ∑ j : dA, ∑ k : dA, (lam j - lam k) ^ 2 * ((opVjk ρ u j k).trace).re =
      (∑ j : dA, ∑ k : dA, lam j ^ 2 * ((opVjk ρ u j k).trace).re) +
      (∑ j : dA, ∑ k : dA, lam k ^ 2 * ((opVjk ρ u j k).trace).re) -
      2 * (∑ j : dA, ∑ k : dA, lam j * lam k * ((opVjk ρ u j k).trace).re) := by
    have hexp : ∀ j k : dA, (lam j - lam k) ^ 2 * ((opVjk ρ u j k).trace).re =
        lam j ^ 2 * ((opVjk ρ u j k).trace).re + lam k ^ 2 * ((opVjk ρ u j k).trace).re -
        2 * (lam j * lam k * ((opVjk ρ u j k).trace).re) := fun j k => by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hcomb, hsym_sum]
  ring

/-- Ordered-pair form of Eq. (5) on `Fin n × dB`: `Q = 2 ∑_{j < k} Re Tr_B V_{jk}`. -/
theorem quantumUncertaintyQ_eq_sum_pairs {n : ℕ} (ρ : MState (Fin n × dB)) (u : LocalONB (Fin n)) :
    quantumUncertaintyQ ρ u =
      2 * ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k => j < k), ((opVjk ρ u j k).trace).re := by
  rw [quantumUncertaintyQ_eq_sum_offdiag]
  have hsplit : ∀ j : Fin n,
      ∑ k ∈ Finset.univ.erase j, ((opVjk ρ u j k).trace).re =
      (∑ k ∈ Finset.univ.filter (fun k => j < k), ((opVjk ρ u j k).trace).re) +
      (∑ k ∈ Finset.univ.filter (fun k => k < j), ((opVjk ρ u j k).trace).re) := by
    intro j
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_gt_or_lt
    · rw [Finset.disjoint_filter]
      intro k _ h1 h2
      exact lt_asymm h1 h2
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k => k < j), ((opVjk ρ u j k).trace).re) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k => j < k), ((opVjk ρ u j k).trace).re := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [trace_opVjk_symm ρ u k j]
    · rfl
  rw [hswap]
  ring

/-- Ordered-pair form of Eq. (7) on `Fin n × dB`: `U = ∑_{j < k} (λ_j - λ_k)² Re Tr_B V_{jk}`. -/
theorem quantumUncertaintyU_eq_sum_pairs {n : ℕ} (ρ : MState (Fin n × dB)) (u : LocalONB (Fin n))
    (lam : Fin n → ℝ) :
    quantumUncertaintyU ρ u lam =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k => j < k),
        (lam j - lam k) ^ 2 * ((opVjk ρ u j k).trace).re := by
  rw [quantumUncertaintyU_eq_half_double_sum]
  have hsplit : ∀ j : Fin n,
      ∑ k : Fin n, (lam j - lam k) ^ 2 * ((opVjk ρ u j k).trace).re =
      (∑ k ∈ Finset.univ.filter (fun k => j < k), (lam j - lam k) ^ 2 * ((opVjk ρ u j k).trace).re) +
      (∑ k ∈ Finset.univ.filter (fun k => k < j), (lam j - lam k) ^ 2 * ((opVjk ρ u j k).trace).re) := by
    intro j
    have hdiag : (lam j - lam j) ^ 2 * ((opVjk ρ u j j).trace).re = 0 := by ring
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), hdiag, zero_add]
    rw [← Finset.sum_union]
    · refine Finset.sum_congr ?_ fun _ _ => rfl
      ext k
      simp only [Finset.mem_erase, Finset.mem_univ, and_true, Finset.mem_union, Finset.mem_filter,
        true_and]
      exact ne_iff_gt_or_lt
    · rw [Finset.disjoint_filter]
      intro k _ h1 h2
      exact lt_asymm h1 h2
  simp_rw [hsplit, Finset.sum_add_distrib]
  have hswap :
      (∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k => k < j),
        (lam j - lam k) ^ 2 * ((opVjk ρ u j k).trace).re) =
      ∑ j : Fin n, ∑ k ∈ Finset.univ.filter (fun k => j < k),
        (lam j - lam k) ^ 2 * ((opVjk ρ u j k).trace).re := by
    simp_rw [Finset.sum_filter]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs with h
    · rw [trace_opVjk_symm ρ u k j]; ring
    · rfl
  rw [hswap]
  ring

/-! ### Section II: Exact `2 × D` Equivalence Theorem (Eq. (9)) -/

/-- Repaired trace-level Eq. (8) for every `2 × D` state: `Tr_B V₀ = Tr_B V₁ = Tr_B V₀₁ = Tr_B V₁₀`. -/
theorem twoByD_trace_opV_eq (ρ : MState (Fin 2 × dB)) (u : LocalONB (Fin 2)) :
    (opV ρ u 0).trace = (opVjk ρ u 0 1).trace ∧
    (opV ρ u 1).trace = (opVjk ρ u 0 1).trace ∧
    (opVjk ρ u 1 0).trace = (opVjk ρ u 0 1).trace := by
  have h0 : opV ρ u 0 = opVjk ρ u 0 1 := by
    rw [opV_eq_sum_opVjk]
    have : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [this, Finset.sum_singleton]
  have h1 : opV ρ u 1 = opVjk ρ u 1 0 := by
    rw [opV_eq_sum_opVjk]
    have : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [this, Finset.sum_singleton]
  refine ⟨by rw [h0], ?_, trace_opVjk_symm ρ u 1 0⟩
  rw [h1, trace_opVjk_symm ρ u 1 0]

/-- Eq. (9): Exact proportionality of quantum uncertainties `Q` and `U` for EVERY `2 × D`
bipartite quantum state `ρ`, EVERY local orthonormal basis `u`, and EVERY spectrum `λ`:
`U = (λ₀ - λ₁)² Re Tr_B V₀₁ = ((λ₀ - λ₁)² / 2) Q`. -/
theorem twoByD_uncertaintyU_eq_scale_Q (ρ : MState (Fin 2 × dB)) (u : LocalONB (Fin 2))
    (lam : Fin 2 → ℝ) :
    quantumUncertaintyQ ρ u = 2 * ((opVjk ρ u 0 1).trace).re ∧
    quantumUncertaintyU ρ u lam = (lam 0 - lam 1) ^ 2 * ((opVjk ρ u 0 1).trace).re ∧
    quantumUncertaintyU ρ u lam = ((lam 0 - lam 1) ^ 2 / 2) * quantumUncertaintyQ ρ u := by
  have hQ : quantumUncertaintyQ ρ u = 2 * ((opVjk ρ u 0 1).trace).re := by
    rw [quantumUncertaintyQ_eq_sum_pairs, Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun k : Fin 2 => (0 : Fin 2) < k) = {1} := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 2 => (1 : Fin 2) < k) = ∅ := by decide
    rw [hf0, hf1]
    simp
  have hU : quantumUncertaintyU ρ u lam = (lam 0 - lam 1) ^ 2 * ((opVjk ρ u 0 1).trace).re := by
    rw [quantumUncertaintyU_eq_sum_pairs, Fin.sum_univ_two]
    have hf0 : Finset.univ.filter (fun k : Fin 2 => (0 : Fin 2) < k) = {1} := by decide
    have hf1 : Finset.univ.filter (fun k : Fin 2 => (1 : Fin 2) < k) = ∅ := by decide
    rw [hf0, hf1]
    simp
  refine ⟨hQ, hU, ?_⟩
  rw [hQ, hU]
  ring

/-- Section II main theorem: for EVERY `2 × D` bipartite state `ρ` and real spectrum `λ`,
`LQU(ρ, λ) = ((λ₀ - λ₁)² / 2) D_G(ρ)`. -/
theorem twoByD_lqu_eq_scale_gqd (ρ : MState (Fin 2 × dB)) (lam : Fin 2 → ℝ) :
    localQuantumUncertainty ρ lam = ((lam 0 - lam 1) ^ 2 / 2) * geometricDiscord ρ := by
  unfold localQuantumUncertainty geometricDiscord
  have hnonneg : 0 ≤ (lam 0 - lam 1) ^ 2 / 2 := by positivity
  have hne : (Set.range (quantumUncertaintyQ ρ)).Nonempty :=
    ⟨quantumUncertaintyQ ρ (LocalONB.std (Fin 2)), LocalONB.std (Fin 2), rfl⟩
  have hbdd : BddBelow (Set.range (quantumUncertaintyQ ρ)) :=
    ⟨0, by rintro _ ⟨u, rfl⟩; exact quantumUncertaintyQ_nonneg ρ u⟩
  have hrange : (Set.range fun u => quantumUncertaintyU ρ u lam) =
      (((lam 0 - lam 1) ^ 2 / 2) * ·) '' Set.range (quantumUncertaintyQ ρ) := by
    ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨u, rfl⟩
      exact ⟨quantumUncertaintyQ ρ u, ⟨u, rfl⟩, (twoByD_uncertaintyU_eq_scale_Q ρ u lam).2.2.symm⟩
    · rintro ⟨x, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, (twoByD_uncertaintyU_eq_scale_Q ρ u lam).2.2⟩
  rw [hrange]
  -- sInf (c * · '' S) = c * sInf S for c ≥ 0
  set c : ℝ := (lam 0 - lam 1) ^ 2 / 2
  by_cases hc : c = 0
  · rw [hc, zero_mul]
    have h0 : ((0 : ℝ) * ·) '' Set.range (quantumUncertaintyQ ρ) = {0} := by
      ext y; simp [hne]
    rw [h0, csInf_singleton]
  · have hc_pos : 0 < c := lt_of_le_of_ne hnonneg (Ne.symm hc)
    apply le_antisymm
    · rw [← div_le_iff₀' hc_pos]
      apply le_csInf hne
      rintro x ⟨u, rfl⟩
      rw [div_le_iff₀' hc_pos]
      apply csInf_le
      · refine ⟨0, ?_⟩
        rintro _ ⟨x', ⟨u', rfl⟩, rfl⟩
        exact mul_nonneg hnonneg (quantumUncertaintyQ_nonneg ρ u')
      · exact ⟨quantumUncertaintyQ ρ u, ⟨u, rfl⟩, rfl⟩
    · apply le_csInf (hne.image _)
      rintro _ ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (csInf_le hbdd hx) hnonneg

/-- Exact normalization factor for the Girolami–Tufarelli–Adesso [19] Pauli spectrum `λ = (1, -1)`:
`U(ρ, u, (1, -1)) = 2 Q(ρ, u)` and `LQU(ρ, (1, -1)) = 2 D_G(ρ)`. -/
theorem twoByD_lqu_pauli_eq_two_gqd (ρ : MState (Fin 2 × dB)) :
    localQuantumUncertainty ρ ![1, -1] = 2 * geometricDiscord ρ := by
  rw [twoByD_lqu_eq_scale_gqd]
  norm_num

end CoreDefinitions

/-! ### Confirmed Erratum `e001`: Operator Equalities `V_{jk} = V_{kj}` (Eq. (6)) and `V_1 = V_2 = V_{12}` (Eq. (8)) Fail -/

section ErratumE001

def ceSqrtRaw : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun p q =>
    if p = q then (2 : ℂ)
    else if (p = (0, 0) ∧ q = (1, 1)) ∨ (p = (1, 1) ∧ q = (0, 0)) then (1 : ℂ)
    else 0

private lemma ceSqrtRaw_isHermitian : ceSqrtRaw.IsHermitian := by
  ext p q
  rcases p with ⟨a₁, b₁⟩; rcases q with ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [ceSqrtRaw]

private lemma ceSqrtRaw_posSemidef : ceSqrtRaw.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨ceSqrtRaw_isHermitian, fun v => ?_⟩
  have h : star v ⬝ᵥ ceSqrtRaw *ᵥ v =
      ((‖v (0, 0) + v (1, 1)‖ ^ 2 + ‖v (0, 0)‖ ^ 2 + ‖v (1, 1)‖ ^ 2 +
        2 * ‖v (0, 1)‖ ^ 2 + 2 * ‖v (1, 0)‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Fin.sum_univ_two, ceSqrtRaw,
      Matrix.of_apply, Pi.star_apply, Complex.star_def, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply, Complex.add_re, Complex.add_im]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_re]
      norm_num; ring
    · simp only [Complex.add_im, Complex.mul_im, Complex.conj_re, Complex.conj_im,
        Complex.ofReal_im]
      norm_num; ring
  rw [h, Complex.nonneg_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  positivity

/-- Explicit PSD square root `R = (1 / √18) [[2,0,0,1],[0,2,0,0],[0,0,2,0],[1,0,0,2]]` on `2 × 2`. -/
def ceSqrtMatEq8 : HermitianMat (Fin 2 × Fin 2) ℂ :=
  ⟨((1 / Real.sqrt 18 : ℝ) : ℂ) • ceSqrtRaw, by
    show (((1 / Real.sqrt 18 : ℝ) : ℂ) • ceSqrtRaw).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal,
      ceSqrtRaw_isHermitian.eq]⟩

private lemma ceSqrtMatEq8_nonneg : 0 ≤ ceSqrtMatEq8 := by
  rw [HermitianMat.zero_le_iff]
  have hc : (0 : ℝ) ≤ 1 / Real.sqrt 18 := by positivity
  have hsmul : ((1 / Real.sqrt 18 : ℝ) : ℂ) • ceSqrtRaw = (1 / Real.sqrt 18 : ℝ) • ceSqrtRaw := by
    ext p q; simp [Complex.real_smul]
  change (((1 / Real.sqrt 18 : ℝ) : ℂ) • ceSqrtRaw).PosSemidef
  rw [hsmul]
  exact ceSqrtRaw_posSemidef.smul hc

/-- Explicit full-rank `2 × 2` density matrix `ρ = R²` with `R = ceSqrtMatEq8` refuting the
printed operator equalities `V_{jk} = V_{kj}` (below Eq. (6)) and `V_1 = V_2 = V_{12}` (Eq. (8)). -/
def counterexampleStateEq8 : MState (Fin 2 × Fin 2) where
  M := ⟨ceSqrtMatEq8.mat * ceSqrtMatEq8.mat, by
    show (ceSqrtMatEq8.mat * ceSqrtMatEq8.mat).IsHermitian
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, ceSqrtMatEq8.H.eq]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    simpa [ceSqrtMatEq8.2] using Matrix.posSemidef_conjTranspose_mul_self ceSqrtMatEq8.mat
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    have hsq18 : ((1 / Real.sqrt 18 : ℝ) : ℂ) * ((1 / Real.sqrt 18 : ℝ) : ℂ) = (1 / 18 : ℂ) := by
      rw [← Complex.ofReal_mul]
      have : (1 / Real.sqrt 18 : ℝ) * (1 / Real.sqrt 18) = 1 / 18 := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt (by norm_num)]
      rw [this]; push_cast; rfl
    have htr_raw : (ceSqrtRaw * ceSqrtRaw).trace = 18 := by
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
        ceSqrtRaw]
      norm_num
    have htrC : (ceSqrtMatEq8.mat * ceSqrtMatEq8.mat).trace = 1 := by
      change ((((1 / Real.sqrt 18 : ℝ) : ℂ) • ceSqrtRaw) *
        (((1 / Real.sqrt 18 : ℝ) : ℂ) • ceSqrtRaw)).trace = 1
      rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul, smul_eq_mul, hsq18, htr_raw]
      norm_num
    change ((ceSqrtMatEq8.mat * ceSqrtMatEq8.mat).trace).re = 1
    rw [htrC, Complex.one_re]

/-- **Confirmed Erratum `e001` (Sec. II, below Eq. (6) & Eq. (8))**:
On the valid full-rank `2 × 2` state `counterexampleStateEq8` in the computational basis on `A`,
`V₀ = V₀₁ = (1/18) |0⟩⟨0| ≠ (1/18) |1⟩⟨1| = V₁₀ = V₁` as operators on `H_B` (disproving both
`V_{jk} = V_{kj}` below Eq. (6) and `V_1 = V_2 = V_{12}` in Eq. (8)), even though their traces
coincide: `Tr_B V₀ = Tr_B V₁ = Tr_B V₀₁ = 1/18`. -/
theorem erratum_eq6_eq8_operator_ne :
    let u := LocalONB.std (Fin 2)
    opV counterexampleStateEq8 u 0 = opVjk counterexampleStateEq8 u 0 1 ∧
    opV counterexampleStateEq8 u 1 = opVjk counterexampleStateEq8 u 1 0 ∧
    opVjk counterexampleStateEq8 u 0 1 ≠ opVjk counterexampleStateEq8 u 1 0 ∧
    opV counterexampleStateEq8 u 0 ≠ opV counterexampleStateEq8 u 1 ∧
    (opV counterexampleStateEq8 u 0).trace = (1 / 18 : ℂ) ∧
    (opV counterexampleStateEq8 u 1).trace = (1 / 18 : ℂ) := by
  have hsqrt : counterexampleStateEq8.M.sqrt = ceSqrtMatEq8 :=
    hermitianMat_sqrt_eq_of_sq ceSqrtMatEq8_nonneg rfl
  have hsq18 : (((Real.sqrt 18 : ℝ) : ℂ)⁻¹) * (((Real.sqrt 18 : ℝ) : ℂ)⁻¹) = (18 : ℂ)⁻¹ := by
    rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
    norm_num
  set u := LocalONB.std (Fin 2)
  have hV0 : opV counterexampleStateEq8 u 0 = opVjk counterexampleStateEq8 u 0 1 := by
    rw [opV_eq_sum_opVjk]
    have : (Finset.univ : Finset (Fin 2)).erase 0 = {1} := by decide
    rw [this, Finset.sum_singleton]
  have hV1 : opV counterexampleStateEq8 u 1 = opVjk counterexampleStateEq8 u 1 0 := by
    rw [opV_eq_sum_opVjk]
    have : (Finset.univ : Finset (Fin 2)).erase 1 = {0} := by decide
    rw [this, Finset.sum_singleton]
  have hce : ceSqrtMatEq8.mat = ((1 / Real.sqrt 18 : ℝ) : ℂ) • ceSqrtRaw := rfl
  have hV01_00 : opVjk counterexampleStateEq8 u 0 1 0 0 = (1 / 18 : ℂ) := by
    simp only [opVjk, hsqrt, hce, blockMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      u, LocalONB.std, Matrix.smul_apply, smul_eq_mul, ceSqrtRaw]
    norm_num
    linear_combination hsq18
  have hV10_00 : opVjk counterexampleStateEq8 u 1 0 0 0 = 0 := by
    simp only [opVjk, hsqrt, hce, blockMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      u, LocalONB.std, Matrix.smul_apply, smul_eq_mul, ceSqrtRaw]
    norm_num
  have hV01_11 : opVjk counterexampleStateEq8 u 0 1 1 1 = 0 := by
    simp only [opVjk, hsqrt, hce, blockMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      u, LocalONB.std, Matrix.smul_apply, smul_eq_mul, ceSqrtRaw]
    norm_num
  have hV10_11 : opVjk counterexampleStateEq8 u 1 0 1 1 = (1 / 18 : ℂ) := by
    simp only [opVjk, hsqrt, hce, blockMat, Matrix.mul_apply, Matrix.of_apply, Fin.sum_univ_two,
      u, LocalONB.std, Matrix.smul_apply, smul_eq_mul, ceSqrtRaw]
    norm_num
    linear_combination hsq18
  have hne : opVjk counterexampleStateEq8 u 0 1 ≠ opVjk counterexampleStateEq8 u 1 0 := by
    intro h
    have h00 := congrFun (congrFun h 0) 0
    rw [hV01_00, hV10_00] at h00
    norm_num at h00
  have htr0 : (opV counterexampleStateEq8 u 0).trace = (1 / 18 : ℂ) := by
    rw [hV0, Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag, hV01_00, hV01_11]
  have htr1 : (opV counterexampleStateEq8 u 1).trace = (1 / 18 : ℂ) := by
    rw [hV1, Matrix.trace, Fin.sum_univ_two]
    simp [Matrix.diag, hV10_00, hV10_11]
  exact ⟨hV0, hV1, hne, by rw [hV0, hV1]; exact hne, htr0, htr1⟩

end ErratumE001

/-! ### Section III: Pure States, Exact `d × D` Proof of Eq. (13), and `3 × D` Non-Equivalence -/

section PureStatesAndNonEquiv

/-- Pure bipartite state in Schmidt form `|Ψ⟩ = ∑_{m=0}^{d-1} √s_m |α_m⟩ |β_m⟩` on `Fin d × Fin D`
(`d ≤ D`), with arbitrary orthonormal bases `α` on `A` and `β` on `B` (Eq. (10)). -/
def schmidtKet {d D : ℕ} (hd : d ≤ D) (s : Fin d → ℝ) (α : LocalONB (Fin d))
    (β : LocalONB (Fin D)) : Fin d × Fin D → ℂ :=
  fun p => ∑ m : Fin d, ((Real.sqrt (s m) : ℝ) : ℂ) * α.vec m p.1 * β.vec (Fin.castLE hd m) p.2

theorem schmidtKet_norm_sq {d D : ℕ} (hd : d ≤ D) {s : Fin d → ℝ}
    (hs_nonneg : ∀ m, 0 ≤ s m) (hs_sum : ∑ m : Fin d, s m = 1)
    (α : LocalONB (Fin d)) (β : LocalONB (Fin D)) :
    ∑ p : Fin d × Fin D, star (schmidtKet hd s α β p) * schmidtKet hd s α β p = 1 := by
  simp only [schmidtKet, Fintype.sum_prod_type, star_sum, star_mul, Complex.star_def,
    Complex.conj_ofReal]
  have hexp :
      (∑ a : Fin d, ∑ b : Fin D,
        (∑ m : Fin d, ((Real.sqrt (s m) : ℝ) : ℂ) * star (α.vec m a) * star (β.vec (Fin.castLE hd m) b)) *
        (∑ n : Fin d, ((Real.sqrt (s n) : ℝ) : ℂ) * α.vec n a * β.vec (Fin.castLE hd n) b)) =
      ∑ m : Fin d, ∑ n : Fin d,
        ((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
        (∑ a : Fin d, star (α.vec m a) * α.vec n a) *
        (∑ b : Fin D, star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b) := by
    have hL : ∀ a : Fin d, ∀ b : Fin D,
        (∑ m : Fin d, ((Real.sqrt (s m) : ℝ) : ℂ) * star (α.vec m a) * star (β.vec (Fin.castLE hd m) b)) *
        (∑ n : Fin d, ((Real.sqrt (s n) : ℝ) : ℂ) * α.vec n a * β.vec (Fin.castLE hd n) b) =
        ∑ m : Fin d, ∑ n : Fin d,
          (((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
            (star (α.vec m a) * α.vec n a) *
            (star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b)) := by
      intro a b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun m _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by push_cast; ring
    have hR : ∀ m n : Fin d,
        ((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
        (∑ a : Fin d, star (α.vec m a) * α.vec n a) *
        (∑ b : Fin D, star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b) =
        ∑ a : Fin d, ∑ b : Fin D,
          (((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
            (star (α.vec m a) * α.vec n a) *
            (star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b)) := by
      intro m n
      calc ((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
            (∑ a : Fin d, star (α.vec m a) * α.vec n a) *
            (∑ b : Fin D, star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b)
          = (∑ a : Fin d, ((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
              (star (α.vec m a) * α.vec n a)) *
            (∑ b : Fin D, star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b) := by
              congr 1; exact Finset.mul_sum _ _ _
        _ = ∑ a : Fin d, ∑ b : Fin D,
              (((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
                (star (α.vec m a) * α.vec n a) *
                (star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b)) := by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
    simp_rw [hL, hR]
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => ?_
    conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
  have hre : ∀ a b,
      (∑ m : Fin d, star (β.vec (Fin.castLE hd m) b) * (star (α.vec m a) * ↑(Real.sqrt (s m)))) =
      ∑ m : Fin d, ↑(Real.sqrt (s m)) * star (α.vec m a) * star (β.vec (Fin.castLE hd m) b) := by
    intro a b; refine Finset.sum_congr rfl fun m _ => by ring
  simp_rw [← Complex.star_def, hre]
  rw [hexp]
  trans ∑ m : Fin d, ((s m : ℝ) : ℂ)
  · refine Finset.sum_congr rfl fun m _ => ?_
    trans ∑ n : Fin d, if m = n then ((s m : ℝ) : ℂ) else 0
    · refine Finset.sum_congr rfl fun n _ => ?_
      rw [α.orthonormal m n]
      split_ifs with h
      · subst h
        rw [β.orthonormal]
        simp only [↓reduceIte, mul_one, Real.mul_self_sqrt (hs_nonneg m)]
      · simp
    · simp
  · rw [← Complex.ofReal_sum, hs_sum, Complex.ofReal_one]

/-- Pure bipartite `MState` `|Ψ⟩⟨Ψ|` in Schmidt form (Eq. (10)). -/
def schmidtPureState {d D : ℕ} (hd : d ≤ D) (s : Fin d → ℝ)
    (hs_nonneg : ∀ m, 0 ≤ s m) (hs_sum : ∑ m : Fin d, s m = 1)
    (α : LocalONB (Fin d)) (β : LocalONB (Fin D)) : MState (Fin d × Fin D) where
  M := ⟨Matrix.of fun p q => schmidtKet hd s α β p * star (schmidtKet hd s α β q), by
    show (Matrix.of fun p q => schmidtKet hd s α β p * star (schmidtKet hd s α β q)).IsHermitian
    ext p q; simp [mul_comm]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨by
      show (Matrix.of fun p q => schmidtKet hd s α β p * star (schmidtKet hd s α β q)).IsHermitian
      ext p q; simp [mul_comm], fun v => ?_⟩
    set c : ℂ := ∑ p : Fin d × Fin D, star (v p) * schmidtKet hd s α β p
    have hq : star v ⬝ᵥ (Matrix.of fun p q => schmidtKet hd s α β p * star (schmidtKet hd s α β q)) *ᵥ v =
        c * star c := by
      simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, c, star_sum, star_mul,
        star_star]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    change 0 ≤ star v ⬝ᵥ (Matrix.of fun p q => schmidtKet hd s α β p * star (schmidtKet hd s α β q)) *ᵥ v
    rw [hq, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.nonneg_iff]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
    positivity
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    have htrC : (Matrix.of fun p q : Fin d × Fin D =>
        schmidtKet hd s α β p * star (schmidtKet hd s α β q)).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.of_apply]
      simpa [mul_comm] using schmidtKet_norm_sq hd hs_nonneg hs_sum α β
    change ((Matrix.of fun p q : Fin d × Fin D =>
        schmidtKet hd s α β p * star (schmidtKet hd s α β q)).trace).re = 1
    rw [htrC, Complex.one_re]

/-- Any pure Schmidt state satisfies `ρ^{1/2} = ρ`. -/
theorem schmidtPureState_sqrt_eq_self {d D : ℕ} (hd : d ≤ D) (s : Fin d → ℝ)
    (hs_nonneg : ∀ m, 0 ≤ s m) (hs_sum : ∑ m : Fin d, s m = 1)
    (α : LocalONB (Fin d)) (β : LocalONB (Fin D)) :
    (schmidtPureState hd s hs_nonneg hs_sum α β).M.sqrt =
      (schmidtPureState hd s hs_nonneg hs_sum α β).M := by
  apply hermitianMat_sqrt_eq_of_sq (schmidtPureState hd s hs_nonneg hs_sum α β).nonneg
  ext p q
  simp only [Matrix.mul_apply]
  change (∑ r : Fin d × Fin D,
      (schmidtKet hd s α β p * star (schmidtKet hd s α β r)) *
      (schmidtKet hd s α β r * star (schmidtKet hd s α β q))) =
    schmidtKet hd s α β p * star (schmidtKet hd s α β q)
  have hfac : ∑ r : Fin d × Fin D,
      schmidtKet hd s α β p * star (schmidtKet hd s α β r) *
      (schmidtKet hd s α β r * star (schmidtKet hd s α β q)) =
      schmidtKet hd s α β p *
      (∑ r : Fin d × Fin D, star (schmidtKet hd s α β r) * schmidtKet hd s α β r) *
      star (schmidtKet hd s α β q) := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ => by ring
  rw [hfac, schmidtKet_norm_sq hd hs_nonneg hs_sum α β, mul_one]

/-- Overlap weight `p_j = ∑_m s_m |⟨α_m | u_j⟩|²` of a Schmidt state in local basis `u`. -/
def pureProb {d : ℕ} (s : Fin d → ℝ) (α u : LocalONB (Fin d)) (j : Fin d) : ℝ :=
  ∑ m : Fin d, s m * ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2

/-- Overlap transition matrix `M_{mj} = |⟨α_m | u_j⟩|²` is doubly stochastic. -/
theorem overlap_doublyStochastic {d : ℕ} (α u : LocalONB (Fin d)) :
    (∀ m j : Fin d, 0 ≤ ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2) ∧
    (∀ m : Fin d, ∑ j : Fin d, ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2 = 1) ∧
    (∀ j : Fin d, ∑ m : Fin d, ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2 = 1) := by
  refine ⟨fun _ _ => sq_nonneg _, ?_, ?_⟩
  · intro m
    have hC : ((∑ j : Fin d, ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      have hterm : ∀ j : Fin d,
          ((‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ : ℝ) : ℂ) ^ 2 =
          (∑ a : Fin d, star (α.vec m a) * u.vec j a) *
          (∑ b : Fin d, α.vec m b * star (u.vec j b)) := by
        intro j
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        congr 1
        rw [← Complex.star_def, star_sum]
        refine Finset.sum_congr rfl fun b _ => by simp only [star_mul, star_star, mul_comm]
      simp_rw [hterm, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      trans ∑ a : Fin d, ∑ b : Fin d, (star (α.vec m a) * α.vec m b) *
          (∑ j : Fin d, u.vec j a * star (u.vec j b))
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      · simp_rw [u.complete]
        trans ∑ a : Fin d, star (α.vec m a) * α.vec m a
        · refine Finset.sum_congr rfl fun a _ => ?_
          simp only [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq Finset.univ a]; simp
        · simpa using α.orthonormal m m
    exact_mod_cast hC
  · intro j
    have hC : ((∑ m : Fin d, ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2 : ℝ) : ℂ) = 1 := by
      push_cast
      have hterm : ∀ m : Fin d,
          ((‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ : ℝ) : ℂ) ^ 2 =
          (∑ a : Fin d, star (α.vec m a) * u.vec j a) *
          (∑ b : Fin d, α.vec m b * star (u.vec j b)) := by
        intro m
        rw [← Complex.ofReal_pow, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj]
        congr 1
        rw [← Complex.star_def, star_sum]
        refine Finset.sum_congr rfl fun b _ => by simp only [star_mul, star_star, mul_comm]
      simp_rw [hterm, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs => arg 2; ext a; rw [Finset.sum_comm]
      trans ∑ a : Fin d, ∑ b : Fin d, (u.vec j a * star (u.vec j b)) *
          (∑ m : Fin d, α.vec m b * star (α.vec m a))
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by ring
      · simp_rw [α.complete]
        trans ∑ a : Fin d, star (u.vec j a) * u.vec j a
        · refine Finset.sum_congr rfl fun a _ => ?_
          simp only [mul_ite, mul_one, mul_zero]
          rw [Finset.sum_ite_eq' Finset.univ a]; simp [mul_comm]
        · simpa using u.orthonormal j j
    exact_mod_cast hC

theorem pureProb_nonneg {d : ℕ} {s : Fin d → ℝ} (hs_nonneg : ∀ m, 0 ≤ s m)
    (α u : LocalONB (Fin d)) (j : Fin d) : 0 ≤ pureProb s α u j :=
  Finset.sum_nonneg fun m _ => mul_nonneg (hs_nonneg m) (sq_nonneg _)

theorem pureProb_sum {d : ℕ} {s : Fin d → ℝ} (hs_sum : ∑ m : Fin d, s m = 1)
    (α u : LocalONB (Fin d)) : ∑ j : Fin d, pureProb s α u j = 1 := by
  unfold pureProb
  rw [Finset.sum_comm]
  trans ∑ m : Fin d, s m * 1
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [← Finset.mul_sum, (overlap_doublyStochastic α u).2.1 m]
  · simpa using hs_sum

/-- Eq. (11): For a pure Schmidt state `|Ψ⟩ = ∑ √s_m |α_m⟩|β_m⟩`,
`Re Tr_B V_{jk} = (∑_m s_m |⟨α_m | u_j⟩|²) (∑_n s_n |⟨α_n | u_k⟩|²) = p_j p_k`. -/
theorem schmidtPure_trace_opVjk {d D : ℕ} (hd : d ≤ D) (s : Fin d → ℝ)
    (hs_nonneg : ∀ m, 0 ≤ s m) (hs_sum : ∑ m : Fin d, s m = 1)
    (α u : LocalONB (Fin d)) (β : LocalONB (Fin D)) (j k : Fin d) :
    ((opVjk (schmidtPureState hd s hs_nonneg hs_sum α β) u j k).trace).re =
      pureProb s α u j * pureProb s α u k := by
  set ρ := schmidtPureState hd s hs_nonneg hs_sum α β
  have hsqrt : ρ.M.sqrt = ρ.M := schmidtPureState_sqrt_eq_self hd s hs_nonneg hs_sum α β
  -- Compute blockMat ρ.m u j k entrywise as outer product |φ_j⟩⟨φ_k| on B
  set φ : Fin d → Fin D → ℂ := fun l b =>
    ∑ m : Fin d, ((Real.sqrt (s m) : ℝ) : ℂ) *
      (∑ a : Fin d, star (u.vec l a) * α.vec m a) * β.vec (Fin.castLE hd m) b
  have hblock : ∀ j' k' : Fin d, ∀ b₁ b₂ : Fin D,
      blockMat ρ.m u j' k' b₁ b₂ = φ j' b₁ * star (φ k' b₂) := by
    intro j' k' b₁ b₂
    simp only [blockMat, Matrix.of_apply, ρ, schmidtPureState, schmidtKet, φ]
    -- expand product of two sums
    have hL :
        (∑ a₁ : Fin d, star (u.vec j' a₁) *
          (∑ m : Fin d, ↑(Real.sqrt (s m)) * α.vec m a₁ * β.vec (Fin.castLE hd m) b₁)) =
        φ j' b₁ := by
      simp only [φ, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun a₁ _ => by ring
    have hR :
        (∑ a₂ : Fin d,
          star (∑ n : Fin d, ↑(Real.sqrt (s n)) * α.vec n a₂ * β.vec (Fin.castLE hd n) b₂) *
          u.vec k' a₂) =
        star (φ k' b₂) := by
      have hreal : ∀ n : Fin d, star ((Real.sqrt (s n) : ℝ) : ℂ) = ((Real.sqrt (s n) : ℝ) : ℂ) :=
        fun _ => by simp
      simp only [φ, star_sum, star_mul, star_star, hreal]
      have hL1 : ∀ a₂ : Fin d,
          (∑ n : Fin d, star (β.vec (Fin.castLE hd n) b₂) * (star (α.vec n a₂) * ↑(Real.sqrt (s n)))) *
            u.vec k' a₂ =
          ∑ n : Fin d,
            star (β.vec (Fin.castLE hd n) b₂) *
              (star (α.vec n a₂) * u.vec k' a₂ * ↑(Real.sqrt (s n))) := by
        intro a₂; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ => by ring
      have hR1 : ∀ n : Fin d,
          star (β.vec (Fin.castLE hd n) b₂) *
            ((∑ a₂ : Fin d, star (α.vec n a₂) * u.vec k' a₂) * ↑(Real.sqrt (s n))) =
          ∑ a₂ : Fin d,
            star (β.vec (Fin.castLE hd n) b₂) *
              (star (α.vec n a₂) * u.vec k' a₂ * ↑(Real.sqrt (s n))) := by
        intro n; rw [Finset.sum_mul, Finset.mul_sum]
      simp_rw [hL1, hR1]
      exact Finset.sum_comm
    calc ∑ a₁ : Fin d, ∑ a₂ : Fin d,
          star (u.vec j' a₁) *
            ((∑ m : Fin d, ↑(Real.sqrt (s m)) * α.vec m a₁ * β.vec (Fin.castLE hd m) b₁) *
             star (∑ n : Fin d, ↑(Real.sqrt (s n)) * α.vec n a₂ * β.vec (Fin.castLE hd n) b₂)) *
          u.vec k' a₂
        = (∑ a₁ : Fin d, star (u.vec j' a₁) *
            (∑ m : Fin d, ↑(Real.sqrt (s m)) * α.vec m a₁ * β.vec (Fin.castLE hd m) b₁)) *
          (∑ a₂ : Fin d,
            star (∑ n : Fin d, ↑(Real.sqrt (s n)) * α.vec n a₂ * β.vec (Fin.castLE hd n) b₂) *
            u.vec k' a₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun a₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun a₂ _ => by ring
      _ = φ j' b₁ * star (φ k' b₂) := by rw [hL, hR]
  -- Norm squared of φ l is pureProb s α u l
  have hnorm : ∀ l : Fin d, ∑ b : Fin D, star (φ l b) * φ l b = ((pureProb s α u l : ℝ) : ℂ) := by
    intro l
    have hinner : ∀ m, star (∑ a : Fin d, star (u.vec l a) * α.vec m a) =
        ∑ a : Fin d, star (α.vec m a) * u.vec l a := by
      intro m; simp [star_sum, star_mul, mul_comm]
    have hterm_star : ∀ (m : Fin d) (b : Fin D),
        star (((Real.sqrt (s m) : ℝ) : ℂ) * (∑ a : Fin d, star (u.vec l a) * α.vec m a) *
          β.vec (Fin.castLE hd m) b) =
        ((Real.sqrt (s m) : ℝ) : ℂ) * star (∑ a : Fin d, star (u.vec l a) * α.vec m a) *
          star (β.vec (Fin.castLE hd m) b) := by
      intro m b
      have hs_s : star ((Real.sqrt (s m) : ℝ) : ℂ) = ((Real.sqrt (s m) : ℝ) : ℂ) := by simp
      simp only [star_mul, hs_s]; ring
    have hexp :
        ∑ b : Fin D, star (φ l b) * φ l b =
        ∑ m : Fin d, ∑ n : Fin d,
          ((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
          (star (∑ a : Fin d, star (u.vec l a) * α.vec m a) *
           (∑ a : Fin d, star (u.vec l a) * α.vec n a)) *
          (∑ b : Fin D, star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b) := by
      have hstar_φ : ∀ b : Fin D,
          star (φ l b) = ∑ m : Fin d,
            ((Real.sqrt (s m) : ℝ) : ℂ) * star (∑ a : Fin d, star (u.vec l a) * α.vec m a) *
              star (β.vec (Fin.castLE hd m) b) := by
        intro b
        dsimp only [φ]
        rw [star_sum]
        exact Finset.sum_congr rfl fun m _ => hterm_star m b
      simp_rw [hstar_φ]
      dsimp only [φ]
      have hL1 : ∀ b : Fin D,
          (∑ m : Fin d, ↑(Real.sqrt (s m)) * star (∑ a : Fin d, star (u.vec l a) * α.vec m a) *
            star (β.vec (Fin.castLE hd m) b)) *
          (∑ n : Fin d, ↑(Real.sqrt (s n)) * (∑ a : Fin d, star (u.vec l a) * α.vec n a) *
            β.vec (Fin.castLE hd n) b) =
          ∑ m : Fin d, ∑ n : Fin d,
            ((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
            (star (∑ a : Fin d, star (u.vec l a) * α.vec m a) *
             (∑ a : Fin d, star (u.vec l a) * α.vec n a)) *
            (star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b) := by
        intro b; rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => by push_cast; ring
      have hR1 : ∀ m n : Fin d,
          ((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
          (star (∑ a : Fin d, star (u.vec l a) * α.vec m a) *
           (∑ a : Fin d, star (u.vec l a) * α.vec n a)) *
          (∑ b : Fin D, star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b) =
          ∑ b : Fin D,
            ((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
            (star (∑ a : Fin d, star (u.vec l a) * α.vec m a) *
             (∑ a : Fin d, star (u.vec l a) * α.vec n a)) *
            (star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b) :=
        fun m n => Finset.mul_sum _ _ _
      simp_rw [hL1, hR1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
    rw [hexp]
    calc ∑ m : Fin d, ∑ n : Fin d,
          ((Real.sqrt (s m) * Real.sqrt (s n) : ℝ) : ℂ) *
          (star (∑ a : Fin d, star (u.vec l a) * α.vec m a) *
           (∑ a : Fin d, star (u.vec l a) * α.vec n a)) *
          (∑ b : Fin D, star (β.vec (Fin.castLE hd m) b) * β.vec (Fin.castLE hd n) b)
        = ∑ m : Fin d, ((s m * ‖∑ a : Fin d, star (α.vec m a) * u.vec l a‖ ^ 2 : ℝ) : ℂ) := by
          refine Finset.sum_congr rfl fun m _ => ?_
          trans ∑ n : Fin d, if m = n then
              ((s m * ‖∑ a : Fin d, star (α.vec m a) * u.vec l a‖ ^ 2 : ℝ) : ℂ) else 0
          · refine Finset.sum_congr rfl fun n _ => ?_
            rw [β.orthonormal]
            have hinj : (Fin.castLE hd m = Fin.castLE hd n) ↔ m = n := by
              simp [Fin.ext_iff]
            rw [if_congr hinj rfl rfl]
            split_ifs with h
            · subst h
              rw [mul_one, Real.mul_self_sqrt (hs_nonneg m), Complex.ofReal_mul]
              congr 1
              rw [← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def,
                ← hinner m, star_star]
            · simp
          · simp
      _ = ((pureProb s α u l : ℝ) : ℂ) := by rw [← Complex.ofReal_sum]; rfl
  -- Now evaluate Tr(opVjk ρ u j k) = Tr(|φ_j⟩⟨φ_k| |φ_k⟩⟨φ_j|) = ‖φ_j‖² ‖φ_k‖²
  have htr : (opVjk ρ u j k).trace =
      ((pureProb s α u j : ℝ) : ℂ) * ((pureProb s α u k : ℝ) : ℂ) := by
    unfold opVjk
    rw [hsqrt]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
    have hrew : ∀ b₁ b₂ : Fin D,
        blockMat ρ.M.mat u j k b₁ b₂ * blockMat ρ.M.mat u k j b₂ b₁ =
        (φ j b₁ * star (φ k b₂)) * (φ k b₂ * star (φ j b₁)) := fun b₁ b₂ => by
      change blockMat ρ.m u j k b₁ b₂ * blockMat ρ.m u k j b₂ b₁ = _
      rw [hblock j k b₁ b₂, hblock k j b₂ b₁]
    simp_rw [hrew]
    calc ∑ b₁ : Fin D, ∑ b₂ : Fin D, (φ j b₁ * star (φ k b₂)) * (φ k b₂ * star (φ j b₁))
        = (∑ b₁ : Fin D, star (φ j b₁) * φ j b₁) * (∑ b₂ : Fin D, star (φ k b₂) * φ k b₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b₂ _ => by ring
      _ = ((pureProb s α u j : ℝ) : ℂ) * ((pureProb s α u k : ℝ) : ℂ) := by
          rw [hnorm j, hnorm k]
  rw [htr, ← Complex.ofReal_mul, Complex.ofReal_re]

/-- Exact pure-state uncertainty `Q` formula: `Q(ρ, u) = 2 ∑_{j<k} p_j p_k = 1 - ∑_j p_j²`. -/
theorem schmidtPure_Q_formula {d D : ℕ} (hd : d ≤ D) (s : Fin d → ℝ)
    (hs_nonneg : ∀ m, 0 ≤ s m) (hs_sum : ∑ m : Fin d, s m = 1)
    (α u : LocalONB (Fin d)) (β : LocalONB (Fin D)) :
    quantumUncertaintyQ (schmidtPureState hd s hs_nonneg hs_sum α β) u =
      1 - ∑ j : Fin d, (pureProb s α u j) ^ 2 := by
  rw [quantumUncertaintyQ_eq_sum_offdiag]
  simp_rw [schmidtPure_trace_opVjk hd s hs_nonneg hs_sum α u β]
  have hsum : ∑ j : Fin d, pureProb s α u j = 1 := pureProb_sum hs_sum α u
  have h1 : (∑ j : Fin d, pureProb s α u j) ^ 2 =
      (∑ j : Fin d, (pureProb s α u j) ^ 2) +
      ∑ j : Fin d, ∑ k ∈ Finset.univ.erase j, pureProb s α u j * pureProb s α u k := by
    rw [sq, Finset.sum_mul]
    trans ∑ j : Fin d, ((pureProb s α u j) ^ 2 +
        ∑ k ∈ Finset.univ.erase j, pureProb s α u j * pureProb s α u k)
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j), sq]
    · rw [Finset.sum_add_distrib]
  rw [hsum, one_pow] at h1
  linarith

/-- Discrete Fourier basis `|u_j⟩ = (1/√d) ∑_m exp(2π i j m / d) |α_m⟩` on `Fin d` (`d ≥ 1`),
which equalizes all overlap probabilities `p_j = 1/d` and attains `max Q = 1 - 1/d`. -/
def fourierBasis {d : ℕ} (hd : 0 < d) (α : LocalONB (Fin d)) : LocalONB (Fin d) where
  vec j a := ((1 / Real.sqrt d : ℝ) : ℂ) *
    ∑ m : Fin d, Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)) * α.vec m a
  orthonormal j k := by
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hsq : ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) = (1 / (d : ℂ)) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hdR.le]
      push_cast; rfl
    have hexp :
        (∑ a : Fin d,
          star (((1 / Real.sqrt d : ℝ) : ℂ) *
            ∑ m : Fin d, Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)) * α.vec m a) *
          (((1 / Real.sqrt d : ℝ) : ℂ) *
            ∑ n : Fin d, Complex.exp (2 * Real.pi * Complex.I * (k.val * n.val : ℂ) / (d : ℂ)) * α.vec n a)) =
        (1 / (d : ℂ)) * ∑ m : Fin d,
          Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) - (j.val : ℂ)) * (m.val : ℂ) / (d : ℂ)) := by
      simp only [star_mul, star_sum, Complex.star_def, Complex.conj_ofReal]
      have hconj : ∀ (j' m' : Fin d),
          starRingEnd ℂ (Complex.exp (2 * Real.pi * Complex.I * (j'.val * m'.val : ℂ) / (d : ℂ))) =
          Complex.exp (-(2 * Real.pi * Complex.I * (j'.val * m'.val : ℂ) / (d : ℂ))) := by
        intro j' m'
        rw [← Complex.exp_conj]
        congr 1
        simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
        ring
      simp_rw [hconj, ← Complex.star_def]
      calc ∑ a : Fin d,
            ((∑ m : Fin d, star (α.vec m a) *
                Complex.exp (-(2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)))) *
              ((1 / Real.sqrt d : ℝ) : ℂ)) *
            (((1 / Real.sqrt d : ℝ) : ℂ) *
              ∑ n : Fin d, Complex.exp (2 * Real.pi * Complex.I * (k.val * n.val : ℂ) / (d : ℂ)) * α.vec n a)
          = (1 / (d : ℂ)) * ∑ m : Fin d, ∑ n : Fin d,
              (Complex.exp (-(2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ))) *
               Complex.exp (2 * Real.pi * Complex.I * (k.val * n.val : ℂ) / (d : ℂ))) *
              (∑ a : Fin d, star (α.vec m a) * α.vec n a) := by
            rw [← hsq, Finset.mul_sum]
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            conv_lhs => arg 2; ext m; rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ =>
              Finset.sum_congr rfl fun a _ => by ring
        _ = (1 / (d : ℂ)) * ∑ m : Fin d,
              Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) - (j.val : ℂ)) * (m.val : ℂ) / (d : ℂ)) := by
            congr 1
            refine Finset.sum_congr rfl fun m _ => ?_
            trans ∑ n : Fin d, if m = n then
                Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) - (j.val : ℂ)) * (m.val : ℂ) / (d : ℂ)) else 0
            · refine Finset.sum_congr rfl fun n _ => ?_
              rw [α.orthonormal m n]
              split_ifs with h
              · subst h
                rw [mul_one, ← Complex.exp_add]
                congr 1; ring
              · simp
            · simp
    rw [hexp]
    split_ifs with hjk
    · subst hjk
      have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
      simp [hd0]
    · set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) - (j.val : ℂ)) / (d : ℂ))
      have hω_pow : ∀ m : Fin d,
          Complex.exp (2 * Real.pi * Complex.I * ((k.val : ℂ) - (j.val : ℂ)) * (m.val : ℂ) / (d : ℂ)) =
          ω ^ m.val := by
        intro m
        rw [← Complex.exp_nat_mul]
        congr 1; ring
      have hω_d : ω ^ d = 1 := by
        rw [← Complex.exp_nat_mul]
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have harg : (d : ℂ) * (2 * Real.pi * Complex.I * ((k.val : ℂ) - (j.val : ℂ)) / (d : ℂ)) =
            (((k.val : ℤ) - (j.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hd0]; push_cast; ring
        rw [harg]
        exact Complex.exp_int_mul_two_pi_mul_I ((k.val : ℤ) - (j.val : ℤ))
      have hω_ne : ω ≠ 1 := by
        intro h1
        rw [Complex.exp_eq_one_iff] at h1
        rcases h1 with ⟨n, hn⟩
        have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
          simp [Real.pi_ne_zero, Complex.I_ne_zero]
        have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
        have hrat : ((k.val : ℤ) - (j.val : ℤ) : ℂ) = (n : ℂ) * (d : ℂ) := by
          have h2 : (2 * Real.pi * Complex.I) * ((k.val : ℂ) - (j.val : ℂ)) =
              (2 * Real.pi * Complex.I) * ((n : ℂ) * (d : ℂ)) := by
            have hmuld := congrArg (· * (d : ℂ)) hn
            have hsimp : 2 * Real.pi * Complex.I * ((k.val : ℂ) - (j.val : ℂ)) / (d : ℂ) * (d : ℂ) =
                2 * Real.pi * Complex.I * ((k.val : ℂ) - (j.val : ℂ)) := div_mul_cancel₀ _ hd0
            rw [hsimp] at hmuld
            linear_combination hmuld
          have h3 := mul_left_cancel₀ hpi h2
          push_cast; exact h3
        have hint : (k.val : ℤ) - (j.val : ℤ) = n * (d : ℤ) := by exact_mod_cast hrat
        have hlt1 : -(d : ℤ) < (k.val : ℤ) - (j.val : ℤ) := by omega
        have hlt2 : (k.val : ℤ) - (j.val : ℤ) < (d : ℤ) := by omega
        have hn0 : n = 0 := by nlinarith
        subst hn0
        have hkj : k.val = j.val := by omega
        exact hjk (Fin.ext hkj.symm)
      have hgeom : ∑ m : Fin d, ω ^ m.val = 0 := by
        rw [Fin.sum_univ_eq_sum_range (fun m => ω ^ m) d]
        have hgs := geom_sum_mul ω d
        rw [hω_d, sub_self] at hgs
        exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hω_ne)
      simp_rw [hω_pow]
      rw [hgeom, mul_zero]
  complete a b := by
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
    have hsq : ((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ) = (1 / (d : ℂ)) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt hdR.le]
      push_cast; rfl
    have hconj : ∀ (j' n' : Fin d),
        star (Complex.exp (2 * Real.pi * Complex.I * (j'.val * n'.val : ℂ) / (d : ℂ))) =
        Complex.exp (-(2 * Real.pi * Complex.I * (j'.val * n'.val : ℂ) / (d : ℂ))) := by
      intro j' n'
      rw [Complex.star_def, ← Complex.exp_conj]
      congr 1
      simp [map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      ring
    have hexp :
        (∑ j : Fin d,
          (((1 / Real.sqrt d : ℝ) : ℂ) *
            ∑ m : Fin d, Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)) * α.vec m a) *
          star (((1 / Real.sqrt d : ℝ) : ℂ) *
            ∑ n : Fin d, Complex.exp (2 * Real.pi * Complex.I * (j.val * n.val : ℂ) / (d : ℂ)) * α.vec n b)) =
        ∑ m : Fin d, ∑ n : Fin d, (α.vec m a * star (α.vec n b)) *
          ((1 / (d : ℂ)) * ∑ j : Fin d,
            Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) * (j.val : ℂ) / (d : ℂ))) := by
      have hreal : star ((1 / Real.sqrt d : ℝ) : ℂ) = ((1 / Real.sqrt d : ℝ) : ℂ) := by simp
      simp only [star_mul, star_sum, hreal, hconj]
      have hL1 : ∀ j : Fin d,
          (((1 / Real.sqrt d : ℝ) : ℂ) *
            ∑ m : Fin d, Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)) * α.vec m a) *
          ((∑ n : Fin d, star (α.vec n b) *
            Complex.exp (-(2 * Real.pi * Complex.I * (j.val * n.val : ℂ) / (d : ℂ)))) *
            ((1 / Real.sqrt d : ℝ) : ℂ)) =
          ∑ m : Fin d, ∑ n : Fin d,
            (α.vec m a * star (α.vec n b)) *
              ((1 / (d : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) * (j.val : ℂ) / (d : ℂ))) := by
        intro j
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun n _ => ?_
        have hce : Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)) *
            Complex.exp (-(2 * Real.pi * Complex.I * (j.val * n.val : ℂ) / (d : ℂ))) =
            Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) * (j.val : ℂ) / (d : ℂ)) := by
          rw [← Complex.exp_add]; congr 1; ring
        calc (((1 / Real.sqrt d : ℝ) : ℂ) * (Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)) * α.vec m a)) *
              (star (α.vec n b) * Complex.exp (-(2 * Real.pi * Complex.I * (j.val * n.val : ℂ) / (d : ℂ))) * ((1 / Real.sqrt d : ℝ) : ℂ))
            = (α.vec m a * star (α.vec n b)) *
              ((((1 / Real.sqrt d : ℝ) : ℂ) * ((1 / Real.sqrt d : ℝ) : ℂ)) *
               (Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)) *
                Complex.exp (-(2 * Real.pi * Complex.I * (j.val * n.val : ℂ) / (d : ℂ))))) := by ring
          _ = α.vec m a * star (α.vec n b) *
              (1 / (d : ℂ) * Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) * (j.val : ℂ) / (d : ℂ))) := by
            rw [hsq, hce]
      have hR1 : ∀ m n : Fin d,
          (α.vec m a * star (α.vec n b)) *
            ((1 / (d : ℂ)) * ∑ j : Fin d,
              Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) * (j.val : ℂ) / (d : ℂ))) =
          ∑ j : Fin d,
            (α.vec m a * star (α.vec n b)) *
              ((1 / (d : ℂ)) *
                Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) * (j.val : ℂ) / (d : ℂ))) := by
        intro m n; rw [Finset.mul_sum, Finset.mul_sum]
      simp_rw [hL1, hR1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun m _ => Finset.sum_comm
    rw [hexp]
    have horth : ∀ m n : Fin d,
        (1 / (d : ℂ)) * ∑ j : Fin d,
          Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) * (j.val : ℂ) / (d : ℂ)) =
        if m = n then 1 else 0 := by
      intro m n
      split_ifs with hmn
      · subst hmn; simp [hd0]
      · set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) / (d : ℂ))
        have hω_pow : ∀ j : Fin d,
            Complex.exp (2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) * (j.val : ℂ) / (d : ℂ)) =
            ω ^ j.val := by
          intro j; rw [← Complex.exp_nat_mul]; congr 1; ring
        have hω_d : ω ^ d = 1 := by
          rw [← Complex.exp_nat_mul]
          have harg : (d : ℂ) * (2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) / (d : ℂ)) =
              (((m.val : ℤ) - (n.val : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
            field_simp [hd0]; push_cast; ring
          rw [harg]
          exact Complex.exp_int_mul_two_pi_mul_I ((m.val : ℤ) - (n.val : ℤ))
        have hω_ne : ω ≠ 1 := by
          intro h1
          rw [Complex.exp_eq_one_iff] at h1
          rcases h1 with ⟨k, hk⟩
          have hpi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
            simp [Real.pi_ne_zero, Complex.I_ne_zero]
          have hrat : ((m.val : ℤ) - (n.val : ℤ) : ℂ) = (k : ℂ) * (d : ℂ) := by
            have h2 : (2 * Real.pi * Complex.I) * ((m.val : ℂ) - (n.val : ℂ)) =
                (2 * Real.pi * Complex.I) * ((k : ℂ) * (d : ℂ)) := by
              have hmuld := congrArg (· * (d : ℂ)) hk
              have hsimp : 2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) / (d : ℂ) * (d : ℂ) =
                  2 * Real.pi * Complex.I * ((m.val : ℂ) - (n.val : ℂ)) := div_mul_cancel₀ _ hd0
              rw [hsimp] at hmuld
              linear_combination hmuld
            have h3 := mul_left_cancel₀ hpi h2
            push_cast; exact h3
          have hint : (m.val : ℤ) - (n.val : ℤ) = k * (d : ℤ) := by exact_mod_cast hrat
          have hlt1 : -(d : ℤ) < (m.val : ℤ) - (n.val : ℤ) := by omega
          have hlt2 : (m.val : ℤ) - (n.val : ℤ) < (d : ℤ) := by omega
          have hk0 : k = 0 := by nlinarith
          subst hk0
          exact hmn (Fin.ext (by omega))
        have hgeom : ∑ j : Fin d, ω ^ j.val = 0 := by
          rw [Fin.sum_univ_eq_sum_range (fun j => ω ^ j) d]
          have hgs := geom_sum_mul ω d
          rw [hω_d, sub_self] at hgs
          exact (mul_eq_zero.mp hgs).resolve_right (sub_ne_zero.mpr hω_ne)
        simp_rw [hω_pow]; rw [hgeom, mul_zero]
    simp_rw [horth]
    trans ∑ m : Fin d, α.vec m a * star (α.vec m b)
    · refine Finset.sum_congr rfl fun m _ => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq Finset.univ m]; simp
    · exact α.complete a b

/-- Section III (p. 3 right col & p. 4 left col): For EVERY `d × D` pure state (`1 ≤ d ≤ D`):
- `D_G(|Ψ⟩) = min_u Q = 2 ∑_{j<k} s_j s_k = 1 - ∑_m s_m²` (attained at `u = α`);
- `max_u Q = 1 - 1/d` (specifically `1/2` for `2 × D` and `2/3` for `3 × D`), independent of
  the Schmidt coefficients `{s_m}` and attained at the discrete Fourier basis `fourierBasis`. -/
theorem schmidtPure_gqd_and_maxQ {d D : ℕ} (hd0 : 0 < d) (hd : d ≤ D) (s : Fin d → ℝ)
    (hs_nonneg : ∀ m, 0 ≤ s m) (hs_sum : ∑ m : Fin d, s m = 1)
    (α : LocalONB (Fin d)) (β : LocalONB (Fin D)) :
    let ρ := schmidtPureState hd s hs_nonneg hs_sum α β
    (∀ u : LocalONB (Fin d),
      1 - ∑ m : Fin d, s m ^ 2 ≤ quantumUncertaintyQ ρ u ∧
      quantumUncertaintyQ ρ u ≤ 1 - 1 / (d : ℝ)) ∧
    quantumUncertaintyQ ρ α = 1 - ∑ m : Fin d, s m ^ 2 ∧
    quantumUncertaintyQ ρ (fourierBasis hd0 α) = 1 - 1 / (d : ℝ) ∧
    geometricDiscord ρ = 1 - ∑ m : Fin d, s m ^ 2 ∧
    geometricDiscord ρ = 2 * ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (fun k => j < k), s j * s k := by
  set ρ := schmidtPureState hd s hs_nonneg hs_sum α β
  have hprob_self : ∀ j : Fin d, pureProb s α α j = s j := by
    intro j
    unfold pureProb
    trans ∑ m : Fin d, if m = j then s j else 0
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [α.orthonormal m j]
      split_ifs with h
      · subst h; simp
      · simp
    · simp
  have hprob_fourier : ∀ j : Fin d, pureProb s α (fourierBasis hd0 α) j = 1 / (d : ℝ) := by
    intro j
    have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd0
    unfold pureProb
    have hov : ∀ m : Fin d,
        ‖∑ a : Fin d, star (α.vec m a) * (fourierBasis hd0 α).vec j a‖ ^ 2 = 1 / (d : ℝ) := by
      intro m
      have hinner : (∑ a : Fin d, star (α.vec m a) * (fourierBasis hd0 α).vec j a) =
          ((1 / Real.sqrt d : ℝ) : ℂ) *
            Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)) := by
        simp only [fourierBasis]
        calc ∑ a : Fin d, star (α.vec m a) *
              (((1 / Real.sqrt d : ℝ) : ℂ) *
                ∑ n : Fin d, Complex.exp (2 * Real.pi * Complex.I * (j.val * n.val : ℂ) / (d : ℂ)) * α.vec n a)
            = ((1 / Real.sqrt d : ℝ) : ℂ) * ∑ n : Fin d,
                Complex.exp (2 * Real.pi * Complex.I * (j.val * n.val : ℂ) / (d : ℂ)) *
                (∑ a : Fin d, star (α.vec m a) * α.vec n a) := by
              rw [Finset.mul_sum]
              simp_rw [Finset.mul_sum]
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun a _ => by ring
          _ = ((1 / Real.sqrt d : ℝ) : ℂ) *
                Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)) := by
              congr 1
              trans ∑ n : Fin d, if m = n then
                  Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)) else 0
              · refine Finset.sum_congr rfl fun n _ => ?_
                rw [α.orthonormal m n]
                split_ifs with h
                · subst h; simp
                · simp
              · simp
      rw [hinner, norm_mul, Complex.norm_real]
      have hce : ‖Complex.exp (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have hre : (2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ)).re = 0 := by
          have : 2 * Real.pi * Complex.I * (j.val * m.val : ℂ) / (d : ℂ) =
              (((2 * Real.pi * j.val * m.val / d : ℝ) : ℂ)) * Complex.I := by
            push_cast; ring
          rw [this, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
          ring
        rw [hre, Real.exp_zero]
      rw [hce, mul_one, Real.norm_eq_abs, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt d),
        div_pow, one_pow, Real.sq_sqrt hdR.le]
    simp_rw [hov]
    rw [← Finset.sum_mul, hs_sum, one_mul]
  have hQ_self : quantumUncertaintyQ ρ α = 1 - ∑ m : Fin d, s m ^ 2 := by
    rw [schmidtPure_Q_formula, Finset.sum_congr rfl fun j _ => by rw [hprob_self j]]
  have hQ_four : quantumUncertaintyQ ρ (fourierBasis hd0 α) = 1 - 1 / (d : ℝ) := by
    rw [schmidtPure_Q_formula]
    simp_rw [hprob_fourier]
    have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hdR]
  have hbounds : ∀ u : LocalONB (Fin d),
      1 - ∑ m : Fin d, s m ^ 2 ≤ quantumUncertaintyQ ρ u ∧
      quantumUncertaintyQ ρ u ≤ 1 - 1 / (d : ℝ) := by
    intro u
    rw [schmidtPure_Q_formula]
    have hds := overlap_doublyStochastic α u
    -- Upper bound on ∑ p_j² ≤ ∑ s_m² via convexity of x² (Cauchy-Schwarz per row)
    have hle_sq : ∑ j : Fin d, (pureProb s α u j) ^ 2 ≤ ∑ m : Fin d, s m ^ 2 := by
      have hstep : ∀ j : Fin d, (pureProb s α u j) ^ 2 ≤
          ∑ m : Fin d, ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2 * s m ^ 2 := by
        intro j
        set w : Fin d → ℝ := fun m => ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2
        have hw0 : ∀ m, 0 ≤ w m := fun m => hds.1 m j
        have hw1 : ∑ m : Fin d, w m = 1 := hds.2.2 j
        have hvar : 0 ≤ ∑ m : Fin d, w m * (s m - pureProb s α u j) ^ 2 :=
          Finset.sum_nonneg fun m _ => mul_nonneg (hw0 m) (sq_nonneg _)
        have hexp : ∑ m : Fin d, w m * (s m - pureProb s α u j) ^ 2 =
            (∑ m : Fin d, w m * s m ^ 2) - (pureProb s α u j) ^ 2 := by
          have : ∀ m : Fin d, w m * (s m - pureProb s α u j) ^ 2 =
              w m * s m ^ 2 - 2 * pureProb s α u j * (s m * w m) +
              (pureProb s α u j) ^ 2 * w m := fun m => by ring
          simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
          have hp : ∑ m : Fin d, s m * w m = pureProb s α u j := rfl
          rw [hp, hw1]; ring
        linarith
      calc ∑ j : Fin d, (pureProb s α u j) ^ 2
          ≤ ∑ j : Fin d, ∑ m : Fin d,
              ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2 * s m ^ 2 :=
            Finset.sum_le_sum fun j _ => hstep j
        _ = ∑ m : Fin d, (∑ j : Fin d, ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2) * s m ^ 2 := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun m _ => by rw [Finset.sum_mul]
        _ = ∑ m : Fin d, s m ^ 2 := by
            refine Finset.sum_congr rfl fun m _ => by rw [hds.2.1 m, one_mul]
    -- Lower bound on ∑ p_j² ≥ 1/d via ∑ (p_j - 1/d)² ≥ 0
    have hge_sq : 1 / (d : ℝ) ≤ ∑ j : Fin d, (pureProb s α u j) ^ 2 := by
      have hdR : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd0.ne'
      have h0 : 0 ≤ ∑ j : Fin d, (pureProb s α u j - 1 / (d : ℝ)) ^ 2 :=
        Finset.sum_nonneg fun _ _ => sq_nonneg _
      have hexp : ∑ j : Fin d, (pureProb s α u j - 1 / (d : ℝ)) ^ 2 =
          (∑ j : Fin d, (pureProb s α u j) ^ 2) - 1 / (d : ℝ) := by
        have : ∀ j : Fin d, (pureProb s α u j - 1 / (d : ℝ)) ^ 2 =
            (pureProb s α u j) ^ 2 - (2 / (d : ℝ)) * pureProb s α u j + (1 / (d : ℝ)) ^ 2 :=
          fun j => by ring
        simp_rw [this, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [pureProb_sum hs_sum α u]
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        field_simp [hdR]; ring
      linarith
    exact ⟨by linarith, by linarith⟩
  have hgd : geometricDiscord ρ = 1 - ∑ m : Fin d, s m ^ 2 := by
    unfold geometricDiscord
    apply le_antisymm
    · rw [← hQ_self]
      apply csInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact quantumUncertaintyQ_nonneg ρ u⟩
      exact ⟨α, rfl⟩
    · apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨u, rfl⟩
      exact (hbounds u).1
  have hpairs : 1 - ∑ m : Fin d, s m ^ 2 =
      2 * ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (fun k => j < k), s j * s k := by
    have h := quantumUncertaintyQ_eq_sum_pairs ρ α
    rw [hQ_self] at h
    rw [h]
    congr 1
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [schmidtPure_trace_opVjk, hprob_self j, hprob_self k]
  exact ⟨hbounds, hQ_self, hQ_four, hgd, hgd.trans hpairs⟩

/-- Eq. (12): Exact pure-state uncertainty `U` formula:
`U(ρ, u, λ) = ∑_{j<k} (λ_j - λ_k)² p_j p_k = ∑_j λ_j² p_j - (∑_j λ_j p_j)²`. -/
theorem schmidtPure_U_formula {d D : ℕ} (hd : d ≤ D) (s : Fin d → ℝ)
    (hs_nonneg : ∀ m, 0 ≤ s m) (hs_sum : ∑ m : Fin d, s m = 1)
    (α u : LocalONB (Fin d)) (β : LocalONB (Fin D)) (lam : Fin d → ℝ) :
    quantumUncertaintyU (schmidtPureState hd s hs_nonneg hs_sum α β) u lam =
      ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (fun k => j < k),
        (lam j - lam k) ^ 2 * pureProb s α u j * pureProb s α u k ∧
    quantumUncertaintyU (schmidtPureState hd s hs_nonneg hs_sum α β) u lam =
      (∑ j : Fin d, lam j ^ 2 * pureProb s α u j) - (∑ j : Fin d, lam j * pureProb s α u j) ^ 2 := by
  have h1 : quantumUncertaintyU (schmidtPureState hd s hs_nonneg hs_sum α β) u lam =
      ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (fun k => j < k),
        (lam j - lam k) ^ 2 * pureProb s α u j * pureProb s α u k := by
    rw [quantumUncertaintyU_eq_sum_pairs]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [schmidtPure_trace_opVjk]; ring
  have h2 : quantumUncertaintyU (schmidtPureState hd s hs_nonneg hs_sum α β) u lam =
      (∑ j : Fin d, lam j ^ 2 * pureProb s α u j) - (∑ j : Fin d, lam j * pureProb s α u j) ^ 2 := by
    rw [quantumUncertaintyU_eq_half_double_sum]
    simp_rw [schmidtPure_trace_opVjk]
    have hsum : ∑ j : Fin d, pureProb s α u j = 1 := pureProb_sum hs_sum α u
    have hexp :
        ∑ j : Fin d, ∑ k : Fin d, (lam j - lam k) ^ 2 * (pureProb s α u j * pureProb s α u k) =
        2 * ((∑ j : Fin d, lam j ^ 2 * pureProb s α u j) * (∑ k : Fin d, pureProb s α u k)) -
        2 * (∑ j : Fin d, lam j * pureProb s α u j) ^ 2 := by
      have hterm : ∀ j k : Fin d,
          (lam j - lam k) ^ 2 * (pureProb s α u j * pureProb s α u k) =
          (lam j ^ 2 * pureProb s α u j) * pureProb s α u k +
          pureProb s α u j * (lam k ^ 2 * pureProb s α u k) -
          2 * ((lam j * pureProb s α u j) * (lam k * pureProb s α u k)) := fun j k => by ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul]
      rw [sq]
      ring
    rw [hexp, hsum, mul_one]
    ring
  exact ⟨h1, h2⟩

/-- Elementary Abel-summation rearrangement inequality for any doubly stochastic matrix `M`:
if `a` is antitone (`a_0 ≥ a_1 ≥ ...`) and `b` is monotone (`b_0 ≤ b_1 ≤ ...`), then
`∑_{i, j} a_i b_j M_{ij} ≥ ∑_k a_k b_k`. -/
private lemma doublyStochastic_rearrangement_ge {d : ℕ} (a b : Fin d → ℝ)
    (ha : Antitone a) (hb : Monotone b)
    (M : Fin d → Fin d → ℝ)
    (hM0 : ∀ i j, 0 ≤ M i j)
    (hrow : ∀ i, ∑ j : Fin d, M i j = 1)
    (hcol : ∀ j, ∑ i : Fin d, M i j = 1) :
    ∑ k : Fin d, a k * b k ≤ ∑ i : Fin d, ∑ j : Fin d, a i * b j * M i j := by
  cases d with
  | zero => simp
  | succ n =>
    -- Prefix bound for every cutoff r ∈ Fin (n + 1): ∑_{i ≤ r} ∑_j b_j M_{ij} ≥ ∑_{k ≤ r} b_k
    have hprefix : ∀ r : Fin (n + 1),
        ∑ k ∈ Finset.univ.filter (fun k : Fin (n + 1) => k ≤ r), b k ≤
        ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ r), ∑ j : Fin (n + 1), b j * M i j := by
      intro r
      set S := Finset.univ.filter (fun i : Fin (n + 1) => i ≤ r)
      set T := Finset.univ.filter (fun i : Fin (n + 1) => r < i)
      set w : Fin (n + 1) → ℝ := fun j => ∑ i ∈ S, M i j
      have hw0 : ∀ j, 0 ≤ w j := fun j => Finset.sum_nonneg fun i _ => hM0 i j
      have hw1 : ∀ j, w j ≤ 1 := fun j => by
        calc w j = ∑ i ∈ S, M i j := rfl
          _ ≤ ∑ i : Fin (n + 1), M i j :=
            Finset.sum_le_univ_sum_of_nonneg (fun i => hM0 i j)
          _ = 1 := hcol j
      have hwsum : ∑ j : Fin (n + 1), w j = (S.card : ℝ) := by
        simp only [w]
        rw [Finset.sum_comm]
        trans ∑ _i ∈ S, (1 : ℝ)
        · exact Finset.sum_congr rfl fun i _ => hrow i
        · simp
      have hsplit : ∀ f : Fin (n + 1) → ℝ,
          ∑ j : Fin (n + 1), f j = (∑ j ∈ S, f j) + (∑ j ∈ T, f j) := by
        intro f
        rw [← Finset.sum_union]
        · refine Finset.sum_congr ?_ fun _ _ => rfl
          ext j; simp only [S, T, Finset.mem_univ, Finset.mem_union, Finset.mem_filter, true_and]
          exact (le_or_gt j r).symm |> fun h => iff_of_true trivial (le_or_gt j r)
        · rw [Finset.disjoint_filter]
          intro j _ h1 h2; exact not_lt_of_ge h1 h2
      have hbal : ∑ j ∈ T, w j = ∑ j ∈ S, (1 - w j) := by
        have h1 : ∑ j : Fin (n + 1), w j = (∑ j ∈ S, w j) + ∑ j ∈ T, w j := hsplit w
        have h2 : ∑ j ∈ S, (1 - w j) = (S.card : ℝ) - ∑ j ∈ S, w j := by
          rw [Finset.sum_sub_distrib]; simp
        linarith
      have hdiff :
          (∑ i ∈ S, ∑ j : Fin (n + 1), b j * M i j) - ∑ k ∈ S, b k =
          (∑ j ∈ T, b j * w j) - ∑ j ∈ S, b j * (1 - w j) := by
        have hL : (∑ i ∈ S, ∑ j : Fin (n + 1), b j * M i j) = ∑ j : Fin (n + 1), b j * w j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum]
        rw [hL, hsplit (fun j => b j * w j)]
        have hsub : (∑ j ∈ S, b j * w j) - ∑ j ∈ S, b j = -∑ j ∈ S, b j * (1 - w j) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        linarith
      have hT : ∑ j ∈ T, b r * w j ≤ ∑ j ∈ T, b j * w j :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (hb (le_of_lt (Finset.mem_filter.mp hj).2)) (hw0 j)
      have hS : ∑ j ∈ S, b j * (1 - w j) ≤ ∑ j ∈ S, b r * (1 - w j) :=
        Finset.sum_le_sum fun j hj =>
          mul_le_mul_of_nonneg_right (hb (Finset.mem_filter.mp hj).2) (sub_nonneg.mpr (hw1 j))
      rw [← Finset.mul_sum] at hT hS
      rw [hbal] at hT
      linarith
    -- Telescope a_i = a_last + ∑_{r < n, i ≤ r} (a_r - a_{r+1})
    set last : Fin (n + 1) := Fin.last n
    have htelescope : ∀ i : Fin (n + 1),
        a i = a last + ∑ r ∈ Finset.univ.filter (fun r : Fin n => i ≤ r.castSucc),
          (a r.castSucc - a r.succ) := by
      intro i
      -- induction backward from n down to i.val
      have hgen : ∀ k : ℕ, (hk : k ≤ n) →
          a ⟨n - k, by omega⟩ = a last +
            ∑ r ∈ Finset.univ.filter (fun r : Fin n => (⟨n - k, by omega⟩ : Fin (n + 1)) ≤ r.castSucc),
              (a r.castSucc - a r.succ) := by
        intro k
        induction k with
        | zero =>
          intro _
          have hf : Finset.univ.filter (fun r : Fin n => (⟨n - 0, by omega⟩ : Fin (n + 1)) ≤ r.castSucc) = ∅ := by
            ext r; simp [Fin.le_def]
          rw [hf, Finset.sum_empty, add_zero]
          rfl
        | succ k ih =>
          intro hk
          have hk' : k ≤ n := Nat.le_of_succ_le hk
          set r0 : Fin n := ⟨n - (k + 1), by omega⟩
          have hf_eq :
              Finset.univ.filter (fun r : Fin n => (⟨n - (k + 1), by omega⟩ : Fin (n + 1)) ≤ r.castSucc) =
              insert r0 (Finset.univ.filter (fun r : Fin n => (⟨n - k, by omega⟩ : Fin (n + 1)) ≤ r.castSucc)) := by
            ext r
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
              Fin.le_def, Fin.ext_iff, Fin.val_castSucc, r0]
            omega
          have hnotmem : r0 ∉ Finset.univ.filter (fun r : Fin n => (⟨n - k, by omega⟩ : Fin (n + 1)) ≤ r.castSucc) := by
            simp [Fin.le_def, r0]; omega
          rw [hf_eq, Finset.sum_insert hnotmem]
          have hsucc : r0.succ = ⟨n - k, by omega⟩ := by ext; simp [r0]; omega
          have hcast : r0.castSucc = ⟨n - (k + 1), by omega⟩ := rfl
          rw [hsucc, hcast, ih hk']
          ring
      have hi := hgen (n - i.val) (Nat.sub_le n i.val)
      have hfin : (⟨n - (n - i.val), by omega⟩ : Fin (n + 1)) = i := by
        ext; simp; omega
      simpa [hfin] using hi
    -- Apply telescoping to both LHS and RHS
    have hLHS : ∑ i : Fin (n + 1), a i * b i =
        a last * ∑ i : Fin (n + 1), b i +
        ∑ r : Fin n, (a r.castSucc - a r.succ) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ r.castSucc), b i := by
      trans ∑ i : Fin (n + 1), (a last * b i +
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => i ≤ r.castSucc),
            (a r.castSucc - a r.succ) * b i)
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [htelescope i, add_mul, Finset.sum_mul]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        congr 1
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    have hRHS : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), a i * b j * M i j =
        a last * ∑ i : Fin (n + 1), b i +
        ∑ r : Fin n, (a r.castSucc - a r.succ) *
          ∑ i ∈ Finset.univ.filter (fun i : Fin (n + 1) => i ≤ r.castSucc),
            ∑ j : Fin (n + 1), b j * M i j := by
      have hfac : ∀ i : Fin (n + 1),
          ∑ j : Fin (n + 1), a i * b j * M i j = a i * ∑ j : Fin (n + 1), b j * M i j := by
        intro i; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      simp_rw [hfac]
      trans ∑ i : Fin (n + 1), (a last * (∑ j : Fin (n + 1), b j * M i j) +
          ∑ r ∈ Finset.univ.filter (fun r : Fin n => i ≤ r.castSucc),
            (a r.castSucc - a r.succ) * (∑ j : Fin (n + 1), b j * M i j))
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [htelescope i, add_mul, Finset.sum_mul]
      · rw [Finset.sum_add_distrib, ← Finset.mul_sum]
        have htot : ∑ i : Fin (n + 1), ∑ j : Fin (n + 1), b j * M i j = ∑ j : Fin (n + 1), b j := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => by rw [← Finset.mul_sum, hcol j, mul_one]
        rw [htot]
        congr 1
        simp_rw [Finset.sum_filter]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
    rw [hLHS, hRHS]
    exact add_le_add le_rfl (Finset.sum_le_sum fun r _ =>
      mul_le_mul_of_nonneg_left (hprefix r.castSucc) (sub_nonneg.mpr (ha (Fin.castSucc_le_succ r))))

/-- **Rigorous `d × D` proof of Eq. (13) (generalizing the paper's numerically observed `3 × D` statement)**:
For EVERY `d × D` pure Schmidt state `|Ψ⟩ = ∑ √s_m |α_m⟩|β_m⟩` (`1 ≤ d ≤ D`) and EVERY real
spectrum `λ : Fin d → ℝ`, the local quantum uncertainty `LQU(|Ψ⟩, λ)` is attained at a
permutation `σ ∈ S_d` of the Schmidt basis (`|u_j⟩ = |α_{σ(j)}⟩`), giving:
`LQU(|Ψ⟩, λ) = min_{σ ∈ S_d} ∑_{j<k} (λ_j - λ_k)² s_{σ(j)} s_{σ(k)}`. -/
theorem schmidtPure_lqu_eq_min_perm {d D : ℕ} (hd : d ≤ D) (s : Fin d → ℝ)
    (hs_nonneg : ∀ m, 0 ≤ s m) (hs_sum : ∑ m : Fin d, s m = 1)
    (α : LocalONB (Fin d)) (β : LocalONB (Fin D)) (lam : Fin d → ℝ) :
    let ρ := schmidtPureState hd s hs_nonneg hs_sum α β
    (∀ σ : Equiv.Perm (Fin d),
      quantumUncertaintyU ρ (α.permute σ) lam =
        ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (fun k => j < k),
          (lam j - lam k) ^ 2 * s (σ j) * s (σ k)) ∧
    (∃ σ : Equiv.Perm (Fin d), ∀ u : LocalONB (Fin d),
      quantumUncertaintyU ρ (α.permute σ) lam ≤ quantumUncertaintyU ρ u lam) ∧
    localQuantumUncertainty ρ lam =
      Finset.univ.inf' Finset.univ_nonempty (fun σ : Equiv.Perm (Fin d) =>
        ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (fun k => j < k),
          (lam j - lam k) ^ 2 * s (σ j) * s (σ k)) := by
  set ρ := schmidtPureState hd s hs_nonneg hs_sum α β
  have hperm_prob : ∀ (σ : Equiv.Perm (Fin d)) (j : Fin d),
      pureProb s α (α.permute σ) j = s (σ j) := by
    intro σ j
    unfold pureProb LocalONB.permute
    trans ∑ m : Fin d, if m = σ j then s (σ j) else 0
    · refine Finset.sum_congr rfl fun m _ => ?_
      rw [α.orthonormal m (σ j)]
      split_ifs with h
      · subst h; simp
      · simp
    · simp
  have hperm_U : ∀ σ : Equiv.Perm (Fin d),
      quantumUncertaintyU ρ (α.permute σ) lam =
        ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (fun k => j < k),
          (lam j - lam k) ^ 2 * s (σ j) * s (σ k) := by
    intro σ
    rw [(schmidtPure_U_formula hd s hs_nonneg hs_sum α (α.permute σ) β lam).1]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    rw [hperm_prob σ j, hperm_prob σ k]
  -- Core lower bound: for any basis u, ∃ σ ∈ S_d with U(α.permute σ) ≤ U(u)
  have hlb_each : ∀ u : LocalONB (Fin d), ∃ σ : Equiv.Perm (Fin d),
      quantumUncertaintyU ρ (α.permute σ) lam ≤ quantumUncertaintyU ρ u lam := by
    intro u
    set p : Fin d → ℝ := pureProb s α u
    set μ : ℝ := ∑ j : Fin d, lam j * p j
    set M : Fin d → Fin d → ℝ := fun m j => ‖∑ a : Fin d, star (α.vec m a) * u.vec j a‖ ^ 2
    have hds := overlap_doublyStochastic α u
    have hps : ∑ j : Fin d, p j = 1 := pureProb_sum hs_sum α u
    -- U(u) = ∑_j (λ_j - μ)² p_j = ∑_{m,j} s_m (λ_j - μ)² M_{mj}
    have hU_var : quantumUncertaintyU ρ u lam =
        ∑ m : Fin d, ∑ j : Fin d, s m * (lam j - μ) ^ 2 * M m j := by
      rw [(schmidtPure_U_formula hd s hs_nonneg hs_sum α u β lam).2]
      have h1 : (∑ j : Fin d, lam j ^ 2 * p j) - μ ^ 2 = ∑ j : Fin d, (lam j - μ) ^ 2 * p j := by
        have hterm : ∀ j : Fin d, (lam j - μ) ^ 2 * p j =
            lam j ^ 2 * p j - 2 * μ * (lam j * p j) + μ ^ 2 * p j := fun j => by ring
        simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
        rw [hps]; ring
      rw [h1]
      trans ∑ j : Fin d, ∑ m : Fin d, s m * (lam j - μ) ^ 2 * M m j
      · refine Finset.sum_congr rfl fun j _ => ?_
        simp only [p, pureProb, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m _ => by simp only [M]; ring
      · exact Finset.sum_comm
    -- Sort s descending via π_a and (lam · - μ)² ascending via π_b
    let π_a : Equiv.Perm (Fin d) := Tuple.sort (OrderDual.toDual ∘ s)
    let π_b : Equiv.Perm (Fin d) := Tuple.sort (fun j => (lam j - μ) ^ 2)
    have ha : Antitone (s ∘ π_a) := fun i j hij => Tuple.monotone_sort (OrderDual.toDual ∘ s) hij
    have hb : Monotone ((fun j => (lam j - μ) ^ 2) ∘ π_b) :=
      Tuple.monotone_sort (fun j => (lam j - μ) ^ 2)
    let M' : Fin d → Fin d → ℝ := fun i j => M (π_a i) (π_b j)
    have hM'0 : ∀ i j, 0 ≤ M' i j := fun i j => hds.1 (π_a i) (π_b j)
    have hM'row : ∀ i, ∑ j : Fin d, M' i j = 1 := fun i => by
      simpa [M'] using (Equiv.sum_comp π_b (fun j => M (π_a i) j)).trans (hds.2.1 (π_a i))
    have hM'col : ∀ j, ∑ i : Fin d, M' i j = 1 := fun j => by
      simpa [M'] using (Equiv.sum_comp π_a (fun i => M i (π_b j))).trans (hds.2.2 (π_b j))
    have hrearr := doublyStochastic_rearrangement_ge (s ∘ π_a) ((fun j => (lam j - μ) ^ 2) ∘ π_b)
      ha hb M' hM'0 hM'row hM'col
    have hsum_eq :
        ∑ i : Fin d, ∑ j : Fin d, (s ∘ π_a) i * ((fun j => (lam j - μ) ^ 2) ∘ π_b) j * M' i j =
        ∑ m : Fin d, ∑ j : Fin d, s m * (lam j - μ) ^ 2 * M m j := by
      have h1 : ∀ i : Fin d,
          ∑ j : Fin d, s (π_a i) * (lam (π_b j) - μ) ^ 2 * M (π_a i) (π_b j) =
          ∑ j : Fin d, s (π_a i) * (lam j - μ) ^ 2 * M (π_a i) j :=
        fun i => Equiv.sum_comp π_b (fun j => s (π_a i) * (lam j - μ) ^ 2 * M (π_a i) j)
      simp_rw [Function.comp_apply, M', h1]
      exact Equiv.sum_comp π_a (fun m => ∑ j : Fin d, s m * (lam j - μ) ^ 2 * M m j)
    let σ : Equiv.Perm (Fin d) := π_b.symm.trans π_a
    have hperm_var :
        ∑ k : Fin d, (s ∘ π_a) k * ((fun j => (lam j - μ) ^ 2) ∘ π_b) k =
        ∑ j : Fin d, (lam j - μ) ^ 2 * s (σ j) := by
      simp only [Function.comp_apply]
      have h := Equiv.sum_comp π_b.symm (fun k => s (π_a k) * (lam (π_b k) - μ) ^ 2)
      rw [← h]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [σ, Equiv.trans_apply, Equiv.apply_symm_apply]
      ring
    -- Variance inequality: ∑ (λ_j - μ)² q_j = Var_q(λ) + (μ_q - μ)² ≥ Var_q(λ) = U(α.permute σ)
    have hq_sum : ∑ j : Fin d, s (σ j) = 1 :=
      (Equiv.sum_comp σ s).trans hs_sum
    set μ_q : ℝ := ∑ j : Fin d, lam j * s (σ j)
    have hvar_shift :
        ∑ j : Fin d, (lam j - μ) ^ 2 * s (σ j) =
        quantumUncertaintyU ρ (α.permute σ) lam + (μ_q - μ) ^ 2 := by
      rw [(schmidtPure_U_formula hd s hs_nonneg hs_sum α (α.permute σ) β lam).2]
      simp_rw [hperm_prob σ]
      have hterm : ∀ j : Fin d, (lam j - μ) ^ 2 * s (σ j) =
          lam j ^ 2 * s (σ j) - 2 * μ * (lam j * s (σ j)) + μ ^ 2 * s (σ j) := fun j => by ring
      simp_rw [hterm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
      rw [hq_sum]
      change (∑ j : Fin d, lam j ^ 2 * s (σ j)) - 2 * μ * μ_q + μ ^ 2 * 1 =
        (∑ j : Fin d, lam j ^ 2 * s (σ j)) - μ_q ^ 2 + (μ_q - μ) ^ 2
      ring
    refine ⟨σ, ?_⟩
    rw [hU_var, ← hsum_eq]
    have hsq0 : 0 ≤ (μ_q - μ) ^ 2 := sq_nonneg _
    linarith [hrearr, hperm_var, hvar_shift]
  -- Pick the minimizing permutation σ₀ ∈ S_d
  set f : Equiv.Perm (Fin d) → ℝ := fun σ =>
    ∑ j : Fin d, ∑ k ∈ Finset.univ.filter (fun k => j < k),
      (lam j - lam k) ^ 2 * s (σ j) * s (σ k)
  obtain ⟨σ₀, _, hσ₀⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
  have hmin : ∀ u : LocalONB (Fin d),
      quantumUncertaintyU ρ (α.permute σ₀) lam ≤ quantumUncertaintyU ρ u lam := by
    intro u
    obtain ⟨σ, hσ⟩ := hlb_each u
    calc quantumUncertaintyU ρ (α.permute σ₀) lam
        = f σ₀ := hperm_U σ₀
      _ ≤ f σ := hσ₀ σ (Finset.mem_univ σ)
      _ = quantumUncertaintyU ρ (α.permute σ) lam := (hperm_U σ).symm
      _ ≤ quantumUncertaintyU ρ u lam := hσ
  have hinf_eq : Finset.univ.inf' Finset.univ_nonempty f = f σ₀ := by
    apply le_antisymm
    · exact Finset.inf'_le f (Finset.mem_univ σ₀)
    · rw [Finset.le_inf'_iff]
      intro σ hσ; exact hσ₀ σ hσ
  have hlqu : localQuantumUncertainty ρ lam = Finset.univ.inf' Finset.univ_nonempty f := by
    unfold localQuantumUncertainty
    rw [hinf_eq]
    have hσ0_eq : f σ₀ = quantumUncertaintyU ρ (α.permute σ₀) lam := (hperm_U σ₀).symm
    rw [hσ0_eq]
    apply le_antisymm
    · apply csInf_le ⟨0, by rintro _ ⟨u, rfl⟩; exact quantumUncertaintyU_nonneg ρ u lam⟩
      exact ⟨α.permute σ₀, rfl⟩
    · apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨u, rfl⟩
      exact hmin u
  exact ⟨hperm_U, ⟨σ₀, hmin⟩, hlqu⟩

/-- **Section III Main Non-Equivalence Theorem (`3 × D`)**:
For EVERY `D ≥ 3` and EVERY non-degenerate real spectrum `(λ₀, λ₁, λ₂)` (pairwise distinct),
there is NO proportionality constant `c ∈ ℝ` such that `LQU(ρ, λ) = c · D_G(ρ)` for all
`3 × D` pure states `ρ`. In fact, comparing `s = (1/2, 1/2, 0)` against `s = (1/3, 1/3, 1/3)`
gives `LQU(|Ψ₂⟩)/D_G(|Ψ₂⟩) ≥ 2 · LQU(|Ψ₁⟩)/D_G(|Ψ₁⟩) > LQU(|Ψ₁⟩)/D_G(|Ψ₁⟩)`. -/
theorem threeByD_lqu_not_proportional_gqd {D : ℕ} (hD : 3 ≤ D) (lam : Fin 3 → ℝ)
    (hdist : Function.Injective lam) :
    ¬ ∃ c : ℝ, ∀ ρ : MState (Fin 3 × Fin D),
      localQuantumUncertainty ρ lam = c * geometricDiscord ρ := by
  let α := LocalONB.std (Fin 3)
  let β := LocalONB.std (Fin D)
  let s1 : Fin 3 → ℝ := ![1 / 2, 1 / 2, 0]
  let s2 : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  have hs1_nn : ∀ m : Fin 3, 0 ≤ s1 m := by intro m; fin_cases m <;> norm_num [s1]
  have hs1_sum : ∑ m : Fin 3, s1 m = 1 := by simp [Fin.sum_univ_three, s1]; norm_num
  have hs2_nn : ∀ m : Fin 3, 0 ≤ s2 m := by intro m; fin_cases m <;> norm_num [s2]
  have hs2_sum : ∑ m : Fin 3, s2 m = 1 := by simp [Fin.sum_univ_three, s2]; norm_num
  set ρ1 := schmidtPureState hD s1 hs1_nn hs1_sum α β
  set ρ2 := schmidtPureState hD s2 hs2_nn hs2_sum α β
  -- D_G(ρ1) = 1/2, D_G(ρ2) = 2/3
  have hgd1 : geometricDiscord ρ1 = 1 / 2 := by
    rw [(schmidtPure_gqd_and_maxQ (by omega) hD s1 hs1_nn hs1_sum α β).2.2.2.1]
    simp [Fin.sum_univ_three, s1]; norm_num
  have hgd2 : geometricDiscord ρ2 = 2 / 3 := by
    rw [(schmidtPure_gqd_and_maxQ (by omega) hD s2 hs2_nn hs2_sum α β).2.2.2.1]
    simp [Fin.sum_univ_three, s2]; norm_num
  -- Explicit pair-sum evaluation on Fin 3
  have hpair3 : ∀ f : Fin 3 → Fin 3 → ℝ,
      (∑ j : Fin 3, ∑ k ∈ Finset.univ.filter (fun k => j < k), f j k) =
      f 0 1 + f 0 2 + f 1 2 := by
    intro f
    rw [Fin.sum_univ_three]
    have h0 : Finset.univ.filter (fun k : Fin 3 => (0 : Fin 3) < k) = {1, 2} := by decide
    have h1 : Finset.univ.filter (fun k : Fin 3 => (1 : Fin 3) < k) = {2} := by decide
    have h2 : Finset.univ.filter (fun k : Fin 3 => (2 : Fin 3) < k) = ∅ := by decide
    rw [h0, h1, h2]
    simp [add_assoc]
  -- LQU(ρ2) = (1/9)((λ₀-λ₁)² + (λ₀-λ₂)² + (λ₁-λ₂)²)
  have hlqu2 : localQuantumUncertainty ρ2 lam =
      ((lam 0 - lam 1) ^ 2 + (lam 0 - lam 2) ^ 2 + (lam 1 - lam 2) ^ 2) / 9 := by
    rw [(schmidtPure_lqu_eq_min_perm hD s2 hs2_nn hs2_sum α β lam).2.2]
    have hconst : ∀ σ : Equiv.Perm (Fin 3),
        (∑ j : Fin 3, ∑ k ∈ Finset.univ.filter (fun k => j < k),
          (lam j - lam k) ^ 2 * s2 (σ j) * s2 (σ k)) =
        ((lam 0 - lam 1) ^ 2 + (lam 0 - lam 2) ^ 2 + (lam 1 - lam 2) ^ 2) / 9 := by
      intro σ
      rw [hpair3]
      have hs2_val : ∀ i : Fin 3, s2 i = 1 / 3 := by intro i; fin_cases i <;> rfl
      rw [hs2_val, hs2_val, hs2_val]
      ring
    apply le_antisymm
    · calc Finset.univ.inf' Finset.univ_nonempty _
          ≤ _ := Finset.inf'_le _ (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))
        _ = _ := hconst 1
    · rw [Finset.le_inf'_iff]; intro σ _; rw [hconst σ]
  -- LQU(ρ1) ≤ (1/4) min((λ₀-λ₁)², (λ₀-λ₂)², (λ₁-λ₂)²)
  have hlqu1_le :
      localQuantumUncertainty ρ1 lam ≤ (lam 0 - lam 1) ^ 2 / 4 ∧
      localQuantumUncertainty ρ1 lam ≤ (lam 0 - lam 2) ^ 2 / 4 ∧
      localQuantumUncertainty ρ1 lam ≤ (lam 1 - lam 2) ^ 2 / 4 := by
    have hL := (schmidtPure_lqu_eq_min_perm hD s1 hs1_nn hs1_sum α β lam).2.2
    rw [hL]
    refine ⟨?_, ?_, ?_⟩
    · calc Finset.univ.inf' Finset.univ_nonempty _
          ≤ _ := Finset.inf'_le _ (Finset.mem_univ (1 : Equiv.Perm (Fin 3)))
        _ = (lam 0 - lam 1) ^ 2 / 4 := by
          rw [hpair3]; simp [s1]; ring
    · calc Finset.univ.inf' Finset.univ_nonempty _
          ≤ _ := Finset.inf'_le _ (Finset.mem_univ (Equiv.swap (1 : Fin 3) 2))
        _ = (lam 0 - lam 2) ^ 2 / 4 := by
          rw [hpair3]
          have hsw0 : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
          simp [hsw0, s1]; ring
    · calc Finset.univ.inf' Finset.univ_nonempty _
          ≤ _ := Finset.inf'_le _ (Finset.mem_univ (Equiv.swap (0 : Fin 3) 2))
        _ = (lam 1 - lam 2) ^ 2 / 4 := by
          rw [hpair3]
          have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
          simp [hsw1, s1]; ring
  -- Pairwise distinctness of `λ` gives three strictly positive squared gaps.
  have hd01 : (lam 0 - lam 1) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => by
    have := hdist h; norm_num at this))
  have hd02 : (lam 0 - lam 2) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => by
    have := hdist h; norm_num at this))
  have hd12 : (lam 1 - lam 2) ^ 2 > 0 := sq_pos_of_ne_zero (sub_ne_zero.mpr (fun h => by
    have := hdist h; norm_num at this))
  rintro ⟨c, hc⟩
  have hc1 := hc ρ1
  have hc2 := hc ρ2
  rw [hgd1] at hc1
  rw [hgd2, hlqu2] at hc2
  -- From hc1: c = 2 * LQU(ρ1), so c ≤ (1/2) * min d_ij²
  -- From hc2: c = (1/6) * (d01² + d02² + d12²)
  -- Thus (d01² + d02² + d12²) ≤ 3 * d_ij² for EVERY pair!
  -- Contradiction since the sum of two positive gaps equals the third, so max² > min²!
  have h1 : (lam 0 - lam 1) ^ 2 + (lam 0 - lam 2) ^ 2 + (lam 1 - lam 2) ^ 2 ≤
      3 * (lam 0 - lam 1) ^ 2 := by linarith [hlqu1_le.1]
  have h2 : (lam 0 - lam 1) ^ 2 + (lam 0 - lam 2) ^ 2 + (lam 1 - lam 2) ^ 2 ≤
      3 * (lam 0 - lam 2) ^ 2 := by linarith [hlqu1_le.2.1]
  have h3 : (lam 0 - lam 1) ^ 2 + (lam 0 - lam 2) ^ 2 + (lam 1 - lam 2) ^ 2 ≤
      3 * (lam 1 - lam 2) ^ 2 := by linarith [hlqu1_le.2.2]
  -- Adding h1, h2, h3 shows equality holds in all three, hence all three squared differences are equal!
  have heq01_02 : (lam 0 - lam 1) ^ 2 = (lam 0 - lam 2) ^ 2 := by linarith
  have heq01_12 : (lam 0 - lam 1) ^ 2 = (lam 1 - lam 2) ^ 2 := by linarith
  -- Three real numbers cannot have all three pairwise distances equal and nonzero
  have hsq_eq1 : lam 0 - lam 1 = lam 0 - lam 2 ∨ lam 0 - lam 1 = -(lam 0 - lam 2) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp heq01_02
  rcases hsq_eq1 with h | h
  · have : lam 1 = lam 2 := by linarith
    have := hdist this; norm_num at this
  · -- here `2 λ₀ = λ₁ + λ₂`, so `λ₁ - λ₂ = -2 (λ₀ - λ₁)`
    have hdiff : lam 1 - lam 2 = -2 * (lam 0 - lam 1) := by linarith
    rw [hdiff] at heq01_12
    nlinarith

/-- Section III (p. 4 left col, Fig. 1(d),(f)): For `3 × D` with `λ = (4, 3, 2)`,
the maximum of `U` depends on the Schmidt coefficients: it equals `1` at `s = (1, 0, 0)`
but is strictly smaller (`2/3`) at `s = (1/3, 1/3, 1/3)`. -/
theorem threeByD_maxU_depends_on_schmidt {D : ℕ} (hD : 3 ≤ D) :
    let α := LocalONB.std (Fin 3)
    let β := LocalONB.std (Fin D)
    let lam : Fin 3 → ℝ := ![4, 3, 2]
    let sProd : Fin 3 → ℝ := ![1, 0, 0]
    let sMax : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
    (∃ u : LocalONB (Fin 3),
      quantumUncertaintyU (schmidtPureState hD sProd (by intro m; fin_cases m <;> norm_num [sProd])
        (by simp [Fin.sum_univ_three, sProd]) α β) u lam = 1) ∧
    (∀ u : LocalONB (Fin 3),
      quantumUncertaintyU (schmidtPureState hD sMax (by intro m; fin_cases m <;> norm_num [sMax])
        (by simp [Fin.sum_univ_three, sMax]; norm_num) α β) u lam = 2 / 3) := by
  let α := LocalONB.std (Fin 3)
  let β := LocalONB.std (Fin D)
  let lam : Fin 3 → ℝ := ![4, 3, 2]
  let sProd : Fin 3 → ℝ := ![1, 0, 0]
  let sMax : Fin 3 → ℝ := ![1 / 3, 1 / 3, 1 / 3]
  have hsP_nn : ∀ m : Fin 3, 0 ≤ sProd m := by intro m; fin_cases m <;> norm_num [sProd]
  have hsP_sum : ∑ m : Fin 3, sProd m = 1 := by simp [Fin.sum_univ_three, sProd]
  have hsM_nn : ∀ m : Fin 3, 0 ≤ sMax m := by intro m; fin_cases m <;> norm_num [sMax]
  have hsM_sum : ∑ m : Fin 3, sMax m = 1 := by simp [Fin.sum_univ_three, sMax]; norm_num
  constructor
  · -- Choose u₀ = (|0⟩ + |2⟩)/√2, u₁ = |1⟩, u₂ = (|0⟩ - |2⟩)/√2 so p = (1/2, 0, 1/2), U = 1
    let c : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    have hc2 : c * c = (1 / 2 : ℂ) := by
      simp only [c, ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      push_cast; rfl
    have hc_star : star c = c := by simp [c]
    let uH : LocalONB (Fin 3) := {
      vec := fun j a =>
        if j = 0 then (if a = 0 ∨ a = 2 then c else 0)
        else if j = 1 then (if a = 1 then 1 else 0)
        else (if a = 0 then c else if a = 2 then -c else 0)
      orthonormal := fun (j k : Fin 3) => by
        fin_cases j <;> fin_cases k <;>
          simp only [Fin.sum_univ_three, Fin.isValue] <;>
          first
          | (norm_num [hc_star]; done)
          | (norm_num [hc_star]; linear_combination 2 * hc2)
      complete := fun (a b : Fin 3) => by
        fin_cases a <;> fin_cases b <;>
          simp only [Fin.sum_univ_three, Fin.isValue] <;>
          first
          | (norm_num [hc_star]; done)
          | (norm_num [hc_star]; linear_combination 2 * hc2)
    }
    refine ⟨uH, ?_⟩
    rw [(schmidtPure_U_formula hD sProd hsP_nn hsP_sum α uH β lam).2]
    have hp0 : pureProb sProd α uH 0 = 1 / 2 := by
      simp only [pureProb, Fin.sum_univ_three, sProd, α, LocalONB.std, uH]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, add_zero, one_mul, ↓reduceIte, Fin.isValue]
      norm_num [c, Real.sq_sqrt]
    have hp1 : pureProb sProd α uH 1 = 0 := by
      simp [pureProb, Fin.sum_univ_three, sProd, α, LocalONB.std, uH]
    have hp2 : pureProb sProd α uH 2 = 1 / 2 := by
      simp only [pureProb, Fin.sum_univ_three, sProd, α, LocalONB.std, uH]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, zero_mul, add_zero, one_mul, ↓reduceIte, Fin.isValue]
      norm_num [c, Real.sq_sqrt]
    simp only [Fin.sum_univ_three, hp0, hp1, hp2, lam]
    norm_num
  · intro u
    rw [(schmidtPure_U_formula hD sMax hsM_nn hsM_sum α u β lam).2]
    have hp : ∀ j : Fin 3, pureProb sMax α u j = 1 / 3 := by
      intro j
      unfold pureProb
      have hs : ∀ m : Fin 3, sMax m = 1 / 3 := by intro m; fin_cases m <;> rfl
      simp_rw [hs]
      rw [← Finset.mul_sum, (overlap_doublyStochastic α u).2.2 j, mul_one]
    simp only [Fin.sum_univ_three, hp, lam]
    norm_num

/-- Section III (p. 4, Fig. 2(a) & Fig. 2(b)):
For `λ = (2, 4, 1)` (pairwise squared differences `4, 1, 9`), the minimizing permutation is uniquely
determined by the strict ordering of `(s₀, s₁, s₂)`, giving `6` distinct regions on the simplex
(Fig. 2(a)); for `λ = (4, 3, 2)` (pairwise squared differences `1, 4, 1`), exchanging the outer
labels leaves Eq. (13) invariant, collapsing to at most `3` distinct minima (Fig. 2(b)). -/
theorem threeByD_fig2_min_regions {D : ℕ} (hD : 3 ≤ D) (s : Fin 3 → ℝ)
    (hs_nonneg : ∀ m, 0 ≤ s m) (hs_sum : ∑ m : Fin 3, s m = 1)
    (α : LocalONB (Fin 3)) (β : LocalONB (Fin D)) :
    let ρ := schmidtPureState hD s hs_nonneg hs_sum α β
    -- Fig. 2(a): λ = (2, 4, 1): on the simplex interior s₀ > s₂ > s₁ > 0, identity perm is strictly better than all 5 others
    ((0 < s 1 ∧ s 1 < s 2 ∧ s 2 < s 0) →
      ∀ σ : Equiv.Perm (Fin 3), σ ≠ 1 →
        quantumUncertaintyU ρ α ![2, 4, 1] < quantumUncertaintyU ρ (α.permute σ) ![2, 4, 1]) ∧
    -- Fig. 2(b): λ = (4, 3, 2): swapping outer eigenvalue slots 0 ↔ 2 leaves U invariant (6 → 3 values)
    (∀ σ : Equiv.Perm (Fin 3),
      quantumUncertaintyU ρ (α.permute (σ * Equiv.swap (0 : Fin 3) 2)) ![4, 3, 2] =
        quantumUncertaintyU ρ (α.permute σ) ![4, 3, 2]) := by
  set ρ := schmidtPureState hD s hs_nonneg hs_sum α β
  have hpair3 : ∀ f : Fin 3 → Fin 3 → ℝ,
      (∑ j : Fin 3, ∑ k ∈ Finset.univ.filter (fun k => j < k), f j k) =
      f 0 1 + f 0 2 + f 1 2 := by
    intro f
    rw [Fin.sum_univ_three]
    have h0 : Finset.univ.filter (fun k : Fin 3 => (0 : Fin 3) < k) = {1, 2} := by decide
    have h1 : Finset.univ.filter (fun k : Fin 3 => (1 : Fin 3) < k) = {2} := by decide
    have h2 : Finset.univ.filter (fun k : Fin 3 => (2 : Fin 3) < k) = ∅ := by decide
    rw [h0, h1, h2]
    simp [add_assoc]
  constructor
  · intro hord σ hσne
    have hperm := (schmidtPure_lqu_eq_min_perm hD s hs_nonneg hs_sum α β ![2, 4, 1]).1
    have hid : α.permute 1 = α := by cases α; rfl
    conv_lhs => rw [← hid]
    rw [hperm 1, hperm σ, hpair3, hpair3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Equiv.Perm.coe_one, id_eq]
    have h01 : σ 0 ≠ σ 1 := fun h => by have := σ.injective h; norm_num at this
    have h02 : σ 0 ≠ σ 2 := fun h => by have := σ.injective h; norm_num at this
    have h12 : σ 1 ≠ σ 2 := fun h => by have := σ.injective h; norm_num at this
    rcases hord with ⟨h1pos, h12s, h20s⟩
    have hf0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
    have hf1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
    have hf2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
    have hne_id : ¬ (σ 0 = 0 ∧ σ 1 = 1 ∧ σ 2 = 2) := by
      rintro ⟨h0, h1, h2⟩
      apply hσne
      ext x; fin_cases x <;> dsimp only <;> first | exact congrArg Fin.val h0 | exact congrArg Fin.val h1 | exact congrArg Fin.val h2
    generalize hσ0 : σ 0 = a at h01 h02 hne_id ⊢
    generalize hσ1 : σ 1 = b at h01 h12 hne_id ⊢
    generalize hσ2 : σ 2 = c at h02 h12 hne_id ⊢
    fin_cases a <;> fin_cases b <;> fin_cases c <;>
      dsimp only at h01 h02 h12 hne_id ⊢ <;>
      simp only [hf0, hf1, hf2] at h01 h02 h12 hne_id ⊢ <;>
      first
      | (exfalso; exact h01 rfl)
      | (exfalso; exact h02 rfl)
      | (exfalso; exact h12 rfl)
      | (exfalso; exact hne_id ⟨trivial, trivial, trivial⟩)
      | nlinarith
  · intro σ
    have hperm := (schmidtPure_lqu_eq_min_perm hD s hs_nonneg hs_sum α β ![4, 3, 2]).1
    rw [hperm, hperm, hpair3, hpair3]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons, Equiv.Perm.coe_mul, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right]
    have hsw1 : Equiv.swap (0 : Fin 3) 2 1 = 1 := by decide
    rw [hsw1]
    ring

end PureStatesAndNonEquiv

end QatlibQuantumInformation.Papers.GQDLQUEquiv21
