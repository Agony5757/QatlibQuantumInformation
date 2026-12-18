module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumInfo.States.Mixed.MState

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Generalized Bloch formalism and geometric quantum discord of two-qudit states

Formalization of Sections 1–3 and Appendix A (Lemma 1, Propositions 1–2, valid parts of
Theorem 1, Eqs. (1)–(28), (34)–(48), (A1)–(A2)) of:
Elena R. Loubenets and Louis Hanotel,
*Geometric quantum discord of an arbitrary two-qudit state: the exact value and general upper bounds*,
Phys. Rev. A **110**, 032410 (2024), `arXiv:2403.09342v4`.

Main results proved unconditionally on Qatlib's `MState (Fin d₁ × Fin d₂)`:
1. **Hilbert–Schmidt geometric quantum discord (Eqs. (1), (34))**:
   Definition of `IsQuantumClassical` and `geomDiscord ρ := sInf {‖ρ - χ‖₂² | χ ∈ Ω}`,
   exact Pythagorean reduction `geomDiscord ρ = ⨅ U ∈ U(d₂), ‖ρ - Π_U(ρ)‖₂²`,
   nonnegativity, and vanishing on quantum-classical states.
2. **Generalized Bloch / Pauli operator basis formalism (Sec. 2, Eqs. (2)–(27))**:
   Completeness of any traceless Hermitian orthogonal basis `Υ_d` (`Tr(Υ_i Υ_j) = 2 δ_{ij}`),
   single-qudit Bloch expansion Eq. (3), norm-purity relation Eq. (6), Bloch inner-product
   bound Eq. (10), **Proposition 1** (simplex characterization of orthonormal bases Eqs. (11)–(13),
   (37)–(38)), two-qudit generalized Pauli expansion Eq. (14), reduced purity Eq. (18),
   joint purity Eq. (21), purity inequality Eq. (22), and `d₁ = d₂` bound Eq. (23).
3. **Lemma 1 (Eqs. (44), (A1)–(A2)) & Proposition 2 (Eq. (43))**:
   For every orthonormal basis `U ∈ U(d₂)`, `Π_{Ω(U)} = ((d₂ - 1)/d₂) ∑_k |y_k⟩⟨y_k|` is a
   real symmetric orthogonal projection of trace `d₂ - 1`, and
   `geomDiscord ρ = Tr(G(ρ)) - ⨆ U, Tr(G(ρ) Π_{Ω(U)})` where
   `G(ρ) = ((d₂ - 1)/(d₁ d₂)) |r₂⟩⟨r₂| + (1/4) T_ρᵀ T_ρ` (Eq. (47)).
4. **Theorem 1 valid lower bound (Eq. (48)) & exactness for `d₂ = 2`**:
   Proves the Ky Fan projection bound `Tr(A P) ≤ ∑_{i < r} η_i`, deducing the general lower
   bound `∑_{i ≥ d₂ - 1} η_i ≤ geomDiscord ρ` for all `d₁, d₂ ≥ 2`, and proves that equality
   (Theorem 1 Eq. (46)) DOES hold whenever `d₂ = 2` (recovering Dakić–Vedral–Brukner 2010
   and Rana–Parashar 2012).
-/

namespace QatlibQuantumInformation.Papers.TwoQuditGD24

noncomputable section

open BigOperators Matrix
open scoped Kronecker ComplexOrder

/-! ## Section 1: Spectral, MState, and Hilbert–Schmidt helpers -/

lemma isHermitian_spectral_mul {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    A = hA.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => (hA.eigenvalues i : 𝕜)) *
        hA.eigenvectorUnitary.1ᴴ := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
    hA.spectral_theorem

lemma isHermitian_conj_eigenvectorUnitary {ι : Type*} [Fintype ι] [DecidableEq ι]
    {𝕜 : Type*} [RCLike 𝕜] {A : Matrix ι ι 𝕜} (hA : A.IsHermitian) :
    hA.eigenvectorUnitary.1ᴴ * A * hA.eigenvectorUnitary.1 =
      Matrix.diagonal (fun i => (hA.eigenvalues i : 𝕜)) := by
  simpa [Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using
    hA.conjStarAlgAut_star_eigenvectorUnitary

lemma kronecker_sum_right {α β κ : Type*} (A : Matrix α α ℂ)
    (s : Finset κ) (f : κ → Matrix β β ℂ) :
    A ⊗ₖ (∑ k ∈ s, f k) = ∑ k ∈ s, (A ⊗ₖ f k) := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.mul_sum]

lemma mstate_m_isHermitian {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : MState ι) :
    ρ.m.IsHermitian := ρ.M.H

lemma mstate_m_trace {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : MState ι) :
    ρ.m.trace = 1 := ρ.tr'

lemma traceLeft_m_apply {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂)) (j₁ j₂ : Fin d₂) :
    ρ.traceLeft.m j₁ j₂ = ∑ i : Fin d₁, ρ.m (i, j₁) (i, j₂) := rfl

lemma traceRight_m_apply {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂)) (i₁ i₂ : Fin d₁) :
    ρ.traceRight.m i₁ i₂ = ∑ j : Fin d₂, ρ.m (i₁, j) (i₂, j) := rfl

lemma mstate_purity_eq_sum_sq_eigs {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : MState ι) :
    (ρ.m * ρ.m).trace.re = ∑ i : ι, ((mstate_m_isHermitian ρ).eigenvalues i) ^ 2 := by
  let hH := mstate_m_isHermitian ρ
  have hspec := isHermitian_spectral_mul hH
  have hU2 : hH.eigenvectorUnitary.1ᴴ * hH.eigenvectorUnitary.1 = 1 :=
    Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
  have hsq : ρ.m * ρ.m =
      hH.eigenvectorUnitary.1 *
        Matrix.diagonal (fun i => (((hH.eigenvalues i) ^ 2 : ℝ) : ℂ)) *
        hH.eigenvectorUnitary.1ᴴ := by
    conv_lhs => rw [hspec]
    calc
      (hH.eigenvectorUnitary.1 * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
          hH.eigenvectorUnitary.1ᴴ) *
        (hH.eigenvectorUnitary.1 * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
          hH.eigenvectorUnitary.1ᴴ)
        = hH.eigenvectorUnitary.1 *
            (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              (hH.eigenvectorUnitary.1ᴴ * hH.eigenvectorUnitary.1) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) *
            hH.eigenvectorUnitary.1ᴴ := by simp [Matrix.mul_assoc]
      _ = hH.eigenvectorUnitary.1 *
            (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))) *
            hH.eigenvectorUnitary.1ᴴ := by rw [hU2, Matrix.mul_one]
      _ = _ := by
        rw [Matrix.diagonal_mul_diagonal]
        congr 2; ext i j
        simp only [Matrix.diagonal_apply]
        split_ifs <;> simp [sq]
  rw [hsq, Matrix.trace_mul_cycle, hU2, Matrix.one_mul, Matrix.trace_diagonal]
  simp only [Complex.re_sum, Complex.ofReal_re]

lemma mstate_purity_le_one {ι : Type*} [Fintype ι] [DecidableEq ι] (ρ : MState ι) :
    (ρ.m * ρ.m).trace.re ≤ 1 := by
  let hH := mstate_m_isHermitian ρ
  rw [mstate_purity_eq_sum_sq_eigs ρ]
  have hsum1 : ∑ i : ι, hH.eigenvalues i = 1 := by
    have hte : ρ.m.trace = ∑ i : ι, (hH.eigenvalues i : ℂ) := hH.trace_eq_sum_eigenvalues
    rw [mstate_m_trace ρ] at hte
    have hre := congrArg Complex.re hte
    simpa [Complex.re_sum] using hre.symm
  calc
    ∑ i : ι, (hH.eigenvalues i) ^ 2 ≤ ∑ i : ι, hH.eigenvalues i := by
      refine Finset.sum_le_sum fun i _ => ?_
      have h0 : 0 ≤ hH.eigenvalues i := ρ.psd.eigenvalues_nonneg i
      have h1 : hH.eigenvalues i ≤ 1 := by
        rw [← hsum1]
        exact Finset.single_le_sum (fun j _ => ρ.psd.eigenvalues_nonneg j) (Finset.mem_univ i)
      nlinarith
    _ = 1 := hsum1

/-- Squared Hilbert–Schmidt (Frobenius) norm `‖A‖₂² = Re Tr(Aᴴ A) = ∑_{i, j} ‖A i j‖²`. -/
def hsNormSq {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) : ℝ :=
  ∑ i : ι, ∑ j : ι, ‖A i j‖ ^ 2

lemma hsNormSq_nonneg {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    0 ≤ hsNormSq A :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma hsNormSq_eq_zero_iff {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    hsNormSq A = 0 ↔ A = 0 := by
  unfold hsNormSq
  constructor
  · intro h
    ext i j
    have h1 : ∀ a ∈ (Finset.univ : Finset ι), ∑ b : ι, ‖A a b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _).mp h
    have h2 : ∀ b ∈ (Finset.univ : Finset ι), ‖A i b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun b _ => sq_nonneg _).mp (h1 i (Finset.mem_univ _))
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (h2 j (Finset.mem_univ _)))
  · intro h; simp [h]

lemma hsNormSq_eq_trace_re {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    hsNormSq A = (Aᴴ * A).trace.re := by
  unfold hsNormSq
  rw [Matrix.trace]
  simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.re_sum]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have h : (star (A i j) * A i j).re = ‖A i j‖ ^ 2 := by
    simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]
  exact h.symm

lemma hsNormSq_eq_trace_sq_of_hermitian {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ)
    (hA : A.IsHermitian) :
    hsNormSq A = (A * A).trace.re := by
  rw [hsNormSq_eq_trace_re, hA.eq]

lemma trace_conjTranspose_mul_self_eq_ofReal {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    (Aᴴ * A).trace = (hsNormSq A : ℂ) := by
  apply Complex.ext
  · simp [hsNormSq_eq_trace_re]
  · rw [Complex.ofReal_im, Matrix.trace]
    simp only [Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.im_sum]
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i _ => ?_
    simp [RCLike.star_def, Complex.conj_mul', ← Complex.ofReal_pow]

lemma trace_mul_hermitian_im_zero {ι : Type*} [Fintype ι] (A B : Matrix ι ι ℂ)
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A * B).trace.im = 0 := by
  have hstar : star (A * B).trace = (A * B).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hB.eq, Matrix.trace_mul_comm]
  have him := congrArg Complex.im hstar
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

lemma hsNormSq_unitary_conj {ι : Type*} [Fintype ι] [DecidableEq ι]
    (U : Matrix.unitaryGroup ι ℂ) (A : Matrix ι ι ℂ) :
    hsNormSq (U.1ᴴ * A * U.1) = hsNormSq A := by
  have hU1 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  rw [hsNormSq_eq_trace_re, hsNormSq_eq_trace_re]
  congr 1
  have hmul : (U.1ᴴ * A * U.1)ᴴ * (U.1ᴴ * A * U.1) = U.1ᴴ * (Aᴴ * A) * U.1 := by
    simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
    rw [← Matrix.mul_assoc U.1 U.1ᴴ, hU1, Matrix.one_mul]
  rw [hmul, Matrix.trace_mul_cycle, hU1, Matrix.one_mul]

/-- Rank-1 operator `|v⟩⟨v|` from a column vector `v : ι → ℂ`. -/
def vecProj {ι : Type*} (v : ι → ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j => v i * star (v j)

lemma vecProj_isHermitian {ι : Type*} (v : ι → ℂ) : (vecProj v).IsHermitian := by
  ext i j
  simp [vecProj, mul_comm]

lemma vecProj_posSemidef {ι : Type*} [Fintype ι] (v : ι → ℂ) : (vecProj v).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨vecProj_isHermitian v, fun x => ?_⟩
  have h : star x ⬝ᵥ (vecProj v).mulVec x =
      star (∑ i, x i * star (v i)) * (∑ i, x i * star (v i)) := by
    simp only [dotProduct, Matrix.mulVec, vecProj, Matrix.of_apply, Pi.star_apply,
      Finset.mul_sum, Finset.sum_mul, star_sum, star_mul, star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h, RCLike.star_def, Complex.conj_mul', Complex.nonneg_iff, ← Complex.ofReal_pow]
  exact ⟨sq_nonneg _, rfl⟩

/-- `k`-th column vector of a unitary matrix `U ∈ U(d)`. -/
def unitaryCol {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) : Fin d → ℂ :=
  fun i => U.1 i k

lemma unitaryCol_inner {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (k₁ k₂ : Fin d) :
    ∑ i : Fin d, star (unitaryCol U k₁ i) * unitaryCol U k₂ i = if k₁ = k₂ then 1 else 0 := by
  have hU : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hent := congrFun (congrFun hU k₁) k₂
  simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply, unitaryCol] using hent

lemma unitaryCol_proj_mul {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (k₁ k₂ : Fin d) :
    vecProj (unitaryCol U k₁) * vecProj (unitaryCol U k₂) =
      if k₁ = k₂ then vecProj (unitaryCol U k₁) else 0 := by
  ext i j
  simp only [Matrix.mul_apply, vecProj, Matrix.of_apply]
  have hfac : ∑ m : Fin d, unitaryCol U k₁ i * star (unitaryCol U k₁ m) *
      (unitaryCol U k₂ m * star (unitaryCol U k₂ j)) =
      unitaryCol U k₁ i * star (unitaryCol U k₂ j) *
        (∑ m : Fin d, star (unitaryCol U k₁ m) * unitaryCol U k₂ m) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by ring
  rw [hfac, unitaryCol_inner]
  split_ifs with h
  · subst h; simp
  · simp

lemma unitaryCol_proj_sum {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) :
    ∑ k : Fin d, vecProj (unitaryCol U k) = 1 := by
  have hU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  ext i j
  have hent := congrFun (congrFun hU i) j
  simpa [Matrix.sum_apply, vecProj, Matrix.mul_apply, Matrix.conjTranspose_apply,
    unitaryCol] using hent

lemma unitaryCol_proj_trace {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) :
    (vecProj (unitaryCol U k)).trace = 1 := by
  rw [Matrix.trace]
  have h := unitaryCol_inner U k k
  simp only [ite_true] at h
  simp only [Matrix.diag, vecProj, Matrix.of_apply]
  simpa [mul_comm] using h

/-- Pure state `|u_k⟩⟨u_k|` associated to the `k`-th column of a unitary `U ∈ U(d)`. -/
def unitaryColState {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (k : Fin d) :
    MState (Fin d) where
  M := ⟨vecProj (unitaryCol U k), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact vecProj_isHermitian _⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact vecProj_posSemidef _
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (vecProj (unitaryCol U k)).trace.re = 1
    rw [unitaryCol_proj_trace]; simp

/-! ## Section 2: Quantum-classical states and geometric quantum discord (Eqs. (1), (34)) -/

/-- Right quantum-classical state (Eq. (34)): `χ = ∑_{k=1}^{d₂} α_k σ_k ⊗ |u_k⟩⟨u_k|`
for an orthonormal basis `{|u_k⟩}` (columns of `U ∈ U(d₂)`), probabilities `α_k ≥ 0`,
`∑ α_k = 1`, and states `σ_k` on `H_{d₁}`. -/
def IsQuantumClassical {d₁ d₂ : ℕ} (χ : MState (Fin d₁ × Fin d₂)) : Prop :=
  ∃ (U : Matrix.unitaryGroup (Fin d₂) ℂ) (α : Fin d₂ → ℝ) (σ : Fin d₂ → MState (Fin d₁)),
    (∀ k, 0 ≤ α k) ∧ (∑ k, α k = 1) ∧
    χ.m = ∑ k : Fin d₂, ((α k : ℂ) • (σ k).m) ⊗ₖ vecProj (unitaryCol U k)

/-- Geometric quantum discord (Eq. (1)): `D_g(ρ) = inf_{χ ∈ Ω} ‖ρ - χ‖₂²`. -/
def geomDiscord {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂)) : ℝ :=
  sInf { r : ℝ | ∃ χ : MState (Fin d₁ × Fin d₂), IsQuantumClassical χ ∧ r = hsNormSq (ρ.m - χ.m) }

/-- Unnormalized conditional matrix block `⟨u_k|₂ ρ |u_l⟩₂` on `H_{d₁}` in basis `U ∈ U(d₂)`. -/
def condBlock {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) (k l : Fin d₂) : Matrix (Fin d₁) (Fin d₁) ℂ :=
  Matrix.of fun i₁ i₂ =>
    ∑ j₁ : Fin d₂, ∑ j₂ : Fin d₂,
      star (unitaryCol U k j₁) * ρ.m (i₁, j₁) (i₂, j₂) * unitaryCol U l j₂

/-- Diagonal conditional block `⟨u_k|₂ ρ |u_k⟩₂` on `H_{d₁}`. -/
def diagBlock {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) (k : Fin d₂) : Matrix (Fin d₁) (Fin d₁) ℂ :=
  condBlock ρ U k k

lemma condBlock_eq_unitary_conj {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) (k l : Fin d₂) (i₁ i₂ : Fin d₁) :
    condBlock ρ U k l i₁ i₂ =
      ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ * ρ.m *
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)) (i₁, k) (i₂, l) := by
  simp only [condBlock, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Matrix.conjTranspose_apply, unitaryCol]
  rw [Fintype.sum_prod_type]
  have hR : ∑ a : Fin d₁, ∑ b : Fin d₂,
      (∑ x : Fin d₁ × Fin d₂,
        (if i₁ = x.1 then (1 : ℂ) else 0) * star (U.1 x.2 k) * ρ.m x (a, b)) *
      ((if a = i₂ then (1 : ℂ) else 0) * U.1 b l) =
      ∑ b : Fin d₂,
        (∑ x : Fin d₁ × Fin d₂,
          (if i₁ = x.1 then (1 : ℂ) else 0) * star (U.1 x.2 k) * ρ.m x (i₂, b)) * U.1 b l := by
    have hstep : ∀ a : Fin d₁, ∑ b : Fin d₂,
        (∑ x : Fin d₁ × Fin d₂,
          (if i₁ = x.1 then (1 : ℂ) else 0) * star (U.1 x.2 k) * ρ.m x (a, b)) *
        ((if a = i₂ then (1 : ℂ) else 0) * U.1 b l) =
        if a = i₂ then ∑ b : Fin d₂,
          (∑ x : Fin d₁ × Fin d₂,
            (if i₁ = x.1 then (1 : ℂ) else 0) * star (U.1 x.2 k) * ρ.m x (a, b)) * U.1 b l
        else 0 := by
      intro a; split_ifs with h <;> simp
    simp_rw [hstep]
    simp
  rw [hR]
  have hL : ∀ b : Fin d₂,
      (∑ x : Fin d₁ × Fin d₂,
        (if i₁ = x.1 then (1 : ℂ) else 0) * star (U.1 x.2 k) * ρ.m x (i₂, b)) =
      ∑ j₁ : Fin d₂, star (U.1 j₁ k) * ρ.m (i₁, j₁) (i₂, b) := by
    intro b
    rw [Fintype.sum_prod_type]
    have hstep : ∀ a : Fin d₁, ∑ j₁ : Fin d₂,
        (if i₁ = a then (1 : ℂ) else 0) * star (U.1 j₁ k) * ρ.m (a, j₁) (i₂, b) =
        if i₁ = a then ∑ j₁ : Fin d₂, star (U.1 j₁ k) * ρ.m (a, j₁) (i₂, b) else 0 := by
      intro a; split_ifs with h <;> simp
    simp_rw [hstep]
    simp
  simp_rw [hL, Finset.sum_mul]
  exact Finset.sum_comm

lemma diagBlock_isHermitian {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) (k : Fin d₂) :
    (diagBlock ρ U k).IsHermitian := by
  ext i₁ i₂
  simp only [Matrix.conjTranspose_apply, diagBlock, condBlock, Matrix.of_apply, star_sum,
    star_mul, star_star]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  have hH : star (ρ.m (i₂, j₂) (i₁, j₁)) = ρ.m (i₁, j₁) (i₂, j₂) := by
    have := congrFun (congrFun (mstate_m_isHermitian ρ).eq (i₁, j₁)) (i₂, j₂)
    simpa [Matrix.conjTranspose_apply] using this
  rw [hH]
  ring

lemma diagBlock_posSemidef {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) (k : Fin d₂) :
    (diagBlock ρ U k).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨diagBlock_isHermitian ρ U k, fun x => ?_⟩
  let y : Fin d₁ × Fin d₂ → ℂ := fun p => x p.1 * unitaryCol U k p.2
  have hy := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2 y
  have heq : star x ⬝ᵥ (diagBlock ρ U k).mulVec x = star y ⬝ᵥ ρ.m.mulVec y := by
    simp only [dotProduct, Matrix.mulVec, diagBlock, condBlock, Matrix.of_apply, Pi.star_apply, y,
      star_mul, Fintype.sum_prod_type, Finset.mul_sum]
    trans ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₁, ∑ j₁ : Fin d₂, ∑ j₂ : Fin d₂,
        star (x i₁) * (star (unitaryCol U k j₁) * ρ.m (i₁, j₁) (i₂, j₂) * unitaryCol U k j₂ * x i₂)
    · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
      simp only [Finset.sum_mul, Finset.mul_sum]
    · refine Finset.sum_congr rfl fun i₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun i₂ _ =>
        Finset.sum_congr rfl fun j₂ _ => by ring
  rw [heq]
  exact hy

lemma diagBlock_trace {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) (k : Fin d₂) :
    (diagBlock ρ U k).trace =
      ∑ j₁ : Fin d₂, ∑ j₂ : Fin d₂,
        star (unitaryCol U k j₁) * ρ.traceLeft.m j₁ j₂ * unitaryCol U k j₂ := by
  simp only [Matrix.trace, Matrix.diag, diagBlock, condBlock, Matrix.of_apply,
    traceLeft_m_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_comm

lemma diagBlock_trace_nonneg {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) (k : Fin d₂) :
    0 ≤ (diagBlock ρ U k).trace.re :=
  (Complex.nonneg_iff.mp (diagBlock_posSemidef ρ U k).trace_nonneg).1

lemma diagBlock_trace_im_zero {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) (k : Fin d₂) :
    (diagBlock ρ U k).trace.im = 0 :=
  (Complex.nonneg_iff.mp (diagBlock_posSemidef ρ U k).trace_nonneg).2.symm

lemma sum_diagBlock_trace {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    ∑ k : Fin d₂, (diagBlock ρ U k).trace.re = 1 := by
  have hU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  have hsum : ∑ k : Fin d₂, (diagBlock ρ U k).trace = 1 := by
    simp_rw [diagBlock_trace]
    trans ∑ j₁ : Fin d₂, ∑ j₂ : Fin d₂, ρ.traceLeft.m j₁ j₂ * (U.1 * U.1ᴴ) j₂ j₁
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => ?_
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, unitaryCol, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k _ => by ring
    · rw [hU]
      have h1 : ∀ j₁ : Fin d₂, ∑ j₂ : Fin d₂, ρ.traceLeft.m j₁ j₂ * (1 : Matrix (Fin d₂) (Fin d₂) ℂ) j₂ j₁ =
          ρ.traceLeft.m j₁ j₁ := fun j₁ => by simp [Matrix.one_apply]
      simp_rw [h1]
      exact mstate_m_trace ρ.traceLeft
  have hre := congrArg Complex.re hsum
  simpa [Complex.re_sum] using hre

/-- Post-measurement state `Π_U(ρ) = ∑_k (diagBlock ρ U k) ⊗ |u_k⟩⟨u_k|` for `U ∈ U(d₂)`. -/
def projMeasureMat {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) : Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ :=
  ∑ k : Fin d₂, diagBlock ρ U k ⊗ₖ vecProj (unitaryCol U k)

lemma projMeasureMat_isHermitian {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    (projMeasureMat ρ U).IsHermitian := by
  unfold projMeasureMat
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Matrix.conjTranspose_kronecker, (diagBlock_isHermitian ρ U k).eq,
    (vecProj_isHermitian _).eq]

lemma projMeasureMat_posSemidef {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    (projMeasureMat ρ U).PosSemidef := by
  unfold projMeasureMat
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨projMeasureMat_isHermitian ρ U, fun x => ?_⟩
  have hterm : ∀ k : Fin d₂, 0 ≤ star x ⬝ᵥ (diagBlock ρ U k ⊗ₖ vecProj (unitaryCol U k)).mulVec x :=
    fun k => (Matrix.posSemidef_iff_dotProduct_mulVec.mp
      ((diagBlock_posSemidef ρ U k).kronecker (vecProj_posSemidef _))).2 x
  have hsum : star x ⬝ᵥ (∑ k : Fin d₂, diagBlock ρ U k ⊗ₖ vecProj (unitaryCol U k)).mulVec x =
      ∑ k : Fin d₂, star x ⬝ᵥ (diagBlock ρ U k ⊗ₖ vecProj (unitaryCol U k)).mulVec x := by
    simp only [Matrix.sum_mulVec, dotProduct_sum]
  rw [hsum]
  exact Finset.sum_nonneg fun k _ => hterm k

lemma projMeasureMat_trace {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    (projMeasureMat ρ U).trace = 1 := by
  unfold projMeasureMat
  rw [Matrix.trace_sum]
  have h1 : ∀ k : Fin d₂, (diagBlock ρ U k ⊗ₖ vecProj (unitaryCol U k)).trace =
      (diagBlock ρ U k).trace := by
    intro k
    rw [Matrix.trace_kronecker, unitaryCol_proj_trace, mul_one]
  simp_rw [h1]
  apply Complex.ext
  · simpa [Complex.re_sum] using sum_diagBlock_trace ρ U
  · simp only [Complex.im_sum, Complex.one_im]
    exact Finset.sum_eq_zero fun k _ => diagBlock_trace_im_zero ρ U k

/-- Post-measurement state `Π_U(ρ)` as an `MState (Fin d₁ × Fin d₂)`. -/
def projMeasureState {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) : MState (Fin d₁ × Fin d₂) where
  M := ⟨projMeasureMat ρ U, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact projMeasureMat_isHermitian ρ U⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact projMeasureMat_posSemidef ρ U
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (projMeasureMat ρ U).trace.re = 1
    rw [projMeasureMat_trace]; simp

lemma projMeasureState_isQuantumClassical {d₁ d₂ : ℕ} [NeZero d₁]
    (ρ : MState (Fin d₁ × Fin d₂)) (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    IsQuantumClassical (projMeasureState ρ U) := by
  let σ₀ : MState (Fin d₁) := MState.uniform
  let α : Fin d₂ → ℝ := fun k => (diagBlock ρ U k).trace.re
  have hα_nn : ∀ k, 0 ≤ α k := fun k => diagBlock_trace_nonneg ρ U k
  have hα_sum : ∑ k, α k = 1 := sum_diagBlock_trace ρ U
  let σ : Fin d₂ → MState (Fin d₁) := fun k =>
    if h : 0 < α k then
      { M := ⟨(((α k)⁻¹ : ℝ) : ℂ) • diagBlock ρ U k, by
          rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
            (diagBlock_isHermitian ρ U k).eq]
          simp⟩
        nonneg := by
          rw [HermitianMat.zero_le_iff]
          have hinv : (0 : ℝ) ≤ (α k)⁻¹ := inv_nonneg.mpr (le_of_lt h)
          change ((((α k)⁻¹ : ℝ) : ℂ) • diagBlock ρ U k).PosSemidef
          have hsmul : ((((α k)⁻¹ : ℝ) : ℂ) • diagBlock ρ U k) = (α k)⁻¹ • diagBlock ρ U k := by
            ext i j; simp [Complex.real_smul]
          rw [hsmul]
          exact (diagBlock_posSemidef ρ U k).smul hinv
        tr := by
          have htrC : (diagBlock ρ U k).trace = (α k : ℂ) :=
            Complex.ext rfl (diagBlock_trace_im_zero ρ U k)
          rw [HermitianMat.trace_eq_re_trace]
          change ((((α k)⁻¹ : ℝ) : ℂ) • diagBlock ρ U k).trace.re = 1
          rw [Matrix.trace_smul, smul_eq_mul, htrC, ← Complex.ofReal_mul, inv_mul_cancel₀ h.ne']
          simp }
    else σ₀
  refine ⟨U, α, σ, hα_nn, hα_sum, ?_⟩
  change projMeasureMat ρ U = _
  unfold projMeasureMat
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  by_cases h : 0 < α k
  · have hσ : (σ k).m = (((α k)⁻¹ : ℝ) : ℂ) • diagBlock ρ U k := by
      simp [σ, h]; rfl
    rw [hσ, smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ h.ne', Complex.ofReal_one, one_smul]
  · have hα0 : α k = 0 := le_antisymm (not_lt.mp h) (hα_nn k)
    have htr0 : (diagBlock ρ U k).trace = 0 :=
      Complex.ext (by simpa [α] using hα0) (diagBlock_trace_im_zero ρ U k)
    have hzero : diagBlock ρ U k = 0 := by
      have hpsd := diagBlock_posSemidef ρ U k
      have heigs : ∀ i, hpsd.isHermitian.eigenvalues i = 0 := by
        have hsum : ∑ i, hpsd.isHermitian.eigenvalues i = 0 := by
          have hte := hpsd.isHermitian.trace_eq_sum_eigenvalues
          rw [htr0] at hte
          have hre := congrArg Complex.re hte
          simpa [Complex.re_sum] using hre.symm
        exact fun i => (Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
          hpsd.eigenvalues_nonneg j).mp hsum i (Finset.mem_univ _)
      have hspec := isHermitian_spectral_mul hpsd.isHermitian
      simp [heigs] at hspec
      exact hspec
    simp [hα0, hzero]

/-- Block unitary identity: `(1 ⊗ Uᴴ) (A ⊗ |u_k⟩⟨u_k|) (1 ⊗ U) = A ⊗ E_{kk}`. -/
lemma unitary_conj_kron_vecProj {d₁ d₂ : ℕ} (U : Matrix.unitaryGroup (Fin d₂) ℂ)
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) (k : Fin d₂) (i₁ i₂ : Fin d₁) (m₁ m₂ : Fin d₂) :
    ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ * (A ⊗ₖ vecProj (unitaryCol U k)) *
      ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)) (i₁, m₁) (i₂, m₂) =
      if m₁ = k ∧ m₂ = k then A i₁ i₂ else 0 := by
  have h1 : (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ * (A ⊗ₖ vecProj (unitaryCol U k)) *
      ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1) =
      A ⊗ₖ (U.1ᴴ * vecProj (unitaryCol U k) * U.1) := by
    rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [h1, Matrix.kroneckerMap_apply]
  have h2 : (U.1ᴴ * vecProj (unitaryCol U k) * U.1) m₁ m₂ = if m₁ = k ∧ m₂ = k then 1 else 0 := by
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, vecProj, Matrix.of_apply,
      Finset.sum_mul]
    have hfac : ∑ b : Fin d₂, ∑ a : Fin d₂,
        star (U.1 a m₁) * (unitaryCol U k a * star (unitaryCol U k b)) * U.1 b m₂ =
        (∑ a : Fin d₂, star (unitaryCol U m₁ a) * unitaryCol U k a) *
        (∑ b : Fin d₂, star (unitaryCol U k b) * unitaryCol U m₂ b) := by
      rw [Finset.sum_comm, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      simp only [unitaryCol]; ring
    rw [hfac, unitaryCol_inner, unitaryCol_inner]
    by_cases h1 : m₁ = k <;> by_cases h2 : k = m₂
    · subst h1; subst h2; simp
    · simp [h2, Ne.symm h2]
    · simp [h1]
    · simp [h1]
  rw [h2]
  split_ifs <;> simp

/-- Exact Pythagorean formula for the Hilbert–Schmidt distance from `ρ` to any
quantum-classical state `χ = ∑_k B_k ⊗ |u_k⟩⟨u_k|` in basis `U ∈ U(d₂)`. -/
theorem hsNormSq_sub_qc_pythagorean {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) (B : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℂ) :
    hsNormSq (ρ.m - ∑ k : Fin d₂, B k ⊗ₖ vecProj (unitaryCol U k)) =
      hsNormSq (ρ.m - projMeasureMat ρ U) +
        ∑ k : Fin d₂, hsNormSq (diagBlock ρ U k - B k) := by
  let V : Matrix.unitaryGroup (Fin d₁ × Fin d₂) ℂ :=
    ⟨(1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1, by
      rw [Matrix.mem_unitaryGroup_iff]
      have hU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      change ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1) *
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)ᴴ = 1
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hU, Matrix.one_kronecker_one]⟩
  have hV_conj : V.1ᴴ = (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ := by
    change ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)ᴴ = _
    rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
  have hconj_eq : ∀ (C : Fin d₂ → Matrix (Fin d₁) (Fin d₁) ℂ),
      hsNormSq (ρ.m - ∑ k : Fin d₂, C k ⊗ₖ vecProj (unitaryCol U k)) =
        ∑ m₁ : Fin d₂, ∑ m₂ : Fin d₂,
          hsNormSq (condBlock ρ U m₁ m₂ - if m₁ = m₂ then C m₁ else 0) := by
    intro C
    rw [← hsNormSq_unitary_conj V]
    have hmat : ∀ i₁ i₂ m₁ m₂,
        (V.1ᴴ * (ρ.m - ∑ k : Fin d₂, C k ⊗ₖ vecProj (unitaryCol U k)) * V.1) (i₁, m₁) (i₂, m₂) =
          (condBlock ρ U m₁ m₂ - if m₁ = m₂ then C m₁ else 0) i₁ i₂ := by
      intro i₁ i₂ m₁ m₂
      rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply, hV_conj]
      change (((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ) * ρ.m *
          ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)) (i₁, m₁) (i₂, m₂) -
        (((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ) *
          (∑ k : Fin d₂, C k ⊗ₖ vecProj (unitaryCol U k)) *
          ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)) (i₁, m₁) (i₂, m₂) = _
      rw [← condBlock_eq_unitary_conj, Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_apply]
      have hsum : ∑ k : Fin d₂,
          ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ * (C k ⊗ₖ vecProj (unitaryCol U k)) *
            ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)) (i₁, m₁) (i₂, m₂) =
          (if m₁ = m₂ then C m₁ else 0) i₁ i₂ := by
        simp_rw [unitary_conj_kron_vecProj]
        by_cases hm : m₁ = m₂
        · subst hm; simp
        · have : ∀ k : Fin d₂, ¬(m₁ = k ∧ m₂ = k) := fun k ⟨h1, h2⟩ => hm (h1.trans h2.symm)
          simp [hm, this]
      rw [hsum]; simp
    unfold hsNormSq
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      ∑ m₁ : Fin d₂, ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₁, ∑ m₂ : Fin d₂,
          ‖(V.1ᴴ * (ρ.m - ∑ k, C k ⊗ₖ vecProj (unitaryCol U k)) * V.1) (i₁, m₁) (i₂, m₂)‖ ^ 2
        = ∑ m₁ : Fin d₂, ∑ m₂ : Fin d₂, ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₁,
          ‖(V.1ᴴ * (ρ.m - ∑ k, C k ⊗ₖ vecProj (unitaryCol U k)) * V.1) (i₁, m₁) (i₂, m₂)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun m₁ _ => ?_
            trans ∑ i₁ : Fin d₁, ∑ m₂ : Fin d₂, ∑ i₂ : Fin d₁,
                ‖(V.1ᴴ * (ρ.m - ∑ k, C k ⊗ₖ vecProj (unitaryCol U k)) * V.1) (i₁, m₁) (i₂, m₂)‖ ^ 2
            · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ m₁ : Fin d₂, ∑ m₂ : Fin d₂, ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₁,
          ‖(condBlock ρ U m₁ m₂ - if m₁ = m₂ then C m₁ else 0) i₁ i₂‖ ^ 2 := by
            refine Finset.sum_congr rfl fun m₁ _ => Finset.sum_congr rfl fun m₂ _ =>
              Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => by rw [hmat]
  rw [hconj_eq B, show projMeasureMat ρ U = ∑ k, diagBlock ρ U k ⊗ₖ vecProj (unitaryCol U k) from rfl,
    hconj_eq (diagBlock ρ U)]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m₁ _ => ?_
  have hsplit : ∀ (f : Fin d₂ → ℝ),
      ∑ m₂ : Fin d₂, f m₂ = f m₁ + ∑ m₂ ∈ Finset.univ.erase m₁, f m₂ := fun f =>
    (Finset.add_sum_erase _ _ (Finset.mem_univ m₁)).symm
  rw [hsplit, hsplit]
  have hdiag0 : hsNormSq (condBlock ρ U m₁ m₁ - if m₁ = m₁ then diagBlock ρ U m₁ else 0) = 0 := by
    simp [diagBlock, hsNormSq]
  have hoff : ∑ m₂ ∈ Finset.univ.erase m₁,
        hsNormSq (condBlock ρ U m₁ m₂ - if m₁ = m₂ then B m₁ else 0) =
      ∑ m₂ ∈ Finset.univ.erase m₁,
        hsNormSq (condBlock ρ U m₁ m₂ - if m₁ = m₂ then diagBlock ρ U m₁ else 0) := by
    refine Finset.sum_congr rfl fun m₂ hm₂ => ?_
    have hne : m₁ ≠ m₂ := (Finset.mem_erase.mp hm₂).1.symm
    simp [hne]
  rw [hdiag0, zero_add, hoff]
  simp only [↓reduceIte, diagBlock]
  ring

/-- Exact block formula for the post-measurement Hilbert–Schmidt distance:
`‖ρ - Π_U(ρ)‖₂² = ∑_{k ≠ l} ‖condBlock ρ U k l‖₂² = Tr(ρ²) - ∑_k ‖diagBlock ρ U k‖₂²`. -/
theorem hsNormSq_projMeasure_eq_offDiag {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    hsNormSq (ρ.m - projMeasureMat ρ U) =
      (∑ k : Fin d₂, ∑ l : Fin d₂, if k = l then 0 else hsNormSq (condBlock ρ U k l)) ∧
    hsNormSq (ρ.m - projMeasureMat ρ U) =
      hsNormSq ρ.m - ∑ k : Fin d₂, hsNormSq (diagBlock ρ U k) := by
  have h0 := hsNormSq_sub_qc_pythagorean ρ U (fun _ => 0)
  have h0' : hsNormSq ρ.m =
      hsNormSq (ρ.m - projMeasureMat ρ U) + ∑ k : Fin d₂, hsNormSq (diagBlock ρ U k) := by
    simpa [Matrix.zero_kronecker] using h0
  have hsub : hsNormSq (ρ.m - projMeasureMat ρ U) =
      hsNormSq ρ.m - ∑ k : Fin d₂, hsNormSq (diagBlock ρ U k) := by linarith
  let V : Matrix.unitaryGroup (Fin d₁ × Fin d₂) ℂ :=
    ⟨(1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1, by
      rw [Matrix.mem_unitaryGroup_iff]
      have hU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
      change ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1) *
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)ᴴ = 1
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, ← Matrix.mul_kronecker_mul,
        Matrix.one_mul, hU, Matrix.one_kronecker_one]⟩
  have htot : hsNormSq ρ.m = ∑ k : Fin d₂, ∑ l : Fin d₂, hsNormSq (condBlock ρ U k l) := by
    rw [← hsNormSq_unitary_conj V]
    have hV_conj : V.1ᴴ = (1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1ᴴ := by
      change ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ U.1)ᴴ = _
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
    unfold hsNormSq
    simp_rw [Fintype.sum_prod_type]
    rw [Finset.sum_comm]
    calc
      ∑ k : Fin d₂, ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₁, ∑ l : Fin d₂,
          ‖(V.1ᴴ * ρ.m * V.1) (i₁, k) (i₂, l)‖ ^ 2
        = ∑ k : Fin d₂, ∑ l : Fin d₂, ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₁,
          ‖(V.1ᴴ * ρ.m * V.1) (i₁, k) (i₂, l)‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => ?_
            trans ∑ i₁ : Fin d₁, ∑ l : Fin d₂, ∑ i₂ : Fin d₁,
                ‖(V.1ᴴ * ρ.m * V.1) (i₁, k) (i₂, l)‖ ^ 2
            · refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_comm
            · exact Finset.sum_comm
      _ = ∑ k : Fin d₂, ∑ l : Fin d₂, ∑ i₁ : Fin d₁, ∑ i₂ : Fin d₁,
          ‖condBlock ρ U k l i₁ i₂‖ ^ 2 := by
            refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
              Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun i₂ _ => ?_
            rw [condBlock_eq_unitary_conj]; simp [V, hV_conj]
  refine ⟨?_, hsub⟩
  rw [hsub, htot]
  have hdiag : ∑ k : Fin d₂, hsNormSq (diagBlock ρ U k) =
      ∑ k : Fin d₂, ∑ l : Fin d₂, if k = l then hsNormSq (condBlock ρ U k l) else 0 := by
    refine Finset.sum_congr rfl fun k _ => by simp [diagBlock]
  rw [hdiag, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun l _ => by split_ifs <;> ring

/-- Exact reduction of geometric quantum discord (Eq. (1)) to minimization over local
orthonormal bases `U ∈ U(d₂)`:
`geomDiscord ρ = ⨅ U ∈ U(d₂), ‖ρ - Π_U(ρ)‖₂²`. -/
theorem geomDiscord_eq_inf_projMeasure {d₁ d₂ : ℕ} [NeZero d₁]
    (ρ : MState (Fin d₁ × Fin d₂)) :
    geomDiscord ρ =
      ⨅ U : Matrix.unitaryGroup (Fin d₂) ℂ, hsNormSq (ρ.m - projMeasureMat ρ U) := by
  unfold geomDiscord
  apply le_antisymm
  · refine le_ciInf fun U => ?_
    refine csInf_le ⟨0, by rintro r ⟨_, _, rfl⟩; exact hsNormSq_nonneg _⟩ ?_
    exact ⟨projMeasureState ρ U, projMeasureState_isQuantumClassical ρ U, rfl⟩
  · have hne : { r : ℝ | ∃ χ : MState (Fin d₁ × Fin d₂), IsQuantumClassical χ ∧
        r = hsNormSq (ρ.m - χ.m) }.Nonempty :=
      ⟨hsNormSq (ρ.m - projMeasureMat ρ 1), projMeasureState ρ 1,
        projMeasureState_isQuantumClassical ρ 1, rfl⟩
    refine le_csInf hne ?_
    rintro r ⟨χ, ⟨U, α, σ, _, _, hχ⟩, rfl⟩
    have hle : hsNormSq (ρ.m - projMeasureMat ρ U) ≤ hsNormSq (ρ.m - χ.m) := by
      rw [hχ, hsNormSq_sub_qc_pythagorean ρ U (fun k => (α k : ℂ) • (σ k).m)]
      linarith [Finset.sum_nonneg (s := (Finset.univ : Finset (Fin d₂)))
        fun k _ => hsNormSq_nonneg (diagBlock ρ U k - (α k : ℂ) • (σ k).m)]
    exact le_trans (ciInf_le ⟨0, by rintro _ ⟨V, rfl⟩; exact hsNormSq_nonneg _⟩ U) hle

lemma geomDiscord_nonneg {d₁ d₂ : ℕ} [NeZero d₁] (ρ : MState (Fin d₁ × Fin d₂)) :
    0 ≤ geomDiscord ρ := by
  rw [geomDiscord_eq_inf_projMeasure]
  exact Real.iInf_nonneg fun U => hsNormSq_nonneg _

lemma geomDiscord_le_projMeasure {d₁ d₂ : ℕ} [NeZero d₁]
    (ρ : MState (Fin d₁ × Fin d₂)) (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    geomDiscord ρ ≤ hsNormSq (ρ.m - projMeasureMat ρ U) := by
  rw [geomDiscord_eq_inf_projMeasure]
  exact ciInf_le ⟨0, by rintro _ ⟨V, rfl⟩; exact hsNormSq_nonneg _⟩ U

theorem geomDiscord_eq_zero_of_isQC {d₁ d₂ : ℕ} [NeZero d₁]
    (ρ : MState (Fin d₁ × Fin d₂)) (h : IsQuantumClassical ρ) :
    geomDiscord ρ = 0 := by
  apply le_antisymm _ (geomDiscord_nonneg ρ)
  unfold geomDiscord
  refine csInf_le ⟨0, by rintro r ⟨_, _, rfl⟩; exact hsNormSq_nonneg _⟩ ?_
  exact ⟨ρ, h, by simp [hsNormSq]⟩

/-! ## Section 3: Generalized Pauli / Bloch basis formalism (Sec. 2, Eqs. (2)–(13), Prop. 1) -/

/-- An orthonormal traceless Hermitian operator basis `Υ_d` on `ℂ^d` (`d ≥ 2`) satisfying Eq. (2):
`Υ_jᴴ = Υ_j`, `Tr(Υ_j) = 0`, and `Tr(Υ_i Υ_j) = 2 δ_{ij}` for `i, j ∈ Fin (d² - 1)`. -/
structure TracelessHermBasis (d : ℕ) where
  op : Fin (d ^ 2 - 1) → Matrix (Fin d) (Fin d) ℂ
  isHermitian : ∀ j, (op j).IsHermitian
  trace_zero : ∀ j, (op j).trace = 0
  ortho : ∀ i j, (op i * op j).trace = if i = j then 2 else 0

lemma TracelessHermBasis.basis_complete {d : ℕ} (hd : 2 ≤ d) (B : TracelessHermBasis d)
    (X : Matrix (Fin d) (Fin d) ℂ) :
    X = (X.trace / (d : ℂ)) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      ∑ j : Fin (d ^ 2 - 1), ((X * B.op j).trace / 2) • B.op j := by
  have hd0 : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let e : Option (Fin (d ^ 2 - 1)) → Matrix (Fin d) (Fin d) ℂ
    | none => (1 : Matrix (Fin d) (Fin d) ℂ)
    | some j => B.op j
  have hli : LinearIndependent ℂ e := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hnone : g none = 0 := by
      have htr := congrArg Matrix.trace hg
      rw [Matrix.trace_sum, Matrix.trace_zero, Fintype.sum_option] at htr
      simp only [e, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin,
        B.trace_zero, mul_zero, Finset.sum_const_zero, add_zero] at htr
      exact (mul_eq_zero.mp htr).resolve_right hd0
    have hsome : ∀ j, g (some j) = 0 := by
      intro j
      have hmul := congrArg (fun M => (M * B.op j).trace) hg
      simp only [Matrix.zero_mul, Matrix.trace_zero, Matrix.sum_mul, Matrix.trace_sum] at hmul
      rw [Fintype.sum_option] at hmul
      simp only [e, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
        B.trace_zero, mul_zero, zero_add, B.ortho, mul_ite, Finset.sum_ite_eq',
        Finset.mem_univ, ↓reduceIte] at hmul
      exact (mul_eq_zero.mp hmul).resolve_right (by norm_num)
    intro o
    cases o with
    | none => exact hnone
    | some j => exact hsome j
  have hcard : Fintype.card (Option (Fin (d ^ 2 - 1))) =
      Module.finrank ℂ (Matrix (Fin d) (Fin d) ℂ) := by
    simp only [Fintype.card_option, Fintype.card_fin, Module.finrank_matrix, Module.finrank_self,
      mul_one]
    have h1 : 1 ≤ d ^ 2 := by nlinarith
    have hsq : d * d = d ^ 2 := (sq d).symm
    omega
  have hspan : Submodule.span ℂ (Set.range e) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  let bas := Module.Basis.mk hli (by rw [hspan])
  have hexp : X = ∑ o : Option (Fin (d ^ 2 - 1)), bas.repr X o • e o := by
    simpa [bas] using (bas.sum_repr X).symm
  have hc_none : bas.repr X none = X.trace / (d : ℂ) := by
    have htr := congrArg Matrix.trace hexp
    rw [Matrix.trace_sum, Fintype.sum_option] at htr
    simp only [e, Matrix.trace_smul, smul_eq_mul, Matrix.trace_one, Fintype.card_fin,
      B.trace_zero, mul_zero, Finset.sum_const_zero, add_zero] at htr
    rw [htr, mul_div_cancel_right₀ _ hd0]
  have hc_some : ∀ j, bas.repr X (some j) = (X * B.op j).trace / 2 := by
    intro j
    have htr := congrArg (fun M => (M * B.op j).trace) hexp
    rw [Matrix.sum_mul, Matrix.trace_sum, Fintype.sum_option] at htr
    simp only [e, Matrix.smul_mul, Matrix.one_mul, Matrix.trace_smul, smul_eq_mul,
      B.trace_zero, mul_zero, zero_add, B.ortho, mul_ite, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte] at htr
    rw [htr, mul_div_cancel_right₀ _ (by norm_num)]
  conv_lhs => rw [hexp, Fintype.sum_option]
  simp only [e, hc_none, hc_some]

/-- Single-qudit Bloch vector `r_{Υ_d}(ρ) ∈ ℝ^{d² - 1}` (Eq. (5)):
`r_j = √(d / (2 (d - 1))) Re Tr(ρ Υ_j)`. -/
def blochVec {d : ℕ} (B : TracelessHermBasis d) (ρ : MState (Fin d)) :
    Fin (d ^ 2 - 1) → ℝ :=
  fun j => Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) * (ρ.m * B.op j).trace.re

/-- Generalized Bloch expansion (Eq. (3)): `ρ = I/d + √((d-1)/(2d)) ∑_j r_j Υ_j`. -/
theorem bloch_expansion {d : ℕ} (hd : 2 ≤ d) (B : TracelessHermBasis d) (ρ : MState (Fin d)) :
    ρ.m = ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
      ∑ j : Fin (d ^ 2 - 1),
        (((Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) * blochVec B ρ j) : ℝ) : ℂ) • B.op j := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hcomp := B.basis_complete hd ρ.m
  rw [mstate_m_trace ρ] at hcomp
  conv_lhs => rw [hcomp]
  congr 1
  · simp [one_div]
  · refine Finset.sum_congr rfl fun j _ => ?_
    congr 1
    have him : (ρ.m * B.op j).trace.im = 0 :=
      trace_mul_hermitian_im_zero ρ.m (B.op j) (mstate_m_isHermitian ρ) (B.isHermitian j)
    have hC : (ρ.m * B.op j).trace = ((ρ.m * B.op j).trace.re : ℂ) :=
      Complex.ext rfl (by simpa using him)
    rw [hC, blochVec]
    have hsqrt : Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) *
        Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) = 1 / 2 := by
      rw [← Real.sqrt_mul (by positivity)]
      have hfrac : ((d : ℝ) - 1) / (2 * (d : ℝ)) * ((d : ℝ) / (2 * ((d : ℝ) - 1))) = (1 / 2) ^ 2 := by
        field_simp [hd_pos.ne', hd1_pos.ne']
      rw [hfrac, Real.sqrt_sq (by norm_num)]
    have hreal : Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) *
        (Real.sqrt ((d : ℝ) / (2 * ((d : ℝ) - 1))) * (ρ.m * B.op j).trace.re) =
        (ρ.m * B.op j).trace.re / 2 := by
      rw [← mul_assoc, hsqrt]; ring
    rw [hreal]
    push_cast; rfl

/-- Exact Hilbert–Schmidt inner product of two qudit states in terms of their Bloch vectors:
`Re Tr(ρ ρ') = 1/d + ((d - 1)/d) (r · r')`. -/
theorem trace_mul_eq_bloch_dot {d : ℕ} (hd : 2 ≤ d) (B : TracelessHermBasis d)
    (ρ ρ' : MState (Fin d)) :
    (ρ.m * ρ'.m).trace.re =
      1 / (d : ℝ) + (((d : ℝ) - 1) / (d : ℝ)) * (∑ j : Fin (d ^ 2 - 1), blochVec B ρ j * blochVec B ρ' j) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h1 := bloch_expansion hd B ρ
  have h2 := bloch_expansion hd B ρ'
  let c : ℝ := Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ)))
  have hc2 : c ^ 2 = ((d : ℝ) - 1) / (2 * (d : ℝ)) := Real.sq_sqrt (by positivity)
  have hmul : (ρ.m * ρ'.m).trace =
      ((1 / (d : ℝ) : ℝ) : ℂ) +
      ∑ j : Fin (d ^ 2 - 1), ((2 * c ^ 2 * (blochVec B ρ j * blochVec B ρ' j) : ℝ) : ℂ) := by
    conv_lhs => rw [h1, h2]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.trace_add, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.trace_sum, Matrix.smul_mul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Matrix.one_mul, Matrix.mul_one, Matrix.trace_one, Fintype.card_fin, B.trace_zero,
      B.ortho, mul_zero, Finset.sum_const_zero, add_zero, zero_add]
    congr 1
    · push_cast; field_simp [hd_pos.ne']
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hterm : ∀ x : Fin (d ^ 2 - 1),
          ((c * blochVec B ρ x : ℝ) : ℂ) *
            (((c * blochVec B ρ' j : ℝ) : ℂ) * if x = j then (2 : ℂ) else 0) =
          if x = j then ((2 * c ^ 2 * (blochVec B ρ j * blochVec B ρ' j) : ℝ) : ℂ) else 0 := by
        intro x
        split_ifs with h
        · subst h; push_cast; ring
        · simp
      trans ∑ x : Fin (d ^ 2 - 1),
          ((c * blochVec B ρ x : ℝ) : ℂ) *
            (((c * blochVec B ρ' j : ℝ) : ℂ) * if x = j then (2 : ℂ) else 0)
      · rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x _ => by dsimp only [c]; ring
      · simp_rw [hterm]
        simp
  have hre := congrArg Complex.re hmul
  simp only [Complex.add_re, Complex.ofReal_re, Complex.re_sum] at hre
  rw [hre, hc2]
  have h2c : 2 * (((d : ℝ) - 1) / (2 * (d : ℝ))) = ((d : ℝ) - 1) / (d : ℝ) := by
    field_simp [hd_pos.ne']
  simp_rw [h2c, ← Finset.mul_sum]

/-- Purity and Bloch-vector norm identity (Eq. (6)):
`‖r‖² = (d / (d - 1)) (Tr(ρ²) - 1/d) ≤ 1`, with equality iff `Tr(ρ²) = 1`. -/
theorem blochVec_normSq_eq {d : ℕ} (hd : 2 ≤ d) (B : TracelessHermBasis d) (ρ : MState (Fin d)) :
    (∑ j : Fin (d ^ 2 - 1), blochVec B ρ j ^ 2) =
      ((d : ℝ) / ((d : ℝ) - 1)) * ((ρ.m * ρ.m).trace.re - 1 / (d : ℝ)) ∧
    (∑ j : Fin (d ^ 2 - 1), blochVec B ρ j ^ 2) ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hdot := trace_mul_eq_bloch_dot hd B ρ ρ
  have hsq : ∑ j : Fin (d ^ 2 - 1), blochVec B ρ j * blochVec B ρ j =
      ∑ j : Fin (d ^ 2 - 1), blochVec B ρ j ^ 2 :=
    Finset.sum_congr rfl fun j _ => (sq _).symm
  rw [hsq] at hdot
  have heq : (∑ j : Fin (d ^ 2 - 1), blochVec B ρ j ^ 2) =
      ((d : ℝ) / ((d : ℝ) - 1)) * ((ρ.m * ρ.m).trace.re - 1 / (d : ℝ)) := by
    rw [hdot]
    field_simp [hd_pos.ne', hd1_pos.ne']
    ring
  have hpurity : (ρ.m * ρ.m).trace.re ≤ 1 := mstate_purity_le_one ρ
  refine ⟨heq, ?_⟩
  rw [heq]
  have : ((d : ℝ) / ((d : ℝ) - 1)) * (1 - 1 / (d : ℝ)) = 1 := by
    field_simp [hd_pos.ne', hd1_pos.ne']
  nlinarith [div_nonneg hd_pos.le hd1_pos.le]

/-- Bloch inner-product lower bound (Eq. (10)):
`r(ρ) · r(ρ') ≥ -1 / (d - 1)`, with equality iff `Tr(ρ ρ') = 0`. -/
theorem blochVec_dot_ge {d : ℕ} (hd : 2 ≤ d) (B : TracelessHermBasis d)
    (ρ ρ' : MState (Fin d)) :
    -(1 / ((d : ℝ) - 1)) ≤ ∑ j : Fin (d ^ 2 - 1), blochVec B ρ j * blochVec B ρ' j ∧
    ((∑ j : Fin (d ^ 2 - 1), blochVec B ρ j * blochVec B ρ' j = -(1 / ((d : ℝ) - 1))) ↔
      (ρ.m * ρ'.m).trace.re = 0) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have hdot := trace_mul_eq_bloch_dot hd B ρ ρ'
  have htr_nn : 0 ≤ (ρ.m * ρ'.m).trace.re := by
    let hH := mstate_m_isHermitian ρ
    have hre : (ρ.m * ρ'.m).trace.re =
        ∑ i : Fin d, hH.eigenvalues i *
          (star (unitaryCol hH.eigenvectorUnitary i) ⬝ᵥ
            ρ'.m.mulVec (unitaryCol hH.eigenvectorUnitary i)).re := by
      have hspec := isHermitian_spectral_mul hH
      have h1 : (ρ.m * ρ'.m).trace =
          (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            (hH.eigenvectorUnitary.1ᴴ * ρ'.m * hH.eigenvectorUnitary.1)).trace := by
        calc
          (ρ.m * ρ'.m).trace
            = ((hH.eigenvectorUnitary.1 * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
                hH.eigenvectorUnitary.1ᴴ) * ρ'.m).trace :=
              congrArg (fun M => (M * ρ'.m).trace) hspec
          _ = (hH.eigenvectorUnitary.1 * (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
                (hH.eigenvectorUnitary.1ᴴ * ρ'.m))).trace := by simp only [Matrix.mul_assoc]
          _ = ((Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
                (hH.eigenvectorUnitary.1ᴴ * ρ'.m)) * hH.eigenvectorUnitary.1).trace :=
              Matrix.trace_mul_comm _ _
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [h1]
      simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul, Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
      congr 1
      apply congrArg Complex.re
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, dotProduct, Matrix.mulVec,
        Pi.star_apply, unitaryCol, Finset.mul_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    rw [hre]
    refine Finset.sum_nonneg fun i _ => mul_nonneg (ρ.psd.eigenvalues_nonneg i) ?_
    have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ'.psd).2
      (unitaryCol hH.eigenvectorUnitary i)
    exact (Complex.nonneg_iff.mp hq).1
  constructor
  · have h1 : -(1 / (d : ℝ)) ≤ (((d : ℝ) - 1) / (d : ℝ)) *
        (∑ j : Fin (d ^ 2 - 1), blochVec B ρ j * blochVec B ρ' j) := by linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (div_nonneg hd_pos.le hd1_pos.le)
    have hL : (d : ℝ) / ((d : ℝ) - 1) * (-(1 / (d : ℝ))) = -(1 / ((d : ℝ) - 1)) := by
      field_simp [hd_pos.ne', hd1_pos.ne']
    have hR : (d : ℝ) / ((d : ℝ) - 1) * ((((d : ℝ) - 1) / (d : ℝ)) *
        (∑ j : Fin (d ^ 2 - 1), blochVec B ρ j * blochVec B ρ' j)) =
        ∑ j : Fin (d ^ 2 - 1), blochVec B ρ j * blochVec B ρ' j := by
      field_simp [hd_pos.ne', hd1_pos.ne']
    linarith
  · constructor
    · intro heq
      rw [hdot, heq]
      field_simp [hd_pos.ne', hd1_pos.ne']; ring
    · intro h0
      rw [h0] at hdot
      have : (((d : ℝ) - 1) / (d : ℝ)) *
          (∑ j : Fin (d ^ 2 - 1), blochVec B ρ j * blochVec B ρ' j) = -(1 / (d : ℝ)) := by
        linarith
      have hmul := congrArg (fun x => ((d : ℝ) / ((d : ℝ) - 1)) * x) this
      have hL : (d : ℝ) / ((d : ℝ) - 1) * ((((d : ℝ) - 1) / (d : ℝ)) *
          (∑ j : Fin (d ^ 2 - 1), blochVec B ρ j * blochVec B ρ' j)) =
          ∑ j : Fin (d ^ 2 - 1), blochVec B ρ j * blochVec B ρ' j := by
        field_simp [hd_pos.ne', hd1_pos.ne']
      have hR : (d : ℝ) / ((d : ℝ) - 1) * -(1 / (d : ℝ)) = -(1 / ((d : ℝ) - 1)) := by
        field_simp [hd_pos.ne', hd1_pos.ne']
      linarith

/-- Simplex Bloch vectors `y_k(U) = blochVec B |u_k⟩⟨u_k|` for an orthonormal basis `U ∈ U(d)`. -/
def basisBlochVec {d : ℕ} (B : TracelessHermBasis d) (U : Matrix.unitaryGroup (Fin d) ℂ)
    (k : Fin d) : Fin (d ^ 2 - 1) → ℝ :=
  blochVec B (unitaryColState U k)

/-- **Proposition 1 (Sec. 2, Eqs. (11)–(13) & Sec. 3, Eqs. (37)–(38))**:
For every orthonormal basis `U ∈ U(d)` (`d ≥ 2`), the Bloch vectors `y_k = basisBlochVec B U k`
form a regular `(d - 1)`-simplex in `ℝ^{d² - 1}`:
`∑_k y_k = 0`, `‖y_k‖² = 1`, `y_{k₁} · y_{k₂} = -1/(d - 1)` for `k₁ ≠ k₂`, and
`y_k · Υ_d = √(2 d / (d - 1)) (|u_k⟩⟨u_k| - I_d / d)` (so `‖(y_k · Υ_d)^{(-)}‖₀ = √(2/(d(d - 1)))`). -/
theorem proposition1_basis_simplex {d : ℕ} (hd : 2 ≤ d) (B : TracelessHermBasis d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (∀ j : Fin (d ^ 2 - 1), ∑ k : Fin d, basisBlochVec B U k j = 0) ∧
    (∀ k : Fin d, ∑ j : Fin (d ^ 2 - 1), basisBlochVec B U k j ^ 2 = 1) ∧
    (∀ k₁ k₂ : Fin d, k₁ ≠ k₂ →
      ∑ j : Fin (d ^ 2 - 1), basisBlochVec B U k₁ j * basisBlochVec B U k₂ j =
        -(1 / ((d : ℝ) - 1))) ∧
    (∀ k : Fin d,
      (∑ j : Fin (d ^ 2 - 1), (basisBlochVec B U k j : ℂ) • B.op j) =
        ((Real.sqrt (2 * (d : ℝ) / ((d : ℝ) - 1)) : ℝ) : ℂ) •
          (vecProj (unitaryCol U k) - ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ))) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro j
    have htr : ∑ k : Fin d, ((unitaryColState U k).m * B.op j).trace.re = 0 := by
      have hC : ∑ k : Fin d, ((unitaryColState U k).m * B.op j).trace = 0 := by
        rw [← Matrix.trace_sum, ← Matrix.sum_mul]
        change ((∑ k : Fin d, vecProj (unitaryCol U k)) * B.op j).trace = 0
        rw [unitaryCol_proj_sum, Matrix.one_mul, B.trace_zero]
      have hre := congrArg Complex.re hC
      simpa [Complex.re_sum] using hre
    simp only [basisBlochVec, blochVec, ← Finset.mul_sum, htr, mul_zero]
  · intro k
    have hnorm := (blochVec_normSq_eq hd B (unitaryColState U k)).1
    have hpure : ((unitaryColState U k).m * (unitaryColState U k).m).trace.re = 1 := by
      change (vecProj (unitaryCol U k) * vecProj (unitaryCol U k)).trace.re = 1
      rw [unitaryCol_proj_mul, ite_eq_left rfl, unitaryCol_proj_trace]; simp
    rw [basisBlochVec, hnorm, hpure]
    field_simp [hd_pos.ne', hd1_pos.ne']
  · intro k₁ k₂ hne
    have htr0 : ((unitaryColState U k₁).m * (unitaryColState U k₂).m).trace.re = 0 := by
      change (vecProj (unitaryCol U k₁) * vecProj (unitaryCol U k₂)).trace.re = 0
      rw [unitaryCol_proj_mul, ite_eq_right hne, Matrix.trace_zero]; simp
    exact (blochVec_dot_ge hd B (unitaryColState U k₁) (unitaryColState U k₂)).2.mpr htr0
  · intro k
    have hexp := bloch_expansion hd B (unitaryColState U k)
    change vecProj (unitaryCol U k) = _ at hexp
    have hsub : vecProj (unitaryCol U k) - ((1 / (d : ℝ) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        ((Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) : ℝ) : ℂ) •
          (∑ j : Fin (d ^ 2 - 1), (basisBlochVec B U k j : ℂ) • B.op j) := by
      rw [hexp, add_sub_cancel_left, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_smul]; push_cast; rfl
    have hinv : Real.sqrt (2 * (d : ℝ) / ((d : ℝ) - 1)) *
        Real.sqrt (((d : ℝ) - 1) / (2 * (d : ℝ))) = 1 := by
      rw [← Real.sqrt_mul (by positivity)]
      have h1 : 2 * (d : ℝ) / ((d : ℝ) - 1) * (((d : ℝ) - 1) / (2 * (d : ℝ))) = 1 := by
        field_simp [hd_pos.ne', hd1_pos.ne']
      rw [h1, Real.sqrt_one]
    rw [hsub, smul_smul, ← Complex.ofReal_mul, hinv, Complex.ofReal_one, one_smul]

/-! ## Section 4: Two-qudit generalized Pauli representation (Sec. 2, Eqs. (14)–(23)) -/

/-- Reduced Bloch vector `r₁(ρ) ∈ ℝ^{d₁² - 1}` of `ρ₁ = Tr₂(ρ)` (Eq. (16)). -/
def blochVec1 {d₁ d₂ : ℕ} (B₁ : TracelessHermBasis d₁) (ρ : MState (Fin d₁ × Fin d₂)) :
    Fin (d₁ ^ 2 - 1) → ℝ :=
  blochVec B₁ ρ.traceRight

/-- Reduced Bloch vector `r₂(ρ) ∈ ℝ^{d₂² - 1}` of `ρ₂ = Tr₁(ρ)` (Eq. (17)). -/
def blochVec2 {d₁ d₂ : ℕ} (B₂ : TracelessHermBasis d₂) (ρ : MState (Fin d₁ × Fin d₂)) :
    Fin (d₂ ^ 2 - 1) → ℝ :=
  blochVec B₂ ρ.traceLeft

/-- Two-qudit real correlation matrix `T_ρ^{(ij)} = Re Tr(ρ (Υ₁^{(i)} ⊗ Υ₂^{(j)}))` (Eq. (19)). -/
def corrMat {d₁ d₂ : ℕ} (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) : Matrix (Fin (d₁ ^ 2 - 1)) (Fin (d₂ ^ 2 - 1)) ℝ :=
  Matrix.of fun i j => (ρ.m * (B₁.op i ⊗ₖ B₂.op j)).trace.re

lemma trace_mul_kron_one_right {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (A : Matrix (Fin d₁) (Fin d₁) ℂ) :
    (ρ.m * (A ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))).trace = (ρ.traceRight.m * A).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, traceRight_m_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ j : Fin d₂, ∑ b : Fin d₁, ∑ j₂ : Fin d₂,
      ρ.m (a, j) (b, j₂) * (A b a * if j₂ = j then 1 else 0) =
      ∑ b : Fin d₁, ρ.m (a, j) (b, j) * A b a := by
    intro j
    refine Finset.sum_congr rfl fun b _ => ?_
    have hstep : ∀ j₂ : Fin d₂,
        ρ.m (a, j) (b, j₂) * (A b a * if j₂ = j then 1 else 0) =
        if j₂ = j then ρ.m (a, j) (b, j₂) * A b a else 0 := by
      intro j₂; split_ifs with h <;> simp [h]
    simp_rw [hstep]; simp
  simp_rw [h1]
  exact Finset.sum_comm

lemma trace_mul_one_kron_left {d₁ d₂ : ℕ} (ρ : MState (Fin d₁ × Fin d₂))
    (B : Matrix (Fin d₂) (Fin d₂) ℂ) :
    (ρ.m * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B)).trace = (ρ.traceLeft.m * B).trace := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    Matrix.kroneckerMap_apply, Matrix.one_apply, traceLeft_m_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have h1 : ∀ i : Fin d₁, ∑ i₂ : Fin d₁, ∑ b : Fin d₂,
      ρ.m (i, a) (i₂, b) * ((if i₂ = i then 1 else 0) * B b a) =
      ∑ b : Fin d₂, ρ.m (i, a) (i, b) * B b a := by
    intro i
    have hstep : ∀ i₂ : Fin d₁, ∑ b : Fin d₂,
        ρ.m (i, a) (i₂, b) * ((if i₂ = i then 1 else 0) * B b a) =
        if i₂ = i then ∑ b : Fin d₂, ρ.m (i, a) (i₂, b) * B b a else 0 := by
      intro i₂; split_ifs with h <;> simp [h]
    simp_rw [hstep]; simp
  simp_rw [h1]
  exact Finset.sum_comm

lemma blochVec1_eq_trace_kron {d₁ d₂ : ℕ} (B₁ : TracelessHermBasis d₁)
    (ρ : MState (Fin d₁ × Fin d₂)) (i : Fin (d₁ ^ 2 - 1)) :
    blochVec1 B₁ ρ i =
      Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) *
        (ρ.m * (B₁.op i ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))).trace.re := by
  unfold blochVec1 blochVec
  rw [trace_mul_kron_one_right]

lemma blochVec2_eq_trace_kron {d₁ d₂ : ℕ} (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) (j : Fin (d₂ ^ 2 - 1)) :
    blochVec2 B₂ ρ j =
      Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) *
        (ρ.m * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B₂.op j)).trace.re := by
  unfold blochVec2 blochVec
  rw [trace_mul_one_kron_left]

/-- Generalized Pauli representation of a two-qudit state (Eq. (14)):
`ρ = (I₁ ⊗ I₂)/(d₁ d₂) + √((d₁-1)/(2 d₁)) (r₁ · Υ₁) ⊗ (I₂/d₂)
     + √((d₂-1)/(2 d₂)) (I₁/d₁) ⊗ (r₂ · Υ₂) + (1/4) ∑_{i,j} T_{ij} Υ₁^{(i)} ⊗ Υ₂^{(j)}`. -/
theorem twoQudit_pauli_expansion {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) :
    ρ.m =
      ((1 / ((d₁ : ℝ) * (d₂ : ℝ)) : ℝ) : ℂ) •
        ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) +
      ∑ i : Fin (d₁ ^ 2 - 1),
        (((Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) / (d₂ : ℝ) * blochVec1 B₁ ρ i) : ℝ) : ℂ) •
          (B₁.op i ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) +
      ∑ j : Fin (d₂ ^ 2 - 1),
        (((Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) / (d₁ : ℝ) * blochVec2 B₂ ρ j) : ℝ) : ℂ) •
          ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B₂.op j) +
      ∑ i : Fin (d₁ ^ 2 - 1), ∑ j : Fin (d₂ ^ 2 - 1),
        (((corrMat B₁ B₂ ρ i j / 4) : ℝ) : ℂ) • (B₁.op i ⊗ₖ B₂.op j) := by
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  have hd₁1_pos : (0 : ℝ) < (d₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
    linarith
  have hd₂1_pos : (0 : ℝ) < (d₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
    linarith
  let e₁ : Option (Fin (d₁ ^ 2 - 1)) → Matrix (Fin d₁) (Fin d₁) ℂ
    | none => 1 | some i => B₁.op i
  let e₂ : Option (Fin (d₂ ^ 2 - 1)) → Matrix (Fin d₂) (Fin d₂) ℂ
    | none => 1 | some j => B₂.op j
  let norm₁ : Option (Fin (d₁ ^ 2 - 1)) → ℂ
    | none => (d₁ : ℂ) | some _ => 2
  let norm₂ : Option (Fin (d₂ ^ 2 - 1)) → ℂ
    | none => (d₂ : ℂ) | some _ => 2
  have hortho₁ : ∀ a b, (e₁ a * e₁ b).trace = if a = b then norm₁ a else 0 := by
    intro a b
    cases a <;> cases b <;>
      simp [e₁, norm₁, Matrix.trace_one, B₁.trace_zero, B₁.ortho]
  have hortho₂ : ∀ a b, (e₂ a * e₂ b).trace = if a = b then norm₂ a else 0 := by
    intro a b
    cases a <;> cases b <;>
      simp [e₂, norm₂, Matrix.trace_one, B₂.trace_zero, B₂.ortho]
  have hnorm₁_ne : ∀ a, norm₁ a ≠ 0 := by
    intro a; cases a
    · exact Nat.cast_ne_zero.mpr (by omega)
    · norm_num [norm₁]
  have hnorm₂_ne : ∀ b, norm₂ b ≠ 0 := by
    intro b; cases b
    · exact Nat.cast_ne_zero.mpr (by omega)
    · norm_num [norm₂]
  let E : Option (Fin (d₁ ^ 2 - 1)) × Option (Fin (d₂ ^ 2 - 1)) →
      Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ := fun p => e₁ p.1 ⊗ₖ e₂ p.2
  have horthoE : ∀ p q, (E p * E q).trace = if p = q then norm₁ p.1 * norm₂ p.2 else 0 := by
    intro ⟨a₁, a₂⟩ ⟨b₁, b₂⟩
    dsimp only [E]
    rw [← Matrix.mul_kronecker_mul, Matrix.trace_kronecker, hortho₁, hortho₂]
    by_cases h1 : a₁ = b₁ <;> by_cases h2 : a₂ = b₂ <;> simp [h1, h2]
  have hli : LinearIndependent ℂ E := by
    rw [Fintype.linearIndependent_iff]
    intro g hg p
    have htr := congrArg (fun M => (M * E p).trace) hg
    simp only [Matrix.zero_mul, Matrix.trace_zero, Matrix.sum_mul, Matrix.trace_sum,
      Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, horthoE, mul_ite, mul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
    exact (mul_eq_zero.mp htr).resolve_right (mul_ne_zero (hnorm₁_ne p.1) (hnorm₂_ne p.2))
  have hcard : Fintype.card (Option (Fin (d₁ ^ 2 - 1)) × Option (Fin (d₂ ^ 2 - 1))) =
      Module.finrank ℂ (Matrix (Fin d₁ × Fin d₂) (Fin d₁ × Fin d₂) ℂ) := by
    simp only [Fintype.card_prod, Fintype.card_option, Fintype.card_fin, Module.finrank_matrix,
      Module.finrank_self, mul_one]
    have h1 : 1 ≤ d₁ ^ 2 := by nlinarith
    have h2 : 1 ≤ d₂ ^ 2 := by nlinarith
    have h1' : d₁ ^ 2 - 1 + 1 = d₁ ^ 2 := by omega
    have h2' : d₂ ^ 2 - 1 + 1 = d₂ ^ 2 := by omega
    rw [h1', h2']; ring
  have hspan : Submodule.span ℂ (Set.range E) = ⊤ :=
    hli.span_eq_top_of_card_eq_finrank hcard
  let bas := Module.Basis.mk hli (by rw [hspan])
  have hexp : ρ.m = ∑ p, bas.repr ρ.m p • E p := by
    simpa [bas] using (bas.sum_repr ρ.m).symm
  have hcoeff : ∀ p, bas.repr ρ.m p = (ρ.m * E p).trace / (norm₁ p.1 * norm₂ p.2) := by
    intro p
    have htr := congrArg (fun M => (M * E p).trace) hexp
    simp only [Matrix.sum_mul, Matrix.trace_sum, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul,
      horthoE, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at htr
    rw [htr, mul_div_cancel_right₀ _ (mul_ne_zero (hnorm₁_ne p.1) (hnorm₂_ne p.2))]
  have hE_herm : ∀ p, (E p).IsHermitian := by
    intro ⟨a, b⟩
    dsimp only [E]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker]
    cases a <;> cases b <;> simp [e₁, e₂, (B₁.isHermitian _).eq, (B₂.isHermitian _).eq]
  have htr_real : ∀ p, (ρ.m * E p).trace = ((ρ.m * E p).trace.re : ℂ) := fun p =>
    Complex.ext rfl (by simpa using trace_mul_hermitian_im_zero ρ.m (E p) (mstate_m_isHermitian ρ) (hE_herm p))
  have hsqrt₁ : Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) *
      Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) = 1 / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hfrac : ((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ)) * ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) = (1 / 2) ^ 2 := by
      field_simp [hd₁_pos.ne', hd₁1_pos.ne']
    rw [hfrac, Real.sqrt_sq (by norm_num)]
  have hsqrt₂ : Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) *
      Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) = 1 / 2 := by
    rw [← Real.sqrt_mul (by positivity)]
    have hfrac : ((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ)) * ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) = (1 / 2) ^ 2 := by
      field_simp [hd₂_pos.ne', hd₂1_pos.ne']
    rw [hfrac, Real.sqrt_sq (by norm_num)]
  have hsplit_sum : ρ.m =
      bas.repr ρ.m (none, none) • E (none, none) +
      (∑ i : Fin (d₁ ^ 2 - 1), bas.repr ρ.m (some i, none) • E (some i, none)) +
      (∑ j : Fin (d₂ ^ 2 - 1), bas.repr ρ.m (none, some j) • E (none, some j)) +
      (∑ i : Fin (d₁ ^ 2 - 1), ∑ j : Fin (d₂ ^ 2 - 1), bas.repr ρ.m (some i, some j) • E (some i, some j)) := by
    conv_lhs => rw [hexp, Fintype.sum_prod_type]
    rw [Fintype.sum_option]
    simp_rw [Fintype.sum_option, Finset.sum_add_distrib]
    abel
  rw [hsplit_sum]
  simp_rw [hcoeff]
  have hc_none_none : (ρ.m * E (none, none)).trace / (norm₁ none * norm₂ none) =
      ((1 / ((d₁ : ℝ) * (d₂ : ℝ)) : ℝ) : ℂ) := by
    simp only [E, e₁, e₂, norm₁, norm₂, Matrix.one_kronecker_one, Matrix.mul_one, mstate_m_trace]
    push_cast; rfl
  have hc_some_none : ∀ i : Fin (d₁ ^ 2 - 1),
      (ρ.m * E (some i, none)).trace / (norm₁ (some i) * norm₂ none) =
        (((Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) / (d₂ : ℝ) * blochVec1 B₁ ρ i) : ℝ) : ℂ) := by
    intro i
    have hreal := htr_real (some i, none)
    dsimp only [E, e₁, e₂, norm₁, norm₂] at hreal ⊢
    rw [blochVec1_eq_trace_kron]
    conv_lhs => rw [hreal]
    have hR : Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) / (d₂ : ℝ) *
        (Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) *
          (ρ.m * (B₁.op i ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))).trace.re) =
        (ρ.m * (B₁.op i ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))).trace.re / (2 * (d₂ : ℝ)) := by
      have : Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) / (d₂ : ℝ) *
          Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) = 1 / (2 * (d₂ : ℝ)) := by
        calc
          _ = (Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) *
                Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1)))) / (d₂ : ℝ) := by ring
          _ = (1 / 2) / (d₂ : ℝ) := by rw [hsqrt₁]
          _ = 1 / (2 * (d₂ : ℝ)) := by ring
      linear_combination (ρ.m * (B₁.op i ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))).trace.re * this
    rw [hR]
    push_cast; rfl
  have hc_none_some : ∀ j : Fin (d₂ ^ 2 - 1),
      (ρ.m * E (none, some j)).trace / (norm₁ none * norm₂ (some j)) =
        (((Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) / (d₁ : ℝ) * blochVec2 B₂ ρ j) : ℝ) : ℂ) := by
    intro j
    have hreal := htr_real (none, some j)
    dsimp only [E, e₁, e₂, norm₁, norm₂] at hreal ⊢
    rw [blochVec2_eq_trace_kron]
    conv_lhs => rw [hreal]
    have hR : Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) / (d₁ : ℝ) *
        (Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) *
          (ρ.m * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B₂.op j)).trace.re) =
        (ρ.m * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B₂.op j)).trace.re / ((d₁ : ℝ) * 2) := by
      have : Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) / (d₁ : ℝ) *
          Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) = 1 / ((d₁ : ℝ) * 2) := by
        calc
          _ = (Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) *
                Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1)))) / (d₁ : ℝ) := by ring
          _ = (1 / 2) / (d₁ : ℝ) := by rw [hsqrt₂]
          _ = 1 / ((d₁ : ℝ) * 2) := by ring
      linear_combination (ρ.m * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B₂.op j)).trace.re * this
    rw [hR]
    push_cast; rfl
  have hc_some_some : ∀ (i : Fin (d₁ ^ 2 - 1)) (j : Fin (d₂ ^ 2 - 1)),
      (ρ.m * E (some i, some j)).trace / (norm₁ (some i) * norm₂ (some j)) =
        (((corrMat B₁ B₂ ρ i j / 4) : ℝ) : ℂ) := by
    intro i j
    rw [htr_real (some i, some j)]
    simp only [E, e₁, e₂, norm₁, norm₂, corrMat, Matrix.of_apply]
    push_cast; norm_num
  simp_rw [hc_none_none, hc_some_none, hc_none_some, hc_some_some]
  rfl

/-- Reduced-state purity identity (Eq. (18)) and joint purity identity / bound (Eqs. (21)–(22)):
1. `Tr(ρ₁²) = 1/d₁ + ((d₁ - 1)/d₁) ‖r₁‖²` and `Tr(ρ₂²) = 1/d₂ + ((d₂ - 1)/d₂) ‖r₂‖²`;
2. `Tr(ρ²) = 1/(d₁ d₂) + ((d₁ - 1)/(d₁ d₂)) ‖r₁‖² + ((d₂ - 1)/(d₁ d₂)) ‖r₂‖² + (1/4) Tr(Tᵀ T)`;
3. `((d₁ - 1)/(d₁ d₂)) ‖r₁‖² + ((d₂ - 1)/(d₁ d₂)) ‖r₂‖² + (1/4) Tr(Tᵀ T) ≤ (d₁ d₂ - 1)/(d₁ d₂)`. -/
theorem twoQudit_purity_identities {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) :
    (ρ.traceRight.m * ρ.traceRight.m).trace.re =
      1 / (d₁ : ℝ) + (((d₁ : ℝ) - 1) / (d₁ : ℝ)) * (∑ i, blochVec1 B₁ ρ i ^ 2) ∧
    (ρ.traceLeft.m * ρ.traceLeft.m).trace.re =
      1 / (d₂ : ℝ) + (((d₂ : ℝ) - 1) / (d₂ : ℝ)) * (∑ j, blochVec2 B₂ ρ j ^ 2) ∧
    hsNormSq ρ.m =
      1 / ((d₁ : ℝ) * (d₂ : ℝ)) +
      (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ i, blochVec1 B₁ ρ i ^ 2) +
      (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ j, blochVec2 B₂ ρ j ^ 2) +
      (1 / 4) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace ∧
    (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ i, blochVec1 B₁ ρ i ^ 2) +
      (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ j, blochVec2 B₂ ρ j ^ 2) +
      (1 / 4) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace ≤
        ((d₁ : ℝ) * (d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  have hd₁1_pos : (0 : ℝ) < (d₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
    linarith
  have hd₂1_pos : (0 : ℝ) < (d₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
    linarith
  have h1 : (ρ.traceRight.m * ρ.traceRight.m).trace.re =
      1 / (d₁ : ℝ) + (((d₁ : ℝ) - 1) / (d₁ : ℝ)) * (∑ i, blochVec1 B₁ ρ i ^ 2) := by
    have ht := trace_mul_eq_bloch_dot hd₁ B₁ ρ.traceRight ρ.traceRight
    have hsq : ∑ i, blochVec B₁ ρ.traceRight i * blochVec B₁ ρ.traceRight i =
        ∑ i, blochVec1 B₁ ρ i ^ 2 := Finset.sum_congr rfl fun i _ => (sq _).symm
    rwa [hsq] at ht
  have h2 : (ρ.traceLeft.m * ρ.traceLeft.m).trace.re =
      1 / (d₂ : ℝ) + (((d₂ : ℝ) - 1) / (d₂ : ℝ)) * (∑ j, blochVec2 B₂ ρ j ^ 2) := by
    have ht := trace_mul_eq_bloch_dot hd₂ B₂ ρ.traceLeft ρ.traceLeft
    have hsq : ∑ j, blochVec B₂ ρ.traceLeft j * blochVec B₂ ρ.traceLeft j =
        ∑ j, blochVec2 B₂ ρ j ^ 2 := Finset.sum_congr rfl fun j _ => (sq _).symm
    rwa [hsq] at ht
  have hexp := twoQudit_pauli_expansion hd₁ hd₂ B₁ B₂ ρ
  have htr_sq : (ρ.m * ρ.m).trace.re =
      1 / ((d₁ : ℝ) * (d₂ : ℝ)) +
      (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ i, blochVec1 B₁ ρ i ^ 2) +
      (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ j, blochVec2 B₂ ρ j ^ 2) +
      (1 / 4) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace := by
    have htrC : (ρ.m * ρ.m).trace =
        ((1 / ((d₁ : ℝ) * (d₂ : ℝ)) : ℝ) : ℂ) * ρ.m.trace +
        ∑ i, (((Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) / (d₂ : ℝ) * blochVec1 B₁ ρ i) : ℝ) : ℂ) *
          (ρ.m * (B₁.op i ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))).trace +
        ∑ j, (((Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) / (d₁ : ℝ) * blochVec2 B₂ ρ j) : ℝ) : ℂ) *
          (ρ.m * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B₂.op j)).trace +
        ∑ i, ∑ j, (((corrMat B₁ B₂ ρ i j / 4) : ℝ) : ℂ) *
          (ρ.m * (B₁.op i ⊗ₖ B₂.op j)).trace := by
      calc
        (ρ.m * ρ.m).trace
          = (ρ.m * (
              ((1 / ((d₁ : ℝ) * (d₂ : ℝ)) : ℝ) : ℂ) •
                ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) +
              ∑ i : Fin (d₁ ^ 2 - 1),
                (((Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) / (d₂ : ℝ) * blochVec1 B₁ ρ i) : ℝ) : ℂ) •
                  (B₁.op i ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ)) +
              ∑ j : Fin (d₂ ^ 2 - 1),
                (((Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) / (d₁ : ℝ) * blochVec2 B₂ ρ j) : ℝ) : ℂ) •
                  ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B₂.op j) +
              ∑ i : Fin (d₁ ^ 2 - 1), ∑ j : Fin (d₂ ^ 2 - 1),
                (((corrMat B₁ B₂ ρ i j / 4) : ℝ) : ℂ) • (B₁.op i ⊗ₖ B₂.op j))).trace := by
            rw [← hexp]
        _ = _ := by
            simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum,
              Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.one_kronecker_one,
              Matrix.mul_one]
    have hre := congrArg Complex.re htrC
    rw [mstate_m_trace ρ] at hre
    simp only [Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, mul_one] at hre
    rw [hre]
    have hterm1 : ∑ i, Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) / (d₂ : ℝ) * blochVec1 B₁ ρ i *
        (ρ.m * (B₁.op i ⊗ₖ (1 : Matrix (Fin d₂) (Fin d₂) ℂ))).trace.re =
        (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ i, blochVec1 B₁ ρ i ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hb := blochVec1_eq_trace_kron B₁ ρ i
      have hsq : Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) / (d₂ : ℝ) =
          (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) := by
        have hmul : Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) *
            Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) = 1 / 2 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : ((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ)) * ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) = (1 / 2) ^ 2 := by
            field_simp [hd₁_pos.ne', hd₁1_pos.ne']
          rw [this, Real.sqrt_sq (by norm_num)]
        have hsq2 : Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) *
            Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) = (d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1)) :=
          Real.mul_self_sqrt (by positivity)
        have hne : Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity)).ne'
        apply mul_right_cancel₀ hne
        calc
          Real.sqrt (((d₁ : ℝ) - 1) / (2 * (d₁ : ℝ))) / (d₂ : ℝ) *
              Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1)))
            = (1 / 2) / (d₂ : ℝ) := by linear_combination hmul / (d₂ : ℝ)
          _ = (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) := by
              field_simp [hd₁_pos.ne', hd₂_pos.ne', hd₁1_pos.ne']
          _ = (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) *
                Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) *
                Real.sqrt ((d₁ : ℝ) / (2 * ((d₁ : ℝ) - 1))) := by rw [mul_assoc, hsq2]
      rw [hsq]
      linear_combination -(((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * blochVec1 B₁ ρ i * hb
    have hterm2 : ∑ j, Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) / (d₁ : ℝ) * blochVec2 B₂ ρ j *
        (ρ.m * ((1 : Matrix (Fin d₁) (Fin d₁) ℂ) ⊗ₖ B₂.op j)).trace.re =
        (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ j, blochVec2 B₂ ρ j ^ 2) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hb := blochVec2_eq_trace_kron B₂ ρ j
      have hsq : Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) / (d₁ : ℝ) =
          (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) := by
        have hmul : Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) *
            Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) = 1 / 2 := by
          rw [← Real.sqrt_mul (by positivity)]
          have : ((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ)) * ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) = (1 / 2) ^ 2 := by
            field_simp [hd₂_pos.ne', hd₂1_pos.ne']
          rw [this, Real.sqrt_sq (by norm_num)]
        have hsq2 : Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) *
            Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) = (d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1)) :=
          Real.mul_self_sqrt (by positivity)
        have hne : Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) ≠ 0 :=
          (Real.sqrt_pos.mpr (by positivity)).ne'
        apply mul_right_cancel₀ hne
        calc
          Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) / (d₁ : ℝ) *
              Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1)))
            = (1 / 2) / (d₁ : ℝ) := by linear_combination hmul / (d₁ : ℝ)
          _ = (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) := by
              field_simp [hd₁_pos.ne', hd₂_pos.ne', hd₂1_pos.ne']
          _ = (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) *
                Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) *
                Real.sqrt ((d₂ : ℝ) / (2 * ((d₂ : ℝ) - 1))) := by rw [mul_assoc, hsq2]
      rw [hsq]
      linear_combination -(((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * blochVec2 B₂ ρ j * hb
    have hterm3 : ∑ i, ∑ j, corrMat B₁ B₂ ρ i j / 4 * (ρ.m * (B₁.op i ⊗ₖ B₂.op j)).trace.re =
        (1 / 4) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
        Finset.mul_sum]
      conv_rhs => rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      change corrMat B₁ B₂ ρ i j / 4 * corrMat B₁ B₂ ρ i j =
        1 / 4 * (corrMat B₁ B₂ ρ i j * corrMat B₁ B₂ ρ i j)
      ring
    rw [hterm1, hterm2, hterm3]
  have hhs : hsNormSq ρ.m = (ρ.m * ρ.m).trace.re :=
    hsNormSq_eq_trace_sq_of_hermitian ρ.m (mstate_m_isHermitian ρ)
  have hpurity1 : hsNormSq ρ.m ≤ 1 := by
    rw [hhs]; exact mstate_purity_le_one ρ
  refine ⟨h1, h2, by rw [hhs, htr_sq], ?_⟩
  rw [hhs, htr_sq] at hpurity1
  have : 1 - 1 / ((d₁ : ℝ) * (d₂ : ℝ)) = ((d₁ : ℝ) * (d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ)) := by
    field_simp [hd₁_pos.ne', hd₂_pos.ne']
  linarith

/-- Equal-dimension purity bound Eq. (23): for `d₁ = d₂ = d ≥ 2`,
`‖r₁‖² + ‖r₂‖² + (d² / (4 (d - 1))) Tr(Tᵀ T) ≤ d + 1`. -/
theorem twoQudit_equalDim_purity_bound {d : ℕ} (hd : 2 ≤ d) (B₁ B₂ : TracelessHermBasis d)
    (ρ : MState (Fin d × Fin d)) :
    (∑ i, blochVec1 B₁ ρ i ^ 2) + (∑ j, blochVec2 B₂ ρ j ^ 2) +
      ((d : ℝ) ^ 2 / (4 * ((d : ℝ) - 1))) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace ≤
        (d : ℝ) + 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  have h22 := (twoQudit_purity_identities hd hd B₁ B₂ ρ).2.2.2
  have hmul := mul_le_mul_of_nonneg_left h22 (div_nonneg (sq_nonneg (d : ℝ)) hd1_pos.le)
  have hL : (d : ℝ) ^ 2 / ((d : ℝ) - 1) *
      ((((d : ℝ) - 1) / ((d : ℝ) * (d : ℝ))) * (∑ i, blochVec1 B₁ ρ i ^ 2) +
       (((d : ℝ) - 1) / ((d : ℝ) * (d : ℝ))) * (∑ j, blochVec2 B₂ ρ j ^ 2) +
       (1 / 4) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace) =
      (∑ i, blochVec1 B₁ ρ i ^ 2) + (∑ j, blochVec2 B₂ ρ j ^ 2) +
        ((d : ℝ) ^ 2 / (4 * ((d : ℝ) - 1))) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace := by
    field_simp [hd_pos.ne', hd1_pos.ne']
  have hR : (d : ℝ) ^ 2 / ((d : ℝ) - 1) * (((d : ℝ) * (d : ℝ) - 1) / ((d : ℝ) * (d : ℝ))) =
      (d : ℝ) + 1 := by
    field_simp [hd_pos.ne', hd1_pos.ne']; ring
  linarith

/-! ## Section 5: Lemma 1, Proposition 2, Ky Fan bound, and Theorem 1 (valid parts) -/

/-- Orthogonal projection `Π_{Ω_{Υ_{d₂}}} = ((d₂ - 1)/d₂) ∑_k |y_k⟩⟨y_k|` on `ℝ^{d₂² - 1}` (Eq. (44)). -/
def blochSimplexProj {d : ℕ} (B : TracelessHermBasis d) (U : Matrix.unitaryGroup (Fin d) ℂ) :
    Matrix (Fin (d ^ 2 - 1)) (Fin (d ^ 2 - 1)) ℝ :=
  (((d : ℝ) - 1) / (d : ℝ)) •
    ∑ k : Fin d, Matrix.vecMulVec (basisBlochVec B U k) (basisBlochVec B U k)

/-- **Lemma 1 (Sec. 3 & Appendix A, Eqs. (A1)–(A2))**:
For every `d ≥ 2`, basis `B : TracelessHermBasis d`, and unitary `U ∈ U(d)`, `Π_{Ω(U)}` is
symmetric, idempotent (`Π² = Π`), positive semidefinite, satisfies `Π y_m = y_m` for every
basis Bloch vector `y_m`, and has trace `Tr(Π) = d - 1` (hence rank `d - 1`). -/
theorem lemma1_blochSimplexProj_isProj {d : ℕ} (hd : 2 ≤ d) (B : TracelessHermBasis d)
    (U : Matrix.unitaryGroup (Fin d) ℂ) :
    (blochSimplexProj B U).IsHermitian ∧
    blochSimplexProj B U * blochSimplexProj B U = blochSimplexProj B U ∧
    (blochSimplexProj B U).PosSemidef ∧
    (blochSimplexProj B U).trace = (d : ℝ) - 1 ∧
    (∀ m : Fin d, (blochSimplexProj B U).mulVec (basisBlochVec B U m) = basisBlochVec B U m) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
  have hd1_pos : (0 : ℝ) < (d : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  obtain ⟨hsum, hnorm, hdot, _⟩ := proposition1_basis_simplex hd B U
  have hsym : (blochSimplexProj B U).IsHermitian := by
    ext i j
    simp [blochSimplexProj, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
      mul_comm]
  have hvec : ∀ m : Fin d,
      (blochSimplexProj B U).mulVec (basisBlochVec B U m) = basisBlochVec B U m := by
    intro m
    ext i
    unfold blochSimplexProj
    rw [Matrix.smul_mulVec, Pi.smul_apply, smul_eq_mul, Matrix.sum_mulVec, Finset.sum_apply]
    have hinner : ∀ k : Fin d,
        ((Matrix.vecMulVec (basisBlochVec B U k) (basisBlochVec B U k)).mulVec
          (basisBlochVec B U m)) i =
          basisBlochVec B U k i * (if k = m then (1 : ℝ) else -(1 / ((d : ℝ) - 1))) := by
      intro k
      simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply]
      have hfac : ∑ j : Fin (d ^ 2 - 1),
          basisBlochVec B U k i * basisBlochVec B U k j * basisBlochVec B U m j =
          basisBlochVec B U k i *
            (∑ j : Fin (d ^ 2 - 1), basisBlochVec B U k j * basisBlochVec B U m j) := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
      rw [hfac]
      congr 1
      split_ifs with hkm
      · subst hkm; simpa [sq] using hnorm k
      · exact hdot k m hkm
    simp_rw [hinner]
    have hsplit : ∑ k : Fin d, basisBlochVec B U k i *
          (if k = m then (1 : ℝ) else -(1 / ((d : ℝ) - 1))) =
        basisBlochVec B U m i * (1 + 1 / ((d : ℝ) - 1)) -
          (1 / ((d : ℝ) - 1)) * (∑ k : Fin d, basisBlochVec B U k i) := by
      have h0 := (Finset.add_sum_erase (s := (Finset.univ : Finset (Fin d)))
        (f := fun k => basisBlochVec B U k i * (if k = m then (1 : ℝ) else -(1 / ((d : ℝ) - 1))) +
          1 / ((d : ℝ) - 1) * basisBlochVec B U k i) (Finset.mem_univ m)).symm
      have hrest : ∑ k ∈ Finset.univ.erase m,
          (basisBlochVec B U k i * (if k = m then (1 : ℝ) else -(1 / ((d : ℝ) - 1))) +
            1 / ((d : ℝ) - 1) * basisBlochVec B U k i) = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        have hne : k ≠ m := (Finset.mem_erase.mp hk).1
        simp only [ite_eq_right hne]; ring
      rw [hrest, add_zero, ite_eq_left rfl] at h0
      have hsum' : ∑ k : Fin d, (basisBlochVec B U k i *
            (if k = m then (1 : ℝ) else -(1 / ((d : ℝ) - 1))) +
            1 / ((d : ℝ) - 1) * basisBlochVec B U k i) =
          (∑ k : Fin d, basisBlochVec B U k i *
            (if k = m then (1 : ℝ) else -(1 / ((d : ℝ) - 1)))) +
          (1 / ((d : ℝ) - 1)) * (∑ k : Fin d, basisBlochVec B U k i) := by
        rw [Finset.sum_add_distrib, Finset.mul_sum]
      linarith
    rw [hsplit, hsum i, mul_zero, sub_zero]
    field_simp [hd_pos.ne', hd1_pos.ne']; ring
  have hidem : blochSimplexProj B U * blochSimplexProj B U = blochSimplexProj B U := by
    ext i j
    have hmul : (blochSimplexProj B U * blochSimplexProj B U) i j =
        (((d : ℝ) - 1) / (d : ℝ)) *
          ∑ m : Fin d, ((blochSimplexProj B U).mulVec (basisBlochVec B U m) i) *
            basisBlochVec B U m j := by
      change (blochSimplexProj B U * ((((d : ℝ) - 1) / (d : ℝ)) •
          ∑ m : Fin d, Matrix.vecMulVec (basisBlochVec B U m) (basisBlochVec B U m))) i j = _
      rw [Matrix.mul_smul, Matrix.smul_apply, smul_eq_mul, Matrix.mul_sum, Matrix.sum_apply]
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => by ring
    rw [hmul]
    simp_rw [hvec]
    simp [blochSimplexProj, Matrix.sum_apply, Matrix.vecMulVec_apply]
  have hpsd : (blochSimplexProj B U).PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨hsym, fun x => ?_⟩
    have hq : star x ⬝ᵥ (blochSimplexProj B U).mulVec x =
        (((d : ℝ) - 1) / (d : ℝ)) * ∑ k : Fin d, (∑ i, x i * basisBlochVec B U k i) ^ 2 := by
      unfold blochSimplexProj
      rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, star_trivial, sq,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hq]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => sq_nonneg _)
  have htr : (blochSimplexProj B U).trace = (d : ℝ) - 1 := by
    simp only [blochSimplexProj, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    have ht : ∀ k : Fin d,
        (Matrix.vecMulVec (basisBlochVec B U k) (basisBlochVec B U k)).trace = 1 := by
      intro k
      simp only [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, ← sq]
      exact hnorm k
    simp_rw [ht, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    field_simp [hd_pos.ne']
  exact ⟨hsym, hidem, hpsd, htr, hvec⟩

/-- Positive symmetric operator `G(ρ) = ((d₂ - 1)/(d₁ d₂)) |r₂⟩⟨r₂| + (1/4) T_ρᵀ T_ρ` (Eq. (47)). -/
def gMat {d₁ d₂ : ℕ} (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) : Matrix (Fin (d₂ ^ 2 - 1)) (Fin (d₂ ^ 2 - 1)) ℝ :=
  (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) •
      Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) +
    (1 / 4 : ℝ) • ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ)

lemma gMat_isHermitian {d₁ d₂ : ℕ} (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) : (gMat B₁ B₂ ρ).IsHermitian := by
  ext i j
  simp [gMat, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, Matrix.mul_apply, mul_comm]

lemma gMat_posSemidef {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) : (gMat B₁ B₂ ρ).PosSemidef := by
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  have hd₂1_pos : (0 : ℝ) < (d₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
    linarith
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨gMat_isHermitian B₁ B₂ ρ, fun x => ?_⟩
  have hq : star x ⬝ᵥ (gMat B₁ B₂ ρ).mulVec x =
      (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ j, x j * blochVec2 B₂ ρ j) ^ 2 +
      (1 / 4 : ℝ) * ∑ i, (∑ j, corrMat B₁ B₂ ρ i j * x j) ^ 2 := by
    unfold gMat
    rw [Matrix.add_mulVec, dotProduct_add, Matrix.smul_mulVec, dotProduct_smul,
      Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    congr 1
    · congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, star_trivial, sq,
        Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
    · congr 1
      simp only [dotProduct, Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply,
        star_trivial, sq, Finset.mul_sum, Finset.sum_mul]
      trans ∑ a, ∑ b, ∑ i, x a * (corrMat B₁ B₂ ρ i a * corrMat B₁ B₂ ρ i b * x b)
      · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun i _ => by ring
      · trans ∑ i, ∑ a, ∑ b, x a * (corrMat B₁ B₂ ρ i a * corrMat B₁ B₂ ρ i b * x b)
        · rw [Finset.sum_comm]
          trans ∑ b, ∑ i, ∑ a, x a * (corrMat B₁ B₂ ρ i a * corrMat B₁ B₂ ρ i b * x b)
          · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
        · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
            Finset.sum_congr rfl fun b _ => by ring
  rw [hq]
  exact add_nonneg (mul_nonneg (by positivity) (sq_nonneg _))
    (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => sq_nonneg _))

lemma gMat_trace {d₁ d₂ : ℕ} (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) :
    (gMat B₁ B₂ ρ).trace =
      (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ j, blochVec2 B₂ ρ j ^ 2) +
      (1 / 4 : ℝ) * ((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ).trace := by
  simp only [gMat, Matrix.trace_add, Matrix.trace_smul, smul_eq_mul]
  congr 2
  simp [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, sq]

/-- Exact Hilbert–Schmidt distance for a single measurement basis `U ∈ U(d₂)`:
`‖ρ - Π_U(ρ)‖₂² = Tr(G(ρ)) - Tr(G(ρ) Π_{Ω(U)})`. -/
theorem projMeasure_dist_eq_gMat {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) (U : Matrix.unitaryGroup (Fin d₂) ℂ) :
    hsNormSq (ρ.m - projMeasureMat ρ U) =
      (gMat B₁ B₂ ρ).trace - (gMat B₁ B₂ ρ * blochSimplexProj B₂ U).trace := by
  have hd₁_pos : (0 : ℝ) < (d₁ : ℝ) := by exact_mod_cast (by omega : 0 < d₁)
  have hd₂_pos : (0 : ℝ) < (d₂ : ℝ) := by exact_mod_cast (by omega : 0 < d₂)
  have hd₁1_pos : (0 : ℝ) < (d₁ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₁ : ℝ) := by exact_mod_cast hd₁
    linarith
  have hd₂1_pos : (0 : ℝ) < (d₂ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (d₂ : ℝ) := by exact_mod_cast hd₂
    linarith
  have hblock_tr : ∀ k : Fin d₂,
      (diagBlock ρ U k).trace.re =
        1 / (d₂ : ℝ) + (((d₂ : ℝ) - 1) / (d₂ : ℝ)) *
          (∑ j, blochVec2 B₂ ρ j * basisBlochVec B₂ U k j) := by
    intro k
    rw [diagBlock_trace]
    have hEq : (∑ j₁ : Fin d₂, ∑ j₂ : Fin d₂,
        star (unitaryCol U k j₁) * ρ.traceLeft.m j₁ j₂ * unitaryCol U k j₂) =
        (ρ.traceLeft.m * (unitaryColState U k).m).trace := by
      change _ = (ρ.traceLeft.m * vecProj (unitaryCol U k)).trace
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, vecProj, Matrix.of_apply]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => by ring
    rw [hEq]
    exact trace_mul_eq_bloch_dot hd₂ B₂ ρ.traceLeft (unitaryColState U k)
  have hblock_op : ∀ (k : Fin d₂) (i : Fin (d₁ ^ 2 - 1)),
      (diagBlock ρ U k * B₁.op i).trace.re =
        (1 / (d₂ : ℝ)) * (ρ.traceRight.m * B₁.op i).trace.re +
        Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) *
          (∑ j, corrMat B₁ B₂ ρ i j * basisBlochVec B₂ U k j) := by
    intro k i
    have hEq : (diagBlock ρ U k * B₁.op i).trace =
        (ρ.m * (B₁.op i ⊗ₖ vecProj (unitaryCol U k))).trace := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, diagBlock, condBlock, Matrix.of_apply,
        Fintype.sum_prod_type, Matrix.kroneckerMap_apply, vecProj, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun j₂ _ => by ring
    rw [hEq]
    have hexp_u := bloch_expansion hd₂ B₂ (unitaryColState U k)
    change vecProj (unitaryCol U k) = _ at hexp_u
    rw [hexp_u, Matrix.kronecker_add, Matrix.mul_add, Matrix.trace_add,
      Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      kronecker_sum_right, Matrix.mul_sum, Matrix.trace_sum]
    simp only [Matrix.kronecker_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul,
      Complex.add_re, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, trace_mul_kron_one_right]
    congr 1
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [corrMat, Matrix.of_apply, basisBlochVec]; ring
  have hblock_hs : ∀ k : Fin d₂,
      hsNormSq (diagBlock ρ U k) =
        ((diagBlock ρ U k).trace.re) ^ 2 / (d₁ : ℝ) +
          (1 / 2) * ∑ i : Fin (d₁ ^ 2 - 1), ((diagBlock ρ U k * B₁.op i).trace.re) ^ 2 := by
    intro k
    rw [hsNormSq_eq_trace_sq_of_hermitian _ (diagBlock_isHermitian ρ U k)]
    have hcomp := B₁.basis_complete hd₁ (diagBlock ρ U k)
    have htrC : (diagBlock ρ U k * diagBlock ρ U k).trace =
        ((diagBlock ρ U k).trace / (d₁ : ℂ)) * (diagBlock ρ U k).trace +
        ∑ i, ((diagBlock ρ U k * B₁.op i).trace / 2) * (diagBlock ρ U k * B₁.op i).trace := by
      calc
        (diagBlock ρ U k * diagBlock ρ U k).trace
          = (diagBlock ρ U k * (((diagBlock ρ U k).trace / (d₁ : ℂ)) •
                (1 : Matrix (Fin d₁) (Fin d₁) ℂ) +
              ∑ i : Fin (d₁ ^ 2 - 1), ((diagBlock ρ U k * B₁.op i).trace / 2) • B₁.op i)).trace := by
            rw [← hcomp]
        _ = _ := by
            simp only [Matrix.mul_add, Matrix.trace_add, Matrix.mul_sum, Matrix.trace_sum,
              Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_one]
    have him0 : (diagBlock ρ U k).trace.im = 0 := diagBlock_trace_im_zero ρ U k
    have himOp : ∀ i, (diagBlock ρ U k * B₁.op i).trace.im = 0 := fun i =>
      trace_mul_hermitian_im_zero _ _ (diagBlock_isHermitian ρ U k) (B₁.isHermitian i)
    have hre := congrArg Complex.re htrC
    rw [hre]
    simp only [Complex.add_re, Complex.re_sum]
    have h1 : (((diagBlock ρ U k).trace / (d₁ : ℂ)) * (diagBlock ρ U k).trace).re =
        ((diagBlock ρ U k).trace.re) ^ 2 / (d₁ : ℝ) := by
      have hc : (diagBlock ρ U k).trace = ((diagBlock ρ U k).trace.re : ℂ) :=
        Complex.ext rfl (by simp [him0])
      rw [hc]
      have : ((diagBlock ρ U k).trace.re : ℂ) / (d₁ : ℂ) * ((diagBlock ρ U k).trace.re : ℂ) =
          (((diagBlock ρ U k).trace.re ^ 2 / (d₁ : ℝ) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast]; push_cast; ring
      rw [this, Complex.ofReal_re, Complex.ofReal_re]
    have h2 : ∀ i, (((diagBlock ρ U k * B₁.op i).trace / 2) *
        (diagBlock ρ U k * B₁.op i).trace).re =
        (1 / 2) * ((diagBlock ρ U k * B₁.op i).trace.re) ^ 2 := by
      intro i
      have hc : (diagBlock ρ U k * B₁.op i).trace = ((diagBlock ρ U k * B₁.op i).trace.re : ℂ) :=
        Complex.ext rfl (by simp [himOp i])
      rw [hc]
      have : ((diagBlock ρ U k * B₁.op i).trace.re : ℂ) / 2 *
          ((diagBlock ρ U k * B₁.op i).trace.re : ℂ) =
          (((1 / 2) * ((diagBlock ρ U k * B₁.op i).trace.re) ^ 2 : ℝ) : ℂ) := by
        push_cast; ring
      rw [this, Complex.ofReal_re, Complex.ofReal_re]
    rw [h1, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun i _ => h2 i
  obtain ⟨hsum_y, _, _, _⟩ := proposition1_basis_simplex hd₂ B₂ U
  have hsum_part1 : ∑ k : Fin d₂, ((diagBlock ρ U k).trace.re) ^ 2 / (d₁ : ℝ) =
      1 / ((d₁ : ℝ) * (d₂ : ℝ)) +
      (((d₂ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) *
        (Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) * blochSimplexProj B₂ U).trace := by
    simp_rw [hblock_tr]
    have hcross : ∑ k : Fin d₂, ∑ j : Fin (d₂ ^ 2 - 1),
        blochVec2 B₂ ρ j * basisBlochVec B₂ U k j = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hsum_y j, mul_zero]
    have hquad : ∑ k : Fin d₂, (∑ j : Fin (d₂ ^ 2 - 1), blochVec2 B₂ ρ j * basisBlochVec B₂ U k j) ^ 2 =
        ((d₂ : ℝ) / ((d₂ : ℝ) - 1)) *
          (Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) * blochSimplexProj B₂ U).trace := by
      have htr : (Matrix.vecMulVec (blochVec2 B₂ ρ) (blochVec2 B₂ ρ) * blochSimplexProj B₂ U).trace =
          (((d₂ : ℝ) - 1) / (d₂ : ℝ)) *
            ∑ k : Fin d₂, (∑ j, blochVec2 B₂ ρ j * basisBlochVec B₂ U k j) ^ 2 := by
        unfold blochSimplexProj
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, sq,
          Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      rw [htr]; field_simp [hd₂_pos.ne', hd₂1_pos.ne']
    have hexp_sum : ∑ k : Fin d₂,
        (1 / (d₂ : ℝ) + (((d₂ : ℝ) - 1) / (d₂ : ℝ)) *
          (∑ j, blochVec2 B₂ ρ j * basisBlochVec B₂ U k j)) ^ 2 / (d₁ : ℝ) =
        (∑ k : Fin d₂, (1 / ((d₂ : ℝ) ^ 2 * (d₁ : ℝ)))) +
        (2 * ((d₂ : ℝ) - 1) / ((d₂ : ℝ) ^ 2 * (d₁ : ℝ))) *
          (∑ k : Fin d₂, ∑ j, blochVec2 B₂ ρ j * basisBlochVec B₂ U k j) +
        (((d₂ : ℝ) - 1) ^ 2 / ((d₂ : ℝ) ^ 2 * (d₁ : ℝ))) *
          (∑ k : Fin d₂, (∑ j, blochVec2 B₂ ρ j * basisBlochVec B₂ U k j) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hexp_sum, hcross, mul_zero, add_zero, hquad, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    field_simp [hd₁_pos.ne', hd₂_pos.ne', hd₂1_pos.ne']
  have hsum_part2 : ∑ k : Fin d₂, (1 / 2 : ℝ) *
        ∑ i : Fin (d₁ ^ 2 - 1), ((diagBlock ρ U k * B₁.op i).trace.re) ^ 2 =
      (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ i, blochVec1 B₁ ρ i ^ 2) +
      (1 / 4 : ℝ) * (((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ) * blochSimplexProj B₂ U).trace := by
    simp_rw [hblock_op]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hper_i : ∀ i : Fin (d₁ ^ 2 - 1),
        ∑ k : Fin d₂,
          ((1 / (d₂ : ℝ)) * (ρ.traceRight.m * B₁.op i).trace.re +
            Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) *
              (∑ j, corrMat B₁ B₂ ρ i j * basisBlochVec B₂ U k j)) ^ 2 =
          (1 / (d₂ : ℝ)) * ((ρ.traceRight.m * B₁.op i).trace.re) ^ 2 +
          (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) *
            ∑ k : Fin d₂, (∑ j, corrMat B₁ B₂ ρ i j * basisBlochVec B₂ U k j) ^ 2 := by
      intro i
      have hcr : ∑ k : Fin d₂, ∑ j : Fin (d₂ ^ 2 - 1),
          corrMat B₁ B₂ ρ i j * basisBlochVec B₂ U k j = 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [← Finset.mul_sum, hsum_y j, mul_zero]
      have hsq : Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) ^ 2 = ((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ)) :=
        Real.sq_sqrt (by positivity)
      have hexp : ∑ k : Fin d₂,
          ((1 / (d₂ : ℝ)) * (ρ.traceRight.m * B₁.op i).trace.re +
            Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ))) *
              (∑ j, corrMat B₁ B₂ ρ i j * basisBlochVec B₂ U k j)) ^ 2 =
          (∑ k : Fin d₂, (1 / (d₂ : ℝ) ^ 2) * ((ρ.traceRight.m * B₁.op i).trace.re) ^ 2) +
          (2 * (1 / (d₂ : ℝ)) * (ρ.traceRight.m * B₁.op i).trace.re *
            Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ)))) *
            (∑ k : Fin d₂, ∑ j, corrMat B₁ B₂ ρ i j * basisBlochVec B₂ U k j) +
          (Real.sqrt (((d₂ : ℝ) - 1) / (2 * (d₂ : ℝ)))) ^ 2 *
            (∑ k : Fin d₂, (∑ j, corrMat B₁ B₂ ρ i j * basisBlochVec B₂ U k j) ^ 2) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ => by ring
      rw [hexp, hcr, mul_zero, add_zero, hsq, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      field_simp [hd₂_pos.ne']
    simp_rw [hper_i, Finset.sum_add_distrib, ← Finset.mul_sum, mul_add]
    congr 1
    · have hbloch1 : ∀ i, ((ρ.traceRight.m * B₁.op i).trace.re) ^ 2 =
          (2 * ((d₁ : ℝ) - 1) / (d₁ : ℝ)) * blochVec1 B₁ ρ i ^ 2 := by
        intro i
        unfold blochVec1 blochVec
        rw [mul_pow, Real.sq_sqrt (by positivity)]
        field_simp [hd₁_pos.ne', hd₁1_pos.ne']
      simp_rw [hbloch1, ← Finset.mul_sum]
      field_simp [hd₁_pos.ne', hd₂_pos.ne']
    · have htrT : (((corrMat B₁ B₂ ρ)ᵀ * corrMat B₁ B₂ ρ) * blochSimplexProj B₂ U).trace =
          (((d₂ : ℝ) - 1) / (d₂ : ℝ)) *
            ∑ i : Fin (d₁ ^ 2 - 1), ∑ k : Fin d₂,
              (∑ j, corrMat B₁ B₂ ρ i j * basisBlochVec B₂ U k j) ^ 2 := by
        unfold blochSimplexProj
        rw [Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, Matrix.mul_sum, Matrix.trace_sum]
        congr 1
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => ?_
        simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.transpose_apply,
          Matrix.vecMulVec_apply, sq, Finset.mul_sum, Finset.sum_mul]
        trans ∑ a, ∑ b, ∑ i,
            corrMat B₁ B₂ ρ i a * corrMat B₁ B₂ ρ i b *
              (basisBlochVec B₂ U k b * basisBlochVec B₂ U k a)
        · refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
            Finset.sum_congr rfl fun i _ => rfl
        · trans ∑ i, ∑ a, ∑ b,
              corrMat B₁ B₂ ρ i a * corrMat B₁ B₂ ρ i b *
                (basisBlochVec B₂ U k b * basisBlochVec B₂ U k a)
          · rw [Finset.sum_comm]
            trans ∑ b, ∑ i, ∑ a,
                corrMat B₁ B₂ ρ i a * corrMat B₁ B₂ ρ i b *
                  (basisBlochVec B₂ U k b * basisBlochVec B₂ U k a)
            · refine Finset.sum_congr rfl fun b _ => Finset.sum_comm
            · rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun i _ => Finset.sum_comm
          · refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun b _ => by ring
      rw [htrT]; ring
  have hsum_diag : ∑ k : Fin d₂, hsNormSq (diagBlock ρ U k) =
      1 / ((d₁ : ℝ) * (d₂ : ℝ)) +
      (((d₁ : ℝ) - 1) / ((d₁ : ℝ) * (d₂ : ℝ))) * (∑ i, blochVec1 B₁ ρ i ^ 2) +
      (gMat B₁ B₂ ρ * blochSimplexProj B₂ U).trace := by
    simp_rw [hblock_hs, Finset.sum_add_distrib]
    rw [hsum_part1, hsum_part2]
    simp only [gMat, Matrix.add_mul, Matrix.trace_add, Matrix.smul_mul, Matrix.trace_smul,
      smul_eq_mul]
    ring
  have hoff := (hsNormSq_projMeasure_eq_offDiag ρ U).2
  have hpurity := (twoQudit_purity_identities hd₁ hd₂ B₁ B₂ ρ).2.2.1
  rw [hoff, hpurity, hsum_diag, gMat_trace]
  ring

/-- **Proposition 2 (Sec. 3, Eq. (43))**:
For every two-qudit state `ρ` on `H_{d₁} ⊗ H_{d₂}` (`d₁, d₂ ≥ 2`) and any operator bases
`B₁, B₂`,
`D_g(ρ) = Tr(G(ρ)) - ⨆ U ∈ U(d₂), Tr(G(ρ) Π_{Ω(U)})`. -/
theorem proposition2_exact_variational {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂)) :
    haveI : NeZero d₁ := ⟨by omega⟩
    geomDiscord ρ =
      (gMat B₁ B₂ ρ).trace -
        ⨆ U : Matrix.unitaryGroup (Fin d₂) ℂ, (gMat B₁ B₂ ρ * blochSimplexProj B₂ U).trace := by
  have : NeZero d₁ := ⟨by omega⟩
  rw [geomDiscord_eq_inf_projMeasure]
  simp_rw [projMeasure_dist_eq_gMat hd₁ hd₂ B₁ B₂ ρ]
  have hbdd : BddAbove (Set.range fun U : Matrix.unitaryGroup (Fin d₂) ℂ =>
      (gMat B₁ B₂ ρ * blochSimplexProj B₂ U).trace) := by
    refine ⟨(gMat B₁ B₂ ρ).trace, ?_⟩
    rintro _ ⟨U, rfl⟩
    have hnn := hsNormSq_nonneg (ρ.m - projMeasureMat ρ U)
    rw [projMeasure_dist_eq_gMat hd₁ hd₂ B₁ B₂ ρ U] at hnn
    linarith
  apply le_antisymm
  · rw [le_sub_iff_add_le, add_comm, ← le_sub_iff_add_le]
    refine ciSup_le fun U => ?_
    have hbdd_inf : BddBelow (Set.range fun V : Matrix.unitaryGroup (Fin d₂) ℂ =>
        (gMat B₁ B₂ ρ).trace - (gMat B₁ B₂ ρ * blochSimplexProj B₂ V).trace) := by
      refine ⟨0, ?_⟩
      rintro _ ⟨V, rfl⟩
      dsimp only
      rw [← projMeasure_dist_eq_gMat hd₁ hd₂ B₁ B₂ ρ V]
      exact hsNormSq_nonneg _
    have hle := ciInf_le hbdd_inf U
    linarith
  · refine le_ciInf fun U => ?_
    have hle := le_ciSup hbdd U
    linarith

/-- **Ky Fan trace-projection inequality**:
For any real symmetric matrix `A` on `Fin n` whose eigenvalues are sorted in nonincreasing
order via an equivalence `σ : Fin n ≃ Fin n` (`i ≤ j → η (σ j) ≤ η (σ i)`), and any real
symmetric orthogonal projection `P` (`Pᵀ = P`, `P² = P`) of trace `r` (`r ≤ n`),
`Tr(A * P) ≤ ∑_{k < r} η (σ k)`. -/
theorem trace_mul_proj_le_sum_top_eigs {n : ℕ} (A P : Matrix (Fin n) (Fin n) ℝ)
    (hA : A.IsHermitian) (hP_sym : P.IsHermitian) (hP_idem : P * P = P)
    (r : ℕ) (hr : r ≤ n) (hP_tr : P.trace = (r : ℝ))
    (σ : Fin n ≃ Fin n) (hσ : Antitone (fun i => hA.eigenvalues (σ i))) :
    (A * P).trace ≤ ∑ i : Fin n, if i.1 < r then hA.eigenvalues (σ i) else 0 := by
  let U := hA.eigenvectorUnitary
  have hU1 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
  let Q : Matrix (Fin n) (Fin n) ℝ := U.1ᴴ * P * U.1
  have hQ_idem : Q * Q = Q := by
    dsimp only [Q]
    calc
      U.1ᴴ * P * U.1 * (U.1ᴴ * P * U.1)
        = U.1ᴴ * P * (U.1 * U.1ᴴ) * P * U.1 := by simp [Matrix.mul_assoc]
      _ = U.1ᴴ * (P * P) * U.1 := by rw [hU1]; simp [Matrix.mul_assoc]
      _ = U.1ᴴ * P * U.1 := by rw [hP_idem]
  have hQ_sym : Q.IsHermitian := by
    dsimp only [Q]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, hP_sym.eq, Matrix.mul_assoc]
  let w : Fin n → ℝ := fun i => Q (σ i) (σ i)
  have hw_diag : ∀ i, Q (σ i) (σ i) = ∑ j : Fin n, Q (σ i) j ^ 2 := by
    intro i
    have h1 := congrFun (congrFun hQ_idem (σ i)) (σ i)
    simp only [Matrix.mul_apply] at h1
    rw [← h1]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hs := congrFun (congrFun hQ_sym.eq j) (σ i)
    simp only [Matrix.conjTranspose_apply, star_trivial] at hs
    rw [hs, sq]
  have hw_nn : ∀ i, 0 ≤ w i := fun i => by
    rw [show w i = Q (σ i) (σ i) from rfl, hw_diag i]
    exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hw_le1 : ∀ i, w i ≤ 1 := by
    intro i
    have hsq_le : w i ^ 2 ≤ w i := by
      have hle : Q (σ i) (σ i) ^ 2 ≤ ∑ j : Fin n, Q (σ i) j ^ 2 :=
        Finset.single_le_sum (fun j _ => sq_nonneg (Q (σ i) j)) (Finset.mem_univ (σ i))
      simpa [w, ← hw_diag i] using hle
    nlinarith [hw_nn i]
  have hw_sum : ∑ i : Fin n, w i = (r : ℝ) := by
    have htrQ : Q.trace = (r : ℝ) := by
      dsimp only [Q]
      rw [Matrix.trace_mul_cycle, hU1, Matrix.one_mul, hP_tr]
    simpa [w, Matrix.trace, Matrix.diag] using (Equiv.sum_comp σ (fun k => Q k k)).trans htrQ
  have htrAP : (A * P).trace = ∑ i : Fin n, hA.eigenvalues (σ i) * w i := by
    have hspec := isHermitian_spectral_mul hA
    have h1 : (A * P).trace = (Matrix.diagonal hA.eigenvalues * Q).trace := by
      conv_lhs => rw [hspec]
      dsimp only [Q, U]
      rw [Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc, RCLike.ofReal_real_eq_id, id_eq]
    rw [h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.diagonal_mul]
    exact (Equiv.sum_comp σ (fun k => hA.eigenvalues k * Q k k)).symm
  rw [htrAP]
  rcases Nat.eq_zero_or_pos r with rfl | hr_pos
  · have hw0 : ∀ i, w i = 0 := fun i =>
      (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hw_nn j).mp (by simpa using hw_sum) i (Finset.mem_univ _)
    simp [hw0]
  · let pivotIdx : Fin n := ⟨r - 1, by omega⟩
    let pivot : ℝ := hA.eigenvalues (σ pivotIdx)
    have hcount : ∑ i : Fin n, (if i.1 < r then (1 : ℝ) else 0) = (r : ℝ) := by
      rw [Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ.filter fun i : Fin n => i.1 < r).card = r := by
        have hbij : (Finset.univ.filter fun i : Fin n => i.1 < r) =
            (Finset.univ : Finset (Fin r)).map ⟨fun j => ⟨j.1, lt_of_lt_of_le j.2 hr⟩,
              fun a b hab => Fin.ext (by simpa using congrArg Fin.val hab)⟩ := by
          ext i
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Function.Embedding.coeFn_mk]
          constructor
          · intro hi; exact ⟨⟨i.1, hi⟩, Fin.ext rfl⟩
          · rintro ⟨j, rfl⟩; exact j.2
        rw [hbij, Finset.card_map, Finset.card_univ, Fintype.card_fin]
      exact_mod_cast hcard
    have hdiff : (∑ i : Fin n, if i.1 < r then hA.eigenvalues (σ i) else 0) -
        (∑ i : Fin n, hA.eigenvalues (σ i) * w i) =
        ∑ i : Fin n,
          (if i.1 < r then (hA.eigenvalues (σ i) - pivot) * (1 - w i)
           else (pivot - hA.eigenvalues (σ i)) * w i) := by
      have hzero : pivot * ((∑ i : Fin n, if i.1 < r then (1 : ℝ) else 0) - ∑ i : Fin n, w i) = 0 := by
        rw [hcount, hw_sum, sub_self, mul_zero]
      have h2 : ∑ i : Fin n,
          (if i.1 < r then (hA.eigenvalues (σ i) - pivot) * (1 - w i)
           else (pivot - hA.eigenvalues (σ i)) * w i) =
          (∑ i : Fin n, if i.1 < r then hA.eigenvalues (σ i) else 0) -
          (∑ i : Fin n, hA.eigenvalues (σ i) * w i) -
          pivot * ((∑ i : Fin n, if i.1 < r then (1 : ℝ) else 0) - ∑ i : Fin n, w i) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      linarith
    have hnn : 0 ≤ ∑ i : Fin n,
        (if i.1 < r then (hA.eigenvalues (σ i) - pivot) * (1 - w i)
         else (pivot - hA.eigenvalues (σ i)) * w i) := by
      refine Finset.sum_nonneg fun i _ => ?_
      split_ifs with hi
      · have hle : i ≤ pivotIdx := Fin.mk_le_mk.mpr (by omega)
        exact mul_nonneg (sub_nonneg.mpr (hσ hle)) (sub_nonneg.mpr (hw_le1 i))
      · have hle : pivotIdx ≤ i := Fin.mk_le_mk.mpr (by omega)
        exact mul_nonneg (sub_nonneg.mpr (hσ hle)) (hw_nn i)
    linarith

/-- Helper: every function `f : Fin n → ℝ` admits a permutation `σ : Fin n ≃ Fin n`
sorting `f ∘ σ` in nonincreasing order (`Antitone (f ∘ σ)`). -/
lemma exists_antitone_perm {n : ℕ} (f : Fin n → ℝ) :
    ∃ σ : Fin n ≃ Fin n, Antitone (fun i => f (σ i)) := by
  let g : Fin n → ℝᵒᵈ := fun i => OrderDual.toDual (f i)
  refine ⟨Tuple.sort g, ?_⟩
  intro i j hij
  exact Tuple.monotone_sort g hij

/-- **Theorem 1 valid lower bound (Sec. 3, Eq. (48), Rana–Parashar 2012)**:
For EVERY two-qudit state `ρ` on `H_{d₁} ⊗ H_{d₂}` (`d₁, d₂ ≥ 2`), with sorted eigenvalues
`η_0 ≥ η_1 ≥ ... ≥ η_{d₂² - 2}` of `G(ρ)`,
`∑_{i ≥ d₂ - 1} η_i ≤ geomDiscord ρ`. -/
theorem theorem1_lower_bound {d₁ d₂ : ℕ} (hd₁ : 2 ≤ d₁) (hd₂ : 2 ≤ d₂)
    (B₁ : TracelessHermBasis d₁) (B₂ : TracelessHermBasis d₂)
    (ρ : MState (Fin d₁ × Fin d₂))
    (σ : Fin (d₂ ^ 2 - 1) ≃ Fin (d₂ ^ 2 - 1))
    (hσ : Antitone (fun i => (gMat_isHermitian B₁ B₂ ρ).eigenvalues (σ i))) :
    haveI : NeZero d₁ := ⟨by omega⟩
    (∑ i : Fin (d₂ ^ 2 - 1),
      if d₂ - 1 ≤ i.1 then (gMat_isHermitian B₁ B₂ ρ).eigenvalues (σ i) else 0) ≤
      geomDiscord ρ := by
  have : NeZero d₁ := ⟨by omega⟩
  rw [proposition2_exact_variational hd₁ hd₂ B₁ B₂ ρ]
  have hr : d₂ - 1 ≤ d₂ ^ 2 - 1 := by
    have : d₂ ≤ d₂ ^ 2 := by nlinarith
    omega
  have htrG : (gMat B₁ B₂ ρ).trace =
      ∑ i : Fin (d₂ ^ 2 - 1), (gMat_isHermitian B₁ B₂ ρ).eigenvalues (σ i) := by
    have h0 := (gMat_isHermitian B₁ B₂ ρ).trace_eq_sum_eigenvalues
    simp only [RCLike.ofReal_real_eq_id, id_eq] at h0
    rw [h0]
    exact (Equiv.sum_comp σ (gMat_isHermitian B₁ B₂ ρ).eigenvalues).symm
  have hsup : (⨆ U : Matrix.unitaryGroup (Fin d₂) ℂ,
      (gMat B₁ B₂ ρ * blochSimplexProj B₂ U).trace) ≤
      ∑ i : Fin (d₂ ^ 2 - 1),
        if i.1 < d₂ - 1 then (gMat_isHermitian B₁ B₂ ρ).eigenvalues (σ i) else 0 := by
    refine ciSup_le fun U => ?_
    obtain ⟨hsym, hidem, _, htr, _⟩ := lemma1_blochSimplexProj_isProj hd₂ B₂ U
    have htr' : (blochSimplexProj B₂ U).trace = ((d₂ - 1 : ℕ) : ℝ) := by
      rw [htr, Nat.cast_sub (by omega : 1 ≤ d₂), Nat.cast_one]
    exact trace_mul_proj_le_sum_top_eigs (gMat B₁ B₂ ρ) (blochSimplexProj B₂ U)
      (gMat_isHermitian B₁ B₂ ρ) hsym hidem (d₂ - 1) hr htr' σ hσ
  have hsplit : (∑ i : Fin (d₂ ^ 2 - 1), (gMat_isHermitian B₁ B₂ ρ).eigenvalues (σ i)) =
      (∑ i : Fin (d₂ ^ 2 - 1),
        if i.1 < d₂ - 1 then (gMat_isHermitian B₁ B₂ ρ).eigenvalues (σ i) else 0) +
      (∑ i : Fin (d₂ ^ 2 - 1),
        if d₂ - 1 ≤ i.1 then (gMat_isHermitian B₁ B₂ ρ).eigenvalues (σ i) else 0) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases h : i.1 < d₂ - 1
    · have h2 : ¬(d₂ - 1 ≤ i.1) := by omega
      simp [h, h2]
    · have h2 : d₂ - 1 ≤ i.1 := by omega
      simp [h, h2]
  linarith

/-! ### Explicit Pauli basis (`d = 2`) and Theorem 1 exactness for `d₂ = 2` -/

/-- Standard single-qubit Pauli basis `Υ₂ = (σ₁, σ₂, σ₃)` (`d = 2`). -/
def pauliBasis : TracelessHermBasis 2 where
  op
    | ⟨0, _⟩ => ![![0, 1], ![1, 0]]
    | ⟨1, _⟩ => ![![0, -Complex.I], ![Complex.I, 0]]
    | ⟨2, _⟩ => ![![1, 0], ![0, -1]]
  isHermitian j := by
    fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp
  trace_zero j := by
    fin_cases j <;> simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ortho i j := by
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num

/-- **Theorem 1 exactness for qubit subsystem (`d₂ = 2`, Dakić–Vedral–Brukner 2010 /
Rana–Parashar 2012)**:
When `d₂ = 2`, every rank-1 projection `|v⟩⟨v|` on `ℝ³` IS realized by `blochSimplexProj`
of a qubit unitary `U ∈ U(2)` (eigenvectors of `v · σ`), so Theorem 1 Eq. (46) holds
EXACTLY: `geomDiscord ρ = η₁ + η₂`! -/
theorem theorem1_exact_qubit {d₁ : ℕ} (hd₁ : 2 ≤ d₁)
    (B₁ : TracelessHermBasis d₁) (ρ : MState (Fin d₁ × Fin 2))
    (σ : Fin 3 ≃ Fin 3)
    (hσ : Antitone (fun i => (gMat_isHermitian B₁ pauliBasis ρ).eigenvalues (σ i))) :
    haveI : NeZero d₁ := ⟨by omega⟩
    geomDiscord ρ =
      (gMat_isHermitian B₁ pauliBasis ρ).eigenvalues (σ 1) +
        (gMat_isHermitian B₁ pauliBasis ρ).eigenvalues (σ 2) := by
  have : NeZero d₁ := ⟨by omega⟩
  have hlb := theorem1_lower_bound hd₁ (le_refl 2) B₁ pauliBasis ρ σ hσ
  have hlb' : (gMat_isHermitian B₁ pauliBasis ρ).eigenvalues (σ 1) +
      (gMat_isHermitian B₁ pauliBasis ρ).eigenvalues (σ 2) ≤ geomDiscord ρ := by
    simpa [Fin.sum_univ_three] using hlb
  apply le_antisymm _ hlb'
  let hG := gMat_isHermitian B₁ pauliBasis ρ
  let v : Fin 3 → ℝ := fun j => hG.eigenvectorUnitary.1 j (σ 0)
  have hv_norm : ∑ j : Fin 3, v j ^ 2 = 1 := by
    have hU := Matrix.mem_unitaryGroup_iff'.mp hG.eigenvectorUnitary.2
    have h0 := congrFun (congrFun hU (σ 0)) (σ 0)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, v, sq] using h0
  let H : Matrix (Fin 2) (Fin 2) ℂ := ∑ j : Fin 3, (v j : ℂ) • pauliBasis.op j
  have hH_herm : H.IsHermitian := by
    dsimp only [H]
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Matrix.conjTranspose_smul, (pauliBasis.isHermitian j).eq]; simp
  have hH_sq : H * H = 1 := by
    ext a b
    have hvn : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 = 1 := by
      simpa [Fin.sum_univ_three] using hv_norm
    fin_cases a <;> fin_cases b <;>
      (simp only [H, Fin.sum_univ_three, Matrix.mul_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, pauliBasis, Matrix.cons_val_zero, Matrix.cons_val_one,
        Fin.isValue, Fin.mk_one, ↓reduceIte]
       apply Complex.ext <;> simp <;> nlinarith)
  let U : Matrix.unitaryGroup (Fin 2) ℂ := hH_herm.eigenvectorUnitary
  have hdiagH : U.1ᴴ * H * U.1 = Matrix.diagonal (fun m => (hH_herm.eigenvalues m : ℂ)) :=
    isHermitian_conj_eigenvectorUnitary hH_herm
  have hlam_sq : ∀ k : Fin 2, hH_herm.eigenvalues k ^ 2 = 1 := by
    intro k
    have hU2 : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
    have hU1 : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    have hsqD : (U.1ᴴ * H * U.1) * (U.1ᴴ * H * U.1) = 1 := by
      calc
        U.1ᴴ * H * U.1 * (U.1ᴴ * H * U.1)
          = U.1ᴴ * H * (U.1 * U.1ᴴ) * H * U.1 := by simp [Matrix.mul_assoc]
        _ = U.1ᴴ * (H * H) * U.1 := by rw [hU1]; simp [Matrix.mul_assoc]
        _ = 1 := by rw [hH_sq, Matrix.mul_one, hU2]
    rw [hdiagH, Matrix.diagonal_mul_diagonal] at hsqD
    have hk := congrFun (congrFun hsqD k) k
    simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hk
    have hre := congrArg Complex.re hk
    simpa [sq] using hre
  have hproj_eq : blochSimplexProj pauliBasis U = Matrix.vecMulVec v v := by
    have hy_dot : ∀ k : Fin 2, ∑ j : Fin 3, basisBlochVec pauliBasis U k j * v j =
        hH_herm.eigenvalues k := by
      intro k
      have h1 : (vecProj (unitaryCol U k) * H).trace = (hH_herm.eigenvalues k : ℂ) := by
        have hk := congrFun (congrFun hdiagH k) k
        simp only [Matrix.diagonal_apply_eq, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Finset.sum_mul] at hk
        rw [← hk, Matrix.trace]
        simp only [Matrix.diag, Matrix.mul_apply, vecProj, Matrix.of_apply, unitaryCol]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
      have hre := congrArg Complex.re h1
      simp only [H, Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul,
        smul_eq_mul, Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero] at hre
      rw [← hre]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hsqrt : Real.sqrt ((2 : ℝ) / (2 * ((2 : ℝ) - 1))) = 1 := by norm_num
      change (Real.sqrt ((2 : ℝ) / (2 * ((2 : ℝ) - 1))) *
          (vecProj (unitaryCol U k) * pauliBasis.op j).trace.re) * v j = _
      rw [hsqrt, one_mul, mul_comm]
    have hy_eq : ∀ k : Fin 2, basisBlochVec pauliBasis U k = fun j => hH_herm.eigenvalues k * v j := by
      intro k
      have hynorm : ∑ j : Fin 3, basisBlochVec pauliBasis U k j ^ 2 = 1 :=
        (proposition1_basis_simplex (le_refl 2) pauliBasis U).2.1 k
      have hdiff0 : ∑ j : Fin 3, (basisBlochVec pauliBasis U k j - hH_herm.eigenvalues k * v j) ^ 2 = 0 := by
        have hexp : ∑ j : Fin 3, (basisBlochVec pauliBasis U k j - hH_herm.eigenvalues k * v j) ^ 2 =
            (∑ j : Fin 3, basisBlochVec pauliBasis U k j ^ 2) -
            2 * hH_herm.eigenvalues k * (∑ j : Fin 3, basisBlochVec pauliBasis U k j * v j) +
            hH_herm.eigenvalues k ^ 2 * (∑ j : Fin 3, v j ^ 2) := by
          simp only [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun j _ => by ring
        rw [hexp, hynorm, hy_dot k, hv_norm]
        have hk2 : hH_herm.eigenvalues k ^ 2 = 1 := hlam_sq k
        nlinarith
      ext j
      have hterm := (Finset.sum_eq_zero_iff_of_nonneg fun m _ => sq_nonneg _).mp hdiff0 j (Finset.mem_univ _)
      linarith [sq_eq_zero_iff.mp hterm]
    ext i j
    simp only [blochSimplexProj, Matrix.smul_apply, Matrix.add_apply, Matrix.vecMulVec_apply,
      smul_eq_mul, hy_eq, Fin.sum_univ_two]
    have h0 := hlam_sq 0
    have h1 := hlam_sq 1
    have hmul : (hH_herm.eigenvalues 0 * v i) * (hH_herm.eigenvalues 0 * v j) +
        (hH_herm.eigenvalues 1 * v i) * (hH_herm.eigenvalues 1 * v j) =
        (hH_herm.eigenvalues 0 ^ 2 + hH_herm.eigenvalues 1 ^ 2) * (v i * v j) := by ring
    rw [hmul, h0, h1]
    ring
  have hle := geomDiscord_le_projMeasure ρ U
  rw [projMeasure_dist_eq_gMat hd₁ (le_refl 2) B₁ pauliBasis ρ U, hproj_eq] at hle
  have htr_v : (gMat B₁ pauliBasis ρ * Matrix.vecMulVec v v).trace = hG.eigenvalues (σ 0) := by
    have hdiagG := isHermitian_conj_eigenvectorUnitary hG
    have h0 := congrFun (congrFun hdiagG (σ 0)) (σ 0)
    simp only [Matrix.diagonal_apply_eq, RCLike.ofReal_real_eq_id, id_eq] at h0
    rw [← h0]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply,
      Matrix.conjTranspose_apply, star_trivial, v, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring
  have htrG : (gMat B₁ pauliBasis ρ).trace =
      hG.eigenvalues (σ 0) + hG.eigenvalues (σ 1) + hG.eigenvalues (σ 2) := by
    have h0 : (gMat B₁ pauliBasis ρ).trace = ∑ x : Fin 3, hG.eigenvalues x := by
      have hraw := hG.trace_eq_sum_eigenvalues
      simp only [RCLike.ofReal_real_eq_id, id_eq] at hraw
      exact hraw
    rw [h0, ← Equiv.sum_comp σ (fun x : Fin 3 => hG.eigenvalues x), Fin.sum_univ_three]
  linarith

end

end QatlibQuantumInformation.Papers.TwoQuditGD24
