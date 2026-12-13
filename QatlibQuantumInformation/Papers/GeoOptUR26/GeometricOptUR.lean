module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Convex.Function
public import Mathlib.Analysis.Convex.Combination
public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Geometric Optimization over Quantum State Spaces: Tight Uncertainty Relations and Resource Certification

Formalization of the core mathematical framework and theorems of:
Ma-Cheng Yang and Cong-Feng Qiao,
"Geometric Optimization over Quantum State Spaces: Tight Uncertainty Relations
and Resource Certification", arXiv:2602.00595v3 (2026).

## Main results

- **MIBS & Support Function (Eqs. 4, 9–12)**: Measurement-induced Bloch space `mibs A`,
  convexity (`convex_mibs`), exact spectral evaluation of the support function
  `supportFunction_mibs_eq_lambdaMax_eq10`, box constraints (`mibs_box_bounds_eq13`),
  and validity of cutting-plane outer approximations and certified lower/upper bounds
  (`concave_lower_bound_vertices_eq14`, `upper_bound_physical_state_eq15`,
  `cutting_plane_contains_mibs_eq16`).
- **Variance-Based UR Reformulation (Eqs. 26–28)**: Exact representation of the sum of
  variances as a concave quadratic functional on the augmented MIBS
  (`sum_variance_eq_augmented_eq26`, `concaveOn_variance_objective_eq28`).
- **Effective POVM & Multi-Measurement EURs (Eqs. 17–19, S1–S17)**:
  Validity of the scaled concatenated POVM (`effectivePOVM_isPOVM_eqS3`), exact Tsallis
  decomposition (`tsallis_sum_eq_effective_eqS11`, `tsallis_eur_from_effective_eqS12`),
  Rényi–Tsallis identity and strict monotonicity (`renyi_eq_tsallis_eqS13`,
  `renyi_mono_tsallis`, `renyi_eur_from_tsallis_eqS15`), and Shannon EUR
  (`shannon_sum_eq_effective`, `shannon_eur_from_effective_eq17`).
- **Certifiable Athermality & Tetrahedral Coarse-Grained POVM (Eqs. 22–24, S22–S25)**:
  Gibbs inequality and convexity of KL divergence (`klDiv_nonneg`, `convexOn_klDiv`,
  `concaveOn_neg_klDiv_eq24`) and validity of the 4-outcome tetrahedral POVM
  (`tetraDir_norm_sq`, `tetraDir_dot_ne`, `tetraDir_sum_zero`, `tetraPOVM_isPOVM_eqS24`).
- **Lemma 1 — Affine Isomorphism between MIBS and QPS (Eqs. S30–S42)**:
  Explicit POVM construction (`lemma1_isPOVM_eqS33`), degenerate criterion
  (`lemma1_kappa_eq_zero_iff`), exact affine bijection (`lemma1_mibs_qps_image_eqS40`),
  and optimization equivalence (`lemma1_optimization_equiv_eqS42`).
-/

open scoped Matrix ComplexOrder BigOperators

namespace QatlibQuantumInformation.Papers.GeoOptUR26

@[expose] public section

/-! ### Section 1: Density matrices, spectral extrema, and MIBS -/

private lemma complex_mul_star_self (z : ℂ) : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]

private lemma complex_ofReal_nonneg {r : ℝ} (hr : 0 ≤ r) : (0 : ℂ) ≤ (r : ℂ) :=
  Complex.zero_le_real.mpr hr

/-- A `d × d` density matrix: positive semidefinite with unit trace. -/
def IsDensityMatrix {d : ℕ} (ρ : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Density matrices are Hermitian. -/
theorem IsDensityMatrix.isHermitian {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) : ρ.IsHermitian :=
  hρ.1.isHermitian

/-- Rank-1 pure density matrix `|ψ⟩⟨ψ|` for a unit vector `ψ : Fin d → ℂ`. -/
def pureDensity {d : ℕ} (ψ : Fin d → ℂ) : Matrix (Fin d) (Fin d) ℂ :=
  Matrix.vecMulVec ψ (star ψ)

theorem pureDensity_posSemidef {d : ℕ} (ψ : Fin d → ℂ) :
    (pureDensity ψ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    simp [pureDensity, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply, mul_comm]
  · intro x
    have hsum : star x ⬝ᵥ (pureDensity ψ).mulVec x =
        (∑ i : Fin d, star (x i) * ψ i) * star (∑ j : Fin d, star (x j) * ψ j) := by
      simp only [dotProduct, Matrix.mulVec, pureDensity, Matrix.vecMulVec_apply,
        Finset.mul_sum, Finset.sum_mul, star_sum, star_mul', star_star, Pi.star_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hsum, complex_mul_star_self]
    exact complex_ofReal_nonneg (sq_nonneg _)

theorem pureDensity_isDensityMatrix {d : ℕ} {ψ : Fin d → ℂ}
    (hψ : ∑ i : Fin d, ‖ψ i‖ ^ 2 = 1) : IsDensityMatrix (pureDensity ψ) := by
  refine ⟨pureDensity_posSemidef ψ, ?_⟩
  simp only [Matrix.trace, Matrix.diag, pureDensity, Matrix.vecMulVec_apply, Pi.star_apply]
  simp_rw [complex_mul_star_self, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]

/-- Expectation value `Tr(ρ A)` of a matrix `A` in state `ρ` (real part). -/
def expVal {d : ℕ} (ρ A : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  (ρ * A).trace.re

/-- For a pure state `|ψ⟩⟨ψ|`, `Tr(|ψ⟩⟨ψ| A) = ⟨ψ|A|ψ⟩`. -/
theorem trace_pureDensity_mul {d : ℕ} (ψ : Fin d → ℂ) (A : Matrix (Fin d) (Fin d) ℂ) :
    (pureDensity ψ * A).trace = star ψ ⬝ᵥ A.mulVec ψ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.vecMulVec_apply,
    dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  ring

/-- The trace of a product of two Hermitian matrices is real. -/
theorem trace_mul_hermitian_im_zero {d : ℕ} {ρ A : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    (ρ * A).trace.im = 0 := by
  have hconj : star (ρ * A).trace = (ρ * A).trace := by
    rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hA.eq, hρ.eq,
      Matrix.trace_mul_comm]
  have him := congrArg Complex.im hconj
  simp only [Complex.star_def, Complex.conj_im] at him
  linarith

theorem trace_mul_hermitian_ofReal {d : ℕ} {ρ A : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.IsHermitian) (hA : A.IsHermitian) :
    (ρ * A).trace = ((expVal ρ A : ℝ) : ℂ) := by
  apply Complex.ext
  · simp [expVal]
  · simp [trace_mul_hermitian_im_zero hρ hA]

/-- Trace of a product of two PSD matrices is nonnegative (real part). -/
theorem expVal_nonneg_of_posSemidef {d : ℕ} {ρ A : Matrix (Fin d) (Fin d) ℂ}
    (hρ : ρ.PosSemidef) (hA : A.PosSemidef) : 0 ≤ expVal ρ A := by
  have hU := hρ.isHermitian.spectral_theorem
  let U : Matrix (Fin d) (Fin d) ℂ := ↑hρ.isHermitian.eigenvectorUnitary
  let ev : Fin d → ℝ := hρ.isHermitian.eigenvalues
  have hev_nonneg : ∀ k, 0 ≤ ev k := hρ.eigenvalues_nonneg
  let col : Fin d → Fin d → ℂ := fun k i => U i k
  have htr : (ρ * A).trace =
      ∑ k : Fin d, (ev k : ℂ) * (star (col k) ⬝ᵥ A.mulVec (col k)) := by
    have hρ_eq : ρ = U * Matrix.diagonal (fun k => (ev k : ℂ)) * star U := by
      simpa [Unitary.conjStarAlgAut_apply, U, ev, Function.comp_def] using hU
    rw [hρ_eq, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.trace_mul_comm U, ← Matrix.mul_assoc]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte,
      dotProduct, Matrix.mulVec, Finset.mul_sum, Pi.star_apply, col]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    have hstar : (star U) k i = star (U i k) := rfl
    rw [hstar]
    ring
  rw [expVal, htr, Complex.re_sum]
  refine Finset.sum_nonneg fun k _ => ?_
  have hq := (Matrix.posSemidef_iff_dotProduct_mulVec.mp hA).2 (col k)
  have hq_re : 0 ≤ (star (col k) ⬝ᵥ A.mulVec (col k)).re := (Complex.nonneg_iff.mp hq).1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hev_nonneg k) hq_re

/-- Largest eigenvalue `λ_max(H)` of a Hermitian matrix on `ℂ^d` (`d > 0`). -/
noncomputable def lambdaMax {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) hH.eigenvalues

/-- Smallest eigenvalue `λ_min(H)` of a Hermitian matrix on `ℂ^d` (`d > 0`). -/
noncomputable def lambdaMin {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) : ℝ :=
  Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩) hH.eigenvalues

theorem eigenvalue_le_lambdaMax {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (k : Fin d) :
    hH.eigenvalues k ≤ lambdaMax hd hH :=
  Finset.le_sup' hH.eigenvalues (Finset.mem_univ k)

theorem lambdaMin_le_eigenvalue {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (k : Fin d) :
    lambdaMin hd hH ≤ hH.eigenvalues k :=
  Finset.inf'_le hH.eigenvalues (Finset.mem_univ k)

private lemma posSemidef_conj_unitary {d : ℕ} (U D : Matrix (Fin d) (Fin d) ℂ)
    (hD : D.PosSemidef) : (U * D * star U).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec] at hD ⊢
  refine ⟨?_, ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      show (star U)ᴴ = U from Matrix.conjTranspose_conjTranspose U,
      hD.1.eq, Matrix.mul_assoc]
    rfl
  · intro x
    have hvec : star x ⬝ᵥ (U * D * star U).mulVec x =
        star ((star U).mulVec x) ⬝ᵥ D.mulVec ((star U).mulVec x) := by
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
        Matrix.dotProduct_mulVec]
      have hstar : star ((star U).mulVec x) = star x ᵥ* U := by
        ext j
        simp only [Pi.star_apply, Matrix.mulVec, Matrix.vecMul, dotProduct, star_sum, star_mul']
        refine Finset.sum_congr rfl fun i _ => ?_
        have h1 : (star U) j i = star (U i j) := rfl
        rw [h1, star_star, mul_comm]
      rw [hstar]
    rw [hvec]
    exact hD.2 ((star U).mulVec x)

/-- `λ_max(H) • 1 - H` is positive semidefinite. -/
theorem lambdaMax_sub_posSemidef {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    (((lambdaMax hd hH : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H).PosSemidef := by
  let U : Matrix (Fin d) (Fin d) ℂ := ↑hH.eigenvectorUnitary
  let ev : Fin d → ℝ := hH.eigenvalues
  let lam : ℝ := lambdaMax hd hH
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hH_spec : H = U * Matrix.diagonal (fun k => (ev k : ℂ)) * star U := by
    simpa [Unitary.conjStarAlgAut_apply, U, ev, Function.comp_def] using hH.spectral_theorem
  have hdiag : ((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H =
      U * Matrix.diagonal (fun k => ((lam - ev k : ℝ) : ℂ)) * star U := by
    have h1 : ((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        U * Matrix.diagonal (fun _ : Fin d => ((lam : ℝ) : ℂ)) * star U := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUstar]
    conv_lhs => rw [h1, hH_spec]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  change (((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H).PosSemidef
  rw [hdiag]
  have hD : (Matrix.diagonal (fun k : Fin d => ((lam - ev k : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    exact complex_ofReal_nonneg (sub_nonneg.mpr (eigenvalue_le_lambdaMax hd hH k))
  exact posSemidef_conj_unitary U _ hD

/-- `H - λ_min(H) • 1` is positive semidefinite. -/
theorem sub_lambdaMin_posSemidef {d : ℕ} (hd : 0 < d) {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) :
    (H - ((lambdaMin hd hH : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef := by
  let U : Matrix (Fin d) (Fin d) ℂ := ↑hH.eigenvectorUnitary
  let ev : Fin d → ℝ := hH.eigenvalues
  let lam : ℝ := lambdaMin hd hH
  have hUUstar : U * star U = 1 := Unitary.coe_mul_star_self hH.eigenvectorUnitary
  have hH_spec : H = U * Matrix.diagonal (fun k => (ev k : ℂ)) * star U := by
    simpa [Unitary.conjStarAlgAut_apply, U, ev, Function.comp_def] using hH.spectral_theorem
  have hdiag : H - ((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
      U * Matrix.diagonal (fun k => ((ev k - lam : ℝ) : ℂ)) * star U := by
    have h1 : ((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) =
        U * Matrix.diagonal (fun _ : Fin d => ((lam : ℝ) : ℂ)) * star U := by
      rw [← Matrix.smul_one_eq_diagonal, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul, hUUstar]
    conv_lhs => rw [hH_spec, h1]
    rw [← Matrix.sub_mul, ← Matrix.mul_sub]
    congr 2
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  change (H - ((lam : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef
  rw [hdiag]
  have hD : (Matrix.diagonal (fun k : Fin d => ((ev k - lam : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro k
    exact complex_ofReal_nonneg (sub_nonneg.mpr (lambdaMin_le_eigenvalue hd hH k))
  exact posSemidef_conj_unitary U _ hD

/-- For every density matrix `ρ`, `Tr(ρ H) ≤ λ_max(H)`. -/
theorem expVal_le_lambdaMax {d : ℕ} (hd : 0 < d) {ρ H : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hH : H.IsHermitian) :
    expVal ρ H ≤ lambdaMax hd hH := by
  have hpos := expVal_nonneg_of_posSemidef hρ.1 (lambdaMax_sub_posSemidef hd hH)
  have hdiff : expVal ρ (((lambdaMax hd hH : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) - H) =
      lambdaMax hd hH - expVal ρ H := by
    simp [expVal, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul, hρ.2]
  linarith

/-- For every density matrix `ρ`, `λ_min(H) ≤ Tr(ρ H)`. -/
theorem lambdaMin_le_expVal {d : ℕ} (hd : 0 < d) {ρ H : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) (hH : H.IsHermitian) :
    lambdaMin hd hH ≤ expVal ρ H := by
  have hpos := expVal_nonneg_of_posSemidef hρ.1 (sub_lambdaMin_posSemidef hd hH)
  have hdiff : expVal ρ (H - ((lambdaMin hd hH : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)) =
      expVal ρ H - lambdaMin hd hH := by
    simp [expVal, Matrix.mul_sub, Matrix.trace_sub, Matrix.trace_smul, hρ.2]
  linarith

/-- The top eigenvector pure state attains `Tr(ρ H) = λ_max(H)`. -/
theorem exists_densityMatrix_expVal_eq_lambdaMax {d : ℕ} (hd : 0 < d)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    ∃ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ ∧ expVal ρ H = lambdaMax hd hH := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_sup' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    hH.eigenvalues
  let v : Fin d → ℂ := fun i => (hH.eigenvectorBasis k).ofLp i
  have hv_norm : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
    have h1 := hH.eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (fun t : ℝ => t ^ 2) h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), one_pow] at hsq
    simpa [v] using hsq
  refine ⟨pureDensity v, pureDensity_isDensityMatrix hv_norm, ?_⟩
  have hmul : H.mulVec v = ((hH.eigenvalues k : ℝ) : ℂ) • v := by
    simpa [v] using hH.mulVec_eigenvectorBasis k
  rw [expVal, trace_pureDensity_mul, hmul, dotProduct_smul, smul_eq_mul]
  have hdot : star v ⬝ᵥ v = 1 := by
    simp only [dotProduct, Pi.star_apply]
    have hterm : ∀ i : Fin d, star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [mul_comm, complex_mul_star_self]
    simp_rw [hterm, ← Complex.ofReal_sum, hv_norm, Complex.ofReal_one]
  rw [hdot, mul_one, Complex.ofReal_re]
  exact hk.symm

/-- The ground-state eigenvector pure state attains `Tr(ρ H) = λ_min(H)`. -/
theorem exists_densityMatrix_expVal_eq_lambdaMin {d : ℕ} (hd : 0 < d)
    {H : Matrix (Fin d) (Fin d) ℂ} (hH : H.IsHermitian) :
    ∃ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ ∧ expVal ρ H = lambdaMin hd hH := by
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_eq_inf' (Finset.univ_nonempty_iff.mpr ⟨⟨0, hd⟩⟩)
    hH.eigenvalues
  let v : Fin d → ℂ := fun i => (hH.eigenvectorBasis k).ofLp i
  have hv_norm : ∑ i : Fin d, ‖v i‖ ^ 2 = 1 := by
    have h1 := hH.eigenvectorBasis.orthonormal.1 k
    rw [EuclideanSpace.norm_eq] at h1
    have hsq := congrArg (fun t : ℝ => t ^ 2) h1
    rw [Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), one_pow] at hsq
    simpa [v] using hsq
  refine ⟨pureDensity v, pureDensity_isDensityMatrix hv_norm, ?_⟩
  have hmul : H.mulVec v = ((hH.eigenvalues k : ℝ) : ℂ) • v := by
    simpa [v] using hH.mulVec_eigenvectorBasis k
  rw [expVal, trace_pureDensity_mul, hmul, dotProduct_smul, smul_eq_mul]
  have hdot : star v ⬝ᵥ v = 1 := by
    simp only [dotProduct, Pi.star_apply]
    have hterm : ∀ i : Fin d, star (v i) * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := fun i => by
      rw [mul_comm, complex_mul_star_self]
    simp_rw [hterm, ← Complex.ofReal_sum, hv_norm, Complex.ofReal_one]
  rw [hdot, mul_one, Complex.ofReal_re]
  exact hk.symm

/-- Expectation-value vector `α_A(ρ) = (⟨A_1⟩_ρ, …, ⟨A_m⟩_ρ)` (Eq. 4). -/
def expVec {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : Fin m → ℝ :=
  fun i => expVal ρ (A i)

/-- Measurement-induced Bloch space `C(A) = {α_A(ρ) | ρ ∈ D(H)}` (Eq. 4 / Eq. S27). -/
def mibs {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) : Set (Fin m → ℝ) :=
  {α | ∃ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ ∧ expVec A ρ = α}

/-- Convex combinations of density matrices are density matrices. -/
theorem isDensityMatrix_convex_comb {d : ℕ} {ρ₁ ρ₂ : Matrix (Fin d) (Fin d) ℂ}
    (hρ₁ : IsDensityMatrix ρ₁) (hρ₂ : IsDensityMatrix ρ₂) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    IsDensityMatrix ((a : ℂ) • ρ₁ + (b : ℂ) • ρ₂) := by
  refine ⟨(hρ₁.1.smul (complex_ofReal_nonneg ha)).add
    (hρ₂.1.smul (complex_ofReal_nonneg hb)), ?_⟩
  rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul, hρ₁.2, hρ₂.2,
    smul_eq_mul, smul_eq_mul, mul_one, mul_one, ← Complex.ofReal_add, hab, Complex.ofReal_one]

/-- The measurement-induced Bloch space `C(A)` is convex. -/
theorem convex_mibs {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Convex ℝ (mibs A) := by
  intro α₁ ⟨ρ₁, hρ₁, hα₁⟩ α₂ ⟨ρ₂, hρ₂, hα₂⟩ a b ha hb hab
  refine ⟨(a : ℂ) • ρ₁ + (b : ℂ) • ρ₂, isDensityMatrix_convex_comb hρ₁ hρ₂ ha hb hab, ?_⟩
  ext i
  simp only [expVec, expVal, Matrix.add_mul, Matrix.smul_mul, Matrix.trace_add, Matrix.trace_smul,
    Complex.add_re, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rw [← hα₁, ← hα₂]
  rfl

/-- Effective observable `Ω(u) = ∑_i u_i A_i` (Eq. 10). -/
def effObs {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (u : Fin m → ℝ) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i : Fin m, ((u i : ℝ) : ℂ) • A i

theorem effObs_isHermitian {d m : ℕ} {A : Fin m → Matrix (Fin d) (Fin d) ℂ}
    (hA : ∀ i, (A i).IsHermitian) (u : Fin m → ℝ) :
    (effObs A u).IsHermitian := by
  unfold effObs
  rw [Matrix.IsHermitian, Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (hA i).eq]

/-- Euclidean inner product `⟨u, α⟩ = ∑_i u_i α_i` on `ℝ^m`. -/
def realDot {m : ℕ} (u α : Fin m → ℝ) : ℝ :=
  ∑ i : Fin m, u i * α i

/-- Linearity identity `⟨u, α_A(ρ)⟩ = Tr(ρ Ω(u))`. -/
theorem realDot_expVec_eq_expVal_effObs {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (u : Fin m → ℝ) :
    realDot u (expVec A ρ) = expVal ρ (effObs A u) := by
  simp only [realDot, expVec, expVal, effObs, Matrix.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, Complex.re_sum, smul_eq_mul,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Support function `σ_C(u) = sup_{x ∈ C} ⟨u, x⟩` (Eq. 9). -/
noncomputable def supportFunction {m : ℕ} (C : Set (Fin m → ℝ)) (u : Fin m → ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x ∈ C, realDot u x = r}

/-- **Support-Function Spectral Identity (Eqs. 9–10 of Yang & Qiao 2026)**:
For any finite family `A` of Hermitian operators on `ℂ^d` (`d > 0`) and any direction `u ∈ ℝ^m`,
`σ_{C(A)}(u) = λ_max[Ω(u)]`. -/
theorem supportFunction_mibs_eq_lambdaMax_eq10 {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian) (u : Fin m → ℝ) :
    supportFunction (mibs A) u = lambdaMax hd (effObs_isHermitian hA u) := by
  unfold supportFunction
  apply le_antisymm
  · apply csSup_le
    · obtain ⟨ρ, hρ, _⟩ := exists_densityMatrix_expVal_eq_lambdaMax hd (effObs_isHermitian hA u)
      exact ⟨realDot u (expVec A ρ), expVec A ρ, ⟨ρ, hρ, rfl⟩, rfl⟩
    · rintro r ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
      rw [realDot_expVec_eq_expVal_effObs]
      exact expVal_le_lambdaMax hd hρ (effObs_isHermitian hA u)
  · obtain ⟨ρ, hρ, hmax⟩ := exists_densityMatrix_expVal_eq_lambdaMax hd (effObs_isHermitian hA u)
    refine le_csSup ?_ ?_
    · refine ⟨lambdaMax hd (effObs_isHermitian hA u), ?_⟩
      rintro r ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
      rw [realDot_expVec_eq_expVal_effObs]
      exact expVal_le_lambdaMax hd hσ (effObs_isHermitian hA u)
    · exact ⟨expVec A ρ, ⟨ρ, hρ, rfl⟩, by rw [realDot_expVec_eq_expVal_effObs, hmax]⟩

/-- Box constraints defining the initial outer polytope `Z_0` (Eq. 13). -/
theorem mibs_box_bounds_eq13 {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    {α : Fin m → ℝ} (hα : α ∈ mibs A) (i : Fin m) :
    lambdaMin hd (hA i) ≤ α i ∧ α i ≤ lambdaMax hd (hA i) := by
  rcases hα with ⟨ρ, hρ, rfl⟩
  exact ⟨lambdaMin_le_expVal hd hρ (hA i), expVal_le_lambdaMax hd hρ (hA i)⟩

/-- **Outer-Polytope Lower Bound (Eq. 14)**:
If `F` is concave on a convex domain `S` containing finite vertex set `V` and `α` lies in the
convex hull of `V`, then `min_{v ∈ V} F(v) ≤ F(α)`. -/
theorem concave_lower_bound_vertices_eq14 {m : ℕ}
    {S : Set (Fin m → ℝ)} {F : (Fin m → ℝ) → ℝ}
    (hF : ConcaveOn ℝ S F)
    {V : Finset (Fin m → ℝ)} (hV_ne : V.Nonempty) (hVS : ↑V ⊆ S)
    {α : Fin m → ℝ} (hα_hull : α ∈ convexHull ℝ (V : Set (Fin m → ℝ))) :
    V.inf' hV_ne F ≤ F α := by
  rw [Finset.convexHull_eq] at hα_hull
  rcases hα_hull with ⟨w, hw0, hw1, hcomb⟩
  have hle : ∑ v ∈ V, w v * F v ≤ F (V.centerMass w id) := by
    have hneg := hF.neg.map_sum_le (t := V) (w := w) (p := id) hw0 hw1 (fun v hv => hVS hv)
    rw [Finset.centerMass_eq_of_sum_1 V id hw1]
    simp only [id_eq, Pi.neg_apply, smul_eq_mul, mul_neg, Finset.sum_neg_distrib] at hneg ⊢
    linarith
  have hmin : V.inf' hV_ne F ≤ ∑ v ∈ V, w v * F v := by
    calc V.inf' hV_ne F = (∑ v ∈ V, w v) * V.inf' hV_ne F := by rw [hw1, one_mul]
      _ = ∑ v ∈ V, w v * V.inf' hV_ne F := Finset.sum_mul ..
      _ ≤ ∑ v ∈ V, w v * F v :=
        Finset.sum_le_sum fun v hv => mul_le_mul_of_nonneg_left (Finset.inf'_le F hv) (hw0 v hv)
  rw [← hcomb]
  exact hmin.trans hle

/-- **Certified Upper Bound via Any Physical State (Eq. 15)**:
Every physical density matrix `ρ` (in particular a ground state of `Ω(g)`) gives an upper bound
on `inf_{α ∈ C(A)} F(α)` whenever the objective is bounded below on `C(A)`. -/
theorem upper_bound_physical_state_eq15 {d m : ℕ}
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} {F : (Fin m → ℝ) → ℝ}
    (hBdd : BddBelow (F '' mibs A)) {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    sInf (F '' mibs A) ≤ F (expVec A ρ) :=
  csInf_le hBdd ⟨expVec A ρ, ⟨ρ, hρ, rfl⟩, rfl⟩

/-- **Cutting-Plane Validity (Eq. 16)**:
For any direction `g ∈ ℝ^m`, the supporting half-space
`{α | ⟨-g, α⟩ ≤ λ_max[Ω(-g)]}` contains the entire MIBS `C(A)`. -/
theorem cutting_plane_contains_mibs_eq16 {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (g : Fin m → ℝ) {α : Fin m → ℝ} (hα : α ∈ mibs A) :
    realDot (-g) α ≤ lambdaMax hd (effObs_isHermitian hA (-g)) := by
  rcases hα with ⟨ρ, hρ, rfl⟩
  rw [realDot_expVec_eq_expVal_effObs]
  exact expVal_le_lambdaMax hd hρ (effObs_isHermitian hA (-g))

/-! ### Section 2: Variance-based uncertainty relations (End Matter Eqs. 26–28) -/

/-- Sum of variances `∑_i (⟨A_i²⟩_ρ - ⟨A_i⟩_ρ²)`. -/
def sumVariance {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) : ℝ :=
  ∑ i : Fin m, (expVal ρ (A i * A i) - (expVal ρ (A i)) ^ 2)

/-- Augmented operator family `A_0 = ∑_i A_i²`, `A_1, …, A_m` (Eq. 27). -/
def augmentedObs {d m : ℕ} (A : Fin m → Matrix (Fin d) (Fin d) ℂ) :
    Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ :=
  Fin.cons (∑ i : Fin m, A i * A i) A

/-- Concave variance objective `F(α) = α_0 - ∑_{i=1}^m α_i²` (Eq. 26). -/
def varianceObj {m : ℕ} (α : Fin (m + 1) → ℝ) : ℝ :=
  α 0 - ∑ i : Fin m, (α i.succ) ^ 2

/-- **Variance-Sum Representation (Eq. 26)**:
`∑_i Δ_ρ²(A_i) = F(α_{A_aug}(ρ))`. -/
theorem sum_variance_eq_augmented_eq26 {d m : ℕ}
    (A : Fin m → Matrix (Fin d) (Fin d) ℂ) (ρ : Matrix (Fin d) (Fin d) ℂ) :
    sumVariance A ρ = varianceObj (expVec (augmentedObs A) ρ) := by
  simp only [sumVariance, varianceObj, expVec, augmentedObs, Fin.cons_zero, Fin.cons_succ,
    expVal, Matrix.mul_sum, Matrix.trace_sum, Complex.re_sum, Finset.sum_sub_distrib]

/-- **Concavity of the Variance Objective (Eq. 28)**:
`α ↦ α_0 - ∑_i α_i²` is concave on `ℝ^{m+1}`. -/
theorem concaveOn_variance_objective_eq28 {m : ℕ} :
    ConcaveOn ℝ (Set.univ : Set (Fin (m + 1) → ℝ)) (varianceObj (m := m)) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab => ?_⟩
  simp only [varianceObj, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have hsq : ∀ i : Fin m, (a * x i.succ + b * y i.succ) ^ 2 ≤
      a * (x i.succ) ^ 2 + b * (y i.succ) ^ 2 := fun i => by
    have h : a * (x i.succ) ^ 2 + b * (y i.succ) ^ 2 - (a * x i.succ + b * y i.succ) ^ 2 =
        a * b * (x i.succ - y i.succ) ^ 2 := by
      have ha1 : a = 1 - b := by linarith
      rw [ha1]; ring
    nlinarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (x i.succ - y i.succ))]
  have hsum : ∑ i : Fin m, (a * x i.succ + b * y i.succ) ^ 2 ≤
      a * ∑ i : Fin m, (x i.succ) ^ 2 + b * ∑ i : Fin m, (y i.succ) ^ 2 := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ => hsq i
  linarith

/-! ### Section 3: Effective POVM and Multi-Measurement EURs (Eqs. 17–19, S1–S17) -/

/-- A finite-outcome POVM on `ℂ^d`: PSD effects summing to `1`. -/
def IsPOVM {d : ℕ} {ι : Type*} [Fintype ι] (E : ι → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ i, (E i).PosSemidef) ∧ ∑ i : ι, E i = 1

/-- Born-rule probability distribution `p_E(ρ)_i = Tr(E_i ρ)` (Eq. S1). -/
def bornProb {d : ℕ} {ι : Type*} (E : ι → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) (i : ι) : ℝ :=
  expVal ρ (E i)

/-- A finite probability distribution `p : ι → ℝ`. -/
def IsProbDist {ι : Type*} [Fintype ι] (p : ι → ℝ) : Prop :=
  (∀ i, 0 ≤ p i) ∧ ∑ i : ι, p i = 1

theorem bornProb_isProbDist {d : ℕ} {ι : Type*} [Fintype ι]
    {E : ι → Matrix (Fin d) (Fin d) ℂ} (hE : IsPOVM E)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    IsProbDist (bornProb E ρ) := by
  refine ⟨fun i => expVal_nonneg_of_posSemidef hρ.1 (hE.1 i), ?_⟩
  simp only [bornProb, expVal, ← Complex.re_sum, ← Matrix.trace_sum, ← Matrix.mul_sum,
    hE.2, Matrix.mul_one, hρ.2, Complex.one_re]

/-- Concatenated effective POVM `E_eff` for `N` POVMs `{A_i}` with `m_i` outcomes (Eq. S3). -/
noncomputable def effectivePOVM {d N : ℕ} {m : Fin N → ℕ}
    (E : (i : Fin N) → Fin (m i) → Matrix (Fin d) (Fin d) ℂ) :
    ((i : Fin N) × Fin (m i)) → Matrix (Fin d) (Fin d) ℂ :=
  fun ⟨i, j⟩ => (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) • E i j

/-- **Validity of the Effective POVM (Eq. S3)**:
Scaling and concatenating `N > 0` POVMs yields a valid single POVM. -/
theorem effectivePOVM_isPOVM_eqS3 {d N : ℕ} (hN : 0 < N) {m : Fin N → ℕ}
    {E : (i : Fin N) → Fin (m i) → Matrix (Fin d) (Fin d) ℂ}
    (hE : ∀ i, IsPOVM (E i)) :
    IsPOVM (effectivePOVM E) := by
  refine ⟨fun ⟨i, j⟩ => ?_, ?_⟩
  · have hpos : (0 : ℝ) ≤ (1 : ℝ) / (N : ℝ) := by positivity
    exact (hE i).1 j |>.smul (complex_ofReal_nonneg hpos)
  · simp only [effectivePOVM, Fintype.sum_sigma, ← Finset.smul_sum]
    have hsum1 : ∀ i : Fin N, ∑ j : Fin (m i), E i j = 1 := fun i => (hE i).2
    simp_rw [hsum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ N (1 : Matrix (Fin d) (Fin d) ℂ), smul_smul]
    have hN0 : ((N : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hN.ne'
    have hsc : (((1 : ℝ) / (N : ℝ) : ℝ) : ℂ) * (N : ℂ) = 1 := by
      push_cast; field_simp [hN0]
    rw [hsc, one_smul]

/-- Scaled concatenated probability distribution `q = (1/N) ⨁_i p_i` (Eq. S8). -/
noncomputable def concatDist {N : ℕ} {m : Fin N → ℕ}
    (p : (i : Fin N) → Fin (m i) → ℝ) : ((i : Fin N) × Fin (m i)) → ℝ :=
  fun ⟨i, j⟩ => p i j / (N : ℝ)

theorem bornProb_effectivePOVM_eq_concatDist {d N : ℕ} {m : Fin N → ℕ}
    (E : (i : Fin N) → Fin (m i) → Matrix (Fin d) (Fin d) ℂ)
    (ρ : Matrix (Fin d) (Fin d) ℂ) :
    bornProb (effectivePOVM E) ρ = concatDist (fun i => bornProb (E i) ρ) := by
  ext ⟨i, j⟩
  simp only [bornProb, effectivePOVM, concatDist, expVal, Matrix.mul_smul, Matrix.trace_smul,
    smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  ring

/-- `α`-order Tsallis entropy `H_α^T(p) = (1 / (1 - α)) * (∑_j p_j^α - 1)` (Eq. S7). -/
noncomputable def tsallisEntropy {ι : Type*} [Fintype ι] (α : ℝ) (p : ι → ℝ) : ℝ :=
  (∑ j : ι, (p j) ^ α - 1) / (1 - α)

/-- `α`-order Rényi entropy `H_α^R(p) = (1 / (1 - α)) * ln (∑_j p_j^α)` (Eq. S13). -/
noncomputable def renyiEntropy {ι : Type*} [Fintype ι] (α : ℝ) (p : ι → ℝ) : ℝ :=
  Real.log (∑ j : ι, (p j) ^ α) / (1 - α)

/-- Shannon entropy `H(p) = - ∑_j p_j ln p_j` (with `0 ln 0 = 0`, Eq. 17). -/
noncomputable def shannonEntropy {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  - ∑ j : ι, p j * Real.log (p j)

/-- **Exact Tsallis Decomposition Identity (Eq. S11 of Yang & Qiao 2026)**:
For `N > 0`, `α ≠ 1`, and nonnegative distributions `p_1, …, p_N`,
`∑_i H_α^T(p_i) = N^α H_α^T(q) - (N - N^α) / (1 - α)`. -/
theorem tsallis_sum_eq_effective_eqS11 {N : ℕ} (hN : 0 < N) {m : Fin N → ℕ}
    {α : ℝ} (hα1 : α ≠ 1)
    {p : (i : Fin N) → Fin (m i) → ℝ} (hp : ∀ i j, 0 ≤ p i j) :
    ∑ i : Fin N, tsallisEntropy α (p i) =
      ((N : ℝ) ^ α) * tsallisEntropy α (concatDist p) - ((N : ℝ) - (N : ℝ) ^ α) / (1 - α) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNα : (N : ℝ) ^ α ≠ 0 := (Real.rpow_pos_of_pos hNpos α).ne'
  have h1α : (1 - α) ≠ 0 := sub_ne_zero.mpr hα1.symm
  have hsum_q : ∑ x : (i : Fin N) × Fin (m i), (concatDist p x) ^ α =
      (∑ i : Fin N, ∑ j : Fin (m i), (p i j) ^ α) / (N : ℝ) ^ α := by
    rw [Fintype.sum_sigma, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [concatDist]
    exact Real.div_rpow (hp i j) hNpos.le α
  simp only [tsallisEntropy]
  rw [hsum_q, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, mul_one]
  field_simp [h1α, hNα]
  ring

/-- **Multi-Measurement Tsallis EUR (Eqs. S6, S7, S12)**:
If `h_T ≤ H_α^T(p_{E_eff}(ρ))` for a state `ρ`, then
`∑_i H_α^T(p_{A_i}(ρ)) ≥ N^α h_T - (N - N^α) / (1 - α)`. -/
theorem tsallis_eur_from_effective_eqS12 {d N : ℕ} (hN : 0 < N) {m : Fin N → ℕ}
    {α : ℝ} (hα1 : α ≠ 1)
    {E : (i : Fin N) → Fin (m i) → Matrix (Fin d) (Fin d) ℂ} (hE : ∀ i, IsPOVM (E i))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    {hT : ℝ} (hhT : hT ≤ tsallisEntropy α (bornProb (effectivePOVM E) ρ)) :
    ((N : ℝ) ^ α) * hT - ((N : ℝ) - (N : ℝ) ^ α) / (1 - α) ≤
      ∑ i : Fin N, tsallisEntropy α (bornProb (E i) ρ) := by
  have hp : ∀ i j, 0 ≤ bornProb (E i) ρ j := fun i j =>
    (bornProb_isProbDist (hE i) hρ).1 j
  rw [tsallis_sum_eq_effective_eqS11 hN hα1 hp, ← bornProb_effectivePOVM_eq_concatDist]
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hNα : 0 ≤ (N : ℝ) ^ α := (Real.rpow_pos_of_pos hNpos α).le
  linarith [mul_le_mul_of_nonneg_left hhT hNα]

/-- **Rényi–Tsallis Exact Relation (Eq. S13)**:
`H_α^R(p) = (1 / (1 - α)) ln(1 + (1 - α) H_α^T(p))`. -/
theorem renyi_eq_tsallis_eqS13 {ι : Type*} [Fintype ι] {α : ℝ} (hα1 : α ≠ 1) (p : ι → ℝ) :
    renyiEntropy α p = Real.log (1 + (1 - α) * tsallisEntropy α p) / (1 - α) := by
  have h1α : (1 - α) ≠ 0 := sub_ne_zero.mpr hα1.symm
  simp only [renyiEntropy, tsallisEntropy]
  congr 1
  congr 1
  field_simp [h1α]
  ring

/-- For any probability distribution `p` and real `α`, `∑_j p_j^α > 0`. -/
theorem sum_rpow_pos_of_isProbDist {ι : Type*} [Fintype ι] {p : ι → ℝ} (hp : IsProbDist p)
    (α : ℝ) :
    0 < ∑ j : ι, (p j) ^ α := by
  have hex : ∃ j : ι, 0 < p j := by
    by_contra h
    push Not at h
    have h0 : ∑ j : ι, p j = 0 := Finset.sum_eq_zero fun j _ => le_antisymm (h j) (hp.1 j)
    linarith [hp.2]
  obtain ⟨j₀, hj₀⟩ := hex
  exact lt_of_lt_of_le (Real.rpow_pos_of_pos hj₀ α)
    (Finset.single_le_sum (fun j _ => Real.rpow_nonneg (hp.1 j) α) (Finset.mem_univ j₀))

private lemma div_le_div_of_neg_right {a b c : ℝ} (hab : b ≤ a) (hc : c < 0) :
    a / c ≤ b / c := by
  rw [div_eq_mul_inv, div_eq_mul_inv]
  exact mul_le_mul_of_nonpos_right hab (inv_nonpos.mpr hc.le)

/-- **Strict Monotonicity of Rényi Entropy in Tsallis Entropy (Eq. S14)**:
For `α ≠ 1` and probability distributions `p, q`, `H_α^T(p) ≤ H_α^T(q)` implies
`H_α^R(p) ≤ H_α^R(q)`. -/
theorem renyi_mono_tsallis {ι : Type*} [Fintype ι] {α : ℝ} (hα1 : α ≠ 1)
    {p q : ι → ℝ} (hp : IsProbDist p) (hq : IsProbDist q)
    (hle : tsallisEntropy α p ≤ tsallisEntropy α q) :
    renyiEntropy α p ≤ renyiEntropy α q := by
  have hp_pos := sum_rpow_pos_of_isProbDist hp α
  have hq_pos := sum_rpow_pos_of_isProbDist hq α
  simp only [renyiEntropy, tsallisEntropy] at hle ⊢
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have h1α : 0 < 1 - α := sub_pos.mpr hlt
    have hsum : ∑ j : ι, (p j) ^ α ≤ ∑ j : ι, (q j) ^ α := by
      have h := (div_le_div_iff_of_pos_right h1α).mp hle
      linarith
    exact div_le_div_of_nonneg_right (Real.log_le_log hp_pos hsum) h1α.le
  · have h1α : 1 - α < 0 := sub_neg.mpr hgt
    have hsum : ∑ j : ι, (q j) ^ α ≤ ∑ j : ι, (p j) ^ α := by
      have hmul := mul_le_mul_of_nonpos_right hle h1α.le
      rw [div_mul_cancel₀ _ h1α.ne, div_mul_cancel₀ _ h1α.ne] at hmul
      linarith
    exact div_le_div_of_neg_right (Real.log_le_log hq_pos hsum) h1α

/-- **Multi-Measurement Rényi EUR from Minimal Tsallis Entropy (Eqs. S14–S16)**:
For `α ≠ 1`, if `h_T ≤ H_α^T(p_{E_eff}(ρ))` and `0 < 1 + (1 - α) h_T`, then
`H_α^R(p_{E_eff}(ρ)) ≥ (1 / (1 - α)) ln(1 + (1 - α) h_T)`. -/
theorem renyi_eur_from_tsallis_eqS15 {d N : ℕ} (hN : 0 < N) {m : Fin N → ℕ}
    {α : ℝ} (hα1 : α ≠ 1)
    {E : (i : Fin N) → Fin (m i) → Matrix (Fin d) (Fin d) ℂ} (hE : ∀ i, IsPOVM (E i))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    {hT : ℝ} (hhT : hT ≤ tsallisEntropy α (bornProb (effectivePOVM E) ρ))
    (harg : 0 < 1 + (1 - α) * hT) :
    Real.log (1 + (1 - α) * hT) / (1 - α) ≤ renyiEntropy α (bornProb (effectivePOVM E) ρ) := by
  have hp := bornProb_isProbDist (effectivePOVM_isPOVM_eqS3 hN hE) hρ
  have hsum_pos := sum_rpow_pos_of_isProbDist hp α
  rw [renyi_eq_tsallis_eqS13 hα1]
  have harg_rho : 0 < 1 + (1 - α) * tsallisEntropy α (bornProb (effectivePOVM E) ρ) := by
    have h1α : 1 - α ≠ 0 := sub_ne_zero.mpr hα1.symm
    have heq : 1 + (1 - α) * tsallisEntropy α (bornProb (effectivePOVM E) ρ) =
        ∑ x, (bornProb (effectivePOVM E) ρ x) ^ α := by
      simp only [tsallisEntropy]; field_simp [h1α]; ring
    rw [heq]; exact hsum_pos
  rcases lt_or_gt_of_ne hα1 with hlt | hgt
  · have h1α : 0 < 1 - α := sub_pos.mpr hlt
    have hineq : 1 + (1 - α) * hT ≤
        1 + (1 - α) * tsallisEntropy α (bornProb (effectivePOVM E) ρ) := by
      linarith [mul_le_mul_of_nonneg_left hhT h1α.le]
    exact div_le_div_of_nonneg_right (Real.log_le_log harg hineq) h1α.le
  · have h1α : 1 - α < 0 := sub_neg.mpr hgt
    have hineq : 1 + (1 - α) * tsallisEntropy α (bornProb (effectivePOVM E) ρ) ≤
        1 + (1 - α) * hT := by
      linarith [mul_le_mul_of_nonpos_left hhT h1α.le]
    exact div_le_div_of_neg_right (Real.log_le_log harg_rho hineq) h1α

/-- **Exact Shannon Entropy Decomposition (Eq. 17 / Eq. S17)**:
For `N > 0` probability distributions `p_1, …, p_N`,
`∑_i H(p_i) = N H(q) - N ln N`. -/
theorem shannon_sum_eq_effective {N : ℕ} (hN : 0 < N) {m : Fin N → ℕ}
    {p : (i : Fin N) → Fin (m i) → ℝ} (hp : ∀ i, IsProbDist (p i)) :
    ∑ i : Fin N, shannonEntropy (p i) =
      (N : ℝ) * shannonEntropy (concatDist p) - (N : ℝ) * Real.log (N : ℝ) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hN0 : (N : ℝ) ≠ 0 := hNpos.ne'
  have hterm : ∀ i j, (p i j / (N : ℝ)) * Real.log (p i j / (N : ℝ)) =
      (p i j * Real.log (p i j) - p i j * Real.log (N : ℝ)) / (N : ℝ) := by
    intro i j
    by_cases h0 : p i j = 0
    · simp [h0]
    · rw [Real.log_div h0 hN0]; ring
  have hq : shannonEntropy (concatDist p) =
      (∑ i : Fin N, shannonEntropy (p i)) / (N : ℝ) + Real.log (N : ℝ) := by
    simp only [shannonEntropy, concatDist]
    rw [Fintype.sum_sigma]
    have hinner : ∀ i : Fin N,
        ∑ j : Fin (m i), p i j / (N : ℝ) * Real.log (p i j / (N : ℝ)) =
        (∑ j : Fin (m i), p i j * Real.log (p i j) - Real.log (N : ℝ)) / (N : ℝ) := by
      intro i
      simp_rw [hterm]
      rw [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.sum_mul, (hp i).2, one_mul]
    simp_rw [hinner, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_neg_distrib]
    field_simp [hN0]
    ring
  rw [hq]
  field_simp [hN0]
  ring

/-- **Multi-Measurement Shannon EUR (Eq. 17 / Eq. S17)**:
If `h_E ≤ H(p_{E_eff}(ρ))`, then `∑_i H(p_{A_i}(ρ)) ≥ N h_E - N ln N`. -/
theorem shannon_eur_from_effective_eq17 {d N : ℕ} (hN : 0 < N) {m : Fin N → ℕ}
    {E : (i : Fin N) → Fin (m i) → Matrix (Fin d) (Fin d) ℂ} (hE : ∀ i, IsPOVM (E i))
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ)
    {hE_min : ℝ} (hh : hE_min ≤ shannonEntropy (bornProb (effectivePOVM E) ρ)) :
    (N : ℝ) * hE_min - (N : ℝ) * Real.log (N : ℝ) ≤
      ∑ i : Fin N, shannonEntropy (bornProb (E i) ρ) := by
  have hp : ∀ i, IsProbDist (bornProb (E i) ρ) := fun i => bornProb_isProbDist (hE i) hρ
  rw [shannon_sum_eq_effective hN hp, ← bornProb_effectivePOVM_eq_concatDist]
  have hNpos : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
  linarith [mul_le_mul_of_nonneg_left hh hNpos]

/-! ### Section 4: Certifiable Athermality & Tetrahedral POVM (Eqs. 22–24, S22–S25) -/

/-- Kullback–Leibler divergence `D_KL(p ‖ q) = ∑_i p_i ln(p_i / q_i)` (Eq. 23). -/
noncomputable def klDiv {ι : Type*} [Fintype ι] (p q : ι → ℝ) : ℝ :=
  ∑ i : ι, p i * Real.log (p i / q i)

/-- **Gibbs' Inequality (`D_KL(p ‖ q) ≥ 0`)**:
For probability distributions `p, q` with `q_i > 0` everywhere, `0 ≤ D_KL(p ‖ q)`. -/
theorem klDiv_nonneg {ι : Type*} [Fintype ι] {p q : ι → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) (hq_pos : ∀ i, 0 < q i) :
    0 ≤ klDiv p q := by
  have hterm : ∀ i : ι, p i - q i ≤ p i * Real.log (p i / q i) := by
    intro i
    rcases eq_or_lt_of_le (hp.1 i) with h0 | hpos
    · rw [← h0, zero_mul, zero_sub]
      linarith [hq_pos i]
    · have hlog := Real.log_le_sub_one_of_pos (div_pos (hq_pos i) hpos)
      have hinv : Real.log (q i / p i) = - Real.log (p i / q i) := by
        rw [Real.log_div (hq_pos i).ne' hpos.ne', Real.log_div hpos.ne' (hq_pos i).ne']
        ring
      rw [hinv] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog hpos.le
      have hsimp : p i * (q i / p i - 1) = q i - p i := by field_simp [hpos.ne']
      linarith
  calc (0 : ℝ) = ∑ i : ι, p i - ∑ i : ι, q i := by rw [hp.2, hq.2, sub_self]
    _ = ∑ i : ι, (p i - q i) := (Finset.sum_sub_distrib _ _).symm
    _ ≤ klDiv p q := Finset.sum_le_sum fun i _ => hterm i

/-- Scalar log-sum inequality for `x ↦ x ln(x / q)` (`q > 0`). -/
private lemma mul_log_div_convex_comb {q x y a b : ℝ}
    (hq : 0 < q) (hx : 0 ≤ x) (hy : 0 ≤ y) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) :
    (a * x + b * y) * Real.log ((a * x + b * y) / q) ≤
      a * (x * Real.log (x / q)) + b * (y * Real.log (y / q)) := by
  by_cases hax : a * x = 0
  · by_cases hby : b * y = 0
    · have hxterm : a * (x * Real.log (x / q)) = 0 := by
        calc a * (x * Real.log (x / q)) = (a * x) * Real.log (x / q) := by ring
          _ = 0 := by rw [hax, zero_mul]
      have hyterm : b * (y * Real.log (y / q)) = 0 := by
        calc b * (y * Real.log (y / q)) = (b * y) * Real.log (y / q) := by ring
          _ = 0 := by rw [hby, zero_mul]
      rw [hax, hby, add_zero, zero_mul, hxterm, hyterm, add_zero]
    · have hby_pos : 0 < b * y := lt_of_le_of_ne (mul_nonneg hb hy) (Ne.symm hby)
      have hb_pos : 0 < b := by
        by_contra h; push Not at h
        have hb0 : b = 0 := le_antisymm h hb
        rw [hb0, zero_mul] at hby; exact hby rfl
      have hy_pos : 0 < y := by
        by_contra h; push Not at h
        have hy0 : y = 0 := le_antisymm h hy
        rw [hy0, mul_zero] at hby; exact hby rfl
      have hlogb : Real.log b ≤ 0 := Real.log_nonpos hb (by linarith)
      have h1 : (b * y) * Real.log ((b * y) / q) =
          b * (y * Real.log (y / q)) + (b * y) * Real.log b := by
        rw [mul_div_assoc, Real.log_mul hb_pos.ne' (div_pos hy_pos hq).ne']
        ring
      have hxterm : a * (x * Real.log (x / q)) = 0 := by
        calc a * (x * Real.log (x / q)) = (a * x) * Real.log (x / q) := by ring
          _ = 0 := by rw [hax, zero_mul]
      rw [hax, zero_add, hxterm, zero_add, h1]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hby_pos.le hlogb]
  · by_cases hby : b * y = 0
    · have hax_pos : 0 < a * x := lt_of_le_of_ne (mul_nonneg ha hx) (Ne.symm hax)
      have ha_pos : 0 < a := by
        by_contra h; push Not at h
        have ha0 : a = 0 := le_antisymm h ha
        rw [ha0, zero_mul] at hax; exact hax rfl
      have hx_pos : 0 < x := by
        by_contra h; push Not at h
        have hx0 : x = 0 := le_antisymm h hx
        rw [hx0, mul_zero] at hax; exact hax rfl
      have hloga : Real.log a ≤ 0 := Real.log_nonpos ha (by linarith)
      have h1 : (a * x) * Real.log ((a * x) / q) =
          a * (x * Real.log (x / q)) + (a * x) * Real.log a := by
        rw [mul_div_assoc, Real.log_mul ha_pos.ne' (div_pos hx_pos hq).ne']
        ring
      have hyterm : b * (y * Real.log (y / q)) = 0 := by
        calc b * (y * Real.log (y / q)) = (b * y) * Real.log (y / q) := by ring
          _ = 0 := by rw [hby, zero_mul]
      rw [hby, add_zero, hyterm, add_zero, h1]
      nlinarith [mul_nonpos_of_nonneg_of_nonpos hax_pos.le hloga]
    · have hax_pos : 0 < a * x := lt_of_le_of_ne (mul_nonneg ha hx) (Ne.symm hax)
      have hby_pos : 0 < b * y := lt_of_le_of_ne (mul_nonneg hb hy) (Ne.symm hby)
      have ha_pos : 0 < a := by
        by_contra h; push Not at h
        rw [le_antisymm h ha, zero_mul] at hax; exact hax rfl
      have hb_pos : 0 < b := by
        by_contra h; push Not at h
        rw [le_antisymm h hb, zero_mul] at hby; exact hby rfl
      have hx_pos : 0 < x := by
        by_contra h; push Not at h
        rw [le_antisymm h hx, mul_zero] at hax; exact hax rfl
      have hy_pos : 0 < y := by
        by_contra h; push Not at h
        rw [le_antisymm h hy, mul_zero] at hby; exact hby rfl
      have hsum_pos : 0 < a * x + b * y := add_pos hax_pos hby_pos
      have h1 := Real.log_le_sub_one_of_pos (div_pos (mul_pos ha_pos hsum_pos) hax_pos)
      have h2 := Real.log_le_sub_one_of_pos (div_pos (mul_pos hb_pos hsum_pos) hby_pos)
      have hm1 := mul_le_mul_of_nonneg_left h1 hax_pos.le
      have hm2 := mul_le_mul_of_nonneg_left h2 hby_pos.le
      have hr1 : a * x * (a * (a * x + b * y) / (a * x) - 1) = a * (a * x + b * y) - a * x := by
        field_simp [hax_pos.ne']
      have hr2 : b * y * (b * (a * x + b * y) / (b * y) - 1) = b * (a * x + b * y) - b * y := by
        field_simp [hby_pos.ne']
      rw [hr1] at hm1
      rw [hr2] at hm2
      have hadd : a * x * Real.log (a * (a * x + b * y) / (a * x)) +
          b * y * Real.log (b * (a * x + b * y) / (b * y)) ≤ 0 := by
        have hsum0 : (a * (a * x + b * y) - a * x) + (b * (a * x + b * y) - b * y) = 0 := by
          have ha1 : a = 1 - b := by linarith
          rw [ha1]; ring
        linarith
      have hl1 : Real.log (a * (a * x + b * y) / (a * x)) =
          Real.log ((a * x + b * y) / q) - Real.log (x / q) := by
        have harg : a * (a * x + b * y) / (a * x) = ((a * x + b * y) / q) / (x / q) := by
          field_simp [ha_pos.ne', hx_pos.ne', hq.ne']
        rw [harg, Real.log_div (div_pos hsum_pos hq).ne' (div_pos hx_pos hq).ne']
      have hl2 : Real.log (b * (a * x + b * y) / (b * y)) =
          Real.log ((a * x + b * y) / q) - Real.log (y / q) := by
        have harg : b * (a * x + b * y) / (b * y) = ((a * x + b * y) / q) / (y / q) := by
          field_simp [hb_pos.ne', hy_pos.ne', hq.ne']
        rw [harg, Real.log_div (div_pos hsum_pos hq).ne' (div_pos hy_pos hq).ne']
      rw [hl1, hl2] at hadd
      linarith

/-- **Convexity of KL Divergence (Eq. 24)**:
For fixed reference distribution `q` with `q_i > 0`, `p ↦ D_KL(p ‖ q)` is convex on `{p | ∀ i, 0 ≤ p i}`. -/
theorem convexOn_klDiv {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    ConvexOn ℝ {p : ι → ℝ | ∀ i, 0 ≤ p i} (fun p => klDiv p q) := by
  refine ⟨fun x hx y hy a b ha hb _ i =>
    add_nonneg (mul_nonneg ha (hx i)) (mul_nonneg hb (hy i)),
    fun x hx y hy a b ha hb hab => ?_⟩
  simp only [klDiv, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => mul_log_div_convex_comb (hq i) (hx i) (hy i) ha hb hab

/-- **Concavity of `-D_KL(· ‖ q)` (Eq. 24)**:
Maximizing certifiable athermality `W_E^{obs}` reduces to concave minimization of `-D_KL`. -/
theorem concaveOn_neg_klDiv_eq24 {ι : Type*} [Fintype ι] {q : ι → ℝ} (hq : ∀ i, 0 < q i) :
    ConcaveOn ℝ {p : ι → ℝ | ∀ i, 0 ≤ p i} (fun p => - klDiv p q) :=
  (convexOn_klDiv hq).neg

/-- Regular tetrahedron measurement directions `u_0, u_1, u_2, u_3 ∈ ℝ³` (Eq. S22). -/
noncomputable def tetraDir : Fin 4 → Fin 3 → ℝ
  | 0, 0 => 1 / Real.sqrt 3
  | 0, 1 => 1 / Real.sqrt 3
  | 0, 2 => 1 / Real.sqrt 3
  | 1, 0 => 1 / Real.sqrt 3
  | 1, 1 => -1 / Real.sqrt 3
  | 1, 2 => -1 / Real.sqrt 3
  | 2, 0 => -1 / Real.sqrt 3
  | 2, 1 => 1 / Real.sqrt 3
  | 2, 2 => -1 / Real.sqrt 3
  | 3, 0 => -1 / Real.sqrt 3
  | 3, 1 => -1 / Real.sqrt 3
  | 3, 2 => 1 / Real.sqrt 3

theorem tetraDir_norm_sq (k : Fin 4) :
    ∑ m : Fin 3, (tetraDir k m) ^ 2 = 1 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> simp [Fin.sum_univ_three, tetraDir] <;> field_simp <;> linarith

theorem tetraDir_dot_ne {k l : Fin 4} (hkl : k ≠ l) :
    ∑ m : Fin 3, tetraDir k m * tetraDir l m = -1 / 3 := by
  have h3 : (Real.sqrt 3) ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  fin_cases k <;> fin_cases l <;>
    first
    | exact absurd rfl hkl
    | (simp [Fin.sum_univ_three, tetraDir]; field_simp; linarith)

theorem tetraDir_sum_zero (m : Fin 3) :
    ∑ k : Fin 4, tetraDir k m = 0 := by
  fin_cases m <;> simp [Fin.sum_univ_four, tetraDir] <;> ring

/-- Tetrahedral linear combinations `C_k = ∑_{m=0}^2 u_{k,m} G_m` (Eq. S23). -/
noncomputable def tetraComb {d : ℕ} (G : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (k : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  ∑ m : Fin 3, ((tetraDir k m : ℝ) : ℂ) • G m

theorem tetraComb_isHermitian {d : ℕ} {G : Fin 3 → Matrix (Fin d) (Fin d) ℂ}
    (hG : ∀ m, (G m).IsHermitian) (k : Fin 4) :
    (tetraComb G k).IsHermitian :=
  effObs_isHermitian hG (tetraDir k)

theorem tetraComb_sum_zero {d : ℕ} (G : Fin 3 → Matrix (Fin d) (Fin d) ℂ) :
    ∑ k : Fin 4, tetraComb G k = 0 := by
  unfold tetraComb
  rw [Finset.sum_comm]
  refine Finset.sum_eq_zero fun m _ => ?_
  rw [← Finset.sum_smul, ← Complex.ofReal_sum, tetraDir_sum_zero m, Complex.ofReal_zero, zero_smul]

/-- Coarse-grained 4-outcome tetrahedral POVM `E_k = (1/4)(1 + η c C_k)` (Eq. S24). -/
noncomputable def tetraPOVM {d : ℕ} (G : Fin 3 → Matrix (Fin d) (Fin d) ℂ)
    (η c : ℝ) (k : Fin 4) : Matrix (Fin d) (Fin d) ℂ :=
  ((1 / 4 : ℝ) : ℂ) • ((1 : Matrix (Fin d) (Fin d) ℂ) + ((η * c : ℝ) : ℂ) • tetraComb G k)

/-- **Validity of the Coarse-Grained Tetrahedral POVM (Eqs. S23–S25)**:
If `η ∈ [0, 1]`, `0 ≤ c`, and `0 ≤ 1 + c * λ_min(C_k)` for all `k = 0..3`, then
`{E_0, E_1, E_2, E_3}` is a valid POVM. -/
theorem tetraPOVM_isPOVM_eqS24 {d : ℕ} (hd : 0 < d)
    {G : Fin 3 → Matrix (Fin d) (Fin d) ℂ} (hG : ∀ m, (G m).IsHermitian)
    {η c : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (hc : 0 ≤ c)
    (hspec : ∀ k : Fin 4, 0 ≤ 1 + c * lambdaMin hd (tetraComb_isHermitian hG k)) :
    IsPOVM (tetraPOVM G η c) := by
  refine ⟨fun k => ?_, ?_⟩
  · have hH := tetraComb_isHermitian hG k
    have hshift : (tetraComb G k - ((lambdaMin hd hH : ℝ) : ℂ) • 1).PosSemidef :=
      sub_lambdaMin_posSemidef hd hH
    have hηc : 0 ≤ η * c := mul_nonneg hη0 hc
    have hηspec : 0 ≤ 1 + η * c * lambdaMin hd hH := by
      have h1 : 0 ≤ (1 - η) * 1 + η * (1 + c * lambdaMin hd hH) :=
        add_nonneg (mul_nonneg (sub_nonneg.mpr hη1) zero_le_one)
          (mul_nonneg hη0 (hspec k))
      linarith
    have hdecomp : (1 : Matrix (Fin d) (Fin d) ℂ) + ((η * c : ℝ) : ℂ) • tetraComb G k =
        ((1 + η * c * lambdaMin hd hH : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) +
        ((η * c : ℝ) : ℂ) • (tetraComb G k - ((lambdaMin hd hH : ℝ) : ℂ) • 1) := by
      ext i j
      simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [tetraPOVM, hdecomp]
    have hpos1 : (((1 + η * c * lambdaMin hd hH : ℝ) : ℂ) •
        (1 : Matrix (Fin d) (Fin d) ℂ)).PosSemidef :=
      Matrix.PosSemidef.one.smul (complex_ofReal_nonneg hηspec)
    have hpos2 : (((η * c : ℝ) : ℂ) •
        (tetraComb G k - ((lambdaMin hd hH : ℝ) : ℂ) • 1)).PosSemidef :=
      hshift.smul (complex_ofReal_nonneg hηc)
    exact (hpos1.add hpos2).smul (complex_ofReal_nonneg (by norm_num))
  · simp only [tetraPOVM, ← Finset.smul_sum, Finset.sum_add_distrib, ← Finset.smul_sum,
      tetraComb_sum_zero, smul_zero, add_zero, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin]
    rw [← Nat.cast_smul_eq_nsmul ℂ 4 (1 : Matrix (Fin d) (Fin d) ℂ), smul_smul]
    have hsc : ((1 / 4 : ℝ) : ℂ) * ((4 : ℕ) : ℂ) = 1 := by norm_num
    rw [hsc, one_smul]

/-! ### Section 5: Lemma 1 — Affine Isomorphism between MIBS and QPS (Eqs. S30–S42) -/

/-- Shifted positive semidefinite operators `B_i = A_i - λ_min(A_i) 1` (Eq. S31). -/
noncomputable def shiftedOp {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (i : Fin m) : Matrix (Fin d) (Fin d) ℂ :=
  A i - ((lambdaMin hd (hA i) : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ)

theorem shiftedOp_posSemidef {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian) (i : Fin m) :
    (shiftedOp hd hA i).PosSemidef :=
  sub_lambdaMin_posSemidef hd (hA i)

/-- Sum of shifted operators `∑_i B_i`. -/
noncomputable def shiftedSum {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian) :
    Matrix (Fin d) (Fin d) ℂ :=
  ∑ i : Fin m, shiftedOp hd hA i

theorem shiftedSum_posSemidef {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian) :
    (shiftedSum hd hA).PosSemidef := by
  unfold shiftedSum
  induction (Finset.univ : Finset (Fin m)) using Finset.cons_induction with
  | empty => exact Matrix.PosSemidef.zero
  | cons a s has ih =>
    rw [Finset.sum_cons]
    exact (shiftedOp_posSemidef hd hA a).add ih

/-- Spectral-norm scaling constant `κ = λ_max(∑_i B_i) = ‖∑_i B_i‖_∞` (Eq. S32). -/
noncomputable def kappaConst {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian) : ℝ :=
  lambdaMax hd (shiftedSum_posSemidef hd hA).isHermitian

theorem kappaConst_nonneg {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian) :
    0 ≤ kappaConst hd hA := by
  have hpos := shiftedSum_posSemidef hd hA
  exact (hpos.eigenvalues_nonneg ⟨0, hd⟩).trans
    (eigenvalue_le_lambdaMax hd hpos.isHermitian ⟨0, hd⟩)

private lemma eq_zero_of_eigenvalues_eq_zero {d : ℕ} {H : Matrix (Fin d) (Fin d) ℂ}
    (hH : H.IsHermitian) (hev : ∀ k : Fin d, hH.eigenvalues k = 0) : H = 0 := by
  have hspec := hH.spectral_theorem
  have hdiag : Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues : Fin d → ℂ) = 0 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [hev i]
    · simp [hij]
  rw [hspec, hdiag, map_zero]

/-- **Degenerate Case of Lemma 1**:
`κ = 0` iff every `B_i = 0` (equivalently every `A_i = λ_min(A_i) • 1`, so `C(A)` is a point). -/
theorem lemma1_kappa_eq_zero_iff {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian) :
    kappaConst hd hA = 0 ↔ ∀ i : Fin m, A i = ((lambdaMin hd (hA i) : ℝ) : ℂ) • 1 := by
  constructor
  · intro hκ
    have hpos := shiftedSum_posSemidef hd hA
    have hev0 : ∀ k : Fin d, hpos.isHermitian.eigenvalues k = 0 := fun k =>
      le_antisymm (by rw [← hκ]; exact eigenvalue_le_lambdaMax hd hpos.isHermitian k)
        (hpos.eigenvalues_nonneg k)
    have hsum0 : shiftedSum hd hA = 0 := eq_zero_of_eigenvalues_eq_zero hpos.isHermitian hev0
    intro i
    have hBi_zero : shiftedOp hd hA i = 0 := by
      have hBi_pos := shiftedOp_posSemidef hd hA i
      have hBi_ev0 : ∀ k : Fin d, hBi_pos.isHermitian.eigenvalues k = 0 := by
        intro k
        let v : Fin d → ℂ := fun a => (hBi_pos.isHermitian.eigenvectorBasis k).ofLp a
        have hdot_sum : star v ⬝ᵥ (shiftedSum hd hA).mulVec v = 0 := by
          rw [hsum0, Matrix.zero_mulVec, dotProduct_zero]
        have hdot_expand : star v ⬝ᵥ (shiftedSum hd hA).mulVec v =
            ∑ j : Fin m, star v ⬝ᵥ (shiftedOp hd hA j).mulVec v := by
          simp only [shiftedSum, Matrix.sum_mulVec, dotProduct_sum]
        have hre : ∑ j : Fin m, (star v ⬝ᵥ (shiftedOp hd hA j).mulVec v).re = 0 := by
          have := congrArg Complex.re (hdot_expand.symm.trans hdot_sum)
          simpa [Complex.re_sum] using this
        have hre_nonneg : ∀ j : Fin m, 0 ≤ (star v ⬝ᵥ (shiftedOp hd hA j).mulVec v).re :=
          fun j => (Complex.nonneg_iff.mp
            ((Matrix.posSemidef_iff_dotProduct_mulVec.mp (shiftedOp_posSemidef hd hA j)).2 v)).1
        have hi0 : (star v ⬝ᵥ (shiftedOp hd hA i).mulVec v).re = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hre_nonneg j)).mp hre i (Finset.mem_univ i)
        have hmul : (shiftedOp hd hA i).mulVec v =
            ((hBi_pos.isHermitian.eigenvalues k : ℝ) : ℂ) • v := by
          simpa [v] using hBi_pos.isHermitian.mulVec_eigenvectorBasis k
        have hv_norm : ∑ a : Fin d, ‖v a‖ ^ 2 = 1 := by
          have h1 := hBi_pos.isHermitian.eigenvectorBasis.orthonormal.1 k
          rw [EuclideanSpace.norm_eq] at h1
          have hsq := congrArg (fun t : ℝ => t ^ 2) h1
          rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), one_pow] at hsq
          simpa [v] using hsq
        have hdot_v : star v ⬝ᵥ v = 1 := by
          simp only [dotProduct, Pi.star_apply]
          have hterm : ∀ a : Fin d, star (v a) * v a = ((‖v a‖ ^ 2 : ℝ) : ℂ) := fun a => by
            rw [mul_comm, complex_mul_star_self]
          simp_rw [hterm, ← Complex.ofReal_sum, hv_norm, Complex.ofReal_one]
        rw [hmul, dotProduct_smul, hdot_v, smul_eq_mul, mul_one, Complex.ofReal_re] at hi0
        exact hi0
      exact eq_zero_of_eigenvalues_eq_zero hBi_pos.isHermitian hBi_ev0
    exact sub_eq_zero.mp hBi_zero
  · intro hA_scalar
    have hsum0 : shiftedSum hd hA = 0 := by
      unfold shiftedSum shiftedOp
      refine Finset.sum_eq_zero fun i _ => ?_
      exact sub_eq_zero.mpr (hA_scalar i)
    have hpos := shiftedSum_posSemidef hd hA
    have hev0 : ∀ k : Fin d, hpos.isHermitian.eigenvalues k = 0 := by
      intro k
      let v : Fin d → ℂ := fun a => (hpos.isHermitian.eigenvectorBasis k).ofLp a
      have hmul : (shiftedSum hd hA).mulVec v =
          ((hpos.isHermitian.eigenvalues k : ℝ) : ℂ) • v := by
        simpa [v] using hpos.isHermitian.mulVec_eigenvectorBasis k
      have hmul0 : ((hpos.isHermitian.eigenvalues k : ℝ) : ℂ) • v = 0 := by
        calc ((hpos.isHermitian.eigenvalues k : ℝ) : ℂ) • v
            = (shiftedSum hd hA).mulVec v := hmul.symm
          _ = (0 : Matrix (Fin d) (Fin d) ℂ).mulVec v := congrArg (fun M => M.mulVec v) hsum0
          _ = 0 := Matrix.zero_mulVec v
      have hv_norm : ∑ a : Fin d, ‖v a‖ ^ 2 = 1 := by
        have h1 := hpos.isHermitian.eigenvectorBasis.orthonormal.1 k
        rw [EuclideanSpace.norm_eq] at h1
        have hsq := congrArg (fun t : ℝ => t ^ 2) h1
        rw [Real.sq_sqrt (Finset.sum_nonneg fun a _ => sq_nonneg _), one_pow] at hsq
        simpa [v] using hsq
      have hdot_v : star v ⬝ᵥ v = 1 := by
        simp only [dotProduct, Pi.star_apply]
        have hterm : ∀ a : Fin d, star (v a) * v a = ((‖v a‖ ^ 2 : ℝ) : ℂ) := fun a => by
          rw [mul_comm, complex_mul_star_self]
        simp_rw [hterm, ← Complex.ofReal_sum, hv_norm, Complex.ofReal_one]
      have h0 : star v ⬝ᵥ (((hpos.isHermitian.eigenvalues k : ℝ) : ℂ) • v) = 0 := by
        rw [hmul0, dotProduct_zero]
      rw [dotProduct_smul, hdot_v, smul_eq_mul, mul_one] at h0
      exact_mod_cast h0
    unfold kappaConst lambdaMax
    let k0 : Fin d := ⟨0, hd⟩
    exact le_antisymm
      (Finset.sup'_le _ _ fun k _ => by rw [hev0 k])
      (by rw [← hev0 k0]; exact Finset.le_sup' _ (Finset.mem_univ k0))

/-- The `(m + 1)`-outcome POVM constructed in Lemma 1 (Eqs. S33–S34):
index `0` is `E_0 = 1 - ∑_{i=1}^m E_i`, and index `i.succ` is `E_i = (1/κ) B_i`. -/
noncomputable def lemma1POVM {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian) :
    Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ :=
  Fin.cons
    (1 - (((1 : ℝ) / kappaConst hd hA : ℝ) : ℂ) • shiftedSum hd hA)
    (fun i => (((1 : ℝ) / kappaConst hd hA : ℝ) : ℂ) • shiftedOp hd hA i)

/-- **Lemma 1 Part 1 — Validity of the Induced POVM (Eqs. S33–S34, S38–S39)**:
Whenever `κ > 0`, `{E_0, E_1, …, E_m}` is a valid POVM. -/
theorem lemma1_isPOVM_eqS33 {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (hκ : 0 < kappaConst hd hA) :
    IsPOVM (lemma1POVM hd hA) := by
  refine ⟨fun k => ?_, ?_⟩
  · refine Fin.cases ?_ (fun i => ?_) k
    · simp only [lemma1POVM, Fin.cons_zero]
      have hdiff : (((kappaConst hd hA : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
          shiftedSum hd hA).PosSemidef :=
        lambdaMax_sub_posSemidef hd (shiftedSum_posSemidef hd hA).isHermitian
      have hEq : (1 : Matrix (Fin d) (Fin d) ℂ) -
          (((1 : ℝ) / kappaConst hd hA : ℝ) : ℂ) • shiftedSum hd hA =
          (((1 : ℝ) / kappaConst hd hA : ℝ) : ℂ) •
            (((kappaConst hd hA : ℝ) : ℂ) • (1 : Matrix (Fin d) (Fin d) ℂ) -
              shiftedSum hd hA) := by
        rw [smul_sub, smul_smul]
        have hκ0 : ((kappaConst hd hA : ℝ) : ℂ) ≠ 0 := by exact_mod_cast hκ.ne'
        have h1 : (((1 : ℝ) / kappaConst hd hA : ℝ) : ℂ) * ((kappaConst hd hA : ℝ) : ℂ) = 1 := by
          push_cast; field_simp [hκ0]
        rw [h1, one_smul]
      rw [hEq]
      exact hdiff.smul (complex_ofReal_nonneg (by positivity))
    · simp only [lemma1POVM, Fin.cons_succ]
      exact (shiftedOp_posSemidef hd hA i).smul (complex_ofReal_nonneg (by positivity))
  · rw [Fin.sum_univ_succ]
    simp only [lemma1POVM, Fin.cons_zero, Fin.cons_succ, ← Finset.smul_sum]
    change (1 - (((1 : ℝ) / kappaConst hd hA : ℝ) : ℂ) • shiftedSum hd hA) +
      (((1 : ℝ) / kappaConst hd hA : ℝ) : ℂ) • shiftedSum hd hA = 1
    abel

/-- Reduced quantum probability space `P(E) ⊆ ℝ^m` omitting `p_0` (Eq. S35). -/
def reducedQPS {d m : ℕ} (E : Fin (m + 1) → Matrix (Fin d) (Fin d) ℂ) : Set (Fin m → ℝ) :=
  {p | ∃ ρ : Matrix (Fin d) (Fin d) ℂ, IsDensityMatrix ρ ∧
    (fun i => bornProb E ρ i.succ) = p}

/-- Forward affine map `Φ_i(α) = (α_i - λ_min(A_i)) / κ` (Eq. S36). -/
noncomputable def lemma1Map {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (α : Fin m → ℝ) : Fin m → ℝ :=
  fun i => (α i - lambdaMin hd (hA i)) / kappaConst hd hA

/-- Inverse affine map `Φ⁻¹_i(p) = κ p_i + λ_min(A_i)` (Eq. S37). -/
noncomputable def lemma1Inv {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (p : Fin m → ℝ) : Fin m → ℝ :=
  fun i => kappaConst hd hA * p i + lambdaMin hd (hA i)

theorem lemma1Inv_comp_map {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (hκ : 0 < kappaConst hd hA) (α : Fin m → ℝ) :
    lemma1Inv hd hA (lemma1Map hd hA α) = α := by
  ext i
  simp only [lemma1Inv, lemma1Map]
  field_simp [hκ.ne']
  ring

theorem lemma1Map_comp_inv {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (hκ : 0 < kappaConst hd hA) (p : Fin m → ℝ) :
    lemma1Map hd hA (lemma1Inv hd hA p) = p := by
  ext i
  simp only [lemma1Inv, lemma1Map]
  field_simp [hκ.ne']
  ring

/-- `Φ` preserves affine combinations (is an affine map). -/
theorem lemma1Map_affine {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (α β : Fin m → ℝ) {a b : ℝ} (hab : a + b = 1) :
    lemma1Map hd hA (a • α + b • β) = a • lemma1Map hd hA α + b • lemma1Map hd hA β := by
  ext i
  simp only [lemma1Map, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  have h1 : a * α i + b * β i - lambdaMin hd (hA i) =
      a * (α i - lambdaMin hd (hA i)) + b * (β i - lambdaMin hd (hA i)) := by
    have : (a + b) * lambdaMin hd (hA i) = lambdaMin hd (hA i) := by rw [hab, one_mul]
    linarith
  rw [h1, add_div, mul_div_assoc, mul_div_assoc]

/-- Pointwise state correspondence `p_i = Φ_i(α_A(ρ))` (Eq. S40). -/
theorem lemma1_bornProb_eq_map_expVec {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    {ρ : Matrix (Fin d) (Fin d) ℂ} (hρ : IsDensityMatrix ρ) :
    (fun i => bornProb (lemma1POVM hd hA) ρ i.succ) = lemma1Map hd hA (expVec A ρ) := by
  ext i
  simp only [bornProb, lemma1POVM, Fin.cons_succ, lemma1Map, expVec, shiftedOp, expVal,
    Matrix.mul_smul, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub,
    hρ.2, smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.sub_re, mul_one]
  ring

/-- **Lemma 1 Part 2 — Exact Image Identity `Φ(C(A)) = P(E)` (Eqs. S36–S40)**:
The invertible affine map `Φ` maps the MIBS `C(A)` bijectively onto the reduced QPS `P(E)`. -/
theorem lemma1_mibs_qps_image_eqS40 {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian) :
    lemma1Map hd hA '' mibs A = reducedQPS (lemma1POVM hd hA) := by
  ext p
  constructor
  · rintro ⟨_, ⟨ρ, hρ, rfl⟩, rfl⟩
    exact ⟨ρ, hρ, lemma1_bornProb_eq_map_expVec hd hA hρ⟩
  · rintro ⟨ρ, hρ, rfl⟩
    exact ⟨expVec A ρ, ⟨ρ, hρ, rfl⟩, (lemma1_bornProb_eq_map_expVec hd hA hρ).symm⟩

/-- **Lemma 1 Part 3 — Optimization Equivalence between MIBS and QPS (Eqs. S41–S42)**:
For any objective functional `F : ℝ^m → ℝ` and `κ > 0`,
`inf_{α ∈ C(A)} F(α) = inf_{p ∈ P(E)} F(Φ⁻¹(p))`. -/
theorem lemma1_optimization_equiv_eqS42 {d m : ℕ} (hd : 0 < d)
    {A : Fin m → Matrix (Fin d) (Fin d) ℂ} (hA : ∀ i, (A i).IsHermitian)
    (hκ : 0 < kappaConst hd hA) (F : (Fin m → ℝ) → ℝ) :
    sInf (F '' mibs A) = sInf ((F ∘ lemma1Inv hd hA) '' reducedQPS (lemma1POVM hd hA)) := by
  congr 1
  rw [← lemma1_mibs_qps_image_eqS40 hd hA, Set.image_image]
  ext y
  simp only [Set.mem_image, Function.comp_apply, lemma1Inv_comp_map hd hA hκ]

end

end QatlibQuantumInformation.Papers.GeoOptUR26
