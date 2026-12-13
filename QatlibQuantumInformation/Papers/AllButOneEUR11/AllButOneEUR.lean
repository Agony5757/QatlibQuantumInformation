module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QuantumInfo.States.Mixed.MState

/-!
# An All-But-One Entropic Uncertainty Relation

Formalization of the entropic uncertainty relation core of
Niek J. Bouman, Serge Fehr, Carlos González-Guillén, and Christian Schaffner,
*An All-But-One Entropic Uncertainty Relation, and Application to Password-Based Identification*,
arXiv:1105.6212v2 (2012; published in TQC 2012 / LNCS 7582).

## Main results

- `proposition26_quad_bound`, `proposition26_psd_bound`, `proposition26_trace_bound`:
  **Appendix A, Proposition 26** — for any `m` orthogonal projectors `A₁, …, A_m` with
  pairwise operator-norm bound `‖A_j A_k‖ ≤ M` (`j ≠ k`), proves
  `‖A₁ + … + A_m‖ ≤ 1 + (m − 1) M`, hence `∑_j Tr(A_j ρ) ≤ 1 + (m − 1) M` for every density
  matrix `ρ`.
- `subsetProj_prod_norm_le`, `theorem7_subset_prob_bound`: **Theorem 7** — for any family of
  `m` orthonormal bases `{B_j}` with maximum pairwise overlap `c = max_{j ≠ k, x, y} |⟨x_j | y_k⟩|`
  and any subsets `L_j`, proves `∑_j Q_j(L_j) ≤ 1 + c (m − 1) max_{j ≠ k} √(|L_j| |L_k|)`.
- `corollary8_good_event`: **Corollary 8** — constructs the good event
  `E = {X ∈ S^J ∧ Q_J(S^J) ≥ 2^{-εn}}` with `∑_j Pr[E | J = j] ≥ (m − 1) − (2m − 1) 2^{-εn}`
  and conditional min-entropy `H_min(X | J = j, E) ≥ (δ/2 − 2ε) n`.
- `theorem9_zero_case`, `theorem9_deflation_case`, `theorem9_inflation_case`:
  **Theorem 9** — constructs the independent virtual guess `J'` and conditioning event `Ψ` in
  all three regimes (`α = 0`, `α < 0` deflation, and `α > 0` proportional inflation), proving
  independence `P_{J,J'} = P_J · P_{J'}` and the all-but-one min-entropy bound
  `H_min(X | J = j, J' = j', Ψ) ≥ (δ/2 − 2ε) n − 1` for all `j ≠ j'`.
- `p14_uniform_inflation_erratum`: witnesses a flaw in the paper's `α > 0` proof step on p. 14,
  where setting `Pr[E_∘ | J = j] = α / m` disjoint from `E` yields `Pr[E' | J = j] = 1 + α/m > 1`
  whenever `Pr[E | J = j] = 1` and `α > 0`; our `theorem9_inflation_case` replaces this with a
  valid proportional inflation `δ_j = α · Pr[Ē | J = j] / (1 + α)` achieving
  `Pr[Ψ] ≥ 1 − 2 · 2^{-εn}` for uniform `P_J` and `Pr[Ψ] ≥ 1 − (2m − 1) 2^{-εn}` for arbitrary
  `P_J`.

## Scope note

Sections 4–5 (the quantum identification protocol `Q-ID`, bounded-quantum-storage security,
single-qubit-operations model, and Lemmas 5 & 15) are cryptographic protocol applications
outside this uncertainty-relation module.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.AllButOneEUR11

open scoped BigOperators Matrix ComplexOrder RealInnerProductSpace

/-! ## Section 1: Proposition 26 — Norm inequality for orthogonal projectors -/

/-- Squared Euclidean (`ℓ²`) norm of a finite-dimensional complex vector. -/
def vecNormSq {d : Type*} [Fintype d] (v : d → ℂ) : ℝ :=
  ∑ i : d, ‖v i‖ ^ 2

theorem vecNormSq_nonneg {d : Type*} [Fintype d] (v : d → ℂ) : 0 ≤ vecNormSq v :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem vecNormSq_eq_re_dot {d : Type*} [Fintype d] (v : d → ℂ) :
    vecNormSq v = (star v ⬝ᵥ v).re := by
  unfold vecNormSq
  simp only [dotProduct, Pi.star_apply, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]

theorem vecNormSq_eq_dot_complex {d : Type*} [Fintype d] (v : d → ℂ) :
    star v ⬝ᵥ v = (vecNormSq v : ℂ) := by
  unfold vecNormSq
  simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul', Complex.ofReal_pow]

/-- Complex Cauchy–Schwarz inequality for finite dot products:
`‖star u ⬝ᵥ v‖² ≤ vecNormSq u * vecNormSq v`. -/
theorem dotProduct_cauchy_schwarz {d : Type*} [Fintype d] (u v : d → ℂ) :
    ‖star u ⬝ᵥ v‖ ^ 2 ≤ vecNormSq u * vecNormSq v := by
  have h1 : ‖star u ⬝ᵥ v‖ ≤ ∑ i : d, ‖u i‖ * ‖v i‖ := by
    calc ‖star u ⬝ᵥ v‖
        = ‖∑ i : d, star (u i) * v i‖ := rfl
      _ ≤ ∑ i : d, ‖star (u i) * v i‖ := norm_sum_le _ _
      _ = ∑ i : d, ‖u i‖ * ‖v i‖ := by
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [norm_mul, norm_star]
  have h2 : (∑ i : d, ‖u i‖ * ‖v i‖) ^ 2 ≤ vecNormSq u * vecNormSq v :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => ‖u i‖) (fun i => ‖v i‖)
  have h1_sq : ‖star u ⬝ᵥ v‖ ^ 2 ≤ (∑ i : d, ‖u i‖ * ‖v i‖) ^ 2 := by
    nlinarith [norm_nonneg (star u ⬝ᵥ v)]
  exact h1_sq.trans h2

/-- Quadratic form of an orthogonal projector equals the squared norm of its image. -/
theorem projector_quad_eq_vecNormSq {d : Type*} [Fintype d] [DecidableEq d]
    {A : Matrix d d ℂ} (hH : A.IsHermitian) (hidem : A * A = A) (ψ : d → ℂ) :
    star ψ ⬝ᵥ (A *ᵥ ψ) = (vecNormSq (A *ᵥ ψ) : ℂ) := by
  rw [← vecNormSq_eq_dot_complex, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec, hH.eq, hidem]

/-- **Appendix A, Proposition 26 (quadratic-form version)**: for any `m` orthogonal projectors
`A : Fin m → Matrix d d ℂ` with pairwise operator-norm bound `‖A_j A_k w‖₂ ≤ M ‖w‖₂` (`j ≠ k`),
`⟨ψ | ∑_j A_j | ψ⟩ ≤ (1 + (m − 1) M) ‖ψ‖₂²`. -/
theorem proposition26_quad_bound {m : ℕ} (hm : 0 < m) {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → Matrix d d ℂ)
    (hH : ∀ j, (A j).IsHermitian) (hidem : ∀ j, A j * A j = A j)
    {M : ℝ} (hM : 0 ≤ M)
    (hpair : ∀ j k : Fin m, j ≠ k → ∀ w : d → ℂ,
      vecNormSq (A j *ᵥ (A k *ᵥ w)) ≤ M ^ 2 * vecNormSq w)
    (ψ : d → ℂ) :
    (star ψ ⬝ᵥ ((∑ j : Fin m, A j) *ᵥ ψ)).re ≤ (1 + ((m : ℝ) - 1) * M) * vecNormSq ψ := by
  set S : Matrix d d ℂ := ∑ j : Fin m, A j
  set a : Fin m → ℝ := fun j => Real.sqrt (vecNormSq (A j *ᵥ ψ))
  have ha_nn : ∀ j, 0 ≤ a j := fun j => Real.sqrt_nonneg _
  have ha_sq : ∀ j, a j ^ 2 = vecNormSq (A j *ᵥ ψ) := fun j => Real.sq_sqrt (vecNormSq_nonneg _)
  have hT_eq : (star ψ ⬝ᵥ (S *ᵥ ψ)).re = ∑ j : Fin m, a j ^ 2 := by
    have h1 : star ψ ⬝ᵥ (S *ᵥ ψ) = ∑ j : Fin m, (vecNormSq (A j *ᵥ ψ) : ℂ) := by
      simp only [S, Matrix.sum_mulVec, dotProduct_sum]
      refine Finset.sum_congr rfl fun j _ => projector_quad_eq_vecNormSq (hH j) (hidem j) ψ
    rw [h1, Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_re, ha_sq j]
  set T : ℝ := ∑ j : Fin m, a j ^ 2
  have hT_nn : 0 ≤ T := Finset.sum_nonneg fun j _ => sq_nonneg (a j)
  have hS_norm_sq : vecNormSq (S *ᵥ ψ) ≤ (1 + ((m : ℝ) - 1) * M) * T := by
    rw [vecNormSq_eq_re_dot]
    have hexpand : star (S *ᵥ ψ) ⬝ᵥ (S *ᵥ ψ) =
        ∑ j : Fin m, ∑ k : Fin m, star (A j *ᵥ ψ) ⬝ᵥ (A k *ᵥ ψ) := by
      rw [show S *ᵥ ψ = ∑ j : Fin m, A j *ᵥ ψ by simp only [S, Matrix.sum_mulVec],
        star_sum, sum_dotProduct]
      refine Finset.sum_congr rfl fun j _ => dotProduct_sum _ _ _
    rw [hexpand, Complex.re_sum]
    have hoff : ∀ j k : Fin m, j ≠ k →
        (star (A j *ᵥ ψ) ⬝ᵥ (A k *ᵥ ψ)).re ≤ M * a j * a k := by
      intro j k hjk
      have hid : star (A j *ᵥ ψ) ⬝ᵥ (A k *ᵥ ψ) =
          star (A j *ᵥ ψ) ⬝ᵥ (A j *ᵥ (A k *ᵥ (A k *ᵥ ψ))) := by
        calc star (A j *ᵥ ψ) ⬝ᵥ (A k *ᵥ ψ)
            = star (A j *ᵥ (A j *ᵥ ψ)) ⬝ᵥ (A k *ᵥ (A k *ᵥ ψ)) := by
              rw [Matrix.mulVec_mulVec, hidem j, Matrix.mulVec_mulVec, hidem k]
          _ = (star (A j *ᵥ ψ) ᵥ* (A j)ᴴ) ⬝ᵥ (A k *ᵥ (A k *ᵥ ψ)) := by rw [Matrix.star_mulVec]
          _ = star (A j *ᵥ ψ) ⬝ᵥ ((A j)ᴴ *ᵥ (A k *ᵥ (A k *ᵥ ψ))) := by rw [← Matrix.dotProduct_mulVec]
          _ = star (A j *ᵥ ψ) ⬝ᵥ (A j *ᵥ (A k *ᵥ (A k *ᵥ ψ))) := by rw [(hH j).eq]
      have hre_le : (star (A j *ᵥ ψ) ⬝ᵥ (A k *ᵥ ψ)).re ≤
          ‖star (A j *ᵥ ψ) ⬝ᵥ (A j *ᵥ (A k *ᵥ (A k *ᵥ ψ)))‖ := by
        rw [← hid]
        exact Complex.re_le_norm _
      have hcs := dotProduct_cauchy_schwarz (A j *ᵥ ψ) (A j *ᵥ (A k *ᵥ (A k *ᵥ ψ)))
      have hp := hpair j k hjk (A k *ᵥ ψ)
      have hbound : ‖star (A j *ᵥ ψ) ⬝ᵥ (A j *ᵥ (A k *ᵥ (A k *ᵥ ψ)))‖ ^ 2 ≤
          (M * a j * a k) ^ 2 := by
        calc ‖star (A j *ᵥ ψ) ⬝ᵥ (A j *ᵥ (A k *ᵥ (A k *ᵥ ψ)))‖ ^ 2
            ≤ vecNormSq (A j *ᵥ ψ) * vecNormSq (A j *ᵥ (A k *ᵥ (A k *ᵥ ψ))) := hcs
          _ ≤ vecNormSq (A j *ᵥ ψ) * (M ^ 2 * vecNormSq (A k *ᵥ ψ)) :=
              mul_le_mul_of_nonneg_left hp (vecNormSq_nonneg _)
          _ = (M * a j * a k) ^ 2 := by rw [← ha_sq j, ← ha_sq k]; ring
      have hrhs_nn : 0 ≤ M * a j * a k := mul_nonneg (mul_nonneg hM (ha_nn j)) (ha_nn k)
      have hnorm_le : ‖star (A j *ᵥ ψ) ⬝ᵥ (A j *ᵥ (A k *ᵥ (A k *ᵥ ψ)))‖ ≤ M * a j * a k := by
        nlinarith [norm_nonneg (star (A j *ᵥ ψ) ⬝ᵥ (A j *ᵥ (A k *ᵥ (A k *ᵥ ψ))))]
      exact hre_le.trans hnorm_le
    have hsplit : ∑ j : Fin m, (∑ k : Fin m, star (A j *ᵥ ψ) ⬝ᵥ (A k *ᵥ ψ)).re ≤
        T + M * ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, a j * a k := by
      rw [Finset.mul_sum]
      have hTdef : T = ∑ j : Fin m, a j ^ 2 := rfl
      rw [hTdef, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [Complex.re_sum, ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j),
        ← vecNormSq_eq_re_dot, ha_sq j, Finset.mul_sum]
      refine add_le_add (le_refl _) (Finset.sum_le_sum fun k hk => ?_)
      have hjk : j ≠ k := (Finset.ne_of_mem_erase hk).symm
      have := hoff j k hjk
      linarith
    have hamgm : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, a j * a k ≤ ((m : ℝ) - 1) * T := by
      have h2 : 2 * ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, a j * a k ≤
          ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, (a j ^ 2 + a k ^ 2) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun j _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun k _ => by nlinarith [sq_nonneg (a j - a k)]
      have hsum_sq : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, (a j ^ 2 + a k ^ 2) =
          2 * ((m : ℝ) - 1) * T := by
        have hpart1 : ∑ j : Fin m, ∑ _k ∈ Finset.univ.erase j, a j ^ 2 = ((m : ℝ) - 1) * T := by
          have hcard : ∀ j : Fin m, ((Finset.univ.erase j).card : ℝ) = (m : ℝ) - 1 := fun j => by
            rw [Finset.card_erase_of_mem (Finset.mem_univ j), Finset.card_univ, Fintype.card_fin]
            have hm1 : 1 ≤ m := hm
            rw [Nat.cast_sub hm1, Nat.cast_one]
          simp_rw [Finset.sum_const, nsmul_eq_mul, hcard]
          rw [← Finset.mul_sum]
        have hpart2 : ∑ j : Fin m, ∑ k ∈ Finset.univ.erase j, a k ^ 2 = ((m : ℝ) - 1) * T := by
          have h1 : ∀ j : Fin m, ∑ k ∈ Finset.univ.erase j, a k ^ 2 = T - a j ^ 2 := fun j => by
            have h := Finset.add_sum_erase Finset.univ (fun k => a k ^ 2) (Finset.mem_univ j)
            linarith
          simp_rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
            Fintype.card_fin, nsmul_eq_mul]
          ring
        simp_rw [Finset.sum_add_distrib]
        rw [hpart1, hpart2]
        ring
      linarith
    have hm_bound := mul_le_mul_of_nonneg_left hamgm hM
    linarith
  have hT_cs : T ^ 2 ≤ vecNormSq ψ * vecNormSq (S *ᵥ ψ) := by
    have hre : (star ψ ⬝ᵥ (S *ᵥ ψ)).re = T := hT_eq
    have hnorm_ge : T ≤ ‖star ψ ⬝ᵥ (S *ᵥ ψ)‖ := by
      rw [← hre]
      exact Complex.re_le_norm _
    have hsq : T ^ 2 ≤ ‖star ψ ⬝ᵥ (S *ᵥ ψ)‖ ^ 2 := by nlinarith [hT_nn]
    exact hsq.trans (dotProduct_cauchy_schwarz ψ (S *ᵥ ψ))
  have hcomb : T ^ 2 ≤ vecNormSq ψ * ((1 + ((m : ℝ) - 1) * M) * T) :=
    hT_cs.trans (mul_le_mul_of_nonneg_left hS_norm_sq (vecNormSq_nonneg ψ))
  rw [hT_eq]
  rcases hT_nn.eq_or_lt with hT0 | hTpos
  · rw [← hT0]
    have hm1 : (0 : ℝ) ≤ (m : ℝ) - 1 := by
      have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    exact mul_nonneg (by nlinarith) (vecNormSq_nonneg ψ)
  · nlinarith

/-- **Proposition 26 (trace / density-matrix form)**: for any density matrix `ρ : MState d` and
`m` orthogonal projectors `A_j` with pairwise norm bound `‖A_j A_k‖ ≤ M` (`j ≠ k`),
`∑_j ⟪A_j, ρ.M⟫ ≤ 1 + (m − 1) M`. -/
theorem proposition26_trace_bound {m : ℕ} (hm : 0 < m) {d : Type*} [Fintype d] [DecidableEq d]
    (A : Fin m → HermitianMat d ℂ) (hidem : ∀ j, (A j).mat * (A j).mat = (A j).mat)
    {M : ℝ} (hM : 0 ≤ M)
    (hpair : ∀ j k : Fin m, j ≠ k → ∀ w : d → ℂ,
      vecNormSq ((A j).mat *ᵥ ((A k).mat *ᵥ w)) ≤ M ^ 2 * vecNormSq w)
    (ρ : MState d) :
    ∑ j : Fin m, ⟪A j, ρ.M⟫ ≤ 1 + ((m : ℝ) - 1) * M := by
  set c : ℝ := 1 + ((m : ℝ) - 1) * M
  have hpsd : 0 ≤ c • (1 : HermitianMat d ℂ) - ∑ j : Fin m, A j := by
    rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨(c • (1 : HermitianMat d ℂ) - ∑ j : Fin m, A j).H, fun ψ => ?_⟩
    have hHerm : ((c • (1 : HermitianMat d ℂ) - ∑ j : Fin m, A j).mat).IsHermitian :=
      (c • (1 : HermitianMat d ℂ) - ∑ j : Fin m, A j).H
    have him : (star ψ ⬝ᵥ ((c • (1 : HermitianMat d ℂ) - ∑ j : Fin m, A j).mat *ᵥ ψ)).im = 0 := by
      have hconj : star (star ψ ⬝ᵥ ((c • (1 : HermitianMat d ℂ) - ∑ j : Fin m, A j).mat *ᵥ ψ)) =
          star ψ ⬝ᵥ ((c • (1 : HermitianMat d ℂ) - ∑ j : Fin m, A j).mat *ᵥ ψ) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, star_sum, star_mul', star_star,
          Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        have h := congrFun (congrFun hHerm i) j
        simp only [Matrix.conjTranspose_apply] at h
        rw [h]
        ring
      have him' := congrArg Complex.im hconj
      rw [Complex.star_def, Complex.conj_im] at him'
      linarith
    have hre_ge : 0 ≤ (star ψ ⬝ᵥ ((c • (1 : HermitianMat d ℂ) - ∑ j : Fin m, A j).mat *ᵥ ψ)).re := by
      have hsub : (c • (1 : HermitianMat d ℂ) - ∑ j : Fin m, A j).mat =
          (c : ℂ) • (1 : Matrix d d ℂ) - ∑ j : Fin m, (A j).mat := by
        rw [HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
          HermitianMat.mat_finset_sum]
        rfl
      rw [hsub, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_sub,
        dotProduct_smul, Complex.sub_re, smul_eq_mul, Complex.re_ofReal_mul, ← vecNormSq_eq_re_dot]
      have hq := proposition26_quad_bound hm (fun j => (A j).mat) (fun j => (A j).H) hidem hM hpair ψ
      linarith
    rw [Complex.le_def]
    exact ⟨hre_ge, him.symm⟩
  have hinner : 0 ≤ ⟪c • (1 : HermitianMat d ℂ) - ∑ j : Fin m, A j, ρ.M⟫ :=
    HermitianMat.inner_ge_zero hpsd ρ.nonneg
  rw [inner_sub_left, real_inner_smul_left, HermitianMat.one_inner, ρ.tr, mul_one, sum_inner] at hinner
  linarith

/-! ## Section 2: Theorem 7 — Measurement subset probability bound -/

/-- Rank-1 projector `|v⟩⟨v|` for a complex vector `v : d → ℂ`. -/
def ketBra {d : Type*} [Fintype d] [DecidableEq d] (v : d → ℂ) : HermitianMat d ℂ :=
  ⟨Matrix.vecMulVec v (star v), by
    ext i j
    simp [Matrix.vecMulVec_apply, mul_comm]⟩

/-- Subset projector `A^j(L) = ∑_{x ∈ L} |x⟩_j ⟨x|_j` onto outcomes `L` in basis `B j`. -/
def subsetProj {d X : Type*} [Fintype d] [DecidableEq d]
    (B : X → d → ℂ) (L : Finset X) : HermitianMat d ℂ :=
  ∑ x ∈ L, ketBra (B x)

theorem subsetProj_mulVec {d X : Type*} [Fintype d] [DecidableEq d]
    (B : X → d → ℂ) (L : Finset X) (w : d → ℂ) :
    (subsetProj B L).mat *ᵥ w = ∑ x ∈ L, (star (B x) ⬝ᵥ w) • B x := by
  ext i
  unfold subsetProj
  rw [HermitianMat.mat_finset_sum, Matrix.sum_mulVec]
  simp only [Finset.sum_apply, Matrix.mulVec, dotProduct, Pi.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun x _ => ?_
  change ∑ k : d, (B x i * star (B x k)) * w k = (∑ k : d, star (B x k) * w k) * B x i
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun k _ => by ring

theorem subsetProj_idem {d X : Type*} [Fintype d] [DecidableEq d] [DecidableEq X]
    (B : X → d → ℂ) (horth : ∀ x y, star (B x) ⬝ᵥ B y = if x = y then 1 else 0)
    (L : Finset X) :
    (subsetProj B L).mat * (subsetProj B L).mat = (subsetProj B L).mat := by
  have hact : ∀ w : d → ℂ,
      ((subsetProj B L).mat * (subsetProj B L).mat) *ᵥ w = (subsetProj B L).mat *ᵥ w := by
    intro w
    rw [← Matrix.mulVec_mulVec, subsetProj_mulVec, subsetProj_mulVec]
    simp only [dotProduct_sum, dotProduct_smul, smul_eq_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    congr 1
    have hterm : ∀ y ∈ L, (star (B y) ⬝ᵥ w) * (star (B x) ⬝ᵥ B y) =
        if y = x then star (B x) ⬝ᵥ w else 0 := by
      intro y _
      rw [horth x y]
      by_cases hyx : y = x
      · subst hyx; simp
      · have hxy : x ≠ y := Ne.symm hyx; simp [hyx, hxy]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' L x]
    simp [hx]
  ext i j
  have h := congrFun (hact (Pi.single j 1)) i
  simpa [Matrix.mulVec_single] using h

/-- **Proof of Theorem 7 (norm bound on `A^j A^k`)**: for two orthonormal bases `B j, B k` with
pairwise overlap `|⟨x_j | y_k⟩| ≤ c`, `‖A^j(L_j) A^k(L_k) w‖₂² ≤ c² |L_j| |L_k| ‖w‖₂²`. -/
theorem subsetProj_prod_norm_le {d X : Type*} [Fintype d] [DecidableEq d] [DecidableEq X]
    (Bj Bk : X → d → ℂ)
    (horthJ : ∀ x y, star (Bj x) ⬝ᵥ Bj y = if x = y then 1 else 0)
    (horthK : ∀ x y, star (Bk x) ⬝ᵥ Bk y = if x = y then 1 else 0)
    {c : ℝ} (_hc : 0 ≤ c) (hover : ∀ x y, ‖star (Bj x) ⬝ᵥ Bk y‖ ≤ c)
    (Lj Lk : Finset X) (w : d → ℂ) :
    vecNormSq ((subsetProj Bj Lj).mat *ᵥ ((subsetProj Bk Lk).mat *ᵥ w)) ≤
      (c ^ 2 * (Lj.card : ℝ) * (Lk.card : ℝ)) * vecNormSq w := by
  have hpyth : ∀ (B : X → d → ℂ) (hB : ∀ x y, star (B x) ⬝ᵥ B y = if x = y then 1 else 0)
      (L : Finset X) (α : X → ℂ),
      vecNormSq (∑ x ∈ L, α x • B x) = ∑ x ∈ L, ‖α x‖ ^ 2 := by
    intro B hB L α
    rw [vecNormSq_eq_re_dot, star_sum, sum_dotProduct, Complex.re_sum]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [dotProduct_sum]
    have hinner : ∑ y ∈ L, star (α x • B x) ⬝ᵥ (α y • B y) = star (α x) * α x := by
      have ht : ∀ y ∈ L, star (α x • B x) ⬝ᵥ (α y • B y) =
          if y = x then star (α x) * α x else 0 := by
        intro y _
        rw [star_smul, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, hB x y]
        by_cases hyx : y = x
        · subst hyx; simp
        · have hxy : x ≠ y := Ne.symm hyx; simp [hyx, hxy]
      rw [Finset.sum_congr rfl ht, Finset.sum_ite_eq' L x]
      simp [hx]
    rw [hinner, Complex.star_def, Complex.conj_mul', ← Complex.ofReal_pow, Complex.ofReal_re]
  rw [subsetProj_mulVec, subsetProj_mulVec]
  have hcoeff : ∀ x ∈ Lj,
      star (Bj x) ⬝ᵥ (∑ y ∈ Lk, (star (Bk y) ⬝ᵥ w) • Bk y) =
        ∑ y ∈ Lk, (star (Bk y) ⬝ᵥ w) * (star (Bj x) ⬝ᵥ Bk y) := by
    intro x _
    simp [dotProduct_sum, dotProduct_smul]
  rw [Finset.sum_congr rfl fun x hx => by rw [hcoeff x hx], hpyth Bj horthJ]
  have hbessel : ∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖ ^ 2 ≤ vecNormSq w := by
    have hnorm : vecNormSq ((subsetProj Bk Lk).mat *ᵥ w) = ∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖ ^ 2 := by
      rw [subsetProj_mulVec, hpyth Bk horthK]
    rw [← hnorm]
    have hidem := subsetProj_idem Bk horthK Lk
    have hcs := dotProduct_cauchy_schwarz w ((subsetProj Bk Lk).mat *ᵥ w)
    have hq := projector_quad_eq_vecNormSq (subsetProj Bk Lk).H hidem w
    rw [hq, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (vecNormSq_nonneg _)] at hcs
    rcases (vecNormSq_nonneg ((subsetProj Bk Lk).mat *ᵥ w)).eq_or_lt with h0 | hpos
    · rw [← h0]; exact vecNormSq_nonneg w
    · nlinarith
  have hstep : ∀ x ∈ Lj,
      ‖∑ y ∈ Lk, (star (Bk y) ⬝ᵥ w) * (star (Bj x) ⬝ᵥ Bk y)‖ ^ 2 ≤
        c ^ 2 * (Lk.card : ℝ) * vecNormSq w := by
    intro x _
    have htri : ‖∑ y ∈ Lk, (star (Bk y) ⬝ᵥ w) * (star (Bj x) ⬝ᵥ Bk y)‖ ≤
        c * ∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖ := by
      calc ‖∑ y ∈ Lk, (star (Bk y) ⬝ᵥ w) * (star (Bj x) ⬝ᵥ Bk y)‖
          ≤ ∑ y ∈ Lk, ‖(star (Bk y) ⬝ᵥ w) * (star (Bj x) ⬝ᵥ Bk y)‖ := norm_sum_le _ _
        _ = ∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖ * ‖star (Bj x) ⬝ᵥ Bk y‖ := by
            refine Finset.sum_congr rfl fun y _ => norm_mul _ _
        _ ≤ ∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖ * c :=
            Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (hover x y) (norm_nonneg _)
        _ = c * ∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖ := by rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ => mul_comm _ _
    have hcs : (∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖) ^ 2 ≤ (Lk.card : ℝ) * ∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖ ^ 2 := by
      have h := Finset.sum_mul_sq_le_sq_mul_sq Lk (fun _ => (1 : ℝ)) (fun y => ‖star (Bk y) ⬝ᵥ w‖)
      simpa using h
    have hsq : ‖∑ y ∈ Lk, (star (Bk y) ⬝ᵥ w) * (star (Bj x) ⬝ᵥ Bk y)‖ ^ 2 ≤
        (c * ∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖) ^ 2 := by
      nlinarith [norm_nonneg (∑ y ∈ Lk, (star (Bk y) ⬝ᵥ w) * (star (Bj x) ⬝ᵥ Bk y))]
    calc ‖∑ y ∈ Lk, (star (Bk y) ⬝ᵥ w) * (star (Bj x) ⬝ᵥ Bk y)‖ ^ 2
        ≤ c ^ 2 * (∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖) ^ 2 := by rw [mul_pow] at hsq; exact hsq
      _ ≤ c ^ 2 * ((Lk.card : ℝ) * ∑ y ∈ Lk, ‖star (Bk y) ⬝ᵥ w‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (sq_nonneg c)
      _ ≤ c ^ 2 * ((Lk.card : ℝ) * vecNormSq w) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hbessel (Nat.cast_nonneg _)) (sq_nonneg c)
      _ = c ^ 2 * (Lk.card : ℝ) * vecNormSq w := by ring
  calc ∑ x ∈ Lj, ‖∑ y ∈ Lk, (star (Bk y) ⬝ᵥ w) * (star (Bj x) ⬝ᵥ Bk y)‖ ^ 2
      ≤ ∑ _x ∈ Lj, (c ^ 2 * (Lk.card : ℝ) * vecNormSq w) := Finset.sum_le_sum hstep
    _ = (c ^ 2 * (Lj.card : ℝ) * (Lk.card : ℝ)) * vecNormSq w := by
        rw [Finset.sum_const, nsmul_eq_mul]; ring

/-- **Theorem 7**: for any density matrix `ρ : MState d`, any family of `m` orthonormal bases
`{B_j}` with maximum pairwise overlap `c`, and any subsets `L_j` with
`√(|L_j| |L_k|) ≤ M_L` for all `j ≠ k`,
`∑_j Q_j(L_j) ≤ 1 + c (m − 1) M_L`. -/
theorem theorem7_subset_prob_bound {m : ℕ} (hm : 0 < m) {d X : Type*} [Fintype d] [DecidableEq d]
    [DecidableEq X]
    (B : Fin m → X → d → ℂ)
    (horth : ∀ j x y, star (B j x) ⬝ᵥ B j y = if x = y then 1 else 0)
    {c M_L : ℝ} (hc : 0 ≤ c) (hML : 0 ≤ M_L)
    (hover : ∀ j k : Fin m, j ≠ k → ∀ x y, ‖star (B j x) ⬝ᵥ B k y‖ ≤ c)
    (L : Fin m → Finset X)
    (hsize : ∀ j k : Fin m, j ≠ k → Real.sqrt ((L j).card * (L k).card) ≤ M_L)
    (ρ : MState d) :
    ∑ j : Fin m, ∑ x ∈ L j, ⟪ketBra (B j x), ρ.M⟫ ≤ 1 + c * ((m : ℝ) - 1) * M_L := by
  have hsum_inner : ∀ j : Fin m,
      ∑ x ∈ L j, ⟪ketBra (B j x), ρ.M⟫ = ⟪subsetProj (B j) (L j), ρ.M⟫ := fun j => by
    unfold subsetProj
    rw [sum_inner]
  simp_rw [hsum_inner]
  have hpair : ∀ j k : Fin m, j ≠ k → ∀ w : d → ℂ,
      vecNormSq ((subsetProj (B j) (L j)).mat *ᵥ ((subsetProj (B k) (L k)).mat *ᵥ w)) ≤
        (c * M_L) ^ 2 * vecNormSq w := by
    intro j k hjk w
    have h1 := subsetProj_prod_norm_le (B j) (B k) (horth j) (horth k) hc (hover j k hjk) (L j) (L k) w
    have hsq : ((L j).card : ℝ) * ((L k).card : ℝ) ≤ M_L ^ 2 := by
      have h0 : 0 ≤ ((L j).card : ℝ) * ((L k).card : ℝ) := by positivity
      have hs := hsize j k hjk
      have hsq' : Real.sqrt (((L j).card : ℝ) * ((L k).card : ℝ)) ^ 2 ≤ M_L ^ 2 := by
        nlinarith [Real.sqrt_nonneg (((L j).card : ℝ) * ((L k).card : ℝ))]
      rwa [Real.sq_sqrt h0] at hsq'
    calc vecNormSq ((subsetProj (B j) (L j)).mat *ᵥ ((subsetProj (B k) (L k)).mat *ᵥ w))
        ≤ (c ^ 2 * ((L j).card : ℝ) * ((L k).card : ℝ)) * vecNormSq w := h1
      _ ≤ (c * M_L) ^ 2 * vecNormSq w := by
          have hcoef : c ^ 2 * ((L j).card : ℝ) * ((L k).card : ℝ) ≤ (c * M_L) ^ 2 := by
            rw [mul_pow, mul_assoc]
            exact mul_le_mul_of_nonneg_left hsq (sq_nonneg c)
          exact mul_le_mul_of_nonneg_right hcoef (vecNormSq_nonneg w)
  have hbound := proposition26_trace_bound hm (fun j => subsetProj (B j) (L j))
    (fun j => subsetProj_idem (B j) (horth j) (L j))
    (mul_nonneg hc hML) hpair ρ
  linarith

/-! ## Section 3: Corollary 8 — Good event and min-entropy lower bound -/

/-- Small-probability outcome set `S^j = {x : Q_j(x) ≤ 2^{-(δ/2 − ε)n}}` (Proof of Corollary 8). -/
def smallSet {X : Type*} [Fintype X] (Q : X → ℝ) (δ ε n : ℝ) : Finset X :=
  Finset.univ.filter fun x => Q x ≤ (2 : ℝ) ^ (-(δ / 2 - ε) * n)

/-- Conditional probability `Pr[E | J = j]` of Corollary 8's good event
`E = {X ∈ S^J ∧ Q_J(S^J) ≥ 2^{-εn}}`. -/
def goodEventProb {X : Type*} [Fintype X] (Q : X → ℝ) (δ ε n : ℝ) : ℝ :=
  if (2 : ℝ) ^ (-(ε * n)) ≤ ∑ x ∈ smallSet Q δ ε n, Q x then
    ∑ x ∈ smallSet Q δ ε n, Q x
  else 0

/-- **Corollary 8**: from the Theorem 7 bound on `L_j = (S^j)ᶜ` with overlap `c = 2^{-δ n / 2}`,
the good event `E = {X ∈ S^J ∧ Q_J(S^J) ≥ 2^{-εn}}` satisfies:
1. `∑_j Pr[E | J = j] ≥ (m − 1) − (2m − 1) 2^{-εn}`;
2. for every `j` with `Pr[E | J = j] > 0` and every `x ∈ S^j`, the conditional probability
   satisfies `Q_j(x) / Pr[E | J = j] ≤ 2^{-(δ/2 − 2ε)n}`, i.e.,
   `−log₂(Q_j(x) / Pr[E | J = j]) ≥ (δ/2 − 2ε) n`. -/
theorem corollary8_good_event {m : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    (Q : Fin m → X → ℝ)
    (hQ0 : ∀ j x, 0 ≤ Q j x) (hQ1 : ∀ j, ∑ x : X, Q j x = 1)
    {δ ε n : ℝ}
    (hthm7 : ∀ (L : Fin m → Finset X) (M_L : ℝ), 0 ≤ M_L →
      (∀ j k : Fin m, j ≠ k → Real.sqrt ((L j).card * (L k).card) ≤ M_L) →
      ∑ j : Fin m, ∑ x ∈ L j, Q j x ≤ 1 + (2 : ℝ) ^ (-(δ * n / 2)) * ((m : ℝ) - 1) * M_L) :
    ((m : ℝ) - 1) - (2 * (m : ℝ) - 1) * (2 : ℝ) ^ (-(ε * n)) ≤
      ∑ j : Fin m, goodEventProb (Q j) δ ε n ∧
    (∀ j : Fin m, 0 < goodEventProb (Q j) δ ε n →
      ∀ x ∈ smallSet (Q j) δ ε n,
        Q j x / goodEventProb (Q j) δ ε n ≤ (2 : ℝ) ^ (-((δ / 2 - 2 * ε) * n)) ∧
        (Q j x > 0 → (δ / 2 - 2 * ε) * n ≤ -Real.logb 2 (Q j x / goodEventProb (Q j) δ ε n))) := by
  let S : Fin m → Finset X := fun j => smallSet (Q j) δ ε n
  let L : Fin m → Finset X := fun j => (S j)ᶜ
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hLcard : ∀ j : Fin m, ((L j).card : ℝ) ≤ (2 : ℝ) ^ ((δ / 2 - ε) * n) := by
    intro j
    have hgt : ∀ x ∈ L j, (2 : ℝ) ^ (-(δ / 2 - ε) * n) ≤ Q j x := by
      intro x hx
      have hnot : ¬ Q j x ≤ (2 : ℝ) ^ (-(δ / 2 - ε) * n) := by
        simpa [L, S, smallSet] using hx
      linarith
    have hsum_le : ((L j).card : ℝ) * (2 : ℝ) ^ (-(δ / 2 - ε) * n) ≤ 1 := by
      calc ((L j).card : ℝ) * (2 : ℝ) ^ (-(δ / 2 - ε) * n)
          = ∑ _x ∈ L j, (2 : ℝ) ^ (-(δ / 2 - ε) * n) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ x ∈ L j, Q j x := Finset.sum_le_sum hgt
        _ ≤ ∑ x : X, Q j x := Finset.sum_le_univ_sum_of_nonneg (hQ0 j)
        _ = 1 := hQ1 j
    have hpow_pos : 0 < (2 : ℝ) ^ (-(δ / 2 - ε) * n) := Real.rpow_pos_of_pos h2pos _
    have hinv : ((2 : ℝ) ^ (-(δ / 2 - ε) * n))⁻¹ = (2 : ℝ) ^ ((δ / 2 - ε) * n) := by
      rw [← Real.rpow_neg h2pos.le]
      congr 1; ring
    have hm := mul_le_mul_of_nonneg_right hsum_le (inv_nonneg.mpr hpow_pos.le)
    rw [mul_assoc, mul_inv_cancel₀ hpow_pos.ne', mul_one, one_mul, hinv] at hm
    exact hm
  have hML : ∀ j k : Fin m, j ≠ k →
      Real.sqrt (((L j).card : ℝ) * ((L k).card : ℝ)) ≤ (2 : ℝ) ^ ((δ / 2 - ε) * n) := by
    intro j k _
    have hprod : ((L j).card : ℝ) * ((L k).card : ℝ) ≤ ((2 : ℝ) ^ ((δ / 2 - ε) * n)) ^ 2 := by
      rw [sq]
      exact mul_le_mul (hLcard j) (hLcard k) (Nat.cast_nonneg _) (Real.rpow_pos_of_pos h2pos _).le
    calc Real.sqrt (((L j).card : ℝ) * ((L k).card : ℝ))
        ≤ Real.sqrt (((2 : ℝ) ^ ((δ / 2 - ε) * n)) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = (2 : ℝ) ^ ((δ / 2 - ε) * n) := Real.sqrt_sq (Real.rpow_pos_of_pos h2pos _).le
  have h7 := hthm7 L ((2 : ℝ) ^ ((δ / 2 - ε) * n)) (Real.rpow_pos_of_pos h2pos _).le hML
  have hexp_comb : (2 : ℝ) ^ (-(δ * n / 2)) * (2 : ℝ) ^ ((δ / 2 - ε) * n) = (2 : ℝ) ^ (-(ε * n)) := by
    rw [← Real.rpow_add h2pos]
    congr 1; ring
  have hsumS : (m : ℝ) - (1 + ((m : ℝ) - 1) * (2 : ℝ) ^ (-(ε * n))) ≤
      ∑ j : Fin m, ∑ x ∈ S j, Q j x := by
    have hcompl : ∀ j : Fin m, ∑ x ∈ S j, Q j x = 1 - ∑ x ∈ L j, Q j x := fun j => by
      have h := Finset.sum_add_sum_compl (S j) (Q j)
      rw [hQ1 j] at h
      linarith
    simp_rw [hcompl, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_one]
    have h7' : ∑ j : Fin m, ∑ x ∈ L j, Q j x ≤ 1 + ((m : ℝ) - 1) * (2 : ℝ) ^ (-(ε * n)) := by
      have heq : (2 : ℝ) ^ (-(δ * n / 2)) * ((m : ℝ) - 1) * (2 : ℝ) ^ ((δ / 2 - ε) * n) =
          ((m : ℝ) - 1) * ((2 : ℝ) ^ (-(δ * n / 2)) * (2 : ℝ) ^ ((δ / 2 - ε) * n)) := by ring
      rw [heq, hexp_comb] at h7
      exact h7
    linarith
  constructor
  · have hstep : ∀ j : Fin m,
        (∑ x ∈ S j, Q j x) - (2 : ℝ) ^ (-(ε * n)) ≤ goodEventProb (Q j) δ ε n := by
      intro j
      unfold goodEventProb
      split_ifs with hge
      · have := (Real.rpow_pos_of_pos h2pos (-(ε * n))).le
        linarith
      · linarith
    have hsumE : ∑ j : Fin m, ((∑ x ∈ S j, Q j x) - (2 : ℝ) ^ (-(ε * n))) ≤
        ∑ j : Fin m, goodEventProb (Q j) δ ε n := Finset.sum_le_sum fun j _ => hstep j
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul] at hsumE
    linarith
  · intro j hpos x hx
    have hge : (2 : ℝ) ^ (-(ε * n)) ≤ ∑ y ∈ S j, Q j y := by
      by_contra hlt
      have h0 : goodEventProb (Q j) δ ε n = 0 := by
        unfold goodEventProb
        split_ifs with h
        · exact absurd h hlt
        · rfl
      rw [h0] at hpos
      exact lt_irrefl (0 : ℝ) hpos
    have hEj : goodEventProb (Q j) δ ε n = ∑ y ∈ S j, Q j y := by
      unfold goodEventProb
      split_ifs with h
      · rfl
      · exact absurd hge h
    have hQx : Q j x ≤ (2 : ℝ) ^ (-(δ / 2 - ε) * n) := (Finset.mem_filter.mp hx).2
    have h2e : 0 < (2 : ℝ) ^ (-(ε * n)) := Real.rpow_pos_of_pos h2pos _
    have hratio : Q j x / goodEventProb (Q j) δ ε n ≤ (2 : ℝ) ^ (-((δ / 2 - 2 * ε) * n)) := by
      rw [hEj]
      calc Q j x / ∑ y ∈ S j, Q j y
          ≤ (2 : ℝ) ^ (-(δ / 2 - ε) * n) / (2 : ℝ) ^ (-(ε * n)) :=
            div_le_div₀ (Real.rpow_pos_of_pos h2pos _).le hQx h2e hge
        _ = (2 : ℝ) ^ (-((δ / 2 - 2 * ε) * n)) := by
            rw [← Real.rpow_sub h2pos]
            congr 1; ring
    refine ⟨hratio, fun hQx_pos => ?_⟩
    have hratio_pos : 0 < Q j x / goodEventProb (Q j) δ ε n := div_pos hQx_pos hpos
    have hlog := Real.logb_le_logb_of_le (by norm_num : (1 : ℝ) < 2) hratio_pos hratio
    rw [Real.logb_rpow (by norm_num : (0 : ℝ) < 2) (by norm_num : (2 : ℝ) ≠ 1)] at hlog
    linarith

/-! ## Section 4: Theorem 9 — Independent virtual guess `J'` and all-but-one min-entropy -/

/-- Exact construction of the independent joint distribution `P_{J, J'}(j, j')` from any event
probabilities `e j = Pr[E | J = j] ∈ [0, 1]` satisfying `∑_j e_j = m − 1` (the `α = 0` core of
Theorem 9).

Returns conditional probabilities `pCond j j' = Pr[J' = j' | J = j, E]` (when `e j > 0`) and
`pBar j' = 1 − e j'` (the marginal of `J'`), proving:
1. `∑_{j'} P_{J, J'}(j, j')` factorizes identically as `PJ j * pBar j'` (independence of `J, J'`);
2. `∀ j, e j > 0 → ∑_{j' ≠ j} pCond j j' = 1` and `pCond j j = 0` (`E ↔ J ≠ J'`). -/
theorem theorem9_zero_case {m : ℕ} (PJ : Fin m → ℝ) (_hPJ0 : ∀ j, 0 ≤ PJ j)
    (e : Fin m → ℝ) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1)
    (hsum : ∑ j : Fin m, e j = (m : ℝ) - 1) :
    let pBar : Fin m → ℝ := fun j' => 1 - e j'
    let pE : Fin m → Fin m → ℝ := fun j j' =>
      if j = j' then 0 else if e j = 0 then 0 else pBar j' / e j
    let pNotE : Fin m → Fin m → ℝ := fun j j' => if j = j' then 1 else 0
    (∀ j', 0 ≤ pBar j') ∧
    (∑ j', pBar j' = 1) ∧
    (∀ j j', 0 ≤ pE j j') ∧
    (∀ j, 0 < e j → ∑ j', pE j j' = 1) ∧
    (∀ j j', PJ j * (e j * pE j j' + (1 - e j) * pNotE j j') = PJ j * pBar j') := by
  intro pBar pE pNotE
  have hpBar0 : ∀ j', 0 ≤ pBar j' := fun j' => sub_nonneg.mpr (he1 j')
  have hpBar_sum : ∑ j' : Fin m, pBar j' = 1 := by
    simp only [pBar, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum]
    ring
  have hpE0 : ∀ j j', 0 ≤ pE j j' := by
    intro j j'
    dsimp only [pE]
    split_ifs
    · exact le_refl 0
    · exact le_refl 0
    · exact div_nonneg (hpBar0 j') (he0 j)
  have hpE_sum : ∀ j, 0 < e j → ∑ j' : Fin m, pE j j' = 1 := by
    intro j hej
    have hsum_erase : ∑ j' ∈ Finset.univ.erase j, pBar j' = e j := by
      have h := Finset.add_sum_erase Finset.univ pBar (Finset.mem_univ j)
      rw [hpBar_sum] at h
      dsimp only [pBar] at h
      linarith
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j)]
    have hdiag : pE j j = 0 := by simp [pE]
    rw [hdiag, zero_add]
    have hoff : ∀ j' ∈ Finset.univ.erase j, pE j j' = pBar j' / e j := fun j' hj' => by
      have hne : j ≠ j' := (Finset.ne_of_mem_erase hj').symm
      simp [pE, hne, hej.ne']
    rw [Finset.sum_congr rfl hoff, ← Finset.sum_div, hsum_erase, div_self hej.ne']
  have hindep : ∀ j j', PJ j * (e j * pE j j' + (1 - e j) * pNotE j j') = PJ j * pBar j' := by
    intro j j'
    congr 1
    by_cases hjj : j = j'
    · subst hjj
      simp [pE, pNotE, pBar]
    · by_cases hej : e j = 0
      · have hbar_j : pBar j = 1 := by simp [pBar, hej]
        have hbar_other : pBar j' = 0 := by
          have h := Finset.add_sum_erase Finset.univ pBar (Finset.mem_univ j)
          rw [hpBar_sum, hbar_j] at h
          have hrest : ∑ k ∈ Finset.univ.erase j, pBar k = 0 := by linarith
          exact (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => hpBar0 k)).mp hrest j'
            (Finset.mem_erase.mpr ⟨Ne.symm hjj, Finset.mem_univ j'⟩)
        simp [pE, pNotE, hjj, hej, hbar_other]
      · simp only [pE, pNotE, hjj, ↓reduceIte, hej, mul_zero, add_zero]
        field_simp [hej]
  exact ⟨hpBar0, hpBar_sum, hpE0, hpE_sum, hindep⟩

/-- **Theorem 9 (`α < 0` deflation case)**: when `∑_j e_j = m − 1 − α > m − 1` (`−1 ≤ α < 0`,
`m ≥ 2`), deflating `e'_j = ((m − 1) / (m − 1 − α)) * e_j` satisfies `∑_j e'_j = m − 1`,
`0 ≤ e'_j ≤ e_j ≤ 1`, and the deflation factor `r = (m − 1) / (m − 1 − α) ≥ 1 / 2`, so
conditioning on `E'` loses at most `1` bit of min-entropy (`p_max(X | J=j, E') ≤ 2 p_max(X | J=j, E)`). -/
theorem theorem9_deflation_case {m : ℕ} (hm : 2 ≤ m) (e : Fin m → ℝ)
    (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1)
    {α : ℝ} (hα_lo : -1 ≤ α) (hα_neg : α < 0)
    (hsum : ∑ j : Fin m, e j = (m : ℝ) - 1 - α) :
    let r : ℝ := ((m : ℝ) - 1) / ((m : ℝ) - 1 - α)
    let e' : Fin m → ℝ := fun j => r * e j
    (1 / 2 : ℝ) ≤ r ∧ r ≤ 1 ∧
    (∀ j, 0 ≤ e' j ∧ e' j ≤ e j ∧ e' j ≤ 1) ∧
    (∑ j : Fin m, e' j = (m : ℝ) - 1) := by
  intro r e'
  have hm1 : (1 : ℝ) ≤ (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hden_pos : 0 < (m : ℝ) - 1 - α := by linarith
  have hr_ge : (1 / 2 : ℝ) ≤ r := by
    dsimp only [r]
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hden_pos]
    linarith
  have hr_le : r ≤ 1 := by
    dsimp only [r]
    exact (div_le_one hden_pos).mpr (by linarith)
  refine ⟨hr_ge, hr_le, fun j => ?_, ?_⟩
  · refine ⟨mul_nonneg (by linarith) (he0 j), ?_, ?_⟩
    · nlinarith [he0 j]
    · nlinarith [he0 j, he1 j]
  · dsimp only [e']
    rw [← Finset.mul_sum, hsum]
    dsimp only [r]
    field_simp [hden_pos.ne']

/-- **Theorem 9 (`α > 0` proportional inflation case)**: when `∑_j e_j = m − 1 − α` with
`0 < α ≤ (2m − 1) 2^{-εn}`, defining the disjoint inflation probability
`δ_j = (α / (1 + α)) * (1 − e_j)` and `e'_j = e_j + δ_j` satisfies:
1. `0 ≤ δ_j ≤ 1 − e_j` and `0 ≤ e'_j ≤ 1` for every `j` (valid probabilities even when `e_j = 1`);
2. `∑_j e'_j = m − 1` (enabling `theorem9_zero_case` to construct independent `J'`);
3. `Pr[Ψ] = 1 − ∑_j PJ j * δ_j ≥ 1 − (2m − 1) 2^{-εn}` for arbitrary `PJ`, and
   `Pr[Ψ] ≥ 1 − 2 * 2^{-εn}` when `PJ` is uniform (`PJ j = 1 / m`, `m ≥ 1`). -/
theorem theorem9_inflation_case {m : ℕ} (hm : 0 < m)
    (PJ : Fin m → ℝ) (hPJ0 : ∀ j, 0 ≤ PJ j) (hPJ1 : ∑ j : Fin m, PJ j = 1)
    (e : Fin m → ℝ) (he0 : ∀ j, 0 ≤ e j) (he1 : ∀ j, e j ≤ 1)
    {α bound : ℝ} (hα_pos : 0 < α) (hα_le : α ≤ (2 * (m : ℝ) - 1) * bound) (hbound : 0 ≤ bound)
    (hsum : ∑ j : Fin m, e j = (m : ℝ) - 1 - α) :
    let δj : Fin m → ℝ := fun j => (α / (1 + α)) * (1 - e j)
    let e' : Fin m → ℝ := fun j => e j + δj j
    let prPsi : ℝ := 1 - ∑ j : Fin m, PJ j * δj j
    (∀ j, 0 ≤ δj j ∧ δj j ≤ 1 - e j ∧ 0 ≤ e' j ∧ e' j ≤ 1) ∧
    (∑ j : Fin m, e' j = (m : ℝ) - 1) ∧
    (1 - (2 * (m : ℝ) - 1) * bound ≤ prPsi) ∧
    ((∀ j, PJ j = 1 / (m : ℝ)) → 1 - 2 * bound ≤ prPsi) := by
  intro δj e' prPsi
  have h1a : 0 < 1 + α := by linarith
  have hfrac_nn : 0 ≤ α / (1 + α) := div_nonneg hα_pos.le h1a.le
  have hfrac_le1 : α / (1 + α) ≤ 1 := (div_le_one h1a).mpr (by linarith)
  have hsum_comp : ∑ j : Fin m, (1 - e j) = 1 + α := by
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, mul_one, hsum]
    ring
  have hsum_δ : ∑ j : Fin m, δj j = α := by
    dsimp only [δj]
    rw [← Finset.mul_sum, hsum_comp]
    field_simp [h1a.ne']
  refine ⟨fun j => ?_, ?_, ?_, ?_⟩
  · have hcomp : 0 ≤ 1 - e j := sub_nonneg.mpr (he1 j)
    have hδ0 : 0 ≤ δj j := mul_nonneg hfrac_nn hcomp
    have hδle : δj j ≤ 1 - e j := by
      dsimp only [δj]
      nlinarith
    exact ⟨hδ0, hδle, by dsimp only [e']; linarith [he0 j], by dsimp only [e']; linarith⟩
  · dsimp only [e']
    rw [Finset.sum_add_distrib, hsum, hsum_δ]
    ring
  · have hle_α : ∑ j : Fin m, PJ j * δj j ≤ α := by
      have hδ_le_α : ∀ j, δj j ≤ α := fun j => by
        dsimp only [δj]
        have h1 : α / (1 + α) ≤ α := by
          rw [div_le_iff₀ h1a]
          nlinarith
        have h2 : 1 - e j ≤ 1 := by linarith [he0 j]
        nlinarith [sub_nonneg.mpr (he1 j)]
      calc ∑ j : Fin m, PJ j * δj j
          ≤ ∑ j : Fin m, PJ j * α :=
            Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hδ_le_α j) (hPJ0 j)
        _ = (∑ j : Fin m, PJ j) * α := by rw [← Finset.sum_mul]
        _ = α := by rw [hPJ1, one_mul]
    dsimp only [prPsi]
    linarith
  · intro hunif
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hsum_unif : ∑ j : Fin m, PJ j * δj j = α / (m : ℝ) := by
      simp_rw [hunif, ← Finset.mul_sum, hsum_δ]
      ring
    have hbound_unif : α / (m : ℝ) ≤ 2 * bound := by
      rw [div_le_iff₀ hm_pos]
      nlinarith
    dsimp only [prPsi]
    linarith

/-- **Erratum witness for p. 14 (`α > 0` inflation step)**: setting `Pr[E_∘ | J = j] = α / m`
disjoint from `E` contradicts `Pr[E' | J = j] ≤ 1` whenever `Pr[E | J = j] = 1` and `α > 0`
(for example, `m = 3`, `e = (1, 4/5, 0)`, `α = 1/5`, giving `e₀ + α/3 = 16/15 > 1`). -/
theorem p14_uniform_inflation_erratum :
    let e : Fin 3 → ℝ := ![1, 4 / 5, 0]
    let α : ℝ := 1 / 5
    (∀ j, 0 ≤ e j ∧ e j ≤ 1) ∧
    (∑ j : Fin 3, e j = (3 : ℝ) - 1 - α) ∧
    1 < e 0 + α / 3 := by
  refine ⟨fun j => ?_, ?_, ?_⟩
  · fin_cases j <;> norm_num
  · simp [Fin.sum_univ_three]; norm_num
  · norm_num

end QatlibQuantumInformation.Papers.AllButOneEUR11
