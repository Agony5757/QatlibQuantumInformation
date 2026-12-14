module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# A note on uncertainty relations of metric-adjusted skew information (Zhang et al. 2023)

Formalization of Qing-Hua Zhang, Jing-Feng Wu, Xiaoyu Ma, and Shao-Ming Fei,
*A note on uncertainty relations of metric-adjusted skew information*,
`arXiv:2203.01109v2` (2023), covering:

* **Sec. II (Eqs. `1`–`14`)**: Hansen's metric-adjusted skew information `I_ρ^c(A)` instantiated
  in the spectral basis of `ρ` via any nonnegative Morozova–Chentsov weight `c` and scalar
  `m(c) ≥ 0`, recovering the Wigner–Yanase–Dyson skew information `I_ρ^α(A)` (Eqs. `2`, `9`–`11`,
  with `α = 1/2` giving Wigner–Yanase skew information Eq. `1`), the quantum Fisher information
  `I_ρ^F(A) = (1/4) Tr(ρ L²)` (Eqs. `3`–`4`, `12`–`14`), and the Frobenius-norm variance
  `Δ_ρ²(A) = ‖(A - ⟨A⟩ I) √ρ‖_F²`.
* **Sec. III (Eqs. `15`–`24`)**: general Hilbert-space norm identities and inequalities
  (Eqs. `16`, `23`, plus the `LB1` bound), Theorem 1 (Eqs. `15`, `17`) for `N` observables,
  Corollaries 1–4 (Eqs. `18`–`20`, `22`) for WYD skew information, quantum Fisher information,
  and quantum variance, and the proof that Theorem 1 is always tighter than Ren et al.'s
  Eq. (`21`) via Eq. (`24`), together with a strict separation witness.
* **Sec. IV (Eqs. `25`–`39`)**: metric-adjusted skew information for quantum channels
  `I_ρ^c(Φ) = ∑_i I_ρ^c(K_i)` (Eqs. `25`–`28`) with Kraus-permutation invariance, Theorem 2
  (Eqs. `29`–`32`, bounds `LB1`, `LB2`, `LB3`) for `N` quantum channels, and Corollary 5
  (Eqs. `35`–`39`, bounds `Lb1`, `Lb2`, `Lb3`) for `N` unitary operators.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.MetricSkewUR23

open scoped BigOperators Matrix ComplexOrder InnerProductSpace
open Complex

section HilbertSpaceNormInequalities

/-- Upper-triangular pair set `{(i, j) : Fin N × Fin N | i < j}` indexing `1 ≤ i < j ≤ N`. -/
def pairSet (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 < p.2

/-- Lower-triangular pair set `{(i, j) : Fin N × Fin N | j < i}`. -/
private def lowerPairSet (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.2 < p.1

/-- Diagonal pair set `{(i, j) : Fin N × Fin N | i = j}`. -/
private def diagPairSet (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p => p.1 = p.2

private theorem sum_univ_prod_split {N : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin N → Fin N → M) :
    (∑ i : Fin N, ∑ j : Fin N, f i j) =
      (∑ p ∈ pairSet N, f p.1 p.2) + (∑ p ∈ lowerPairSet N, f p.1 p.2) +
        (∑ i : Fin N, f i i) := by
  rw [← Fintype.sum_prod_type']
  have hunion : (Finset.univ : Finset (Fin N × Fin N)) =
      (pairSet N ∪ lowerPairSet N) ∪ diagPairSet N := by
    ext ⟨i, j⟩
    simp only [Finset.mem_univ, Finset.mem_union, pairSet, lowerPairSet, diagPairSet,
      Finset.mem_filter, true_and, true_iff]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj1 : Disjoint (pairSet N) (lowerPairSet N) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [pairSet, lowerPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hdisj2 : Disjoint (pairSet N ∪ lowerPairSet N) (diagPairSet N) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [Finset.mem_union, pairSet, lowerPairSet, diagPairSet, Finset.mem_filter,
      Finset.mem_univ, true_and] at hp1 hp2
    rcases hp1 with h | h
    · exact ne_of_lt h hp2
    · exact ne_of_gt h hp2
  have hdiag : (∑ p ∈ diagPairSet N, f p.1 p.2) = ∑ i : Fin N, f i i := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p hp q hq hEq
      simp only [diagPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp hq
      exact Prod.ext hEq (hp.symm.trans (hEq.trans hq))
    · intro i _
      exact ⟨(i, i), by simp [diagPairSet], rfl⟩
    · intro p hp
      simp only [diagPairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]
  conv_lhs => rw [hunion]
  rw [Finset.sum_union hdisj2, Finset.sum_union hdisj1, hdiag]

private theorem sum_lower_eq_pairSet {N : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin N → Fin N → M) (hsym : ∀ i j, f j i = f i j) :
    (∑ p ∈ lowerPairSet N, f p.1 p.2) = ∑ p ∈ pairSet N, f p.1 p.2 := by
  refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [lowerPairSet, pairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact hp
  · intro p _ q _ hEq
    exact Prod.ext (congrArg Prod.snd hEq) (congrArg Prod.fst hEq)
  · intro p hp
    simp only [pairSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    exact ⟨(p.2, p.1), by simp [lowerPairSet, hp], rfl⟩
  · intro p _
    exact hsym p.2 p.1

/-- Double sum of a symmetric function `f` equals `2 ∑_{i<j} f(i,j) + ∑_i f(i,i)`. -/
theorem sum_double_symm {N : ℕ} {M : Type*} [AddCommMonoid M]
    (f : Fin N → Fin N → M) (hsym : ∀ i j, f j i = f i j) :
    (∑ i : Fin N, ∑ j : Fin N, f i j) =
      (∑ p ∈ pairSet N, f p.1 p.2) + (∑ p ∈ pairSet N, f p.1 p.2) +
        (∑ i : Fin N, f i i) := by
  rw [sum_univ_prod_split, sum_lower_eq_pairSet f hsym]

/-- Cardinality identity: `2 * |(pairSet N)| = N * (N - 1)`. -/
theorem two_mul_card_pairSet (N : ℕ) : 2 * (pairSet N).card = N * (N - 1) := by
  have h := sum_double_symm (N := N) (fun _ _ => (1 : ℕ)) (fun _ _ => rfl)
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at h
  have hnat : N * N = 2 * (pairSet N).card + N := by omega
  rcases N with _ | n
  · omega
  · rw [Nat.add_sub_cancel]
    have hmul : (n + 1) * (n + 1) = (n + 1) * n + (n + 1) := by ring
    omega

/-- Real cardinality of `pairSet N`: `|(pairSet N)| = N (N - 1) / 2`. -/
theorem card_pairSet_real (N : ℕ) :
    ((pairSet N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have h := two_mul_card_pairSet N
  rcases N with _ | n
  · simp [pairSet]
  · have hcast : (2 : ℝ) * ((pairSet (n + 1)).card : ℝ) = ((n + 1 : ℕ) : ℝ) * (n : ℝ) := by
      exact_mod_cast h
    have hn : ((n + 1 : ℕ) : ℝ) - 1 = (n : ℝ) := by push_cast; ring
    rw [hn]
    linarith

/-- Finite Cauchy–Schwarz on `pairSet N`: `(∑_{p ∈ pairSet N} r p)² ≤ |(pairSet N)| ∑ r(p)²`. -/
private theorem sq_sum_le_card_mul_sum_sq_pairSet (N : ℕ) (r : Fin N × Fin N → ℝ) :
    (∑ p ∈ pairSet N, r p) ^ 2 ≤ ((pairSet N).card : ℝ) * ∑ p ∈ pairSet N, (r p) ^ 2 := by
  have hnn : 0 ≤ ∑ p ∈ pairSet N, ∑ q ∈ pairSet N, (r p - r q) ^ 2 :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hexp :
      (∑ p ∈ pairSet N, ∑ q ∈ pairSet N, (r p - r q) ^ 2) =
        2 * ((pairSet N).card : ℝ) * (∑ p ∈ pairSet N, (r p) ^ 2) -
          2 * (∑ p ∈ pairSet N, r p) ^ 2 := by
    have hstep : ∀ p q, (r p - r q) ^ 2 = (r p) ^ 2 + (r q) ^ 2 - 2 * (r p * r q) := fun _ _ => by
      ring
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, sq]
    ring
  linarith

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

private theorem norm_add_sq_re (u v : E) :
    ‖u + v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 + 2 * (⟪u, v⟫_ℂ).re := by
  have h := norm_add_sq (𝕜 := ℂ) u v
  simp only [RCLike.re_to_complex] at h
  linarith

private theorem norm_sub_sq_re (u v : E) :
    ‖u - v‖ ^ 2 = ‖u‖ ^ 2 + ‖v‖ ^ 2 - 2 * (⟪u, v⟫_ℂ).re := by
  have h := norm_sub_sq (𝕜 := ℂ) u v
  simp only [RCLike.re_to_complex] at h
  linarith

private theorem norm_sum_sq_eq {N : ℕ} (a : Fin N → E) :
    ‖∑ i : Fin N, a i‖ ^ 2 = ∑ i : Fin N, ∑ j : Fin N, (⟪a i, a j⟫_ℂ).re := by
  have h1 : ((‖∑ i : Fin N, a i‖ ^ 2 : ℝ) : ℂ) = ⟪∑ i : Fin N, a i, ∑ j : Fin N, a j⟫_ℂ := by
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast
  rw [sum_inner] at h1
  simp_rw [inner_sum] at h1
  have hre := congrArg Complex.re h1
  rw [Complex.ofReal_re, Complex.re_sum] at hre
  simp_rw [Complex.re_sum] at hre
  exact hre

/-- Lagrange identity in any complex inner product space:
`∑_{i<j} ‖a_i - a_j‖² = N ∑_i ‖a_i‖² - ‖∑_i a_i‖²`. -/
theorem sum_pairSet_norm_sub_sq {N : ℕ} (a : Fin N → E) :
    (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2) =
      (N : ℝ) * (∑ i : Fin N, ‖a i‖ ^ 2) - ‖∑ i : Fin N, a i‖ ^ 2 := by
  have hsym : ∀ i j : Fin N, ‖a j - a i‖ ^ 2 = ‖a i - a j‖ ^ 2 := fun i j => by
    rw [norm_sub_rev]
  have h1 := sum_double_symm (fun i j => ‖a i - a j‖ ^ 2) hsym
  have hdiag : (∑ i : Fin N, ‖a i - a i‖ ^ 2) = 0 := by simp
  have hexp :
      (∑ i : Fin N, ∑ j : Fin N, ‖a i - a j‖ ^ 2) =
        2 * (N : ℝ) * (∑ i : Fin N, ‖a i‖ ^ 2) - 2 * ‖∑ i : Fin N, a i‖ ^ 2 := by
    simp_rw [norm_sub_sq_re, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← norm_sum_sq_eq]
    ring
  linarith

/-- Pairwise sum identity in any complex inner product space:
`∑_{i<j} ‖a_i + a_j‖² = (N - 2) ∑_i ‖a_i‖² + ‖∑_i a_i‖²`. -/
theorem sum_pairSet_norm_add_sq {N : ℕ} (a : Fin N → E) :
    (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2) =
      ((N : ℝ) - 2) * (∑ i : Fin N, ‖a i‖ ^ 2) + ‖∑ i : Fin N, a i‖ ^ 2 := by
  have hsym : ∀ i j : Fin N, ‖a j + a i‖ ^ 2 = ‖a i + a j‖ ^ 2 := fun i j => by
    rw [add_comm]
  have h1 := sum_double_symm (fun i j => ‖a i + a j‖ ^ 2) hsym
  have hdiag : (∑ i : Fin N, ‖a i + a i‖ ^ 2) = 4 * ∑ i : Fin N, ‖a i‖ ^ 2 := by
    have h2 : ∀ i : Fin N, ‖a i + a i‖ ^ 2 = 4 * ‖a i‖ ^ 2 := fun i => by
      rw [← two_smul ℝ (a i), norm_smul, Real.norm_ofNat]
      ring
    simp_rw [h2, ← Finset.mul_sum]
  have hexp :
      (∑ i : Fin N, ∑ j : Fin N, ‖a i + a j‖ ^ 2) =
        2 * (N : ℝ) * (∑ i : Fin N, ‖a i‖ ^ 2) + 2 * ‖∑ i : Fin N, a i‖ ^ 2 := by
    simp_rw [norm_add_sq_re, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum, ← norm_sum_sq_eq]
    ring
  linarith

/-- Parallelogram sum identity (proof of Eq. 16):
`(2 N - 2) ∑_i ‖a_i‖² = ∑_{i<j} ‖a_i + a_j‖² + ∑_{i<j} ‖a_i - a_j‖²`. -/
theorem sum_pairSet_parallelogram {N : ℕ} (a : Fin N → E) :
    (2 * (N : ℝ) - 2) * (∑ i : Fin N, ‖a i‖ ^ 2) =
      (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2) + (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2) := by
  linarith [sum_pairSet_norm_add_sq a, sum_pairSet_norm_sub_sq a]

/-- Identity relating `∑_{i<j} ‖a_i + a_j‖²` to `‖∑_i a_i‖²` and `∑_{i<j} ‖a_i - a_j‖²`
(Sec. III p. 7, used to prove Eq. 24). -/
theorem pairSet_add_sq_eq_sum_and_sub_sq {N : ℕ} (hN : 2 ≤ N) (a : Fin N → E) :
    (1 / (2 * (N : ℝ) - 2)) * (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2) =
      (1 / (N : ℝ)) * ‖∑ i : Fin N, a i‖ ^ 2 +
        (((N : ℝ) - 2) / ((N : ℝ) * (2 * (N : ℝ) - 2))) *
          (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2) := by
  have hN0 : (N : ℝ) ≠ 0 := by positivity
  have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN1ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have h2N : (2 * (N : ℝ) - 2) ≠ 0 := by linarith
  have hadd := sum_pairSet_norm_add_sq a
  have hsub := sum_pairSet_norm_sub_sq a
  field_simp [hN0, hN1ne, h2N]
  nlinarith

/-- Vector sum over unordered pairs: `∑_{i<j} (a_i + a_j) = (N - 1) ∑_i a_i`. -/
private theorem sum_pairSet_add_vec {N : ℕ} (a : Fin N → E) :
    (∑ p ∈ pairSet N, (a p.1 + a p.2)) = (((N : ℝ) - 1) : ℝ) • (∑ i : Fin N, a i) := by
  have h1 := sum_double_symm (fun i j : Fin N => a i + a j) (fun i j => add_comm (a j) (a i))
  have h2 : (∑ i : Fin N, ∑ j : Fin N, (a i + a j)) = (2 * N) • (∑ i : Fin N, a i) := by
    simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [← Finset.smul_sum, two_mul, add_smul]
  have hdiag : (∑ i : Fin N, (a i + a i)) = 2 • (∑ i : Fin N, a i) := by
    rw [Finset.sum_add_distrib, two_smul]
  rw [h2, hdiag] at h1
  have h2s : (2 : ℝ) • (∑ p ∈ pairSet N, (a p.1 + a p.2)) =
      (2 * ((N : ℝ) - 1)) • (∑ i : Fin N, a i) := by
    have hnat : (2 : ℝ) • (∑ p ∈ pairSet N, (a p.1 + a p.2)) + (2 : ℝ) • (∑ i : Fin N, a i) =
        (2 * (N : ℝ)) • (∑ i : Fin N, a i) := by
      have h2r : ∀ v : E, (2 : ℝ) • v = (2 : ℕ) • v := fun v => by rw [two_smul, two_smul]
      have h2N : (2 * (N : ℝ)) • (∑ i : Fin N, a i) = (2 * N) • (∑ i : Fin N, a i) := by
        rw [← Nat.cast_smul_eq_nsmul ℝ (2 * N)]
        push_cast
        rfl
      rw [h2r, h2r, h2N, two_smul]
      exact h1.symm
    have hsub : (2 : ℝ) • (∑ p ∈ pairSet N, (a p.1 + a p.2)) =
        (2 * (N : ℝ)) • (∑ i : Fin N, a i) - (2 : ℝ) • (∑ i : Fin N, a i) :=
      eq_sub_of_add_eq hnat
    rw [hsub, ← sub_smul]
    congr 1
    ring
  have h2ne : (2 : ℝ) ≠ 0 := by norm_num
  have h3 : (2 : ℝ) • (∑ p ∈ pairSet N, (a p.1 + a p.2)) =
      (2 : ℝ) • (((N : ℝ) - 1) • (∑ i : Fin N, a i)) := by
    rw [h2s, smul_smul]
  exact smul_right_injective E h2ne h3

/-- Sec. III Eq. (16) (both `x = 0` and `x = 1` branches): for `N ≥ 2` and `a : Fin N → E`,
`∑ ‖a_i‖² ≥ (1 / (2N - 2)) * ((2 / (N(N-1))) (∑_{i<j} ‖a_i ± a_j‖)² + ∑_{i<j} ‖a_i ∓ a_j‖²)`. -/
theorem norm_ineq_eq16 {N : ℕ} (hN : 2 ≤ N) (a : Fin N → E) :
    (1 / (2 * (N : ℝ) - 2)) *
      ((2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖) ^ 2 +
        ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2) ≤ ∑ i : Fin N, ‖a i‖ ^ 2 ∧
    (1 / (2 * (N : ℝ) - 2)) *
      ((2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2 +
        ∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2) ≤ ∑ i : Fin N, ‖a i‖ ^ 2 := by
  have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hN1pos : 0 < (N : ℝ) - 1 := by linarith
  have h2Npos : 0 < 2 * (N : ℝ) - 2 := by linarith
  have hNNpos : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  have hcard : ((pairSet N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := card_pairSet_real N
  have hpar := sum_pairSet_parallelogram a
  have hcs_add : (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖) ^ 2 ≤
      ∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq_pairSet N (fun p => ‖a p.1 + a p.2‖)
    rw [hcard] at hcs
    have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 / ((N : ℝ) * ((N : ℝ) - 1)))
    have hsimp : 2 / ((N : ℝ) * ((N : ℝ) - 1)) * (((N : ℝ) * ((N : ℝ) - 1) / 2) *
        ∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2) = ∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2 := by
      field_simp [ne_of_gt hNpos, ne_of_gt hN1pos]
    linarith
  have hcs_sub : (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2 ≤
      ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2 := by
    have hcs := sq_sum_le_card_mul_sum_sq_pairSet N (fun p => ‖a p.1 - a p.2‖)
    rw [hcard] at hcs
    have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 / ((N : ℝ) * ((N : ℝ) - 1)))
    have hsimp : 2 / ((N : ℝ) * ((N : ℝ) - 1)) * (((N : ℝ) * ((N : ℝ) - 1) / 2) *
        ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2) = ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2 := by
      field_simp [ne_of_gt hNpos, ne_of_gt hN1pos]
    linarith
  constructor
  · have hsum : (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖) ^ 2 +
        ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2 ≤
        (2 * (N : ℝ) - 2) * (∑ i : Fin N, ‖a i‖ ^ 2) := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (2 * (N : ℝ) - 2))
    have hcancel : 1 / (2 * (N : ℝ) - 2) * ((2 * (N : ℝ) - 2) * ∑ i : Fin N, ‖a i‖ ^ 2) =
        ∑ i : Fin N, ‖a i‖ ^ 2 := by
      field_simp [ne_of_gt hN1pos, ne_of_gt h2Npos]
    linarith
  · have hsum : (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2 +
        ∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2 ≤
        (2 * (N : ℝ) - 2) * (∑ i : Fin N, ‖a i‖ ^ 2) := by linarith
    have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (2 * (N : ℝ) - 2))
    have hcancel : 1 / (2 * (N : ℝ) - 2) * ((2 * (N : ℝ) - 2) * ∑ i : Fin N, ‖a i‖ ^ 2) =
        ∑ i : Fin N, ‖a i‖ ^ 2 := by
      field_simp [ne_of_gt hN1pos, ne_of_gt h2Npos]
    linarith

/-- Sec. III Eq. (23) (Ren et al. norm inequality): for `N ≥ 2`,
`∑ ‖a_i‖² ≥ (1 / N) (‖∑ a_i‖² + (2 / (N(N-1))) (∑_{i<j} ‖a_i - a_j‖)²)`. -/
theorem norm_ineq_eq23 {N : ℕ} (hN : 2 ≤ N) (a : Fin N → E) :
    (1 / (N : ℝ)) *
      (‖∑ i : Fin N, a i‖ ^ 2 +
        (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2) ≤
      ∑ i : Fin N, ‖a i‖ ^ 2 := by
  have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hN1pos : 0 < (N : ℝ) - 1 := by linarith
  have hNNpos : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  have hsub := sum_pairSet_norm_sub_sq a
  have hcs := sq_sum_le_card_mul_sum_sq_pairSet N (fun p => ‖a p.1 - a p.2‖)
  rw [card_pairSet_real] at hcs
  have hcs' : (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2 ≤
      ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hcs (by positivity : 0 ≤ 2 / ((N : ℝ) * ((N : ℝ) - 1)))
    have hsimp : 2 / ((N : ℝ) * ((N : ℝ) - 1)) * (((N : ℝ) * ((N : ℝ) - 1) / 2) *
        ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2) = ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2 := by
      field_simp [ne_of_gt hNpos, ne_of_gt hN1pos]
    linarith
  have hsum : ‖∑ i : Fin N, a i‖ ^ 2 +
      (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2 ≤
      (N : ℝ) * ∑ i : Fin N, ‖a i‖ ^ 2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 1 / (N : ℝ))
  have hcancel : 1 / (N : ℝ) * ((N : ℝ) * ∑ i : Fin N, ‖a i‖ ^ 2) = ∑ i : Fin N, ‖a i‖ ^ 2 := by
    field_simp [ne_of_gt hNpos]
  linarith

/-- Sec. IV first norm inequality (underlying `LB1` in Theorem 2 and `Lb1` in Corollary 5):
for `N ≥ 3`,
`∑ ‖a_i‖² ≥ (1 / (N - 2)) (∑_{i<j} ‖a_i + a_j‖² - (1 / (N - 1)²) (∑_{i<j} ‖a_i + a_j‖)²)`. -/
theorem norm_ineq_lb1 {N : ℕ} (hN : 3 ≤ N) (a : Fin N → E) :
    (1 / ((N : ℝ) - 2)) *
      ((∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2) -
        (1 / ((N : ℝ) - 1) ^ 2) * (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖) ^ 2) ≤
      ∑ i : Fin N, ‖a i‖ ^ 2 := by
  have hNge : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN2pos : 0 < (N : ℝ) - 2 := by linarith
  have hN1pos : 0 < (N : ℝ) - 1 := by linarith
  have hadd := sum_pairSet_norm_add_sq a
  have hvec := sum_pairSet_add_vec a
  have htri : ((N : ℝ) - 1) * ‖∑ i : Fin N, a i‖ ≤ ∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ := by
    have hle := norm_sum_le (pairSet N) (fun p => a p.1 + a p.2)
    rw [hvec, norm_smul, Real.norm_eq_abs, abs_of_pos hN1pos] at hle
    exact hle
  have hsq : ((N : ℝ) - 1) ^ 2 * ‖∑ i : Fin N, a i‖ ^ 2 ≤
      (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖) ^ 2 := by
    have h1 := pow_le_pow_left₀ (mul_nonneg hN1pos.le (norm_nonneg _)) htri 2
    rwa [mul_pow] at h1
  have hdiv : ‖∑ i : Fin N, a i‖ ^ 2 ≤
      (1 / ((N : ℝ) - 1) ^ 2) * (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖) ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 1 / ((N : ℝ) - 1) ^ 2)
    have hcancel : 1 / ((N : ℝ) - 1) ^ 2 * (((N : ℝ) - 1) ^ 2 * ‖∑ i : Fin N, a i‖ ^ 2) =
        ‖∑ i : Fin N, a i‖ ^ 2 := by
      field_simp [ne_of_gt hN1pos]
    linarith
  have hbound : (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2) -
      (1 / ((N : ℝ) - 1) ^ 2) * (∑ p ∈ pairSet N, ‖a p.1 + a p.2‖) ^ 2 ≤
      ((N : ℝ) - 2) * ∑ i : Fin N, ‖a i‖ ^ 2 := by linarith
  have hm := mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 1 / ((N : ℝ) - 2))
  have hcancel : 1 / ((N : ℝ) - 2) * (((N : ℝ) - 2) * ∑ i : Fin N, ‖a i‖ ^ 2) =
      ∑ i : Fin N, ‖a i‖ ^ 2 := by
    field_simp [ne_of_gt hN2pos]
  linarith

/-- Sec. III Eq. (24): the `x = 1` branch of Eq. (16) is always at least as tight as
Ren et al.'s Eq. (23) for all `N ≥ 2` and all `a : Fin N → E`. -/
theorem norm_ineq_eq16_tighter_eq23 {N : ℕ} (hN : 2 ≤ N) (a : Fin N → E) :
    (1 / (N : ℝ)) *
      (‖∑ i : Fin N, a i‖ ^ 2 +
        (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2) ≤
    (1 / (2 * (N : ℝ) - 2)) *
      ((2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2 +
        ∑ p ∈ pairSet N, ‖a p.1 + a p.2‖ ^ 2) := by
  have hNge : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : 0 < (N : ℝ) := by linarith
  have hN1pos : 0 < (N : ℝ) - 1 := by linarith
  have h2Npos : 0 < 2 * (N : ℝ) - 2 := by linarith
  have hNNpos : 0 < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  have hid := pairSet_add_sq_eq_sum_and_sub_sq hN a
  have hcs : (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2 ≤
      ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2 := by
    have h0 := sq_sum_le_card_mul_sum_sq_pairSet N (fun p => ‖a p.1 - a p.2‖)
    rw [card_pairSet_real] at h0
    have hm := mul_le_mul_of_nonneg_left h0 (by positivity : 0 ≤ 2 / ((N : ℝ) * ((N : ℝ) - 1)))
    have hsimp : 2 / ((N : ℝ) * ((N : ℝ) - 1)) * (((N : ℝ) * ((N : ℝ) - 1) / 2) *
        ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2) = ∑ p ∈ pairSet N, ‖a p.1 - a p.2‖ ^ 2 := by
      field_simp [ne_of_gt hNpos, ne_of_gt hN1pos]
    linarith
  have hcoeff_nn : 0 ≤ ((N : ℝ) - 2) / ((N : ℝ) * (2 * (N : ℝ) - 2)) :=
    div_nonneg (by linarith) (mul_nonneg hNpos.le h2Npos.le)
  have hmul := mul_le_mul_of_nonneg_left hcs hcoeff_nn
  have hcomb :
      (1 / (2 * (N : ℝ) - 2)) * ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
        (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2) +
      (((N : ℝ) - 2) / ((N : ℝ) * (2 * (N : ℝ) - 2))) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2) =
      (1 / (N : ℝ)) * ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
        (∑ p ∈ pairSet N, ‖a p.1 - a p.2‖) ^ 2) := by
    have hcoeff : 1 / (2 * (N : ℝ) - 2) + ((N : ℝ) - 2) / ((N : ℝ) * (2 * (N : ℝ) - 2)) =
        1 / (N : ℝ) := by
      field_simp [ne_of_gt hNpos, ne_of_gt hN1pos, ne_of_gt h2Npos]
      ring
    rw [← add_mul, hcoeff]
  rw [mul_add (1 / (N : ℝ)), mul_add (1 / (2 * (N : ℝ) - 2)), hid]
  linarith

end HilbertSpaceNormInequalities

section MetricAdjustedSkewInformation

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Eigenvalues of a density matrix `ρ : MState d`. -/
def stateEig (ρ : MState d) : d → ℝ :=
  ρ.Hermitian.eigenvalues

/-- Eigenvector unitary matrix `U` diagonalizing `ρ : MState d`. -/
def stateU (ρ : MState d) : Matrix d d ℂ :=
  (ρ.Hermitian.eigenvectorUnitary : Matrix d d ℂ)

/-- Matrix representation of `A` in the eigenbasis of `ρ`: `Ã = U† A U`. -/
def eigenMat (ρ : MState d) (A : Matrix d d ℂ) : Matrix d d ℂ :=
  (stateU ρ)ᴴ * A * stateU ρ

/-- Real spectral power `ρ^α = U diag(λ_i^α) U†`. -/
def stateRpow (ρ : MState d) (α : ℝ) : Matrix d d ℂ :=
  stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ α : ℝ) : ℂ)) * (stateU ρ)ᴴ

private theorem stateU_mul_conjTranspose (ρ : MState d) : stateU ρ * (stateU ρ)ᴴ = 1 :=
  Matrix.mem_unitaryGroup_iff.mp ρ.Hermitian.eigenvectorUnitary.2

private theorem stateU_conjTranspose_mul (ρ : MState d) : (stateU ρ)ᴴ * stateU ρ = 1 :=
  Matrix.mem_unitaryGroup_iff'.mp ρ.Hermitian.eigenvectorUnitary.2

theorem stateEig_nonneg (ρ : MState d) (i : d) : 0 ≤ stateEig ρ i :=
  ρ.psd.eigenvalues_nonneg i

private theorem stateRpow_one (ρ : MState d) : stateRpow ρ 1 = ρ.m := by
  unfold stateRpow stateU stateEig
  have hspec := ρ.Hermitian.spectral_theorem
  have hdiag :
      Matrix.diagonal (fun i => (((ρ.Hermitian.eigenvalues i) ^ (1 : ℝ) : ℝ) : ℂ)) =
        Matrix.diagonal (RCLike.ofReal ∘ ρ.Hermitian.eigenvalues) := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Real.rpow_one]
    · simp [hij]
  rw [hdiag]
  simpa [Matrix.star_eq_conjTranspose, Unitary.conjStarAlgAut_apply] using hspec.symm

private theorem stateRpow_zero (ρ : MState d) : stateRpow ρ 0 = 1 := by
  unfold stateRpow
  have hdiag : Matrix.diagonal (fun i : d => (((stateEig ρ i) ^ (0 : ℝ) : ℝ) : ℂ)) = 1 := by
    ext i j
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij]
  rw [hdiag, Matrix.mul_one, stateU_mul_conjTranspose]

private theorem eigenMat_add (ρ : MState d) (A B : Matrix d d ℂ) :
    eigenMat ρ (A + B) = eigenMat ρ A + eigenMat ρ B := by
  simp only [eigenMat, Matrix.mul_add, Matrix.add_mul]

private theorem eigenMat_sub (ρ : MState d) (A B : Matrix d d ℂ) :
    eigenMat ρ (A - B) = eigenMat ρ A - eigenMat ρ B := by
  simp only [eigenMat, Matrix.mul_sub, Matrix.sub_mul]

private theorem eigenMat_sum {ι : Type*} (s : Finset ι) (ρ : MState d) (A : ι → Matrix d d ℂ) :
    eigenMat ρ (∑ i ∈ s, A i) = ∑ i ∈ s, eigenMat ρ (A i) := by
  simp only [eigenMat, Matrix.mul_sum, Matrix.sum_mul]

private theorem eigenMat_conjTranspose (ρ : MState d) (A : Matrix d d ℂ) :
    eigenMat ρ Aᴴ = (eigenMat ρ A)ᴴ := by
  simp only [eigenMat, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
    Matrix.mul_assoc]

/-- Morozova–Chentsov metric data for Hansen's metric-adjusted skew information (Sec. II):
stores the effective spectral kernel `k(x, y) = (m(c)/2) c(x, y) (x - y)² ≥ 0` on `x, y ≥ 0`
(continuous across `x = y` and `x = 0` with `k(x, x) = 0`), allowing uniform treatment of WYD
(Eqs. 9–11), QFI (Eqs. 12–14), and general symmetric monotone metrics (Eqs. 5–8). -/
structure MetricSkewKernel where
  /-- Effective nonnegative spectral weight `k(λ_i, λ_j) = (m(c)/2) c(λ_i, λ_j) (λ_i - λ_j)²`. -/
  weight : ℝ → ℝ → ℝ
  weight_nonneg : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ weight x y

/-- Metric-adjusted skew information `I_ρ^c(A) = (m(c)/2) K_ρ^c(i[ρ, A], i[ρ, A])` for an
arbitrary operator `A` (covering Hermitian observables Eq. 8, Kraus operators Eq. 26, and
unitaries Eq. 35), expressed in the spectral basis of `ρ`. -/
def metricSkewInfo (K : MetricSkewKernel) (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  ∑ i : d, ∑ j : d, K.weight (stateEig ρ i) (stateEig ρ j) * ‖eigenMat ρ A i j‖ ^ 2

/-- Spectral Hilbert-space embedding `a(A) ∈ EuclideanSpace ℂ (d × d)` such that
`‖a(A)‖² = I_ρ^c(A)` and `a` is linear in `A`. -/
def skewVec (K : MetricSkewKernel) (ρ : MState d) (A : Matrix d d ℂ) :
    EuclideanSpace ℂ (d × d) :=
  WithLp.toLp 2 fun p : d × d =>
    ((Real.sqrt (K.weight (stateEig ρ p.1) (stateEig ρ p.2)) : ℝ) : ℂ) *
      eigenMat ρ A p.1 p.2

theorem metricSkewInfo_nonneg (K : MetricSkewKernel) (ρ : MState d) (A : Matrix d d ℂ) :
    0 ≤ metricSkewInfo K ρ A :=
  Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ =>
    mul_nonneg (K.weight_nonneg (stateEig_nonneg ρ i) (stateEig_nonneg ρ j)) (sq_nonneg _)

theorem norm_sq_skewVec (K : MetricSkewKernel) (ρ : MState d) (A : Matrix d d ℂ) :
    ‖skewVec K ρ A‖ ^ 2 = metricSkewInfo K ρ A := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  unfold metricSkewInfo skewVec
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  change ‖((Real.sqrt (K.weight (stateEig ρ i) (stateEig ρ j)) : ℝ) : ℂ) *
      eigenMat ρ A i j‖ ^ 2 = _
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs,
    Real.sq_sqrt (K.weight_nonneg (stateEig_nonneg ρ i) (stateEig_nonneg ρ j))]

theorem norm_skewVec (K : MetricSkewKernel) (ρ : MState d) (A : Matrix d d ℂ) :
    ‖skewVec K ρ A‖ = Real.sqrt (metricSkewInfo K ρ A) := by
  rw [← norm_sq_skewVec K ρ A, Real.sqrt_sq (norm_nonneg _)]

theorem skewVec_add (K : MetricSkewKernel) (ρ : MState d) (A B : Matrix d d ℂ) :
    skewVec K ρ (A + B) = skewVec K ρ A + skewVec K ρ B := by
  ext ⟨i, j⟩
  change ((Real.sqrt (K.weight (stateEig ρ i) (stateEig ρ j)) : ℝ) : ℂ) *
      eigenMat ρ (A + B) i j =
    ((Real.sqrt (K.weight (stateEig ρ i) (stateEig ρ j)) : ℝ) : ℂ) * eigenMat ρ A i j +
    ((Real.sqrt (K.weight (stateEig ρ i) (stateEig ρ j)) : ℝ) : ℂ) * eigenMat ρ B i j
  rw [eigenMat_add, Matrix.add_apply, mul_add]

theorem skewVec_sub (K : MetricSkewKernel) (ρ : MState d) (A B : Matrix d d ℂ) :
    skewVec K ρ (A - B) = skewVec K ρ A - skewVec K ρ B := by
  ext ⟨i, j⟩
  change ((Real.sqrt (K.weight (stateEig ρ i) (stateEig ρ j)) : ℝ) : ℂ) *
      eigenMat ρ (A - B) i j =
    ((Real.sqrt (K.weight (stateEig ρ i) (stateEig ρ j)) : ℝ) : ℂ) * eigenMat ρ A i j -
    ((Real.sqrt (K.weight (stateEig ρ i) (stateEig ρ j)) : ℝ) : ℂ) * eigenMat ρ B i j
  rw [eigenMat_sub, Matrix.sub_apply, mul_sub]

theorem skewVec_sum {ι : Type*} (s : Finset ι) (K : MetricSkewKernel) (ρ : MState d)
    (A : ι → Matrix d d ℂ) :
    skewVec K ρ (∑ k ∈ s, A k) = ∑ k ∈ s, skewVec K ρ (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨i, j⟩
    simp [skewVec, eigenMat]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, skewVec_add, ih, Finset.sum_insert ha]

/-- Generic Morozova–Chentsov kernel built directly from a scalar `m(c) ≥ 0` and nonnegative
Morozova–Chentsov function `c(x, y) ≥ 0` (Eqs. 5–8):
`weight(x, y) = (m(c) / 2) * c(x, y) * (x - y)²`. -/
def fromMorozovaChentsov (m_c : ℝ) (hm : 0 ≤ m_c) (c : ℝ → ℝ → ℝ)
    (hc : ∀ {x y : ℝ}, 0 ≤ x → 0 ≤ y → 0 ≤ c x y) : MetricSkewKernel where
  weight x y := (m_c / 2) * c x y * (x - y) ^ 2
  weight_nonneg hx hy := mul_nonneg (mul_nonneg (by linarith) (hc hx hy)) (sq_nonneg _)

/-- Wigner–Yanase–Dyson kernel `c_α` for `0 < α < 1` (Eqs. 9–11):
`weight(x, y) = (1/2) (x^α - y^α) (x^{1-α} - y^{1-α})`. -/
def wydKernel (α : ℝ) (hα0 : 0 < α) (hα1 : α < 1) : MetricSkewKernel where
  weight x y := (1 / 2 : ℝ) * ((x ^ α - y ^ α) * (x ^ (1 - α) - y ^ (1 - α)))
  weight_nonneg {x y} hx hy := by
    refine mul_nonneg (by norm_num) ?_
    rcases le_total x y with hxy | hyx
    · exact mul_nonneg_of_nonpos_of_nonpos
        (sub_nonpos.mpr (Real.rpow_le_rpow hx hxy hα0.le))
        (sub_nonpos.mpr (Real.rpow_le_rpow hx hxy (by linarith)))
    · exact mul_nonneg
        (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx hα0.le))
        (sub_nonneg.mpr (Real.rpow_le_rpow hy hyx (by linarith)))

/-- Quantum Fisher information kernel `c_F(x, y) = 2 / (x + y)` with `m(c_F) = 1/2` (Eqs. 12–14):
`weight(x, y) = (1/2) (x - y)² / (x + y)` (and `0` when `x + y = 0`). -/
def qfiKernel : MetricSkewKernel where
  weight x y := if x + y = 0 then 0 else (1 / 2 : ℝ) * ((x - y) ^ 2 / (x + y))
  weight_nonneg {x y} hx hy := by
    split_ifs with h0
    · exact le_rfl
    · exact mul_nonneg (by norm_num) (div_nonneg (sq_nonneg _) (by linarith))

private theorem trace_stateRpow_mul_stateRpow_mul (ρ : MState d) (α β : ℝ)
    (X Y : Matrix d d ℂ) :
    (stateRpow ρ α * X * stateRpow ρ β * Y).trace =
      ∑ i : d, ∑ j : d,
        (((stateEig ρ i) ^ α * (stateEig ρ j) ^ β : ℝ) : ℂ) *
          (eigenMat ρ X i j * eigenMat ρ Y j i) := by
  unfold stateRpow eigenMat
  let U := stateU ρ
  let Dα := Matrix.diagonal (fun i : d => (((stateEig ρ i) ^ α : ℝ) : ℂ))
  let Dβ := Matrix.diagonal (fun i : d => (((stateEig ρ i) ^ β : ℝ) : ℂ))
  have hcyc :
      (U * Dα * Uᴴ * X * (U * Dβ * Uᴴ) * Y).trace =
        (Dα * (Uᴴ * X * U) * Dβ * (Uᴴ * Y * U)).trace := by
    have h1 :
        U * Dα * Uᴴ * X * (U * Dβ * Uᴴ) * Y =
          U * (Dα * (Uᴴ * X * U) * Dβ * (Uᴴ * Y)) := by
      simp only [Matrix.mul_assoc]
    rw [h1, Matrix.trace_mul_comm]
    simp only [Matrix.mul_assoc]
  rw [hcyc]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Dα, Dβ, Matrix.diagonal_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    ∑ k : d, (∑ j : d, (∑ l : d, (if i = l then (((stateEig ρ i) ^ α : ℝ) : ℂ) else 0) *
          (Uᴴ * X * U) l j) * (if j = k then (((stateEig ρ j) ^ β : ℝ) : ℂ) else 0)) *
        (Uᴴ * Y * U) k i
      = ∑ k : d, (((((stateEig ρ i) ^ α : ℝ) : ℂ) * (Uᴴ * X * U) i k) *
          (((stateEig ρ k) ^ β : ℝ) : ℂ)) * (Uᴴ * Y * U) k i := by
        refine Finset.sum_congr rfl fun k _ => ?_
        congr 1
        rw [Finset.sum_eq_single k]
        · simp only [↓reduceIte]
          congr 1
          rw [Finset.sum_eq_single i]
          · simp
          · intro l _ hli; simp [Ne.symm hli]
          · intro hi; exact absurd (Finset.mem_univ i) hi
        · intro j _ hjk; simp [hjk]
        · intro hk; exact absurd (Finset.mem_univ k) hk
    _ = ∑ j : d, (((stateEig ρ i) ^ α * (stateEig ρ j) ^ β : ℝ) : ℂ) *
          ((Uᴴ * X * U) i j * (Uᴴ * Y * U) j i) := by
        refine Finset.sum_congr rfl fun j _ => ?_
        push_cast
        ring

/-- Eq. (11) & Eq. (27): `metricSkewInfo (wydKernel α) ρ A` coincides identically with the
Wigner–Yanase–Dyson trace formula `-(1/2) Re Tr([ρ^α, A†] [ρ^{1-α}, A])` for any operator `A`
(and hence `-(1/2) Re Tr([ρ^α, A] [ρ^{1-α}, A])` for Hermitian `A`, Eq. 2 & Eq. 11). -/
theorem metricSkewInfo_wyd_eq_trace (ρ : MState d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    (A : Matrix d d ℂ) :
    metricSkewInfo (wydKernel α hα0 hα1) ρ A =
      -(1 / 2 : ℝ) *
        (((stateRpow ρ α * Aᴴ - Aᴴ * stateRpow ρ α) *
          (stateRpow ρ (1 - α) * A - A * stateRpow ρ (1 - α))).trace).re := by
  have hrpow_mul : stateRpow ρ α * stateRpow ρ (1 - α) = ρ.m := by
    rw [← stateRpow_one ρ]
    unfold stateRpow
    calc stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ α : ℝ) : ℂ)) * (stateU ρ)ᴴ *
          (stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ (1 - α) : ℝ) : ℂ)) * (stateU ρ)ᴴ)
        = stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ α : ℝ) : ℂ)) *
          ((stateU ρ)ᴴ * stateU ρ) *
          Matrix.diagonal (fun i => (((stateEig ρ i) ^ (1 - α) : ℝ) : ℂ)) * (stateU ρ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = stateU ρ * (Matrix.diagonal (fun i => (((stateEig ρ i) ^ α : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => (((stateEig ρ i) ^ (1 - α) : ℝ) : ℂ))) * (stateU ρ)ᴴ := by
          rw [stateU_conjTranspose_mul, Matrix.mul_one, Matrix.mul_assoc (stateU ρ)]
      _ = stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ (1 : ℝ) : ℝ) : ℂ)) * (stateU ρ)ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          congr 1
          funext i
          simp only [Real.rpow_one]
          rw [← Complex.ofReal_mul]
          congr 1
          by_cases h0 : stateEig ρ i = 0
          · rw [h0, Real.zero_rpow hα0.ne', zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne (stateEig_nonneg ρ i) (Ne.symm h0)),
              add_sub_cancel, Real.rpow_one]
  have hrpow_mul' : stateRpow ρ (1 - α) * stateRpow ρ α = ρ.m := by
    rw [← stateRpow_one ρ]
    unfold stateRpow
    calc stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ (1 - α) : ℝ) : ℂ)) * (stateU ρ)ᴴ *
          (stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ α : ℝ) : ℂ)) * (stateU ρ)ᴴ)
        = stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ (1 - α) : ℝ) : ℂ)) *
          ((stateU ρ)ᴴ * stateU ρ) *
          Matrix.diagonal (fun i => (((stateEig ρ i) ^ α : ℝ) : ℂ)) * (stateU ρ)ᴴ := by
          simp only [Matrix.mul_assoc]
      _ = stateU ρ * (Matrix.diagonal (fun i => (((stateEig ρ i) ^ (1 - α) : ℝ) : ℂ)) *
          Matrix.diagonal (fun i => (((stateEig ρ i) ^ α : ℝ) : ℂ))) * (stateU ρ)ᴴ := by
          rw [stateU_conjTranspose_mul, Matrix.mul_one, Matrix.mul_assoc (stateU ρ)]
      _ = stateU ρ * Matrix.diagonal (fun i => (((stateEig ρ i) ^ (1 : ℝ) : ℝ) : ℂ)) * (stateU ρ)ᴴ := by
          rw [Matrix.diagonal_mul_diagonal]
          congr 2
          congr 1
          funext i
          simp only [Real.rpow_one]
          rw [← Complex.ofReal_mul]
          congr 1
          by_cases h0 : stateEig ρ i = 0
          · rw [h0, Real.zero_rpow (by linarith : 1 - α ≠ 0), zero_mul]
          · rw [← Real.rpow_add (lt_of_le_of_ne (stateEig_nonneg ρ i) (Ne.symm h0)),
              sub_add_cancel, Real.rpow_one]
  have hexp_tr :
      ((stateRpow ρ α * Aᴴ - Aᴴ * stateRpow ρ α) *
        (stateRpow ρ (1 - α) * A - A * stateRpow ρ (1 - α))).trace =
      (stateRpow ρ α * Aᴴ * stateRpow ρ (1 - α) * A).trace -
      (stateRpow ρ 1 * Aᴴ * stateRpow ρ 0 * A).trace -
      (stateRpow ρ 0 * Aᴴ * stateRpow ρ 1 * A).trace +
      (stateRpow ρ (1 - α) * Aᴴ * stateRpow ρ α * A).trace := by
    have h1 : (stateRpow ρ α * Aᴴ * (A * stateRpow ρ (1 - α))).trace =
        (stateRpow ρ 1 * Aᴴ * stateRpow ρ 0 * A).trace := by
      rw [stateRpow_one, stateRpow_zero, Matrix.mul_one, ← hrpow_mul',
        show stateRpow ρ α * Aᴴ * (A * stateRpow ρ (1 - α)) =
          (stateRpow ρ α * Aᴴ * A) * stateRpow ρ (1 - α) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    have h2 : (Aᴴ * stateRpow ρ α * (stateRpow ρ (1 - α) * A)).trace =
        (stateRpow ρ 0 * Aᴴ * stateRpow ρ 1 * A).trace := by
      rw [stateRpow_one, stateRpow_zero, Matrix.one_mul, ← hrpow_mul]
      simp only [Matrix.mul_assoc]
    have h3 : (Aᴴ * stateRpow ρ α * (A * stateRpow ρ (1 - α))).trace =
        (stateRpow ρ (1 - α) * Aᴴ * stateRpow ρ α * A).trace := by
      rw [show Aᴴ * stateRpow ρ α * (A * stateRpow ρ (1 - α)) =
          (Aᴴ * stateRpow ρ α * A) * stateRpow ρ (1 - α) by simp only [Matrix.mul_assoc],
        Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_assoc] at h1 h2 h3 ⊢
    rw [h1, h2, h3]
    ring
  have hnorm_pair : ∀ i j : d, eigenMat ρ Aᴴ i j * eigenMat ρ A j i = ((‖eigenMat ρ A j i‖ ^ 2 : ℝ) : ℂ) := by
    intro i j
    rw [eigenMat_conjTranspose, Matrix.conjTranspose_apply, Complex.star_def,
      mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hre_term : ∀ a b : ℝ,
      ((stateRpow ρ a * Aᴴ * stateRpow ρ b * A).trace).re =
        ∑ i : d, ∑ j : d, (stateEig ρ i) ^ a * (stateEig ρ j) ^ b * ‖eigenMat ρ A j i‖ ^ 2 := by
    intro a b
    rw [trace_stateRpow_mul_stateRpow_mul, Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Complex.re_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hnorm_pair i j, ← Complex.ofReal_mul, Complex.ofReal_re]
  rw [hexp_tr, Complex.add_re, Complex.sub_re, Complex.sub_re,
    hre_term, hre_term, hre_term, hre_term]
  unfold metricSkewInfo wydKernel
  dsimp only
  rw [Finset.sum_comm]
  simp_rw [Real.rpow_one, Real.rpow_zero, mul_one, one_mul]
  have hcomb :
      -(1 / 2 : ℝ) *
        ((∑ i : d, ∑ j : d, stateEig ρ i ^ α * stateEig ρ j ^ (1 - α) * ‖eigenMat ρ A j i‖ ^ 2) -
         (∑ i : d, ∑ j : d, stateEig ρ i * ‖eigenMat ρ A j i‖ ^ 2) -
         (∑ i : d, ∑ j : d, stateEig ρ j * ‖eigenMat ρ A j i‖ ^ 2) +
         (∑ i : d, ∑ j : d, stateEig ρ i ^ (1 - α) * stateEig ρ j ^ α * ‖eigenMat ρ A j i‖ ^ 2)) =
      ∑ i : d, ∑ j : d,
        (1 / 2 : ℝ) * (stateEig ρ i + stateEig ρ j -
          stateEig ρ i ^ α * stateEig ρ j ^ (1 - α) -
          stateEig ρ i ^ (1 - α) * stateEig ρ j ^ α) * ‖eigenMat ρ A j i‖ ^ 2 := by
    simp_rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    ring
  rw [hcomb]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have hx1 : stateEig ρ i ^ α * stateEig ρ i ^ (1 - α) = stateEig ρ i := by
    by_cases h0 : stateEig ρ i = 0
    · rw [h0, Real.zero_rpow hα0.ne', zero_mul]
    · rw [← Real.rpow_add (lt_of_le_of_ne (stateEig_nonneg ρ i) (Ne.symm h0)),
        add_sub_cancel, Real.rpow_one]
  have hy1 : stateEig ρ j ^ α * stateEig ρ j ^ (1 - α) = stateEig ρ j := by
    by_cases h0 : stateEig ρ j = 0
    · rw [h0, Real.zero_rpow hα0.ne', zero_mul]
    · rw [← Real.rpow_add (lt_of_le_of_ne (stateEig_nonneg ρ j) (Ne.symm h0)),
        add_sub_cancel, Real.rpow_one]
  have hfac :
      (stateEig ρ j ^ α - stateEig ρ i ^ α) * (stateEig ρ j ^ (1 - α) - stateEig ρ i ^ (1 - α)) =
        stateEig ρ i + stateEig ρ j -
          stateEig ρ i ^ α * stateEig ρ j ^ (1 - α) -
          stateEig ρ i ^ (1 - α) * stateEig ρ j ^ α := by
    linarith [hx1, hy1]
  rw [hfac]

/-- Eqs. (3)–(4) & (12)–(14): for any Hermitian observable `A` and Hermitian symmetric logarithmic
derivative `L` satisfying `i [ρ, A] = (1/2) (L ρ + ρ L)` (Eq. 4) supported on the non-kernel
pairs (`λ_i + λ_j = 0 → L̃_{ij} = 0`), we have `(1/4) Re Tr(ρ L²) = I_ρ^{c_F}(A)` (Eq. 14). -/
theorem metricSkewInfo_qfi_eq_sld (ρ : MState d) {A L : Matrix d d ℂ}
    (hL : L.IsHermitian)
    (hSLD : Complex.I • (ρ.m * A - A * ρ.m) = ((1 / 2 : ℝ) : ℂ) • (L * ρ.m + ρ.m * L)) :
    metricSkewInfo qfiKernel ρ A = (1 / 4 : ℝ) * ((ρ.m * (L * L)).trace).re := by
  have hconj_eq : eigenMat ρ (Complex.I • (ρ.m * A - A * ρ.m)) =
      eigenMat ρ (((1 / 2 : ℝ) : ℂ) • (L * ρ.m + ρ.m * L)) := by
    rw [hSLD]
  have hρ_eig : eigenMat ρ ρ.m = Matrix.diagonal (fun i : d => ((stateEig ρ i : ℝ) : ℂ)) := by
    rw [← stateRpow_one ρ]
    unfold eigenMat stateRpow
    rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, stateU_conjTranspose_mul, Matrix.one_mul,
      Matrix.mul_assoc, stateU_conjTranspose_mul, Matrix.mul_one]
    ext i j
    by_cases hij : i = j
    · subst hij; simp [Real.rpow_one]
    · simp [hij]
  have hmul_eig : ∀ X Y : Matrix d d ℂ, eigenMat ρ (X * Y) = eigenMat ρ X * eigenMat ρ Y := by
    intro X Y
    unfold eigenMat
    calc (stateU ρ)ᴴ * (X * Y) * stateU ρ
        = (stateU ρ)ᴴ * X * 1 * Y * stateU ρ := by simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (stateU ρ)ᴴ * X * (stateU ρ * (stateU ρ)ᴴ) * Y * stateU ρ := by
          rw [stateU_mul_conjTranspose]
      _ = (stateU ρ)ᴴ * X * stateU ρ * ((stateU ρ)ᴴ * Y * stateU ρ) := by
          simp only [Matrix.mul_assoc]
  have hsmul_eig : ∀ (c : ℂ) (X : Matrix d d ℂ), eigenMat ρ (c • X) = c • eigenMat ρ X := by
    intro c X
    simp only [eigenMat, Matrix.mul_smul, Matrix.smul_mul]
  have hentry : ∀ i j : d,
      Complex.I * ((stateEig ρ i - stateEig ρ j : ℝ) : ℂ) * eigenMat ρ A i j =
        ((1 / 2 : ℝ) : ℂ) * ((stateEig ρ i + stateEig ρ j : ℝ) : ℂ) * eigenMat ρ L i j := by
    intro i j
    have h := congrFun (congrFun hconj_eq i) j
    have hLhs : eigenMat ρ (Complex.I • (ρ.m * A - A * ρ.m)) i j =
        Complex.I * ((stateEig ρ i - stateEig ρ j : ℝ) : ℂ) * eigenMat ρ A i j := by
      have hsc : eigenMat ρ (Complex.I • (ρ.m * A - A * ρ.m)) =
          Complex.I • (eigenMat ρ ρ.m * eigenMat ρ A - eigenMat ρ A * eigenMat ρ ρ.m) := by
        rw [hsmul_eig, eigenMat_sub, hmul_eig, hmul_eig]
      rw [hsc, hρ_eig]
      simp only [Matrix.smul_apply, Matrix.sub_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        smul_eq_mul]
      push_cast
      ring
    have hRhs : eigenMat ρ (((1 / 2 : ℝ) : ℂ) • (L * ρ.m + ρ.m * L)) i j =
        ((1 / 2 : ℝ) : ℂ) * ((stateEig ρ i + stateEig ρ j : ℝ) : ℂ) * eigenMat ρ L i j := by
      have hsc : eigenMat ρ (((1 / 2 : ℝ) : ℂ) • (L * ρ.m + ρ.m * L)) =
          ((1 / 2 : ℝ) : ℂ) • (eigenMat ρ L * eigenMat ρ ρ.m + eigenMat ρ ρ.m * eigenMat ρ L) := by
        rw [hsmul_eig, eigenMat_add, hmul_eig, hmul_eig]
      rw [hsc, hρ_eig]
      simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.diagonal_mul, Matrix.mul_diagonal,
        smul_eq_mul]
      push_cast
      ring
    rw [← hLhs, ← hRhs]
    exact h
  have htrL : ((ρ.m * (L * L)).trace).re =
      ∑ i : d, ∑ j : d, (1 / 2 : ℝ) * (stateEig ρ i + stateEig ρ j) * ‖eigenMat ρ L i j‖ ^ 2 := by
    have h1 : (ρ.m * (L * L)).trace = (stateRpow ρ 1 * L * stateRpow ρ 0 * L).trace := by
      rw [stateRpow_one, stateRpow_zero, Matrix.mul_one, Matrix.mul_assoc]
    rw [h1, trace_stateRpow_mul_stateRpow_mul, Complex.re_sum]
    have hsym : ∀ i j : d, eigenMat ρ L j i = star (eigenMat ρ L i j) := by
      intro i j
      have hLh : (eigenMat ρ L)ᴴ = eigenMat ρ L := by rw [← eigenMat_conjTranspose, hL.eq]
      have := congrFun (congrFun hLh j) i
      simpa [Matrix.conjTranspose_apply] using this.symm
    have hraw :
        (∑ i : d, (∑ j : d, (((stateEig ρ i) ^ (1 : ℝ) * (stateEig ρ j) ^ (0 : ℝ) : ℝ) : ℂ) *
            (eigenMat ρ L i j * eigenMat ρ L j i)).re) =
          ∑ i : d, ∑ j : d, stateEig ρ i * ‖eigenMat ρ L i j‖ ^ 2 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hsym i j, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Real.rpow_one, Real.rpow_zero, mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
    rw [hraw]
    have hswap : (∑ i : d, ∑ j : d, stateEig ρ j * ‖eigenMat ρ L i j‖ ^ 2) =
        ∑ i : d, ∑ j : d, stateEig ρ i * ‖eigenMat ρ L i j‖ ^ 2 := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [hsym j i, norm_star]
    have hexp :
        (∑ i : d, ∑ j : d, (1 / 2 : ℝ) * (stateEig ρ i + stateEig ρ j) * ‖eigenMat ρ L i j‖ ^ 2) =
        (1 / 2 : ℝ) * ((∑ i : d, ∑ j : d, stateEig ρ i * ‖eigenMat ρ L i j‖ ^ 2) +
          (∑ i : d, ∑ j : d, stateEig ρ j * ‖eigenMat ρ L i j‖ ^ 2)) := by
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      ring
    rw [hexp, hswap]
    ring
  rw [htrL]
  unfold metricSkewInfo qfiKernel
  dsimp only
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  split_ifs with h0
  · rw [h0]
    ring
  · have hnorm_eq := congrArg (fun z : ℂ => ‖z‖ ^ 2) (hentry i j)
    simp only [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs, one_mul, mul_pow,
      sq_abs] at hnorm_eq
    have hsum_pos : 0 < stateEig ρ i + stateEig ρ j :=
      lt_of_le_of_ne (add_nonneg (stateEig_nonneg ρ i) (stateEig_nonneg ρ j)) (Ne.symm h0)
    field_simp [ne_of_gt hsum_pos]
    nlinarith

/-- Frobenius-norm quantum variance `Δ_ρ²(A) = ‖(A - ⟨A⟩ I) √ρ‖_F²` (Sec. III Corollaries 3–4). -/
def frobVarVec (ρ : MState d) (A : Matrix d d ℂ) : EuclideanSpace ℂ (d × d) :=
  let cA := A - (ρ.m * A).trace • (1 : Matrix d d ℂ)
  let M := cA * stateRpow ρ (1 / 2)
  WithLp.toLp 2 fun p : d × d => M p.1 p.2

/-- Quantum variance `Δ_ρ²(A) = ‖(A - ⟨A⟩ I) √ρ‖_F²` (Corollaries 3–4, Eqs. 20, 22). -/
def frobVar (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  ‖frobVarVec ρ A‖ ^ 2

/-- Standard deviation `Δ_ρ(A) = ‖(A - ⟨A⟩ I) √ρ‖_F`. -/
def frobStdDev (ρ : MState d) (A : Matrix d d ℂ) : ℝ :=
  ‖frobVarVec ρ A‖

theorem frobVar_eq_sq_frobStdDev (ρ : MState d) (A : Matrix d d ℂ) :
    frobVar ρ A = (frobStdDev ρ A) ^ 2 := rfl

private theorem frobVarVec_add (ρ : MState d) (A B : Matrix d d ℂ) :
    frobVarVec ρ (A + B) = frobVarVec ρ A + frobVarVec ρ B := by
  ext ⟨i, j⟩
  simp only [frobVarVec, Matrix.mul_add, Matrix.trace_add, add_smul, PiLp.add_apply]
  have h : (A + B - ((ρ.m * A).trace • (1 : Matrix d d ℂ) + (ρ.m * B).trace • (1 : Matrix d d ℂ))) *
      stateRpow ρ (1 / 2) =
      (A - (ρ.m * A).trace • (1 : Matrix d d ℂ)) * stateRpow ρ (1 / 2) +
      (B - (ρ.m * B).trace • (1 : Matrix d d ℂ)) * stateRpow ρ (1 / 2) := by
    rw [← Matrix.add_mul]
    congr 1
    abel
  exact congrFun (congrFun h i) j

private theorem frobVarVec_sub (ρ : MState d) (A B : Matrix d d ℂ) :
    frobVarVec ρ (A - B) = frobVarVec ρ A - frobVarVec ρ B := by
  ext ⟨i, j⟩
  simp only [frobVarVec, Matrix.mul_sub, Matrix.trace_sub, sub_smul, PiLp.sub_apply]
  have h : (A - B - ((ρ.m * A).trace • (1 : Matrix d d ℂ) - (ρ.m * B).trace • (1 : Matrix d d ℂ))) *
      stateRpow ρ (1 / 2) =
      (A - (ρ.m * A).trace • (1 : Matrix d d ℂ)) * stateRpow ρ (1 / 2) -
      (B - (ρ.m * B).trace • (1 : Matrix d d ℂ)) * stateRpow ρ (1 / 2) := by
    rw [← Matrix.sub_mul]
    congr 1
    abel
  exact congrFun (congrFun h i) j

private theorem frobVarVec_sum {ι : Type*} (s : Finset ι) (ρ : MState d)
    (A : ι → Matrix d d ℂ) :
    frobVarVec ρ (∑ k ∈ s, A k) = ∑ k ∈ s, frobVarVec ρ (A k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨i, j⟩
    simp [frobVarVec]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, frobVarVec_add, ih, Finset.sum_insert ha]

end MetricAdjustedSkewInformation

section MainTheorems

variable {d : Type} [Fintype d] [DecidableEq d]

/-- **Theorem 1 (Eqs. 15, 17)**: tighter sum uncertainty relation of metric-adjusted skew
information for `N ≥ 2` observables `A₁, ..., A_N`:
`∑_i I_ρ^c(A_i) ≥ max_{x ∈ {0, 1}} (1/(2N-2)) [ (2/(N(N-1))) (∑_{i<j} √I_ρ^c(A_i ± A_j))² + ∑_{i<j} I_ρ^c(A_i ∓ A_j) ]`. -/
theorem theorem1_metric_skew_ur_eq15 (K : MetricSkewKernel) (ρ : MState d)
    {N : ℕ} (hN : 2 ≤ N) (A : Fin N → Matrix d d ℂ) :
    max
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo K ρ (A p.1 + A p.2))) ^ 2 +
          ∑ p ∈ pairSet N, metricSkewInfo K ρ (A p.1 - A p.2)))
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo K ρ (A p.1 - A p.2))) ^ 2 +
          ∑ p ∈ pairSet N, metricSkewInfo K ρ (A p.1 + A p.2))) ≤
    ∑ i : Fin N, metricSkewInfo K ρ (A i) := by
  have h16 := norm_ineq_eq16 hN (fun i => skewVec K ρ (A i))
  simp_rw [← skewVec_add, ← skewVec_sub, norm_sq_skewVec, norm_skewVec] at h16
  exact max_le h16.1 h16.2

/-- **Corollary 1 (Eq. 18)**: sum uncertainty relation for Wigner–Yanase–Dyson skew information
`I_ρ^α` (`0 < α < 1`; with `α = 1/2` giving Wigner–Yanase skew information). -/
theorem corollary1_wyd_ur_eq18 (ρ : MState d) {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {N : ℕ} (hN : 2 ≤ N) (A : Fin N → Matrix d d ℂ) :
    max
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo (wydKernel α hα0 hα1) ρ (A p.1 + A p.2))) ^ 2 +
          ∑ p ∈ pairSet N, metricSkewInfo (wydKernel α hα0 hα1) ρ (A p.1 - A p.2)))
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo (wydKernel α hα0 hα1) ρ (A p.1 - A p.2))) ^ 2 +
          ∑ p ∈ pairSet N, metricSkewInfo (wydKernel α hα0 hα1) ρ (A p.1 + A p.2))) ≤
    ∑ i : Fin N, metricSkewInfo (wydKernel α hα0 hα1) ρ (A i) :=
  theorem1_metric_skew_ur_eq15 (wydKernel α hα0 hα1) ρ hN A

/-- **Corollary 2 (Eq. 19)**: sum uncertainty relation for quantum Fisher information `I_ρ^F`. -/
theorem corollary2_qfi_ur_eq19 (ρ : MState d) {N : ℕ} (hN : 2 ≤ N) (A : Fin N → Matrix d d ℂ) :
    max
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo qfiKernel ρ (A p.1 + A p.2))) ^ 2 +
          ∑ p ∈ pairSet N, metricSkewInfo qfiKernel ρ (A p.1 - A p.2)))
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo qfiKernel ρ (A p.1 - A p.2))) ^ 2 +
          ∑ p ∈ pairSet N, metricSkewInfo qfiKernel ρ (A p.1 + A p.2))) ≤
    ∑ i : Fin N, metricSkewInfo qfiKernel ρ (A i) :=
  theorem1_metric_skew_ur_eq15 qfiKernel ρ hN A

/-- **Corollary 3 (Eq. 20)**: sum uncertainty relation for Frobenius quantum variance `Δ_ρ²`. -/
theorem corollary3_variance_ur_eq20 (ρ : MState d) {N : ℕ} (hN : 2 ≤ N)
    (A : Fin N → Matrix d d ℂ) :
    max
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, frobStdDev ρ (A p.1 + A p.2)) ^ 2 +
          ∑ p ∈ pairSet N, frobVar ρ (A p.1 - A p.2)))
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, frobStdDev ρ (A p.1 - A p.2)) ^ 2 +
          ∑ p ∈ pairSet N, frobVar ρ (A p.1 + A p.2))) ≤
    ∑ i : Fin N, frobVar ρ (A i) := by
  have h16 := norm_ineq_eq16 hN (fun i => frobVarVec ρ (A i))
  simp_rw [← frobVarVec_add, ← frobVarVec_sub] at h16
  exact max_le h16.1 h16.2

/-- **Corollary 4 (Eq. 22)**: Ren et al.-type sum uncertainty relation for quantum variance `Δ_ρ²`. -/
theorem corollary4_variance_ur_eq22 (ρ : MState d) {N : ℕ} (hN : 2 ≤ N)
    (A : Fin N → Matrix d d ℂ) :
    (1 / (N : ℝ)) *
      (frobVar ρ (∑ i : Fin N, A i) +
        (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, frobStdDev ρ (A p.1 - A p.2)) ^ 2) ≤
    ∑ i : Fin N, frobVar ρ (A i) := by
  have h23 := norm_ineq_eq23 hN (fun i => frobVarVec ρ (A i))
  simp_rw [← frobVarVec_sum, ← frobVarVec_sub] at h23
  exact h23

/-- **Eq. (24) dominance**: Theorem 1 (Eq. 15) is always at least as tight as Ren et al.'s
Eq. (21) for all states `ρ`, kernels `K`, `N ≥ 2`, and observables `A`. -/
theorem theorem1_tighter_than_ren_eq24 (K : MetricSkewKernel) (ρ : MState d)
    {N : ℕ} (hN : 2 ≤ N) (A : Fin N → Matrix d d ℂ) :
    (1 / (N : ℝ)) *
      (metricSkewInfo K ρ (∑ i : Fin N, A i) +
        (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo K ρ (A p.1 - A p.2))) ^ 2) ≤
    max
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo K ρ (A p.1 + A p.2))) ^ 2 +
          ∑ p ∈ pairSet N, metricSkewInfo K ρ (A p.1 - A p.2)))
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo K ρ (A p.1 - A p.2))) ^ 2 +
          ∑ p ∈ pairSet N, metricSkewInfo K ρ (A p.1 + A p.2))) := by
  have h24 := norm_ineq_eq16_tighter_eq23 hN (fun i => skewVec K ρ (A i))
  simp_rw [← skewVec_sum, ← skewVec_add, ← skewVec_sub, norm_sq_skewVec, norm_skewVec] at h24
  exact h24.trans (le_max_right _ _)

/-- Strict separation witness for Eq. (24): for `N = 3` and three orthogonal vectors with
distinct pairwise distances `‖a₁ - a₂‖ ≠ ‖a₁ - a₃‖`, Eq. (16) is strictly tighter than Eq. (23). -/
theorem eq16_strictly_tighter_eq23_witness :
    ∃ (a : Fin 3 → EuclideanSpace ℂ (Fin 1)),
      (1 / (3 : ℝ)) *
        (‖∑ i : Fin 3, a i‖ ^ 2 +
          (2 / ((3 : ℝ) * ((3 : ℝ) - 1))) * (∑ p ∈ pairSet 3, ‖a p.1 - a p.2‖) ^ 2) <
      (1 / (2 * (3 : ℝ) - 2)) *
        ((2 / ((3 : ℝ) * ((3 : ℝ) - 1))) * (∑ p ∈ pairSet 3, ‖a p.1 - a p.2‖) ^ 2 +
          ∑ p ∈ pairSet 3, ‖a p.1 + a p.2‖ ^ 2) := by
  let v : ℝ → EuclideanSpace ℂ (Fin 1) := fun r => WithLp.toLp 2 ![(r : ℂ)]
  let a : Fin 3 → EuclideanSpace ℂ (Fin 1) := ![v 0, v 0, v 1]
  refine ⟨a, ?_⟩
  have hnorm_v : ∀ r : ℝ, ‖v r‖ = |r| := fun r => by
    have hsq : ‖v r‖ ^ 2 = |r| ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      simp [v, sq_abs]
    exact (sq_eq_sq₀ (norm_nonneg _) (abs_nonneg _)).mp hsq
  have hadd_v : ∀ r s : ℝ, v r + v s = v (r + s) := fun r s => by
    ext i; fin_cases i; simp [v]
  have hsub_v : ∀ r s : ℝ, v r - v s = v (r - s) := fun r s => by
    ext i; fin_cases i; simp [v]
  have hpair : pairSet 3 = {(0, 1), (0, 2), (1, 2)} := by decide
  have hsum_a : ∑ i : Fin 3, a i = v 1 := by
    rw [Fin.sum_univ_three]
    simp only [a, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, hadd_v]
    norm_num
  have hs_sub : ∑ p ∈ pairSet 3, ‖a p.1 - a p.2‖ = 2 := by
    rw [hpair]
    simp [a, hsub_v, hnorm_v]
    norm_num
  have hs_add : ∑ p ∈ pairSet 3, ‖a p.1 + a p.2‖ ^ 2 = 2 := by
    rw [hpair]
    simp [a, hadd_v, hnorm_v]
    norm_num
  rw [hsum_a, hs_sub, hs_add, hnorm_v]
  norm_num

/-- Metric-adjusted skew information of a quantum channel `Φ` with `n` Kraus operators
`K_1, ..., K_n` (Eqs. 25, 28): `I_ρ^c(Φ) = ∑_{i=1}^n I_ρ^c(K_i)`. -/
def channelSkewInfo (K : MetricSkewKernel) (ρ : MState d) {n : ℕ}
    (E : Fin n → Matrix d d ℂ) : ℝ :=
  ∑ i : Fin n, metricSkewInfo K ρ (E i)

/-- Stacked Hilbert-space vector `a(Φ) ∈ EuclideanSpace ℂ (Fin n × (d × d))` representing a
channel's Kraus tuple (Eq. 28). -/
def channelSkewVec (K : MetricSkewKernel) (ρ : MState d) {n : ℕ}
    (E : Fin n → Matrix d d ℂ) : EuclideanSpace ℂ (Fin n × (d × d)) :=
  WithLp.toLp 2 fun q : Fin n × (d × d) => skewVec K ρ (E q.1) q.2

theorem norm_sq_channelSkewVec (K : MetricSkewKernel) (ρ : MState d) {n : ℕ}
    (E : Fin n → Matrix d d ℂ) :
    ‖channelSkewVec K ρ E‖ ^ 2 = channelSkewInfo K ρ E := by
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  unfold channelSkewInfo
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← norm_sq_skewVec K ρ (E i), EuclideanSpace.norm_sq_eq]
  rfl

theorem norm_channelSkewVec (K : MetricSkewKernel) (ρ : MState d) {n : ℕ}
    (E : Fin n → Matrix d d ℂ) :
    ‖channelSkewVec K ρ E‖ = Real.sqrt (channelSkewInfo K ρ E) := by
  rw [← norm_sq_channelSkewVec K ρ E, Real.sqrt_sq (norm_nonneg _)]

/-- Permuting the Kraus operators leaves `I_ρ^c(Φ)` invariant (Eqs. 25, 29–32). -/
theorem channelSkewInfo_perm (K : MetricSkewKernel) (ρ : MState d) {n : ℕ}
    (E : Fin n → Matrix d d ℂ) (π : Equiv.Perm (Fin n)) :
    channelSkewInfo K ρ (E ∘ π) = channelSkewInfo K ρ E :=
  Equiv.sum_comp π (fun i => metricSkewInfo K ρ (E i))

private theorem channelSkewVec_add (K : MetricSkewKernel) (ρ : MState d) {n : ℕ}
    (E F : Fin n → Matrix d d ℂ) :
    channelSkewVec K ρ (fun i => E i + F i) =
      channelSkewVec K ρ E + channelSkewVec K ρ F := by
  ext ⟨i, p⟩
  change skewVec K ρ (E i + F i) p = skewVec K ρ (E i) p + skewVec K ρ (F i) p
  rw [skewVec_add]
  rfl

private theorem channelSkewVec_sub (K : MetricSkewKernel) (ρ : MState d) {n : ℕ}
    (E F : Fin n → Matrix d d ℂ) :
    channelSkewVec K ρ (fun i => E i - F i) =
      channelSkewVec K ρ E - channelSkewVec K ρ F := by
  ext ⟨i, p⟩
  change skewVec K ρ (E i - F i) p = skewVec K ρ (E i) p - skewVec K ρ (F i) p
  rw [skewVec_sub]
  rfl

private theorem channelSkewVec_sum {ι : Type*} (s : Finset ι) (K : MetricSkewKernel)
    (ρ : MState d) {n : ℕ} (E : ι → Fin n → Matrix d d ℂ) :
    channelSkewVec K ρ (fun i => ∑ k ∈ s, E k i) = ∑ k ∈ s, channelSkewVec K ρ (E k) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext ⟨i, p⟩
    simp [channelSkewVec, skewVec, eigenMat]
  | insert a t ha ih =>
    have hfun : (fun i => ∑ k ∈ insert a t, E k i) = (fun i => E a i + ∑ k ∈ t, E k i) := by
      funext i
      exact Finset.sum_insert ha
    rw [hfun, channelSkewVec_add, ih, Finset.sum_insert ha]

/-- **Theorem 2 — `LB1` bound (Eqs. 29–30)** for `N ≥ 3` quantum channels and any Kraus
permutations `π : Fin N → Equiv.Perm (Fin n)`. -/
theorem theorem2_channel_lb1_eq30 (K : MetricSkewKernel) (ρ : MState d)
    {N n : ℕ} (hN : 3 ≤ N) (E : Fin N → Fin n → Matrix d d ℂ)
    (π : Fin N → Equiv.Perm (Fin n)) :
    (1 / ((N : ℝ) - 2)) *
      ((∑ p ∈ pairSet N,
          channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i))) -
        (1 / ((N : ℝ) - 1) ^ 2) *
          (∑ p ∈ pairSet N,
            Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i)))) ^ 2) ≤
    ∑ s : Fin N, channelSkewInfo K ρ (E s) := by
  have h := norm_ineq_lb1 hN (fun s => channelSkewVec K ρ (E s ∘ π s))
  simp_rw [← channelSkewVec_add, norm_sq_channelSkewVec, norm_channelSkewVec,
    channelSkewInfo_perm] at h
  exact h

/-- **Theorem 2 — `LB2` bound (Eqs. 29, 31)** for `N ≥ 2` quantum channels and any Kraus
permutations `π : Fin N → Equiv.Perm (Fin n)`. -/
theorem theorem2_channel_lb2_eq31 (K : MetricSkewKernel) (ρ : MState d)
    {N n : ℕ} (hN : 2 ≤ N) (E : Fin N → Fin n → Matrix d d ℂ)
    (π : Fin N → Equiv.Perm (Fin n)) :
    (1 / (N : ℝ)) *
      (channelSkewInfo K ρ (fun i => ∑ s : Fin N, E s (π s i)) +
        (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N,
            Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) - E p.2 (π p.2 i)))) ^ 2) ≤
    ∑ s : Fin N, channelSkewInfo K ρ (E s) := by
  have h := norm_ineq_eq23 hN (fun s => channelSkewVec K ρ (E s ∘ π s))
  simp_rw [← channelSkewVec_sum, ← channelSkewVec_sub, norm_sq_channelSkewVec,
    norm_channelSkewVec, channelSkewInfo_perm] at h
  exact h

/-- **Theorem 2 — `LB3` bound (Eqs. 29, 32)** (both `x = 0` and `x = 1` branches) for `N ≥ 2`
quantum channels and any Kraus permutations `π : Fin N → Equiv.Perm (Fin n)`. -/
theorem theorem2_channel_lb3_eq32 (K : MetricSkewKernel) (ρ : MState d)
    {N n : ℕ} (hN : 2 ≤ N) (E : Fin N → Fin n → Matrix d d ℂ)
    (π : Fin N → Equiv.Perm (Fin n)) :
    max
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N,
            Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i)))) ^ 2 +
          ∑ p ∈ pairSet N,
            channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) - E p.2 (π p.2 i))))
      ((1 / (2 * (N : ℝ) - 2)) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ p ∈ pairSet N,
            Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) - E p.2 (π p.2 i)))) ^ 2 +
          ∑ p ∈ pairSet N,
            channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i)))) ≤
    ∑ s : Fin N, channelSkewInfo K ρ (E s) := by
  have h := norm_ineq_eq16 hN (fun s => channelSkewVec K ρ (E s ∘ π s))
  simp_rw [← channelSkewVec_add, ← channelSkewVec_sub, norm_sq_channelSkewVec,
    norm_channelSkewVec, channelSkewInfo_perm] at h
  exact max_le h.1 h.2

/-- **Theorem 2 combined (Eq. 29)**: `∑_s I_ρ^c(Φ_s) ≥ max{LB1, LB2, LB3}` for `N ≥ 3`
quantum channels and any Kraus permutations `π`. -/
theorem theorem2_channel_ur_eq29 (K : MetricSkewKernel) (ρ : MState d)
    {N n : ℕ} (hN : 3 ≤ N) (E : Fin N → Fin n → Matrix d d ℂ)
    (π : Fin N → Equiv.Perm (Fin n)) :
    max
      ((1 / ((N : ℝ) - 2)) *
        ((∑ p ∈ pairSet N,
            channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i))) -
          (1 / ((N : ℝ) - 1) ^ 2) *
            (∑ p ∈ pairSet N,
              Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i)))) ^ 2))
      (max
        ((1 / (N : ℝ)) *
          (channelSkewInfo K ρ (fun i => ∑ s : Fin N, E s (π s i)) +
            (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
              (∑ p ∈ pairSet N,
                Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) - E p.2 (π p.2 i)))) ^ 2))
        (max
          ((1 / (2 * (N : ℝ) - 2)) *
            ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
              (∑ p ∈ pairSet N,
                Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i)))) ^ 2 +
              ∑ p ∈ pairSet N,
                channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) - E p.2 (π p.2 i))))
          ((1 / (2 * (N : ℝ) - 2)) *
            ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
              (∑ p ∈ pairSet N,
                Real.sqrt (channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) - E p.2 (π p.2 i)))) ^ 2 +
              ∑ p ∈ pairSet N,
                channelSkewInfo K ρ (fun i => E p.1 (π p.1 i) + E p.2 (π p.2 i)))))) ≤
    ∑ s : Fin N, channelSkewInfo K ρ (E s) :=
  max_le (theorem2_channel_lb1_eq30 K ρ hN E π)
    (max_le (theorem2_channel_lb2_eq31 K ρ (by omega) E π)
      (theorem2_channel_lb3_eq32 K ρ (by omega) E π))

/-- **Corollary 5 (Eqs. 36–39)**: sum uncertainty relation `∑_s I_ρ^c(U_s) ≥ max{Lb1, Lb2, Lb3}`
for `N ≥ 3` unitary (or arbitrary) operators `U₁, ..., U_N`. -/
theorem corollary5_unitary_ur_eq36 (K : MetricSkewKernel) (ρ : MState d)
    {N : ℕ} (hN : 3 ≤ N) (U : Fin N → Matrix d d ℂ) :
    max
      ((1 / ((N : ℝ) - 2)) *
        ((∑ p ∈ pairSet N, metricSkewInfo K ρ (U p.1 + U p.2)) -
          (1 / ((N : ℝ) - 1) ^ 2) *
            (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo K ρ (U p.1 + U p.2))) ^ 2))
      (max
        ((1 / (N : ℝ)) *
          (metricSkewInfo K ρ (∑ s : Fin N, U s) +
            (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
              (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo K ρ (U p.1 - U p.2))) ^ 2))
        (max
          ((1 / (2 * (N : ℝ) - 2)) *
            ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
              (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo K ρ (U p.1 + U p.2))) ^ 2 +
              ∑ p ∈ pairSet N, metricSkewInfo K ρ (U p.1 - U p.2)))
          ((1 / (2 * (N : ℝ) - 2)) *
            ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
              (∑ p ∈ pairSet N, Real.sqrt (metricSkewInfo K ρ (U p.1 - U p.2))) ^ 2 +
              ∑ p ∈ pairSet N, metricSkewInfo K ρ (U p.1 + U p.2))))) ≤
    ∑ s : Fin N, metricSkewInfo K ρ (U s) := by
  have h1 := norm_ineq_lb1 hN (fun s => skewVec K ρ (U s))
  have h2 := norm_ineq_eq23 (by omega : 2 ≤ N) (fun s => skewVec K ρ (U s))
  have h3 := norm_ineq_eq16 (by omega : 2 ≤ N) (fun s => skewVec K ρ (U s))
  simp_rw [← skewVec_sum, ← skewVec_add, ← skewVec_sub, norm_sq_skewVec, norm_skewVec] at h1 h2 h3
  exact max_le h1 (max_le h2 (max_le h3.1 h3.2))

end MainTheorems

end QatlibQuantumInformation.Papers.MetricSkewUR23
