module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import QuantumInfo.States.Mixed.MState
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt

@[expose] public section

/-!
# Parameterized Multi-Observable Sum Uncertainty Relations

Formalization of:
Jing-Feng Wu, Qing-Hua Zhang, and Shao-Ming Fei,
*Parameterized Multi-observable Sum Uncertainty Relations*,
Eur. Phys. J. Plus 138, 287 (2023), doi:10.1140/epjp/s13360-023-03873-x,
arXiv:2211.03301v2.

## Main results
* `pairIndexSet`, `param_parallelogram_pairs`, `eq10_param_parallelogram`,
  `eq16_sum_add_sq`, `eq17_sum_sub_sq`, `eq18_ab_parallelogram` (Sec. II, Eqs. (8), (10), (16)–(18)):
  general Hilbert-space parameterized parallelogram identities for `N` vectors.
* `mixVar`, `mixStdDev`, `fluctVec`, `norm_fluctVec_sq_eq_mixVar` (Eq. (7)):
  exact vectorization representation `Δ²_ρ(M) = ‖(I ⊗ δM)|√ρ⟩‖²` for mixed quantum states.
* `lb1Term`, `lb1`, `theorem1_param_sum_ur`, `theorem1_perm_sum_ur` (Theorem 1, Eqs. (9), (14)–(15)):
  parameterized multi-observable variance-sum lower bound `LB1` and its permutation strengthening,
  plus `theorem1_eq6_zhang_special` (`α = 1`, Eq. (6)) and `theorem1_lb1_eq_zero_iff`
  (vanishing iff every observable has zero variance).
* `lb2X`, `lb2Y`, `lb2Z`, `theorem2_param_sum_ur_X`, `theorem2_param_sum_ur_Y`,
  `theorem2_param_sum_ur_Z`, `theorem2_param_sum_ur` (Theorem 2, Eqs. (19)–(22)), plus
  specializations `eq5_song_sum_ur` (Eq. (5)) and `theorem2_eq26_28_special` (Eqs. (26)–(28)).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.ParamMultiUR23

open scoped BigOperators InnerProductSpace Matrix

/-! ### Ordered-pair sums and parameterized Hilbert-space parallelogram laws -/

section PairNormIdentities

/-- The index finset of strictly ordered pairs `{(i, j) ∈ Fin N × Fin N | i < j}`. -/
def pairIndexSet (N : ℕ) : Finset (Fin N × Fin N) :=
  Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2

/-- The cardinality of `pairIndexSet N` is `N * (N - 1) / 2`, expressed multiplicatively as
`2 * (pairIndexSet N).card = N * (N - 1)`. -/
theorem two_mul_card_pairIndexSet (N : ℕ) :
    2 * (pairIndexSet N).card = N * (N - 1) := by
  let ltSet := Finset.univ.filter fun p : Fin N × Fin N => p.1 < p.2
  let gtSet := Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1
  let eqSet := Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2
  have hcard_gt : gtSet.card = ltSet.card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      have h1 := congrArg Prod.fst h
      have h2 := congrArg Prod.snd h
      exact Prod.ext h2 h1
    · intro q hq
      refine ⟨(q.2, q.1), ?_, rfl⟩
      simp only [gtSet, ltSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
      exact hq
  have hcard_eq : eqSet.card = N := by
    have hbij : eqSet.card = (Finset.univ : Finset (Fin N)).card := by
      refine Finset.card_bij (fun p _ => p.1) ?_ ?_ ?_
      · intro _ _; exact Finset.mem_univ _
      · intro p₁ hp₁ p₂ hp₂ h
        simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
        exact Prod.ext h (by rw [← hp₁, ← hp₂, h])
      · intro i _
        exact ⟨(i, i), by simp [eqSet], rfl⟩
    simpa using hbij
  have hdisj1 : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [ltSet, gtSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj2 : Disjoint (ltSet ∪ gtSet) eqSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
      true_and] at h1 h2
    rcases h1 with hlt | hgt
    · exact ne_of_lt hlt h2
    · exact ne_of_gt hgt h2
  have hunion : (ltSet ∪ gtSet) ∪ eqSet = (Finset.univ : Finset (Fin N × Fin N)) := by
    ext p
    simp only [ltSet, gtSet, eqSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have htot : ltSet.card + gtSet.card + eqSet.card = N * N := by
    have h1 := congrArg Finset.card hunion
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1] at h1
    simpa [Fintype.card_prod] using h1
  have htot' : 2 * (pairIndexSet N).card + N = N * N := by
    change 2 * ltSet.card + N = N * N
    omega
  cases N with
  | zero => simp [pairIndexSet]
  | succ k =>
    have hmul : (k + 1) * (k + 1) = (k + 1) * k + (k + 1) := by ring
    have hsub : k + 1 - 1 = k := by omega
    rw [hsub]
    omega

/-- Real-valued version of `two_mul_card_pairIndexSet`:
`((pairIndexSet N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2` for `N ≥ 1`. -/
theorem card_pairIndexSet_real {N : ℕ} (hN : 1 ≤ N) :
    ((pairIndexSet N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 := by
  have hnat := two_mul_card_pairIndexSet N
  have hcast : (2 : ℝ) * ((pairIndexSet N).card : ℝ) = (N : ℝ) * ((N - 1 : ℕ) : ℝ) := by
    exact_mod_cast hnat
  rw [Nat.cast_sub hN, Nat.cast_one] at hcast
  linarith

/-- Symmetric double sum over all pairs equals twice the strictly ordered pair sum plus the
diagonal sum. -/
theorem sum_univ_prod_eq_two_mul_pairs_add_diag {α : Type*} [AddCommMonoid α]
    {N : ℕ} (f : Fin N → Fin N → α) (hsym : ∀ i j, f i j = f j i) :
    (∑ i : Fin N, ∑ j : Fin N, f i j) =
      (∑ p ∈ pairIndexSet N, f p.1 p.2) + (∑ p ∈ pairIndexSet N, f p.1 p.2) +
        ∑ i : Fin N, f i i := by
  let ltSet := pairIndexSet N
  let gtSet := Finset.univ.filter fun p : Fin N × Fin N => p.2 < p.1
  let eqSet := Finset.univ.filter fun p : Fin N × Fin N => p.1 = p.2
  have hdisj1 : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [ltSet, gtSet, pairIndexSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdisj2 : Disjoint (ltSet ∪ gtSet) eqSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [ltSet, gtSet, eqSet, pairIndexSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and] at h1 h2
    rcases h1 with hlt | hgt
    · exact ne_of_lt hlt h2
    · exact ne_of_gt hgt h2
  have hunion : (ltSet ∪ gtSet) ∪ eqSet = (Finset.univ : Finset (Fin N × Fin N)) := by
    ext p
    simp only [ltSet, gtSet, eqSet, pairIndexSet, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hgt_eq : ∑ p ∈ gtSet, f p.1 p.2 = ∑ p ∈ ltSet, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [gtSet, ltSet, pairIndexSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p₁ _ p₂ _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro q hq
      exact ⟨(q.2, q.1), by
        simp only [gtSet, ltSet, pairIndexSet, Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
        exact hq, rfl⟩
    · intro p _; exact hsym p.1 p.2
  have heq_eq : ∑ p ∈ eqSet, f p.1 p.2 = ∑ i : Fin N, f i i := by
    refine Finset.sum_bij (fun p _ => p.1) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro p₁ hp₁ p₂ hp₂ h
      simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp₁ hp₂
      exact Prod.ext h (by rw [← hp₁, ← hp₂, h])
    · intro i _
      exact ⟨(i, i), by simp [eqSet], rfl⟩
    · intro p hp
      simp only [eqSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      rw [hp]
  rw [← Fintype.sum_prod_type', ← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1,
    hgt_eq, heq_eq]

/-- For any vector-valued function `g : Fin N → E` in a real-additive-module,
`∑_{i < j} (g i + g j) = (N - 1) • ∑ i, g i` (for `N ≥ 1`). -/
theorem sum_pairs_add_eq {E : Type*} [AddCommGroup E] [Module ℝ E]
    {N : ℕ} (hN : 1 ≤ N) (g : Fin N → E) :
    ∑ p ∈ pairIndexSet N, (g p.1 + g p.2) = ((N : ℝ) - 1) • ∑ i : Fin N, g i := by
  have h := sum_univ_prod_eq_two_mul_pairs_add_diag (fun i j => g i + g j) (fun i j => add_comm _ _)
  have hlhs : (∑ i : Fin N, ∑ j : Fin N, (g i + g j)) = (2 * (N : ℝ)) • ∑ i : Fin N, g i := by
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    have h1 : (∑ i : Fin N, N • g i) = N • ∑ i : Fin N, g i := (Finset.smul_sum).symm
    rw [h1, ← two_nsmul, smul_smul]
    rw [show (2 * N : ℕ) • (∑ i : Fin N, g i) = ((2 * N : ℕ) : ℝ) • ∑ i : Fin N, g i from
      (Nat.cast_smul_eq_nsmul ℝ _ _).symm]
    push_cast; rfl
  have hdiag : (∑ i : Fin N, (g i + g i)) = (2 : ℝ) • ∑ i : Fin N, g i := by
    rw [Finset.sum_add_distrib, ← two_smul ℝ]
  have h2 : (2 : ℝ) • ∑ p ∈ pairIndexSet N, (g p.1 + g p.2) =
      (2 * ((N : ℝ) - 1)) • ∑ i : Fin N, g i := by
    have hlin : (2 : ℝ) • ∑ p ∈ pairIndexSet N, (g p.1 + g p.2) + (2 : ℝ) • ∑ i : Fin N, g i =
        (2 * (N : ℝ)) • ∑ i : Fin N, g i := by
      rw [two_smul, ← hdiag, ← h, hlhs]
    have hsub : (2 : ℝ) • ∑ p ∈ pairIndexSet N, (g p.1 + g p.2) =
        (2 * (N : ℝ)) • ∑ i : Fin N, g i - (2 : ℝ) • ∑ i : Fin N, g i :=
      eq_sub_of_add_eq hlin
    rw [hsub, ← sub_smul]
    congr 1; ring
  have hinv := congrArg ((2⁻¹ : ℝ) • ·) h2
  simp only [smul_smul] at hinv
  have h1 : (2⁻¹ : ℝ) * 2 = 1 := by norm_num
  have h2' : (2⁻¹ : ℝ) * (2 * ((N : ℝ) - 1)) = (N : ℝ) - 1 := by ring
  rw [h1, one_smul, h2'] at hinv
  have _ := hN
  exact hinv

/-- Pairwise parameterized parallelogram identity in any complex inner product space:
for any `p q : ℝ`, `s ∈ {-1, 1}` (i.e. `s ^ 2 = 1`), and vectors `u v : H`,
`‖(p : ℂ) • u + ((s * q : ℝ) : ℂ) • v‖² + ‖(q : ℂ) • u - ((s * p : ℝ) : ℂ) • v‖² = (p² + q²)(‖u‖² + ‖v‖²)`. -/
theorem pair_param_parallelogram_two {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (p q s : ℝ) (hs : s ^ 2 = 1) (u v : H) :
    ‖(p : ℂ) • u + ((s * q : ℝ) : ℂ) • v‖ ^ 2 +
      ‖(q : ℂ) • u - ((s * p : ℝ) : ℂ) • v‖ ^ 2 =
      (p ^ 2 + q ^ 2) * (‖u‖ ^ 2 + ‖v‖ ^ 2) := by
  have hadd :
      ‖(p : ℂ) • u + ((s * q : ℝ) : ℂ) • v‖ ^ 2 =
        p ^ 2 * ‖u‖ ^ 2 + 2 * (p * (s * q)) * (⟪u, v⟫_ℂ).re + (s * q) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_add_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left,
      inner_smul_right]
    simp only [Complex.conj_ofReal, RCLike.re_to_complex]
    have hre : ((p : ℂ) * ((s * q : ℝ) : ℂ) * ⟪u, v⟫_ℂ).re =
        (p * (s * q)) * (⟪u, v⟫_ℂ).re := by
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [← mul_assoc, hre]
    ring
  have hsub :
      ‖(q : ℂ) • u - ((s * p : ℝ) : ℂ) • v‖ ^ 2 =
        q ^ 2 * ‖u‖ ^ 2 - 2 * (q * (s * p)) * (⟪u, v⟫_ℂ).re + (s * p) ^ 2 * ‖v‖ ^ 2 := by
    rw [norm_sub_sq (𝕜 := ℂ), norm_smul, norm_smul, Complex.norm_real, Complex.norm_real,
      Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, inner_smul_left,
      inner_smul_right]
    simp only [Complex.conj_ofReal, RCLike.re_to_complex]
    have hre : ((q : ℂ) * ((s * p : ℝ) : ℂ) * ⟪u, v⟫_ℂ).re =
        (q * (s * p)) * (⟪u, v⟫_ℂ).re := by
      rw [← Complex.ofReal_mul, Complex.re_ofReal_mul]
    rw [← mul_assoc, hre]
    ring
  have hsq1 : (s * q) ^ 2 = q ^ 2 := by rw [mul_pow, hs, one_mul]
  have hsq2 : (s * p) ^ 2 = p ^ 2 := by rw [mul_pow, hs, one_mul]
  rw [hadd, hsub, hsq1, hsq2]
  ring

/-- Multi-vector parameterized parallelogram law (Eq. (10) of arXiv:2211.03301v2, generalized to
arbitrary real scalars `p, q` and sign `s` with `s² = 1`):
`∑_{i < j} (‖p a_i + s q a_j‖² + ‖q a_i - s p a_j‖²) = (p² + q²)(N - 1) ∑_i ‖a_i‖²`. -/
theorem param_parallelogram_pairs {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (hN : 1 ≤ N) (p q s : ℝ) (hs : s ^ 2 = 1) (a : Fin N → H) :
    (∑ k ∈ pairIndexSet N, ‖(p : ℂ) • a k.1 + ((s * q : ℝ) : ℂ) • a k.2‖ ^ 2) +
      (∑ k ∈ pairIndexSet N, ‖(q : ℂ) • a k.1 - ((s * p : ℝ) : ℂ) • a k.2‖ ^ 2) =
      (p ^ 2 + q ^ 2) * ((N : ℝ) - 1) * ∑ i : Fin N, ‖a i‖ ^ 2 := by
  rw [← Finset.sum_add_distrib]
  have hterm : ∀ k ∈ pairIndexSet N,
      ‖(p : ℂ) • a k.1 + ((s * q : ℝ) : ℂ) • a k.2‖ ^ 2 +
        ‖(q : ℂ) • a k.1 - ((s * p : ℝ) : ℂ) • a k.2‖ ^ 2 =
      (p ^ 2 + q ^ 2) * (‖a k.1‖ ^ 2 + ‖a k.2‖ ^ 2) :=
    fun k _ => pair_param_parallelogram_two p q s hs (a k.1) (a k.2)
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum := sum_pairs_add_eq hN (fun i => ‖a i‖ ^ 2)
  rw [smul_eq_mul] at hsum
  rw [hsum]
  ring

/-- Exact Eq. (16) of arXiv:2211.03301v2:
`∑_{i < j} ‖a_i + a_j‖² = ‖∑_i a_i‖² + (N - 2) ∑_i ‖a_i‖²`. -/
theorem eq16_sum_add_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (a : Fin N → H) :
    (∑ k ∈ pairIndexSet N, ‖a k.1 + a k.2‖ ^ 2) =
      ‖∑ i : Fin N, a i‖ ^ 2 + ((N : ℝ) - 2) * ∑ i : Fin N, ‖a i‖ ^ 2 := by
  have hdouble :
      (∑ i : Fin N, ∑ j : Fin N, ‖a i + a j‖ ^ 2) =
        2 * (N : ℝ) * (∑ i : Fin N, ‖a i‖ ^ 2) + 2 * ‖∑ i : Fin N, a i‖ ^ 2 := by
    have hexp : ∀ i j : Fin N, ‖a i + a j‖ ^ 2 = ‖a i‖ ^ 2 + 2 * (⟪a i, a j⟫_ℂ).re + ‖a j‖ ^ 2 := by
      intro i j
      rw [norm_add_sq (𝕜 := ℂ)]
      simp only [RCLike.re_to_complex]
    simp_rw [hexp, Finset.sum_add_distrib]
    have h1 : (∑ i : Fin N, ∑ _j : Fin N, ‖a i‖ ^ 2) = (N : ℝ) * ∑ i : Fin N, ‖a i‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have h2 : (∑ _i : Fin N, ∑ j : Fin N, ‖a j‖ ^ 2) = (N : ℝ) * ∑ j : Fin N, ‖a j‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    have h3 : (∑ i : Fin N, ∑ j : Fin N, 2 * (⟪a i, a j⟫_ℂ).re) = 2 * ‖∑ i : Fin N, a i‖ ^ 2 := by
      have hnorm : (‖∑ i : Fin N, a i‖ ^ 2 : ℝ) = (⟪∑ i : Fin N, a i, ∑ j : Fin N, a j⟫_ℂ).re :=
        (inner_self_eq_norm_sq (𝕜 := ℂ) (∑ i : Fin N, a i)).symm
      rw [hnorm, sum_inner]
      simp_rw [inner_sum, Complex.re_sum, ← Finset.mul_sum]
    rw [h1, h2, h3]
    ring
  have hsym := sum_univ_prod_eq_two_mul_pairs_add_diag (fun i j => ‖a i + a j‖ ^ 2)
    (fun i j => by rw [add_comm])
  have hdiag : (∑ i : Fin N, ‖a i + a i‖ ^ 2) = 4 * ∑ i : Fin N, ‖a i‖ ^ 2 := by
    have hpt : ∀ i : Fin N, ‖a i + a i‖ ^ 2 = 4 * ‖a i‖ ^ 2 := by
      intro i
      rw [← two_smul ℂ (a i), norm_smul, mul_pow]
      have h2 : (‖(2 : ℂ)‖ : ℝ) = 2 := by norm_num
      rw [h2]; ring
    simp_rw [hpt, ← Finset.mul_sum]
  rw [hdiag] at hsym
  linarith

/-- Exact Eq. (17) of arXiv:2211.03301v2:
`∑_{i < j} ‖a_i - a_j‖² = N ∑_i ‖a_i‖² - ‖∑_i a_i‖²`. -/
theorem eq17_sum_sub_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (hN : 1 ≤ N) (a : Fin N → H) :
    (∑ k ∈ pairIndexSet N, ‖a k.1 - a k.2‖ ^ 2) =
      (N : ℝ) * (∑ i : Fin N, ‖a i‖ ^ 2) - ‖∑ i : Fin N, a i‖ ^ 2 := by
  have hpar := param_parallelogram_pairs hN 1 1 1 (by norm_num) a
  simp only [Complex.ofReal_one, one_smul, mul_one] at hpar
  have h16 := eq16_sum_add_sq a
  linarith

/-- Exact Eq. (18) of arXiv:2211.03301v2: for arbitrary real `α, β`,
`(α N + (N - 2) β) ∑_i ‖a_i‖² = β ∑_{i < j} ‖a_i + a_j‖² + α ∑_{i < j} ‖a_i - a_j‖² + (α - β) ‖∑_i a_i‖²`. -/
theorem eq18_ab_parallelogram {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (hN : 1 ≤ N) (α β : ℝ) (a : Fin N → H) :
    (α * (N : ℝ) + ((N : ℝ) - 2) * β) * (∑ i : Fin N, ‖a i‖ ^ 2) =
      β * (∑ k ∈ pairIndexSet N, ‖a k.1 + a k.2‖ ^ 2) +
        α * (∑ k ∈ pairIndexSet N, ‖a k.1 - a k.2‖ ^ 2) +
        (α - β) * ‖∑ i : Fin N, a i‖ ^ 2 := by
  rw [eq16_sum_add_sq a, eq17_sum_sub_sq hN a]
  ring

/-- Cauchy–Schwarz over strictly ordered pairs `{(i, j) | i < j}` (Eq. (11) of arXiv:2211.03301v2):
for `N ≥ 2` and any real-valued `c : Fin N × Fin N → ℝ`,
`2 / (N * (N - 1)) * (∑_{i < j} c(i, j))² ≤ ∑_{i < j} c(i, j)²`. -/
theorem eq11_cauchy_schwarz_pairs {N : ℕ} (hN : 2 ≤ N) (c : Fin N × Fin N → ℝ) :
    (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, c k) ^ 2 ≤
      ∑ k ∈ pairIndexSet N, (c k) ^ 2 := by
  have hcs0 := Finset.sum_mul_sq_le_sq_mul_sq (pairIndexSet N) (fun _ => (1 : ℝ)) c
  have hcs : (∑ k ∈ pairIndexSet N, c k) ^ 2 ≤
      ((pairIndexSet N).card : ℝ) * ∑ k ∈ pairIndexSet N, (c k) ^ 2 := by
    simpa [Finset.sum_const, nsmul_eq_mul] using hcs0
  have hcard : ((pairIndexSet N).card : ℝ) = (N : ℝ) * ((N : ℝ) - 1) / 2 :=
    card_pairIndexSet_real (by omega)
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_ne : (N : ℝ) ≠ 0 := by linarith
  have hN1_ne : (N : ℝ) - 1 ≠ 0 := by linarith
  have hpos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by nlinarith
  rw [hcard] at hcs
  have hmul := mul_le_mul_of_nonneg_left hcs (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hpos.le)
  have hrhs : (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (((N : ℝ) * ((N : ℝ) - 1) / 2) *
      ∑ k ∈ pairIndexSet N, (c k) ^ 2) = ∑ k ∈ pairIndexSet N, (c k) ^ 2 := by
    field_simp [hN_ne, hN1_ne]
  linarith

/-- Triangle bound on pairwise sums (used for bound `Z` in Theorem 2, Eq. (25)):
`‖∑_i a_i‖² ≤ (1 / (N - 1)²) * (∑_{i < j} ‖a_i + a_j‖)²` for `N ≥ 2`. -/
theorem norm_sum_sq_le_pairs_add_sq {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {N : ℕ} (hN : 2 ≤ N) (a : Fin N → H) :
    ‖∑ i : Fin N, a i‖ ^ 2 ≤
      (1 / ((N : ℝ) - 1) ^ 2) * (∑ k ∈ pairIndexSet N, ‖a k.1 + a k.2‖) ^ 2 := by
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hsum := sum_pairs_add_eq (by omega : 1 ≤ N) a
  have hnorm : ((N : ℝ) - 1) * ‖∑ i : Fin N, a i‖ ≤ ∑ k ∈ pairIndexSet N, ‖a k.1 + a k.2‖ := by
    calc ((N : ℝ) - 1) * ‖∑ i : Fin N, a i‖
        = ‖((N : ℝ) - 1) • ∑ i : Fin N, a i‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hN1]
      _ = ‖∑ k ∈ pairIndexSet N, (a k.1 + a k.2)‖ := by rw [← hsum]
      _ ≤ ∑ k ∈ pairIndexSet N, ‖a k.1 + a k.2‖ := norm_sum_le _ _
  have hsq : (((N : ℝ) - 1) * ‖∑ i : Fin N, a i‖) ^ 2 ≤
      (∑ k ∈ pairIndexSet N, ‖a k.1 + a k.2‖) ^ 2 :=
    pow_le_pow_left₀ (mul_nonneg hN1.le (norm_nonneg _)) hnorm 2
  rw [mul_pow] at hsq
  have hpos2 : (0 : ℝ) < ((N : ℝ) - 1) ^ 2 := sq_pos_of_pos hN1
  rw [one_div, ← div_eq_inv_mul, le_div_iff₀ hpos2]
  linarith

end PairNormIdentities

/-! ### Mixed-state quantum variance and vectorization (Eq. (7)) -/

section MixedStateVariance

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Mixed-state expectation value `⟨M⟩_ρ = Re Tr(ρ M)`. -/
def mixExpectVal (ρ : MState d) (M : Matrix d d ℂ) : ℝ :=
  ((M * ρ.m).trace).re

/-- Centered observable `δM = M - ⟨M⟩_ρ I`. -/
def mixCenteredOp (ρ : MState d) (M : Matrix d d ℂ) : Matrix d d ℂ :=
  M - (mixExpectVal ρ M : ℂ) • (1 : Matrix d d ℂ)

/-- Mixed-state variance `Δ²_ρ(M) = Re Tr(ρ M²) - (Re Tr(ρ M))²`. -/
def mixVar (ρ : MState d) (M : Matrix d d ℂ) : ℝ :=
  ((M * M * ρ.m).trace).re - (mixExpectVal ρ M) ^ 2

/-- Mixed-state standard deviation `Δ_ρ(M) = √(Δ²_ρ(M))`. -/
def mixStdDev (ρ : MState d) (M : Matrix d d ℂ) : ℝ :=
  Real.sqrt (mixVar ρ M)

/-- Vectorization `(I ⊗ δM)|√ρ⟩ = vec(δM √ρ) ∈ EuclideanSpace ℂ (d × d)` (Eq. (7)). -/
def fluctVec (ρ : MState d) (M : Matrix d d ℂ) : EuclideanSpace ℂ (d × d) :=
  WithLp.toLp 2 (fun p : d × d => (mixCenteredOp ρ M * ρ.M.sqrt.mat) p.1 p.2)

theorem mixExpectVal_add (ρ : MState d) (A B : Matrix d d ℂ) :
    mixExpectVal ρ (A + B) = mixExpectVal ρ A + mixExpectVal ρ B := by
  simp only [mixExpectVal, add_mul, Matrix.trace_add, Complex.add_re]

theorem mixExpectVal_sub (ρ : MState d) (A B : Matrix d d ℂ) :
    mixExpectVal ρ (A - B) = mixExpectVal ρ A - mixExpectVal ρ B := by
  simp only [mixExpectVal, sub_mul, Matrix.trace_sub, Complex.sub_re]

theorem mixExpectVal_smul_real (ρ : MState d) (c : ℝ) (A : Matrix d d ℂ) :
    mixExpectVal ρ ((c : ℂ) • A) = c * mixExpectVal ρ A := by
  simp only [mixExpectVal, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul, Complex.re_ofReal_mul]

theorem mixCenteredOp_add (ρ : MState d) (A B : Matrix d d ℂ) :
    mixCenteredOp ρ (A + B) = mixCenteredOp ρ A + mixCenteredOp ρ B := by
  simp only [mixCenteredOp, mixExpectVal_add, Complex.ofReal_add, add_smul]
  abel

theorem mixCenteredOp_sub (ρ : MState d) (A B : Matrix d d ℂ) :
    mixCenteredOp ρ (A - B) = mixCenteredOp ρ A - mixCenteredOp ρ B := by
  simp only [mixCenteredOp, mixExpectVal_sub, Complex.ofReal_sub, sub_smul]
  abel

theorem mixCenteredOp_smul_real (ρ : MState d) (c : ℝ) (A : Matrix d d ℂ) :
    mixCenteredOp ρ ((c : ℂ) • A) = (c : ℂ) • mixCenteredOp ρ A := by
  simp only [mixCenteredOp, mixExpectVal_smul_real, Complex.ofReal_mul, smul_sub, smul_smul]

theorem mixCenteredOp_sum {ι : Type*} (s : Finset ι) (ρ : MState d) (A : ι → Matrix d d ℂ) :
    mixCenteredOp ρ (∑ i ∈ s, A i) = ∑ i ∈ s, mixCenteredOp ρ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [mixCenteredOp, mixExpectVal]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, mixCenteredOp_add, ih]

theorem fluctVec_add (ρ : MState d) (A B : Matrix d d ℂ) :
    fluctVec ρ (A + B) = fluctVec ρ A + fluctVec ρ B := by
  ext p
  change (mixCenteredOp ρ (A + B) * ρ.M.sqrt.mat) p.1 p.2 =
    (mixCenteredOp ρ A * ρ.M.sqrt.mat) p.1 p.2 + (mixCenteredOp ρ B * ρ.M.sqrt.mat) p.1 p.2
  rw [mixCenteredOp_add, add_mul, Matrix.add_apply]

theorem fluctVec_sub (ρ : MState d) (A B : Matrix d d ℂ) :
    fluctVec ρ (A - B) = fluctVec ρ A - fluctVec ρ B := by
  ext p
  change (mixCenteredOp ρ (A - B) * ρ.M.sqrt.mat) p.1 p.2 =
    (mixCenteredOp ρ A * ρ.M.sqrt.mat) p.1 p.2 - (mixCenteredOp ρ B * ρ.M.sqrt.mat) p.1 p.2
  rw [mixCenteredOp_sub, sub_mul, Matrix.sub_apply]

theorem fluctVec_smul_real (ρ : MState d) (c : ℝ) (A : Matrix d d ℂ) :
    fluctVec ρ ((c : ℂ) • A) = (c : ℂ) • fluctVec ρ A := by
  ext p
  change (mixCenteredOp ρ ((c : ℂ) • A) * ρ.M.sqrt.mat) p.1 p.2 =
    (c : ℂ) * (mixCenteredOp ρ A * ρ.M.sqrt.mat) p.1 p.2
  rw [mixCenteredOp_smul_real, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul]

theorem fluctVec_sum {ι : Type*} (s : Finset ι) (ρ : MState d) (A : ι → Matrix d d ℂ) :
    fluctVec ρ (∑ i ∈ s, A i) = ∑ i ∈ s, fluctVec ρ (A i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext p
    change (mixCenteredOp ρ 0 * ρ.M.sqrt.mat) p.1 p.2 = 0
    simp [mixCenteredOp, mixExpectVal]
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, fluctVec_add, ih]

/-- Vectorization identity Eq. (7) of arXiv:2211.03301v2: for any Hermitian observable `M` and
any quantum state `ρ : MState d`, `‖fluctVec ρ M‖² = mixVar ρ M` and `‖fluctVec ρ M‖ = mixStdDev ρ M`. -/
theorem norm_fluctVec_sq_eq_mixVar (ρ : MState d) {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    ‖fluctVec ρ M‖ ^ 2 = mixVar ρ M := by
  set S : Matrix d d ℂ := ρ.M.sqrt.mat
  have hSH : Sᴴ = S := ρ.M.sqrt.2
  have hS2 : S * S = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
  set C : Matrix d d ℂ := mixCenteredOp ρ M
  have hCH : Cᴴ = C := by
    simp only [C, mixCenteredOp, Matrix.conjTranspose_sub, hM.eq, Matrix.conjTranspose_smul,
      Complex.star_def, Complex.conj_ofReal, Matrix.conjTranspose_one]
  have hnorm : ‖fluctVec ρ M‖ ^ 2 = ((C * C * ρ.m).trace).re := by
    have h1 : ‖fluctVec ρ M‖ ^ 2 = ∑ p : d × d, ‖(C * S) p.1 p.2‖ ^ 2 := by
      rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
      rfl
    have h2 : ∑ p : d × d, ‖(C * S) p.1 p.2‖ ^ 2 = (((C * S)ᴴ * (C * S)).trace).re := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h3 : ((C * S)ᴴ * (C * S)).trace = (C * C * ρ.m).trace := by
      rw [Matrix.conjTranspose_mul, hSH, hCH, ← hS2]
      calc (S * C * (C * S)).trace = ((S * (C * C)) * S).trace := by simp [Matrix.mul_assoc]
        _ = (S * (S * (C * C))).trace := Matrix.trace_mul_comm _ _
        _ = ((S * S) * (C * C)).trace := by simp [Matrix.mul_assoc]
        _ = (C * C * (S * S)).trace := Matrix.trace_mul_comm _ _
    rw [h1, h2, h3]
  rw [hnorm]
  set μ : ℝ := mixExpectVal ρ M
  have hC2 : C * C * ρ.m = M * M * ρ.m - (2 * μ : ℂ) • (M * ρ.m) + ((μ ^ 2 : ℝ) : ℂ) • ρ.m := by
    simp only [C, mixCenteredOp, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.one_mul, Matrix.mul_one, smul_smul]
    have hsq : ((μ : ℂ) * (μ : ℂ)) = ((μ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    have h2 : (2 * μ : ℂ) • (M * ρ.m) = (μ : ℂ) • (M * ρ.m) + (μ : ℂ) • (M * ρ.m) := by
      rw [← add_smul]; congr 1; ring
    rw [hsq, h2]
    abel
  rw [hC2, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_smul,
    smul_eq_mul, smul_eq_mul, ρ.tr', mul_one, Complex.add_re, Complex.sub_re,
    Complex.ofReal_re]
  have hre2 : ((2 * (μ : ℂ)) * (M * ρ.m).trace).re = 2 * μ * μ := by
    have hcast : (2 * (μ : ℂ)) = ((2 * μ : ℝ) : ℂ) := by push_cast; rfl
    rw [hcast, Complex.re_ofReal_mul]
    rfl
  rw [hre2]
  simp only [mixVar, μ]
  ring

theorem mixVar_nonneg (ρ : MState d) {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    0 ≤ mixVar ρ M := by
  rw [← norm_fluctVec_sq_eq_mixVar ρ hM]
  exact sq_nonneg _

theorem norm_fluctVec_eq_mixStdDev (ρ : MState d) {M : Matrix d d ℂ} (hM : M.IsHermitian) :
    ‖fluctVec ρ M‖ = mixStdDev ρ M := by
  rw [mixStdDev, ← norm_fluctVec_sq_eq_mixVar ρ hM, Real.sqrt_sq (norm_nonneg _)]

omit [Fintype d] [DecidableEq d] in
theorem isHermitian_real_lincomb {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (p q : ℝ) : ((p : ℂ) • A + (q : ℂ) • B).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [Matrix.conjTranspose_add, Matrix.conjTranspose_smul, hA.eq, hB.eq]

omit [Fintype d] [DecidableEq d] in
theorem isHermitian_real_lincomb_sub {A B : Matrix d d ℂ} (hA : A.IsHermitian) (hB : B.IsHermitian)
    (p q : ℝ) : ((p : ℂ) • A - (q : ℂ) • B).IsHermitian := by
  unfold Matrix.IsHermitian
  simp [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, hA.eq, hB.eq]

omit [Fintype d] [DecidableEq d] in
theorem isHermitian_finset_sum {ι : Type*} (s : Finset ι) (A : ι → Matrix d d ℂ)
    (hA : ∀ i ∈ s, (A i).IsHermitian) : (∑ i ∈ s, A i).IsHermitian := by
  unfold Matrix.IsHermitian
  rw [Matrix.conjTranspose_sum]
  exact Finset.sum_congr rfl fun i hi => (hA i hi).eq

end MixedStateVariance

/-! ### Theorem 1 (Eqs. (6), (9), (14)–(15)) -/

section Theorem1

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Auxiliary sign `(-1)^y` for `y : Fin 2` (`0 ↦ +1`, `1 ↦ -1`). -/
def bitSign (y : Fin 2) : ℝ :=
  if y = 0 then 1 else -1

theorem bitSign_sq (y : Fin 2) : (bitSign y) ^ 2 = 1 := by
  fin_cases y <;> norm_num [bitSign]

/-- Scalar pair `(α^{1-x}, α^x)` for `x : Fin 2` (`0 ↦ (α, 1)`, `1 ↦ (1, α)`). -/
def paramPair (α : ℝ) (x : Fin 2) : ℝ × ℝ :=
  if x = 0 then (α, 1) else (1, α)

theorem paramPair_sq_sum (α : ℝ) (x : Fin 2) :
    (paramPair α x).1 ^ 2 + (paramPair α x).2 ^ 2 = 1 + α ^ 2 := by
  fin_cases x
  · simp [paramPair]; ring
  · simp [paramPair]

/-- One of the four branches `(x, y) ∈ Fin 2 × Fin 2` of the lower bound `LB1` in Theorem 1
(Eq. (9) of arXiv:2211.03301v2). -/
def lb1Branch {N : ℕ} (ρ : MState d) (A : Fin N → Matrix d d ℂ) (α : ℝ) (x y : Fin 2) : ℝ :=
  let p := (paramPair α x).1
  let q := (paramPair α x).2
  let s := bitSign y
  (1 / ((1 + α ^ 2) * ((N : ℝ) - 1))) *
    ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
      (∑ k ∈ pairIndexSet N, mixStdDev ρ ((p : ℂ) • A k.1 + ((s * q : ℝ) : ℂ) • A k.2)) ^ 2 +
      ∑ k ∈ pairIndexSet N, mixVar ρ ((q : ℂ) • A k.1 - ((s * p : ℝ) : ℂ) • A k.2))

/-- The full lower bound `LB1 = max_{x, y ∈ {0, 1}} lb1Branch ρ A α x y` of Theorem 1 (Eq. (9)). -/
def lb1 {N : ℕ} (ρ : MState d) (A : Fin N → Matrix d d ℂ) (α : ℝ) : ℝ :=
  max (max (lb1Branch ρ A α 0 0) (lb1Branch ρ A α 0 1))
      (max (lb1Branch ρ A α 1 0) (lb1Branch ρ A α 1 1))

/-- Each branch `(x, y)` of Theorem 1 (Eq. (13)) is a valid lower bound on `∑_i Δ²_ρ(A_i)`. -/
theorem theorem1_branch_le {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) (α : ℝ) (x y : Fin 2) :
    lb1Branch ρ A α x y ≤ ∑ i : Fin N, mixVar ρ (A i) := by
  set p := (paramPair α x).1
  set q := (paramPair α x).2
  set s := bitSign y
  have hpq : p ^ 2 + q ^ 2 = 1 + α ^ 2 := paramPair_sq_sum α x
  have hden_pos : (0 : ℝ) < (1 + α ^ 2) * ((N : ℝ) - 1) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [sq_nonneg α]
  have hpar := param_parallelogram_pairs (by omega : 1 ≤ N) p q s (bitSign_sq y) (fun i => fluctVec ρ (A i))
  rw [hpq] at hpar
  have hcs := eq11_cauchy_schwarz_pairs hN
    (fun k => ‖(p : ℂ) • fluctVec ρ (A k.1) + ((s * q : ℝ) : ℂ) • fluctVec ρ (A k.2)‖)
  have hrew1 : ∀ k ∈ pairIndexSet N,
      ‖(p : ℂ) • fluctVec ρ (A k.1) + ((s * q : ℝ) : ℂ) • fluctVec ρ (A k.2)‖ =
        mixStdDev ρ ((p : ℂ) • A k.1 + ((s * q : ℝ) : ℂ) • A k.2) := by
    intro k _
    rw [← fluctVec_smul_real, ← fluctVec_smul_real, ← fluctVec_add]
    exact norm_fluctVec_eq_mixStdDev ρ (isHermitian_real_lincomb (hA k.1) (hA k.2) p (s * q))
  have hrew2 : ∀ k ∈ pairIndexSet N,
      ‖(q : ℂ) • fluctVec ρ (A k.1) - ((s * p : ℝ) : ℂ) • fluctVec ρ (A k.2)‖ ^ 2 =
        mixVar ρ ((q : ℂ) • A k.1 - ((s * p : ℝ) : ℂ) • A k.2) := by
    intro k _
    rw [← fluctVec_smul_real, ← fluctVec_smul_real, ← fluctVec_sub]
    exact norm_fluctVec_sq_eq_mixVar ρ (isHermitian_real_lincomb_sub (hA k.1) (hA k.2) q (s * p))
  have hrew3 : ∑ i : Fin N, ‖fluctVec ρ (A i)‖ ^ 2 = ∑ i : Fin N, mixVar ρ (A i) :=
    Finset.sum_congr rfl fun i _ => norm_fluctVec_sq_eq_mixVar ρ (hA i)
  have hsum_ge :
      (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
        (∑ k ∈ pairIndexSet N, mixStdDev ρ ((p : ℂ) • A k.1 + ((s * q : ℝ) : ℂ) • A k.2)) ^ 2 +
        ∑ k ∈ pairIndexSet N, mixVar ρ ((q : ℂ) • A k.1 - ((s * p : ℝ) : ℂ) • A k.2) ≤
      (1 + α ^ 2) * ((N : ℝ) - 1) * ∑ i : Fin N, mixVar ρ (A i) := by
    rw [← hrew3, ← hpar]
    rw [Finset.sum_congr rfl hrew1] at hcs
    rw [Finset.sum_congr rfl hrew2]
    linarith
  unfold lb1Branch
  change (1 / ((1 + α ^ 2) * ((N : ℝ) - 1))) *
      ((2 / ((N : ℝ) * ((N : ℝ) - 1))) *
        (∑ k ∈ pairIndexSet N, mixStdDev ρ ((p : ℂ) • A k.1 + ((s * q : ℝ) : ℂ) • A k.2)) ^ 2 +
        ∑ k ∈ pairIndexSet N, mixVar ρ ((q : ℂ) • A k.1 - ((s * p : ℝ) : ℂ) • A k.2)) ≤
    ∑ i : Fin N, mixVar ρ (A i)
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hden_pos]
  linarith

/-- Theorem 1 (Eq. (9) of arXiv:2211.03301v2): for any `N ≥ 2` Hermitian observables `A_1, …, A_N`,
any quantum state `ρ : MState d`, and any real parameter `α`, `∑_i Δ²_ρ(A_i) ≥ LB1(ρ, A, α)`. -/
theorem theorem1_param_sum_ur {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) (α : ℝ) :
    lb1 ρ A α ≤ ∑ i : Fin N, mixVar ρ (A i) := by
  unfold lb1
  exact max_le
    (max_le (theorem1_branch_le hN ρ A hA α 0 0) (theorem1_branch_le hN ρ A hA α 0 1))
    (max_le (theorem1_branch_le hN ρ A hA α 1 0) (theorem1_branch_le hN ρ A hA α 1 1))

/-- Permutation strengthening of Theorem 1 (Eq. (15) of arXiv:2211.03301v2): for every permutation
`π : Equiv.Perm (Fin N)`, `LB1(ρ, A ∘ π, α) ≤ ∑_i Δ²_ρ(A_i)`. -/
theorem theorem1_perm_sum_ur {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) (α : ℝ) (π : Equiv.Perm (Fin N)) :
    lb1 ρ (fun i => A (π i)) α ≤ ∑ i : Fin N, mixVar ρ (A i) := by
  have h := theorem1_param_sum_ur hN ρ (fun i => A (π i)) (fun i => hA (π i)) α
  have hperm : ∑ i : Fin N, mixVar ρ (A (π i)) = ∑ i : Fin N, mixVar ρ (A i) :=
    Fintype.sum_equiv π _ _ (fun _ => rfl)
  linarith

/-- Specialization `α = 1` recovers Zhang et al.'s sum uncertainty relation Eq. (6) of
arXiv:2211.03301v2. -/
theorem theorem1_eq6_zhang_special {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) :
    max
      ((1 / (2 * ((N : ℝ) - 1))) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 + A k.2)) ^ 2 +
          ∑ k ∈ pairIndexSet N, mixVar ρ (A k.1 - A k.2)))
      ((1 / (2 * ((N : ℝ) - 1))) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 - A k.2)) ^ 2 +
          ∑ k ∈ pairIndexSet N, mixVar ρ (A k.1 + A k.2))) ≤
      ∑ i : Fin N, mixVar ρ (A i) := by
  have h00 := theorem1_branch_le hN ρ A hA 1 0 0
  have h01 := theorem1_branch_le hN ρ A hA 1 0 1
  have hr00 : lb1Branch ρ A 1 0 0 =
      (1 / (2 * ((N : ℝ) - 1))) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 + A k.2)) ^ 2 +
          ∑ k ∈ pairIndexSet N, mixVar ρ (A k.1 - A k.2)) := by
    unfold lb1Branch
    simp only [paramPair, bitSign, ↓reduceIte, one_mul, Complex.ofReal_one, one_smul]
    norm_num
  have hr01 : lb1Branch ρ A 1 0 1 =
      (1 / (2 * ((N : ℝ) - 1))) *
        ((2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 - A k.2)) ^ 2 +
          ∑ k ∈ pairIndexSet N, mixVar ρ (A k.1 + A k.2)) := by
    unfold lb1Branch
    simp only [paramPair, bitSign, ↓reduceIte, Fin.one_eq_zero_iff, Nat.succ_ne_self,
      neg_mul, one_mul, Complex.ofReal_one, Complex.ofReal_neg, one_smul, neg_smul, sub_neg_eq_add]
    have hsub : ∀ k : Fin N × Fin N, A k.1 + -A k.2 = A k.1 - A k.2 := fun k => sub_eq_add_neg _ _
    simp_rw [hsub]
    norm_num
  rw [hr00] at h00
  rw [hr01] at h01
  exact max_le h00 h01

/-- Non-vanishing criterion of Theorem 1 (Abstract & Sec. II, p. 5 of arXiv:2211.03301v2):
`lb1 ρ A α = 0` if and only if every observable `A_i` has zero variance on `ρ` (for a pure state
`ρ = |ψ⟩⟨ψ|`, equivalently `|ψ⟩` is a common eigenstate of all `A_i`). -/
theorem theorem1_lb1_eq_zero_iff {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) (α : ℝ) :
    lb1 ρ A α = 0 ↔ ∀ i : Fin N, mixVar ρ (A i) = 0 := by
  have hden_pos : (0 : ℝ) < (1 + α ^ 2) * ((N : ℝ) - 1) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith [sq_nonneg α]
  have hN_pos : (0 : ℝ) < (N : ℝ) * ((N : ℝ) - 1) := by
    have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    nlinarith
  have hbranch_nn : ∀ x y : Fin 2, 0 ≤ lb1Branch ρ A α x y := by
    intro x y
    unfold lb1Branch
    refine mul_nonneg (div_nonneg (by norm_num) hden_pos.le) (add_nonneg ?_ ?_)
    · exact mul_nonneg (div_nonneg (by norm_num) hN_pos.le) (sq_nonneg _)
    · exact Finset.sum_nonneg fun k _ => mixVar_nonneg ρ (isHermitian_real_lincomb_sub (hA k.1) (hA k.2) _ _)
  have hlb1_nn : 0 ≤ lb1 ρ A α :=
    (hbranch_nn 0 0).trans (le_trans (le_max_left _ _) (le_max_left _ _))
  constructor
  · intro h0
    have h00_le : lb1Branch ρ A α 0 0 ≤ 0 := by
      have : lb1Branch ρ A α 0 0 ≤ lb1 ρ A α := le_trans (le_max_left _ _) (le_max_left _ _)
      linarith
    have h00 : lb1Branch ρ A α 0 0 = 0 := le_antisymm h00_le (hbranch_nn 0 0)
    have hinner0 :
        (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ k ∈ pairIndexSet N, mixStdDev ρ ((α : ℂ) • A k.1 + (1 : ℂ) • A k.2)) ^ 2 +
          ∑ k ∈ pairIndexSet N, mixVar ρ ((1 : ℂ) • A k.1 - (α : ℂ) • A k.2) = 0 := by
      unfold lb1Branch at h00
      simp only [paramPair, bitSign, ↓reduceIte, one_mul, Complex.ofReal_one] at h00
      have hne : (1 / ((1 + α ^ 2) * ((N : ℝ) - 1))) ≠ 0 := ne_of_gt (div_pos (by norm_num) hden_pos)
      exact (mul_eq_zero.mp h00).resolve_left hne
    have ht1_nn : 0 ≤ (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
        (∑ k ∈ pairIndexSet N, mixStdDev ρ ((α : ℂ) • A k.1 + (1 : ℂ) • A k.2)) ^ 2 :=
      mul_nonneg (div_nonneg (by norm_num) hN_pos.le) (sq_nonneg _)
    have ht2_nn : 0 ≤ ∑ k ∈ pairIndexSet N, mixVar ρ ((1 : ℂ) • A k.1 - (α : ℂ) • A k.2) :=
      Finset.sum_nonneg fun k _ => mixVar_nonneg ρ (isHermitian_real_lincomb_sub (hA k.1) (hA k.2) 1 α)
    have ht1 : (∑ k ∈ pairIndexSet N, mixStdDev ρ ((α : ℂ) • A k.1 + (1 : ℂ) • A k.2)) ^ 2 = 0 := by
      have hmul0 : (2 / ((N : ℝ) * ((N : ℝ) - 1))) *
          (∑ k ∈ pairIndexSet N, mixStdDev ρ ((α : ℂ) • A k.1 + (1 : ℂ) • A k.2)) ^ 2 = 0 := by linarith
      exact (mul_eq_zero.mp hmul0).resolve_left (ne_of_gt (div_pos (by norm_num) hN_pos))
    have ht2 : ∑ k ∈ pairIndexSet N, mixVar ρ ((1 : ℂ) • A k.1 - (α : ℂ) • A k.2) = 0 := by linarith
    have hsum_std0 : ∑ k ∈ pairIndexSet N, mixStdDev ρ ((α : ℂ) • A k.1 + (1 : ℂ) • A k.2) = 0 :=
      sq_eq_zero_iff.mp ht1
    have hstd_each : ∀ k ∈ pairIndexSet N,
        mixStdDev ρ ((α : ℂ) • A k.1 + (1 : ℂ) • A k.2) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (fun k _ => Real.sqrt_nonneg _)).mp hsum_std0
    have hvar_add_sum : ∑ k ∈ pairIndexSet N, mixVar ρ ((α : ℂ) • A k.1 + (1 : ℂ) • A k.2) = 0 := by
      refine Finset.sum_eq_zero fun k hk => ?_
      have hs0 := hstd_each k hk
      have hnn := mixVar_nonneg ρ (isHermitian_real_lincomb (hA k.1) (hA k.2) α 1)
      have hsq : (mixStdDev ρ ((α : ℂ) • A k.1 + (1 : ℂ) • A k.2)) ^ 2 =
          mixVar ρ ((α : ℂ) • A k.1 + (1 : ℂ) • A k.2) := Real.sq_sqrt hnn
      rw [hs0] at hsq; linarith
    have hpar := param_parallelogram_pairs (by omega : 1 ≤ N) α 1 1 (by norm_num) (fun i => fluctVec ρ (A i))
    have hlhs0 :
        (∑ k ∈ pairIndexSet N, ‖(α : ℂ) • fluctVec ρ (A k.1) + ((1 * 1 : ℝ) : ℂ) • fluctVec ρ (A k.2)‖ ^ 2) +
          (∑ k ∈ pairIndexSet N, ‖((1 : ℝ) : ℂ) • fluctVec ρ (A k.1) - ((1 * α : ℝ) : ℂ) • fluctVec ρ (A k.2)‖ ^ 2) = 0 := by
      have ha : ∀ k ∈ pairIndexSet N,
          ‖(α : ℂ) • fluctVec ρ (A k.1) + ((1 * 1 : ℝ) : ℂ) • fluctVec ρ (A k.2)‖ ^ 2 =
            mixVar ρ ((α : ℂ) • A k.1 + (1 : ℂ) • A k.2) := by
        intro k _
        simp only [one_mul]
        rw [← fluctVec_smul_real, ← fluctVec_smul_real, ← fluctVec_add]
        simp only [Complex.ofReal_one]
        exact norm_fluctVec_sq_eq_mixVar ρ (isHermitian_real_lincomb (hA k.1) (hA k.2) α 1)
      have hb : ∀ k ∈ pairIndexSet N,
          ‖((1 : ℝ) : ℂ) • fluctVec ρ (A k.1) - ((1 * α : ℝ) : ℂ) • fluctVec ρ (A k.2)‖ ^ 2 =
            mixVar ρ ((1 : ℂ) • A k.1 - (α : ℂ) • A k.2) := by
        intro k _
        simp only [one_mul]
        rw [← fluctVec_smul_real, ← fluctVec_smul_real, ← fluctVec_sub]
        simp only [Complex.ofReal_one]
        exact norm_fluctVec_sq_eq_mixVar ρ (isHermitian_real_lincomb_sub (hA k.1) (hA k.2) 1 α)
      rw [Finset.sum_congr rfl ha, Finset.sum_congr rfl hb, hvar_add_sum, ht2, add_zero]
    rw [hlhs0] at hpar
    have hsum_var0 : ∑ i : Fin N, mixVar ρ (A i) = 0 := by
      have hrew : ∑ i : Fin N, ‖fluctVec ρ (A i)‖ ^ 2 = ∑ i : Fin N, mixVar ρ (A i) :=
        Finset.sum_congr rfl fun i _ => norm_fluctVec_sq_eq_mixVar ρ (hA i)
      rw [hrew] at hpar
      have hpos : (α ^ 2 + 1 ^ 2) * ((N : ℝ) - 1) ≠ 0 := by linarith
      exact (mul_eq_zero.mp hpar.symm).resolve_left hpos
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => mixVar_nonneg ρ (hA j))).mp hsum_var0 i (Finset.mem_univ i)
  · intro hall
    have hle := theorem1_param_sum_ur hN ρ A hA α
    have hsum0 : ∑ i : Fin N, mixVar ρ (A i) = 0 := Finset.sum_eq_zero fun i _ => hall i
    linarith

end Theorem1

/-! ### Theorem 2 (Eqs. (5), (19)–(28)) -/

section Theorem2

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Lower bound `X` in Theorem 2 (Eq. (20) of arXiv:2211.03301v2), for `α, β > 0`. -/
def lb2X {N : ℕ} (ρ : MState d) (A : Fin N → Matrix d d ℂ) (α β : ℝ) : ℝ :=
  (1 / (α * (N : ℝ) + ((N : ℝ) - 2) * β)) *
    ((2 * β / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 + A k.2)) ^ 2 +
      α * (∑ k ∈ pairIndexSet N, mixVar ρ (A k.1 - A k.2)) +
      (α - β) * mixVar ρ (∑ i : Fin N, A i))

/-- Lower bound `Y` in Theorem 2 (Eq. (21) of arXiv:2211.03301v2), for `α, β > 0`. -/
def lb2Y {N : ℕ} (ρ : MState d) (A : Fin N → Matrix d d ℂ) (α β : ℝ) : ℝ :=
  (1 / (α * (N : ℝ) + ((N : ℝ) - 2) * β)) *
    (β * (∑ k ∈ pairIndexSet N, mixVar ρ (A k.1 + A k.2)) +
      (2 * α / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 - A k.2)) ^ 2 +
      (α - β) * mixVar ρ (∑ i : Fin N, A i))

/-- Lower bound `Z` in Theorem 2 (Eq. (22) of arXiv:2211.03301v2), for `0 < α < β`. -/
def lb2Z {N : ℕ} (ρ : MState d) (A : Fin N → Matrix d d ℂ) (α β : ℝ) : ℝ :=
  (1 / (α * (N : ℝ) + ((N : ℝ) - 2) * β)) *
    (β * (∑ k ∈ pairIndexSet N, mixVar ρ (A k.1 + A k.2)) +
      α * (∑ k ∈ pairIndexSet N, mixVar ρ (A k.1 - A k.2)) +
      ((α - β) / ((N : ℝ) - 1) ^ 2) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 + A k.2)) ^ 2)

/-- Theorem 2, bound `X` (Eq. (20) / Eq. (23) of arXiv:2211.03301v2): for `N ≥ 2` and `α, β > 0`,
`lb2X ρ A α β ≤ ∑_i Δ²_ρ(A_i)`. -/
theorem theorem2_param_sum_ur_X {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    lb2X ρ A α β ≤ ∑ i : Fin N, mixVar ρ (A i) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden_pos : (0 : ℝ) < α * (N : ℝ) + ((N : ℝ) - 2) * β := by nlinarith
  have h18 := eq18_ab_parallelogram (by omega : 1 ≤ N) α β (fun i => fluctVec ρ (A i))
  have hcs := eq11_cauchy_schwarz_pairs hN (fun k => ‖fluctVec ρ (A k.1) + fluctVec ρ (A k.2)‖)
  have hrew_i : ∑ i : Fin N, ‖fluctVec ρ (A i)‖ ^ 2 = ∑ i : Fin N, mixVar ρ (A i) :=
    Finset.sum_congr rfl fun i _ => norm_fluctVec_sq_eq_mixVar ρ (hA i)
  have hrew_add_std : ∀ k ∈ pairIndexSet N,
      ‖fluctVec ρ (A k.1) + fluctVec ρ (A k.2)‖ = mixStdDev ρ (A k.1 + A k.2) := by
    intro k _
    rw [← fluctVec_add]
    exact norm_fluctVec_eq_mixStdDev ρ (by simpa using isHermitian_real_lincomb (hA k.1) (hA k.2) 1 1)
  have hrew_sub : ∀ k ∈ pairIndexSet N,
      ‖fluctVec ρ (A k.1) - fluctVec ρ (A k.2)‖ ^ 2 = mixVar ρ (A k.1 - A k.2) := by
    intro k _
    rw [← fluctVec_sub]
    exact norm_fluctVec_sq_eq_mixVar ρ (by simpa using isHermitian_real_lincomb_sub (hA k.1) (hA k.2) 1 1)
  have hrew_sum : ‖∑ i : Fin N, fluctVec ρ (A i)‖ ^ 2 = mixVar ρ (∑ i : Fin N, A i) := by
    rw [← fluctVec_sum]
    exact norm_fluctVec_sq_eq_mixVar ρ (isHermitian_finset_sum Finset.univ A (fun i _ => hA i))
  rw [Finset.sum_congr rfl hrew_add_std] at hcs
  have hβcs :
      (2 * β / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 + A k.2)) ^ 2 ≤
        β * ∑ k ∈ pairIndexSet N, ‖fluctVec ρ (A k.1) + fluctVec ρ (A k.2)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcs hβ.le
    calc (2 * β / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 + A k.2)) ^ 2
        = β * ((2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 + A k.2)) ^ 2) := by ring
      _ ≤ β * ∑ k ∈ pairIndexSet N, ‖fluctVec ρ (A k.1) + fluctVec ρ (A k.2)‖ ^ 2 := hmul
  rw [hrew_i, hrew_sum, Finset.sum_congr rfl hrew_sub] at h18
  unfold lb2X
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hden_pos]
  linarith

/-- Theorem 2, bound `Y` (Eq. (21) / Eq. (24) of arXiv:2211.03301v2): for `N ≥ 2` and `α, β > 0`,
`lb2Y ρ A α β ≤ ∑_i Δ²_ρ(A_i)`. -/
theorem theorem2_param_sum_ur_Y {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian)
    {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) :
    lb2Y ρ A α β ≤ ∑ i : Fin N, mixVar ρ (A i) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hden_pos : (0 : ℝ) < α * (N : ℝ) + ((N : ℝ) - 2) * β := by nlinarith
  have h18 := eq18_ab_parallelogram (by omega : 1 ≤ N) α β (fun i => fluctVec ρ (A i))
  have hcs := eq11_cauchy_schwarz_pairs hN (fun k => ‖fluctVec ρ (A k.1) - fluctVec ρ (A k.2)‖)
  have hrew_i : ∑ i : Fin N, ‖fluctVec ρ (A i)‖ ^ 2 = ∑ i : Fin N, mixVar ρ (A i) :=
    Finset.sum_congr rfl fun i _ => norm_fluctVec_sq_eq_mixVar ρ (hA i)
  have hrew_sub_std : ∀ k ∈ pairIndexSet N,
      ‖fluctVec ρ (A k.1) - fluctVec ρ (A k.2)‖ = mixStdDev ρ (A k.1 - A k.2) := by
    intro k _
    rw [← fluctVec_sub]
    exact norm_fluctVec_eq_mixStdDev ρ (by simpa using isHermitian_real_lincomb_sub (hA k.1) (hA k.2) 1 1)
  have hrew_add : ∀ k ∈ pairIndexSet N,
      ‖fluctVec ρ (A k.1) + fluctVec ρ (A k.2)‖ ^ 2 = mixVar ρ (A k.1 + A k.2) := by
    intro k _
    rw [← fluctVec_add]
    exact norm_fluctVec_sq_eq_mixVar ρ (by simpa using isHermitian_real_lincomb (hA k.1) (hA k.2) 1 1)
  have hrew_sum : ‖∑ i : Fin N, fluctVec ρ (A i)‖ ^ 2 = mixVar ρ (∑ i : Fin N, A i) := by
    rw [← fluctVec_sum]
    exact norm_fluctVec_sq_eq_mixVar ρ (isHermitian_finset_sum Finset.univ A (fun i _ => hA i))
  rw [Finset.sum_congr rfl hrew_sub_std] at hcs
  have hαcs :
      (2 * α / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 - A k.2)) ^ 2 ≤
        α * ∑ k ∈ pairIndexSet N, ‖fluctVec ρ (A k.1) - fluctVec ρ (A k.2)‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcs hα.le
    calc (2 * α / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 - A k.2)) ^ 2
        = α * ((2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 - A k.2)) ^ 2) := by ring
      _ ≤ α * ∑ k ∈ pairIndexSet N, ‖fluctVec ρ (A k.1) - fluctVec ρ (A k.2)‖ ^ 2 := hmul
  rw [hrew_i, hrew_sum, Finset.sum_congr rfl hrew_add] at h18
  unfold lb2Y
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hden_pos]
  linarith

/-- Theorem 2, bound `Z` (Eq. (22) / Eq. (25) of arXiv:2211.03301v2): for `N ≥ 2` and `0 < α < β`,
`lb2Z ρ A α β ≤ ∑_i Δ²_ρ(A_i)`. -/
theorem theorem2_param_sum_ur_Z {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    lb2Z ρ A α β ≤ ∑ i : Fin N, mixVar ρ (A i) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hβ : 0 < β := hα.trans hαβ
  have hden_pos : (0 : ℝ) < α * (N : ℝ) + ((N : ℝ) - 2) * β := by nlinarith
  have h18 := eq18_ab_parallelogram (by omega : 1 ≤ N) α β (fun i => fluctVec ρ (A i))
  have htri := norm_sum_sq_le_pairs_add_sq hN (fun i => fluctVec ρ (A i))
  have hrew_i : ∑ i : Fin N, ‖fluctVec ρ (A i)‖ ^ 2 = ∑ i : Fin N, mixVar ρ (A i) :=
    Finset.sum_congr rfl fun i _ => norm_fluctVec_sq_eq_mixVar ρ (hA i)
  have hrew_add_std : ∀ k ∈ pairIndexSet N,
      ‖fluctVec ρ (A k.1) + fluctVec ρ (A k.2)‖ = mixStdDev ρ (A k.1 + A k.2) := by
    intro k _
    rw [← fluctVec_add]
    exact norm_fluctVec_eq_mixStdDev ρ (by simpa using isHermitian_real_lincomb (hA k.1) (hA k.2) 1 1)
  have hrew_add : ∀ k ∈ pairIndexSet N,
      ‖fluctVec ρ (A k.1) + fluctVec ρ (A k.2)‖ ^ 2 = mixVar ρ (A k.1 + A k.2) := by
    intro k _
    rw [← fluctVec_add]
    exact norm_fluctVec_sq_eq_mixVar ρ (by simpa using isHermitian_real_lincomb (hA k.1) (hA k.2) 1 1)
  have hrew_sub : ∀ k ∈ pairIndexSet N,
      ‖fluctVec ρ (A k.1) - fluctVec ρ (A k.2)‖ ^ 2 = mixVar ρ (A k.1 - A k.2) := by
    intro k _
    rw [← fluctVec_sub]
    exact norm_fluctVec_sq_eq_mixVar ρ (by simpa using isHermitian_real_lincomb_sub (hA k.1) (hA k.2) 1 1)
  rw [Finset.sum_congr rfl hrew_add_std] at htri
  have hneg : α - β ≤ 0 := by linarith
  have hmul := mul_le_mul_of_nonpos_left htri hneg
  have hmul' :
      ((α - β) / ((N : ℝ) - 1) ^ 2) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 + A k.2)) ^ 2 ≤
        (α - β) * ‖∑ i : Fin N, fluctVec ρ (A i)‖ ^ 2 := by
    calc ((α - β) / ((N : ℝ) - 1) ^ 2) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 + A k.2)) ^ 2
        = (α - β) * ((1 / ((N : ℝ) - 1) ^ 2) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 + A k.2)) ^ 2) := by ring
      _ ≤ (α - β) * ‖∑ i : Fin N, fluctVec ρ (A i)‖ ^ 2 := hmul
  rw [hrew_i, Finset.sum_congr rfl hrew_add, Finset.sum_congr rfl hrew_sub] at h18
  unfold lb2Z
  rw [one_div, ← div_eq_inv_mul, div_le_iff₀ hden_pos]
  linarith

/-- Theorem 2 combined (Eq. (19) of arXiv:2211.03301v2): for `N ≥ 2` and `0 < α < β`,
`max{X, Y, Z} ≤ ∑_i Δ²_ρ(A_i)`. -/
theorem theorem2_param_sum_ur {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian)
    {α β : ℝ} (hα : 0 < α) (hαβ : α < β) :
    max (lb2X ρ A α β) (max (lb2Y ρ A α β) (lb2Z ρ A α β)) ≤ ∑ i : Fin N, mixVar ρ (A i) :=
  max_le (theorem2_param_sum_ur_X hN ρ A hA hα (hα.trans hαβ))
    (max_le (theorem2_param_sum_ur_Y hN ρ A hA hα (hα.trans hαβ))
      (theorem2_param_sum_ur_Z hN ρ A hA hα hαβ))

/-- Song et al.'s multi-observable uncertainty relation Eq. (5) of arXiv:2211.03301v2 (the `β → 0`
limit of Eq. (17) + Cauchy–Schwarz):
`(1 / N) Δ²_ρ(∑_i A_i) + (2 / (N² (N - 1))) (∑_{i < j} Δ_ρ(A_i - A_j))² ≤ ∑_i Δ²_ρ(A_i)`. -/
theorem eq5_song_sum_ur {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) :
    (1 / (N : ℝ)) * mixVar ρ (∑ i : Fin N, A i) +
      (2 / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) *
        (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 - A k.2)) ^ 2 ≤
      ∑ i : Fin N, mixVar ρ (A i) := by
  have hN2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hNpos : (0 : ℝ) < (N : ℝ) := by linarith
  have h17 := eq17_sum_sub_sq (by omega : 1 ≤ N) (fun i => fluctVec ρ (A i))
  have hcs := eq11_cauchy_schwarz_pairs hN (fun k => ‖fluctVec ρ (A k.1) - fluctVec ρ (A k.2)‖)
  have hrew_i : ∑ i : Fin N, ‖fluctVec ρ (A i)‖ ^ 2 = ∑ i : Fin N, mixVar ρ (A i) :=
    Finset.sum_congr rfl fun i _ => norm_fluctVec_sq_eq_mixVar ρ (hA i)
  have hrew_sub_std : ∀ k ∈ pairIndexSet N,
      ‖fluctVec ρ (A k.1) - fluctVec ρ (A k.2)‖ = mixStdDev ρ (A k.1 - A k.2) := by
    intro k _
    rw [← fluctVec_sub]
    exact norm_fluctVec_eq_mixStdDev ρ (by simpa using isHermitian_real_lincomb_sub (hA k.1) (hA k.2) 1 1)
  have hrew_sum : ‖∑ i : Fin N, fluctVec ρ (A i)‖ ^ 2 = mixVar ρ (∑ i : Fin N, A i) := by
    rw [← fluctVec_sum]
    exact norm_fluctVec_sq_eq_mixVar ρ (isHermitian_finset_sum Finset.univ A (fun i _ => hA i))
  rw [Finset.sum_congr rfl hrew_sub_std] at hcs
  rw [hrew_i, hrew_sum] at h17
  have hmul :
      mixVar ρ (∑ i : Fin N, A i) +
        (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 - A k.2)) ^ 2 ≤
      (N : ℝ) * ∑ i : Fin N, mixVar ρ (A i) := by linarith
  have hdiv := mul_le_mul_of_nonneg_left hmul (div_nonneg (by norm_num : (0 : ℝ) ≤ 1) hNpos.le)
  have hlhs :
      (1 / (N : ℝ)) * (mixVar ρ (∑ i : Fin N, A i) +
        (2 / ((N : ℝ) * ((N : ℝ) - 1))) * (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 - A k.2)) ^ 2) =
      (1 / (N : ℝ)) * mixVar ρ (∑ i : Fin N, A i) +
        (2 / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) *
          (∑ k ∈ pairIndexSet N, mixStdDev ρ (A k.1 - A k.2)) ^ 2 := by
    field_simp [ne_of_gt hNpos]
  have hrhs : (1 / (N : ℝ)) * ((N : ℝ) * ∑ i : Fin N, mixVar ρ (A i)) =
      ∑ i : Fin N, mixVar ρ (A i) := by
    field_simp [ne_of_gt hNpos]
  linarith

/-- Specializations Eqs. (26)–(28) of arXiv:2211.03301v2 (`(α, β) = (2, 1)` for `X` and
`(α, β) = (1, 2)` for `Y, Z`). -/
theorem theorem2_eq26_28_special {N : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (A : Fin N → Matrix d d ℂ) (hA : ∀ i, (A i).IsHermitian) :
    max (lb2X ρ A 2 1) (max (lb2Y ρ A 1 2) (lb2Z ρ A 1 2)) ≤ ∑ i : Fin N, mixVar ρ (A i) :=
  max_le (theorem2_param_sum_ur_X hN ρ A hA (by norm_num) (by norm_num))
    (max_le (theorem2_param_sum_ur_Y hN ρ A hA (by norm_num) (by norm_num))
      (theorem2_param_sum_ur_Z hN ρ A hA (by norm_num) (by norm_num)))

end Theorem2

end QatlibQuantumInformation.Papers.ParamMultiUR23
