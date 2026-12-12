module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Tighter uncertainty relations based on Wigner–Yanase skew information (Zhang–Gao–Yan 2020)

This module formalizes the core mathematical results of
L. Zhang, T. Gao, and F. Yan,
*Tighter uncertainty relations based on Wigner–Yanase skew information for observables and channels*,
arXiv:2002.11884v1 (2020; Phys. Lett. A 384, 127029):

- Hilbert-space vector identities Lemmas 1–3 (Eqs. (9)–(11)), the tight sum bound Eq. (13),
  and the Chen–Fei `N > 2` vector bound used in Eq. (6) and Theorem 3.
- Generalized Wigner–Yanase skew information `skewInfo ρ K = (1/2) Tr([√ρ, K]† [√ρ, K])`
  for arbitrary operators `K`, matching `-(1/2) Tr([√ρ, M]²)` for Hermitian observables (Eq. (5)).
- **Theorem 1** (Eq. (12)): tight multi-observable skew-information sum uncertainty relation,
  its exact saturation for `n = 2` (Eq. (14)), dominance over the two-observable max bound,
  and vanishing characterization (`LB1 = 0 ↔ ∀ i, [√ρ, M_i] = 0`).
- **Theorem 3** (Eq. (26)) and **Theorem 4** (Eq. (28)): multi-channel skew-information
  uncertainty relations for arbitrary finite `N` quantum channels with Kraus representations
  and arbitrary index permutations `π_t ∈ S_k`, including exact `N = 2` saturation and
  dominance over Fu et al. Eq. (8).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.TightSkewUR20

open scoped BigOperators Matrix ComplexOrder
open Complex

section VectorIdentities

/-- Ordered index pairs `{(i, j) ∈ Fin n × Fin n | i < j}`. -/
def orderedPairs (n : ℕ) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun p : Fin n × Fin n => p.1 < p.2

/-- Cardinality identity `2 * |(orderedPairs n)| = n * (n - 1)`. -/
theorem two_mul_card_orderedPairs (n : ℕ) :
    2 * (orderedPairs n).card = n * (n - 1) := by
  have hdisj :
      Disjoint (orderedPairs n) (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have h1 : p.1 < p.2 := (Finset.mem_filter.mp hp1).2
    have h2 : p.2 < p.1 := (Finset.mem_filter.mp hp2).2
    exact lt_asymm h1 h2
  have hswap :
      (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1).card = (orderedPairs n).card := by
    refine Finset.card_bij (fun p _ => (p.2, p.1))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq => ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
  have hdiag :
      (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = n := by
    have hbij :
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2).card = (Finset.univ : Finset (Fin n)).card := by
      refine Finset.card_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
        (fun p₁ hp₁ p₂ hp₂ h => by
          have h1 := (Finset.mem_filter.mp hp₁).2
          have h2 := (Finset.mem_filter.mp hp₂).2
          exact Prod.ext h (h1.symm.trans (h.trans h2)))
        (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
    rw [hbij, Finset.card_univ, Fintype.card_fin]
  have hunion :
      (orderedPairs n ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1)) ∪
          (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) =
        (Finset.univ : Finset (Fin n × Fin n)) := by
    ext ⟨i, j⟩
    simp only [orderedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj2 :
      Disjoint (orderedPairs n ∪ (Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1))
        (Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    have heq : p.1 = p.2 := (Finset.mem_filter.mp hp2).2
    rcases Finset.mem_union.mp hp1 with hlt | hgt
    · exact (ne_of_lt (Finset.mem_filter.mp hlt).2) heq
    · exact (ne_of_gt (Finset.mem_filter.mp hgt).2) heq
  have htot := congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj, hswap, hdiag,
    Finset.card_univ, Fintype.card_prod, Fintype.card_fin] at htot
  cases n with
  | zero => simp [orderedPairs]
  | succ m =>
    simp only [Nat.add_sub_cancel]
    nlinarith

/-- Symmetric pair sum split into diagonal plus twice ordered pairs. -/
lemma sum_prod_symm {n : ℕ} (f : Fin n → Fin n → ℝ) (hsym : ∀ i j, f i j = f j i) :
    ∑ i : Fin n, ∑ j : Fin n, f i j =
      (∑ i : Fin n, f i i) + 2 * ∑ p ∈ orderedPairs n, f p.1 p.2 := by
  have hprod : ∑ i : Fin n, ∑ j : Fin n, f i j = ∑ p : Fin n × Fin n, f p.1 p.2 :=
    (Fintype.sum_prod_type fun p : Fin n × Fin n => f p.1 p.2).symm
  rw [hprod]
  let ltSet := orderedPairs n
  let gtSet := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
  let eqSet := Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2
  have hdisj1 : Disjoint ltSet gtSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
  have hdisj2 : Disjoint (ltSet ∪ gtSet) eqSet := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    have heq : p.1 = p.2 := (Finset.mem_filter.mp h2).2
    rcases Finset.mem_union.mp h1 with hlt | hgt
    · exact (ne_of_lt (Finset.mem_filter.mp hlt).2) heq
    · exact (ne_of_gt (Finset.mem_filter.mp hgt).2) heq
  have hunion : (ltSet ∪ gtSet) ∪ eqSet = Finset.univ := by
    ext ⟨i, j⟩
    simp only [ltSet, gtSet, eqSet, orderedPairs, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy i j with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hgt_eq : ∑ p ∈ gtSet, f p.1 p.2 = ∑ p ∈ ltSet, f p.1 p.2 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
      (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun q hq => ⟨(q.2, q.1),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
      (fun p _ => hsym p.1 p.2)
  have heq_sum : ∑ p ∈ eqSet, f p.1 p.2 = ∑ i : Fin n, f i i := by
    refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
      (fun p₁ hp₁ p₂ hp₂ h => by
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        exact Prod.ext h (h1.symm.trans (h.trans h2)))
      (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
      (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
  rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hgt_eq, heq_sum]
  ring

/-- Expansion of `‖∑_i a_i‖²` into real inner products in a complex inner product space. -/
lemma norm_sum_sq_eq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
    (a : Fin n → V) :
    ‖∑ i : Fin n, a i‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, (inner ℂ (a i) (a j)).re := by
  have h1 : (‖∑ i : Fin n, a i‖ ^ 2 : ℝ) = (inner ℂ (∑ i : Fin n, a i) (∑ j : Fin n, a j)).re := by
    rw [inner_self_eq_norm_sq_to_K]
    simp [← Complex.ofReal_pow]
  rw [h1, sum_inner]
  simp_rw [inner_sum, Complex.re_sum]

/-- **Lemma 1** (Sec. II, Eq. (9) of arXiv:2002.11884v1):
for any `n` vectors `a_i` in a complex inner product space,
`∑_{i < j} ‖a_i + a_j‖² = ‖∑_i a_i‖² + (n - 2) ∑_i ‖a_i‖²`. -/
theorem lemma1_pair_add_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
    (a : Fin n → V) :
    ∑ p ∈ orderedPairs n, ‖a p.1 + a p.2‖ ^ 2 =
      ‖∑ i : Fin n, a i‖ ^ 2 + ((n : ℝ) - 2) * ∑ i : Fin n, ‖a i‖ ^ 2 := by
  have hexp : ∀ i j : Fin n,
      ‖a i + a j‖ ^ 2 = ‖a i‖ ^ 2 + ‖a j‖ ^ 2 + 2 * (inner ℂ (a i) (a j)).re := by
    intro i j
    rw [norm_add_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    ring
  have hsym : ∀ i j : Fin n, ‖a i + a j‖ ^ 2 = ‖a j + a i‖ ^ 2 := fun i j => by rw [add_comm]
  have hfull := sum_prod_symm (fun i j => ‖a i + a j‖ ^ 2) hsym
  have hdiag : ∑ i : Fin n, ‖a i + a i‖ ^ 2 = 4 * ∑ i : Fin n, ‖a i‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h2 : a i + a i = (2 : ℂ) • a i := by rw [two_smul]
    rw [h2, norm_smul]
    norm_num
    ring
  have hdouble :
      ∑ i : Fin n, ∑ j : Fin n, ‖a i + a j‖ ^ 2 =
        2 * (n : ℝ) * (∑ i : Fin n, ‖a i‖ ^ 2) + 2 * ‖∑ i : Fin n, a i‖ ^ 2 := by
    simp_rw [hexp, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [norm_sum_sq_eq]
    have hconst : ∑ i : Fin n, ∑ _j : Fin n, ‖a i‖ ^ 2 = (n : ℝ) * ∑ i : Fin n, ‖a i‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hconst2 : ∑ _i : Fin n, ∑ j : Fin n, ‖a j‖ ^ 2 = (n : ℝ) * ∑ j : Fin n, ‖a j‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  linarith

/-- **Lemma 2** (Sec. II, Eq. (10) of arXiv:2002.11884v1):
for any `n` vectors `a_i` in a complex inner product space,
`∑_{i < j} ‖a_i - a_j‖² = n ∑_i ‖a_i‖² - ‖∑_i a_i‖²`. -/
theorem lemma2_pair_sub_sq {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V] {n : ℕ}
    (a : Fin n → V) :
    ∑ p ∈ orderedPairs n, ‖a p.1 - a p.2‖ ^ 2 =
      (n : ℝ) * (∑ i : Fin n, ‖a i‖ ^ 2) - ‖∑ i : Fin n, a i‖ ^ 2 := by
  have hexp : ∀ i j : Fin n,
      ‖a i - a j‖ ^ 2 = ‖a i‖ ^ 2 + ‖a j‖ ^ 2 - 2 * (inner ℂ (a i) (a j)).re := by
    intro i j
    rw [norm_sub_sq (𝕜 := ℂ)]
    simp only [RCLike.re_to_complex]
    ring
  have hsym : ∀ i j : Fin n, ‖a i - a j‖ ^ 2 = ‖a j - a i‖ ^ 2 := fun i j => by rw [norm_sub_rev]
  have hfull := sum_prod_symm (fun i j => ‖a i - a j‖ ^ 2) hsym
  have hdiag : ∑ i : Fin n, ‖a i - a i‖ ^ 2 = 0 := by simp
  have hdouble :
      ∑ i : Fin n, ∑ j : Fin n, ‖a i - a j‖ ^ 2 =
        2 * (n : ℝ) * (∑ i : Fin n, ‖a i‖ ^ 2) - 2 * ‖∑ i : Fin n, a i‖ ^ 2 := by
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [norm_sum_sq_eq]
    have hconst : ∑ i : Fin n, ∑ _j : Fin n, ‖a i‖ ^ 2 = (n : ℝ) * ∑ i : Fin n, ‖a i‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
    have hconst2 : ∑ _i : Fin n, ∑ j : Fin n, ‖a j‖ ^ 2 = (n : ℝ) * ∑ j : Fin n, ‖a j‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    linarith
  linarith

/-- **Lemma 3** (Sec. II, Eq. (11) of arXiv:2002.11884v1):
Cauchy–Schwarz inequality over all `n (n - 1) / 2` ordered pairs:
`(∑_{i < j} ‖a_i - a_j‖)² ≤ (n (n - 1) / 2) * ∑_{i < j} ‖a_i - a_j‖²`. -/
theorem lemma3_pair_sub_cauchy_schwarz {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {n : ℕ} (a : Fin n → V) :
    (∑ p ∈ orderedPairs n, ‖a p.1 - a p.2‖) ^ 2 ≤
      ((n : ℝ) * ((n : ℝ) - 1) / 2) * ∑ p ∈ orderedPairs n, ‖a p.1 - a p.2‖ ^ 2 := by
  have hcs :
      (∑ p ∈ orderedPairs n, ‖a p.1 - a p.2‖) ^ 2 ≤
        ((orderedPairs n).card : ℝ) * ∑ p ∈ orderedPairs n, ‖a p.1 - a p.2‖ ^ 2 := by
    let f : Fin n × Fin n → ℝ := fun p => ‖a p.1 - a p.2‖
    have hnn : 0 ≤ ∑ p ∈ orderedPairs n, ∑ q ∈ orderedPairs n, (f p - f q) ^ 2 :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
    have hexp :
        ∑ p ∈ orderedPairs n, ∑ q ∈ orderedPairs n, (f p - f q) ^ 2 =
          2 * ((orderedPairs n).card : ℝ) * (∑ p ∈ orderedPairs n, f p ^ 2) -
            2 * (∑ p ∈ orderedPairs n, f p) ^ 2 := by
      have hsub : ∀ p q, (f p - f q) ^ 2 = f p ^ 2 + f q ^ 2 - 2 * (f p * f q) := fun _ _ => by ring
      simp_rw [hsub, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        Finset.sum_const, nsmul_eq_mul, ← Finset.sum_mul, sq]
      rw [← Finset.mul_sum]
      ring
    linarith
  have hcard : ((orderedPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) / 2 := by
    have h2 : (2 : ℝ) * ((orderedPairs n).card : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      cases n with
      | zero => simp [orderedPairs]
      | succ m =>
        have hnat := two_mul_card_orderedPairs (m + 1)
        simp only [Nat.add_sub_cancel] at hnat
        have hcast : ((2 * (orderedPairs (m + 1)).card : ℕ) : ℝ) = (((m + 1) * m : ℕ) : ℝ) := by
          exact_mod_cast hnat
        push_cast at hcast ⊢
        linarith
    linarith
  rwa [hcard] at hcs

/-- Vector inequality Eq. (13) of arXiv:2002.11884v1 (core of Theorems 1 and 4):
for any `n ≥ 2` vectors `a_i` in a complex inner product space,
`(1 / n) ‖∑_i a_i‖² + (2 / (n² (n - 1))) (∑_{i < j} ‖a_i - a_j‖)² ≤ ∑_i ‖a_i‖²`. -/
theorem eq13_vector_tight_sum_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {n : ℕ} (hn : 2 ≤ n) (a : Fin n → V) :
    (1 / (n : ℝ)) * ‖∑ i : Fin n, a i‖ ^ 2 +
        (2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) * (∑ p ∈ orderedPairs n, ‖a p.1 - a p.2‖) ^ 2 ≤
      ∑ i : Fin n, ‖a i‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have h2 := lemma2_pair_sub_sq a
  have h3 := lemma3_pair_sub_cauchy_schwarz a
  have hmul := mul_le_mul_of_nonneg_left h3
    (show (0 : ℝ) ≤ 2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1)) by positivity)
  have hcoef :
      (2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) * ((n : ℝ) * ((n : ℝ) - 1) / 2) = 1 / (n : ℝ) := by
    field_simp [hn_pos.ne', hn1_pos.ne']
  rw [← mul_assoc, hcoef, h2] at hmul
  have hsimp :
      (1 / (n : ℝ)) * ((n : ℝ) * (∑ i : Fin n, ‖a i‖ ^ 2) - ‖∑ i : Fin n, a i‖ ^ 2) =
        (∑ i : Fin n, ‖a i‖ ^ 2) - (1 / (n : ℝ)) * ‖∑ i : Fin n, a i‖ ^ 2 := by
    field_simp [hn_pos.ne']
  linarith

/-- Vector inequality used in Eq. (6) and Theorem 3 (Sec. III, p. 8 of arXiv:2002.11884v1):
for any `n > 2` vectors `a_i` in a complex inner product space,
`(1 / (n - 2)) (∑_{i < j} ‖a_i + a_j‖² - (1 / (n - 1)²) (∑_{i < j} ‖a_i + a_j‖)²) ≤ ∑_i ‖a_i‖²`. -/
theorem vector_chen_fei_bound {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    {n : ℕ} (hn : 3 ≤ n) (a : Fin n → V) :
    (1 / ((n : ℝ) - 2)) *
        ((∑ p ∈ orderedPairs n, ‖a p.1 + a p.2‖ ^ 2) -
          (1 / ((n : ℝ) - 1) ^ 2) * (∑ p ∈ orderedPairs n, ‖a p.1 + a p.2‖) ^ 2) ≤
      ∑ i : Fin n, ‖a i‖ ^ 2 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn2_pos : (0 : ℝ) < (n : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  -- Show ∑_{i < j} (a i + a j) = (n - 1) • ∑_i a i.
  have hsum_vec : ∑ p ∈ orderedPairs n, (a p.1 + a p.2) = ((n - 1 : ℕ) : ℂ) • ∑ i : Fin n, a i := by
    have htwice :
        (2 : ℂ) • ∑ p ∈ orderedPairs n, (a p.1 + a p.2) =
          ((2 * (n - 1) : ℕ) : ℂ) • ∑ i : Fin n, a i := by
      have hprod :
          ∑ i : Fin n, ∑ j : Fin n, (a i + a j) =
            (∑ i : Fin n, (a i + a i)) + (2 : ℂ) • ∑ p ∈ orderedPairs n, (a p.1 + a p.2) := by
        -- Same partition of Fin n × Fin n into ltSet, gtSet, eqSet
        have hpair : ∑ i : Fin n, ∑ j : Fin n, (a i + a j) = ∑ p : Fin n × Fin n, (a p.1 + a p.2) :=
          (Fintype.sum_prod_type fun p : Fin n × Fin n => a p.1 + a p.2).symm
        rw [hpair]
        let ltSet := orderedPairs n
        let gtSet := Finset.univ.filter fun p : Fin n × Fin n => p.2 < p.1
        let eqSet := Finset.univ.filter fun p : Fin n × Fin n => p.1 = p.2
        have hdisj1 : Disjoint ltSet gtSet := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          exact lt_asymm (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2
        have hdisj2 : Disjoint (ltSet ∪ gtSet) eqSet := by
          rw [Finset.disjoint_left]
          intro p h1 h2
          have heq : p.1 = p.2 := (Finset.mem_filter.mp h2).2
          rcases Finset.mem_union.mp h1 with hlt | hgt
          · exact (ne_of_lt (Finset.mem_filter.mp hlt).2) heq
          · exact (ne_of_gt (Finset.mem_filter.mp hgt).2) heq
        have hunion : (ltSet ∪ gtSet) ∪ eqSet = Finset.univ := by
          ext ⟨i, j⟩
          simp only [ltSet, gtSet, eqSet, orderedPairs, Finset.mem_union, Finset.mem_filter,
            Finset.mem_univ, true_and, iff_true]
          rcases lt_trichotomy i j with h | h | h
          · exact Or.inl (Or.inl h)
          · exact Or.inr h
          · exact Or.inl (Or.inr h)
        have hgt_eq : ∑ p ∈ gtSet, (a p.1 + a p.2) = ∑ p ∈ ltSet, (a p.1 + a p.2) := by
          refine Finset.sum_bij (fun p _ => (p.2, p.1))
            (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
            (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
            (fun q hq => ⟨(q.2, q.1),
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hq).2⟩, rfl⟩)
            (fun p _ => add_comm (a p.1) (a p.2))
        have heq_sum : ∑ p ∈ eqSet, (a p.1 + a p.2) = ∑ i : Fin n, (a i + a i) := by
          refine Finset.sum_bij (fun p _ => p.1) (fun _ _ => Finset.mem_univ _)
            (fun p₁ hp₁ p₂ hp₂ h => by
              have h1 := (Finset.mem_filter.mp hp₁).2
              have h2 := (Finset.mem_filter.mp hp₂).2
              exact Prod.ext h (h1.symm.trans (h.trans h2)))
            (fun i _ => ⟨(i, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩, rfl⟩)
            (fun p hp => by rw [(Finset.mem_filter.mp hp).2])
        rw [← hunion, Finset.sum_union hdisj2, Finset.sum_union hdisj1, hgt_eq, heq_sum,
          add_comm (∑ i : Fin n, (a i + a i)), two_smul]
      have hdouble :
          ∑ i : Fin n, ∑ j : Fin n, (a i + a j) = ((2 * n : ℕ) : ℂ) • ∑ i : Fin n, a i := by
        simp_rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
        rw [← Finset.smul_sum, ← add_nsmul, ← two_mul, ← Nat.cast_smul_eq_nsmul ℂ]
      have hdiag : ∑ i : Fin n, (a i + a i) = (2 : ℂ) • ∑ i : Fin n, a i := by
        rw [Finset.sum_add_distrib, two_smul]
      rw [hdouble, hdiag] at hprod
      have hsub : ((2 * n : ℕ) : ℂ) - 2 = ((2 * (n - 1) : ℕ) : ℂ) := by
        push_cast
        rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        ring
      have hsol : (2 : ℂ) • ∑ p ∈ orderedPairs n, (a p.1 + a p.2) =
          (((2 * n : ℕ) : ℂ) - 2) • ∑ i : Fin n, a i := by
        rw [sub_smul]
        exact eq_sub_of_add_eq' hprod.symm
      rwa [hsub] at hsol
    have hcancel : (2 : ℂ) • ∑ p ∈ orderedPairs n, (a p.1 + a p.2) =
        (2 : ℂ) • (((n - 1 : ℕ) : ℂ) • ∑ i : Fin n, a i) := by
      rw [smul_smul, htwice]
      congr 1
      push_cast
      ring
    exact smul_right_injective V (by norm_num : (2 : ℂ) ≠ 0) hcancel
  have htri : ((n : ℝ) - 1) * ‖∑ i : Fin n, a i‖ ≤ ∑ p ∈ orderedPairs n, ‖a p.1 + a p.2‖ := by
    have h1 := norm_sum_le (orderedPairs n) (fun p : Fin n × Fin n => a p.1 + a p.2)
    rw [hsum_vec, norm_smul, Complex.norm_natCast, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at h1
    exact h1
  have hsq : ((n : ℝ) - 1) ^ 2 * ‖∑ i : Fin n, a i‖ ^ 2 ≤
      (∑ p ∈ orderedPairs n, ‖a p.1 + a p.2‖) ^ 2 := by
    have := mul_self_le_mul_self (mul_nonneg hn1_pos.le (norm_nonneg _)) htri
    nlinarith
  have hnorm_le :
      ‖∑ i : Fin n, a i‖ ^ 2 ≤
        (1 / ((n : ℝ) - 1) ^ 2) * (∑ p ∈ orderedPairs n, ‖a p.1 + a p.2‖) ^ 2 := by
    rw [one_div_mul_eq_div, le_div_iff₀ (sq_pos_of_pos hn1_pos), mul_comm]
    exact hsq
  have h1 := lemma1_pair_add_sq a
  have hdiff :
      (∑ p ∈ orderedPairs n, ‖a p.1 + a p.2‖ ^ 2) -
          (1 / ((n : ℝ) - 1) ^ 2) * (∑ p ∈ orderedPairs n, ‖a p.1 + a p.2‖) ^ 2 ≤
        ((n : ℝ) - 2) * ∑ i : Fin n, ‖a i‖ ^ 2 := by
    linarith
  rw [one_div_mul_eq_div, div_le_iff₀ hn2_pos]
  linarith

end VectorIdentities

section GeneralizedSkewInformation

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Commutator Hilbert–Schmidt vector `[√ρ, K]` in `EuclideanSpace ℂ (d × d)`. -/
def commVec (ρ : MState d) (K : Matrix d d ℂ) : EuclideanSpace ℂ (d × d) :=
  WithLp.toLp 2 fun p : d × d => (ρ.M.sqrt.mat * K - K * ρ.M.sqrt.mat) p.1 p.2

/-- Generalized Wigner–Yanase skew information `I_ρ(K) = (1 / 2) Tr([√ρ, K]† [√ρ, K])`
(Eq. (5) for Hermitian operators and Eq. (25) for arbitrary Kraus operators of arXiv:2002.11884v1). -/
def skewInfo (ρ : MState d) (K : Matrix d d ℂ) : ℝ :=
  (1 / 2 : ℝ) * (((ρ.M.sqrt.mat * K - K * ρ.M.sqrt.mat)ᴴ *
    (ρ.M.sqrt.mat * K - K * ρ.M.sqrt.mat)).trace).re

/-- Exact Hilbert–Schmidt norm-squared representation `I_ρ(K) = (1 / 2) ‖[√ρ, K]‖_HS²`. -/
theorem skewInfo_eq_half_norm_sq (ρ : MState d) (K : Matrix d d ℂ) :
    skewInfo ρ K = (1 / 2 : ℝ) * ‖commVec ρ K‖ ^ 2 := by
  unfold skewInfo commVec
  congr 1
  set C : Matrix d d ℂ := ρ.M.sqrt.mat * K - K * ρ.M.sqrt.mat
  rw [EuclideanSpace.norm_sq_eq, Fintype.sum_prod_type]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-- Nonnegativity of generalized Wigner–Yanase skew information. -/
theorem skewInfo_nonneg (ρ : MState d) (K : Matrix d d ℂ) : 0 ≤ skewInfo ρ K := by
  rw [skewInfo_eq_half_norm_sq]; positivity

/-- For Hermitian observables `M`, `skewInfo ρ M = -(1 / 2) Re Tr([√ρ, M]²)` (Eq. (5)). -/
theorem skewInfo_hermitian_eq_neg_half_trace_sq (ρ : MState d) {M : Matrix d d ℂ}
    (hM : M.IsHermitian) :
    skewInfo ρ M = -(1 / 2 : ℝ) *
      (((ρ.M.sqrt.mat * M - M * ρ.M.sqrt.mat) * (ρ.M.sqrt.mat * M - M * ρ.M.sqrt.mat)).trace).re := by
  unfold skewInfo
  have hS : ρ.M.sqrt.matᴴ = ρ.M.sqrt.mat := ρ.M.sqrt.2
  have hanti : (ρ.M.sqrt.mat * M - M * ρ.M.sqrt.mat)ᴴ = -(ρ.M.sqrt.mat * M - M * ρ.M.sqrt.mat) := by
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hS, hM.eq]
    abel
  rw [hanti, Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re]
  ring

/-- Linearity of the commutator Hilbert–Schmidt vector `commVec ρ` in `K`. -/
lemma commVec_add (ρ : MState d) (A B : Matrix d d ℂ) :
    commVec ρ (A + B) = commVec ρ A + commVec ρ B := by
  ext ⟨i, j⟩
  simp only [commVec, PiLp.add_apply, Matrix.mul_add, Matrix.add_mul, Matrix.sub_apply,
    Matrix.add_apply]
  ring

lemma commVec_sub (ρ : MState d) (A B : Matrix d d ℂ) :
    commVec ρ (A - B) = commVec ρ A - commVec ρ B := by
  ext ⟨i, j⟩
  simp only [commVec, PiLp.sub_apply, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_apply]
  ring

lemma commVec_sum {ι : Type*} (ρ : MState d) (s : Finset ι) (f : ι → Matrix d d ℂ) :
    commVec ρ (∑ i ∈ s, f i) = ∑ i ∈ s, commVec ρ (f i) := by
  classical
  induction s using Finset.induction with
  | empty =>
    ext ⟨i, j⟩
    simp [commVec]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, commVec_add, ih, Finset.sum_insert ha]

/-- `skewInfo ρ K = 0` if and only if `K` commutes with `√ρ`. -/
theorem skewInfo_eq_zero_iff_commute (ρ : MState d) (K : Matrix d d ℂ) :
    skewInfo ρ K = 0 ↔ ρ.M.sqrt.mat * K = K * ρ.M.sqrt.mat := by
  rw [skewInfo_eq_half_norm_sq]
  constructor
  · intro h
    have hn : ‖commVec ρ K‖ = 0 := by nlinarith [norm_nonneg (commVec ρ K)]
    have hv : commVec ρ K = 0 := norm_eq_zero.mp hn
    ext i j
    have h0 : (ρ.M.sqrt.mat * K - K * ρ.M.sqrt.mat) i j = 0 := by
      have := congrArg (fun v : EuclideanSpace ℂ (d × d) => v (i, j)) hv
      simpa [commVec] using this
    exact sub_eq_zero.mp h0
  · intro h
    have hv : commVec ρ K = 0 := by
      ext ⟨i, j⟩
      simp [commVec, h]
    rw [hv, norm_zero]; ring

/-- Lower bound `LB₁` in Theorem 1 (Eq. (12) of arXiv:2002.11884v1). -/
def lb1 {n : ℕ} (ρ : MState d) (M : Fin n → Matrix d d ℂ) : ℝ :=
  (1 / (n : ℝ)) * skewInfo ρ (∑ i : Fin n, M i) +
    (2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
      (∑ p ∈ orderedPairs n, Real.sqrt (skewInfo ρ (M p.1 - M p.2))) ^ 2

/-- **Theorem 1** (Sec. II, Eq. (12) of arXiv:2002.11884v1):
for any `n ≥ 2` operators `M_1, …, M_n` and any finite-dimensional quantum state `ρ`,
`∑_i I_ρ(M_i) ≥ (1 / n) I_ρ(∑_i M_i) + (2 / (n² (n - 1))) (∑_{i < j} √I_ρ(M_i - M_j))²`. -/
theorem theorem1_tight_skew_sum_ur {n : ℕ} (hn : 2 ≤ n) (ρ : MState d) (M : Fin n → Matrix d d ℂ) :
    lb1 ρ M ≤ ∑ i : Fin n, skewInfo ρ (M i) := by
  have hvec := eq13_vector_tight_sum_bound hn (fun i => commVec ρ (M i))
  have hmul := mul_le_mul_of_nonneg_left hvec (by norm_num : (0 : ℝ) ≤ 1 / 2)
  have hsum_comm : ∑ i : Fin n, commVec ρ (M i) = commVec ρ (∑ i : Fin n, M i) :=
    (commVec_sum ρ Finset.univ M).symm
  have hpair_sqrt : ∀ p : Fin n × Fin n,
      Real.sqrt (skewInfo ρ (M p.1 - M p.2)) =
        Real.sqrt (1 / 2) * ‖commVec ρ (M p.1) - commVec ρ (M p.2)‖ := by
    intro p
    rw [skewInfo_eq_half_norm_sq, commVec_sub, Real.sqrt_mul (by norm_num),
      Real.sqrt_sq (norm_nonneg _)]
  have hsq_half : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
  have hlhs :
      (1 / 2 : ℝ) *
        ((1 / (n : ℝ)) * ‖∑ i : Fin n, commVec ρ (M i)‖ ^ 2 +
          (2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
            (∑ p ∈ orderedPairs n, ‖commVec ρ (M p.1) - commVec ρ (M p.2)‖) ^ 2) =
      lb1 ρ M := by
    unfold lb1
    simp_rw [hpair_sqrt, ← Finset.mul_sum, mul_pow, hsq_half]
    rw [hsum_comm, skewInfo_eq_half_norm_sq]
    ring
  have hrhs :
      (1 / 2 : ℝ) * (∑ i : Fin n, ‖commVec ρ (M i)‖ ^ 2) = ∑ i : Fin n, skewInfo ρ (M i) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => (skewInfo_eq_half_norm_sq ρ (M i)).symm
  linarith

/-- Exact saturation of Theorem 1 for two observables (Eq. (14) of arXiv:2002.11884v1):
`I_ρ(M₀) + I_ρ(M₁) = (1 / 2) (I_ρ(M₀ + M₁) + I_ρ(M₀ - M₁)) = LB₁(M₀, M₁)`,
strictly improving `(1 / 2) max{I_ρ(M₀ + M₁), I_ρ(M₀ - M₁)}`. -/
theorem theorem1_two_obs_equality (ρ : MState d) (M₀ M₁ : Matrix d d ℂ) :
    skewInfo ρ M₀ + skewInfo ρ M₁ = (1 / 2 : ℝ) * (skewInfo ρ (M₀ + M₁) + skewInfo ρ (M₀ - M₁)) ∧
      (1 / 2 : ℝ) * max (skewInfo ρ (M₀ + M₁)) (skewInfo ρ (M₀ - M₁)) ≤
        skewInfo ρ M₀ + skewInfo ρ M₁ := by
  have heq : skewInfo ρ M₀ + skewInfo ρ M₁ =
      (1 / 2 : ℝ) * (skewInfo ρ (M₀ + M₁) + skewInfo ρ (M₀ - M₁)) := by
    rw [skewInfo_eq_half_norm_sq, skewInfo_eq_half_norm_sq, skewInfo_eq_half_norm_sq,
      skewInfo_eq_half_norm_sq, commVec_add, commVec_sub]
    have hpar := parallelogram_law_with_norm ℂ (commVec ρ M₀) (commVec ρ M₁)
    nlinarith
  refine ⟨heq, ?_⟩
  rw [heq]
  have h0 := skewInfo_nonneg ρ (M₀ + M₁)
  have h1 := skewInfo_nonneg ρ (M₀ - M₁)
  have hmax : max (skewInfo ρ (M₀ + M₁)) (skewInfo ρ (M₀ - M₁)) ≤
      skewInfo ρ (M₀ + M₁) + skewInfo ρ (M₀ - M₁) := max_le (by linarith) (by linarith)
  linarith

/-- Vanishing characterization of `LB₁` (Theorem 1, Sec. II, p. 3 of arXiv:2002.11884v1):
for `n ≥ 2`, `lb1 ρ M = 0` iff every `M_i` commutes with `√ρ` (i.e. `I_ρ(M_i) = 0`),
which in turn implies `Tr(ρ [M_i, M_j]) = 0` for all `i, j`. -/
theorem theorem1_lb1_eq_zero_iff {n : ℕ} (hn : 2 ≤ n) (ρ : MState d) (M : Fin n → Matrix d d ℂ) :
    (lb1 ρ M = 0 ↔ ∀ i : Fin n, ρ.M.sqrt.mat * M i = M i * ρ.M.sqrt.mat) ∧
      (lb1 ρ M = 0 → ∀ i j : Fin n, (ρ.m * (M i * M j - M j * M i)).trace = 0) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hn1_pos : (0 : ℝ) < (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hiff : lb1 ρ M = 0 ↔ ∀ i : Fin n, ρ.M.sqrt.mat * M i = M i * ρ.M.sqrt.mat := by
    constructor
    · intro h0
      unfold lb1 at h0
      have hterm1_nn : 0 ≤ (1 / (n : ℝ)) * skewInfo ρ (∑ i : Fin n, M i) :=
        mul_nonneg (by positivity) (skewInfo_nonneg _ _)
      have hterm2_nn : 0 ≤ (2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
          (∑ p ∈ orderedPairs n, Real.sqrt (skewInfo ρ (M p.1 - M p.2))) ^ 2 := by positivity
      have hsum_zero : skewInfo ρ (∑ i : Fin n, M i) = 0 := by
        have h1 : (1 / (n : ℝ)) * skewInfo ρ (∑ i : Fin n, M i) = 0 := by linarith
        exact (mul_eq_zero.mp h1).resolve_left (by positivity)
      have hpair_sq0 : (∑ p ∈ orderedPairs n, Real.sqrt (skewInfo ρ (M p.1 - M p.2))) ^ 2 = 0 := by
        have h2 : (2 / ((n : ℝ) ^ 2 * ((n : ℝ) - 1))) *
            (∑ p ∈ orderedPairs n, Real.sqrt (skewInfo ρ (M p.1 - M p.2))) ^ 2 = 0 := by linarith
        exact (mul_eq_zero.mp h2).resolve_left (by positivity)
      have hpair_sum0 : ∑ p ∈ orderedPairs n, Real.sqrt (skewInfo ρ (M p.1 - M p.2)) = 0 :=
        sq_eq_zero_iff.mp hpair_sq0
      have hpair_each0 : ∀ p ∈ orderedPairs n, commVec ρ (M p.1) = commVec ρ (M p.2) := by
        intro p hp
        have hsq0 : Real.sqrt (skewInfo ρ (M p.1 - M p.2)) = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun q _ => Real.sqrt_nonneg _).mp hpair_sum0 p hp
        have hsk0 : skewInfo ρ (M p.1 - M p.2) = 0 := by
          have := congrArg (· ^ 2) hsq0
          rwa [Real.sq_sqrt (skewInfo_nonneg _ _), zero_pow (by norm_num)] at this
        rw [skewInfo_eq_half_norm_sq, commVec_sub] at hsk0
        have hn0 : ‖commVec ρ (M p.1) - commVec ρ (M p.2)‖ = 0 := by
          nlinarith [norm_nonneg (commVec ρ (M p.1) - commVec ρ (M p.2))]
        exact sub_eq_zero.mp (norm_eq_zero.mp hn0)
      have hall_eq : ∀ i j : Fin n, commVec ρ (M i) = commVec ρ (M j) := by
        intro i j
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · exact hpair_each0 (i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩)
        · rfl
        · exact (hpair_each0 (j, i) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩)).symm
      have hsum_v0 : ∑ j : Fin n, commVec ρ (M j) = 0 := by
        rw [← commVec_sum]
        rw [skewInfo_eq_half_norm_sq] at hsum_zero
        have hn0 : ‖commVec ρ (∑ i : Fin n, M i)‖ = 0 := by
          nlinarith [norm_nonneg (commVec ρ (∑ i : Fin n, M i))]
        exact norm_eq_zero.mp hn0
      intro i
      have hni : ((n : ℂ)) • commVec ρ (M i) = 0 := by
        have heq : ∑ j : Fin n, commVec ρ (M j) = ((n : ℂ)) • commVec ρ (M i) := by
          calc ∑ j : Fin n, commVec ρ (M j) = ∑ _j : Fin n, commVec ρ (M i) :=
                Finset.sum_congr rfl fun j _ => hall_eq j i
            _ = ((n : ℂ)) • commVec ρ (M i) := by
                rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin,
                  ← Nat.cast_smul_eq_nsmul ℂ]
        rwa [← heq]
      have hvi0 : commVec ρ (M i) = 0 := by
        have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        exact (smul_eq_zero.mp hni).resolve_left hnC
      rw [← skewInfo_eq_zero_iff_commute, skewInfo_eq_half_norm_sq, hvi0, norm_zero]
      ring
    · intro hcomm
      have hsum_le := theorem1_tight_skew_sum_ur hn ρ M
      have hzero_rhs : ∑ i : Fin n, skewInfo ρ (M i) = 0 :=
        Finset.sum_eq_zero fun i _ => (skewInfo_eq_zero_iff_commute ρ (M i)).mpr (hcomm i)
      have hlb_nn : 0 ≤ lb1 ρ M := by
        unfold lb1
        exact add_nonneg (mul_nonneg (by positivity) (skewInfo_nonneg _ _)) (by positivity)
      linarith
  refine ⟨hiff, ?_⟩
  intro h0 i j
  have hcomm := hiff.mp h0
  have hS2 : ρ.M.sqrt.mat * ρ.M.sqrt.mat = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
  have hMi : ρ.m * M i = M i * ρ.m := by
    rw [← hS2, Matrix.mul_assoc, hcomm i, ← Matrix.mul_assoc, hcomm i, Matrix.mul_assoc]
  have htr : (ρ.m * (M i * M j)).trace = (ρ.m * (M j * M i)).trace := by
    calc (ρ.m * (M i * M j)).trace
        = ((ρ.m * M i) * M j).trace := by rw [Matrix.mul_assoc]
      _ = ((M i * ρ.m) * M j).trace := by rw [hMi]
      _ = (M i * (ρ.m * M j)).trace := by rw [Matrix.mul_assoc]
      _ = ((ρ.m * M j) * M i).trace := Matrix.trace_mul_comm _ _
      _ = (ρ.m * (M j * M i)).trace := by rw [Matrix.mul_assoc]
  rw [Matrix.mul_sub, Matrix.trace_sub, htr, sub_self]

end GeneralizedSkewInformation

section QuantumChannels

variable {d : Type*} [Fintype d] [DecidableEq d]

/-- Wigner–Yanase skew information of a quantum channel `E(ρ) = ∑_i K_i ρ K_i†`
(Sec. III, Eq. (25) of arXiv:2002.11884v1): `I_ρ(E) = ∑_i I_ρ(K_i)`. -/
def channelSkewInfo {k : ℕ} (ρ : MState d) (K : Fin k → Matrix d d ℂ) : ℝ :=
  ∑ i : Fin k, skewInfo ρ (K i)

/-- **Theorem 3** (Sec. III, Eq. (26) of arXiv:2002.11884v1):
for arbitrary `N > 2` quantum channels `E_1, …, E_N` each with `k` Kraus operators and any
family of permutations `π_t ∈ S_k`,
`∑_t I_ρ(E_t) ≥ (1 / (N - 2)) [ ∑_{t < s} ∑_i I_ρ(K^t_{π_t(i)} + K^s_{π_s(i)}) -
  (1 / (N - 1)²) ∑_i (∑_{t < s} √I_ρ(K^t_{π_t(i)} + K^s_{π_s(i)}))² ]`. -/
theorem theorem3_channels_skew_ur {N k : ℕ} (hN : 3 ≤ N) (ρ : MState d)
    (K : Fin N → Fin k → Matrix d d ℂ) (π : Fin N → Equiv.Perm (Fin k)) :
    (1 / ((N : ℝ) - 2)) *
        ((∑ p ∈ orderedPairs N, ∑ i : Fin k, skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i))) -
          (1 / ((N : ℝ) - 1) ^ 2) *
            ∑ i : Fin k, (∑ p ∈ orderedPairs N,
              Real.sqrt (skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i)))) ^ 2) ≤
      ∑ t : Fin N, channelSkewInfo ρ (K t) := by
  have hN2_pos : (0 : ℝ) < (N : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hstep : ∀ i : Fin k,
      (1 / ((N : ℝ) - 2)) *
          ((∑ p ∈ orderedPairs N, skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i))) -
            (1 / ((N : ℝ) - 1) ^ 2) *
              (∑ p ∈ orderedPairs N,
                Real.sqrt (skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i)))) ^ 2) ≤
        ∑ t : Fin N, skewInfo ρ (K t (π t i)) := by
    intro i
    have hvec := vector_chen_fei_bound hN (fun t => commVec ρ (K t (π t i)))
    have hmul := mul_le_mul_of_nonneg_left hvec (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have hpair_sq : ∀ p : Fin N × Fin N,
        (1 / 2 : ℝ) * ‖commVec ρ (K p.1 (π p.1 i)) + commVec ρ (K p.2 (π p.2 i))‖ ^ 2 =
          skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i)) := by
      intro p
      rw [← commVec_add, ← skewInfo_eq_half_norm_sq]
    have hpair_sqrt : ∀ p : Fin N × Fin N,
        Real.sqrt (skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i))) =
          Real.sqrt (1 / 2) * ‖commVec ρ (K p.1 (π p.1 i)) + commVec ρ (K p.2 (π p.2 i))‖ := by
      intro p
      rw [skewInfo_eq_half_norm_sq, commVec_add, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq (norm_nonneg _)]
    have hsq_half : (Real.sqrt (1 / 2 : ℝ)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have hlhs :
        (1 / 2 : ℝ) *
          ((1 / ((N : ℝ) - 2)) *
            ((∑ p ∈ orderedPairs N, ‖commVec ρ (K p.1 (π p.1 i)) + commVec ρ (K p.2 (π p.2 i))‖ ^ 2) -
              (1 / ((N : ℝ) - 1) ^ 2) *
                (∑ p ∈ orderedPairs N, ‖commVec ρ (K p.1 (π p.1 i)) + commVec ρ (K p.2 (π p.2 i))‖) ^ 2)) =
        (1 / ((N : ℝ) - 2)) *
          ((∑ p ∈ orderedPairs N, skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i))) -
            (1 / ((N : ℝ) - 1) ^ 2) *
              (∑ p ∈ orderedPairs N,
                Real.sqrt (skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i)))) ^ 2) := by
      simp_rw [hpair_sqrt, ← Finset.mul_sum, mul_pow, hsq_half]
      have h1 :
          (1 / 2 : ℝ) * ∑ p ∈ orderedPairs N,
              ‖commVec ρ (K p.1 (π p.1 i)) + commVec ρ (K p.2 (π p.2 i))‖ ^ 2 =
            ∑ p ∈ orderedPairs N, skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun p _ => hpair_sq p
      rw [← h1]
      ring
    have hrhs :
        (1 / 2 : ℝ) * (∑ t : Fin N, ‖commVec ρ (K t (π t i))‖ ^ 2) =
          ∑ t : Fin N, skewInfo ρ (K t (π t i)) := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun t _ => (skewInfo_eq_half_norm_sq _ _).symm
    linarith
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  have hrhs_eq :
      ∑ i : Fin k, ∑ t : Fin N, skewInfo ρ (K t (π t i)) =
        ∑ t : Fin N, channelSkewInfo ρ (K t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold channelSkewInfo
    exact Equiv.sum_comp (π t) (fun j => skewInfo ρ (K t j))
  have hlhs_eq :
      ∑ i : Fin k,
          (1 / ((N : ℝ) - 2)) *
            ((∑ p ∈ orderedPairs N, skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i))) -
              (1 / ((N : ℝ) - 1) ^ 2) *
                (∑ p ∈ orderedPairs N,
                  Real.sqrt (skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i)))) ^ 2) =
        (1 / ((N : ℝ) - 2)) *
          ((∑ p ∈ orderedPairs N, ∑ i : Fin k, skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i))) -
            (1 / ((N : ℝ) - 1) ^ 2) *
              ∑ i : Fin k, (∑ p ∈ orderedPairs N,
                Real.sqrt (skewInfo ρ (K p.1 (π p.1 i) + K p.2 (π p.2 i)))) ^ 2) := by
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_comm, ← Finset.mul_sum]
  linarith

/-- **Theorem 4** (Sec. III, Eq. (28) of arXiv:2002.11884v1):
for arbitrary `N ≥ 2` quantum channels `E_1, …, E_N` each with `k` Kraus operators and any
family of permutations `π_t ∈ S_k`,
`∑_t I_ρ(E_t) ≥ (1 / N) ∑_i I_ρ(∑_t K^t_{π_t(i)}) +
  (2 / (N² (N - 1))) ∑_i (∑_{t < s} √I_ρ(K^t_{π_t(i)} - K^s_{π_s(i)}))²`. -/
theorem theorem4_channels_tight_skew_ur {N k : ℕ} (hN : 2 ≤ N) (ρ : MState d)
    (K : Fin N → Fin k → Matrix d d ℂ) (π : Fin N → Equiv.Perm (Fin k)) :
    (1 / (N : ℝ)) * (∑ i : Fin k, skewInfo ρ (∑ t : Fin N, K t (π t i))) +
        (2 / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) *
          ∑ i : Fin k, (∑ p ∈ orderedPairs N,
            Real.sqrt (skewInfo ρ (K p.1 (π p.1 i) - K p.2 (π p.2 i)))) ^ 2 ≤
      ∑ t : Fin N, channelSkewInfo ρ (K t) := by
  have hstep : ∀ i : Fin k,
      lb1 ρ (fun t : Fin N => K t (π t i)) ≤ ∑ t : Fin N, skewInfo ρ (K t (π t i)) :=
    fun i => theorem1_tight_skew_sum_ur hN ρ (fun t => K t (π t i))
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hstep i
  have hrhs_eq :
      ∑ i : Fin k, ∑ t : Fin N, skewInfo ρ (K t (π t i)) =
        ∑ t : Fin N, channelSkewInfo ρ (K t) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    unfold channelSkewInfo
    exact Equiv.sum_comp (π t) (fun j => skewInfo ρ (K t j))
  have hlhs_eq :
      ∑ i : Fin k, lb1 ρ (fun t : Fin N => K t (π t i)) =
        (1 / (N : ℝ)) * (∑ i : Fin k, skewInfo ρ (∑ t : Fin N, K t (π t i))) +
          (2 / ((N : ℝ) ^ 2 * ((N : ℝ) - 1))) *
            ∑ i : Fin k, (∑ p ∈ orderedPairs N,
              Real.sqrt (skewInfo ρ (K p.1 (π p.1 i) - K p.2 (π p.2 i)))) ^ 2 := by
    unfold lb1
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
  linarith

/-- Exact saturation of Theorem 4 for two quantum channels (`N = 2`, Sec. III, p. 8 of
arXiv:2002.11884v1), strictly improving Fu et al. Eq. (8):
`I_ρ(E₁) + I_ρ(E₂) = (1 / 2) ∑_i (I_ρ(K^1_{π₁(i)} + K^2_{π₂(i)}) + I_ρ(K^1_{π₁(i)} - K^2_{π₂(i)}))`. -/
theorem theorem4_two_channels_equality {k : ℕ} (ρ : MState d)
    (K₁ K₂ : Fin k → Matrix d d ℂ) (π₁ π₂ : Equiv.Perm (Fin k)) :
    channelSkewInfo ρ K₁ + channelSkewInfo ρ K₂ =
        (1 / 2 : ℝ) * ∑ i : Fin k,
          (skewInfo ρ (K₁ (π₁ i) + K₂ (π₂ i)) + skewInfo ρ (K₁ (π₁ i) - K₂ (π₂ i))) ∧
      max ((1 / 2 : ℝ) * ∑ i : Fin k, skewInfo ρ (K₁ (π₁ i) + K₂ (π₂ i)))
          ((1 / 2 : ℝ) * ∑ i : Fin k, skewInfo ρ (K₁ (π₁ i) - K₂ (π₂ i))) ≤
        channelSkewInfo ρ K₁ + channelSkewInfo ρ K₂ := by
  have heq :
      channelSkewInfo ρ K₁ + channelSkewInfo ρ K₂ =
        (1 / 2 : ℝ) * ∑ i : Fin k,
          (skewInfo ρ (K₁ (π₁ i) + K₂ (π₂ i)) + skewInfo ρ (K₁ (π₁ i) - K₂ (π₂ i))) := by
    unfold channelSkewInfo
    rw [← Equiv.sum_comp π₁ (fun j => skewInfo ρ (K₁ j)),
      ← Equiv.sum_comp π₂ (fun j => skewInfo ρ (K₂ j)),
      ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => (theorem1_two_obs_equality ρ (K₁ (π₁ i)) (K₂ (π₂ i))).1
  refine ⟨heq, ?_⟩
  rw [heq, Finset.sum_add_distrib, mul_add]
  have h1 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin k, skewInfo ρ (K₁ (π₁ i) + K₂ (π₂ i)) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => skewInfo_nonneg _ _)
  have h2 : 0 ≤ (1 / 2 : ℝ) * ∑ i : Fin k, skewInfo ρ (K₁ (π₁ i) - K₂ (π₂ i)) :=
    mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ => skewInfo_nonneg _ _)
  exact max_le (by linarith) (by linarith)

end QuantumChannels

end QatlibQuantumInformation.Papers.TightSkewUR20
