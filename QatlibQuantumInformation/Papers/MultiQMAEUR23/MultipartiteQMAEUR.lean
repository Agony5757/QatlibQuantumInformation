module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Entropic uncertainty relations with quantum memory in a multipartite scenario (Zhang–Fei 2023)

This module formalizes the mathematical results of
Qing-Hua Zhang and Shao-Ming Fei,
*Entropic uncertainty relations with quantum memory in a multipartite scenario*,
arXiv:2307.13202v1 (2023; Phys. Rev. A 108, 012211), using Qatlib's `MState`,
`Sᵥₙ`, `qConditionalEnt`, and `qMutualInfo` (all in natural-logarithm nats, matching
every homogeneous logarithm identity in the paper):

- **Partitioned multipartite scenario (Sec. II)**: `m` measurements on Alice's system `A`
  partitioned across `n` quantum memories `B_0, …, B_{n-1}` via `owner : Fin m → Fin n`,
  with subset cardinalities `m_t = card {i | owner i = t}`.
- **Lemma 1 (Eq. (9), `U_SCB`)**: Simply Constructed Bound obtained by summing pairwise
  bipartite (`owner i = owner j`) and tripartite (`owner i ≠ owner j`) QMA-EURs over all
  ordered pairs `i < j` and dividing by `m - 1`.
- **Theorem 1 (Eqs. (10)–(13))**: Tightened multipartite QMA-EUR with correction `max 0 δ_{mn}`,
  intermediate bound Eq. (11), exact algebraic identity relating `U_SCB + δ_{mn}` to Eq. (11),
  bipartite `n = 1` specialization Eq. (12) (Xie et al.), and full-multipartite `n = m`
  specialization Eq. (13).
- **Theorem 2 (Eqs. (14)–(22))**: Complementary multipartite QMA-EUR with correction
  `max 0 δ'_{mn}` derived from the Liu–Mu–Fan multiple-measurement EUR Eq. (16), bipartite
  `n = 1` specialization Eq. (18), exact general difference identity `δ'_{mn} - δ_{mn}`, and
  mutually unbiased basis (MUB) comparison Eqs. (20) & (22) proving `δ'_{mn} ≤ δ_{mn}` for
  every `(m, n)` with `m ≥ 2` (with equality at `m = 2` and strict inequality for `m ≥ 3`
  whenever `S(A) < log d`, using Qatlib's `Sᵥₙ_le_log_card`).
- **Theorem 3 (Eq. (23))**: Uniform construction lifting any memory-free `m`-measurement EUR
  `∑ i, H(M_i) ≥ U` to a multipartite QMA-EUR, monotonicity in `U`, and recovery of both
  Theorem 1 and Theorem 2 as special cases.
- **Section III Pauli specializations & erratum audit (`e001`)**: Sec. III.A (`m = 3, n = 1`,
  Eqs. (24)–(25)), Sec. III.B (`m = 3, n = 2`, Eqs. (26)–(27)), and Sec. III.C (`m = 3, n = 3`,
  Eqs. (28)–(29)). Formally proves that Eq. (26) has a sign typo (`- (1/2) I(A:C)` instead of
  `+ (1/2) I(A:C)`), which exceeds/understates the true `δ_{32}` by `I(A:C)` and accounts for
  the erroneous Sec. III.B / Fig. 3 claim that Theorem 2 outperforms Theorem 1 on generalized
  `W` states (whereas in fact `δ'_{32} ≤ δ_{32}` holds for every 3-qubit state).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.MultiQMAEUR23

open scoped BigOperators

section Combinatorics

/-- Number of measurements assigned to quantum memory `t : Fin n`. -/
def subsetCard {m n : ℕ} (owner : Fin m → Fin n) (t : Fin n) : ℕ :=
  (Finset.univ.filter (fun i : Fin m => owner i = t)).card

/-- Strict ordered pairs `(i, j)` in `Fin m × Fin m` with `i < j`. -/
def orderedPairs (m : ℕ) : Finset (Fin m × Fin m) :=
  Finset.univ.filter (fun p : Fin m × Fin m => p.1 < p.2)

/-- Count of strict ordered pairs `(i, j)` with `i < j` equals `m * (m - 1) / 2`. -/
theorem card_orderedPairs (m : ℕ) :
    ((orderedPairs m).card : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := by
  have h2 : 2 * (orderedPairs m).card = m * (m - 1) := by
    have hdisj :
        Disjoint (orderedPairs m) (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      exact lt_asymm hp1 hp2
    have hswap :
        (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)).card = (orderedPairs m).card := by
      refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
      · intro p hp
        simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
      · intro p1 _ p2 _ h
        exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
      · intro p hp
        refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
        simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
        exact hp
    have hunion :
        (orderedPairs m ∪ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) =
          Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2) := by
      ext p
      simp only [orderedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      exact (ne_iff_lt_or_gt (a := p.1) (b := p.2)).symm
    have hdiag :
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)).card = m := by
      have : Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2) =
          Finset.univ.image (fun i : Fin m => (i, i)) := by
        ext ⟨a, b⟩
        simp [eq_comm]
      rw [this, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h),
        Finset.card_univ, Fintype.card_fin]
    have hsplit : (Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2)).card +
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).card =
        (Finset.univ : Finset (Fin m × Fin m)).card := by
      simpa using Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin m × Fin m))) (p := fun p : Fin m × Fin m => p.1 = p.2)
    have hcard_ne :
        (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).card + m = m * m := by
      simpa [hdiag, Fintype.card_prod, Fintype.card_fin, add_comm] using hsplit
    have hcard_union :
        (orderedPairs m).card + (orderedPairs m).card =
          (Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).card := by
      rw [← hunion, Finset.card_union_of_disjoint hdisj, hswap]
    rcases m with _ | k
    · simp [orderedPairs]
    · simp only [Nat.add_sub_cancel] at *
      have : 2 * (orderedPairs (k + 1)).card + (k + 1) = (k + 1) * (k + 1) := by
        omega
      nlinarith
  rcases m with _ | k
  · simp [orderedPairs]
  · have hcast : (2 : ℝ) * ((orderedPairs (k + 1)).card : ℝ) = ((k + 1 : ℕ) : ℝ) * (k : ℝ) := by
      exact_mod_cast (by simpa using h2 : 2 * (orderedPairs (k + 1)).card = (k + 1) * k)
    push_cast at hcast ⊢
    linarith

/-- Sum of `f i + f j` over all strict pairs `i < j` equals `(m - 1) * ∑ i, f i`. -/
theorem sum_orderedPairs_add {m : ℕ} (f : Fin m → ℝ) :
    ∑ p ∈ orderedPairs m, (f p.1 + f p.2) = ((m : ℝ) - 1) * ∑ i : Fin m, f i := by
  have h1 :
      ∑ p ∈ orderedPairs m, f p.2 =
        ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1), f p.1 := by
    refine Finset.sum_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ h
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    · intro p hp
      refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
      simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p _; rfl
  have hdisj :
      Disjoint (orderedPairs m) (Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p hp1 hp2
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    exact lt_asymm hp1 hp2
  have hunion :
      (orderedPairs m ∪ Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1)) =
        Finset.univ.filter (fun p : Fin m × Fin m => p.1 ≠ p.2) := by
    ext p
    simp only [orderedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (ne_iff_lt_or_gt (a := p.1) (b := p.2)).symm
  rw [Finset.sum_add_distrib, h1, ← Finset.sum_union hdisj, hunion]
  have htot :
      ∑ p : Fin m × Fin m, f p.1 = (m : ℝ) * ∑ i : Fin m, f i := by
    rw [Fintype.sum_prod_type]
    simp [Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
  have hdiag :
      ∑ p ∈ Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2), f p.1 =
        ∑ i : Fin m, f i := by
    have : Finset.univ.filter (fun p : Fin m × Fin m => p.1 = p.2) =
        Finset.univ.image (fun i : Fin m => (i, i)) := by
      ext ⟨a, b⟩
      simp [eq_comm]
    rw [this, Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  have hsplit := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin m × Fin m))) (p := fun p => p.1 = p.2) (f := fun p => f p.1)
  rw [hdiag, htot] at hsplit
  linarith

/-- Sum of `if owner i = owner j then g (owner i) else 0` over strict pairs `i < j` equals
`∑ t, (m_t * (m_t - 1) / 2) * g t`. -/
theorem sum_orderedPairs_same_owner {m n : ℕ} (owner : Fin m → Fin n) (g : Fin n → ℝ) :
    ∑ p ∈ orderedPairs m, (if owner p.1 = owner p.2 then g (owner p.1) else 0) =
      ∑ t : Fin n, ((subsetCard owner t : ℝ) * ((subsetCard owner t : ℝ) - 1) / 2) * g t := by
  have hfiber :
      ∀ t : Fin n,
        (((orderedPairs m).filter (fun p => owner p.1 = t ∧ owner p.2 = t)).card : ℝ) =
          (subsetCard owner t : ℝ) * ((subsetCard owner t : ℝ) - 1) / 2 := by
    intro t
    set S := Finset.univ.filter (fun i : Fin m => owner i = t) with hSdef
    have h2 :
        2 * ((orderedPairs m).filter (fun p => owner p.1 = t ∧ owner p.2 = t)).card =
          S.card * (S.card - 1) := by
      set A := (orderedPairs m).filter (fun p => owner p.1 = t ∧ owner p.2 = t)
      set B := Finset.univ.filter (fun p : Fin m × Fin m => p.2 < p.1 ∧ owner p.1 = t ∧ owner p.2 = t)
      have hdisj : Disjoint A B := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        simp only [A, B, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
        exact lt_asymm hp1.1 hp2.1
      have hswap : B.card = A.card := by
        refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
        · intro p hp
          simp only [A, B, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2.2, hp.2.1⟩
        · intro p1 _ p2 _ h
          exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
        · intro p hp
          refine ⟨(p.2, p.1), ?_, Prod.ext rfl rfl⟩
          simp only [A, B, orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
          exact ⟨hp.1, hp.2.2, hp.2.1⟩
      have hunion : A ∪ B = (S ×ˢ S).filter (fun p => p.1 ≠ p.2) := by
        ext p
        simp only [A, B, S, orderedPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          Finset.mem_product, true_and]
        constructor
        · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
          · exact ⟨⟨h2, h3⟩, ne_of_lt h1⟩
          · exact ⟨⟨h2, h3⟩, ne_of_gt h1⟩
        · rintro ⟨⟨h2, h3⟩, hne⟩
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · exact Or.inl ⟨hlt, h2, h3⟩
          · exact Or.inr ⟨hgt, h2, h3⟩
      have hdiag : ((S ×ˢ S).filter (fun p => p.1 = p.2)).card = S.card := by
        have : (S ×ˢ S).filter (fun p => p.1 = p.2) = S.image (fun i => (i, i)) := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
          constructor
          · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
          · rintro ⟨x, hx, rfl, rfl⟩; exact ⟨⟨hx, hx⟩, rfl⟩
        rw [this, Finset.card_image_of_injective _ (fun _ _ h => congrArg Prod.fst h)]
      have hsplit : ((S ×ˢ S).filter (fun p : Fin m × Fin m => p.1 = p.2)).card +
          ((S ×ˢ S).filter (fun p : Fin m × Fin m => p.1 ≠ p.2)).card = (S ×ˢ S).card := by
        simpa using Finset.card_filter_add_card_filter_not
          (s := S ×ˢ S) (p := fun p : Fin m × Fin m => p.1 = p.2)
      rw [hdiag, Finset.card_product] at hsplit
      have hcard_ab : A.card + A.card = ((S ×ˢ S).filter (fun p => p.1 ≠ p.2)).card := by
        rw [← hunion, Finset.card_union_of_disjoint hdisj, hswap]
      rcases Nat.eq_zero_or_pos S.card with h0 | hpos
      · rw [h0] at hsplit ⊢
        omega
      · have h2a : 2 * A.card + S.card = S.card * S.card := by omega
        have hsub : S.card * (S.card - 1) + S.card = S.card * S.card := by
          obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hpos)
          rw [hk, Nat.succ_eq_add_one, Nat.add_sub_cancel]
          ring
        omega
    change (((orderedPairs m).filter (fun p => owner p.1 = t ∧ owner p.2 = t)).card : ℝ) =
      (S.card : ℝ) * ((S.card : ℝ) - 1) / 2
    rcases Nat.eq_zero_or_pos S.card with h0 | hpos
    · have ha0 : ((orderedPairs m).filter (fun p => owner p.1 = t ∧ owner p.2 = t)).card = 0 := by
        rw [h0] at h2; omega
      simp [h0, ha0]
    · have hcast : (2 : ℝ) * (((orderedPairs m).filter
          (fun p => owner p.1 = t ∧ owner p.2 = t)).card : ℝ) =
          (S.card : ℝ) * ((S.card : ℝ) - 1) := by
        have hsub : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
          rw [Nat.cast_sub (show 1 ≤ S.card from hpos), Nat.cast_one]
        rw [← hsub]
        exact_mod_cast h2
      linarith
  calc
    ∑ p ∈ orderedPairs m, (if owner p.1 = owner p.2 then g (owner p.1) else 0)
        = ∑ p ∈ orderedPairs m,
            ∑ t : Fin n, (if owner p.1 = t ∧ owner p.2 = t then g t else 0) := by
          refine Finset.sum_congr rfl fun p _ => ?_
          by_cases h : owner p.1 = owner p.2
          · simp only [h, ↓reduceIte]
            rw [Finset.sum_eq_single (owner p.2)]
            · simp
            · intro t _ ht
              simp [Ne.symm ht]
            · intro hmem; exact absurd (Finset.mem_univ _) hmem
          · simp only [h, ↓reduceIte]
            symm
            refine Finset.sum_eq_zero fun t _ => ?_
            have hnot : ¬ (owner p.1 = t ∧ owner p.2 = t) := fun ⟨h1, h2⟩ => h (h1.trans h2.symm)
            simp [hnot]
    _ = ∑ t : Fin n, ∑ p ∈ orderedPairs m,
          (if owner p.1 = t ∧ owner p.2 = t then g t else 0) := Finset.sum_comm
    _ = ∑ t : Fin n,
          (((orderedPairs m).filter (fun p => owner p.1 = t ∧ owner p.2 = t)).card : ℝ) * g t := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ t : Fin n,
          ((subsetCard owner t : ℝ) * ((subsetCard owner t : ℝ) - 1) / 2) * g t := by
          refine Finset.sum_congr rfl fun t _ => by rw [hfiber t]

/-- Product-to-sum identity for complementarity overlaps:
`∑_{i < j} log (c i j) = log (∏_{i < j} c i j)` when all `c i j > 0`. -/
theorem sum_log_orderedPairs_eq_log_prod {m : ℕ} (c : Fin m → Fin m → ℝ)
    (hc : ∀ p ∈ orderedPairs m, 0 < c p.1 p.2) :
    ∑ p ∈ orderedPairs m, Real.log (c p.1 p.2) =
      Real.log (∏ p ∈ orderedPairs m, c p.1 p.2) := by
  rw [Real.log_prod (fun p hp => (hc p hp).ne')]

end Combinatorics

section MultipartiteQMAEUR

variable {m n : ℕ}
variable {dA : Type} [Fintype dA] [DecidableEq dA]
variable {dB : Fin n → Type} [∀ t, Fintype (dB t)] [∀ t, DecidableEq (dB t)]
variable {dM : Fin m → Type} [∀ i, Fintype (dM i)] [∀ i, DecidableEq (dM i)]

/-- Data of a multipartite multi-measurement quantum-memory scenario (Sec. II of Zhang–Fei 2023):
Alice holds system `A` with marginal `ρA`, shares bipartite states `ρAB t` with memories
`B_0, …, B_{n-1}` (each having Alice marginal `ρA`), chooses `m` measurements partitioned
across the `n` memories via `owner : Fin m → Fin n`, producing post-measurement states `ρMB i`
with pairwise complementarity overlaps `c i j`. -/
structure MultipartiteScenario (m n : ℕ)
    (dA : Type) [Fintype dA] [DecidableEq dA]
    (dB : Fin n → Type) [∀ t, Fintype (dB t)] [∀ t, DecidableEq (dB t)]
    (dM : Fin m → Type) [∀ i, Fintype (dM i)] [∀ i, DecidableEq (dM i)] where
  owner : Fin m → Fin n
  ρA : MState dA
  ρAB : ∀ t : Fin n, MState (dA × dB t)
  marginal_eq : ∀ t : Fin n, (ρAB t).traceRight = ρA
  ρMB : ∀ i : Fin m, MState (dM i × dB (owner i))
  c : Fin m → Fin m → ℝ
  c_pos : ∀ p ∈ orderedPairs m, 0 < c p.1 p.2

/-- Total measurement uncertainty `∑_{t=1}^n ∑_{M_i ∈ S_t} S(M_i | B_t)`. -/
def totalCondEntropy (S : MultipartiteScenario m n dA dB dM) : ℝ :=
  ∑ i : Fin m, qConditionalEnt (S.ρMB i)

/-- Total classical measurement entropy `∑_{i=1}^m H(M_i)` where `H(M_i) = S(ρ_{M_i})`. -/
def totalMeasEntropy (S : MultipartiteScenario m n dA dB dM) : ℝ :=
  ∑ i : Fin m, Sᵥₙ (S.ρMB i).traceRight

/-- Total Holevo quantity `∑_{t=1}^n ∑_{M_i ∈ S_t} I(M_i : B_t)`. -/
def totalHolevo (S : MultipartiteScenario m n dA dB dM) : ℝ :=
  ∑ i : Fin m, qMutualInfo (S.ρMB i)

/-- Exact identity Eq. (15): `∑_i H(M_i) = ∑_i S(M_i | B_{owner i}) + ∑_i I(M_i : B_{owner i})`. -/
theorem totalMeasEntropy_eq_cond_add_holevo (S : MultipartiteScenario m n dA dB dM) :
    totalMeasEntropy S = totalCondEntropy S + totalHolevo S := by
  simp only [totalMeasEntropy, totalCondEntropy, totalHolevo, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [qConditionalEnt, qMutualInfo]
  ring

/-- Complementarity term `q_multi = -(1/(m-1)) log(∏_{i < j} c_{ij})`. -/
def complementarityTerm (S : MultipartiteScenario m n dA dB dM) : ℝ :=
  -(1 / ((m : ℝ) - 1)) * Real.log (∏ p ∈ orderedPairs m, S.c p.1 p.2)

/-- Simply Constructed Bound `U_SCB` (Lemma 1, Eq. (9)):
`U_SCB = -(1/(m-1)) log(∏_{i < j} c_{ij}) + (1/(m-1)) ∑_t (m_t(m_t-1)/2) S(A | B_t)`. -/
def uSCB (S : MultipartiteScenario m n dA dB dM) : ℝ :=
  complementarityTerm S +
    (1 / ((m : ℝ) - 1)) *
      ∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) / 2) *
        qConditionalEnt (S.ρAB t)

/-- Theorem 1 correction term `δ_{mn}` (Eq. (10)):
`δ_{mn} = ((m(m-1) - ∑_t m_t(m_t-1)) / (2(m-1))) S(A)
        + ∑_t (m_t(m_t-1) / (2(m-1))) I(A : B_t) - ∑_i I(M_i : B_{owner i})`. -/
def deltaMN (S : MultipartiteScenario m n dA dB dM) : ℝ :=
  (((m : ℝ) * ((m : ℝ) - 1) -
      ∑ t : Fin n, (subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1)) /
      (2 * ((m : ℝ) - 1))) * Sᵥₙ S.ρA +
    (∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) /
      (2 * ((m : ℝ) - 1))) * qMutualInfo (S.ρAB t)) -
    totalHolevo S

/-- Theorem 2 correction term `δ'_{mn}` (Eq. (14)) for multiple-measurement overlap bound `b > 0`:
`δ'_{mn} = (1/(m-1)) log((∏_{i<j} c_{ij}) / b^{m-1}) + (m-1) S(A)
         - ∑_t (m_t(m_t-1)/(2(m-1))) S(A) + ∑_t (m_t(m_t-1)/(2(m-1))) I(A : B_t)
         - ∑_i I(M_i : B_{owner i})`. -/
def deltaPrimeMN (S : MultipartiteScenario m n dA dB dM) (b : ℝ) : ℝ :=
  (1 / ((m : ℝ) - 1)) * Real.log ((∏ p ∈ orderedPairs m, S.c p.1 p.2) / b ^ (m - 1)) +
    ((m : ℝ) - 1) * Sᵥₙ S.ρA -
    (∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) /
      (2 * ((m : ℝ) - 1))) * Sᵥₙ S.ρA) +
    (∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) /
      (2 * ((m : ℝ) - 1))) * qMutualInfo (S.ρAB t)) -
    totalHolevo S

/-- **Lemma 1 (Eq. (9))**: From pairwise bipartite QMA-EURs (for pairs sharing a memory) and
pairwise tripartite QMA-EURs (for pairs assigned to distinct memories), summing over all
`i < j` and dividing by `m - 1` proves `∑_i S(M_i | B_{owner i}) ≥ U_SCB`. -/
theorem lemma1_uSCB (S : MultipartiteScenario m n dA dB dM) (hm : 2 ≤ m)
    (hSame : ∀ i j : Fin m, i < j → S.owner i = S.owner j →
      -Real.log (S.c i j) + qConditionalEnt (S.ρAB (S.owner i)) ≤
        qConditionalEnt (S.ρMB i) + qConditionalEnt (S.ρMB j))
    (hDiff : ∀ i j : Fin m, i < j → S.owner i ≠ S.owner j →
      -Real.log (S.c i j) ≤ qConditionalEnt (S.ρMB i) + qConditionalEnt (S.ρMB j)) :
    uSCB S ≤ totalCondEntropy S := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpair :
      ∀ p ∈ orderedPairs m,
        -Real.log (S.c p.1 p.2) +
            (if S.owner p.1 = S.owner p.2 then qConditionalEnt (S.ρAB (S.owner p.1)) else 0) ≤
          qConditionalEnt (S.ρMB p.1) + qConditionalEnt (S.ρMB p.2) := by
    intro p hp
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    split_ifs with h
    · exact hSame p.1 p.2 hp h
    · simpa using hDiff p.1 p.2 hp h
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_log_orderedPairs_eq_log_prod S.c S.c_pos,
    sum_orderedPairs_same_owner S.owner (fun t => qConditionalEnt (S.ρAB t)),
    sum_orderedPairs_add (fun i => qConditionalEnt (S.ρMB i))] at hsum
  have hdiv :
      (1 / ((m : ℝ) - 1)) * (-Real.log (∏ p ∈ orderedPairs m, S.c p.1 p.2) +
          ∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) / 2) *
            qConditionalEnt (S.ρAB t)) ≤
        (1 / ((m : ℝ) - 1)) * (((m : ℝ) - 1) * totalCondEntropy S) := by
    exact mul_le_mul_of_nonneg_left hsum (by positivity)
  have hcancel :
      (1 / ((m : ℝ) - 1)) * (((m : ℝ) - 1) * totalCondEntropy S) = totalCondEntropy S := by
    field_simp [hm1_pos.ne']
  rw [hcancel] at hdiv
  calc
    uSCB S = (1 / ((m : ℝ) - 1)) * (-Real.log (∏ p ∈ orderedPairs m, S.c p.1 p.2) +
        ∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) / 2) *
          qConditionalEnt (S.ρAB t)) := by
      simp only [uSCB, complementarityTerm]
      ring
    _ ≤ totalCondEntropy S := hdiv

/-- **Intermediate bound Eq. (11)** of Theorem 1: from pairwise memory-free Berta EURs
`H(M_i) + H(M_j) ≥ -log c_{ij} + S(A)` for all `i < j`, summing over `i < j` and dividing by
`m - 1` yields `∑_i S(M_i | B_{owner i}) ≥ complementarityTerm + (m/2) S(A) - ∑_i I(M_i : B_{owner i})`. -/
theorem theorem1_eq11_bound (S : MultipartiteScenario m n dA dB dM) (hm : 2 ≤ m)
    (hBerta : ∀ i j : Fin m, i < j →
      -Real.log (S.c i j) + Sᵥₙ S.ρA ≤
        Sᵥₙ (S.ρMB i).traceRight + Sᵥₙ (S.ρMB j).traceRight) :
    complementarityTerm S + ((m : ℝ) / 2) * Sᵥₙ S.ρA - totalHolevo S ≤
      totalCondEntropy S := by
  have hm1_pos : (0 : ℝ) < (m : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hpair :
      ∀ p ∈ orderedPairs m,
        -Real.log (S.c p.1 p.2) + Sᵥₙ S.ρA -
            (qMutualInfo (S.ρMB p.1) + qMutualInfo (S.ρMB p.2)) ≤
          qConditionalEnt (S.ρMB p.1) + qConditionalEnt (S.ρMB p.2) := by
    intro p hp
    simp only [orderedPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    have hb := hBerta p.1 p.2 hp
    have h1 : qConditionalEnt (S.ρMB p.1) + qMutualInfo (S.ρMB p.1) = Sᵥₙ (S.ρMB p.1).traceRight := by
      simp only [qConditionalEnt, qMutualInfo]; ring
    have h2 : qConditionalEnt (S.ρMB p.2) + qMutualInfo (S.ρMB p.2) = Sᵥₙ (S.ρMB p.2).traceRight := by
      simp only [qConditionalEnt, qMutualInfo]; ring
    linarith
  have hsum := Finset.sum_le_sum hpair
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib,
    sum_log_orderedPairs_eq_log_prod S.c S.c_pos,
    Finset.sum_const, nsmul_eq_mul, card_orderedPairs m,
    sum_orderedPairs_add (fun i => qMutualInfo (S.ρMB i)),
    sum_orderedPairs_add (fun i => qConditionalEnt (S.ρMB i))] at hsum
  have hdiv :
      (1 / ((m : ℝ) - 1)) *
          (-Real.log (∏ p ∈ orderedPairs m, S.c p.1 p.2) +
            (m : ℝ) * ((m : ℝ) - 1) / 2 * Sᵥₙ S.ρA -
            ((m : ℝ) - 1) * totalHolevo S) ≤
        (1 / ((m : ℝ) - 1)) * (((m : ℝ) - 1) * totalCondEntropy S) :=
    mul_le_mul_of_nonneg_left hsum (by positivity)
  have hne : ((m : ℝ) - 1) ≠ 0 := hm1_pos.ne'
  calc
    complementarityTerm S + ((m : ℝ) / 2) * Sᵥₙ S.ρA - totalHolevo S
        = (1 / ((m : ℝ) - 1)) *
            (-Real.log (∏ p ∈ orderedPairs m, S.c p.1 p.2) +
              (m : ℝ) * ((m : ℝ) - 1) / 2 * Sᵥₙ S.ρA -
              ((m : ℝ) - 1) * totalHolevo S) := by
          simp only [complementarityTerm]
          field_simp [hne]
    _ ≤ (1 / ((m : ℝ) - 1)) * (((m : ℝ) - 1) * totalCondEntropy S) := hdiv
    _ = totalCondEntropy S := by field_simp [hne]

/-- Exact algebraic identity linking Lemma 1 (`U_SCB`) and Eq. (11):
`U_SCB + δ_{mn} = complementarityTerm + (m/2) S(A) - totalHolevo`. -/
theorem uSCB_add_deltaMN_eq (S : MultipartiteScenario m n dA dB dM) (hm : 2 ≤ m) :
    uSCB S + deltaMN S =
      complementarityTerm S + ((m : ℝ) / 2) * Sᵥₙ S.ρA - totalHolevo S := by
  have hne : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcond : ∀ t : Fin n, qConditionalEnt (S.ρAB t) + qMutualInfo (S.ρAB t) = Sᵥₙ S.ρA := by
    intro t
    have hm_eq := S.marginal_eq t
    simp only [qConditionalEnt, qMutualInfo, hm_eq]
    ring
  have hsum_eq :
      (1 / ((m : ℝ) - 1)) *
          ∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) / 2) *
            qConditionalEnt (S.ρAB t) +
        ∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) /
          (2 * ((m : ℝ) - 1))) * qMutualInfo (S.ρAB t) =
        (∑ t : Fin n, (subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1)) /
          (2 * ((m : ℝ) - 1)) * Sᵥₙ S.ρA := by
    rw [Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div, Finset.sum_mul]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← hcond t]
    field_simp [hne]
  simp only [uSCB, deltaMN]
  have h1 :
      complementarityTerm S +
        (1 / ((m : ℝ) - 1)) *
          ∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) / 2) *
            qConditionalEnt (S.ρAB t) +
        ((((m : ℝ) * ((m : ℝ) - 1) -
            ∑ t : Fin n, (subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1)) /
            (2 * ((m : ℝ) - 1))) * Sᵥₙ S.ρA +
          (∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) /
            (2 * ((m : ℝ) - 1))) * qMutualInfo (S.ρAB t)) -
          totalHolevo S) =
        complementarityTerm S +
          ((1 / ((m : ℝ) - 1)) *
              ∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) / 2) *
                qConditionalEnt (S.ρAB t) +
            ∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) /
              (2 * ((m : ℝ) - 1))) * qMutualInfo (S.ρAB t)) +
          (((m : ℝ) * ((m : ℝ) - 1) -
            ∑ t : Fin n, (subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1)) /
            (2 * ((m : ℝ) - 1))) * Sᵥₙ S.ρA - totalHolevo S := by ring
  rw [h1, hsum_eq]
  field_simp [hne]
  ring

/-- **Theorem 1 (Eq. (10))**: Multipartite QMA-EUR with `max 0 δ_{mn}`. -/
theorem theorem1_multipartite_QMA_EUR (S : MultipartiteScenario m n dA dB dM) (hm : 2 ≤ m)
    (hSame : ∀ i j : Fin m, i < j → S.owner i = S.owner j →
      -Real.log (S.c i j) + qConditionalEnt (S.ρAB (S.owner i)) ≤
        qConditionalEnt (S.ρMB i) + qConditionalEnt (S.ρMB j))
    (hDiff : ∀ i j : Fin m, i < j → S.owner i ≠ S.owner j →
      -Real.log (S.c i j) ≤ qConditionalEnt (S.ρMB i) + qConditionalEnt (S.ρMB j))
    (hBerta : ∀ i j : Fin m, i < j →
      -Real.log (S.c i j) + Sᵥₙ S.ρA ≤
        Sᵥₙ (S.ρMB i).traceRight + Sᵥₙ (S.ρMB j).traceRight) :
    uSCB S + max 0 (deltaMN S) ≤ totalCondEntropy S := by
  have h1 := lemma1_uSCB S hm hSame hDiff
  have h2 := theorem1_eq11_bound S hm hBerta
  rw [← uSCB_add_deltaMN_eq S hm] at h2
  rcases le_total (deltaMN S) 0 with hle | hge
  · rw [max_eq_left hle, add_zero]; exact h1
  · rw [max_eq_right hge]; exact h2

/-- **Specialization Eq. (12) (`n = 1`, Xie et al.)**: For a single quantum memory `B`,
`U_SCB = complementarityTerm + (m/2) S(A|B)` and `δ_{m1} = (m/2) I(A:B) - ∑_i I(M_i:B)`. -/
theorem theorem1_bipartite_eq12
    {dB1 : Fin 1 → Type} [∀ t, Fintype (dB1 t)] [∀ t, DecidableEq (dB1 t)]
    (S : MultipartiteScenario m 1 dA dB1 dM) (hm : 2 ≤ m) :
    uSCB S = complementarityTerm S + ((m : ℝ) / 2) * qConditionalEnt (S.ρAB 0) ∧
    deltaMN S = ((m : ℝ) / 2) * qMutualInfo (S.ρAB 0) - totalHolevo S := by
  have hne : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcard : subsetCard S.owner 0 = m := by
    simp [subsetCard, Fin.eq_zero]
  constructor
  · simp only [uSCB, Fin.sum_univ_one, hcard]
    field_simp [hne]
  · simp only [deltaMN, Fin.sum_univ_one, hcard]
    field_simp [hne]
    ring

/-- **Specialization Eq. (13) (`n = m`, injective assignment)**: When each measurement `M_i`
is paired with its own memory `B_i` (`m_t = 1` for all `t`),
`U_SCB = complementarityTerm` and `δ_{mm} = (m/2) S(A) - ∑_i I(M_i : B_i)`. -/
theorem theorem1_full_multipartite_eq13
    {dBm : Fin m → Type} [∀ t, Fintype (dBm t)] [∀ t, DecidableEq (dBm t)]
    (S : MultipartiteScenario m m dA dBm dM) (hm : 2 ≤ m)
    (hinj : Function.Injective S.owner) :
    uSCB S = complementarityTerm S ∧
    deltaMN S = ((m : ℝ) / 2) * Sᵥₙ S.ρA - totalHolevo S := by
  have hne : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hcard : ∀ t : Fin m, subsetCard S.owner t = 1 := by
    intro t
    have hbij : Function.Bijective S.owner := Finite.injective_iff_bijective.mp hinj
    obtain ⟨i0, hi0⟩ := hbij.2 t
    have hfilt : Finset.univ.filter (fun i : Fin m => S.owner i = t) = {i0} := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      exact ⟨fun h => hinj (h.trans hi0.symm), fun h => h ▸ hi0⟩
    simp [subsetCard, hfilt]
  constructor
  · simp [uSCB, hcard]
  · simp only [deltaMN, hcard, Nat.cast_one, sub_self, mul_zero, Finset.sum_const_zero, sub_zero,
      zero_div, zero_mul, add_zero]
    field_simp [hne]

/-- **Intermediate bound Eq. (17)** of Theorem 2: from the Liu–Mu–Fan multiple-measurement EUR
`∑_i H(M_i) ≥ -log b + (m - 1) S(A)` (Eq. (16)), subtracting Holevo quantities yields Eq. (17). -/
theorem theorem2_eq17_bound (S : MultipartiteScenario m n dA dB dM) {b : ℝ}
    (hLMF : -Real.log b + ((m : ℝ) - 1) * Sᵥₙ S.ρA ≤ totalMeasEntropy S) :
    -Real.log b + ((m : ℝ) - 1) * Sᵥₙ S.ρA - totalHolevo S ≤ totalCondEntropy S := by
  have h := totalMeasEntropy_eq_cond_add_holevo S
  linarith

/-- Exact algebraic identity linking `U_SCB + δ'_{mn}` to Eq. (17). -/
theorem uSCB_add_deltaPrimeMN_eq (S : MultipartiteScenario m n dA dB dM) (hm : 2 ≤ m)
    {b : ℝ} (hb : 0 < b) :
    uSCB S + deltaPrimeMN S b =
      -Real.log b + ((m : ℝ) - 1) * Sᵥₙ S.ρA - totalHolevo S := by
  have hne : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hprod_pos : 0 < ∏ p ∈ orderedPairs m, S.c p.1 p.2 :=
    Finset.prod_pos S.c_pos
  have hlog_div :
      Real.log ((∏ p ∈ orderedPairs m, S.c p.1 p.2) / b ^ (m - 1)) =
        Real.log (∏ p ∈ orderedPairs m, S.c p.1 p.2) - ((m : ℝ) - 1) * Real.log b := by
    rw [Real.log_div hprod_pos.ne' (pow_pos hb _).ne', Real.log_pow,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hcond : ∀ t : Fin n, qConditionalEnt (S.ρAB t) + qMutualInfo (S.ρAB t) = Sᵥₙ S.ρA := by
    intro t
    have hm_eq := S.marginal_eq t
    simp only [qConditionalEnt, qMutualInfo, hm_eq]
    ring
  have hsum_cancel :
      (1 / ((m : ℝ) - 1)) *
          ∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) / 2) *
            qConditionalEnt (S.ρAB t) -
        (∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) /
          (2 * ((m : ℝ) - 1))) * Sᵥₙ S.ρA) +
        (∑ t : Fin n, ((subsetCard S.owner t : ℝ) * ((subsetCard S.owner t : ℝ) - 1) /
          (2 * ((m : ℝ) - 1))) * qMutualInfo (S.ρAB t)) = 0 := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [← hcond t]
    field_simp [hne]
    ring
  simp only [uSCB, complementarityTerm, deltaPrimeMN, hlog_div]
  have hlog_cancel :
      -(1 / ((m : ℝ) - 1)) * Real.log (∏ p ∈ orderedPairs m, S.c p.1 p.2) +
        1 / ((m : ℝ) - 1) *
          (Real.log (∏ p ∈ orderedPairs m, S.c p.1 p.2) - ((m : ℝ) - 1) * Real.log b) =
        -Real.log b := by
    field_simp [hne]
    ring
  linarith

/-- **Theorem 2 (Eq. (14))**: Complementary multipartite QMA-EUR with `max 0 δ'_{mn}`. -/
theorem theorem2_multipartite_QMA_EUR (S : MultipartiteScenario m n dA dB dM) (hm : 2 ≤ m)
    {b : ℝ} (hb : 0 < b)
    (hSame : ∀ i j : Fin m, i < j → S.owner i = S.owner j →
      -Real.log (S.c i j) + qConditionalEnt (S.ρAB (S.owner i)) ≤
        qConditionalEnt (S.ρMB i) + qConditionalEnt (S.ρMB j))
    (hDiff : ∀ i j : Fin m, i < j → S.owner i ≠ S.owner j →
      -Real.log (S.c i j) ≤ qConditionalEnt (S.ρMB i) + qConditionalEnt (S.ρMB j))
    (hLMF : -Real.log b + ((m : ℝ) - 1) * Sᵥₙ S.ρA ≤ totalMeasEntropy S) :
    uSCB S + max 0 (deltaPrimeMN S b) ≤ totalCondEntropy S := by
  have h1 := lemma1_uSCB S hm hSame hDiff
  have h2 := theorem2_eq17_bound S hLMF
  rw [← uSCB_add_deltaPrimeMN_eq S hm hb] at h2
  rcases le_total (deltaPrimeMN S b) 0 with hle | hge
  · rw [max_eq_left hle, add_zero]; exact h1
  · rw [max_eq_right hge]; exact h2

/-- **General comparison identity (generalizing Eq. (19) to arbitrary `n`)**:
`δ'_{mn} - δ_{mn} = (1/(m-1)) log((∏_{i<j} c_{ij}) / b^{m-1}) + ((m - 2)/2) S(A)`.
Notice that this difference is completely independent of the partition `owner` and memories `B_t`. -/
theorem deltaPrimeMN_sub_deltaMN (S : MultipartiteScenario m n dA dB dM) (hm : 2 ≤ m)
    {b : ℝ} (hb : 0 < b) :
    deltaPrimeMN S b - deltaMN S =
      (1 / ((m : ℝ) - 1)) * Real.log ((∏ p ∈ orderedPairs m, S.c p.1 p.2) / b ^ (m - 1)) +
        (((m : ℝ) - 2) / 2) * Sᵥₙ S.ρA := by
  have h1 := uSCB_add_deltaMN_eq S hm
  have h2 := uSCB_add_deltaPrimeMN_eq S hm hb
  have hne : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hprod_pos : 0 < ∏ p ∈ orderedPairs m, S.c p.1 p.2 := Finset.prod_pos S.c_pos
  have hlog_div :
      Real.log ((∏ p ∈ orderedPairs m, S.c p.1 p.2) / b ^ (m - 1)) =
        Real.log (∏ p ∈ orderedPairs m, S.c p.1 p.2) - ((m : ℝ) - 1) * Real.log b := by
    rw [Real.log_div hprod_pos.ne' (pow_pos hb _).ne', Real.log_pow,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
  have hdiff : deltaPrimeMN S b - deltaMN S =
      (-Real.log b + ((m : ℝ) - 1) * Sᵥₙ S.ρA - totalHolevo S) -
        (complementarityTerm S + ((m : ℝ) / 2) * Sᵥₙ S.ρA - totalHolevo S) := by linarith
  rw [hdiff, hlog_div]
  simp only [complementarityTerm]
  field_simp [hne]
  ring

/-- **MUB comparison (Eqs. (20) & (22) for arbitrary `(m, n)`)**:
When all measurements are mutually unbiased (`c_{ij} = b = 1 / d` where `d = Fintype.card dA`),
`δ'_{mn} - δ_{mn} = ((2 - m)/2) log d + ((m - 2)/2) S(A) ≤ 0`.
Hence for MUBs, Theorem 1 is equivalent to Theorem 2 when `m = 2` and always at least as tight
(strictly tighter for `m ≥ 3` whenever `S(A) < log d`) for every number of memories `n`! -/
theorem mub_deltaPrime_sub_delta_le_zero [Nonempty dA]
    (S : MultipartiteScenario m n dA dB dM) (hm : 2 ≤ m)
    (hc_mub : ∀ p ∈ orderedPairs m, S.c p.1 p.2 = (1 : ℝ) / (Fintype.card dA : ℝ)) :
    let b := (1 : ℝ) / (Fintype.card dA : ℝ)
    deltaPrimeMN S b - deltaMN S =
      ((2 - (m : ℝ)) / 2) * Real.log (Fintype.card dA : ℝ) +
        (((m : ℝ) - 2) / 2) * Sᵥₙ S.ρA ∧
    deltaPrimeMN S b ≤ deltaMN S := by
  intro b
  have hd_pos : (0 : ℝ) < (Fintype.card dA : ℝ) := by exact_mod_cast Fintype.card_pos (α := dA)
  have hb_pos : 0 < b := by positivity
  have hne : ((m : ℝ) - 1) ≠ 0 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hprod : ∏ p ∈ orderedPairs m, S.c p.1 p.2 = b ^ (orderedPairs m).card := by
    rw [Finset.prod_congr rfl hc_mub, Finset.prod_const]
  have hlog_b : Real.log b = -Real.log (Fintype.card dA : ℝ) := by
    simp [b]
  have hlog_ratio :
      (1 / ((m : ℝ) - 1)) * Real.log ((∏ p ∈ orderedPairs m, S.c p.1 p.2) / b ^ (m - 1)) =
        ((2 - (m : ℝ)) / 2) * Real.log (Fintype.card dA : ℝ) := by
    rw [hprod, Real.log_div (pow_pos hb_pos _).ne' (pow_pos hb_pos _).ne',
      Real.log_pow, Real.log_pow, hlog_b, card_orderedPairs m,
      Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    field_simp [hne]
    ring
  have heq :
      deltaPrimeMN S b - deltaMN S =
        ((2 - (m : ℝ)) / 2) * Real.log (Fintype.card dA : ℝ) +
          (((m : ℝ) - 2) / 2) * Sᵥₙ S.ρA := by
    rw [deltaPrimeMN_sub_deltaMN S hm hb_pos, hlog_ratio]
  refine ⟨heq, ?_⟩
  have hS_le : Sᵥₙ S.ρA ≤ Real.log (Fintype.card dA : ℝ) := by
    simpa [Finset.card_univ] using Sᵥₙ_le_log_d S.ρA
  have hm2 : (0 : ℝ) ≤ (m : ℝ) - 2 := by
    have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have hle : deltaPrimeMN S b - deltaMN S ≤ 0 := by
    rw [heq]
    nlinarith
  linarith

/-- **Strict MUB comparison (`m ≥ 3`, `S(A) < log d`)**: For three or more MUBs on any non-maximally
mixed Alice state `S(A) < log d`, Theorem 1's correction term strictly dominates Theorem 2's:
`δ'_{mn} < δ_{mn}`. -/
theorem mub_deltaPrime_lt_delta_of_three_le [Nonempty dA]
    (S : MultipartiteScenario m n dA dB dM) (hm : 3 ≤ m)
    (hc_mub : ∀ p ∈ orderedPairs m, S.c p.1 p.2 = (1 : ℝ) / (Fintype.card dA : ℝ))
    (hS_lt : Sᵥₙ S.ρA < Real.log (Fintype.card dA : ℝ)) :
    deltaPrimeMN S ((1 : ℝ) / (Fintype.card dA : ℝ)) < deltaMN S := by
  have h := (mub_deltaPrime_sub_delta_le_zero S (by omega) hc_mub).1
  have hm2 : (0 : ℝ) < (m : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  nlinarith

/-- **Theorem 3 (Eq. (23), Uniformly Constructed Multipartite QMA-EUR)**:
For ANY memory-free `m`-measurement entropic uncertainty relation `∑_i H(M_i) ≥ U`,
combining `∑_i H(M_i) = ∑_i S(M_i | B_{owner i}) + ∑_i I(M_i : B_{owner i})` with `U_SCB`
yields `∑_i S(M_i | B_{owner i}) ≥ U_SCB + max 0 (U - U_SCB - ∑_i I(M_i : B_{owner i}))`. -/
theorem theorem3_uniform_QMA_EUR (S : MultipartiteScenario m n dA dB dM)
    {U : ℝ} (hSCB : uSCB S ≤ totalCondEntropy S) (hU : U ≤ totalMeasEntropy S) :
    uSCB S + max 0 (U - uSCB S - totalHolevo S) ≤ totalCondEntropy S := by
  have hsplit := totalMeasEntropy_eq_cond_add_holevo S
  rcases le_total (U - uSCB S - totalHolevo S) 0 with hle | hge
  · rw [max_eq_left hle, add_zero]; exact hSCB
  · rw [max_eq_right hge]; linarith

/-- Monotonicity of Theorem 3's lower bound in the input memory-free EUR bound `U`:
a tighter `U₁ ≤ U₂` yields a tighter multipartite QMA-EUR lower bound. -/
theorem theorem3_mono (S : MultipartiteScenario m n dA dB dM) {U₁ U₂ : ℝ} (hU : U₁ ≤ U₂) :
    uSCB S + max 0 (U₁ - uSCB S - totalHolevo S) ≤
      uSCB S + max 0 (U₂ - uSCB S - totalHolevo S) := by
  gcongr

/-- Theorem 1 is an exact special case of Theorem 3 with
`U = complementarityTerm + (m/2) S(A)`. -/
theorem theorem1_eq_theorem3 (S : MultipartiteScenario m n dA dB dM) (hm : 2 ≤ m) :
    uSCB S + max 0 (deltaMN S) =
      uSCB S + max 0 ((complementarityTerm S + ((m : ℝ) / 2) * Sᵥₙ S.ρA) -
        uSCB S - totalHolevo S) := by
  have h := uSCB_add_deltaMN_eq S hm
  congr 2
  linarith

/-- Theorem 2 is an exact special case of Theorem 3 with
`U = -log b + (m - 1) S(A)`. -/
theorem theorem2_eq_theorem3 (S : MultipartiteScenario m n dA dB dM) (hm : 2 ≤ m)
    {b : ℝ} (hb : 0 < b) :
    uSCB S + max 0 (deltaPrimeMN S b) =
      uSCB S + max 0 ((-Real.log b + ((m : ℝ) - 1) * Sᵥₙ S.ρA) -
        uSCB S - totalHolevo S) := by
  have h := uSCB_add_deltaPrimeMN_eq S hm hb
  congr 2
  linarith

end MultipartiteQMAEUR

section SectionIIIPauliSpecializationsAndErratum

variable {dB1 : Fin 1 → Type} [∀ t, Fintype (dB1 t)] [∀ t, DecidableEq (dB1 t)]
variable {dB2 : Fin 2 → Type} [∀ t, Fintype (dB2 t)] [∀ t, DecidableEq (dB2 t)]
variable {dB3 : Fin 3 → Type} [∀ t, Fintype (dB3 t)] [∀ t, DecidableEq (dB3 t)]
variable {dM3 : Fin 3 → Type} [∀ i, Fintype (dM3 i)] [∀ i, DecidableEq (dM3 i)]

/-- **Sec. III.A (Eqs. (24)–(25))**: Three mutually unbiased Pauli measurements (`c_{ij} = b = 1/2`)
on a qubit `A` with one memory `B`:
`U_SCB = (3/2) log 2 + (3/2) S(A|B)`, `δ_{31} = (3/2) I(A:B) - ∑ I(σ_i:B)`,
`δ'_{31} = -(1/2) log 2 + (1/2) S(A) + (3/2) I(A:B) - ∑ I(σ_i:B)`. -/
theorem secIIIA_one_memory_pauli
    (S : MultipartiteScenario 3 1 (Fin 2) dB1 dM3)
    (hc_pauli : ∀ p ∈ orderedPairs 3, S.c p.1 p.2 = (1 : ℝ) / 2) :
    uSCB S = (3 / 2 : ℝ) * Real.log 2 + (3 / 2 : ℝ) * qConditionalEnt (S.ρAB 0) ∧
    deltaMN S = (3 / 2 : ℝ) * qMutualInfo (S.ρAB 0) - totalHolevo S ∧
    deltaPrimeMN S ((1 : ℝ) / 2) =
      -(1 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * Sᵥₙ S.ρA +
        (3 / 2 : ℝ) * qMutualInfo (S.ρAB 0) - totalHolevo S := by
  have hcomp : complementarityTerm S = (3 / 2 : ℝ) * Real.log 2 := by
    have hprod : ∏ p ∈ orderedPairs 3, S.c p.1 p.2 = ((1 : ℝ) / 2) ^ (orderedPairs 3).card := by
      rw [Finset.prod_congr rfl hc_pauli, Finset.prod_const]
    have hcard : (orderedPairs 3).card = 3 := by
      have hc := card_orderedPairs 3
      norm_num at hc
      exact_mod_cast hc
    simp only [complementarityTerm, hprod, hcard, Real.log_pow, Real.log_div one_ne_zero two_ne_zero,
      Real.log_one]
    norm_num
    ring
  have h12 := theorem1_bipartite_eq12 S (by omega)
  have hdiff := (mub_deltaPrime_sub_delta_le_zero S (by omega)
    (by simpa [Fintype.card_fin] using hc_pauli)).1
  simp only [Fintype.card_fin, Nat.cast_ofNat] at hdiff
  refine ⟨?_, ?_, ?_⟩
  · rw [h12.1, hcomp]; norm_num
  · rw [h12.2]; norm_num
  · rw [h12.2] at hdiff; norm_num at hdiff; linarith

/-- **Sec. III.B (Eqs. (26)–(27)) & Erratum `e001`**:
For three Pauli measurements partitioned across two memories `B` (`{σ_x}`, `m_0 = 1`) and `C`
(`{σ_y, σ_z}`, `m_1 = 2`), Theorem 1 yields:
- `U_SCB = (3/2) log 2 + (1/2) S(A|C)`,
- **Corrected Eq. (26)**: `δ_{32} = S(A) + (1/2) I(A:C) - ∑ I(σ_i : B_{owner i})`
  (note the **`+`** sign on `(1/2) I(A:C)`, whereas printed Eq. (26) erroneously writes `- (1/2) I(A:C)`),
- **Eq. (27)**: `δ'_{32} = -(1/2) log 2 + (3/2) S(A) + (1/2) I(A:C) - ∑ I(σ_i : B_{owner i})`,
- **Exact refutation of the Sec. III.B / Fig. 3 claim**: `δ'_{32} ≤ δ_{32}` holds for EVERY
  3-qubit state (including every generalized W state!), with gap
  `δ_{32} - δ'_{32} = (1/2)(log 2 - S(A)) ≥ 0`; the printed sign-typo expression
  `δ_{32}^{printed} = S(A) - (1/2) I(A:C) - ∑ I` understates the true `δ_{32}` by `I(A:C)`. -/
theorem secIIIB_two_memory_pauli_and_erratum
    (S : MultipartiteScenario 3 2 (Fin 2) dB2 dM3)
    (howner : S.owner 0 = 0 ∧ S.owner 1 = 1 ∧ S.owner 2 = 1)
    (hc_pauli : ∀ p ∈ orderedPairs 3, S.c p.1 p.2 = (1 : ℝ) / 2) :
    uSCB S = (3 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * qConditionalEnt (S.ρAB 1) ∧
    deltaMN S = Sᵥₙ S.ρA + (1 / 2 : ℝ) * qMutualInfo (S.ρAB 1) - totalHolevo S ∧
    deltaPrimeMN S ((1 : ℝ) / 2) =
      -(1 / 2 : ℝ) * Real.log 2 + (3 / 2 : ℝ) * Sᵥₙ S.ρA +
        (1 / 2 : ℝ) * qMutualInfo (S.ρAB 1) - totalHolevo S ∧
    deltaPrimeMN S ((1 : ℝ) / 2) ≤ deltaMN S ∧
    deltaMN S - (Sᵥₙ S.ρA - (1 / 2 : ℝ) * qMutualInfo (S.ρAB 1) - totalHolevo S) =
      qMutualInfo (S.ρAB 1) := by
  have hc0 : subsetCard S.owner 0 = 1 := by
    have hf : Finset.univ.filter (fun i : Fin 3 => S.owner i = 0) = {0} := by
      ext i; fin_cases i <;> simp [howner.1, howner.2.1, howner.2.2]
    simp [subsetCard, hf]
  have hc1 : subsetCard S.owner 1 = 2 := by
    have hf : Finset.univ.filter (fun i : Fin 3 => S.owner i = 1) = {1, 2} := by
      ext i; fin_cases i <;> simp [howner.1, howner.2.1, howner.2.2]
    simp [subsetCard, hf]
  have hcomp : complementarityTerm S = (3 / 2 : ℝ) * Real.log 2 := by
    have hprod : ∏ p ∈ orderedPairs 3, S.c p.1 p.2 = ((1 : ℝ) / 2) ^ (orderedPairs 3).card := by
      rw [Finset.prod_congr rfl hc_pauli, Finset.prod_const]
    have hcard : (orderedPairs 3).card = 3 := by
      have hc := card_orderedPairs 3
      norm_num at hc
      exact_mod_cast hc
    simp only [complementarityTerm, hprod, hcard, Real.log_pow, Real.log_div one_ne_zero two_ne_zero,
      Real.log_one]
    norm_num
    ring
  have hu : uSCB S = (3 / 2 : ℝ) * Real.log 2 + (1 / 2 : ℝ) * qConditionalEnt (S.ρAB 1) := by
    simp only [uSCB, hcomp, Fin.sum_univ_two, hc0, hc1]
    norm_num
  have hd : deltaMN S = Sᵥₙ S.ρA + (1 / 2 : ℝ) * qMutualInfo (S.ρAB 1) - totalHolevo S := by
    simp only [deltaMN, Fin.sum_univ_two, hc0, hc1]
    norm_num
  have hmub := mub_deltaPrime_sub_delta_le_zero S (by omega)
    (by simpa [Fintype.card_fin] using hc_pauli)
  have hd' : deltaPrimeMN S ((1 : ℝ) / 2) =
      -(1 / 2 : ℝ) * Real.log 2 + (3 / 2 : ℝ) * Sᵥₙ S.ρA +
        (1 / 2 : ℝ) * qMutualInfo (S.ρAB 1) - totalHolevo S := by
    have hdiff := hmub.1
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hdiff
    linarith
  have hle : deltaPrimeMN S ((1 : ℝ) / 2) ≤ deltaMN S := by
    simpa [Fintype.card_fin] using hmub.2
  refine ⟨hu, hd, hd', hle, ?_⟩
  linarith

/-- **Sec. III.C (Eqs. (28)–(29))**: Three Pauli measurements with three distinct memories `B, C, D`
(`m = 3, n = 3`, injective `owner`; note printed Eqs. (28)–(29) write subscript `δ_{31}, δ'_{31}`
as a minor typo for `δ_{33}, δ'_{33}`):
`U_SCB = (3/2) log 2`, `δ_{33} = (3/2) S(A) - ∑ I`, `δ'_{33} = -(1/2) log 2 + 2 S(A) - ∑ I`,
and `δ'_{33} ≤ δ_{33}`. -/
theorem secIIIC_three_memory_pauli
    (S : MultipartiteScenario 3 3 (Fin 2) dB3 dM3)
    (hinj : Function.Injective S.owner)
    (hc_pauli : ∀ p ∈ orderedPairs 3, S.c p.1 p.2 = (1 : ℝ) / 2) :
    uSCB S = (3 / 2 : ℝ) * Real.log 2 ∧
    deltaMN S = (3 / 2 : ℝ) * Sᵥₙ S.ρA - totalHolevo S ∧
    deltaPrimeMN S ((1 : ℝ) / 2) =
      -(1 / 2 : ℝ) * Real.log 2 + 2 * Sᵥₙ S.ρA - totalHolevo S ∧
    deltaPrimeMN S ((1 : ℝ) / 2) ≤ deltaMN S := by
  have hcomp : complementarityTerm S = (3 / 2 : ℝ) * Real.log 2 := by
    have hprod : ∏ p ∈ orderedPairs 3, S.c p.1 p.2 = ((1 : ℝ) / 2) ^ (orderedPairs 3).card := by
      rw [Finset.prod_congr rfl hc_pauli, Finset.prod_const]
    have hcard : (orderedPairs 3).card = 3 := by
      have hc := card_orderedPairs 3
      norm_num at hc
      exact_mod_cast hc
    simp only [complementarityTerm, hprod, hcard, Real.log_pow, Real.log_div one_ne_zero two_ne_zero,
      Real.log_one]
    norm_num
    ring
  have h13 := theorem1_full_multipartite_eq13 S (by omega) hinj
  have hmub := mub_deltaPrime_sub_delta_le_zero S (by omega)
    (by simpa [Fintype.card_fin] using hc_pauli)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [h13.1, hcomp]
  · rw [h13.2]; norm_num
  · have hdiff := hmub.1
    simp only [Fintype.card_fin, Nat.cast_ofNat] at hdiff
    rw [h13.2] at hdiff
    norm_num at hdiff
    linarith
  · simpa [Fintype.card_fin] using hmub.2

end SectionIIIPauliSpecializationsAndErratum

end QatlibQuantumInformation.Papers.MultiQMAEUR23
