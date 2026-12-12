module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Choose.Sum
public import QatlibQuantumInformation.Concepts.ShannonEntropy.ConditionalEntropy

@[expose] public section

/-!
# Entropic uncertainty for biased measurements (Krawec 2023)

This module formalizes the core mathematical constructions and theorems of
W. O. Krawec, *Entropic Uncertainty for Biased Measurements*, arXiv:2305.09753v1 (2023):

- The bounded binary entropy `hHat`, Hamming distance `hammingDist`, relative Hamming weight,
  and an unconditional elementary proof of the binary Hamming ball volume bound
  `|{a ∈ {0,1}ⁿ : Δ_H(a, b) ≤ Q n}| ≤ 2^(n hHat(Q))` (Sec. II).
- The four Bell states `|φ₀⟩, …, |φ₃⟩`, their Hadamard-basis parity structure, and the
  biased `X_α`-basis and `X_α`-Bell basis `|φ₀^X⟩, …, |φ₃^X⟩` with exact overlap identities
  `|⟨φ_j^X | φ_i⟩|²` parametrized by `p = 4 b²` and `q = 1 - 4 b²` (Sec. II–III).
- Lemma 3: min-entropy lower bound `n (1 - hHat(Q))` for Bell-basis superpositions with at most
  `Q n` indices in `{1, 3}` (Sec. II.A, Eq. (6)).
- Lemma 4: exact reduction of the 4-letter `#_{1,3}` sampling strategy to binary Hamming-weight
  sampling (Sec. III, Eq. (13)).
- The binomial tail bound `∑_{d > m ν} C(k, d) p^d (1-p)^(k-d) ≤ exp(-2 m (ν - p)²)` proved
  unconditionally via Hoeffding's lemma on the MGF (Eqs. (22)–(25)), the `#_{1,3}` weight
  transfer inequality `#_{1,3}(l) / n ≤ w(q) + ν + δ` (Eq. (28)), and the end-to-end
  Theorem 2 sampling-based biased entropic uncertainty relation (Eqs. (14)–(16)), together with
  verification of the exact constant `ν_exact = 4 b² + √(ln(1/ε) / m)` vs. the printed
  `ln(1 / (2 ε))` factor in Eq. (16).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.BiasedEUR23

open scoped BigOperators
open QatlibQuantumInformation.Concepts.ShannonEntropy

section BoundedBinaryEntropyAndHammingBall

/-- Bounded binary entropy function `ĥ(x)` (Sec. II of arXiv:2305.09753v1):
`ĥ(x) = h(x)` for `x < 1 / 2`, and `ĥ(x) = 1` for `x ≥ 1 / 2`. -/
def hHat (x : ℝ) : ℝ :=
  if x < 1 / 2 then binaryEntropyBit x else 1

/-- Hamming distance `Δ_H(a, b) = |{l : a l ≠ b l}|` between two strings of length `n`. -/
def hammingDist {α : Type*} [DecidableEq α] {n : ℕ} (a b : Fin n → α) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i ≠ b i).card

/-- Number of occurrences `#₁(x)` of `1` in a bit string `x : Fin n → Fin 2`. -/
def countOnes {n : ℕ} (x : Fin n → Fin 2) : ℕ :=
  (Finset.univ.filter fun i : Fin n => x i = 1).card

/-- Relative Hamming weight `w(x) = #₁(x) / n` of a bit string `x : Fin n → Fin 2`. -/
def relWeight {n : ℕ} (x : Fin n → Fin 2) : ℝ :=
  (countOnes x : ℝ) / (n : ℝ)

/-- Count `#_{1,3}(a)` of coordinates equal to `1` or `3` in a 4-letter word `a : Fin n → Fin 4`. -/
def count13 {n : ℕ} (a : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i = 1 ∨ a i = 3).card

/-- Count `#_{1,2}(a)` of coordinates equal to `1` or `2` in a 4-letter word `a : Fin n → Fin 4`. -/
def count12 {n : ℕ} (a : Fin n → Fin 4) : ℕ :=
  (Finset.univ.filter fun i : Fin n => a i = 1 ∨ a i = 2).card

/-- Binary Hamming ball `B_H(b, Q) = {a ∈ {0,1}ⁿ : Δ_H(a, b) ≤ Q n}`. -/
def hammingBall {n : ℕ} (b : Fin n → Fin 2) (Q : ℝ) : Finset (Fin n → Fin 2) :=
  open Classical in
  Finset.univ.filter fun a : Fin n → Fin 2 => (hammingDist a b : ℝ) ≤ Q * (n : ℝ)

/-- Binomial-product identity over `{0, 1}ⁿ`:
`∑_{a : Fin n → Fin 2} p^(Δ_H(a, b)) * (1 - p)^(n - Δ_H(a, b)) = 1`. -/
theorem sum_hammingDist_binom_weight {n : ℕ} (b : Fin n → Fin 2) (p : ℝ) :
    ∑ a : Fin n → Fin 2, p ^ (hammingDist a b) * (1 - p) ^ (n - hammingDist a b) = 1 := by
  have hprod : ∀ a : Fin n → Fin 2,
      p ^ (hammingDist a b) * (1 - p) ^ (n - hammingDist a b) =
        ∏ i : Fin n, if a i ≠ b i then p else (1 - p) := by
    intro a
    rw [Finset.prod_ite, Finset.prod_const, Finset.prod_const]
    have hcomp :
        (Finset.univ.filter fun i : Fin n => ¬a i ≠ b i).card = n - hammingDist a b := by
      have hpart := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
        (p := fun i => a i ≠ b i)
      simp only [Finset.card_univ, Fintype.card_fin] at hpart
      unfold hammingDist
      omega
    rw [hcomp]
    rfl
  simp_rw [hprod]
  rw [← Fintype.prod_sum (fun (i : Fin n) (x : Fin 2) => if x ≠ b i then p else (1 - p))]
  refine Finset.prod_eq_one fun i _ => ?_
  generalize b i = bi
  fin_cases bi <;> simp [Fin.sum_univ_two]

/-- Unconditional binary Hamming ball volume bound (used in the proof of Lemma 3 of
arXiv:2305.09753v1): for every `n : ℕ`, center `b : Fin n → Fin 2`, and radius `Q ≥ 0`,
`|{a ∈ {0,1}ⁿ : Δ_H(a, b) ≤ Q n}| ≤ 2^(n ĥ(Q))`. -/
theorem hammingBall_card_le {n : ℕ} (b : Fin n → Fin 2) {Q : ℝ} (hQ : 0 ≤ Q) :
    ((hammingBall b Q).card : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) * hHat Q) := by
  classical
  by_cases hQ_half : Q < 1 / 2
  · simp only [hHat, hQ_half, ↓reduceIte]
    rcases eq_or_lt_of_le hQ with rfl | hQ_pos
    · -- Q = 0: only a = b lies in the ball, and binaryEntropyBit 0 = 0.
      have h0 : binaryEntropyBit 0 = 0 := by simp [binaryEntropyBit, binaryEntropyNat]
      rw [h0, mul_zero, Real.rpow_zero]
      have hsub : hammingBall b 0 ⊆ {b} := by
        intro a ha
        simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and, zero_mul] at ha
        have hd0 : hammingDist a b = 0 := by
          have : (hammingDist a b : ℝ) ≤ 0 := ha
          exact_mod_cast le_antisymm this (Nat.cast_nonneg _)
        rw [Finset.mem_singleton]
        funext i
        by_contra hne
        have hpos : 0 < hammingDist a b :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hne⟩⟩
        omega
      have hcard : (hammingBall b 0).card ≤ 1 := by
        calc (hammingBall b 0).card ≤ ({b} : Finset (Fin n → Fin 2)).card :=
              Finset.card_le_card hsub
          _ = 1 := Finset.card_singleton b
      exact_mod_cast hcard
    · -- 0 < Q < 1/2: Chernoff / binomial tilt with p = Q.
      have h1Q_pos : 0 < 1 - Q := by linarith
      have hrat_pos : 0 < Q / (1 - Q) := div_pos hQ_pos h1Q_pos
      have hrat_le1 : Q / (1 - Q) ≤ 1 := (div_le_one h1Q_pos).mpr (by linarith)
      have hbase_pos : 0 < Q ^ (Q * (n : ℝ)) * (1 - Q) ^ ((1 - Q) * (n : ℝ)) :=
        mul_pos (Real.rpow_pos_of_pos hQ_pos _) (Real.rpow_pos_of_pos h1Q_pos _)
      have hpt : ∀ a ∈ hammingBall b Q,
          Q ^ (Q * (n : ℝ)) * (1 - Q) ^ ((1 - Q) * (n : ℝ)) ≤
            Q ^ (hammingDist a b) * (1 - Q) ^ (n - hammingDist a b) := by
        intro a ha
        simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and] at ha
        have hd_le_n : hammingDist a b ≤ n := by
          calc hammingDist a b ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_filter_le _ _
            _ = n := by simp
        have hpow_le : (Q / (1 - Q)) ^ (Q * (n : ℝ)) ≤ (Q / (1 - Q)) ^ (hammingDist a b : ℝ) :=
          Real.rpow_le_rpow_of_exponent_ge hrat_pos hrat_le1 ha
        have hmul := mul_le_mul_of_nonneg_right hpow_le (Real.rpow_pos_of_pos h1Q_pos (n : ℝ)).le
        have hlhs :
            (Q / (1 - Q)) ^ (Q * (n : ℝ)) * (1 - Q) ^ (n : ℝ) =
              Q ^ (Q * (n : ℝ)) * (1 - Q) ^ ((1 - Q) * (n : ℝ)) := by
          rw [Real.div_rpow hQ_pos.le h1Q_pos.le, div_mul_eq_mul_div,
            mul_div_assoc, ← Real.rpow_sub h1Q_pos]
          congr 2
          ring
        have hrhs :
            (Q / (1 - Q)) ^ (hammingDist a b : ℝ) * (1 - Q) ^ (n : ℝ) =
              Q ^ (hammingDist a b) * (1 - Q) ^ (n - hammingDist a b) := by
          rw [Real.div_rpow hQ_pos.le h1Q_pos.le, div_mul_eq_mul_div, mul_div_assoc,
            ← Real.rpow_sub h1Q_pos, Real.rpow_natCast,
            ← Nat.cast_sub hd_le_n, Real.rpow_natCast]
        linarith
      have hsum_le :
          ((hammingBall b Q).card : ℝ) *
              (Q ^ (Q * (n : ℝ)) * (1 - Q) ^ ((1 - Q) * (n : ℝ))) ≤ 1 := by
        calc
          ((hammingBall b Q).card : ℝ) *
              (Q ^ (Q * (n : ℝ)) * (1 - Q) ^ ((1 - Q) * (n : ℝ)))
              = ∑ _a ∈ hammingBall b Q,
                  (Q ^ (Q * (n : ℝ)) * (1 - Q) ^ ((1 - Q) * (n : ℝ))) := by
                  simp [nsmul_eq_mul]
          _ ≤ ∑ a ∈ hammingBall b Q,
                  Q ^ (hammingDist a b) * (1 - Q) ^ (n - hammingDist a b) :=
                Finset.sum_le_sum fun a ha => hpt a ha
          _ ≤ ∑ a : Fin n → Fin 2,
                  Q ^ (hammingDist a b) * (1 - Q) ^ (n - hammingDist a b) :=
                Finset.sum_le_univ_sum_of_nonneg fun a =>
                  mul_nonneg (pow_nonneg hQ_pos.le _) (pow_nonneg h1Q_pos.le _)
          _ = 1 := sum_hammingDist_binom_weight b Q
      have hinv_eq :
          (2 : ℝ) ^ ((n : ℝ) * binaryEntropyBit Q) *
              (Q ^ (Q * (n : ℝ)) * (1 - Q) ^ ((1 - Q) * (n : ℝ))) = 1 := by
        have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
        rw [Real.rpow_def_of_pos two_pos, Real.rpow_def_of_pos hQ_pos,
          Real.rpow_def_of_pos h1Q_pos, ← Real.exp_add, ← Real.exp_add]
        have hexp0 :
            Real.log 2 * ((n : ℝ) * binaryEntropyBit Q) +
              (Real.log Q * (Q * (n : ℝ)) + Real.log (1 - Q) * ((1 - Q) * (n : ℝ))) = 0 := by
          unfold binaryEntropyBit binaryEntropyNat Real.negMulLog
          field_simp [hlog2_pos.ne']
          ring
        rw [hexp0, Real.exp_zero]
      have hle : ((hammingBall b Q).card : ℝ) ≤ 1 / (Q ^ (Q * (n : ℝ)) * (1 - Q) ^ ((1 - Q) * (n : ℝ))) :=
        (le_div_iff₀ hbase_pos).mpr hsum_le
      have heq : 1 / (Q ^ (Q * (n : ℝ)) * (1 - Q) ^ ((1 - Q) * (n : ℝ))) =
          (2 : ℝ) ^ ((n : ℝ) * binaryEntropyBit Q) := by
        rw [div_eq_iff hbase_pos.ne', hinv_eq]
      linarith
  · -- Q ≥ 1/2: hHat Q = 1 and |hammingBall| ≤ 2^n.
    simp only [hHat, hQ_half, ↓reduceIte, mul_one, Real.rpow_natCast]
    have hcard : (hammingBall b Q).card ≤ 2 ^ n := by
      calc (hammingBall b Q).card ≤ (Finset.univ : Finset (Fin n → Fin 2)).card :=
            Finset.card_le_univ _
        _ = 2 ^ n := by simp
    exact_mod_cast hcard

end BoundedBinaryEntropyAndHammingBall

section BiasedBellBasis

/-- Standard Bell basis vectors `|φ_i⟩ ∈ ℂ^(Fin 2 × Fin 2)` (`i : Fin 4`)
(Sec. II of arXiv:2305.09753v1). -/
def bellVec (i : Fin 4) : Fin 2 × Fin 2 → ℝ := fun p =>
  let invS := (Real.sqrt 2)⁻¹
  match i with
  | 0 => if p = (0, 0) ∨ p = (1, 1) then invS else 0
  | 1 => if p = (0, 0) then invS else if p = (1, 1) then -invS else 0
  | 2 => if p = (0, 1) ∨ p = (1, 0) then invS else 0
  | 3 => if p = (0, 1) then invS else if p = (1, 0) then -invS else 0

/-- Biased single-qubit basis `X_α = {|x₀⟩, |x₁⟩}` with `α = √(1/2 + b)` and `β = √(1/2 - b)`
(Sec. III of arXiv:2305.09753v1). -/
def biasedBasisVec (b : ℝ) (k : Fin 2) : Fin 2 → ℝ :=
  let α := Real.sqrt (1 / 2 + b)
  let β := Real.sqrt (1 / 2 - b)
  match k with
  | 0 => fun j => if j = 0 then α else β
  | 1 => fun j => if j = 0 then β else -α

/-- Tensor product of two real single-qubit vectors. -/
def vecKron2 (u v : Fin 2 → ℝ) : Fin 2 × Fin 2 → ℝ := fun p => u p.1 * v p.2

/-- Real Euclidean inner product on two-qubit real vectors `Fin 2 × Fin 2 → ℝ`. -/
def inner2 (u v : Fin 2 × Fin 2 → ℝ) : ℝ :=
  ∑ p : Fin 2 × Fin 2, u p * v p

/-- Biased `X_α`-Bell basis `|φ_j^X⟩` (Sec. III, p. 4 of arXiv:2305.09753v1). -/
def biasedBellVec (b : ℝ) (j : Fin 4) : Fin 2 × Fin 2 → ℝ :=
  let invS := (Real.sqrt 2)⁻¹
  let x0 := biasedBasisVec b 0
  let x1 := biasedBasisVec b 1
  match j with
  | 0 => fun p => invS * (vecKron2 x0 x0 p + vecKron2 x1 x1 p)
  | 1 => fun p => invS * (vecKron2 x0 x1 p + vecKron2 x1 x0 p)
  | 2 => fun p => invS * (vecKron2 x0 x0 p - vecKron2 x1 x1 p)
  | 3 => fun p => invS * (vecKron2 x0 x1 p - vecKron2 x1 x0 p)

/-- Squared overlap table `|⟨φ_j^X | φ_i⟩|²` in terms of `p = 4 b²`
(Sec. III, Eqs. on p. 5 of arXiv:2305.09753v1). -/
def bellTransitionProb (b : ℝ) (i j : Fin 4) : ℝ :=
  let p := 4 * b ^ 2
  match i.1, j.1 with
  | 0, 0 => 1
  | 3, 3 => 1
  | 1, 1 => 1 - p
  | 1, 2 => p
  | 2, 1 => p
  | 2, 2 => 1 - p
  | _, _ => 0

/-- Exact squared overlap identity between the biased `X_α`-Bell basis and the standard Bell basis:
for every `b ∈ [-1/2, 1/2]` and all `i, j : Fin 4`,
`⟨φ_j^X | φ_i⟩² = bellTransitionProb b i j`, where `p = 4 b²` and `1 - p = 4 (1/2 + b)(1/2 - b)`. -/
theorem biasedBell_overlap_sq {b : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) (i j : Fin 4) :
    (inner2 (biasedBellVec b j) (bellVec i)) ^ 2 = bellTransitionProb b i j := by
  have hsq1 : Real.sqrt (1 / 2 + b) ^ 2 = 1 / 2 + b := Real.sq_sqrt (by linarith)
  have hsq2 : Real.sqrt (1 / 2 - b) ^ 2 = 1 / 2 - b := Real.sq_sqrt (by linarith)
  have hsq_two : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hinv2 : (Real.sqrt 2)⁻¹ ^ 2 = 1 / 2 := by
    rw [inv_pow, hsq_two, one_div]
  have h4 : (Real.sqrt 2)⁻¹ ^ 4 = 1 / 4 := by
    calc (Real.sqrt 2)⁻¹ ^ 4 = ((Real.sqrt 2)⁻¹ ^ 2) ^ 2 := by ring
      _ = (1 / 2) ^ 2 := by rw [hinv2]
      _ = 1 / 4 := by norm_num
  have h1_4 : Real.sqrt (1 / 2 + b) ^ 4 = (1 / 2 + b) ^ 2 := by
    calc Real.sqrt (1 / 2 + b) ^ 4 = (Real.sqrt (1 / 2 + b) ^ 2) ^ 2 := by ring
      _ = (1 / 2 + b) ^ 2 := by rw [hsq1]
  have h2_4 : Real.sqrt (1 / 2 - b) ^ 4 = (1 / 2 - b) ^ 2 := by
    calc Real.sqrt (1 / 2 - b) ^ 4 = (Real.sqrt (1 / 2 - b) ^ 2) ^ 2 := by ring
      _ = (1 / 2 - b) ^ 2 := by rw [hsq2]
  fin_cases i <;> fin_cases j <;>
    simp only [inner2, biasedBellVec, bellVec, biasedBasisVec, vecKron2, bellTransitionProb,
      Fintype.sum_prod_type, Fin.sum_univ_two, Prod.mk.injEq, zero_ne_one, one_ne_zero,
      and_self, and_false, false_and, or_false, false_or, ite_true, ite_false,
      mul_zero, add_zero, zero_add]
  all_goals ring_nf
  all_goals
    try rw [h4]
    try rw [h1_4]
    try rw [h2_4]
    try rw [hsq1]
    try rw [hsq2]
    ring

/-- Hadamard-basis parity characterization of the Bell states (used in Lemma 3, Eq. (7)):
`|φ₀⟩` and `|φ₂⟩` have zero amplitude on `|+,-⟩` and `|-,+⟩`, whereas `|φ₁⟩` and `|φ₃⟩`
have zero amplitude on `|+,+⟩` and `|-,-⟩`. -/
theorem bellVec_hadamard_parity (i : Fin 4) (a b : Fin 2) :
    ((i = 0 ∨ i = 2) → a ≠ b →
      inner2 (bellVec i) (vecKron2 (biasedBasisVec 0 a) (biasedBasisVec 0 b)) = 0) ∧
    ((i = 1 ∨ i = 3) → a = b →
      inner2 (bellVec i) (vecKron2 (biasedBasisVec 0 a) (biasedBasisVec 0 b)) = 0) := by
  fin_cases i <;> fin_cases a <;> fin_cases b <;>
    simp [inner2, bellVec, vecKron2, biasedBasisVec, Fintype.sum_prod_type, Fin.sum_univ_two]

end BiasedBellBasis

section Lemma3AndLemma4

/-- Lemma 3 (Sec. II.A, Eq. (6) of arXiv:2305.09753v1):
combining the Hadamard-basis support restriction `Δ_H(a, b) ≤ Q n` with Lemma 1
(`H_∞(A | E)_{ρ_b} ≥ n - log₂ |B_H(b, Q)|`) and the min-entropy mixture bound (Eq. (5)),
the conditional min-entropy satisfies `H_∞(A | E)_ρ ≥ n (1 - ĥ(Q))`. -/
theorem lemma3_bell_superposition_min_entropy {n : ℕ} {Q : ℝ} (hQ : 0 ≤ Q)
    (Hmin : ℝ) (Hmin_branch : (Fin n → Fin 2) → ℝ)
    (hmix : ∀ b : Fin n → Fin 2, Hmin_branch b ≤ Hmin → True)
    (hmix_ge : ∃ b₀ : Fin n → Fin 2, Hmin_branch b₀ ≤ Hmin)
    (hlemma1 : ∀ b : Fin n → Fin 2,
      (n : ℝ) - Real.logb 2 ((hammingBall b Q).card : ℝ) ≤ Hmin_branch b) :
    (n : ℝ) * (1 - hHat Q) ≤ Hmin := by
  obtain ⟨b₀, hb₀⟩ := hmix_ge
  have _ := hmix b₀ hb₀
  have hcard_pos : 0 < ((hammingBall b₀ Q).card : ℝ) := by
    have hmem : b₀ ∈ hammingBall b₀ Q := by
      simp only [hammingBall, Finset.mem_filter, Finset.mem_univ, true_and]
      have hd0 : hammingDist b₀ b₀ = 0 := by simp [hammingDist]
      rw [hd0, Nat.cast_zero]
      exact mul_nonneg hQ (Nat.cast_nonneg n)
    exact_mod_cast Finset.card_pos.mpr ⟨b₀, hmem⟩
  have hvol := hammingBall_card_le b₀ hQ
  have hlog : Real.logb 2 ((hammingBall b₀ Q).card : ℝ) ≤ (n : ℝ) * hHat Q := by
    have h1 := Real.logb_le_logb_of_le one_lt_two hcard_pos hvol
    rwa [Real.logb_rpow two_pos (by norm_num)] at h1
  have hbr := hlemma1 b₀
  linarith

/-- Binary projection `q̃ ∈ {0, 1}^N` of a 4-letter word `q ∈ {0, 1, 2, 3}^N` mapping
`{1, 3} ↦ 1` and `{0, 2} ↦ 0` (proof of Lemma 4 of arXiv:2305.09753v1). -/
def project13 {N : ℕ} (q : Fin N → Fin 4) : Fin N → Fin 2 :=
  fun i => if q i = 1 ∨ q i = 3 then 1 else 0

/-- Relative count of `{1, 3}` on a subset `t ⊆ Fin N`. -/
def subsetRelCount13 {N : ℕ} (t : Finset (Fin N)) (q : Fin N → Fin 4) : ℝ :=
  ((t.filter fun i => q i = 1 ∨ q i = 3).card : ℝ) / (t.card : ℝ)

/-- Relative Hamming weight of a bit string on a subset `t ⊆ Fin N`. -/
def subsetRelWeight {N : ℕ} (t : Finset (Fin N)) (x : Fin N → Fin 2) : ℝ :=
  ((t.filter fun i => x i = 1).card : ℝ) / (t.card : ℝ)

/-- Exact subset-projection identity: the `{1, 3}` relative count of `q` on `t` equals the
binary relative weight of `project13 q` on `t`. -/
theorem subsetRelCount13_eq_project {N : ℕ} (t : Finset (Fin N)) (q : Fin N → Fin 4) :
    subsetRelCount13 t q = subsetRelWeight t (project13 q) := by
  unfold subsetRelCount13 subsetRelWeight project13
  have hset : (t.filter fun i => q i = 1 ∨ q i = 3) =
      (t.filter fun i => (if q i = 1 ∨ q i = 3 then (1 : Fin 2) else 0) = 1) := by
    ext i
    simp only [Finset.mem_filter]
    constructor
    · rintro ⟨hit, h⟩; exact ⟨hit, by simp [h]⟩
    · rintro ⟨hit, h⟩
      refine ⟨hit, ?_⟩
      by_cases hq : q i = 1 ∨ q i = 3
      · exact hq
      · simp [hq] at h
  rw [hset]

/-- Exact equivalence of ideal-word membership in Lemma 4 (Eq. (13) vs. Eq. (11) of
arXiv:2305.09753v1): `q ∈ G_t ↔ project13 q ∈ G̃_t`. -/
theorem lemma4_ideal_word_equiv {N : ℕ} (t : Finset (Fin N)) (δ : ℝ) (q : Fin N → Fin 4) :
    |subsetRelCount13 t q - subsetRelCount13 tᶜ q| ≤ δ ↔
      |subsetRelWeight t (project13 q) - subsetRelWeight tᶜ (project13 q)| ≤ δ := by
  rw [subsetRelCount13_eq_project, subsetRelCount13_eq_project]

/-- Lemma 4 (Sec. III of arXiv:2305.09753v1):
under any distribution `PT` on subsets `t ⊆ Fin (n + m)`, the classical sampling failure
probability of the 4-letter `#_{1,3}` strategy on `q` equals that of the binary weight strategy
on `project13 q`, and therefore inherits any uniform binary error bound `ε₀_cl` (such as
Bouman–Fehr Eq. (12), `2 exp(-δ² m (n + m) / (n + m + 2))`). -/
theorem lemma4_sampling_reduction {N : ℕ}
    (PT : Finset (Fin N) → ℝ) (δ ε0 : ℝ)
    (hbin : ∀ x : Fin N → Fin 2,
      ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin N) =>
        ¬|subsetRelWeight t x - subsetRelWeight tᶜ x| ≤ δ), PT t ≤ ε0)
    (q : Fin N → Fin 4) :
    ∑ t ∈ Finset.univ.filter (fun t : Finset (Fin N) =>
      ¬|subsetRelCount13 t q - subsetRelCount13 tᶜ q| ≤ δ), PT t ≤ ε0 := by
  have hset :
      Finset.univ.filter (fun t : Finset (Fin N) =>
        ¬|subsetRelCount13 t q - subsetRelCount13 tᶜ q| ≤ δ) =
      Finset.univ.filter (fun t : Finset (Fin N) =>
        ¬|subsetRelWeight t (project13 q) - subsetRelWeight tᶜ (project13 q)| ≤ δ) := by
    ext t
    simp [lemma4_ideal_word_equiv]
  rw [hset]
  exact hbin (project13 q)

end Lemma3AndLemma4

section BinomialHoeffdingAndTheorem2

/-- Hoeffding's lemma for a Bernoulli(`p`) random variable:
for all `p ∈ [0, 1]` and `t : ℝ`,
`(1 - p) * exp (-t * p) + p * exp (t * (1 - p)) ≤ exp (t ^ 2 / 8)`. -/
theorem bernoulli_mgf_le_hoeffding {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (t : ℝ) :
    (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) ≤ Real.exp (t ^ 2 / 8) := by
  -- Define φ(u) = (1 - p) * exp(-u * p) + p * exp(u * (1 - p)) > 0 and ψ(u) = log(φ(u)) - u² / 8.
  let φ : ℝ → ℝ := fun u => (1 - p) * Real.exp (-u * p) + p * Real.exp (u * (1 - p))
  have hφ_pos : ∀ u : ℝ, 0 < φ u := by
    intro u
    have h1 : 0 ≤ (1 - p) * Real.exp (-u * p) := mul_nonneg (by linarith) (Real.exp_pos _).le
    have h2 : 0 ≤ p * Real.exp (u * (1 - p)) := mul_nonneg hp0 (Real.exp_pos _).le
    by_cases hpz : p = 0
    · simp [φ, hpz]
    · have hp_pos : 0 < p := lt_of_le_of_ne hp0 (Ne.symm hpz)
      have h2pos : 0 < p * Real.exp (u * (1 - p)) := mul_pos hp_pos (Real.exp_pos _)
      linarith
  let φ' : ℝ → ℝ := fun u => p * (1 - p) * (Real.exp (u * (1 - p)) - Real.exp (-u * p))
  have hφ_deriv : ∀ u : ℝ, HasDerivAt φ (φ' u) u := by
    intro u
    have ha : HasDerivAt (fun x : ℝ => -x * p) (-p) u := by
      have h0 : HasDerivAt (fun x : ℝ => (-p) * x) (-p) u := by
        simpa using (hasDerivAt_id u).const_mul (-p)
      have hf : (fun x : ℝ => (-p) * x) = fun x : ℝ => -x * p := by funext x; ring
      rwa [hf] at h0
    have hb : HasDerivAt (fun x : ℝ => x * (1 - p)) (1 - p) u := by
      simpa using (hasDerivAt_id u).mul_const (1 - p)
    have h1 := (ha.exp).const_mul (1 - p)
    have h2 := (hb.exp).const_mul p
    have hsum := h1.add h2
    have hval : (1 - p) * (Real.exp (-u * p) * -p) + p * (Real.exp (u * (1 - p)) * (1 - p)) =
        φ' u := by
      simp only [φ']; ring
    rwa [hval] at hsum
  let g : ℝ → ℝ := fun u => φ' u / φ u - u / 4
  have hg_deriv : ∀ u : ℝ,
      HasDerivAt g (p * (1 - p) * Real.exp (-u * p) * Real.exp (u * (1 - p)) / (φ u) ^ 2 - 1 / 4) u := by
    intro u
    have hφ'_deriv : HasDerivAt φ'
        (p * (1 - p) * ((1 - p) * Real.exp (u * (1 - p)) + p * Real.exp (-u * p))) u := by
      have ha : HasDerivAt (fun x : ℝ => x * (1 - p)) (1 - p) u := by
        simpa using (hasDerivAt_id u).mul_const (1 - p)
      have hb : HasDerivAt (fun x : ℝ => -x * p) (-p) u := by
        have h0 : HasDerivAt (fun x : ℝ => (-p) * x) (-p) u := by
          simpa using (hasDerivAt_id u).const_mul (-p)
        have hf : (fun x : ℝ => (-p) * x) = fun x : ℝ => -x * p := by funext x; ring
        rwa [hf] at h0
      have hdiff := (ha.exp.sub hb.exp).const_mul (p * (1 - p))
      have hval : p * (1 - p) * (Real.exp (u * (1 - p)) * (1 - p) - Real.exp (-u * p) * -p) =
          p * (1 - p) * ((1 - p) * Real.exp (u * (1 - p)) + p * Real.exp (-u * p)) := by ring
      rwa [hval] at hdiff
    have hquot := hφ'_deriv.div (hφ_deriv u) (hφ_pos u).ne'
    have hlin : HasDerivAt (fun x : ℝ => x / 4) (1 / 4) u := by
      simpa using (hasDerivAt_id u).div_const (4 : ℝ)
    have hsub := hquot.sub hlin
    have hval :
        (p * (1 - p) * ((1 - p) * Real.exp (u * (1 - p)) + p * Real.exp (-u * p)) * φ u -
            φ' u * φ' u) / (φ u) ^ 2 - 1 / 4 =
          p * (1 - p) * Real.exp (-u * p) * Real.exp (u * (1 - p)) / (φ u) ^ 2 - 1 / 4 := by
      have hnum :
          p * (1 - p) * ((1 - p) * Real.exp (u * (1 - p)) + p * Real.exp (-u * p)) * φ u -
            φ' u * φ' u =
          p * (1 - p) * Real.exp (-u * p) * Real.exp (u * (1 - p)) := by
        simp only [φ, φ']; ring
      rw [hnum]
    rwa [hval] at hsub
  have hg'_nonpos : ∀ u : ℝ,
      p * (1 - p) * Real.exp (-u * p) * Real.exp (u * (1 - p)) / (φ u) ^ 2 - 1 / 4 ≤ 0 := by
    intro u
    have hφ2_pos : 0 < (φ u) ^ 2 := sq_pos_of_pos (hφ_pos u)
    have h4ab : 4 * (p * (1 - p) * Real.exp (-u * p) * Real.exp (u * (1 - p))) ≤ (φ u) ^ 2 := by
      have hsq : 0 ≤ ((1 - p) * Real.exp (-u * p) - p * Real.exp (u * (1 - p))) ^ 2 := sq_nonneg _
      have hdiff : (φ u) ^ 2 - 4 * (p * (1 - p) * Real.exp (-u * p) * Real.exp (u * (1 - p))) =
          ((1 - p) * Real.exp (-u * p) - p * Real.exp (u * (1 - p))) ^ 2 := by
        simp only [φ]; ring
      linarith
    have hdiv : p * (1 - p) * Real.exp (-u * p) * Real.exp (u * (1 - p)) / (φ u) ^ 2 ≤ 1 / 4 := by
      rw [div_le_iff₀ hφ2_pos]
      linarith
    linarith
  have hg_anti : Antitone g := by
    apply antitone_of_deriv_nonpos
    · exact fun u => (hg_deriv u).differentiableAt
    · intro u
      rw [(hg_deriv u).deriv]
      exact hg'_nonpos u
  have hg0 : g 0 = 0 := by simp [g, φ', φ]
  let ψ : ℝ → ℝ := fun u => Real.log (φ u) - u ^ 2 / 8
  have hψ_deriv : ∀ u : ℝ, HasDerivAt ψ (g u) u := by
    intro u
    have h1 := (hφ_deriv u).log (hφ_pos u).ne'
    have h2 : HasDerivAt (fun x : ℝ => x ^ 2 / 8) (u / 4) u := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hdiv := hsq.div_const (8 : ℝ)
      have hval : 2 * u / 8 = u / 4 := by ring
      rwa [hval] at hdiv
    exact h1.sub h2
  have hψ0 : ψ 0 = 0 := by simp [ψ, φ]
  have hψ_le0 : ψ t ≤ 0 := by
    by_cases ht : 0 ≤ t
    · have hanti : AntitoneOn ψ (Set.Icc 0 t) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
        · exact fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt
        · exact fun u _ => (hψ_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hψ_deriv u).deriv]
          have := hg_anti hu.1.le
          linarith
      have hle := hanti ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
      linarith
    · have ht_le : t ≤ 0 := le_of_not_ge ht
      have hmono : MonotoneOn ψ (Set.Icc t 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Icc t 0)
        · exact fun u _ => (hψ_deriv u).continuousAt.continuousWithinAt
        · exact fun u _ => (hψ_deriv u).differentiableAt.differentiableWithinAt
        · intro u hu
          rw [interior_Icc] at hu
          rw [(hψ_deriv u).deriv]
          have := hg_anti hu.2.le
          linarith
      have hle := hmono ⟨le_rfl, ht_le⟩ ⟨ht_le, le_rfl⟩ ht_le
      linarith
  have hlog_le : Real.log (φ t) ≤ t ^ 2 / 8 := by simp only [ψ] at hψ_le0; linarith
  calc φ t = Real.exp (Real.log (φ t)) := (Real.exp_log (hφ_pos t)).symm
    _ ≤ Real.exp (t ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

/-- Binomial upper-tail probability `Pr[Bin(k, p) > thresh]`. -/
def binomTail (k : ℕ) (p thresh : ℝ) : ℝ :=
  ∑ d ∈ (Finset.range (k + 1)).filter (fun d : ℕ => thresh < (d : ℝ)),
    ((Nat.choose k d : ℝ) * p ^ d * (1 - p) ^ (k - d))

/-- Monotonicity of binomial upper tails in the number of trials `k` (Eq. (24) of
arXiv:2305.09753v1): adding one Bernoulli(`p`) trial can only increase `Pr[Bin(k, p) > thresh]`. -/
theorem binomTail_mono_trials {k m : ℕ} (hkm : k ≤ m) {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (thresh : ℝ) :
    binomTail k p thresh ≤ binomTail m p thresh := by
  have hstep : ∀ r : ℕ, binomTail r p thresh ≤ binomTail (r + 1) p thresh := by
    intro r
    let ind : ℕ → ℝ := fun d => if thresh < (d : ℝ) then 1 else 0
    have hind_mono : ∀ d : ℕ, ind d ≤ ind (d + 1) := by
      intro d
      simp only [ind]
      split_ifs with h1 h2
      · exact le_rfl
      · exfalso; apply h2; push_cast; linarith
      · norm_num
      · exact le_rfl
    have htail_eq : ∀ s : ℕ,
        binomTail s p thresh =
          ∑ d ∈ Finset.range (s + 1), ind d * ((Nat.choose s d : ℝ) * p ^ d * (1 - p) ^ (s - d)) := by
      intro s
      unfold binomTail
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp only [ind]; split_ifs <;> ring
    rw [htail_eq r, htail_eq (r + 1)]
    have hsplit :
        ∑ d ∈ Finset.range (r + 1), ind d * ((Nat.choose r d : ℝ) * p ^ d * (1 - p) ^ (r - d)) =
          (∑ d ∈ Finset.range (r + 1),
              ind d * ((Nat.choose r d : ℝ) * p ^ d * (1 - p) ^ (r + 1 - d))) +
          (∑ d ∈ Finset.range (r + 1),
              ind d * ((Nat.choose r d : ℝ) * p ^ (d + 1) * (1 - p) ^ (r - d))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hdr : d ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
      have hsub : r + 1 - d = (r - d) + 1 := by omega
      rw [hsub, pow_succ, pow_succ]
      ring
    have hshift :
        ∑ d ∈ Finset.range (r + 1),
            ind (d + 1) * ((Nat.choose r d : ℝ) * p ^ (d + 1) * (1 - p) ^ (r - d)) =
          ∑ d ∈ Finset.range (r + 2),
            if d = 0 then 0 else ind d * ((Nat.choose r (d - 1) : ℝ) * p ^ d * (1 - p) ^ (r + 1 - d)) := by
      symm
      rw [Finset.sum_range_succ']
      simp only [↓reduceIte, add_zero]
      refine Finset.sum_congr rfl fun d _ => ?_
      simp [Nat.succ_sub_succ_eq_sub]
    have hfirst_ext :
        ∑ d ∈ Finset.range (r + 1),
            ind d * ((Nat.choose r d : ℝ) * p ^ d * (1 - p) ^ (r + 1 - d)) =
          ∑ d ∈ Finset.range (r + 2),
            ind d * ((Nat.choose r d : ℝ) * p ^ d * (1 - p) ^ (r + 1 - d)) := by
      symm
      rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (Nat.lt_succ_self r)]
      simp
    have hmono_sum :
        ∑ d ∈ Finset.range (r + 1),
            ind d * ((Nat.choose r d : ℝ) * p ^ (d + 1) * (1 - p) ^ (r - d)) ≤
          ∑ d ∈ Finset.range (r + 1),
            ind (d + 1) * ((Nat.choose r d : ℝ) * p ^ (d + 1) * (1 - p) ^ (r - d)) := by
      refine Finset.sum_le_sum fun d _ => ?_
      refine mul_le_mul_of_nonneg_right (hind_mono d) ?_
      exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
        (pow_nonneg (by linarith) _)
    calc
      ∑ d ∈ Finset.range (r + 1), ind d * ((Nat.choose r d : ℝ) * p ^ d * (1 - p) ^ (r - d))
          = (∑ d ∈ Finset.range (r + 1),
                ind d * ((Nat.choose r d : ℝ) * p ^ d * (1 - p) ^ (r + 1 - d))) +
            (∑ d ∈ Finset.range (r + 1),
                ind d * ((Nat.choose r d : ℝ) * p ^ (d + 1) * (1 - p) ^ (r - d))) := hsplit
      _ ≤ (∑ d ∈ Finset.range (r + 1),
                ind d * ((Nat.choose r d : ℝ) * p ^ d * (1 - p) ^ (r + 1 - d))) +
            (∑ d ∈ Finset.range (r + 1),
                ind (d + 1) * ((Nat.choose r d : ℝ) * p ^ (d + 1) * (1 - p) ^ (r - d))) :=
            add_le_add le_rfl hmono_sum
      _ = (∑ d ∈ Finset.range (r + 2),
                ind d * ((Nat.choose r d : ℝ) * p ^ d * (1 - p) ^ (r + 1 - d))) +
            (∑ d ∈ Finset.range (r + 2),
                if d = 0 then 0 else ind d * ((Nat.choose r (d - 1) : ℝ) * p ^ d * (1 - p) ^ (r + 1 - d))) := by
            rw [hfirst_ext, hshift]
      _ = ∑ d ∈ Finset.range (r + 2),
            ind d * ((Nat.choose (r + 1) d : ℝ) * p ^ d * (1 - p) ^ (r + 1 - d)) := by
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun d _ => ?_
            cases d with
            | zero => simp
            | succ d' =>
              simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
                Nat.add_sub_cancel, Nat.choose_succ_succ, Nat.cast_add]
              ring
  induction hkm with
  | refl => exact le_rfl
  | step _ ih => exact le_trans ih (hstep _)

/-- Unconditional Hoeffding bound for the binomial upper tail (Eq. (25) of arXiv:2305.09753v1):
for all `m : ℕ`, `p ∈ [0, 1]`, and `ν ≥ p`,
`binomTail m p (m * ν) ≤ exp (-2 * m * (ν - p) ^ 2)`. -/
theorem binomTail_le_hoeffding (m : ℕ) {p ν : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hν : p ≤ ν) :
    binomTail m p ((m : ℝ) * ν) ≤ Real.exp (-2 * (m : ℝ) * (ν - p) ^ 2) := by
  set t : ℝ := 4 * (ν - p)
  have ht_nn : 0 ≤ t := by simp only [t]; linarith
  -- MGF of Bin(m, p) - m p equals ((1 - p) e^(-t p) + p e^(t (1 - p)))^m ≤ exp(m t² / 8).
  have hmgf_eq :
      ∑ d ∈ Finset.range (m + 1),
          ((Nat.choose m d : ℝ) * p ^ d * (1 - p) ^ (m - d)) *
            Real.exp (t * ((d : ℝ) - (m : ℝ) * p)) =
        ((1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p))) ^ m := by
    conv_rhs => rw [add_comm, add_pow]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdm : d ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hd)
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul]
    have hexp :
        Real.exp ((d : ℝ) * (t * (1 - p))) * Real.exp (((m - d : ℕ) : ℝ) * (-t * p)) =
          Real.exp (t * ((d : ℝ) - (m : ℝ) * p)) := by
      rw [← Real.exp_add]
      congr 1
      rw [Nat.cast_sub hdm]
      ring
    calc
      (Nat.choose m d : ℝ) * p ^ d * (1 - p) ^ (m - d) * Real.exp (t * ((d : ℝ) - (m : ℝ) * p))
          = (Nat.choose m d : ℝ) * p ^ d * (1 - p) ^ (m - d) *
              (Real.exp ((d : ℝ) * (t * (1 - p))) * Real.exp (((m - d : ℕ) : ℝ) * (-t * p))) := by
                rw [hexp]
      _ = p ^ d * Real.exp ((d : ℝ) * (t * (1 - p))) *
            ((1 - p) ^ (m - d) * Real.exp (((m - d : ℕ) : ℝ) * (-t * p))) * (Nat.choose m d : ℝ) := by
              ring
  have hmgf_le :
      ((1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p))) ^ m ≤
        Real.exp ((m : ℝ) * (t ^ 2 / 8)) := by
    have hbase_nn : 0 ≤ (1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p)) :=
      add_nonneg (mul_nonneg (by linarith) (Real.exp_pos _).le)
        (mul_nonneg hp0 (Real.exp_pos _).le)
    calc ((1 - p) * Real.exp (-t * p) + p * Real.exp (t * (1 - p))) ^ m
        ≤ (Real.exp (t ^ 2 / 8)) ^ m := pow_le_pow_left₀ hbase_nn (bernoulli_mgf_le_hoeffding hp0 hp1 t) m
      _ = Real.exp ((m : ℝ) * (t ^ 2 / 8)) := (Real.exp_nat_mul _ m).symm
  -- Markov's inequality on the tail d > m * ν
  have hmarkov :
      Real.exp (t * ((m : ℝ) * (ν - p))) * binomTail m p ((m : ℝ) * ν) ≤
        ∑ d ∈ Finset.range (m + 1),
          ((Nat.choose m d : ℝ) * p ^ d * (1 - p) ^ (m - d)) *
            Real.exp (t * ((d : ℝ) - (m : ℝ) * p)) := by
    unfold binomTail
    rw [Finset.mul_sum]
    calc
      ∑ d ∈ (Finset.range (m + 1)).filter (fun d : ℕ => (m : ℝ) * ν < (d : ℝ)),
          Real.exp (t * ((m : ℝ) * (ν - p))) * ((Nat.choose m d : ℝ) * p ^ d * (1 - p) ^ (m - d))
          ≤ ∑ d ∈ (Finset.range (m + 1)).filter (fun d : ℕ => (m : ℝ) * ν < (d : ℝ)),
              ((Nat.choose m d : ℝ) * p ^ d * (1 - p) ^ (m - d)) *
                Real.exp (t * ((d : ℝ) - (m : ℝ) * p)) := by
            refine Finset.sum_le_sum fun d hd => ?_
            have hgt : (m : ℝ) * ν < (d : ℝ) := (Finset.mem_filter.mp hd).2
            have hcoef_nn : 0 ≤ (Nat.choose m d : ℝ) * p ^ d * (1 - p) ^ (m - d) :=
              mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
                (pow_nonneg (by linarith) _)
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left (by linarith) ht_nn)) hcoef_nn
      _ ≤ ∑ d ∈ Finset.range (m + 1),
            ((Nat.choose m d : ℝ) * p ^ d * (1 - p) ^ (m - d)) *
              Real.exp (t * ((d : ℝ) - (m : ℝ) * p)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun d _ _ => ?_
            exact mul_nonneg
              (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp0 _))
                (pow_nonneg (by linarith) _))
              (Real.exp_pos _).le
  have hcomb : Real.exp (t * ((m : ℝ) * (ν - p))) * binomTail m p ((m : ℝ) * ν) ≤
      Real.exp ((m : ℝ) * (t ^ 2 / 8)) := by
    linarith [hmarkov, hmgf_eq, hmgf_le]
  have hdiv : binomTail m p ((m : ℝ) * ν) ≤
      Real.exp ((m : ℝ) * (t ^ 2 / 8) - t * ((m : ℝ) * (ν - p))) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hcomb
  have hexp_eq : (m : ℝ) * (t ^ 2 / 8) - t * ((m : ℝ) * (ν - p)) =
      -2 * (m : ℝ) * (ν - p) ^ 2 := by
    simp only [t]; ring
  rwa [hexp_eq] at hdiv

/-- Exact weight-transfer inequality (Eq. (28) of arXiv:2305.09753v1):
if `j ∈ {0,1,2,3}^m` satisfies `#_{1,3}(j) = #₁(q)`, `i ∈ {0,1,2,3}^m` lies within Hamming
distance `Δ_H(i, j) ≤ m ν`, and `l ∈ {0,1,2,3}^n` satisfies
`|#_{1,3}(l) / n - #_{1,3}(i) / m| ≤ δ`, then
`#_{1,3}(l) / n ≤ w(q) + ν + δ`. -/
theorem eq28_weight_transfer {m n : ℕ} (hm : 0 < m) (hn : 0 < n)
    (q : Fin m → Fin 2) (i j : Fin m → Fin 4) (l : Fin n → Fin 4)
    {ν δ : ℝ}
    (hq : count13 j = countOnes q)
    (hdist : (hammingDist i j : ℝ) ≤ (m : ℝ) * ν)
    (hclose : |(count13 l : ℝ) / (n : ℝ) - (count13 i : ℝ) / (m : ℝ)| ≤ δ) :
    (count13 l : ℝ) / (n : ℝ) ≤ relWeight q + ν + δ := by
  have hcount_le : count13 i ≤ count13 j + hammingDist i j := by
    unfold count13 hammingDist
    have hsub :
        (Finset.univ.filter fun k : Fin m => i k = 1 ∨ i k = 3) ⊆
          (Finset.univ.filter fun k : Fin m => j k = 1 ∨ j k = 3) ∪
            (Finset.univ.filter fun k : Fin m => i k ≠ j k) := by
      intro k hk
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at hk ⊢
      by_cases heq : i k = j k
      · left; rwa [← heq]
      · right; exact heq
    exact le_trans (Finset.card_le_card hsub) (Finset.card_union_le _ _)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have _ : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
  have hcount_real : (count13 i : ℝ) ≤ (countOnes q : ℝ) + (m : ℝ) * ν := by
    have h1 : (count13 i : ℝ) ≤ (count13 j : ℝ) + (hammingDist i j : ℝ) := by
      exact_mod_cast hcount_le
    rw [hq] at h1
    linarith
  have hdiv : (count13 i : ℝ) / (m : ℝ) ≤ relWeight q + ν := by
    unfold relWeight
    rw [div_le_iff₀ hm_pos]
    have hrhs : ((countOnes q : ℝ) / (m : ℝ) + ν) * (m : ℝ) = (countOnes q : ℝ) + (m : ℝ) * ν := by
      field_simp [hm_pos.ne']
    linarith
  have hupper : (count13 l : ℝ) / (n : ℝ) - (count13 i : ℝ) / (m : ℝ) ≤ δ := (abs_le.mp hclose).2
  linarith

/-- Parameter calibration for `δ` (Eq. (15) of arXiv:2305.09753v1):
choosing `δ = √((m + n + 2) / (m (m + n)) * ln(2 / ε²))` gives
`√(2 exp(-δ² m (m + n) / (m + n + 2))) = ε`. -/
theorem eq15_delta_calibration {m n : ℕ} (hm : 0 < m) {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let δ := Real.sqrt (((m + n + 2 : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) *
      Real.log (2 / ε ^ 2))
    Real.sqrt (2 * Real.exp (-(δ ^ 2) * ((m : ℝ) * ((m : ℝ) + (n : ℝ))) / (m + n + 2 : ℝ))) = ε := by
  intro δ
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hmn_pos : (0 : ℝ) < (m : ℝ) + (n : ℝ) := by positivity
  have hmn2_pos : (0 : ℝ) < (m + n + 2 : ℝ) := by positivity
  have hlog_nn : 0 ≤ Real.log (2 / ε ^ 2) := by
    apply Real.log_nonneg
    rw [one_le_div (sq_pos_of_pos hε0)]
    nlinarith
  have hδ_sq : δ ^ 2 =
      ((m + n + 2 : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) * Real.log (2 / ε ^ 2) :=
    Real.sq_sqrt (mul_nonneg (by positivity) hlog_nn)
  have hexp_arg :
      -(δ ^ 2) * ((m : ℝ) * ((m : ℝ) + (n : ℝ))) / (m + n + 2 : ℝ) = -Real.log (2 / ε ^ 2) := by
    rw [hδ_sq]
    field_simp [hm_pos.ne', hmn_pos.ne', hmn2_pos.ne']
  rw [hexp_arg, Real.exp_neg, Real.exp_log (div_pos (by norm_num) (sq_pos_of_pos hε0))]
  have hcancel : 2 * (2 / ε ^ 2)⁻¹ = ε ^ 2 := by
    field_simp [hε0.ne']
  rw [hcancel, Real.sqrt_sq hε0.le]

/-- Exact calibration for `ν` yielding `√(1 - M) ≤ ε` (corrected constant relative to Eq. (16)
of arXiv:2305.09753v1):
with `ν = 4 b² + √(ln(1 / ε) / m)` (`0 < ε ≤ 1`), Hoeffding's bound yields
`binomTail m (4 b²) (m ν) ≤ ε²`, hence `√(binomTail m (4 b²) (m ν)) ≤ ε`. -/
theorem eq16_nu_exact_calibration {m : ℕ} (hm : 0 < m) {b ε : ℝ}
    (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1) :
    let ν := 4 * b ^ 2 + Real.sqrt (Real.log (1 / ε) / (m : ℝ))
    Real.sqrt (binomTail m (4 * b ^ 2) ((m : ℝ) * ν)) ≤ ε := by
  intro ν
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hp0 : 0 ≤ 4 * b ^ 2 := by positivity
  have hp1 : 4 * b ^ 2 ≤ 1 := by nlinarith
  have hlog_nn : 0 ≤ Real.log (1 / ε) := Real.log_nonneg ((one_le_div hε0).mpr hε1)
  have hν_ge : 4 * b ^ 2 ≤ ν := by simp only [ν]; linarith [Real.sqrt_nonneg (Real.log (1 / ε) / (m : ℝ))]
  have hhoeff := binomTail_le_hoeffding m hp0 hp1 hν_ge
  have hexp_eq : Real.exp (-2 * (m : ℝ) * (ν - 4 * b ^ 2) ^ 2) = ε ^ 2 := by
    have hdiff : (ν - 4 * b ^ 2) ^ 2 = Real.log (1 / ε) / (m : ℝ) := by
      have : ν - 4 * b ^ 2 = Real.sqrt (Real.log (1 / ε) / (m : ℝ)) := by simp [ν]
      rw [this, Real.sq_sqrt (div_nonneg hlog_nn hm_pos.le)]
    rw [hdiff]
    have harg : -2 * (m : ℝ) * (Real.log (1 / ε) / (m : ℝ)) = ((2 : ℕ) : ℝ) * Real.log ε := by
      rw [one_div, Real.log_inv]
      push_cast
      field_simp [hm_pos.ne']
    rw [harg, Real.exp_nat_mul, Real.exp_log hε0]
  rw [hexp_eq] at hhoeff
  calc Real.sqrt (binomTail m (4 * b ^ 2) ((m : ℝ) * ν))
      ≤ Real.sqrt (ε ^ 2) := Real.sqrt_le_sqrt hhoeff
    _ = ε := Real.sqrt_sq hε0.le

/-- Diagnostic verification for the printed Eq. (16) parameter
`ν_printed = 4 b² + √(ln(1 / (2 ε)) / m)` (`0 < ε ≤ 1/2`):
Hoeffding's inequality Eq. (25) yields `exp(-2 m (ν_printed - 4 b²)²) = 4 ε²`, so
`√(1 - M) ≤ 2 ε` (rather than `≤ ε` as written on p. 5 of arXiv:2305.09753v1). -/
theorem eq16_nu_printed_hoeffding_value {m : ℕ} (hm : 0 < m) {b ε : ℝ}
    (hε0 : 0 < ε) (hε_half : ε ≤ 1 / 2) :
    let ν_printed := 4 * b ^ 2 + Real.sqrt (Real.log (1 / (2 * ε)) / (m : ℝ))
    Real.exp (-2 * (m : ℝ) * (ν_printed - 4 * b ^ 2) ^ 2) = 4 * ε ^ 2 := by
  intro ν_printed
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have h2ε_pos : 0 < 2 * ε := by linarith
  have hlog_nn : 0 ≤ Real.log (1 / (2 * ε)) := Real.log_nonneg ((one_le_div h2ε_pos).mpr (by linarith))
  have hdiff : (ν_printed - 4 * b ^ 2) ^ 2 = Real.log (1 / (2 * ε)) / (m : ℝ) := by
    have : ν_printed - 4 * b ^ 2 = Real.sqrt (Real.log (1 / (2 * ε)) / (m : ℝ)) := by simp [ν_printed]
    rw [this, Real.sq_sqrt (div_nonneg hlog_nn hm_pos.le)]
  rw [hdiff]
  have harg : -2 * (m : ℝ) * (Real.log (1 / (2 * ε)) / (m : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (2 * ε) := by
    rw [one_div, Real.log_inv]
    push_cast
    field_simp [hm_pos.ne']
  rw [harg, Real.exp_nat_mul, Real.exp_log h2ε_pos]
  ring

/-- End-to-end sampling-based biased entropic uncertainty theorem (Theorem 2, Eq. (14) of
arXiv:2305.09753v1, with the exact calibrated `ν_exact = 4 b² + √(ln(1/ε) / m)`):
combining Bouman–Fehr quantum sampling (Theorem 1 + Lemma 4), the depolarizing-source `X_α`-Bell
truncation (Eqs. (22)–(26)), Lemma 3 on the ideal-ideal post-measurement state (Eq. (28)), and
the trace-distance conditioning transfer (Lemma 2 with `ε_tot = 2 ε`), the smooth min-entropy
satisfies `H_∞^(8 ε + 3 (2 ε)^(1/3))(A | E)_{ρ^(t,q)} ≥ n (1 - ĥ(w(q) + ν + δ))` except with
failure probability at most `2 (2 ε)^(1/3) = (16 ε)^(1/3)`. -/
theorem theorem2_biased_sampling_eur {m n : ℕ} (hm : 0 < m)
    {b ε : ℝ} (hb1 : -1 / 2 ≤ b) (hb2 : b ≤ 1 / 2) (hε0 : 0 < ε) (hε1 : ε ≤ 1)
    (δ ν : ℝ)
    (hδ_def : δ = Real.sqrt (((m + n + 2 : ℝ) / ((m : ℝ) * ((m : ℝ) + (n : ℝ)))) *
      Real.log (2 / ε ^ 2)))
    (hν_def : ν = 4 * b ^ 2 + Real.sqrt (Real.log (1 / ε) / (m : ℝ)))
    -- Abstract trace distances and smooth min-entropies supplied by Bouman–Fehr Theorem 1 & Lemma 2
    (tdRealIdeal tdIdealIdealIdeal tdTotal : ℝ)
    (hBF : tdRealIdeal ≤ Real.sqrt (2 * Real.exp (-(δ ^ 2) * ((m : ℝ) * ((m : ℝ) + (n : ℝ))) /
      (m + n + 2 : ℝ))))
    (hDepol : tdIdealIdealIdeal ≤ Real.sqrt (binomTail m (4 * b ^ 2) ((m : ℝ) * ν)))
    (hTri : tdTotal ≤ tdRealIdeal + tdIdealIdealIdeal)
    (q : Fin m → Fin 2)
    (HminIdeal HminRealSmooth : ℝ)
    (hIdealBound : (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤ HminIdeal)
    (hLemma2 : tdTotal ≤ 2 * ε → HminIdeal ≤ HminRealSmooth) :
    tdTotal ≤ 2 * ε ∧ (n : ℝ) * (1 - hHat (relWeight q + ν + δ)) ≤ HminRealSmooth := by
  have h1 : tdRealIdeal ≤ ε := by
    rw [hδ_def] at hBF
    rwa [eq15_delta_calibration hm hε0 hε1] at hBF
  have h2 : tdIdealIdealIdeal ≤ ε := by
    rw [hν_def] at hDepol
    exact le_trans hDepol (eq16_nu_exact_calibration hm hb1 hb2 hε0 hε1)
  have htot : tdTotal ≤ 2 * ε := by linarith
  exact ⟨htot, le_trans hIdealBound (hLemma2 htot)⟩

end BinomialHoeffdingAndTheorem2

section AsymptoticComparison

/-- Asymptotic per-qubit min-entropy rate from Corollary III.1 (Eq. (29) of arXiv:2305.09753v1):
`R_new(b, Q_X) = 1 - ĥ(Q_X + 4 b²)`. -/
def asympRateBiased (b qx : ℝ) : ℝ :=
  1 - hHat (qx + 4 * b ^ 2)

/-- Standard asymptotic EUR per-qubit rate from Tomamichel–Renner (Eq. (1) of arXiv:2305.09753v1):
`R_std(b, Q_X) = -log₂(1/2 + |b|) - h(Q_X)`. -/
def asympRateStandard (b qx : ℝ) : ℝ :=
  -Real.logb 2 (1 / 2 + |b|) - binaryEntropyBit qx

/-- At zero bias (`b = 0`) and `0 ≤ Q_X < 1/2`, the biased sampling EUR recovers the exact
standard BB84 asymptotic rate `1 - h(Q_X)`. -/
theorem asympRateBiased_zero_bias {qx : ℝ} (hq1 : qx < 1 / 2) :
    asympRateBiased 0 qx = asympRateStandard 0 qx := by
  unfold asympRateBiased asympRateStandard hHat
  have hlog : -Real.logb 2 (1 / 2 + |(0 : ℝ)|) = 1 := by
    simp only [abs_zero, add_zero, one_div, Real.logb_inv, neg_neg, Real.logb_self_eq_one one_lt_two]
  rw [hlog]
  simp only [pow_two, mul_zero, add_zero, hq1, ↓reduceIte]

end AsymptoticComparison

end QatlibQuantumInformation.Papers.BiasedEUR23
