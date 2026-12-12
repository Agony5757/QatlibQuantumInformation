module

public import QatlibQuantumInformation.Papers.AntiCommEUR08.AntiCommutingEUR
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Data.ZMod.Basic

/-!
# Entropic Uncertainty Relations and the Stabilizer Formalism

Formalization of Sönke Niekamp, Matthias Kleinmann, and Otfried Gühne,
*"Entropic uncertainty relations and the stabilizer formalism"*,
arXiv:1103.2316v2 (J. Math. Phys. 53, 012202, 2012).

## Main results formalized

* **Section III & Appendix A (Tightness of Maassen–Uffink for Stabilizer Bases)**:
  - `lemma1_maassen_uffink_tight_two_valued` (**Lemma 1**, Eqs. (8)–(9)): if every overlap
    squared `p_i = |⟨a_i | b_{j₀}⟩|²` lies in `{0, r²}` (`0 < r`), then the base-2 Shannon entropy
    equals `-log₂(r²)`, attaining the Maassen–Uffink lower bound Eq. (6) for any basis state.
  - Concrete `n`-qubit Pauli operators `pauliStrMat` on `Fin n → Fin 2`, symplectic inner product
    `sympInner`, stabilizer groups `StabilizerGroup n`, and stabilizer projectors `stabProj`
    (Eq. (A1)).
  - `appendixA_stabProj_overlap_eqA2` (**Appendix A, Eq. (A2)**) and
    `theorem2_stabilizer_maassen_uffink_tight` (**Theorem 2**): for any two `n`-qubit stabilizer
    groups `S, T`, `Tr(|S⟩⟨S| |T⟩⟨T|) ∈ {0, |S ∩ T| / 2^n}`, independent of sign flips defining
    the remaining basis states; hence Lemma 1 applies and Maassen–Uffink is tight for every pair
    of stabilizer bases.
* **Section IV (Several Dichotomic Anticommuting Observables & Tsallis Entropy)**:
  - `lemma4_meta_ur_eq10` (**Lemma 4**, Eq. (10)) and `lemma5_state_realizability` (**Lemma 5**):
    exact Bloch-ball characterization of expectation vectors of `L` pairwise anticommuting
    ±1-observables (connecting to `AntiCommEUR08`).
  - `theorem6_concave_eur_eq12` (**Theorem 6**, Eq. (12)): for any entropy function `S̃` concave on
    `[0, 1]` with `S̃(1) = 0`, `min_ρ (1/L) ∑_k S̃(⟨A_k⟩²) = ((L - 1) / L) * S̃(0)`, attained by an
    explicit Bloch state when `2 ≤ L`.
  - `lemma7_tsallis_concavity_eq13_16` (**Lemma 7**, Eqs. (13)–(16)): for the binary Tsallis
    entropy `tsallisOfSq q x = (1 - ((1+√x)/2)^q - ((1-√x)/2)^q) / (q - 1)`, exact linearity at
    `q = 2, 3`, concavity on `[0, 1]` for `1 < q ≤ 2` and `3 ≤ q`, and convexity on `[0, 1]` for
    `2 < q < 3`, together with the resulting tight Tsallis EUR `theorem6_tsallis_eur`.
* **Section V (Uncertainty Relation for Stabilizing Operators)**:
  - `marriage_theorem_finset` (Hall's Marriage Theorem for finite bipartite graphs).
  - `lemma8_anticomm_half` (**Lemma 8**): any Pauli string anticommuting with one element of an
    `n`-qubit stabilizer group `S` anticommutes with exactly half (`2^(n-1)`) of `S`.
  - `lemma9_symmetric_diff_matching` (**Lemma 9**): the symmetric difference `M = (S \ T) ∪ (T \ S)`
    of any two stabilizer groups partitions into `|S \ T|` anticommuting pairs.
  - `theorem10_stabilizing_operators_eur_eq19` (**Theorem 10**, Eqs. (19)–(21)): for any concave
    entropy `S̃` with `S̃(1) = 0`, `(1/|M|) ∑_{A ∈ M} S̃(⟨A⟩²) ≥ (1/2) S̃(0)`, attained by the
    stabilizer states `ρ_T` and `ρ_S`.
* **Appendix B (Graph-State Basis Overlap Recurrence)**:
  - `graphOverlap` (Eq. (B3)) and `appendixB_recurrence_eqB5` (Eq. (B5)).
  - `appendixB_odd_never_maximally_strong`: for odd `n`, `graphOverlap n y A` is a rational
    multiple of `2^(-n)` and can never equal `±2^(-n/2)`, so graph-state Maassen–Uffink bounds
    are never maximally strong for odd `n`.
  - `appendixB_complete_graph_even_eqB6` (Eq. (B6)): for even `n = 2m`, the complete graph `K_{2m}`
    satisfies `|graphOverlap (2m) y K_{2m}| = 2^(-m) = 2^(-n/2)` for all `y`, achieving maximal
    incompatibility.
-/

@[expose] public section

set_option autoImplicit false

open scoped Matrix ComplexOrder BigOperators
open QatlibQuantumInformation.Papers.AntiCommEUR08

namespace QatlibQuantumInformation.Papers.StabilizerEUR12

/-! ## Section III: Lemma 1 — Maassen–Uffink Tightness for Two-Valued Overlaps -/

section Lemma1

/-- Base-2 Shannon entropy of a finite real-valued probability distribution (Eq. (1)). -/
noncomputable def shannonEntropy2 {ι : Type*} [Fintype ι] (p : ι → ℝ) : ℝ :=
  - ∑ i : ι, if p i = 0 then 0 else p i * Real.logb 2 (p i)

/-- **Lemma 1 (Sec. III, Eqs. (8)–(9))**:
If a probability distribution `p : ι → ℝ` (`∑ i, p i = 1`) takes only values in `{0, c}` with
`0 < c`, then `shannonEntropy2 p = -Real.logb 2 c`. In particular, for two bases with
`|⟨a_i | b_j⟩| ∈ {0, r}` (`0 < r`), any basis state `|b_{j₀}⟩` gives `S^S(A | b_{j₀}) = -2 log₂ r`
and `S^S(B | b_{j₀}) = 0`, attaining the Maassen–Uffink bound Eq. (6) tightly. -/
theorem lemma1_maassen_uffink_tight_two_valued {ι : Type*} [Fintype ι]
    (p : ι → ℝ) (c : ℝ) (hsum : ∑ i : ι, p i = 1) (hvals : ∀ i : ι, p i = 0 ∨ p i = c) :
    shannonEntropy2 p = -Real.logb 2 c := by
  unfold shannonEntropy2
  have hterm : ∀ i : ι,
      (if p i = 0 then (0 : ℝ) else p i * Real.logb 2 (p i)) = p i * Real.logb 2 c := by
    intro i
    rcases hvals i with h0 | hc
    · simp [h0]
    · by_cases hc0 : c = 0
      · subst hc0; simp [hc]
      · simp [hc, hc0]
  simp_rw [hterm, ← Finset.sum_mul, hsum, one_mul]

/-- Corollary of Lemma 1 for basis overlap parameter `r > 0` (`c = r²`):
`(1/2) * (S^S(A | b_{j₀}) + 0) = -log₂ r`. -/
theorem lemma1_maassen_uffink_average_eq {ι : Type*} [Fintype ι]
    (p : ι → ℝ) {r : ℝ} (_hr : 0 < r) (hsum : ∑ i : ι, p i = 1)
    (hvals : ∀ i : ι, p i = 0 ∨ p i = r ^ 2) :
    (1 / 2 : ℝ) * (shannonEntropy2 p + 0) = -Real.logb 2 r := by
  rw [add_zero, lemma1_maassen_uffink_tight_two_valued p (r ^ 2) hsum hvals,
    Real.logb_pow]
  norm_num
  ring

end Lemma1

/-! ## Concrete `n`-Qubit Pauli Algebra and Stabilizer Groups (Sec. III & Appendix A) -/

section StabilizerFormalism

/-- Single-qubit Pauli matrices indexed by `Fin 4`: `0 ↦ I`, `1 ↦ X`, `2 ↦ Y`, `3 ↦ Z`. -/
def pauli1 : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => pauliXMat
  | ⟨2, _⟩ => pauliYMat
  | ⟨3, _⟩ => pauliZMat

/-- Group multiplication (bitwise XOR) on unsigned single-qubit Pauli labels `Fin 4`. -/
def pauliXor (a b : Fin 4) : Fin 4 :=
  match a.val, b.val with
  | 0, _ => b
  | _, 0 => a
  | 1, 1 => 0
  | 1, 2 => 3
  | 1, 3 => 2
  | 2, 1 => 3
  | 2, 2 => 0
  | 2, 3 => 1
  | 3, 1 => 2
  | 3, 2 => 1
  | _, _ => 0

/-- Exact phase factor `pauliPhase1 a b ∈ {±1, ±i}` satisfying
`pauli1 a * pauli1 b = pauliPhase1 a b • pauli1 (pauliXor a b)`. -/
def pauliPhase1 (a b : Fin 4) : ℂ :=
  match a.val, b.val with
  | 1, 2 => Complex.I
  | 2, 1 => -Complex.I
  | 2, 3 => Complex.I
  | 3, 2 => -Complex.I
  | 3, 1 => Complex.I
  | 1, 3 => -Complex.I
  | _, _ => 1

/-- Single-qubit Pauli symplectic commutation bit `0` (commuting) or `1` (anticommuting). -/
def pauliComm1 (a b : Fin 4) : ZMod 2 :=
  if a = 0 ∨ b = 0 ∨ a = b then 0 else 1

theorem pauliXor_self (a : Fin 4) : pauliXor a a = 0 := by fin_cases a <;> rfl
theorem pauliXor_zero_left (a : Fin 4) : pauliXor 0 a = a := by fin_cases a <;> rfl
theorem pauliXor_zero_right (a : Fin 4) : pauliXor a 0 = a := by fin_cases a <;> rfl
theorem pauliXor_comm (a b : Fin 4) : pauliXor a b = pauliXor b a := by
  fin_cases a <;> fin_cases b <;> rfl
theorem pauliXor_assoc (a b c : Fin 4) :
    pauliXor (pauliXor a b) c = pauliXor a (pauliXor b c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

theorem pauliComm1_comm (a b : Fin 4) : pauliComm1 a b = pauliComm1 b a := by
  fin_cases a <;> fin_cases b <;> decide

theorem pauliComm1_xor_left (a b c : Fin 4) :
    pauliComm1 (pauliXor a b) c = pauliComm1 a c + pauliComm1 b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> decide

theorem pauli1_herm (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauliXMat, pauliYMat, pauliZMat]

private theorem pauli1_mul_0 (b : Fin 4) :
    pauli1 0 * pauli1 b = pauliPhase1 0 b • pauli1 (pauliXor 0 b) := by
  fin_cases b <;> simp [pauli1, pauliPhase1, pauliXor]

private theorem pauli1_mul_1 (b : Fin 4) :
    pauli1 1 * pauli1 b = pauliPhase1 1 b • pauli1 (pauliXor 1 b) := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauliXor, pauliPhase1, pauliXMat, pauliYMat, pauliZMat,
      Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauli1_mul_2 (b : Fin 4) :
    pauli1 2 * pauli1 b = pauliPhase1 2 b • pauli1 (pauliXor 2 b) := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauliXor, pauliPhase1, pauliXMat, pauliYMat, pauliZMat,
      Matrix.mul_apply, Fin.sum_univ_two]

private theorem pauli1_mul_3 (b : Fin 4) :
    pauli1 3 * pauli1 b = pauliPhase1 3 b • pauli1 (pauliXor 3 b) := by
  fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, pauliXor, pauliPhase1, pauliXMat, pauliYMat, pauliZMat,
      Matrix.mul_apply, Fin.sum_univ_two]

theorem pauli1_mul (a b : Fin 4) :
    pauli1 a * pauli1 b = pauliPhase1 a b • pauli1 (pauliXor a b) := by
  fin_cases a
  · exact pauli1_mul_0 b
  · exact pauli1_mul_1 b
  · exact pauli1_mul_2 b
  · exact pauli1_mul_3 b

theorem pauli1_comm_sign (a b : Fin 4) :
    pauli1 a * pauli1 b = (-1 : ℂ) ^ (pauliComm1 a b).val • (pauli1 b * pauli1 a) := by
  rw [pauli1_mul a b, pauli1_mul b a, pauliXor_comm b a, smul_smul]
  congr 1
  fin_cases a <;> fin_cases b <;>
    simp [pauliPhase1, pauliComm1, ZMod.val_zero, ZMod.val_one]

theorem pauli1_trace (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
    simp [pauli1, pauliXMat, pauliYMat, pauliZMat, Matrix.trace, Fin.sum_univ_two]

theorem pauli1_trace_mul (a b : Fin 4) :
    (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  rw [pauli1_mul, Matrix.trace_smul, pauli1_trace]
  fin_cases a <;> fin_cases b <;> simp [pauliPhase1, pauliXor]

/-- Unsigned `n`-qubit Pauli strings. -/
abbrev PauliStr (n : ℕ) := Fin n → Fin 4

/-- Bitwise XOR on `n`-qubit Pauli strings. -/
def pauliStrXor {n : ℕ} (p q : PauliStr n) : PauliStr n :=
  fun k => pauliXor (p k) (q k)

theorem pauliStrXor_self {n : ℕ} (p : PauliStr n) : pauliStrXor p p = 0 := by
  funext k; exact pauliXor_self (p k)

theorem pauliStrXor_zero_left {n : ℕ} (p : PauliStr n) : pauliStrXor 0 p = p := by
  funext k; exact pauliXor_zero_left (p k)

theorem pauliStrXor_zero_right {n : ℕ} (p : PauliStr n) : pauliStrXor p 0 = p := by
  funext k; exact pauliXor_zero_right (p k)

theorem pauliStrXor_comm {n : ℕ} (p q : PauliStr n) : pauliStrXor p q = pauliStrXor q p := by
  funext k; exact pauliXor_comm (p k) (q k)

theorem pauliStrXor_assoc {n : ℕ} (p q r : PauliStr n) :
    pauliStrXor (pauliStrXor p q) r = pauliStrXor p (pauliStrXor q r) := by
  funext k; exact pauliXor_assoc (p k) (q k) (r k)

/-- Symplectic inner product `sympInner p q : ZMod 2` (`0` iff `p, q` commute, `1` iff they
anticommute). -/
def sympInner {n : ℕ} (p q : PauliStr n) : ZMod 2 :=
  ∑ k : Fin n, pauliComm1 (p k) (q k)

theorem sympInner_comm {n : ℕ} (p q : PauliStr n) : sympInner p q = sympInner q p :=
  Finset.sum_congr rfl fun k _ => pauliComm1_comm (p k) (q k)

theorem sympInner_xor_left {n : ℕ} (p q r : PauliStr n) :
    sympInner (pauliStrXor p q) r = sympInner p r + sympInner q r := by
  unfold sympInner pauliStrXor
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun k _ => pauliComm1_xor_left (p k) (q k) (r k)

theorem sympInner_xor_right {n : ℕ} (p q r : PauliStr n) :
    sympInner p (pauliStrXor q r) = sympInner p q + sympInner p r := by
  rw [sympInner_comm, sympInner_xor_left, sympInner_comm q p, sympInner_comm r p]

/-- Matrix representation of an `n`-qubit Pauli string on `Fin n → Fin 2` (dimension `2^n`). -/
def pauliStrMat {n : ℕ} (p : PauliStr n) : Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  Matrix.of fun x y => ∏ k : Fin n, pauli1 (p k) (x k) (y k)

/-- Product phase of two `n`-qubit Pauli strings. -/
def pauliStrPhase {n : ℕ} (p q : PauliStr n) : ℂ :=
  ∏ k : Fin n, pauliPhase1 (p k) (q k)

theorem pauliStrMat_zero (n : ℕ) : pauliStrMat (0 : PauliStr n) = 1 := by
  ext x y
  simp only [pauliStrMat, Matrix.of_apply, pauli1, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · simp only [h, ↓reduceIte]
    have hex : ∃ k : Fin n, x k ≠ y k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

theorem pauliStrMat_herm {n : ℕ} (p : PauliStr n) : (pauliStrMat p)ᴴ = pauliStrMat p := by
  ext x y
  simp only [Matrix.conjTranspose_apply, pauliStrMat, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun k _ => ?_
  have h := congrFun (congrFun (pauli1_herm (p k)) (x k)) (y k)
  simpa [Matrix.conjTranspose_apply] using h

theorem pauliStrMat_mul {n : ℕ} (p q : PauliStr n) :
    pauliStrMat p * pauliStrMat q = pauliStrPhase p q • pauliStrMat (pauliStrXor p q) := by
  ext x z
  simp only [Matrix.mul_apply, pauliStrMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
    pauliStrPhase, pauliStrXor]
  have hprod :
      ∑ y : Fin n → Fin 2,
        (∏ k : Fin n, pauli1 (p k) (x k) (y k)) * (∏ k : Fin n, pauli1 (q k) (y k) (z k)) =
      ∏ k : Fin n, ∑ b : Fin 2, pauli1 (p k) (x k) b * pauli1 (q k) b (z k) := by
    have h1 : ∀ y : Fin n → Fin 2,
        (∏ k : Fin n, pauli1 (p k) (x k) (y k)) * (∏ k : Fin n, pauli1 (q k) (y k) (z k)) =
        ∏ k : Fin n, (pauli1 (p k) (x k) (y k) * pauli1 (q k) (y k) (z k)) := fun y =>
      (Finset.prod_mul_distrib).symm
    simp_rw [h1]
    exact (Fintype.prod_sum fun k b => pauli1 (p k) (x k) b * pauli1 (q k) b (z k)).symm
  rw [hprod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun k _ => ?_
  have hmul := congrFun (congrFun (pauli1_mul (p k) (q k)) (x k)) (z k)
  simpa [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] using hmul

theorem pauliStrMat_sq {n : ℕ} (p : PauliStr n) : pauliStrMat p * pauliStrMat p = 1 := by
  rw [pauliStrMat_mul, pauliStrXor_self, pauliStrMat_zero]
  have hph : pauliStrPhase p p = 1 := by
    unfold pauliStrPhase
    refine Finset.prod_eq_one fun k _ => ?_
    generalize p k = a
    fin_cases a <;> rfl
  rw [hph, one_smul]

theorem pauliStrMat_comm {n : ℕ} (p q : PauliStr n) :
    pauliStrMat p * pauliStrMat q =
      (-1 : ℂ) ^ (sympInner p q).val • (pauliStrMat q * pauliStrMat p) := by
  ext x z
  have hlhs : (pauliStrMat p * pauliStrMat q) x z =
      ∏ k : Fin n, (pauli1 (p k) * pauli1 (q k)) (x k) (z k) := by
    simp only [Matrix.mul_apply, pauliStrMat, Matrix.of_apply]
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun k b => pauli1 (p k) (x k) b * pauli1 (q k) b (z k)).symm
  have hrhs : (pauliStrMat q * pauliStrMat p) x z =
      ∏ k : Fin n, (pauli1 (q k) * pauli1 (p k)) (x k) (z k) := by
    simp only [Matrix.mul_apply, pauliStrMat, Matrix.of_apply]
    simp_rw [← Finset.prod_mul_distrib]
    exact (Fintype.prod_sum fun k b => pauli1 (q k) (x k) b * pauli1 (p k) b (z k)).symm
  simp only [Matrix.smul_apply, smul_eq_mul, hlhs, hrhs]
  have hprod : ∏ k : Fin n, (pauli1 (p k) * pauli1 (q k)) (x k) (z k) =
      (∏ k : Fin n, (-1 : ℂ) ^ (pauliComm1 (p k) (q k)).val) *
        ∏ k : Fin n, (pauli1 (q k) * pauli1 (p k)) (x k) (z k) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun k _ => ?_
    have hc := congrFun (congrFun (pauli1_comm_sign (p k) (q k)) (x k)) (z k)
    simpa [Matrix.smul_apply, smul_eq_mul] using hc
  rw [hprod]
  congr 1
  rw [Finset.prod_pow_eq_pow_sum]
  have hparity : ∀ (a b : ℕ), a % 2 = b % 2 → (-1 : ℂ) ^ a = (-1 : ℂ) ^ b := by
    intro a b h
    rw [← Nat.div_add_mod a 2, ← Nat.div_add_mod b 2, h, pow_add, pow_add, pow_mul, pow_mul]
    norm_num
  apply hparity
  have hmod : (∑ k : Fin n, (pauliComm1 (p k) (q k)).val) % 2 = (sympInner p q).val := by
    unfold sympInner
    have hval : (∑ k : Fin n, pauliComm1 (p k) (q k)).val =
        (∑ k : Fin n, (pauliComm1 (p k) (q k)).val) % 2 := by
      have hcast : ((∑ k : Fin n, (pauliComm1 (p k) (q k)).val : ℕ) : ZMod 2) =
          ∑ k : Fin n, pauliComm1 (p k) (q k) := by
        push_cast
        exact Finset.sum_congr rfl fun k _ => ZMod.natCast_zmod_val _
      rw [← hcast, ZMod.val_natCast]
    exact hval.symm
  rw [hmod, Nat.mod_eq_of_lt (ZMod.val_lt _)]

theorem pauliStrMat_trace {n : ℕ} (p : PauliStr n) :
    (pauliStrMat p).trace = if p = 0 then ((2 : ℂ) ^ n) else 0 := by
  simp only [Matrix.trace, Matrix.diag_apply, pauliStrMat, Matrix.of_apply]
  have hprod : ∑ x : Fin n → Fin 2, ∏ k : Fin n, pauli1 (p k) (x k) (x k) =
      ∏ k : Fin n, (pauli1 (p k)).trace := by
    simpa [Matrix.trace, Matrix.diag_apply] using
      (Fintype.prod_sum fun k b => pauli1 (p k) b b).symm
  rw [hprod]
  by_cases hp : p = 0
  · subst hp
    simp only [↓reduceIte, Pi.zero_apply, pauli1_trace, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin]
  · simp only [hp, ↓reduceIte]
    have hex : ∃ k : Fin n, p k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hp (funext hall)
    rcases hex with ⟨k, hk⟩
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by rw [pauli1_trace]; simp [hk])

theorem pauliStrMat_trace_mul {n : ℕ} (p q : PauliStr n) :
    (pauliStrMat p * pauliStrMat q).trace = if p = q then ((2 : ℂ) ^ n) else 0 := by
  by_cases hpq : p = q
  · subst hpq
    simp only [↓reduceIte, pauliStrMat_sq, Matrix.trace, Matrix.diag_apply, Matrix.one_apply_eq,
      Finset.sum_const, Finset.card_univ, Fintype.card_pi, Fintype.card_fin,
      Finset.prod_const, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [hpq, ↓reduceIte]
    rw [pauliStrMat_mul, Matrix.trace_smul, pauliStrMat_trace]
    have hne : pauliStrXor p q ≠ 0 := by
      intro h0
      apply hpq
      funext k
      have hk := congrFun h0 k
      change pauliXor (p k) (q k) = 0 at hk
      have h1 : pauliXor (pauliXor (p k) (q k)) (q k) = pauliXor 0 (q k) :=
        congrArg (fun a => pauliXor a (q k)) hk
      rw [pauliXor_assoc, pauliXor_self, pauliXor_zero_right, pauliXor_zero_left] at h1
      exact h1
    simp [hne]

/-- An `n`-qubit stabilizer group `S`: an abelian subgroup of `2^n` signed Hermitian `n`-qubit
Pauli operators not containing `-I`. -/
structure StabilizerGroup (n : ℕ) where
  support : Finset (PauliStr n)
  sign : PauliStr n → Bool
  zero_mem : (0 : PauliStr n) ∈ support
  sign_zero : sign 0 = false
  xor_mem : ∀ p ∈ support, ∀ q ∈ support, pauliStrXor p q ∈ support
  comm : ∀ p ∈ support, ∀ q ∈ support, sympInner p q = 0
  mul_compat : ∀ p ∈ support, ∀ q ∈ support,
    ((if sign p then (-1 : ℂ) else 1) • pauliStrMat p) *
      ((if sign q then (-1 : ℂ) else 1) • pauliStrMat q) =
    (if sign (pauliStrXor p q) then (-1 : ℂ) else 1) • pauliStrMat (pauliStrXor p q)
  card_eq : support.card = 2 ^ n

/-- Signed Pauli operator belonging to a stabilizer group `S`. -/
def StabilizerGroup.signedMat {n : ℕ} (S : StabilizerGroup n) (p : PauliStr n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  (if S.sign p then (-1 : ℂ) else 1) • pauliStrMat p

/-- **Eq. (A1) / Eq. (20)** — Density-matrix projector `ρ_S = |S⟩⟨S| = 2^{-n} ∑_{g ∈ S} g` of a
stabilizer group `S`. -/
noncomputable def stabProj {n : ℕ} (S : StabilizerGroup n) :
    Matrix (Fin n → Fin 2) (Fin n → Fin 2) ℂ :=
  ((2 : ℂ) ^ n)⁻¹ • ∑ p ∈ S.support, S.signedMat p

theorem stabProj_herm {n : ℕ} (S : StabilizerGroup n) : (stabProj S)ᴴ = stabProj S := by
  unfold stabProj StabilizerGroup.signedMat
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  have h2 : star (((2 : ℂ) ^ n)⁻¹) = ((2 : ℂ) ^ n)⁻¹ := by
    simp
  rw [h2]
  congr 1
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Matrix.conjTranspose_smul, pauliStrMat_herm]
  cases S.sign p <;> simp

theorem stabProj_trace {n : ℕ} (S : StabilizerGroup n) : (stabProj S).trace = 1 := by
  unfold stabProj StabilizerGroup.signedMat
  rw [Matrix.trace_smul, Matrix.trace_sum]
  have hsum : ∑ p ∈ S.support, ((if S.sign p then (-1 : ℂ) else 1) • pauliStrMat p).trace =
      (2 : ℂ) ^ n := by
    rw [Finset.sum_eq_single (0 : PauliStr n)]
    · rw [Matrix.trace_smul, S.sign_zero, pauliStrMat_trace]
      simp
    · intro p _ hp0
      rw [Matrix.trace_smul, pauliStrMat_trace]
      simp [hp0]
    · intro h0; exact absurd S.zero_mem h0
  rw [hsum, smul_eq_mul, inv_mul_cancel₀ (pow_ne_zero n (by norm_num : (2 : ℂ) ≠ 0))]

theorem stabProj_sq {n : ℕ} (S : StabilizerGroup n) : stabProj S * stabProj S = stabProj S := by
  unfold stabProj
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Finset.sum_mul]
  have hinner : ∀ p ∈ S.support,
      S.signedMat p * ∑ q ∈ S.support, S.signedMat q = ∑ r ∈ S.support, S.signedMat r := by
    intro p hp
    rw [Finset.mul_sum]
    have hmul : ∀ q ∈ S.support, S.signedMat p * S.signedMat q = S.signedMat (pauliStrXor p q) :=
      fun q hq => S.mul_compat p hp q hq
    rw [Finset.sum_congr rfl hmul]
    refine Finset.sum_bij (fun q _ => pauliStrXor p q)
      (fun q hq => S.xor_mem p hp q hq)
      (fun q₁ _ q₂ _ h => by
        have := congrArg (pauliStrXor p) h
        simpa [← pauliStrXor_assoc, pauliStrXor_self, pauliStrXor_zero_left] using this)
      (fun r hr => ⟨pauliStrXor p r, S.xor_mem p hp r hr, by
        rw [← pauliStrXor_assoc, pauliStrXor_self, pauliStrXor_zero_left]⟩)
      (fun _ _ => rfl)
  rw [Finset.sum_congr rfl hinner, Finset.sum_const, S.card_eq]
  have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul]
  have hcoeff : ((2 : ℂ) ^ n)⁻¹ * ((2 : ℂ) ^ n)⁻¹ * ((2 ^ n : ℕ) : ℂ) = ((2 : ℂ) ^ n)⁻¹ := by
    push_cast
    field_simp [h2ne]
  rw [hcoeff]

/-- Sign disagreement between two stabilizer groups `S` and `T` on their common unsigned support
`S ∩ T` is a group homomorphism `(S ∩ T, pauliStrXor) → (Bool, xor)`. -/
theorem sign_xor_hom {n : ℕ} (S T : StabilizerGroup n)
    {p q : PauliStr n} (hpS : p ∈ S.support) (hqS : q ∈ S.support)
    (hpT : p ∈ T.support) (hqT : q ∈ T.support) :
    xor (S.sign (pauliStrXor p q)) (T.sign (pauliStrXor p q)) =
      xor (xor (S.sign p) (T.sign p)) (xor (S.sign q) (T.sign q)) := by
  have hS := S.mul_compat p hpS q hqS
  have hT := T.mul_compat p hpT q hqT
  rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliStrMat_mul, smul_smul] at hS hT
  have hne_mat : pauliStrMat (pauliStrXor p q) ≠ 0 := by
    intro h0
    have hsq := pauliStrMat_sq (pauliStrXor p q)
    rw [h0, Matrix.mul_zero] at hsq
    have h1 := congrFun (congrFun hsq 0) 0
    simp at h1
  have hS_coeff : (if S.sign p then (-1 : ℂ) else 1) * (if S.sign q then (-1 : ℂ) else 1) *
      pauliStrPhase p q = if S.sign (pauliStrXor p q) then (-1 : ℂ) else 1 := by
    by_contra hne
    have hsub : ((if S.sign p then (-1 : ℂ) else 1) * (if S.sign q then (-1 : ℂ) else 1) *
        pauliStrPhase p q - (if S.sign (pauliStrXor p q) then (-1 : ℂ) else 1)) •
        pauliStrMat (pauliStrXor p q) = 0 := by
      rw [sub_smul, hS, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hm
    · exact hne (sub_eq_zero.mp hc)
    · exact hne_mat hm
  have hT_coeff : (if T.sign p then (-1 : ℂ) else 1) * (if T.sign q then (-1 : ℂ) else 1) *
      pauliStrPhase p q = if T.sign (pauliStrXor p q) then (-1 : ℂ) else 1 := by
    by_contra hne
    have hsub : ((if T.sign p then (-1 : ℂ) else 1) * (if T.sign q then (-1 : ℂ) else 1) *
        pauliStrPhase p q - (if T.sign (pauliStrXor p q) then (-1 : ℂ) else 1)) •
        pauliStrMat (pauliStrXor p q) = 0 := by
      rw [sub_smul, hT, sub_self]
    rcases smul_eq_zero.mp hsub with hc | hm
    · exact hne (sub_eq_zero.mp hc)
    · exact hne_mat hm
  have hph_ne : pauliStrPhase p q ≠ 0 := by
    unfold pauliStrPhase
    refine Finset.prod_ne_zero_iff.mpr fun k _ => ?_
    generalize p k = a; generalize q k = b
    fin_cases a <;> fin_cases b <;> simp [pauliPhase1, Complex.I_ne_zero]
  -- Eliminate `pauliStrPhase p q` by comparing `hS_coeff` and `hT_coeff`!
  have hratio :
      (if S.sign (pauliStrXor p q) then (-1 : ℂ) else 1) *
        ((if T.sign p then (-1 : ℂ) else 1) * (if T.sign q then (-1 : ℂ) else 1)) =
      (if T.sign (pauliStrXor p q) then (-1 : ℂ) else 1) *
        ((if S.sign p then (-1 : ℂ) else 1) * (if S.sign q then (-1 : ℂ) else 1)) := by
    have hmul :
        ((if S.sign (pauliStrXor p q) then (-1 : ℂ) else 1) *
          ((if T.sign p then (-1 : ℂ) else 1) * (if T.sign q then (-1 : ℂ) else 1))) *
            pauliStrPhase p q =
        ((if T.sign (pauliStrXor p q) then (-1 : ℂ) else 1) *
          ((if S.sign p then (-1 : ℂ) else 1) * (if S.sign q then (-1 : ℂ) else 1))) *
            pauliStrPhase p q := by
      calc
        _ = (if S.sign (pauliStrXor p q) then (-1 : ℂ) else 1) *
              ((if T.sign p then (-1 : ℂ) else 1) * (if T.sign q then (-1 : ℂ) else 1) *
                pauliStrPhase p q) := by ring
        _ = (if S.sign (pauliStrXor p q) then (-1 : ℂ) else 1) *
              (if T.sign (pauliStrXor p q) then (-1 : ℂ) else 1) := by rw [hT_coeff]
        _ = (if T.sign (pauliStrXor p q) then (-1 : ℂ) else 1) *
              ((if S.sign p then (-1 : ℂ) else 1) * (if S.sign q then (-1 : ℂ) else 1) *
                pauliStrPhase p q) := by rw [hS_coeff]; ring
        _ = _ := by ring
    exact mul_right_cancel₀ hph_ne hmul
  cases hsp : S.sign p <;> cases hsq : S.sign q <;> cases htp : T.sign p <;>
    cases htq : T.sign q <;> cases hspq : S.sign (pauliStrXor p q) <;>
    cases htpq : T.sign (pauliStrXor p q) <;>
    simp only [hsp, hsq, htp, htq, hspq, htpq, Bool.false_eq_true, ↓reduceIte,
      mul_one, mul_neg, neg_neg] at hratio ⊢ <;>
    first | rfl | norm_num at hratio

/-- **Appendix A, Eq. (A2) — Exact overlap formula between any two stabilizer projectors**:
`Tr(ρ_S ρ_T) = 0` if `S` and `T` disagree in sign on some shared operator `p ∈ S ∩ T`, and
`Tr(ρ_S ρ_T) = |S ∩ T| / 2^n` otherwise. Crucially, the nonzero value depends only on the
unsigned supports `S.support ∩ T.support`, and is invariant under all sign flips defining the
remaining stabilizer basis states! -/
theorem appendixA_stabProj_overlap_eqA2 {n : ℕ} (S T : StabilizerGroup n) :
    (stabProj S * stabProj T).trace.re =
      if ∃ p ∈ S.support ∩ T.support, S.sign p ≠ T.sign p
      then 0
      else ((S.support ∩ T.support).card : ℝ) / (2 : ℝ) ^ n := by
  have htr : (stabProj S * stabProj T).trace =
      ((2 : ℂ) ^ n)⁻¹ * ∑ p ∈ S.support ∩ T.support,
        (if xor (S.sign p) (T.sign p) then (-1 : ℂ) else 1) := by
    unfold stabProj StabilizerGroup.signedMat
    rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
      Finset.sum_mul, Matrix.trace_sum]
    have hterm : ∀ p ∈ S.support,
        (((if S.sign p then (-1 : ℂ) else 1) • pauliStrMat p) *
          ∑ q ∈ T.support, (if T.sign q then (-1 : ℂ) else 1) • pauliStrMat q).trace =
        if p ∈ T.support then
          ((2 : ℂ) ^ n) * (if xor (S.sign p) (T.sign p) then (-1 : ℂ) else 1)
        else 0 := by
      intro p _
      rw [Finset.mul_sum, Matrix.trace_sum]
      by_cases hpT : p ∈ T.support
      · simp only [hpT, ↓reduceIte]
        rw [Finset.sum_eq_single p]
        · rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
            pauliStrMat_trace_mul]
          simp only [↓reduceIte, smul_eq_mul]
          cases S.sign p <;> cases T.sign p <;> simp
        · intro q _ hqp
          rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
            pauliStrMat_trace_mul]
          simp [Ne.symm hqp]
        · intro h; exact absurd hpT h
      · simp only [hpT, ↓reduceIte]
        refine Finset.sum_eq_zero fun q hq => ?_
        have hne : p ≠ q := fun heq => hpT (heq ▸ hq)
        rw [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.trace_smul,
          pauliStrMat_trace_mul]
        simp [hne]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
    have hfilt : S.support.filter (fun p => p ∈ T.support) = S.support ∩ T.support := by
      ext p; simp
    rw [hfilt, ← Finset.mul_sum, smul_eq_mul]
    have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
    field_simp [h2ne]
  have hsum_re : (stabProj S * stabProj T).trace.re =
      ((2 : ℝ) ^ n)⁻¹ * ∑ p ∈ S.support ∩ T.support,
        (if xor (S.sign p) (T.sign p) then (-1 : ℝ) else 1) := by
    rw [htr]
    have hcast : ((2 : ℂ) ^ n)⁻¹ * ∑ p ∈ S.support ∩ T.support,
          (if xor (S.sign p) (T.sign p) then (-1 : ℂ) else 1) =
        ((((2 : ℝ) ^ n)⁻¹ * ∑ p ∈ S.support ∩ T.support,
          (if xor (S.sign p) (T.sign p) then (-1 : ℝ) else 1) : ℝ) : ℂ) := by
      push_cast
      congr 1
      refine Finset.sum_congr rfl fun p _ => ?_
      cases xor (S.sign p) (T.sign p) <;> simp
    rw [hcast, Complex.ofReal_re]
  rw [hsum_re]
  split_ifs with hex
  · rcases hex with ⟨p₀, hp₀, hneq⟩
    have hp₀S : p₀ ∈ S.support := (Finset.mem_inter.mp hp₀).1
    have hp₀T : p₀ ∈ T.support := (Finset.mem_inter.mp hp₀).2
    have hxor0 : xor (S.sign p₀) (T.sign p₀) = true := by
      cases h1 : S.sign p₀ <;> cases h2 : T.sign p₀ <;> simp_all
    -- Translation `p ↦ p ⊕ p₀` negates every summand, so `2 * sum = 0`.
    have hneg : ∑ p ∈ S.support ∩ T.support,
        (if xor (S.sign p) (T.sign p) then (-1 : ℝ) else 1) =
        - ∑ p ∈ S.support ∩ T.support,
          (if xor (S.sign p) (T.sign p) then (-1 : ℝ) else 1) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_bij (fun p _ => pauliStrXor p₀ p)
        (fun p hp => Finset.mem_inter.mpr
          ⟨S.xor_mem p₀ hp₀S p (Finset.mem_inter.mp hp).1,
           T.xor_mem p₀ hp₀T p (Finset.mem_inter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h => by
          have := congrArg (pauliStrXor p₀) h
          simpa [← pauliStrXor_assoc, pauliStrXor_self, pauliStrXor_zero_left] using this)
        (fun r hr => ⟨pauliStrXor p₀ r,
          Finset.mem_inter.mpr
            ⟨S.xor_mem p₀ hp₀S r (Finset.mem_inter.mp hr).1,
             T.xor_mem p₀ hp₀T r (Finset.mem_inter.mp hr).2⟩,
          by rw [← pauliStrXor_assoc, pauliStrXor_self, pauliStrXor_zero_left]⟩)
        (fun p hp => by
          have hhom := sign_xor_hom S T hp₀S (Finset.mem_inter.mp hp).1
            hp₀T (Finset.mem_inter.mp hp).2
          rw [hhom, hxor0]
          cases xor (S.sign p) (T.sign p) <;> simp)
    have h0 : ∑ p ∈ S.support ∩ T.support,
        (if xor (S.sign p) (T.sign p) then (-1 : ℝ) else 1) = 0 := by linarith
    rw [h0, mul_zero]
  · push Not at hex
    have hall : ∀ p ∈ S.support ∩ T.support,
        (if xor (S.sign p) (T.sign p) then (-1 : ℝ) else 1) = 1 := by
      intro p hp
      have heq := hex p hp
      rw [heq, Bool.xor_self]
      simp
    rw [Finset.sum_congr rfl hall, Finset.sum_const, nsmul_eq_mul, mul_one, div_eq_inv_mul]

/-- **Theorem 2 (Sec. III & Appendix A)**:
For any pair of `n`-qubit stabilizer bases (indexed by sign configurations `T_i` sharing the same
unsigned support `T₀.support` and forming a complete measurement `∑ i, Tr(ρ_S ρ_{T_i}) = 1`),
every overlap probability `p_i = Tr(ρ_S ρ_{T_i})` lies in `{0, |S ∩ T₀| / 2^n}`, so the base-2
Shannon entropy of measuring the `T`-basis on `|S⟩` equals `log₂(2^n / |S ∩ T₀|)` and attains
the Maassen–Uffink lower bound tightly. -/
theorem theorem2_stabilizer_maassen_uffink_tight {n : ℕ} {ι : Type*} [Fintype ι]
    (S T₀ : StabilizerGroup n) (T : ι → StabilizerGroup n)
    (hsupp : ∀ i : ι, (T i).support = T₀.support)
    (hnorm : ∑ i : ι, (stabProj S * stabProj (T i)).trace.re = 1) :
    shannonEntropy2 (fun i => (stabProj S * stabProj (T i)).trace.re) =
      -Real.logb 2 (((S.support ∩ T₀.support).card : ℝ) / (2 : ℝ) ^ n) := by
  apply lemma1_maassen_uffink_tight_two_valued _ _ hnorm
  intro i
  rw [appendixA_stabProj_overlap_eqA2 S (T i), hsupp i]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr rfl

end StabilizerFormalism

/-! ## Section IV: Anticommuting Observables, General Concave EUR (Theorem 6), and Tsallis Entropy (Lemma 7) -/

section AnticommutingAndTsallis

/-- **Lemma 4 (Sec. IV, Eq. (10))**:
For `L` pairwise anticommuting Hermitian ±1-observables `Γ : AntiCommFamily d L`,
`∑ k, ⟨A_k⟩_ρ² ≤ 1`, equivalently the sum of variances satisfies `∑ k, (1 - ⟨A_k⟩_ρ²) ≥ L - 1`. -/
theorem lemma4_meta_ur_eq10 {d : Type} [Fintype d] [DecidableEq d] {L : ℕ}
    (Γ : AntiCommFamily d L) (ρ : MState d) :
    (∑ k : Fin L, bias Γ ρ k ^ 2 ≤ 1) ∧
    ((L : ℝ) - 1 ≤ ∑ k : Fin L, (1 - bias Γ ρ k ^ 2)) := by
  have h1 : ∑ k : Fin L, bias Γ ρ k ^ 2 ≤ 1 := sum_sq_bias_le_one Γ ρ
  refine ⟨h1, ?_⟩
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
    mul_one]
  linarith

/-- **Lemma 5 (Sec. IV)** — Converse Bloch-ball realizability:
for any `L ≥ 2` anticommuting ±1-observables and any vector `a : Fin L → ℝ` with `∑ k, a k ^ 2 ≤ 1`,
there exists a quantum state `ρ : MState d` realizing `bias Γ ρ k = a k` for all `k`. -/
theorem lemma5_state_realizability {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] {L : ℕ}
    (Γ : AntiCommFamily d L) (hL : 2 ≤ L) (a : Fin L → ℝ)
    (ha : ∑ k : Fin L, a k ^ 2 ≤ 1) :
    ∃ ρ : MState d, ∀ k : Fin L, bias Γ ρ k = a k :=
  ⟨stateOfBias Γ hL a ha, bias_stateOfBias Γ hL a ha⟩

/-- **Theorem 6 (Sec. IV, Eq. (12)) — General Concave-in-Squared-Expectation EUR**:
Let `Γ : AntiCommFamily d L` (`L > 0`) and let `S̃ : ℝ → ℝ` be concave on `[0, 1]` with `S̃(1) = 0`
and `S̃(0) ≥ 0` (as holds for Shannon and Tsallis entropies).
For every quantum state `ρ : MState d`,
`((L - 1) / L) * S̃(0) ≤ (1 / L) * ∑ k, S̃(⟨A_k⟩_ρ²)`. -/
theorem theorem6_concave_eur_eq12 {d : Type} [Fintype d] [DecidableEq d] {L : ℕ}
    (Γ : AntiCommFamily d L) (hL : 0 < L)
    (S_tilde : ℝ → ℝ) (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) S_tilde)
    (hS0 : 0 ≤ S_tilde 0) (hS1 : S_tilde 1 = 0) (ρ : MState d) :
    ((L : ℝ) - 1) / (L : ℝ) * S_tilde 0 ≤
      (1 / (L : ℝ)) * ∑ k : Fin L, S_tilde (bias Γ ρ k ^ 2) := by
  have hpt : ∀ x ∈ Set.Icc (0 : ℝ) 1, (1 - x) * S_tilde 0 ≤ S_tilde x := by
    intro x hx
    have h0 : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have h := hconc.2 h0 h1 (sub_nonneg.mpr hx.2) hx.1 (by ring)
    simp only [smul_eq_mul, mul_zero, mul_one, zero_add, hS1] at h
    linarith
  have hsum_le : ∑ k : Fin L, (1 - bias Γ ρ k ^ 2) * S_tilde 0 ≤
      ∑ k : Fin L, S_tilde (bias Γ ρ k ^ 2) := by
    refine Finset.sum_le_sum fun k _ => hpt (bias Γ ρ k ^ 2) ⟨sq_nonneg _, ?_⟩
    have habs : |bias Γ ρ k| ≤ 1 := abs_bias_le_one Γ ρ k
    nlinarith [abs_le.mp habs]
  rw [← Finset.sum_mul] at hsum_le
  have hmeta := (lemma4_meta_ur_eq10 Γ ρ).2
  have hLpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hmul : ((L : ℝ) - 1) * S_tilde 0 ≤ ∑ k : Fin L, S_tilde (bias Γ ρ k ^ 2) :=
    le_trans (mul_le_mul_of_nonneg_right hmeta hS0) hsum_le
  have hdiv := div_le_div_of_nonneg_right hmul hLpos.le
  have heq1 : (((L : ℝ) - 1) * S_tilde 0) / (L : ℝ) = ((L : ℝ) - 1) / (L : ℝ) * S_tilde 0 := by
    ring
  have heq2 : (∑ k : Fin L, S_tilde (bias Γ ρ k ^ 2)) / (L : ℝ) =
      (1 / (L : ℝ)) * ∑ k : Fin L, S_tilde (bias Γ ρ k ^ 2) := by
    ring
  linarith

/-- **Theorem 6 (Tightness, Sec. IV, Eq. (12))**:
When `2 ≤ L` and `Nonempty d`, the lower bound `((L - 1) / L) * S̃(0)` is attained by an explicit
Bloch state `ρ₀` with `⟨A_0⟩ = 1` and `⟨A_k⟩ = 0` (`k ≠ 0`). -/
theorem theorem6_concave_eur_tight {d : Type} [Fintype d] [DecidableEq d] [Nonempty d] {L : ℕ}
    (Γ : AntiCommFamily d L) (hL : 2 ≤ L) (S_tilde : ℝ → ℝ) (hS1 : S_tilde 1 = 0) :
    ∃ ρ : MState d,
      (1 / (L : ℝ)) * ∑ k : Fin L, S_tilde (bias Γ ρ k ^ 2) =
        ((L : ℝ) - 1) / (L : ℝ) * S_tilde 0 := by
  let k₀ : Fin L := ⟨0, by omega⟩
  let a : Fin L → ℝ := fun k => if k = k₀ then 1 else 0
  have ha : ∑ k : Fin L, a k ^ 2 ≤ 1 := by
    rw [Finset.sum_eq_single k₀]
    · simp [a]
    · intro k _ hk; simp [a, hk]
    · intro h; exact absurd (Finset.mem_univ k₀) h
  rcases lemma5_state_realizability Γ hL a ha with ⟨ρ, hρ⟩
  refine ⟨ρ, ?_⟩
  have hsum : ∑ k : Fin L, S_tilde (bias Γ ρ k ^ 2) = ((L : ℝ) - 1) * S_tilde 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k₀), hρ k₀]
    simp only [a, ↓reduceIte, one_pow, hS1, zero_add]
    have hrest : ∀ k ∈ Finset.univ.erase k₀, S_tilde (bias Γ ρ k ^ 2) = S_tilde 0 := by
      intro k hk
      have hne : k ≠ k₀ := (Finset.mem_erase.mp hk).1
      rw [hρ k]
      simp [a, hne]
    rw [Finset.sum_congr rfl hrest, Finset.sum_const,
      Finset.card_erase_of_mem (Finset.mem_univ k₀), Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ L), Nat.cast_one]
  rw [hsum]
  ring

/-- **Eq. (13)** — Binary Tsallis entropy as a function of squared expectation `x = ⟨A⟩²`:
`S̃_q^T(x) = (1 - ((1 + √x)/2)^q - ((1 - √x)/2)^q) / (q - 1)`. -/
noncomputable def tsallisOfSq (q x : ℝ) : ℝ :=
  (1 - ((1 + Real.sqrt x) / 2) ^ q - ((1 - Real.sqrt x) / 2) ^ q) / (q - 1)

/-- Auxiliary function `f_q(y)` from Eq. (15) governing the sign of `∂²_x S̃_q^T(x)`. -/
noncomputable def tsallisAuxF (q y : ℝ) : ℝ :=
  (1 + y) ^ (q - 2) * (1 - y * (q - 2)) - (1 - y) ^ (q - 2) * (1 + y * (q - 2))

theorem tsallisOfSq_one {q : ℝ} (hq : 1 < q) : tsallisOfSq q 1 = 0 := by
  unfold tsallisOfSq
  have hq0 : q ≠ 0 := by linarith
  simp [Real.sqrt_one, Real.zero_rpow hq0]

theorem tsallisOfSq_zero {q : ℝ} (_hq : 1 < q) :
    tsallisOfSq q 0 = (1 - (2 : ℝ) ^ (1 - q)) / (q - 1) := by
  unfold tsallisOfSq
  rw [Real.sqrt_zero, add_zero, sub_zero]
  have hpow : (1 / 2 : ℝ) ^ q + (1 / 2 : ℝ) ^ q = (2 : ℝ) ^ (1 - q) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← two_mul,
      show (2 : ℝ) * ((2 : ℝ) ^ q)⁻¹ = (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-q) by
        rw [Real.rpow_one, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)],
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2), sub_eq_add_neg]
  have hnum : 1 - (1 / 2 : ℝ) ^ q - (1 / 2 : ℝ) ^ q = 1 - (2 : ℝ) ^ (1 - q) := by linarith
  rw [hnum]

theorem tsallisOfSq_zero_nonneg {q : ℝ} (hq : 1 < q) : 0 ≤ tsallisOfSq q 0 := by
  rw [tsallisOfSq_zero hq]
  have h1 : (2 : ℝ) ^ (1 - q) ≤ (2 : ℝ) ^ (0 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  rw [Real.rpow_zero] at h1
  exact div_nonneg (by linarith) (by linarith)

/-- Exact linearity of `S̃_q^T(x)` at `q = 2` and `q = 3` (Sec. IV, p. 5):
`S̃_2^T(x) = (1 - x) / 2` and `S̃_3^T(x) = (3 / 8) * (1 - x)`. -/
theorem tsallisOfSq_two {x : ℝ} (hx : 0 ≤ x) : tsallisOfSq 2 x = (1 - x) / 2 := by
  unfold tsallisOfSq
  rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  nlinarith

theorem tsallisOfSq_three {x : ℝ} (hx : 0 ≤ x) : tsallisOfSq 3 x = (3 / 8 : ℝ) * (1 - x) := by
  unfold tsallisOfSq
  rw [show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num, Real.rpow_natCast, Real.rpow_natCast]
  have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx
  have hcube : Real.sqrt x ^ 3 = x * Real.sqrt x := by
    calc Real.sqrt x ^ 3 = Real.sqrt x ^ 2 * Real.sqrt x := by ring
    _ = x * Real.sqrt x := by rw [hsq]
  have hnum : 1 - ((1 + Real.sqrt x) / 2) ^ 3 - ((1 - Real.sqrt x) / 2) ^ 3 =
      (3 / 4 : ℝ) * (1 - x) := by
    have hexp : ((1 + Real.sqrt x) / 2) ^ 3 + ((1 - Real.sqrt x) / 2) ^ 3 =
        (1 + 3 * Real.sqrt x ^ 2) / 4 := by ring
    rw [hsq] at hexp
    linarith
  linarith

/-- **Eq. (16)** — Derivative of `f_q(y)` on `(0, 1)`. -/
theorem hasDerivAt_tsallisAuxF (q : ℝ) {y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    HasDerivAt (tsallisAuxF q)
      (-(q - 2) * (q - 1) * y * ((1 + y) ^ (q - 3) - (1 - y) ^ (q - 3))) y := by
  have hp1 : 0 < 1 + y := by linarith
  have hm1 : 0 < 1 - y := by linarith
  have hd_p : HasDerivAt (fun t : ℝ => (1 + t) ^ (q - 2)) ((q - 2) * (1 + y) ^ (q - 3)) y := by
    have h1 : HasDerivAt (fun t : ℝ => 1 + t) 1 y := (hasDerivAt_id y).const_add 1
    have h2 := h1.rpow_const (p := q - 2) (Or.inl hp1.ne')
    convert h2 using 1
    ring_nf
  have hd_m : HasDerivAt (fun t : ℝ => (1 - t) ^ (q - 2)) (-(q - 2) * (1 - y) ^ (q - 3)) y := by
    have h1 : HasDerivAt (fun t : ℝ => 1 - t) (-1) y := (hasDerivAt_id y).const_sub 1
    have h2 := h1.rpow_const (p := q - 2) (Or.inl hm1.ne')
    convert h2 using 1
    ring_nf
  have hd_lin1 : HasDerivAt (fun t : ℝ => 1 - t * (q - 2)) (-(q - 2)) y := by
    have h1 : HasDerivAt (fun t : ℝ => t * (q - 2)) (q - 2) y := by
      simpa using (hasDerivAt_id y).mul_const (q - 2)
    simpa using h1.const_sub 1
  have hd_lin2 : HasDerivAt (fun t : ℝ => 1 + t * (q - 2)) (q - 2) y := by
    have h1 : HasDerivAt (fun t : ℝ => t * (q - 2)) (q - 2) y := by
      simpa using (hasDerivAt_id y).mul_const (q - 2)
    simpa using h1.const_add 1
  have hprod1 := hd_p.mul hd_lin1
  have hprod2 := hd_m.mul hd_lin2
  have hsub := hprod1.sub hprod2
  have hp_split : (1 + y) ^ (q - 2) = (1 + y) ^ (q - 3) * (1 + y) := by
    rw [show q - 2 = (q - 3) + 1 by ring, Real.rpow_add hp1, Real.rpow_one]
  have hm_split : (1 - y) ^ (q - 2) = (1 - y) ^ (q - 3) * (1 - y) := by
    rw [show q - 2 = (q - 3) + 1 by ring, Real.rpow_add hm1, Real.rpow_one]
  have hfun : tsallisAuxF q =
      ((fun t : ℝ => (1 + t) ^ (q - 2)) * (fun t : ℝ => 1 - t * (q - 2))) -
      ((fun t : ℝ => (1 - t) ^ (q - 2)) * (fun t : ℝ => 1 + t * (q - 2))) := rfl
  rw [hfun]
  refine hsub.congr_deriv ?_
  rw [hp_split, hm_split]
  ring

/-- Sign of `tsallisAuxF q y` on `y ∈ (0, 1)` (Eqs. (15)–(16)). -/
theorem tsallisAuxF_sign {q y : ℝ} (hy0 : 0 < y) (hy1 : y < 1) :
    ((1 < q ∧ q < 2) → tsallisAuxF q y < 0) ∧
    ((2 < q ∧ q < 3) → 0 < tsallisAuxF q y) ∧
    (3 < q → tsallisAuxF q y < 0) := by
  have hcont : ContinuousOn (tsallisAuxF q) (Set.Icc 0 y) := by
    unfold tsallisAuxF
    refine ContinuousOn.sub ?_ ?_
    · refine ContinuousOn.mul ?_ (by fun_prop)
      exact ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith [ht.1])
    · refine ContinuousOn.mul ?_ (by fun_prop)
      exact ContinuousOn.rpow_const (by fun_prop) fun t ht => Or.inl (by linarith [ht.2])
  have hdiff : ∀ t ∈ Set.Ioo 0 y,
      HasDerivAt (tsallisAuxF q)
        (-(q - 2) * (q - 1) * t * ((1 + t) ^ (q - 3) - (1 - t) ^ (q - 3))) t :=
    fun t ht => hasDerivAt_tsallisAuxF q ht.1 (lt_trans ht.2 hy1)
  have hf0 : tsallisAuxF q 0 = 0 := by simp [tsallisAuxF]
  have hmvt : ∃ c ∈ Set.Ioo 0 y,
      -(q - 2) * (q - 1) * c * ((1 + c) ^ (q - 3) - (1 - c) ^ (q - 3)) =
        (tsallisAuxF q y - tsallisAuxF q 0) / (y - 0) :=
    exists_hasDerivAt_eq_slope (tsallisAuxF q) _ hy0 hcont hdiff
  rcases hmvt with ⟨c, ⟨hc0, hcy⟩, hslope⟩
  have hc1 : c < 1 := lt_trans hcy hy1
  rw [hf0, sub_zero, sub_zero] at hslope
  have hfy : tsallisAuxF q y =
      y * (-(q - 2) * (q - 1) * c * ((1 + c) ^ (q - 3) - (1 - c) ^ (q - 3))) := by
    have := (eq_div_iff hy0.ne').mp hslope
    linarith
  have hlt_base : 1 - c < 1 + c := by linarith
  have hpos_m : 0 < 1 - c := by linarith
  have hpos_p : 0 < 1 + c := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨hq1, hq2⟩
    have hpow : (1 + c) ^ (q - 3) < (1 - c) ^ (q - 3) := by
      have h1 : (1 - c) ^ (3 - q) < (1 + c) ^ (3 - q) :=
        Real.rpow_lt_rpow hpos_m.le hlt_base (by linarith)
      have hinv := inv_strictAnti₀ (Real.rpow_pos_of_pos hpos_m _) h1
      simpa [← Real.rpow_neg hpos_p.le, ← Real.rpow_neg hpos_m.le, neg_sub] using hinv
    rw [hfy]
    have h1 : 0 < -(q - 2) * (q - 1) := mul_pos (by linarith) (by linarith)
    have hfac : 0 < -(q - 2) * (q - 1) * c := mul_pos h1 hc0
    exact mul_neg_of_pos_of_neg hy0 (mul_neg_of_pos_of_neg hfac (by linarith))
  · rintro ⟨hq2, hq3⟩
    have hpow : (1 + c) ^ (q - 3) < (1 - c) ^ (q - 3) := by
      have h1 : (1 - c) ^ (3 - q) < (1 + c) ^ (3 - q) :=
        Real.rpow_lt_rpow hpos_m.le hlt_base (by linarith)
      have hinv := inv_strictAnti₀ (Real.rpow_pos_of_pos hpos_m _) h1
      simpa [← Real.rpow_neg hpos_p.le, ← Real.rpow_neg hpos_m.le, neg_sub] using hinv
    rw [hfy]
    have h1 : -(q - 2) * (q - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have hfac : -(q - 2) * (q - 1) * c < 0 := mul_neg_of_neg_of_pos h1 hc0
    exact mul_pos hy0 (mul_pos_of_neg_of_neg hfac (by linarith))
  · intro hq3
    have hpow : (1 - c) ^ (q - 3) < (1 + c) ^ (q - 3) :=
      Real.rpow_lt_rpow hpos_m.le hlt_base (by linarith)
    rw [hfy]
    have h1 : -(q - 2) * (q - 1) < 0 := mul_neg_of_neg_of_pos (by linarith) (by linarith)
    have hfac : -(q - 2) * (q - 1) * c < 0 := mul_neg_of_neg_of_pos h1 hc0
    exact mul_neg_of_pos_of_neg hy0 (mul_neg_of_neg_of_pos hfac (by linarith))

/-- First derivative of `tsallisOfSq q` on `(0, 1)`. -/
theorem hasDerivAt_tsallisOfSq {q x : ℝ} (hq : 1 < q) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (tsallisOfSq q)
      (-(q / ((q - 1) * 2 ^ (q + 1) * Real.sqrt x)) *
        ((1 + Real.sqrt x) ^ (q - 1) - (1 - Real.sqrt x) ^ (q - 1))) x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq_lt1 : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx0.le hx1
  have hp : 0 < (1 + Real.sqrt x) / 2 := by linarith
  have hm : 0 < (1 - Real.sqrt x) / 2 := by linarith
  have hdsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0.ne'
  have hdp : HasDerivAt (fun t => ((1 + Real.sqrt t) / 2) ^ q)
      (q * ((1 + Real.sqrt x) / 2) ^ (q - 1) * (1 / (4 * Real.sqrt x))) x := by
    have h1 : HasDerivAt (fun t => (1 + Real.sqrt t) / 2) ((1 / (2 * Real.sqrt x)) / 2) x :=
      (hdsq.const_add 1).div_const 2
    have h2 := h1.rpow_const (p := q) (Or.inl hp.ne')
    convert h2 using 1
    ring
  have hdm : HasDerivAt (fun t => ((1 - Real.sqrt t) / 2) ^ q)
      (q * ((1 - Real.sqrt x) / 2) ^ (q - 1) * (-(1 / (4 * Real.sqrt x)))) x := by
    have h1 : HasDerivAt (fun t => (1 - Real.sqrt t) / 2) (-(1 / (2 * Real.sqrt x)) / 2) x :=
      (hdsq.const_sub 1).div_const 2
    have h2 := h1.rpow_const (p := q) (Or.inl hm.ne')
    convert h2 using 1
    ring
  have htot : HasDerivAt (tsallisOfSq q)
      ((0 - q * ((1 + Real.sqrt x) / 2) ^ (q - 1) * (1 / (4 * Real.sqrt x)) -
        q * ((1 - Real.sqrt x) / 2) ^ (q - 1) * (-(1 / (4 * Real.sqrt x)))) / (q - 1)) x := by
    unfold tsallisOfSq
    exact (((hasDerivAt_const x (1 : ℝ)).sub hdp).sub hdm).div_const (q - 1)
  convert htot using 1
  have h2pos : (0 : ℝ) < 2 := by norm_num
  have hpow_p : ((1 + Real.sqrt x) / 2) ^ (q - 1) = (1 + Real.sqrt x) ^ (q - 1) / (2 : ℝ) ^ (q - 1) :=
    Real.div_rpow (by linarith) h2pos.le (q - 1)
  have hpow_m : ((1 - Real.sqrt x) / 2) ^ (q - 1) = (1 - Real.sqrt x) ^ (q - 1) / (2 : ℝ) ^ (q - 1) :=
    Real.div_rpow (by linarith) h2pos.le (q - 1)
  have h2mul : (2 : ℝ) ^ (q + 1) = (2 : ℝ) ^ (q - 1) * 4 := by
    rw [show q + 1 = (q - 1) + 2 by ring, Real.rpow_add h2pos]
    norm_num
  have hq1ne : q - 1 ≠ 0 := by linarith
  have h2ne : (2 : ℝ) ^ (q - 1) ≠ 0 := (Real.rpow_pos_of_pos h2pos _).ne'
  rw [hpow_p, hpow_m, h2mul]
  field_simp [hq1ne, h2ne, hsq_pos.ne']
  ring

/-- **Eq. (14)** — Second derivative of `tsallisOfSq q` on `(0, 1)`. -/
theorem hasDerivAt_deriv_tsallisOfSq {q x : ℝ} (hq : 1 < q) (hx0 : 0 < x) (hx1 : x < 1) :
    HasDerivAt (deriv (tsallisOfSq q))
      ((q / ((q - 1) * 2 ^ (q + 2) * (x * Real.sqrt x))) * tsallisAuxF q (Real.sqrt x)) x := by
  have hsq_pos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx0
  have hsq_lt1 : Real.sqrt x < 1 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx0.le hx1
  have hp : 0 < 1 + Real.sqrt x := by linarith
  have hm : 0 < 1 - Real.sqrt x := by linarith
  let g : ℝ → ℝ := fun t =>
    -(q / ((q - 1) * 2 ^ (q + 1) * Real.sqrt t)) *
      ((1 + Real.sqrt t) ^ (q - 1) - (1 - Real.sqrt t) ^ (q - 1))
  have heq : deriv (tsallisOfSq q) =ᶠ[nhds x] g := by
    filter_upwards [Ioo_mem_nhds hx0 hx1] with t ht
    exact (hasDerivAt_tsallisOfSq hq ht.1 ht.2).deriv
  have hdg : HasDerivAt g
      ((q / ((q - 1) * 2 ^ (q + 2) * (x * Real.sqrt x))) * tsallisAuxF q (Real.sqrt x)) x := by
    dsimp [g]
    have hdsq : HasDerivAt Real.sqrt (1 / (2 * Real.sqrt x)) x := Real.hasDerivAt_sqrt hx0.ne'
    have hd_inv : HasDerivAt (fun t => -(q / ((q - 1) * 2 ^ (q + 1))) * (Real.sqrt t)⁻¹)
        (-(q / ((q - 1) * 2 ^ (q + 1))) * (-(1 / (2 * Real.sqrt x)) / (Real.sqrt x) ^ 2)) x := by
      exact (hdsq.inv hsq_pos.ne').const_mul _
    have hd_p : HasDerivAt (fun t => (1 + Real.sqrt t) ^ (q - 1))
        ((q - 1) * (1 + Real.sqrt x) ^ (q - 2) * (1 / (2 * Real.sqrt x))) x := by
      have h1 := (hdsq.const_add 1).rpow_const (p := q - 1) (Or.inl hp.ne')
      convert h1 using 1
      ring_nf
    have hd_m : HasDerivAt (fun t => (1 - Real.sqrt t) ^ (q - 1))
        ((q - 1) * (1 - Real.sqrt x) ^ (q - 2) * (-(1 / (2 * Real.sqrt x)))) x := by
      have h1 := (hdsq.const_sub 1).rpow_const (p := q - 1) (Or.inl hm.ne')
      convert h1 using 1
      ring_nf
    have hprod := hd_inv.mul (hd_p.sub hd_m)
    have hfun_eq : (fun t => -(q / ((q - 1) * 2 ^ (q + 1) * Real.sqrt t)) *
          ((1 + Real.sqrt t) ^ (q - 1) - (1 - Real.sqrt t) ^ (q - 1))) =
        ((fun t => -(q / ((q - 1) * 2 ^ (q + 1))) * (Real.sqrt t)⁻¹) *
          ((fun t => (1 + Real.sqrt t) ^ (q - 1)) - (fun t => (1 - Real.sqrt t) ^ (q - 1)))) := by
      funext t
      simp only [Pi.mul_apply, Pi.sub_apply, div_eq_mul_inv, mul_inv]
      ring
    rw [hfun_eq]
    refine hprod.congr_deriv ?_
    dsimp only [Pi.sub_apply]
    have h2pos : (0 : ℝ) < 2 := by norm_num
    have h2ne : (2 : ℝ) ^ (q + 1) ≠ 0 := (Real.rpow_pos_of_pos h2pos _).ne'
    have h2step : (2 : ℝ) ^ (q + 2) = (2 : ℝ) ^ (q + 1) * 2 := by
      rw [show q + 2 = (q + 1) + 1 by ring, Real.rpow_add h2pos, Real.rpow_one]
    have hp_split : (1 + Real.sqrt x) ^ (q - 1) = (1 + Real.sqrt x) ^ (q - 2) * (1 + Real.sqrt x) := by
      rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hp, Real.rpow_one]
    have hm_split : (1 - Real.sqrt x) ^ (q - 1) = (1 - Real.sqrt x) ^ (q - 2) * (1 - Real.sqrt x) := by
      rw [show q - 1 = (q - 2) + 1 by ring, Real.rpow_add hm, Real.rpow_one]
    have hsq_sq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx0.le
    have hq1ne : q - 1 ≠ 0 := by linarith
    unfold tsallisAuxF
    rw [h2step, hp_split, hm_split, hsq_sq]
    field_simp [hq1ne, h2ne, hx0.ne', hsq_pos.ne']
    rw [← hsq_sq, Real.sqrt_sq hsq_pos.le]
    ring
  exact hdg.congr_of_eventuallyEq heq

/-- **Lemma 7 (Sec. IV, Eqs. (13)–(16))**:
The binary Tsallis entropy `tsallisOfSq q` is:
1. Concave on `[0, 1]` for `1 < q ≤ 2` and `3 ≤ q`;
2. Convex on `[0, 1]` for `2 < q < 3`. -/
theorem lemma7_tsallis_concavity_eq13_16 (q : ℝ) :
    (((1 < q ∧ q ≤ 2) ∨ 3 ≤ q) → ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (tsallisOfSq q)) ∧
    ((2 < q ∧ q < 3) → ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (tsallisOfSq q)) := by
  have hcont_of : ∀ hq : 1 < q, ContinuousOn (tsallisOfSq q) (Set.Icc (0 : ℝ) 1) := by
    intro hq
    unfold tsallisOfSq
    refine ContinuousOn.div_const ?_ _
    refine ContinuousOn.sub (ContinuousOn.sub continuousOn_const ?_) ?_
    · exact ContinuousOn.rpow_const (by fun_prop) fun t _ => Or.inr (by linarith)
    · exact ContinuousOn.rpow_const (by fun_prop) fun t _ => Or.inr (by linarith)
  have hdiff1 : ∀ hq : 1 < q, DifferentiableOn ℝ (tsallisOfSq q) (interior (Set.Icc (0 : ℝ) 1)) := by
    intro hq x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_tsallisOfSq hq hx.1 hx.2).differentiableAt.differentiableWithinAt
  have hdiff2 : ∀ hq : 1 < q, DifferentiableOn ℝ (deriv (tsallisOfSq q)) (interior (Set.Icc (0 : ℝ) 1)) := by
    intro hq x hx
    rw [interior_Icc] at hx
    exact (hasDerivAt_deriv_tsallisOfSq hq hx.1 hx.2).differentiableAt.differentiableWithinAt
  refine ⟨?_, ?_⟩
  · intro hrange
    have hq : 1 < q := by rcases hrange with ⟨h1, _⟩ | h3 <;> linarith
    refine concaveOn_of_deriv2_nonpos (convex_Icc 0 1) (hcont_of hq) (hdiff1 hq) (hdiff2 hq) ?_
    intro x hx
    rw [interior_Icc] at hx
    change deriv (deriv (tsallisOfSq q)) x ≤ 0
    rw [(hasDerivAt_deriv_tsallisOfSq hq hx.1 hx.2).deriv]
    have hpref : 0 < q / ((q - 1) * (2 : ℝ) ^ (q + 2) * (x * Real.sqrt x)) := by
      have h1 : 0 < q - 1 := by linarith
      have h2 : 0 < (2 : ℝ) ^ (q + 2) := Real.rpow_pos_of_pos (by norm_num) _
      have h3 : 0 < x * Real.sqrt x := mul_pos hx.1 (Real.sqrt_pos.mpr hx.1)
      positivity
    have hsq0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hsq1 : Real.sqrt x < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2
    have hf_le : tsallisAuxF q (Real.sqrt x) ≤ 0 := by
      rcases hrange with ⟨h1, h2⟩ | h3
      · rcases eq_or_lt_of_le h2 with rfl | hlt
        · simp [tsallisAuxF]
        · exact ((tsallisAuxF_sign hsq0 hsq1).1 ⟨h1, hlt⟩).le
      · rcases eq_or_lt_of_le h3 with rfl | hgt
        · unfold tsallisAuxF
          norm_num
          ring_nf
          exact le_rfl
        · exact ((tsallisAuxF_sign hsq0 hsq1).2.2 hgt).le
    exact mul_nonpos_of_nonneg_of_nonpos hpref.le hf_le
  · rintro ⟨hq2, hq3⟩
    have hq : 1 < q := by linarith
    refine convexOn_of_deriv2_nonneg (convex_Icc 0 1) (hcont_of hq) (hdiff1 hq) (hdiff2 hq) ?_
    intro x hx
    rw [interior_Icc] at hx
    change 0 ≤ deriv (deriv (tsallisOfSq q)) x
    rw [(hasDerivAt_deriv_tsallisOfSq hq hx.1 hx.2).deriv]
    have hpref : 0 < q / ((q - 1) * (2 : ℝ) ^ (q + 2) * (x * Real.sqrt x)) := by
      have h1 : 0 < q - 1 := by linarith
      have h2 : 0 < (2 : ℝ) ^ (q + 2) := Real.rpow_pos_of_pos (by norm_num) _
      have h3 : 0 < x * Real.sqrt x := mul_pos hx.1 (Real.sqrt_pos.mpr hx.1)
      positivity
    have hsq0 : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx.1
    have hsq1 : Real.sqrt x < 1 := by rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt hx.1.le hx.2
    exact mul_nonneg hpref.le ((tsallisAuxF_sign hsq0 hsq1).2.1 ⟨hq2, hq3⟩).le

/-- **Theorem 6 + Lemma 7 (Tight Tsallis EUR)**:
For `1 < q ≤ 2` or `3 ≤ q`, any `L ≥ 1` pairwise anticommuting ±1-observables satisfy
`(1 / L) ∑ S_q^T(A_k | ρ) ≥ ((L - 1) / L) * (1 - 2^(1 - q)) / (q - 1)`, with tightness for `L ≥ 2`. -/
theorem theorem6_tsallis_eur {d : Type} [Fintype d] [DecidableEq d] {L : ℕ}
    (Γ : AntiCommFamily d L) (hL : 0 < L) {q : ℝ} (hq : (1 < q ∧ q ≤ 2) ∨ 3 ≤ q) (ρ : MState d) :
    ((L : ℝ) - 1) / (L : ℝ) * ((1 - (2 : ℝ) ^ (1 - q)) / (q - 1)) ≤
      (1 / (L : ℝ)) * ∑ k : Fin L, tsallisOfSq q (bias Γ ρ k ^ 2) := by
  have hq1 : 1 < q := by rcases hq with ⟨h1, _⟩ | h3 <;> linarith
  have h := theorem6_concave_eur_eq12 Γ hL (tsallisOfSq q)
    ((lemma7_tsallis_concavity_eq13_16 q).1 hq)
    (tsallisOfSq_zero_nonneg hq1) (tsallisOfSq_one hq1) ρ
  rwa [tsallisOfSq_zero hq1] at h

end AnticommutingAndTsallis

/-! ## Section V: Hall's Marriage Theorem, Lemmas 8–9, and Theorem 10 for Stabilizing Operators -/

section StabilizingOperatorsEUR

/-- **Hall's Marriage Theorem** for finite bipartite graphs (Halmos–Vaughan strong induction):
if every subset `A' ⊆ A` satisfies `|A'| ≤ |⋃_{a ∈ A'} N a|`, then there exists an injection
`f : {a // a ∈ A} → β` such that `∀ a, f a ∈ N a.1`. -/
theorem marriage_theorem_finset {α β : Type*} [DecidableEq α] [DecidableEq β]
    (A : Finset α) (N : α → Finset β)
    (hHall : ∀ A' ⊆ A, A'.card ≤ (A'.biUnion N).card) :
    ∃ f : {a // a ∈ A} → β, (∀ a : {a // a ∈ A}, f a ∈ N a.1) ∧ Function.Injective f := by
  classical
  induction hcard : A.card using Nat.strong_induction_on generalizing A N with
  | h k ih =>
    by_cases hA : A = ∅
    · subst hA
      exact ⟨fun a => False.elim (Finset.notMem_empty a.1 a.2),
        fun a => False.elim (Finset.notMem_empty a.1 a.2),
        fun a => False.elim (Finset.notMem_empty a.1 a.2)⟩
    · by_cases htight : ∃ A₁ ⊆ A, A₁.Nonempty ∧ A₁ ≠ A ∧ (A₁.biUnion N).card = A₁.card
      · -- Case 1: there exists a nonempty proper tight subset `A₁ ⊂ A`.
        rcases htight with ⟨A₁, hA₁sub, hA₁ne, hA₁prop, hA₁card⟩
        have hA₁lt : A₁.card < k := by
          rw [← hcard]
          exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hA₁sub, hA₁prop⟩)
        rcases ih A₁.card hA₁lt A₁ N (fun B hB => hHall B (hB.trans hA₁sub)) rfl with
          ⟨f₁, hf₁mem, hf₁inj⟩
        set B₁ : Finset β := A₁.biUnion N
        set A₂ : Finset α := A \ A₁
        set N₂ : α → Finset β := fun a => N a \ B₁
        have hA₂lt : A₂.card < k := by
          rw [← hcard]
          have hsub : A₂ ⊆ A := Finset.sdiff_subset
          have hne : A₂ ≠ A := by
            intro heq
            rcases hA₁ne with ⟨x, hx⟩
            have hxA : x ∈ A := hA₁sub hx
            rw [← heq] at hxA
            exact (Finset.mem_sdiff.mp hxA).2 hx
          exact Finset.card_lt_card (ssubset_iff_subset_ne.mpr ⟨hsub, hne⟩)
        have hHall₂ : ∀ S ⊆ A₂, S.card ≤ (S.biUnion N₂).card := by
          intro S hS
          have hdisjS : Disjoint S A₁ :=
            Finset.disjoint_left.mpr fun x hxS hx₁ => (Finset.mem_sdiff.mp (hS hxS)).2 hx₁
          have hSA₁ : S ∪ A₁ ⊆ A := Finset.union_subset (hS.trans Finset.sdiff_subset) hA₁sub
          have hbi_eq : (S ∪ A₁).biUnion N = (S.biUnion N₂) ∪ B₁ := by
            ext b
            simp only [Finset.mem_biUnion, Finset.mem_union, Finset.mem_sdiff, B₁, N₂]
            constructor
            · rintro ⟨a, haS | ha₁, hb⟩
              · by_cases hbB : ∃ x ∈ A₁, b ∈ N x
                · exact Or.inr hbB
                · exact Or.inl ⟨a, haS, hb, hbB⟩
              · exact Or.inr ⟨a, ha₁, hb⟩
            · rintro (⟨a, haS, hb, _⟩ | ⟨a, ha₁, hb⟩)
              · exact ⟨a, Or.inl haS, hb⟩
              · exact ⟨a, Or.inr ha₁, hb⟩
          have hdisjB : Disjoint (S.biUnion N₂) B₁ := by
            refine Finset.disjoint_left.mpr fun b hb1 hb2 => ?_
            rcases Finset.mem_biUnion.mp hb1 with ⟨a, _, hba⟩
            exact (Finset.mem_sdiff.mp hba).2 hb2
          have hcard_union := hHall (S ∪ A₁) hSA₁
          rw [Finset.card_union_of_disjoint hdisjS, hbi_eq,
            Finset.card_union_of_disjoint hdisjB, hA₁card] at hcard_union
          omega
        rcases ih A₂.card hA₂lt A₂ N₂ hHall₂ rfl with ⟨f₂, hf₂mem, hf₂inj⟩
        refine ⟨fun a => if h : a.1 ∈ A₁ then f₁ ⟨a.1, h⟩
            else f₂ ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, h⟩⟩, ?_, ?_⟩
        · intro a
          dsimp only
          split_ifs with h
          · exact hf₁mem ⟨a.1, h⟩
          · exact (Finset.mem_sdiff.mp (hf₂mem ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, h⟩⟩)).1
        · intro a b hab
          dsimp only at hab
          by_cases ha : a.1 ∈ A₁ <;> by_cases hb : b.1 ∈ A₁
          · simp only [ha, hb, ↓reduceDIte] at hab
            have hsub := congrArg Subtype.val (hf₁inj hab)
            exact Subtype.ext hsub
          · simp only [ha, hb, ↓reduceDIte] at hab
            have h1 : f₁ ⟨a.1, ha⟩ ∈ B₁ := Finset.mem_biUnion.mpr ⟨a.1, ha, hf₁mem ⟨a.1, ha⟩⟩
            have h2 : f₂ ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩ ∉ B₁ :=
              (Finset.mem_sdiff.mp (hf₂mem ⟨b.1, Finset.mem_sdiff.mpr ⟨b.2, hb⟩⟩)).2
            exact absurd (hab ▸ h1) h2
          · simp only [ha, hb, ↓reduceDIte] at hab
            have h1 : f₁ ⟨b.1, hb⟩ ∈ B₁ := Finset.mem_biUnion.mpr ⟨b.1, hb, hf₁mem ⟨b.1, hb⟩⟩
            have h2 : f₂ ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩ ∉ B₁ :=
              (Finset.mem_sdiff.mp (hf₂mem ⟨a.1, Finset.mem_sdiff.mpr ⟨a.2, ha⟩⟩)).2
            exact absurd (hab.symm ▸ h1) h2
          · simp only [ha, hb, ↓reduceDIte] at hab
            have hsub := congrArg Subtype.val (hf₂inj hab)
            exact Subtype.ext hsub
      · -- Case 2: every nonempty proper subset `S ⊂ A` satisfies `|N(S)| ≥ |S| + 1`.
        push Not at htight
        rcases Finset.nonempty_iff_ne_empty.mpr hA with ⟨a₀, ha₀⟩
        have hNa₀ : (N a₀).Nonempty := by
          have h1 := hHall {a₀} (Finset.singleton_subset_iff.mpr ha₀)
          rw [Finset.card_singleton, Finset.singleton_biUnion] at h1
          exact Finset.card_pos.mp (by omega)
        rcases hNa₀ with ⟨b₀, hb₀⟩
        set A' : Finset α := A.erase a₀
        set N' : α → Finset β := fun a => (N a).erase b₀
        have hA'lt : A'.card < k := by
          rw [← hcard]
          exact Finset.card_erase_lt_of_mem ha₀
        have hHall' : ∀ S ⊆ A', S.card ≤ (S.biUnion N').card := by
          intro S hS
          by_cases hSne : S = ∅
          · subst hSne; simp
          · have hSsub : S ⊆ A := hS.trans (Finset.erase_subset a₀ A)
            have hSprop : S ≠ A := by
              intro heq
              have ha₀S : a₀ ∈ S := heq ▸ ha₀
              exact (Finset.mem_erase.mp (hS ha₀S)).1 rfl
            have hgt : S.card + 1 ≤ (S.biUnion N).card := by
              have hle := hHall S hSsub
              have hneq := htight S hSsub (Finset.nonempty_iff_ne_empty.mpr hSne) hSprop
              omega
            have hbi_eq : S.biUnion N' = (S.biUnion N).erase b₀ := by
              ext b
              simp only [Finset.mem_biUnion, Finset.mem_erase, N']
              exact ⟨fun ⟨a, ha, hne, hb⟩ => ⟨hne, a, ha, hb⟩,
                fun ⟨hne, a, ha, hb⟩ => ⟨a, ha, hne, hb⟩⟩
            rw [hbi_eq]
            have herase : (S.biUnion N).card - 1 ≤ ((S.biUnion N).erase b₀).card := by
              by_cases hb : b₀ ∈ S.biUnion N
              · rw [Finset.card_erase_of_mem hb]
              · rw [Finset.erase_eq_of_notMem hb]; omega
            omega
        rcases ih A'.card hA'lt A' N' hHall' rfl with ⟨f', hf'mem, hf'inj⟩
        refine ⟨fun a => if h : a.1 = a₀ then b₀
            else f' ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩, ?_, ?_⟩
        · intro a
          dsimp only
          split_ifs with h
          · rw [h]; exact hb₀
          · exact Finset.mem_of_mem_erase (hf'mem ⟨a.1, Finset.mem_erase.mpr ⟨h, a.2⟩⟩)
        · intro a b hab
          dsimp only at hab
          by_cases ha : a.1 = a₀ <;> by_cases hb : b.1 = a₀
          · exact Subtype.ext (ha.trans hb.symm)
          · simp only [ha, hb, ↓reduceDIte] at hab
            have hne := (Finset.mem_erase.mp (hf'mem ⟨b.1, Finset.mem_erase.mpr ⟨hb, b.2⟩⟩)).1
            exact absurd hab.symm hne
          · simp only [ha, hb, ↓reduceDIte] at hab
            have hne := (Finset.mem_erase.mp (hf'mem ⟨a.1, Finset.mem_erase.mpr ⟨ha, a.2⟩⟩)).1
            exact absurd hab hne
          · simp only [ha, hb, ↓reduceDIte] at hab
            have hsub := congrArg Subtype.val (hf'inj hab)
            exact Subtype.ext hsub

private theorem zmod2_eq_zero_or_one (z : ZMod 2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- **Lemma 8 (Sec. V)**:
If a Pauli string `g` anticommutes with at least one element `s₀ ∈ S.support` of an `n`-qubit
stabilizer group `S`, then `g` anticommutes with exactly half of `S.support`. -/
theorem lemma8_anticomm_half {n : ℕ} (S : StabilizerGroup n) (g : PauliStr n)
    (hanti : ∃ s₀ ∈ S.support, sympInner s₀ g = 1) :
    2 * (S.support.filter (fun s => sympInner s g = 1)).card = S.support.card := by
  rcases hanti with ⟨s₀, hs₀, hs₀g⟩
  set S_anti := S.support.filter (fun s => sympInner s g = 1)
  set S_comm := S.support.filter (fun s => sympInner s g = 0)
  have hpart : S_anti.card + S_comm.card = S.support.card := by
    have hdisj : Disjoint S_anti S_comm := by
      refine Finset.disjoint_left.mpr fun s h1 h2 => ?_
      have e1 : sympInner s g = 1 := (Finset.mem_filter.mp h1).2
      have e0 : sympInner s g = 0 := (Finset.mem_filter.mp h2).2
      rw [e1] at e0; exact one_ne_zero e0
    have hunion : S_anti ∪ S_comm = S.support := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter, S_anti, S_comm]
      constructor
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
      · intro hs
        rcases zmod2_eq_zero_or_one (sympInner s g) with h0 | h1
        · exact Or.inr ⟨hs, h0⟩
        · exact Or.inl ⟨hs, h1⟩
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hbij : S_anti.card = S_comm.card := by
    refine Finset.card_bij (fun s _ => pauliStrXor s₀ s) ?_ ?_ ?_
    · intro s hs
      rcases Finset.mem_filter.mp hs with ⟨hsS, hsg⟩
      refine Finset.mem_filter.mpr ⟨S.xor_mem s₀ hs₀ s hsS, ?_⟩
      rw [sympInner_xor_left, hs₀g, hsg]
      decide
    · intro s₁ _ s₂ _ h
      have := congrArg (pauliStrXor s₀) h
      simpa [← pauliStrXor_assoc, pauliStrXor_self, pauliStrXor_zero_left] using this
    · intro t ht
      rcases Finset.mem_filter.mp ht with ⟨htS, htg⟩
      refine ⟨pauliStrXor s₀ t, Finset.mem_filter.mpr ⟨S.xor_mem s₀ hs₀ t htS, ?_⟩, ?_⟩
      · rw [sympInner_xor_left, hs₀g, htg]; decide
      · rw [← pauliStrXor_assoc, pauliStrXor_self, pauliStrXor_zero_left]
  omega

/-- Any rank-1 Hermitian projector `P` (`Pᴴ = P`, `P² = P`, `Tr(P) = 1`) satisfies the sandwich
identity `P * X * P = Tr(P * X) • P` for every matrix `X`. -/
private theorem rank_one_proj_sandwich {d : Type*} [Fintype d] [DecidableEq d]
    (P : Matrix d d ℂ) (hH : P.IsHermitian) (hsq : P * P = P) (htr : P.trace = 1)
    (X : Matrix d d ℂ) :
    P * X * P = (P * X).trace • P := by
  let U : Matrix d d ℂ := (hH.eigenvectorUnitary : Matrix d d ℂ)
  let D : Matrix d d ℂ := Matrix.diagonal (RCLike.ofReal ∘ hH.eigenvalues)
  have hspec : P = U * D * Uᴴ := by
    simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hH.spectral_theorem
  have hUU : Uᴴ * U = 1 := by
    have h := Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hUU' : U * Uᴴ = 1 := by
    have h := Matrix.mem_unitaryGroup_iff.mp hH.eigenvectorUnitary.2
    simpa [U, Matrix.star_eq_conjTranspose] using h
  have hD_eq : D = Uᴴ * P * U := by
    rw [hspec]
    calc D = 1 * D * 1 := by simp
      _ = (Uᴴ * U) * D * (Uᴴ * U) := by rw [hUU]
      _ = Uᴴ * (U * D * Uᴴ) * U := by simp [Matrix.mul_assoc]
  have hDsq : D * D = D := by
    rw [hD_eq]
    calc (Uᴴ * P * U) * (Uᴴ * P * U) = Uᴴ * P * (U * Uᴴ) * P * U := by simp [Matrix.mul_assoc]
      _ = Uᴴ * (P * P) * U := by rw [hUU']; simp [Matrix.mul_assoc]
      _ = Uᴴ * P * U := by rw [hsq]
  have heig_01 : ∀ i : d, hH.eigenvalues i = 0 ∨ hH.eigenvalues i = 1 := by
    intro i
    have hi := congrFun (congrFun hDsq i) i
    simp only [D, Matrix.diagonal_mul_diagonal, Matrix.diagonal_apply_eq, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal] at hi
    have hre := congrArg Complex.re hi
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
    have hfac : hH.eigenvalues i * (hH.eigenvalues i - 1) = 0 := by linarith
    rcases mul_eq_zero.mp hfac with h0 | h1
    · exact Or.inl h0
    · exact Or.inr (sub_eq_zero.mp h1)
  have hsum_eig : ∑ i : d, hH.eigenvalues i = 1 := by
    have hDtr : D.trace = 1 := by
      rw [hD_eq, Matrix.trace_mul_cycle, hUU', Matrix.one_mul, htr]
    have hre := congrArg Complex.re hDtr
    simp only [D, Matrix.trace_diagonal, Function.comp_apply, RCLike.ofReal_eq_complex_ofReal,
      Complex.re_sum, Complex.ofReal_re, Complex.one_re] at hre
    exact hre
  have hex : ∃ i₀ : d, hH.eigenvalues i₀ = 1 := by
    by_contra hall
    push Not at hall
    have hall0 : ∀ i : d, hH.eigenvalues i = 0 := fun i => (heig_01 i).resolve_right (hall i)
    simp [hall0] at hsum_eig
  rcases hex with ⟨i₀, hi₀⟩
  have hother : ∀ i : d, i ≠ i₀ → hH.eigenvalues i = 0 := by
    intro i hi
    rcases heig_01 i with h0 | h1
    · exact h0
    · have hge : hH.eigenvalues i + hH.eigenvalues i₀ ≤ ∑ j : d, hH.eigenvalues j := by
        have hnn : ∀ j : d, 0 ≤ hH.eigenvalues j := fun j => by
          rcases heig_01 j with h | h <;> linarith
        have hsub : ({i, i₀} : Finset d) ⊆ Finset.univ := Finset.subset_univ _
        have hle := Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j _ _ => hnn j)
        rwa [Finset.sum_pair hi] at hle
      linarith
  have hD_single : D = Matrix.of fun i j => if i = i₀ ∧ j = i₀ then (1 : ℂ) else 0 := by
    ext i j
    simp only [D, Matrix.diagonal_apply, Matrix.of_apply, Function.comp_apply,
      RCLike.ofReal_eq_complex_ofReal]
    by_cases hij : i = j
    · subst hij
      by_cases hi : i = i₀
      · subst hi; simp [hi₀]
      · simp [hi, hother i hi]
    · have hne : ¬ (i = i₀ ∧ j = i₀) := fun ⟨h1, h2⟩ => hij (h1.trans h2.symm)
      simp [hij, hne]
  let Y : Matrix d d ℂ := Uᴴ * X * U
  have hDYD : D * Y * D = (D * Y).trace • D := by
    have htrDY : (D * Y).trace = Y i₀ i₀ := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, hD_single, Matrix.of_apply]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · intro i _ hi
        refine Finset.sum_eq_zero fun k _ => by simp [hi]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    rw [htrDY]
    ext i j
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, hD_single, Matrix.of_apply]
    by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · rw [hi, hj]
      simp only [and_self, ↓reduceIte, mul_one]
      rw [Finset.sum_eq_single i₀]
      · rw [Finset.sum_eq_single i₀]
        · simp
        · intro k _ hk; simp [hk]
        · intro h; exact absurd (Finset.mem_univ i₀) h
      · intro k _ hk; simp [hk]
      · intro h; exact absurd (Finset.mem_univ i₀) h
    · simp only [hi, hj, and_false, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ => by simp
    · simp only [hi, hj, false_and, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ => by simp
    · simp only [hi, hj, and_false, ↓reduceIte, mul_zero]
      refine Finset.sum_eq_zero fun k _ => by simp
  have htrPX : (P * X).trace = (D * Y).trace := by
    rw [hspec]
    calc (U * D * Uᴴ * X).trace = (U * (D * Uᴴ * X)).trace := by simp [Matrix.mul_assoc]
      _ = ((D * Uᴴ * X) * U).trace := Matrix.trace_mul_comm _ _
      _ = (D * (Uᴴ * X * U)).trace := by simp [Matrix.mul_assoc]
      _ = (D * Y).trace := rfl
  rw [htrPX, hspec]
  calc (U * D * Uᴴ) * X * (U * D * Uᴴ)
      = U * (D * (Uᴴ * X * U) * D) * Uᴴ := by simp [Matrix.mul_assoc]
    _ = U * ((D * Y).trace • D) * Uᴴ := by rw [hDYD]
    _ = (D * Y).trace • (U * D * Uᴴ) := by rw [Matrix.mul_smul, Matrix.smul_mul]

/-- Maximality of every `n`-qubit stabilizer group: any Pauli string `s ∉ T.support` must
anticommute with at least one element of `T.support`. -/
theorem exists_anticomm_of_not_mem {n : ℕ} (T : StabilizerGroup n) {s : PauliStr n}
    (hs : s ∉ T.support) :
    ∃ t ∈ T.support, sympInner s t = 1 := by
  by_contra hall
  push Not at hall
  have hcomm : ∀ t ∈ T.support, sympInner s t = 0 := fun t ht =>
    (zmod2_eq_zero_or_one (sympInner s t)).resolve_right (hall t ht)
  have hXP : pauliStrMat s * stabProj T = stabProj T * pauliStrMat s := by
    unfold stabProj StabilizerGroup.signedMat
    rw [Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun t ht => ?_
    rw [Matrix.mul_smul, Matrix.smul_mul, pauliStrMat_comm s t, hcomm t ht]
    simp
  have htr0 : (stabProj T * pauliStrMat s).trace = 0 := by
    unfold stabProj StabilizerGroup.signedMat
    rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
    have h0 : ∑ t ∈ T.support, ((if T.sign t then (-1 : ℂ) else 1) • pauliStrMat t * pauliStrMat s).trace = 0 := by
      refine Finset.sum_eq_zero fun t ht => ?_
      have hne : t ≠ s := fun heq => hs (heq ▸ ht)
      rw [Matrix.smul_mul, Matrix.trace_smul, pauliStrMat_trace_mul]
      simp [hne]
    rw [h0, smul_zero]
  have hsand := rank_one_proj_sandwich (stabProj T) (stabProj_herm T) (stabProj_sq T)
    (stabProj_trace T) (pauliStrMat s)
  rw [htr0, zero_smul] at hsand
  have hP0 : stabProj T = 0 := by
    calc stabProj T = (pauliStrMat s * pauliStrMat s) * stabProj T := by
            rw [pauliStrMat_sq, Matrix.one_mul]
      _ = pauliStrMat s * (pauliStrMat s * (stabProj T * stabProj T)) := by
            rw [stabProj_sq, Matrix.mul_assoc]
      _ = pauliStrMat s * ((pauliStrMat s * stabProj T) * stabProj T) := by
            rw [Matrix.mul_assoc (pauliStrMat s) (stabProj T)]
      _ = pauliStrMat s * (stabProj T * pauliStrMat s * stabProj T) := by
            rw [hXP]
      _ = 0 := by rw [hsand, Matrix.mul_zero]
  have htr1 := stabProj_trace T
  rw [hP0, Matrix.trace_zero] at htr1
  exact zero_ne_one htr1

/-- **Lemma 9 (Sec. V)**:
For any two `n`-qubit stabilizer groups `S` and `T`, the symmetric difference splits into
`S̃ = S \ T` and `T̃ = T \ S` of equal cardinality, and there exists a bijection
`f : S̃ ≃ T̃` pairing every `s ∈ S̃` with an anticommuting partner `f s ∈ T̃`. -/
theorem lemma9_symmetric_diff_matching {n : ℕ} (S T : StabilizerGroup n) :
    (S.support \ T.support).card = (T.support \ S.support).card ∧
    ∃ f : {s // s ∈ S.support \ T.support} → {t // t ∈ T.support \ S.support},
      Function.Bijective f ∧
      ∀ s : {s // s ∈ S.support \ T.support}, sympInner s.1 (f s).1 = 1 := by
  set Stilde := S.support \ T.support
  set Ttilde := T.support \ S.support
  have hcard_eq : Stilde.card = Ttilde.card := by
    have h1 : Stilde.card + (S.support ∩ T.support).card = S.support.card :=
      Finset.card_sdiff_add_card_inter S.support T.support
    have h2 : Ttilde.card + (T.support ∩ S.support).card = T.support.card :=
      Finset.card_sdiff_add_card_inter T.support S.support
    rw [Finset.inter_comm T.support S.support] at h2
    rw [S.card_eq] at h1
    rw [T.card_eq] at h2
    omega
  refine ⟨hcard_eq, ?_⟩
  -- Define anticommuting neighbor map `N : PauliStr n → Finset (PauliStr n)` into `Ttilde`.
  let N : PauliStr n → Finset (PauliStr n) := fun s => Ttilde.filter (fun t => sympInner s t = 1)
  -- For every `s ∈ Stilde`, `N s` equals `{t ∈ T.support | sympInner s t = 1}` (since `s` commutes
  -- with `S ∩ T`), hence `2 * (N s).card = 2^n`.
  have hdeg_S : ∀ s ∈ Stilde, 2 * (N s).card = 2 ^ n := by
    intro s hs
    have hsS : s ∈ S.support := (Finset.mem_sdiff.mp hs).1
    have hsT : s ∉ T.support := (Finset.mem_sdiff.mp hs).2
    have hfilt_eq : N s = T.support.filter (fun t => sympInner t s = 1) := by
      ext t
      simp only [N, Ttilde, Finset.mem_filter, Finset.mem_sdiff, sympInner_comm t s]
      constructor
      · rintro ⟨⟨htT, _⟩, hst⟩; exact ⟨htT, hst⟩
      · rintro ⟨htT, hst⟩
        refine ⟨⟨htT, fun htS => ?_⟩, hst⟩
        have h0 := S.comm s hsS t htS
        rw [h0] at hst; exact zero_ne_one hst
    rw [hfilt_eq]
    have hex := exists_anticomm_of_not_mem T hsT
    have hex' : ∃ t₀ ∈ T.support, sympInner t₀ s = 1 := by
      rcases hex with ⟨t₀, ht₀, h⟩; exact ⟨t₀, ht₀, by rwa [sympInner_comm]⟩
    have hhalf := lemma8_anticomm_half T s hex'
    rwa [T.card_eq] at hhalf
  have hdeg_T : ∀ t ∈ Ttilde, 2 * (Stilde.filter (fun s => sympInner s t = 1)).card = 2 ^ n := by
    intro t ht
    have htT : t ∈ T.support := (Finset.mem_sdiff.mp ht).1
    have htS : t ∉ S.support := (Finset.mem_sdiff.mp ht).2
    have hfilt_eq : Stilde.filter (fun s => sympInner s t = 1) =
        S.support.filter (fun s => sympInner s t = 1) := by
      ext s
      simp only [Stilde, Finset.mem_filter, Finset.mem_sdiff]
      constructor
      · rintro ⟨⟨hsS, _⟩, hst⟩; exact ⟨hsS, hst⟩
      · rintro ⟨hsS, hst⟩
        refine ⟨⟨hsS, fun hsT => ?_⟩, hst⟩
        have h0 := T.comm s hsT t htT
        rw [h0] at hst; exact zero_ne_one hst
    rw [hfilt_eq]
    have hex := exists_anticomm_of_not_mem S htS
    have hex' : ∃ s₀ ∈ S.support, sympInner s₀ t = 1 := by
      rcases hex with ⟨s₀, hs₀, h⟩; exact ⟨s₀, hs₀, by rwa [sympInner_comm]⟩
    have hhalf := lemma8_anticomm_half S t hex'
    rwa [S.card_eq] at hhalf
  -- Verify Hall's marriage condition on `Stilde`!
  have hHall : ∀ S' ⊆ Stilde, S'.card ≤ (S'.biUnion N).card := by
    intro S' hS'
    by_cases h0 : S' = ∅
    · subst h0; simp
    · by_cases hsmall : 2 * S'.card ≤ 2 ^ n
      · rcases Finset.nonempty_iff_ne_empty.mpr h0 with ⟨s₀, hs₀⟩
        have hsub : N s₀ ⊆ S'.biUnion N := Finset.subset_biUnion_of_mem N hs₀
        have hle := Finset.card_le_card hsub
        have hd := hdeg_S s₀ (hS' hs₀)
        omega
      · -- `2 * S'.card > 2^n`: every `t ∈ Ttilde` anticommutes with at least one `s ∈ S'`,
        -- because `t` commutes with at most `2^(n-1)` elements of `S.support`.
        have hall : Ttilde ⊆ S'.biUnion N := by
          intro t ht
          have hcomm_card : 2 * (S.support.filter (fun s => sympInner s t = 0)).card = 2 ^ n := by
            have hanti := hdeg_T t ht
            have hfilt_eq : Stilde.filter (fun s => sympInner s t = 1) =
                S.support.filter (fun s => sympInner s t = 1) := by
              ext s
              simp only [Stilde, Finset.mem_filter, Finset.mem_sdiff]
              constructor
              · rintro ⟨⟨hsS, _⟩, hst⟩; exact ⟨hsS, hst⟩
              · rintro ⟨hsS, hst⟩
                refine ⟨⟨hsS, fun hsT => ?_⟩, hst⟩
                have h0 := T.comm s hsT t (Finset.mem_sdiff.mp ht).1
                rw [h0] at hst; exact zero_ne_one hst
            rw [hfilt_eq] at hanti
            have hpart : (S.support.filter (fun s => sympInner s t = 1)).card +
                (S.support.filter (fun s => sympInner s t = 0)).card = S.support.card := by
              have hdisj : Disjoint (S.support.filter (fun s => sympInner s t = 1))
                  (S.support.filter (fun s => sympInner s t = 0)) := by
                refine Finset.disjoint_left.mpr fun s h1 h2 => ?_
                have e1 := (Finset.mem_filter.mp h1).2
                have e0 := (Finset.mem_filter.mp h2).2
                rw [e1] at e0; exact one_ne_zero e0
              have hunion : S.support.filter (fun s => sympInner s t = 1) ∪
                  S.support.filter (fun s => sympInner s t = 0) = S.support := by
                ext s
                simp only [Finset.mem_union, Finset.mem_filter]
                constructor
                · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
                · intro hs
                  rcases zmod2_eq_zero_or_one (sympInner s t) with h | h
                  · exact Or.inr ⟨hs, h⟩
                  · exact Or.inl ⟨hs, h⟩
              rw [← Finset.card_union_of_disjoint hdisj, hunion]
            rw [S.card_eq] at hpart
            omega
          have hex_anti : ∃ s ∈ S', sympInner s t = 1 := by
            by_contra hnone
            push Not at hnone
            have hsub : S' ⊆ S.support.filter (fun s => sympInner s t = 0) := by
              intro s hs
              refine Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp (hS' hs)).1, ?_⟩
              exact (zmod2_eq_zero_or_one (sympInner s t)).resolve_right (hnone s hs)
            have hle := Finset.card_le_card hsub
            omega
          rcases hex_anti with ⟨s, hsS', hst⟩
          exact Finset.mem_biUnion.mpr ⟨s, hsS', Finset.mem_filter.mpr ⟨ht, hst⟩⟩
        have hle1 : Ttilde.card ≤ (S'.biUnion N).card := Finset.card_le_card hall
        have hle2 : S'.card ≤ Stilde.card := Finset.card_le_card hS'
        omega
  rcases marriage_theorem_finset Stilde N hHall with ⟨f₀, hf₀mem, hf₀inj⟩
  let f : {s // s ∈ Stilde} → {t // t ∈ Ttilde} := fun s =>
    ⟨f₀ s, (Finset.mem_filter.mp (hf₀mem s)).1⟩
  have hfinj : Function.Injective f := fun s₁ s₂ h => hf₀inj (congrArg Subtype.val h)
  have hbij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, by simp [Fintype.card_coe, hcard_eq]⟩
  exact ⟨f, hbij, fun s => (Finset.mem_filter.mp (hf₀mem s)).2⟩

/-- Hermitian wrapper for an `n`-qubit Pauli string matrix. -/
def pauliHermMat {n : ℕ} (p : PauliStr n) : HermitianMat (Fin n → Fin 2) ℂ :=
  ⟨pauliStrMat p, selfAdjoint.mem_iff.mpr (by rw [Matrix.star_eq_conjTranspose]; exact pauliStrMat_herm p)⟩

/-- Hermitian wrapper for `stabProj S`. -/
noncomputable def stabProjHerm {n : ℕ} (S : StabilizerGroup n) :
    HermitianMat (Fin n → Fin 2) ℂ :=
  ⟨stabProj S, selfAdjoint.mem_iff.mpr (by rw [Matrix.star_eq_conjTranspose]; exact stabProj_herm S)⟩

/-- Density-matrix `MState` associated to a stabilizer group `S` (`stabProj S` is PSD,
Hermitian, and trace-1). -/
noncomputable def stabState {n : ℕ} (S : StabilizerGroup n) : MState (Fin n → Fin 2) where
  M := stabProjHerm S
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    change (stabProj S).PosSemidef
    have hsq : stabProj S = (stabProj S)ᴴ * stabProj S := by
      rw [stabProj_herm, stabProj_sq]
    rw [hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (stabProj S).trace.re = 1
    rw [stabProj_trace, Complex.one_re]

/-- **Theorem 10 (Sec. V, Eqs. (19)–(21)) — Uncertainty Relation for Stabilizing Operators**:
Let `S, T : StabilizerGroup n` be two distinct `n`-qubit stabilizer groups, and let
`M = (S \ T) ∪ (T \ S)` be their symmetric difference (`M.Nonempty`).
For any entropy function `S̃` concave on `[0, 1]` with `S̃(0) ≥ 0` and `S̃(1) = 0`:
1. Every quantum state `ρ : MState (Fin n → Fin 2)` satisfies
   `(1 / |M|) * ∑_{p ∈ M} S̃((Tr(ρ P_p))²) ≥ (1 / 2) * S̃(0)`;
2. Tightness: the stabilizer state `ρ_T = stabState T` attains exact equality `(1 / 2) * S̃(0)`. -/
theorem theorem10_stabilizing_operators_eur_eq19 {n : ℕ} (S T : StabilizerGroup n)
    (hne : (S.support \ T.support).Nonempty)
    (S_tilde : ℝ → ℝ) (hconc : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) S_tilde)
    (hS0 : 0 ≤ S_tilde 0) (hS1 : S_tilde 1 = 0) :
    let M : Finset (PauliStr n) := (S.support \ T.support) ∪ (T.support \ S.support)
    (∀ ρ : MState (Fin n → Fin 2),
      (1 / 2 : ℝ) * S_tilde 0 ≤
        (1 / (M.card : ℝ)) *
          ∑ p ∈ M, S_tilde (((ρ.m * pauliStrMat p).trace.re) ^ 2)) ∧
    ((1 / (M.card : ℝ)) *
      ∑ p ∈ M, S_tilde ((((stabState T).m * pauliStrMat p).trace.re) ^ 2) =
        (1 / 2 : ℝ) * S_tilde 0) := by
  intro M
  set Stilde := S.support \ T.support
  set Ttilde := T.support \ S.support
  have hdisj : Disjoint Stilde Ttilde :=
    Finset.disjoint_left.mpr fun p h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
  rcases lemma9_symmetric_diff_matching S T with ⟨hcard_eq, f, hf_bij, hf_anti⟩
  have hMcard : M.card = 2 * Stilde.card := by
    change (Stilde ∪ Ttilde).card = 2 * Stilde.card
    rw [Finset.card_union_of_disjoint hdisj, ← hcard_eq]
    ring
  have hScard_pos : 0 < Stilde.card := Finset.card_pos.mpr hne
  have hMpos : (0 : ℝ) < (M.card : ℝ) := by
    rw [hMcard]; positivity
  refine ⟨?_, ?_⟩
  · intro ρ
    have hsum_split :
        ∑ p ∈ M, S_tilde (((ρ.m * pauliStrMat p).trace.re) ^ 2) =
        ∑ s : {s // s ∈ Stilde},
          (S_tilde (((ρ.m * pauliStrMat s.1).trace.re) ^ 2) +
            S_tilde (((ρ.m * pauliStrMat (f s).1).trace.re) ^ 2)) := by
      change ∑ p ∈ Stilde ∪ Ttilde, S_tilde (((ρ.m * pauliStrMat p).trace.re) ^ 2) = _
      rw [Finset.sum_union hdisj, Finset.sum_add_distrib]
      congr 1
      · exact (Finset.sum_attach Stilde (fun p => S_tilde (((ρ.m * pauliStrMat p).trace.re) ^ 2))).symm
      · rw [← Finset.sum_attach Ttilde (fun p => S_tilde (((ρ.m * pauliStrMat p).trace.re) ^ 2))]
        exact (Fintype.sum_bijective f hf_bij _ _ (fun _ => rfl)).symm
    have hpair : ∀ s : {s // s ∈ Stilde},
        S_tilde 0 ≤ S_tilde (((ρ.m * pauliStrMat s.1).trace.re) ^ 2) +
          S_tilde (((ρ.m * pauliStrMat (f s).1).trace.re) ^ 2) := by
      intro s
      -- Form the 2-observable `AntiCommFamily` `{s.1, (f s).1}` and apply Theorem 6 (`L = 2`)!
      let Γ : AntiCommFamily (Fin n → Fin 2) 2 :=
        { op := ![pauliHermMat s.1, pauliHermMat (f s).1]
          op_sq := fun i => by fin_cases i <;> exact pauliStrMat_sq _
          anticomm := fun i j hij => by
            fin_cases i <;> fin_cases j
            · exact absurd rfl hij
            · change pauliStrMat s.1 * pauliStrMat (f s).1 +
                pauliStrMat (f s).1 * pauliStrMat s.1 = 0
              rw [pauliStrMat_comm s.1 (f s).1, hf_anti s, ZMod.val_one]
              simp
            · change pauliStrMat (f s).1 * pauliStrMat s.1 +
                pauliStrMat s.1 * pauliStrMat (f s).1 = 0
              rw [pauliStrMat_comm (f s).1 s.1, sympInner_comm, hf_anti s, ZMod.val_one]
              simp
            · exact absurd rfl hij }
      have hth6 := theorem6_concave_eur_eq12 Γ (by norm_num : 0 < 2) S_tilde hconc hS0 hS1 ρ
      simp only [Fin.sum_univ_two, Nat.cast_ofNat] at hth6
      have hb0 : bias Γ ρ 0 = (ρ.m * pauliStrMat s.1).trace.re := rfl
      have hb1 : bias Γ ρ 1 = (ρ.m * pauliStrMat (f s).1).trace.re := rfl
      rw [hb0, hb1] at hth6
      linarith
    have htot : (Stilde.card : ℝ) * S_tilde 0 ≤
        ∑ p ∈ M, S_tilde (((ρ.m * pauliStrMat p).trace.re) ^ 2) := by
      rw [hsum_split]
      calc (Stilde.card : ℝ) * S_tilde 0
          = ∑ _s : {s // s ∈ Stilde}, S_tilde 0 := by
              rw [Finset.sum_const, Finset.card_univ, Fintype.card_coe, nsmul_eq_mul]
        _ ≤ ∑ s : {s // s ∈ Stilde},
              (S_tilde (((ρ.m * pauliStrMat s.1).trace.re) ^ 2) +
                S_tilde (((ρ.m * pauliStrMat (f s).1).trace.re) ^ 2)) :=
              Finset.sum_le_sum fun s _ => hpair s
    have hMcast : (M.card : ℝ) = 2 * (Stilde.card : ℝ) := by rw [hMcard]; push_cast; ring
    have hdiv := div_le_div_of_nonneg_right htot hMpos.le
    have hSposR : (0 : ℝ) < (Stilde.card : ℝ) := Nat.cast_pos.mpr hScard_pos
    have hlhs : ((Stilde.card : ℝ) * S_tilde 0) / (M.card : ℝ) = (1 / 2 : ℝ) * S_tilde 0 := by
      rw [hMcast]; field_simp [hSposR.ne']
    have hrhs : (∑ p ∈ M, S_tilde (((ρ.m * pauliStrMat p).trace.re) ^ 2)) / (M.card : ℝ) =
        (1 / (M.card : ℝ)) * ∑ p ∈ M, S_tilde (((ρ.m * pauliStrMat p).trace.re) ^ 2) := by
      ring
    linarith
  · -- Tightness at `stabState T` (Eqs. (20)–(21)):
    -- for `p ∈ Stilde` (`p ∉ T`), `Tr(ρ_T P_p) = 0`; for `p ∈ Ttilde` (`p ∈ T`), `(Tr(ρ_T P_p))² = 1`.
    have htr_outside : ∀ p ∈ Stilde, ((stabState T).m * pauliStrMat p).trace.re = 0 := by
      intro p hp
      have hpT : p ∉ T.support := (Finset.mem_sdiff.mp hp).2
      change (stabProj T * pauliStrMat p).trace.re = 0
      unfold stabProj StabilizerGroup.signedMat
      rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
      have h0 : ∑ q ∈ T.support, ((if T.sign q then (-1 : ℂ) else 1) • pauliStrMat q * pauliStrMat p).trace = 0 := by
        refine Finset.sum_eq_zero fun q hq => ?_
        have hne : q ≠ p := fun heq => hpT (heq ▸ hq)
        rw [Matrix.smul_mul, Matrix.trace_smul, pauliStrMat_trace_mul]
        simp [hne]
      rw [h0, smul_zero, Complex.zero_re]
    have htr_inside : ∀ p ∈ Ttilde, (((stabState T).m * pauliStrMat p).trace.re) ^ 2 = 1 := by
      intro p hp
      have hpT : p ∈ T.support := (Finset.mem_sdiff.mp hp).1
      change ((stabProj T * pauliStrMat p).trace.re) ^ 2 = 1
      unfold stabProj StabilizerGroup.signedMat
      rw [Matrix.smul_mul, Matrix.trace_smul, Finset.sum_mul, Matrix.trace_sum]
      have hsum : ∑ q ∈ T.support, ((if T.sign q then (-1 : ℂ) else 1) • pauliStrMat q * pauliStrMat p).trace =
          (if T.sign p then (-1 : ℂ) else 1) * (2 : ℂ) ^ n := by
        rw [Finset.sum_eq_single p]
        · rw [Matrix.smul_mul, Matrix.trace_smul, pauliStrMat_trace_mul]
          simp
        · intro q _ hqp
          rw [Matrix.smul_mul, Matrix.trace_smul, pauliStrMat_trace_mul]
          simp [hqp]
        · intro h; exact absurd hpT h
      rw [hsum, smul_eq_mul]
      have h2ne : (2 : ℂ) ^ n ≠ 0 := pow_ne_zero n (by norm_num)
      have hval : ((2 : ℂ) ^ n)⁻¹ * ((if T.sign p then (-1 : ℂ) else 1) * (2 : ℂ) ^ n) =
          if T.sign p then (-1 : ℂ) else 1 := by
        field_simp [h2ne]
      rw [hval]
      cases T.sign p <;> norm_num
    change (1 / (M.card : ℝ)) *
        ∑ p ∈ Stilde ∪ Ttilde, S_tilde ((((stabState T).m * pauliStrMat p).trace.re) ^ 2) = _
    rw [Finset.sum_union hdisj]
    have hS_sum : ∑ p ∈ Stilde, S_tilde ((((stabState T).m * pauliStrMat p).trace.re) ^ 2) =
        (Stilde.card : ℝ) * S_tilde 0 := by
      have hcongr : ∀ p ∈ Stilde,
          S_tilde ((((stabState T).m * pauliStrMat p).trace.re) ^ 2) = S_tilde 0 := by
        intro p hp; rw [htr_outside p hp, zero_pow (by norm_num : 2 ≠ 0)]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, nsmul_eq_mul]
    have hT_sum : ∑ p ∈ Ttilde, S_tilde ((((stabState T).m * pauliStrMat p).trace.re) ^ 2) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      rw [htr_inside p hp, hS1]
    rw [hS_sum, hT_sum, add_zero]
    have hMcast : (M.card : ℝ) = 2 * (Stilde.card : ℝ) := by rw [hMcard]; push_cast; ring
    have hSposR : (0 : ℝ) < (Stilde.card : ℝ) := Nat.cast_pos.mpr hScard_pos
    rw [hMcast]
    field_simp [hSposR.ne']

end StabilizingOperatorsEUR

/-! ## Appendix B: Recurrence Relation for Graph-State Basis Overlaps -/

section AppendixBGraphStates

/-- **Eq. (B3)** — Overlap `R_n(y, A) = ⟨y | H^{⊗n} | G_A⟩` between the empty-graph stabilizer
basis `H^{⊗n}|y⟩` and the graph state `|G_A⟩` with binary adjacency matrix `A`. -/
noncomputable def graphOverlap (n : ℕ) (y : Fin n → ZMod 2) (A : Matrix (Fin n) (Fin n) (ZMod 2)) :
    ℝ :=
  (1 / (2 : ℝ) ^ n) *
    ∑ x : Fin n → ZMod 2,
      (-1 : ℝ) ^ (((∑ i : Fin n, y i * x i) +
        ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          x i * A i j * x j).val)

/-- Auxiliary parity lemma: `(-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val` in `ZMod 2`. -/
private theorem neg_one_pow_zmod2_add (a b : ZMod 2) :
    (-1 : ℝ) ^ (a + b).val = (-1 : ℝ) ^ a.val * (-1 : ℝ) ^ b.val := by
  rcases zmod2_eq_zero_or_one a with rfl | rfl <;> rcases zmod2_eq_zero_or_one b with rfl | rfl
  · norm_num [show ((0 : ZMod 2) + 0).val = 0 from rfl, show (0 : ZMod 2).val = 0 from rfl]
  · norm_num [show ((0 : ZMod 2) + 1).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl,
      show (1 : ZMod 2).val = 1 from rfl]
  · norm_num [show ((1 : ZMod 2) + 0).val = 1 from rfl, show (0 : ZMod 2).val = 0 from rfl,
      show (1 : ZMod 2).val = 1 from rfl]
  · norm_num [show ((1 : ZMod 2) + 1).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl,
      show (2 : ZMod 2).val = 0 from rfl]

/-- **Appendix B, Eq. (B5)** — Exact recurrence relation for graph-state overlaps:
splitting off vertex `0` with label `υ = y 0`, neighbor vector `a' = fun i => A 0 i.succ`,
remaining label `y' = fun i => y i.succ`, and sub-adjacency `A' i j = A i.succ j.succ`:
`R_{n+1}(y, A) = (1/2) R_n(y', A') + (1/2) (-1)^υ R_n(y' + a', A')`. -/
theorem appendixB_recurrence_eqB5 (n : ℕ) (y : Fin (n + 1) → ZMod 2)
    (A : Matrix (Fin (n + 1)) (Fin (n + 1)) (ZMod 2)) :
    let υ : ZMod 2 := y 0
    let y' : Fin n → ZMod 2 := fun i => y i.succ
    let a' : Fin n → ZMod 2 := fun i => A 0 i.succ
    let A' : Matrix (Fin n) (Fin n) (ZMod 2) := Matrix.of fun i j => A i.succ j.succ
    graphOverlap (n + 1) y A =
      (1 / 2 : ℝ) * graphOverlap n y' A' +
      (1 / 2 : ℝ) * (-1 : ℝ) ^ υ.val * graphOverlap n (y' + a') A' := by
  intro υ y' a' A'
  unfold graphOverlap
  -- Reindex `x : Fin (n + 1) → ZMod 2` by `(ξ, x') = (x 0, fun i => x i.succ)`.
  let e : (ZMod 2 × (Fin n → ZMod 2)) ≃ (Fin (n + 1) → ZMod 2) :=
    { toFun := fun p => Fin.cons (α := fun _ => ZMod 2) p.1 p.2
      invFun := fun x => (x 0, fun i => x i.succ)
      left_inv := fun ⟨ξ, x'⟩ => by ext <;> simp
      right_inv := fun x => by
        funext i
        refine Fin.cases ?_ ?_ i <;> simp }
  rw [← Equiv.sum_comp e, Fintype.sum_prod_type]
  have hz2 : ∀ f : ZMod 2 → ℝ, ∑ ξ : ZMod 2, f ξ = f 0 + f 1 := fun f => by
    have hcard : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
    rw [hcard, Finset.sum_pair (by decide)]
  rw [hz2]
  have hexp_split : ∀ (ξ : ZMod 2) (x' : Fin n → ZMod 2),
      ((∑ i : Fin (n + 1), y i * Fin.cons (α := fun _ => ZMod 2) ξ x' i) +
        ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i < j),
          Fin.cons (α := fun _ => ZMod 2) ξ x' i * A i j * Fin.cons (α := fun _ => ZMod 2) ξ x' j) =
      υ * ξ +
        (∑ i : Fin n, (y' i + ξ * a' i) * x' i +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            x' i * A' i j * x' j) := by
    intro ξ x'
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
    simp only [Fin.cons_zero, Fin.cons_succ]
    -- The `i = 0` row of the upper-triangular double sum is `∑ j : Fin n, ξ * A 0 j.succ * x' j`.
    have hrow0 :
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => (0 : Fin (n + 1)) < j),
          ξ * A 0 j * Fin.cons (α := fun _ => ZMod 2) ξ x' j =
        ∑ j : Fin n, ξ * a' j * x' j := by
      refine Finset.sum_bij (fun j hj => j.pred (Fin.pos_iff_ne_zero.mp (Finset.mem_filter.mp hj).2))
        (fun _ _ => Finset.mem_univ _)
        (fun j₁ h₁ j₂ h₂ heq => by
          have hj1 : j₁ ≠ 0 := Fin.pos_iff_ne_zero.mp (Finset.mem_filter.mp h₁).2
          have hj2 : j₂ ≠ 0 := Fin.pos_iff_ne_zero.mp (Finset.mem_filter.mp h₂).2
          have := congrArg Fin.succ heq
          simpa [Fin.succ_pred] using this)
        (fun k _ => ⟨k.succ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_pos k⟩,
          Fin.pred_succ k⟩)
        (fun j hj => by
          have hj0 : j ≠ 0 := Fin.pos_iff_ne_zero.mp (Finset.mem_filter.mp hj).2
          have hs : (j.pred hj0).succ = j := Fin.succ_pred j hj0
          simp only [a']
          have hcons : Fin.cons (α := fun _ => ZMod 2) ξ x' j = x' (j.pred hj0) := by
            conv_lhs => rw [← hs]
            exact Fin.cons_succ (α := fun _ => ZMod 2) ξ x' (j.pred hj0)
          rw [hcons, hs])
    have hrows : ∀ i : Fin n,
        ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i.succ < j),
          x' i * A i.succ j * Fin.cons (α := fun _ => ZMod 2) ξ x' j =
        ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
          x' i * A' i j * x' j := by
      intro i
      refine Finset.sum_bij (fun j hj => j.pred (by
          intro h0
          have hlt := (Finset.mem_filter.mp hj).2
          rw [h0] at hlt
          exact not_lt_of_ge (Fin.zero_le _) hlt))
        (fun j hj => by
          have hlt := (Finset.mem_filter.mp hj).2
          have hj0 : j ≠ 0 := by
            intro h0; rw [h0] at hlt; exact not_lt_of_ge (Fin.zero_le _) hlt
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩
          rw [← Fin.succ_lt_succ_iff, Fin.succ_pred j hj0]
          exact hlt)
        (fun j₁ h₁ j₂ h₂ heq => by
          have hj1 : j₁ ≠ 0 := by
            intro h0; have := (Finset.mem_filter.mp h₁).2; rw [h0] at this; exact not_lt_of_ge (Fin.zero_le _) this
          have hj2 : j₂ ≠ 0 := by
            intro h0; have := (Finset.mem_filter.mp h₂).2; rw [h0] at this; exact not_lt_of_ge (Fin.zero_le _) this
          have := congrArg Fin.succ heq
          simpa [Fin.succ_pred] using this)
        (fun k hk => ⟨k.succ,
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, Fin.succ_lt_succ_iff.mpr (Finset.mem_filter.mp hk).2⟩,
          Fin.pred_succ k⟩)
        (fun j hj => by
          have hj0 : j ≠ 0 := by
            intro h0; have := (Finset.mem_filter.mp hj).2; rw [h0] at this; exact not_lt_of_ge (Fin.zero_le _) this
          have hs : (j.pred hj0).succ = j := Fin.succ_pred j hj0
          simp only [A', Matrix.of_apply]
          have hcons : Fin.cons (α := fun _ => ZMod 2) ξ x' j = x' (j.pred hj0) := by
            conv_lhs => rw [← hs]
            exact Fin.cons_succ (α := fun _ => ZMod 2) ξ x' (j.pred hj0)
          rw [hcons, hs])
    rw [hrow0, Finset.sum_congr rfl fun i _ => hrows i]
    have hcomb : (∑ i : Fin n, y' i * x' i) + (∑ i : Fin n, ξ * a' i * x' i) =
        ∑ i : Fin n, (y' i + ξ * a' i) * x' i := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    dsimp [υ, y'] at *
    linear_combination hcomb
  have hsum0 :
      ∑ x' : Fin n → ZMod 2,
        (-1 : ℝ) ^ (((∑ i : Fin (n + 1), y i * e (0, x') i) +
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i < j),
            e (0, x') i * A i j * e (0, x') j).val) =
      ∑ x' : Fin n → ZMod 2,
        (-1 : ℝ) ^ (((∑ i : Fin n, y' i * x' i) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            x' i * A' i j * x' j).val) := by
    refine Finset.sum_congr rfl fun x' _ => ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hexp_split 0 x']
    simp
  have hsum1 :
      ∑ x' : Fin n → ZMod 2,
        (-1 : ℝ) ^ (((∑ i : Fin (n + 1), y i * e (1, x') i) +
          ∑ i : Fin (n + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (n + 1) => i < j),
            e (1, x') i * A i j * e (1, x') j).val) =
      (-1 : ℝ) ^ υ.val *
      ∑ x' : Fin n → ZMod 2,
        (-1 : ℝ) ^ (((∑ i : Fin n, (y' + a') i * x' i) +
          ∑ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j : Fin n => i < j),
            x' i * A' i j * x' j).val) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x' _ => ?_
    dsimp only [e, Equiv.coe_fn_mk]
    rw [hexp_split 1 x', mul_one, neg_one_pow_zmod2_add]
    simp [Pi.add_apply]
  rw [hsum0, hsum1, pow_succ]
  ring

/-- Helper: no natural number squared equals an odd power of 2. -/
private theorem sq_ne_two_pow_odd : ∀ (m k : ℕ), k ^ 2 ≠ 2 ^ (2 * m + 1) := by
  intro m
  induction m with
  | zero =>
    intro k hk
    norm_num at hk
    have hlt : k < 2 := by
      by_contra hge
      push Not at hge
      nlinarith
    interval_cases k <;> omega
  | succ m ih =>
    intro k hk
    have heven : 2 ∣ k ^ 2 := by
      rw [hk, show 2 * (m + 1) + 1 = (2 * m + 2) + 1 by omega, pow_succ]
      exact dvd_mul_left 2 _
    have h2k : 2 ∣ k := Nat.Prime.dvd_of_dvd_pow Nat.prime_two heven
    rcases h2k with ⟨j, rfl⟩
    have hj : j ^ 2 = 2 ^ (2 * m + 1) := by
      have hpow : 2 ^ (2 * (m + 1) + 1) = 4 * 2 ^ (2 * m + 1) := by
        rw [show 2 * (m + 1) + 1 = (2 * m + 1) + 2 by omega, pow_add]; ring
      rw [hpow] at hk
      linarith
    exact ih j hj

/-- **Appendix B — Odd-`n` impossibility**:
For every odd number of qubits `n = 2m + 1`, no graph-state overlap `graphOverlap (2m + 1) y A`
can satisfy `|R_n(y, A)| = 2 ^ (-(n : ℝ) / 2)`. Thus the Maassen–Uffink bound for any pair of
graph-state bases on an odd number of qubits is never maximally strong. -/
theorem appendixB_odd_never_maximally_strong (m : ℕ) (y : Fin (2 * m + 1) → ZMod 2)
    (A : Matrix (Fin (2 * m + 1)) (Fin (2 * m + 1)) (ZMod 2)) :
    |graphOverlap (2 * m + 1) y A| ≠ (2 : ℝ) ^ (-((2 * m + 1 : ℕ) : ℝ) / 2) := by
  intro heq
  -- Express `graphOverlap` as `z / 2^(2m+1)` for an integer `z`.
  let z : ℤ := ∑ x : Fin (2 * m + 1) → ZMod 2,
    (-1 : ℤ) ^ (((∑ i : Fin (2 * m + 1), y i * x i) +
      ∑ i : Fin (2 * m + 1), ∑ j ∈ Finset.univ.filter (fun j : Fin (2 * m + 1) => i < j),
        x i * A i j * x j).val)
  have hcast : graphOverlap (2 * m + 1) y A = (z : ℝ) / (2 : ℝ) ^ (2 * m + 1) := by
    unfold graphOverlap
    rw [one_div, div_eq_inv_mul]
    congr 1
    dsimp [z]
    push_cast
    rfl
  rw [hcast, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 1))] at heq
  have hsq : (|((z : ℝ))| / (2 : ℝ) ^ (2 * m + 1)) ^ 2 =
      ((2 : ℝ) ^ (-((2 * m + 1 : ℕ) : ℝ) / 2)) ^ 2 := congrArg (· ^ 2) heq
  have hrhs : ((2 : ℝ) ^ (-((2 * m + 1 : ℕ) : ℝ) / 2)) ^ 2 =
      ((2 : ℝ) ^ (2 * m + 1))⁻¹ := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    have hexp : (-((2 * m + 1 : ℕ) : ℝ) / 2) * (2 : ℕ) = -((2 * m + 1 : ℕ) : ℝ) := by
      push_cast; ring
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast]
  rw [div_pow, sq_abs, hrhs] at hsq
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ (2 * m + 1) := by positivity
  have hmul : (z : ℝ) ^ 2 = (2 : ℝ) ^ (2 * m + 1) := by
    have h1 := (div_eq_iff (pow_ne_zero 2 h2pos.ne')).mp hsq
    have h2 : ((2 : ℝ) ^ (2 * m + 1))⁻¹ * ((2 : ℝ) ^ (2 * m + 1)) ^ 2 = (2 : ℝ) ^ (2 * m + 1) := by
      field_simp [h2pos.ne']
    linarith
  have hnat : (z.natAbs : ℝ) ^ 2 = ((2 ^ (2 * m + 1) : ℕ) : ℝ) := by
    push_cast
    rw [← hmul]
    simp
  have hnat_eq : z.natAbs ^ 2 = 2 ^ (2 * m + 1) := by
    exact_mod_cast hnat
  exact sq_ne_two_pow_odd m z.natAbs hnat_eq

/-- Adjacency matrix of the complete graph `K_n` on `n` vertices (`A i j = 1` iff `i ≠ j`). -/
def completeGraphAdj (n : ℕ) : Matrix (Fin n) (Fin n) (ZMod 2) :=
  Matrix.of fun i j => if i = j then 0 else 1

/-- **Appendix B, Eq. (B6)** — Exact maximal-strength overlap for complete graphs on every even
number of qubits `n = 2m`: `|R_{2m}(y, K_{2m})| = 2^(-m) = 2^(-n/2)` for all `y : Fin (2m) → ZMod 2`. -/
theorem appendixB_complete_graph_even_eqB6 (m : ℕ) :
    ∀ y : Fin (2 * m) → ZMod 2,
      |graphOverlap (2 * m) y (completeGraphAdj (2 * m))| = (1 / 2 : ℝ) ^ m := by
  induction m with
  | zero =>
    intro y
    unfold graphOverlap
    simp
  | succ m ih =>
    intro y
    -- Apply Eq. (B5) twice to peel off vertices `0` and `1` of `K_{2m+2}`!
    have hstep1 := appendixB_recurrence_eqB5 (2 * m + 1) y (completeGraphAdj (2 * m + 2))
    dsimp only at hstep1
    set υ₀ : ZMod 2 := y 0
    set y₁ : Fin (2 * m + 1) → ZMod 2 := fun i => y i.succ
    set ones₁ : Fin (2 * m + 1) → ZMod 2 := fun _ => 1
    have ha₁ : (fun i : Fin (2 * m + 1) => completeGraphAdj (2 * m + 2) 0 i.succ) = ones₁ := by
      funext i; simp [completeGraphAdj, ones₁, Ne.symm (Fin.succ_ne_zero i)]
    have hA₁ : (Matrix.of fun i j : Fin (2 * m + 1) =>
        completeGraphAdj (2 * m + 2) i.succ j.succ) = completeGraphAdj (2 * m + 1) := by
      ext i j; simp [completeGraphAdj, Fin.succ_inj]
    rw [ha₁, hA₁] at hstep1
    have hstep2a := appendixB_recurrence_eqB5 (2 * m) y₁ (completeGraphAdj (2 * m + 1))
    have hstep2b := appendixB_recurrence_eqB5 (2 * m) (y₁ + ones₁) (completeGraphAdj (2 * m + 1))
    dsimp only at hstep2a hstep2b
    set υ₁ : ZMod 2 := y₁ 0
    set y₂ : Fin (2 * m) → ZMod 2 := fun i => y₁ i.succ
    set ones₂ : Fin (2 * m) → ZMod 2 := fun _ => 1
    have ha₂ : (fun i : Fin (2 * m) => completeGraphAdj (2 * m + 1) 0 i.succ) = ones₂ := by
      funext i; simp [completeGraphAdj, ones₂, Ne.symm (Fin.succ_ne_zero i)]
    have hA₂ : (Matrix.of fun i j : Fin (2 * m) =>
        completeGraphAdj (2 * m + 1) i.succ j.succ) = completeGraphAdj (2 * m) := by
      ext i j; simp [completeGraphAdj, Fin.succ_inj]
    rw [ha₂, hA₂] at hstep2a hstep2b
    have hyb_succ : (fun i : Fin (2 * m) => (y₁ + ones₁) i.succ) = y₂ + ones₂ := by
      funext i; rfl
    have hyb_add : (y₂ + ones₂) + ones₂ = y₂ := by
      funext i
      simp only [Pi.add_apply, ones₂]
      have h11 : (1 : ZMod 2) + 1 = 0 := by decide
      rw [add_assoc, h11, add_zero]
    have hneg_sign : (-1 : ℝ) ^ ((y₁ + ones₁) 0).val = -((-1 : ℝ) ^ υ₁.val) := by
      change (-1 : ℝ) ^ (υ₁ + 1).val = -((-1 : ℝ) ^ υ₁.val)
      rw [neg_one_pow_zmod2_add]
      norm_num [show (1 : ZMod 2).val = 1 from rfl]
    rw [hyb_succ, hyb_add, hneg_sign] at hstep2b
    change |graphOverlap ((2 * m + 1) + 1) y (completeGraphAdj (2 * m + 2))| = (1 / 2 : ℝ) ^ (m + 1)
    rw [hstep1, hstep2a, hstep2b]
    have hred :
        (1 / 2 : ℝ) * ((1 / 2 : ℝ) * graphOverlap (2 * m) y₂ (completeGraphAdj (2 * m)) +
          (1 / 2 : ℝ) * (-1 : ℝ) ^ υ₁.val * graphOverlap (2 * m) (y₂ + ones₂) (completeGraphAdj (2 * m))) +
        (1 / 2 : ℝ) * (-1 : ℝ) ^ υ₀.val *
          ((1 / 2 : ℝ) * graphOverlap (2 * m) (y₂ + ones₂) (completeGraphAdj (2 * m)) +
            (1 / 2 : ℝ) * -(-1 : ℝ) ^ υ₁.val * graphOverlap (2 * m) y₂ (completeGraphAdj (2 * m))) =
        if υ₀ = υ₁ then
          (1 / 2 : ℝ) * (-1 : ℝ) ^ υ₀.val * graphOverlap (2 * m) (y₂ + ones₂) (completeGraphAdj (2 * m))
        else
          (1 / 2 : ℝ) * graphOverlap (2 * m) y₂ (completeGraphAdj (2 * m)) := by
      rcases zmod2_eq_zero_or_one υ₀ with h0 | h0 <;> rcases zmod2_eq_zero_or_one υ₁ with h1 | h1 <;>
        rw [h0, h1] <;>
        norm_num [show (0 : ZMod 2).val = 0 from rfl, show (1 : ZMod 2).val = 1 from rfl] <;>
        ring
    rw [hred]
    split_ifs with h01
    · rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), abs_pow, abs_neg, abs_one,
        one_pow, mul_one, ih (y₂ + ones₂), pow_succ']
    · rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2), ih y₂, pow_succ']

end AppendixBGraphStates

end QatlibQuantumInformation.Papers.StabilizerEUR12

