module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Tactic

/-!
# Metric Uncertainty Relations and Information Locking (Fawzi, Hayden, Sen 2013)

Formalization of the core structural theorems of:
  Omar Fawzi, Patrick Hayden, and Pranab Sen,
  "From Low-Distortion Norm Embeddings to Explicit Uncertainty Relations and
   Efficient Information Locking",
  Journal of the ACM 60(6), Article 44 (2013), arXiv:1010.3007v4.

## Main Results Formalized
1. **Eq. (2)** (`tvDist_between_fidelity`): Fuchs–van de Graaf bounds
   `1 - F(p, q) ≤ Δ(p, q) ≤ √(1 - F(p, q)²)`.
2. **Uniform Fannes–Audenaert Inequality (Eq. (3) specialization)**
   (`shannonEntropy_ge_unif_fannes`, `shannonEntropy_ge_of_tvDist_le`):
   `H₂(p) ≥ (1 - Δ(p, unif)) log₂ d - h₂(Δ(p, unif))` and monotonicity in `ε ∈ [0, 1]`.
3. **Definition 2.1 & Mixed-State Remark** (`SatisfiesMetricUR`, `metricUR_mixed_states`):
   Pure-state `ε`-metric uncertainty relations extend to all mixed bipartite states `ρ`.
4. **Proposition 2.2** (`metricUR_implies_entropicUR_prop2_2`):
   Every `ε`-metric uncertainty relation implies the entropic uncertainty relation
   `(1/t) ∑_k H₂(p_{U_k |ψ⟩}) ≥ (1 - ε) log₂ dA - h₂(ε)`.
5. **Definition 2.3 & Eqs. (6)–(8)** (`l1l2Norm`, `fidelity_unif_eq_l1l2Norm_eq6`,
   `metricUR_l1l2_embedding_bounds_eq7_eq8`):
   Exact identity `F(p^A_{U|ψ⟩}, unif([dA])) = (1/√dA) ‖U|ψ⟩‖_{ℓ₁(ℓ₂)}` and
   low-distortion embedding bounds `(1 - ε) √(t dA) ≤ ‖Φ‖_{ℓ₁^{AK}(ℓ₂^B)} ≤ √(t dA)`.
6. **Definition 3.1 & Proposition 3.2** (`IsLockingScheme`,
   `locking_implies_accessible_info_bound_prop3_2`):
   Any `ε`-locking scheme satisfies accessible-information bound `I(X; I) ≤ ε n + h₂(ε)`
   for every POVM `{M_i}`.
7. **Theorem 3.3** (`lockingEncoding_isDensityMat`, `lockingEncoding_orthogonal`,
   `lockingEncoding_diff_sq`, `metricUR_implies_uniform_locking_thm3_3`,
   `metricUR_implies_minEntropy_locking_thm3_3`):
   Any `ε`-metric uncertainty relation `{U_k}` on `A ⊗ B` (`dA = 2^n`) yields an
   `ε`-locking scheme `E(x, k) = (1/dB) ∑_b U_k† (|x⟩⟨x| ⊗ |b⟩⟨b|) U_k` that is also
   `(ℓ, 2ε / (2^(ℓ - n) - ε))`-locking for every min-entropy `ℓ` with `2^(ℓ - n) > ε`
   and every positive semidefinite POVM element `M`.
-/

@[expose] public section

namespace QatlibQuantumInformation.Papers.MetricUR13

open scoped BigOperators ComplexOrder Matrix

/-!
## Section 1: Classical Distributions, Trace Distance, Fidelity, and Entropy
-/

/-- A discrete probability distribution on a finite type `α`. -/
def IsProbDist {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x : α, p x = 1

/-- Uniform probability distribution on `Fin d`. -/
noncomputable def unifDist (d : ℕ) : Fin d → ℝ := fun _ => (1 : ℝ) / d

theorem isProbDist_unifDist {d : ℕ} (hd : 0 < d) : IsProbDist (unifDist d) := by
  refine ⟨fun _ => div_nonneg (by norm_num) (Nat.cast_nonneg d), ?_⟩
  simp only [unifDist, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hd)
  field_simp [hd0]

/-- Classical trace distance (total variation distance) `Δ(p, q) = (1/2) ∑_x |p x - q x|`. -/
noncomputable def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |p x - q x|

/-- Classical fidelity (Bhattacharyya coefficient) `F(p, q) = ∑_x √(p x * q x)`. -/
noncomputable def clFidelity {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  ∑ x : α, Real.sqrt (p x * q x)

/-- Base-2 Shannon entropy `H₂(p) = (∑_x negMulLog (p x)) / log 2`. -/
noncomputable def shannonEntropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  (∑ x : α, Real.negMulLog (p x)) / Real.log 2

/-- Binary entropy function `h₂(x) = (-x log x - (1 - x) log(1 - x)) / log 2`. -/
noncomputable def binEntropy (x : ℝ) : ℝ :=
  (Real.negMulLog x + Real.negMulLog (1 - x)) / Real.log 2

theorem tvDist_nonneg {α : Type*} [Fintype α] (p q : α → ℝ) : 0 ≤ tvDist p q :=
  mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => abs_nonneg _)

theorem tvDist_symm {α : Type*} [Fintype α] (p q : α → ℝ) : tvDist p q = tvDist q p := by
  simp only [tvDist]
  congr 1
  refine Finset.sum_congr rfl fun x _ => abs_sub_comm _ _

theorem tvDist_triangle {α : Type*} [Fintype α] (p q r : α → ℝ) :
    tvDist p r ≤ tvDist p q + tvDist q r := by
  simp only [tvDist, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun x _ => abs_sub_le (p x) (q x) (r x)

theorem tvDist_le_one {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) : tvDist p q ≤ 1 := by
  have hle : ∑ x : α, |p x - q x| ≤ ∑ x : α, (p x + q x) := by
    refine Finset.sum_le_sum fun x _ => ?_
    have h1 := hp.1 x
    have h2 := hq.1 x
    rw [abs_le]; constructor <;> linarith
  rw [Finset.sum_add_distrib, hp.2, hq.2] at hle
  simp only [tvDist]
  linarith

theorem tvDist_convex_sum {α ι : Type*} [Fintype α] [Fintype ι]
    (w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) (hw_sum : ∑ i : ι, w i = 1)
    (p : ι → α → ℝ) (q : α → ℝ) :
    tvDist (fun x => ∑ i : ι, w i * p i x) q ≤ ∑ i : ι, w i * tvDist (p i) q := by
  simp only [tvDist]
  calc (1 / 2 : ℝ) * ∑ x : α, |(∑ i : ι, w i * p i x) - q x|
      = (1 / 2 : ℝ) * ∑ x : α, |∑ i : ι, w i * (p i x - q x)| := by
        congr 1
        refine Finset.sum_congr rfl fun x _ => ?_
        congr 1
        simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hw_sum, one_mul]
    _ ≤ (1 / 2 : ℝ) * ∑ x : α, ∑ i : ι, w i * |p i x - q x| := by
        refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => ?_) (by norm_num)
        calc |∑ i : ι, w i * (p i x - q x)|
            ≤ ∑ i : ι, |w i * (p i x - q x)| := Finset.abs_sum_le_sum_abs _ _
          _ = ∑ i : ι, w i * |p i x - q x| := by
              refine Finset.sum_congr rfl fun i _ => by rw [abs_mul, abs_of_nonneg (hw i)]
    _ = ∑ i : ι, w i * ((1 / 2 : ℝ) * ∑ x : α, |p i x - q x|) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum]; ring

/-- Positive-part characterization: `Δ(p, q) = ∑_x max (p x - q x) 0 = ∑_x max (q x - p x) 0`. -/
theorem tvDist_eq_sum_max_sub {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∑ x : α, p x = 1) (hq : ∑ x : α, q x = 1) :
    tvDist p q = ∑ x : α, max (p x - q x) 0 ∧
    tvDist p q = ∑ x : α, max (q x - p x) 0 := by
  have hdiff : ∑ x : α, (p x - q x) = 0 := by
    rw [Finset.sum_sub_distrib, hp, hq, sub_self]
  have hpos_neg : ∀ x : α, p x - q x = max (p x - q x) 0 - max (q x - p x) 0 := fun x => by
    by_cases h : p x ≤ q x
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have habs : ∀ x : α, |p x - q x| = max (p x - q x) 0 + max (q x - p x) 0 := fun x => by
    by_cases h : p x ≤ q x
    · rw [abs_of_nonpos (by linarith), max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [abs_of_pos (by linarith), max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  have heq : ∑ x : α, max (p x - q x) 0 = ∑ x : α, max (q x - p x) 0 := by
    have h0 : ∑ x : α, (max (p x - q x) 0 - max (q x - p x) 0) = 0 := by
      simpa [← hpos_neg] using hdiff
    rw [Finset.sum_sub_distrib] at h0
    linarith
  have hsum : ∑ x : α, |p x - q x| =
      (∑ x : α, max (p x - q x) 0) + (∑ x : α, max (q x - p x) 0) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun x _ => habs x
  simp only [tvDist]
  constructor <;> linarith

/-- Bounded-weight expectation bound: if `0 ≤ w x ≤ M` for all `x`, then
`|∑_x w x * (p x - q x)| ≤ M * Δ(p, q)`. -/
theorem abs_sum_mul_sub_le_tvDist {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : ∑ x : α, p x = 1) (hq : ∑ x : α, q x = 1)
    {w : α → ℝ} {M : ℝ} (hw_nn : ∀ x, 0 ≤ w x) (hw_le : ∀ x, w x ≤ M) :
    |∑ x : α, w x * (p x - q x)| ≤ M * tvDist p q := by
  obtain ⟨hpos, hneg⟩ := tvDist_eq_sum_max_sub hp hq
  have hdecomp : ∀ x, w x * (p x - q x) =
      w x * max (p x - q x) 0 - w x * max (q x - p x) 0 := fun x => by
    by_cases h : p x ≤ q x
    · rw [max_eq_right (by linarith), max_eq_left (by linarith)]; ring
    · rw [max_eq_left (by linarith), max_eq_right (by linarith)]; ring
  simp_rw [hdecomp, Finset.sum_sub_distrib]
  have h1 : 0 ≤ ∑ x : α, w x * max (p x - q x) 0 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw_nn x) (le_max_right _ _)
  have h2 : 0 ≤ ∑ x : α, w x * max (q x - p x) 0 :=
    Finset.sum_nonneg fun x _ => mul_nonneg (hw_nn x) (le_max_right _ _)
  have hu1 : ∑ x : α, w x * max (p x - q x) 0 ≤ M * tvDist p q := by
    rw [hpos, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hw_le x) (le_max_right _ _)
  have hu2 : ∑ x : α, w x * max (q x - p x) 0 ≤ M * tvDist p q := by
    rw [hneg, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (hw_le x) (le_max_right _ _)
  rw [abs_le]; constructor <;> linarith

/-- **Eq. (2) of Fawzi–Hayden–Sen 2013 (Fuchs–van de Graaf for classical distributions)**:
`1 - F(p, q) ≤ Δ(p, q) ≤ √(1 - F(p, q)²)`. -/
theorem tvDist_between_fidelity {α : Type*} [Fintype α] {p q : α → ℝ}
    (hp : IsProbDist p) (hq : IsProbDist q) :
    1 - clFidelity p q ≤ tvDist p q ∧
    tvDist p q ≤ Real.sqrt (1 - (clFidelity p q) ^ 2) := by
  have hsqrt_mul : ∀ x, Real.sqrt (p x * q x) = Real.sqrt (p x) * Real.sqrt (q x) :=
    fun x => Real.sqrt_mul (hp.1 x) (q x)
  have hF_nn : 0 ≤ clFidelity p q :=
    Finset.sum_nonneg fun x _ => Real.sqrt_nonneg _
  -- Lower bound: `1 - F(p, q) ≤ Δ(p, q)` since `min(a, b) ≤ √(a b)` and `|a - b| = a + b - 2 min(a, b)`.
  have hlower : 1 - clFidelity p q ≤ tvDist p q := by
    have hpt : ∀ x, (p x + q x) - 2 * Real.sqrt (p x * q x) ≤ |p x - q x| := fun x => by
      have hmin : min (p x) (q x) ≤ Real.sqrt (p x * q x) := by
        by_cases h : p x ≤ q x
        · rw [min_eq_left h]
          calc p x = Real.sqrt (p x * p x) := (Real.sqrt_mul_self (hp.1 x)).symm
            _ ≤ Real.sqrt (p x * q x) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left h (hp.1 x))
        · rw [min_eq_right (le_of_not_ge h)]
          calc q x = Real.sqrt (q x * q x) := (Real.sqrt_mul_self (hq.1 x)).symm
            _ ≤ Real.sqrt (p x * q x) :=
                Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (le_of_not_ge h) (hq.1 x))
      have habs : |p x - q x| = p x + q x - 2 * min (p x) (q x) := by
        by_cases h : p x ≤ q x
        · rw [abs_of_nonpos (by linarith), min_eq_left h]; ring
        · rw [abs_of_pos (by linarith), min_eq_right (by linarith)]; ring
      linarith
    have hsum := Finset.sum_le_sum (s := Finset.univ) fun x _ => hpt x
    simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
      hp.2, hq.2] at hsum
    simp only [tvDist, clFidelity]
    linarith
  -- Upper bound: `Δ(p, q)² ≤ 1 - F(p, q)²` via Cauchy–Schwarz on `|p - q| = |√p - √q| * (√p + √q)`.
  have hupper : tvDist p q ≤ Real.sqrt (1 - (clFidelity p q) ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
      (fun x => |Real.sqrt (p x) - Real.sqrt (q x)|)
      (fun x => Real.sqrt (p x) + Real.sqrt (q x))
    have hprod : ∑ x : α, |Real.sqrt (p x) - Real.sqrt (q x)| * (Real.sqrt (p x) + Real.sqrt (q x)) =
        ∑ x : α, |p x - q x| := by
      refine Finset.sum_congr rfl fun x _ => ?_
      have hsum_nn : 0 ≤ Real.sqrt (p x) + Real.sqrt (q x) :=
        add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      rw [← abs_of_nonneg hsum_nn, ← abs_mul]
      congr 1
      have hsp := Real.sq_sqrt (hp.1 x)
      have hsq := Real.sq_sqrt (hq.1 x)
      nlinarith
    have hsq1 : ∑ x : α, |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2 = 2 - 2 * clFidelity p q := by
      have hterm : ∀ x, |Real.sqrt (p x) - Real.sqrt (q x)| ^ 2 =
          p x + q x - 2 * Real.sqrt (p x * q x) := fun x => by
        rw [sq_abs, sub_sq, Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x), hsqrt_mul x]; ring
      simp_rw [hterm, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
        hp.2, hq.2, clFidelity]
      ring
    have hsq2 : ∑ x : α, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 = 2 + 2 * clFidelity p q := by
      have hterm : ∀ x, (Real.sqrt (p x) + Real.sqrt (q x)) ^ 2 =
          p x + q x + 2 * Real.sqrt (p x * q x) := fun x => by
        rw [add_sq, Real.sq_sqrt (hp.1 x), Real.sq_sqrt (hq.1 x), hsqrt_mul x]; ring
      simp_rw [hterm, Finset.sum_add_distrib, ← Finset.mul_sum, hp.2, hq.2, clFidelity]
      ring
    rw [hprod, hsq1, hsq2] at hcs
    have hsq_le : (tvDist p q) ^ 2 ≤ 1 - (clFidelity p q) ^ 2 := by
      simp only [tvDist]
      nlinarith
    calc tvDist p q = Real.sqrt ((tvDist p q) ^ 2) := (Real.sqrt_sq (tvDist_nonneg p q)).symm
      _ ≤ Real.sqrt (1 - (clFidelity p q) ^ 2) := Real.sqrt_le_sqrt hsq_le
  exact ⟨hlower, hupper⟩

theorem shannonEntropy_nonneg {α : Type*} [Fintype α] {p : α → ℝ} (hp : IsProbDist p) :
    0 ≤ shannonEntropy p := by
  refine div_nonneg (Finset.sum_nonneg fun x _ => ?_) (Real.log_nonneg (by norm_num))
  have hx0 : 0 ≤ p x := hp.1 x
  have hx1 : p x ≤ 1 := by
    have hle : p x ≤ ∑ y : α, p y :=
      Finset.single_le_sum (fun y _ => hp.1 y) (Finset.mem_univ x)
    linarith [hp.2]
  exact Real.negMulLog_nonneg hx0 hx1

theorem shannonEntropy_unif {d : ℕ} (hd : 0 < d) :
    shannonEntropy (unifDist d) = Real.logb 2 d := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hd0 : (d : ℝ) ≠ 0 := ne_of_gt hd_pos
  simp only [shannonEntropy, unifDist, Real.negMulLog, Real.logb,
    Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, one_div, Real.log_inv]
  congr 1
  field_simp [hd0]

/-- Classical marginal monotonicity of Shannon entropy: `H₂(p_A) ≤ H₂(p_{AB})`. -/
theorem shannonEntropy_marginal_le {α β : Type*} [Fintype α] [Fintype β]
    {p : α × β → ℝ} (hp : IsProbDist p) :
    shannonEntropy (fun a => ∑ b : β, p (a, b)) ≤ shannonEntropy p := by
  refine div_le_div_of_nonneg_right ?_ (Real.log_nonneg (by norm_num))
  rw [Fintype.sum_prod_type]
  refine Finset.sum_le_sum fun a _ => ?_
  have hmarg_nn : 0 ≤ ∑ b : β, p (a, b) := Finset.sum_nonneg fun b _ => hp.1 (a, b)
  simp only [Real.negMulLog]
  have hle : -(∑ b : β, p (a, b)) * Real.log (∑ b : β, p (a, b)) =
      ∑ b : β, -p (a, b) * Real.log (∑ b' : β, p (a, b')) := by
    rw [← Finset.sum_mul, Finset.sum_neg_distrib]
  rw [hle]
  refine Finset.sum_le_sum fun b _ => ?_
  by_cases h0 : p (a, b) = 0
  · simp [h0]
  · have hpos : 0 < p (a, b) := lt_of_le_of_ne (hp.1 (a, b)) (Ne.symm h0)
    have hle_sum : p (a, b) ≤ ∑ b' : β, p (a, b') :=
      Finset.single_le_sum (fun b' _ => hp.1 (a, b')) (Finset.mem_univ b)
    have hlog : Real.log (p (a, b)) ≤ Real.log (∑ b' : β, p (a, b')) :=
      Real.log_le_log hpos hle_sum
    nlinarith

/-- Binary entropy lower bound function `g_d(x) = (1 - x) log₂ d - h₂(x)`. -/
noncomputable def fannesLowerBound (d : ℕ) (x : ℝ) : ℝ :=
  (1 - x) * Real.logb 2 d - binEntropy x

theorem fannesLowerBound_at_one (d : ℕ) : fannesLowerBound d 1 = 0 := by
  simp [fannesLowerBound, binEntropy]

theorem fannesLowerBound_convexOn (d : ℕ) :
    ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fannesLowerBound d) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => (1 - x) * Real.logb 2 d) := by
    refine ⟨convex_Icc 0 1, fun x _ y _ a b ha hb hab => ?_⟩
    simp only [smul_eq_mul]
    have : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
    rw [this]; ring_nf; rfl
  have hneg1 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => -Real.negMulLog x) :=
    (Real.concaveOn_negMulLog.subset (fun x hx => hx.1) (convex_Icc 0 1)).neg
  have hneg2 : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => -Real.negMulLog (1 - x)) := by
    refine ⟨convex_Icc 0 1, fun x hx y hy a b ha hb hab => ?_⟩
    have hlin : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
    have hcc := Real.concaveOn_negMulLog.2 (show 0 ≤ 1 - x by linarith [hx.2])
      (show 0 ≤ 1 - y by linarith [hy.2]) ha hb hab
    simp only [smul_eq_mul] at hcc ⊢
    rw [hlin]; linarith
  have hbin : ConvexOn ℝ (Set.Icc (0 : ℝ) 1) (fun x : ℝ => -binEntropy x) := by
    have heq : (fun x : ℝ => -binEntropy x) =
        fun x => (Real.log 2)⁻¹ * ((-Real.negMulLog x) + (-Real.negMulLog (1 - x))) := by
      funext x; simp only [binEntropy]; ring
    rw [heq]
    exact (hneg1.add hneg2).smul (inv_nonneg.mpr (le_of_lt hlog2_pos))
  have heq_f : fannesLowerBound d = fun x => (1 - x) * Real.logb 2 d + (-binEntropy x) := by
    funext x; simp only [fannesLowerBound, sub_eq_add_neg]
  rw [heq_f]
  exact h1.add hbin

/-- Monotonicity of the nonnegative envelope of `fannesLowerBound`:
if `0 ≤ δ ≤ ε ≤ 1`, `0 ≤ H`, and `fannesLowerBound d δ ≤ H`, then `fannesLowerBound d ε ≤ H`. -/
theorem fannesLowerBound_le_of_le {d : ℕ} {δ ε H : ℝ}
    (hδ0 : 0 ≤ δ) (hδε : δ ≤ ε) (hε1 : ε ≤ 1)
    (hH0 : 0 ≤ H) (hH : fannesLowerBound d δ ≤ H) :
    fannesLowerBound d ε ≤ H := by
  by_cases hδ1 : δ = 1
  · have hεeq : ε = 1 := le_antisymm hε1 (hδ1 ▸ hδε)
    rw [hεeq, fannesLowerBound_at_one]; exact hH0
  · have hden : 0 < 1 - δ := by
      have : δ < 1 := lt_of_le_of_ne (hδε.trans hε1) hδ1
      linarith
    set t : ℝ := (ε - δ) / (1 - δ)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) (le_of_lt hden)
    have ht1 : 0 ≤ 1 - t := by
      have htle : t ≤ 1 := (div_le_one hden).mpr (by linarith)
      linarith
    have hcomb : (1 - t) * δ + t * 1 = ε := by
      simp only [t]; field_simp [ne_of_gt hden]; ring
    have hconv := (fannesLowerBound_convexOn d).2
      ⟨hδ0, hδε.trans hε1⟩ ⟨by norm_num, le_refl 1⟩ ht1 ht0 (by ring)
    simp only [smul_eq_mul, hcomb, fannesLowerBound_at_one, mul_zero, add_zero] at hconv
    calc fannesLowerBound d ε ≤ (1 - t) * fannesLowerBound d δ := hconv
      _ ≤ (1 - t) * H := mul_le_mul_of_nonneg_left hH ht1
      _ ≤ 1 * H := mul_le_mul_of_nonneg_right (by linarith) hH0
      _ = H := one_mul H

/-- **Eq. (3) Specialization (Uniform Fannes–Audenaert Inequality)**:
For every distribution `p` on `Fin d` (`d ≥ 1`),
`H₂(p) ≥ (1 - Δ(p, unif)) log₂ d - h₂(Δ(p, unif))`. -/
theorem shannonEntropy_ge_unif_fannes {d : ℕ} (hd : 0 < d) {p : Fin d → ℝ} (hp : IsProbDist p) :
    fannesLowerBound d (tvDist p (unifDist d)) ≤ shannonEntropy p := by
  set δ := tvDist p (unifDist d)
  have hδ0 : 0 ≤ δ := tvDist_nonneg _ _
  have hδ1 : δ ≤ 1 := tvDist_le_one hp (isProbDist_unifDist hd)
  by_cases h0 : δ = 0
  · have hpeq : p = unifDist d := by
      funext x
      have hsum0 : ∑ y : Fin d, |p y - unifDist d y| = 0 := by
        simp only [δ, tvDist] at h0; linarith
      have hx0 : |p x - unifDist d x| = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun y _ => abs_nonneg _).mp hsum0 x (Finset.mem_univ x)
      linarith [abs_eq_zero.mp hx0]
    rw [h0, hpeq, shannonEntropy_unif hd]
    simp [fannesLowerBound, binEntropy]
  · by_cases h1 : δ = 1
    · rw [h1, fannesLowerBound_at_one]
      exact shannonEntropy_nonneg hp
    · have hδ_pos : 0 < δ := lt_of_le_of_ne hδ0 (Ne.symm h0)
      have h1δ_pos : 0 < 1 - δ := by
        have : δ < 1 := lt_of_le_of_ne hδ1 h1
        linarith
      have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      -- Split `p = (1 - δ) w + δ q` with `w(x) = min(p x, 1/d) / (1 - δ)` and `q(x) = max(p x - 1/d, 0) / δ`.
      let w : Fin d → ℝ := fun x => min (p x) (unifDist d x) / (1 - δ)
      let q : Fin d → ℝ := fun x => max (p x - unifDist d x) 0 / δ
      have hsplit : ∀ x, p x = (1 - δ) * w x + δ * q x := fun x => by
        simp only [w, q]
        rw [mul_div_cancel₀ _ (ne_of_gt h1δ_pos), mul_div_cancel₀ _ (ne_of_gt hδ_pos)]
        by_cases h : p x ≤ unifDist d x
        · rw [min_eq_left h, max_eq_right (by linarith)]; ring
        · rw [min_eq_right (by linarith), max_eq_left (by linarith)]; ring
      have hq_sum : ∑ x : Fin d, q x = 1 := by
        simp only [q, ← Finset.sum_div]
        rw [← (tvDist_eq_sum_max_sub hp.2 (isProbDist_unifDist hd).2).1]
        exact div_self (ne_of_gt hδ_pos)
      have hw_sum : ∑ x : Fin d, w x = 1 := by
        have htot : ∑ x : Fin d, p x = (1 - δ) * (∑ x : Fin d, w x) + δ * (∑ x : Fin d, q x) := by
          simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
        rw [hp.2, hq_sum, mul_one] at htot
        nlinarith
      have hw_nn : ∀ x, 0 ≤ w x := fun x =>
        div_nonneg (le_min (hp.1 x) ((isProbDist_unifDist hd).1 x)) (le_of_lt h1δ_pos)
      have hq_nn : ∀ x, 0 ≤ q x := fun x => div_nonneg (le_max_right _ _) (le_of_lt hδ_pos)
      have hq_le1 : ∀ x, q x ≤ 1 := fun x => by
        have h := Finset.single_le_sum (fun y _ => hq_nn y) (Finset.mem_univ x)
        linarith [hq_sum]
      have hw_le : ∀ x, w x ≤ ((1 - δ) * d)⁻¹ := fun x => by
        simp only [w, unifDist]
        have hle : min (p x) (1 / (d : ℝ)) ≤ 1 / (d : ℝ) := min_le_right _ _
        calc min (p x) (1 / (d : ℝ)) / (1 - δ) ≤ (1 / (d : ℝ)) / (1 - δ) :=
              div_le_div_of_nonneg_right hle (le_of_lt h1δ_pos)
          _ = ((1 - δ) * d)⁻¹ := by field_simp [ne_of_gt h1δ_pos, ne_of_gt hd_pos]
      have hw_ent : ∀ x, w x * Real.log ((1 - δ) * d) ≤ Real.negMulLog (w x) := fun x => by
        by_cases hwx : w x = 0
        · simp [hwx]
        · have hwpos : 0 < w x := lt_of_le_of_ne (hw_nn x) (Ne.symm hwx)
          have hlog : Real.log (w x) ≤ -Real.log ((1 - δ) * d) := by
            rw [← Real.log_inv]
            exact Real.log_le_log hwpos (hw_le x)
          simp only [Real.negMulLog]
          nlinarith
      have hconc : ∀ x, (1 - δ) * Real.negMulLog (w x) ≤ Real.negMulLog (p x) := fun x => by
        have hc := Real.concaveOn_negMulLog.2 (hw_nn x) (hq_nn x)
          (le_of_lt h1δ_pos) (le_of_lt hδ_pos) (by ring)
        simp only [smul_eq_mul, ← hsplit x] at hc
        have hq_ent : 0 ≤ Real.negMulLog (q x) := Real.negMulLog_nonneg (hq_nn x) (hq_le1 x)
        nlinarith
      have hsum_ent : (1 - δ) * Real.log ((1 - δ) * d) ≤ ∑ x : Fin d, Real.negMulLog (p x) := by
        calc (1 - δ) * Real.log ((1 - δ) * d)
            = (1 - δ) * ∑ x : Fin d, w x * Real.log ((1 - δ) * d) := by
              rw [← Finset.sum_mul, hw_sum, one_mul]
          _ ≤ (1 - δ) * ∑ x : Fin d, Real.negMulLog (w x) :=
              mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun x _ => hw_ent x) (le_of_lt h1δ_pos)
          _ = ∑ x : Fin d, (1 - δ) * Real.negMulLog (w x) := Finset.mul_sum ..
          _ ≤ ∑ x : Fin d, Real.negMulLog (p x) := Finset.sum_le_sum fun x _ => hconc x
      have hlog_prod : Real.log ((1 - δ) * d) = Real.log (1 - δ) + Real.log d :=
        Real.log_mul (ne_of_gt h1δ_pos) (ne_of_gt hd_pos)
      rw [hlog_prod] at hsum_ent
      have hneg_δ : 0 ≤ Real.negMulLog δ := Real.negMulLog_nonneg hδ0 hδ1
      have hnum : (1 - δ) * Real.log d - (Real.negMulLog δ + Real.negMulLog (1 - δ)) ≤
          ∑ x : Fin d, Real.negMulLog (p x) := by
        simp only [Real.negMulLog] at hneg_δ hsum_ent ⊢
        linarith
      have hdiv := div_le_div_of_nonneg_right hnum (le_of_lt hlog2_pos)
      simpa only [fannesLowerBound, binEntropy, shannonEntropy, Real.logb,
        sub_div, mul_div_assoc] using hdiv

/-- Uniform Fannes–Audenaert bound under any upper bound `Δ(p, unif) ≤ ε ≤ 1`. -/
theorem shannonEntropy_ge_of_tvDist_le {d : ℕ} (hd : 0 < d) {p : Fin d → ℝ}
    (hp : IsProbDist p) {ε : ℝ} (hδε : tvDist p (unifDist d) ≤ ε) (hε1 : ε ≤ 1) :
    (1 - ε) * Real.logb 2 d - binEntropy ε ≤ shannonEntropy p :=
  fannesLowerBound_le_of_le (tvDist_nonneg _ _) hδε hε1 (shannonEntropy_nonneg hp)
    (shannonEntropy_ge_unif_fannes hd hp)

/-!
## Section 2: Bipartite States, Metric Uncertainty Relations, and `ℓ₁(ℓ₂)` Embeddings
-/

/-- A normalized pure bipartite state `|ψ⟩ ∈ ℂ^{dA} ⊗ ℂ^{dB}`. -/
structure PureBipartite (dA dB : ℕ) where
  vec : Fin dA × Fin dB → ℂ
  norm_sq_eq_one : ∑ x : Fin dA × Fin dB, ‖vec x‖ ^ 2 = 1

/-- Density matrix predicate `ρ ≥ 0` and `Tr(ρ) = 1` on `ℂ^{dA} ⊗ ℂ^{dB}`. -/
def IsDensityMat {α : Type*} [Fintype α] [DecidableEq α] (ρ : Matrix α α ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Joint computational-basis outcome distribution `p_{U|ψ⟩}(a, b) = |⟨a, b | U | ψ⟩|²`. -/
noncomputable def jointMeasDist {dA dB : ℕ}
    (U : Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) (ψ : PureBipartite dA dB) :
    Fin dA × Fin dB → ℝ :=
  fun x => ‖Matrix.mulVec U.val ψ.vec x‖ ^ 2

/-- Marginal distribution on register `A`: `p^A_{U|ψ⟩}(a) = ∑_b |⟨a, b | U | ψ⟩|²`. -/
noncomputable def margMeasDistA {dA dB : ℕ}
    (U : Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) (ψ : PureBipartite dA dB) :
    Fin dA → ℝ :=
  fun a => ∑ b : Fin dB, jointMeasDist U ψ (a, b)

/-- Marginal distribution on `A` for an arbitrary bipartite matrix `ρ`:
`p^A_{U ρ U†}(a) = ∑_b Re((U ρ U†)_{(a,b),(a,b)})`. -/
noncomputable def margMeasDistA_mat {dA dB : ℕ}
    (U : Matrix.unitaryGroup (Fin dA × Fin dB) ℂ)
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Fin dA → ℝ :=
  fun a => ∑ b : Fin dB, ((U.val * ρ * Matrix.conjTranspose U.val) (a, b) (a, b)).re

/-- Unitary matrices preserve the Euclidean norm squared `∑_x ‖(U v)_x‖² = ∑_x ‖v_x‖²`. -/
theorem unitary_sum_norm_sq {α : Type*} [Fintype α] [DecidableEq α]
    (U : Matrix.unitaryGroup α ℂ) (v : α → ℂ) :
    ∑ x : α, ‖Matrix.mulVec U.val v x‖ ^ 2 = ∑ x : α, ‖v x‖ ^ 2 := by
  have hinner : ∀ w : α → ℂ, (∑ x : α, ‖w x‖ ^ 2 : ℂ) = dotProduct (star w) w := fun w => by
    simp only [dotProduct, Pi.star_apply, RCLike.star_def]
    refine Finset.sum_congr rfl fun x _ => (Complex.conj_mul' (w x)).symm
  have hU : Matrix.conjTranspose U.val * U.val = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
  have hC : (∑ x : α, ‖Matrix.mulVec U.val v x‖ ^ 2 : ℂ) = (∑ x : α, ‖v x‖ ^ 2 : ℂ) := by
    rw [hinner, hinner, Matrix.star_mulVec, Matrix.dotProduct_mulVec,
      Matrix.vecMul_vecMul, hU, Matrix.vecMul_one]
  exact_mod_cast hC

theorem isProbDist_jointMeasDist {dA dB : ℕ}
    (U : Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) (ψ : PureBipartite dA dB) :
    IsProbDist (jointMeasDist U ψ) := by
  refine ⟨fun _ => sq_nonneg _, ?_⟩
  simp only [jointMeasDist]
  rw [unitary_sum_norm_sq, ψ.norm_sq_eq_one]

theorem isProbDist_margMeasDistA {dA dB : ℕ}
    (U : Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) (ψ : PureBipartite dA dB) :
    IsProbDist (margMeasDistA U ψ) := by
  refine ⟨fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _, ?_⟩
  simp only [margMeasDistA]
  rw [← Fintype.sum_prod_type]
  exact (isProbDist_jointMeasDist U ψ).2

/-- **Definition 2.1 of Fawzi–Hayden–Sen 2013 (`ε`-Metric Uncertainty Relation)**:
A family of `t` unitaries `{U_0, …, U_{t-1}}` on `A ⊗ B` satisfies an `ε`-metric uncertainty
relation on `A` if for every pure state `|ψ⟩ ∈ A ⊗ B`,
`(1/t) ∑_{k=0}^{t-1} Δ(p^A_{U_k |ψ⟩}, unif([dA])) ≤ ε`. -/
def SatisfiesMetricUR {dA dB t : ℕ}
    (U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) (ε : ℝ) : Prop :=
  0 < t ∧ 0 < dA ∧ 0 < dB ∧
  ∀ ψ : PureBipartite dA dB,
    ((1 : ℝ) / t) * ∑ k : Fin t, tvDist (margMeasDistA (U k) ψ) (unifDist dA) ≤ ε

/-- Rank-1 matrix `|v⟩⟨v|` induces the exact pure-state marginal distribution `p^A_{U|v⟩}`. -/
theorem margMeasDistA_mat_rankOne {dA dB : ℕ}
    (U : Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) (ψ : PureBipartite dA dB) :
    margMeasDistA_mat U (Matrix.vecMulVec ψ.vec (star ψ.vec)) = margMeasDistA U ψ := by
  funext a
  simp only [margMeasDistA_mat, margMeasDistA, jointMeasDist]
  refine Finset.sum_congr rfl fun b _ => ?_
  have hentry : (U.val * Matrix.vecMulVec ψ.vec (star ψ.vec) * Matrix.conjTranspose U.val)
      (a, b) (a, b) = (Matrix.mulVec U.val ψ.vec (a, b)) *
        starRingEnd ℂ (Matrix.mulVec U.val ψ.vec (a, b)) := by
    simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply,
      Matrix.mulVec, dotProduct, Pi.star_apply, RCLike.star_def, map_sum, map_mul]
    rw [Finset.sum_mul]
    conv_rhs => arg 2; ext y; rw [Finset.mul_sum]
    conv_lhs => arg 2; ext y; rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun z _ => by ring
  rw [hentry, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]

/-- Helper: spectral decomposition of any positive semidefinite matrix `M` expresses
`margMeasDistA_mat U M` as a nonnegative linear combination of pure-state marginals
with weights summing to `(M.trace).re`. -/
theorem margMeasDistA_mat_posSemidef_decomp {dA dB : ℕ}
    {M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hM : M.PosSemidef) :
    ∃ (lam : Fin dA × Fin dB → ℝ) (v : Fin dA × Fin dB → PureBipartite dA dB),
      (∀ r, 0 ≤ lam r) ∧
      (∑ r, lam r = M.trace.re) ∧
      ∀ (U : Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) (a : Fin dA),
        margMeasDistA_mat U M a = ∑ r, lam r * margMeasDistA U (v r) a := by
  have hH : M.IsHermitian := hM.isHermitian
  let lam : Fin dA × Fin dB → ℝ := hH.eigenvalues
  have hlam_nn : ∀ r, 0 ≤ lam r := hM.eigenvalues_nonneg
  let Ueig := hH.eigenvectorUnitary
  have hv_norm : ∀ r : Fin dA × Fin dB, ∑ x, ‖Ueig.val x r‖ ^ 2 = 1 := fun r => by
    have hunit : Matrix.conjTranspose Ueig.val * Ueig.val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp Ueig.2
    have hdiag := congrFun (congrFun hunit r) r
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq,
      RCLike.star_def] at hdiag
    have hC : (∑ x, ‖Ueig.val x r‖ ^ 2 : ℂ) = 1 := by
      rw [← hdiag]
      refine Finset.sum_congr rfl fun x _ => (Complex.conj_mul' (Ueig.val x r)).symm
    exact_mod_cast hC
  let v : Fin dA × Fin dB → PureBipartite dA dB := fun r =>
    ⟨fun x => Ueig.val x r, hv_norm r⟩
  have hspec : M = Ueig.val * Matrix.diagonal (RCLike.ofReal ∘ lam) *
      Matrix.conjTranspose Ueig.val := by
    have hs := hH.spectral_theorem
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Ueig, lam] using hs
  have htr : ∑ r, lam r = M.trace.re := by
    have hunit : Matrix.conjTranspose Ueig.val * Ueig.val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp Ueig.2
    have htrC : M.trace = ∑ r, (lam r : ℂ) := by
      rw [hspec, Matrix.trace_mul_cycle, hunit, Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    rw [htrC, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => Complex.ofReal_re _
  refine ⟨lam, v, hlam_nn, htr, fun U a => ?_⟩
  simp only [margMeasDistA_mat, margMeasDistA, jointMeasDist]
  have hdecomp : ∀ x : Fin dA × Fin dB,
      ((U.val * M * Matrix.conjTranspose U.val) x x).re =
        ∑ r, lam r * ‖Matrix.mulVec U.val (v r).vec x‖ ^ 2 := fun x => by
    have hC : (U.val * M * Matrix.conjTranspose U.val) x x =
        ∑ r, ((lam r : ℂ) * ((Matrix.mulVec U.val (v r).vec x) *
          starRingEnd ℂ (Matrix.mulVec U.val (v r).vec x))) := by
      have hA : U.val * M * Matrix.conjTranspose U.val =
          (U.val * Ueig.val) * Matrix.diagonal (RCLike.ofReal ∘ lam) *
            Matrix.conjTranspose (U.val * Ueig.val) := by
        rw [hspec, Matrix.conjTranspose_mul]
        simp only [Matrix.mul_assoc]
      rw [hA, Matrix.mul_apply]
      simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, RCLike.star_def,
        Function.comp_apply]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hmv : (U.val * Ueig.val) x r = Matrix.mulVec U.val (v r).vec x := by
        simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, v]
      rw [hmv]
      change (Matrix.mulVec U.val (v r).vec x) * (lam r : ℂ) *
          starRingEnd ℂ (Matrix.mulVec U.val (v r).vec x) = _
      ring
    rw [hC, Complex.re_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [Complex.mul_conj', ← Complex.ofReal_pow, ← Complex.ofReal_mul, Complex.ofReal_re]
  simp_rw [hdecomp]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum ..).symm

/-- **Remark after Definition 2.1 of Fawzi–Hayden–Sen 2013 (Mixed-State Metric UR)**:
If `{U_k}` satisfies an `ε`-metric uncertainty relation on pure states, then it also
satisfies the same `ε`-metric uncertainty relation on every mixed state `ρ ∈ S(A ⊗ B)`. -/
theorem metricUR_mixed_states {dA dB t : ℕ}
    {U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ} {ε : ℝ}
    (hUR : SatisfiesMetricUR U ε)
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : IsDensityMat ρ) :
    ((1 : ℝ) / t) * ∑ k : Fin t, tvDist (margMeasDistA_mat (U k) ρ) (unifDist dA) ≤ ε := by
  obtain ⟨lam, v, hlam_nn, hlam_sum, hdecomp⟩ := margMeasDistA_mat_posSemidef_decomp hρ.1
  have hsum1 : ∑ r, lam r = 1 := by rw [hlam_sum, hρ.2]; simp
  have hconv : ∀ k : Fin t,
      tvDist (margMeasDistA_mat (U k) ρ) (unifDist dA) ≤
        ∑ r, lam r * tvDist (margMeasDistA (U k) (v r)) (unifDist dA) := fun k => by
    have heq : margMeasDistA_mat (U k) ρ = fun a => ∑ r, lam r * margMeasDistA (U k) (v r) a :=
      funext (hdecomp (U k))
    rw [heq]
    exact tvDist_convex_sum lam hlam_nn hsum1 (fun r => margMeasDistA (U k) (v r)) (unifDist dA)
  calc ((1 : ℝ) / t) * ∑ k : Fin t, tvDist (margMeasDistA_mat (U k) ρ) (unifDist dA)
      ≤ ((1 : ℝ) / t) * ∑ k : Fin t, ∑ r, lam r * tvDist (margMeasDistA (U k) (v r)) (unifDist dA) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k _ => hconv k) (by positivity)
    _ = ∑ r, lam r * (((1 : ℝ) / t) * ∑ k : Fin t, tvDist (margMeasDistA (U k) (v r)) (unifDist dA)) := by
        rw [Finset.sum_comm, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [← Finset.mul_sum]; ring
    _ ≤ ∑ r, lam r * ε := Finset.sum_le_sum fun r _ =>
        mul_le_mul_of_nonneg_left (hUR.2.2.2 (v r)) (hlam_nn r)
    _ = ε := by rw [← Finset.sum_mul, hsum1, one_mul]

/-- **Proposition 2.2 of Fawzi–Hayden–Sen 2013 (Metric UR implies Entropic UR)**:
Let `ε ∈ [0, 1]` and `{U_0, …, U_{t-1}}` satisfy an `ε`-metric uncertainty relation on `A`.
Then for every pure state `|ψ⟩ ∈ A ⊗ B`,
`(1/t) ∑_{k=0}^{t-1} H₂(p_{U_k |ψ⟩}) ≥ (1 - ε) log₂ dA - h₂(ε)`. -/
theorem metricUR_implies_entropicUR_prop2_2 {dA dB t : ℕ}
    {U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ} {ε : ℝ}
    (hε1 : ε ≤ 1) (hUR : SatisfiesMetricUR U ε) (ψ : PureBipartite dA dB) :
    (1 - ε) * Real.logb 2 dA - binEntropy ε ≤
      ((1 : ℝ) / t) * ∑ k : Fin t, shannonEntropy (jointMeasDist (U k) ψ) := by
  obtain ⟨ht, hdA, _, hbound⟩ := hUR
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  set δ : Fin t → ℝ := fun k => tvDist (margMeasDistA (U k) ψ) (unifDist dA)
  set δ_avg : ℝ := ((1 : ℝ) / t) * ∑ k : Fin t, δ k
  have hw_nn : ∀ k : Fin t, 0 ≤ ((1 : ℝ) / t) := fun _ => by positivity
  have hw_sum : ∑ _k : Fin t, ((1 : ℝ) / t) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt ht_pos]
  have hδ_mem : ∀ k : Fin t, δ k ∈ Set.Icc (0 : ℝ) 1 := fun k =>
    ⟨tvDist_nonneg _ _, tvDist_le_one (isProbDist_margMeasDistA (U k) ψ) (isProbDist_unifDist hdA)⟩
  have hconv := (fannesLowerBound_convexOn dA).map_sum_le
    (fun k _ => hw_nn k) hw_sum (fun k _ => hδ_mem k)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hconv
  have hstep1 : fannesLowerBound dA δ_avg ≤
      ((1 : ℝ) / t) * ∑ k : Fin t, shannonEntropy (jointMeasDist (U k) ψ) := by
    calc fannesLowerBound dA δ_avg
        ≤ ((1 : ℝ) / t) * ∑ k : Fin t, fannesLowerBound dA (δ k) := hconv
      _ ≤ ((1 : ℝ) / t) * ∑ k : Fin t, shannonEntropy (margMeasDistA (U k) ψ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ =>
              shannonEntropy_ge_unif_fannes hdA (isProbDist_margMeasDistA (U k) ψ))
            (by positivity)
      _ ≤ ((1 : ℝ) / t) * ∑ k : Fin t, shannonEntropy (jointMeasDist (U k) ψ) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum fun k _ =>
              shannonEntropy_marginal_le (isProbDist_jointMeasDist (U k) ψ))
            (by positivity)
  have havg_nn : 0 ≤ δ_avg := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (hδ_mem k).1)
  have havg_le : δ_avg ≤ ε := hbound ψ
  have hH_nn : 0 ≤ ((1 : ℝ) / t) * ∑ k : Fin t, shannonEntropy (jointMeasDist (U k) ψ) :=
    mul_nonneg (by positivity)
      (Finset.sum_nonneg fun k _ => shannonEntropy_nonneg (isProbDist_jointMeasDist (U k) ψ))
  exact fannesLowerBound_le_of_le havg_nn havg_le hε1 hH_nn hstep1

/-- **Definition 2.3 of Fawzi–Hayden–Sen 2013 (`ℓ₁(ℓ₂)` norm)**:
`‖φ‖_{ℓ₁^A(ℓ₂^B)} = ∑_{a ∈ [dA]} √(∑_{b ∈ [dB]} ‖φ(a, b)‖²)`. -/
noncomputable def l1l2Norm {α β : Type*} [Fintype α] [Fintype β] (φ : α × β → ℂ) : ℝ :=
  ∑ a : α, Real.sqrt (∑ b : β, ‖φ (a, b)‖ ^ 2)

/-- **Eq. (6) of Fawzi–Hayden–Sen 2013**:
`F(p^A_{U|ψ⟩}, unif([dA])) = (1 / √dA) ‖U |ψ⟩‖_{ℓ₁^A(ℓ₂^B)}`. -/
theorem fidelity_unif_eq_l1l2Norm_eq6 {dA dB : ℕ}
    (U : Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) (ψ : PureBipartite dA dB) :
    clFidelity (margMeasDistA U ψ) (unifDist dA) =
      (1 / Real.sqrt dA) * l1l2Norm (Matrix.mulVec U.val ψ.vec) := by
  simp only [clFidelity, margMeasDistA, jointMeasDist, unifDist, l1l2Norm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Real.sqrt_mul (Finset.sum_nonneg fun _ _ => sq_nonneg _), Real.sqrt_div (by norm_num),
    Real.sqrt_one, mul_comm]

/-- Cauchy–Schwarz upper bound for `ℓ₁(ℓ₂)` norm:
`‖φ‖_{ℓ₁^A(ℓ₂^B)} ≤ √(|A|) * √(∑_{a,b} ‖φ(a,b)‖²)`. -/
theorem l1l2Norm_le_sqrt_card_mul_l2 {α β : Type*} [Fintype α] [Fintype β] (φ : α × β → ℂ) :
    l1l2Norm φ ≤ Real.sqrt (Fintype.card α) * Real.sqrt (∑ x : α × β, ‖φ x‖ ^ 2) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ
    (fun _ : α => (1 : ℝ)) (fun a : α => Real.sqrt (∑ b : β, ‖φ (a, b)‖ ^ 2))
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one] at hcs
  have hsq : ∑ a : α, Real.sqrt (∑ b : β, ‖φ (a, b)‖ ^ 2) ^ 2 = ∑ x : α × β, ‖φ x‖ ^ 2 := by
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)
  rw [hsq] at hcs
  have hnn : 0 ≤ l1l2Norm φ := Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _
  rw [← Real.sqrt_mul (Nat.cast_nonneg _)]
  calc l1l2Norm φ = Real.sqrt ((l1l2Norm φ) ^ 2) := (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt ((Fintype.card α : ℝ) * ∑ x : α × β, ‖φ x‖ ^ 2) := Real.sqrt_le_sqrt hcs

/-- **Eqs. (7)–(8) of Fawzi–Hayden–Sen 2013 (Low-Distortion `ℓ₁(ℓ₂)` Embedding)**:
For any `ε`-metric uncertainty relation `{U_k}` on `A ⊗ B` and any pure state `|ψ⟩`,
the embedded state `Φ((k, a), b) = (1/√t) (U_k |ψ⟩)(a, b)` satisfies
`(1 - ε) √(t dA) ≤ ‖Φ‖_{ℓ₁^{AK}(ℓ₂^B)} ≤ √(t dA)`. -/
theorem metricUR_l1l2_embedding_bounds_eq7_eq8 {dA dB t : ℕ}
    {U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ} {ε : ℝ}
    (hUR : SatisfiesMetricUR U ε) (ψ : PureBipartite dA dB) :
    let Φ : (Fin t × Fin dA) × Fin dB → ℂ :=
      fun ⟨⟨k, a⟩, b⟩ => ((1 / Real.sqrt t : ℝ) : ℂ) * Matrix.mulVec (U k).val ψ.vec (a, b)
    (1 - ε) * Real.sqrt (t * dA) ≤ l1l2Norm Φ ∧ l1l2Norm Φ ≤ Real.sqrt (t * dA) := by
  obtain ⟨ht, hdA, _, hbound⟩ := hUR
  intro Φ
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hdA_pos : (0 : ℝ) < dA := Nat.cast_pos.mpr hdA
  have hΦ_eq : l1l2Norm Φ =
      (1 / Real.sqrt t) * ∑ k : Fin t, l1l2Norm (Matrix.mulVec (U k).val ψ.vec) := by
    simp only [l1l2Norm, Φ, Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ => ?_
    have hnorm : ∀ b : Fin dB,
        ‖((1 / Real.sqrt t : ℝ) : ℂ) * Matrix.mulVec (U k).val ψ.vec (a, b)‖ ^ 2 =
          (1 / Real.sqrt t) ^ 2 * ‖Matrix.mulVec (U k).val ψ.vec (a, b)‖ ^ 2 := fun b => by
      rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow]
    have hsq : Real.sqrt ((1 / Real.sqrt t) ^ 2) = 1 / Real.sqrt t := Real.sqrt_sq (by positivity)
    simp_rw [hnorm, ← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), hsq]
  -- Lower bound Eq. (7) from `1 - F ≤ Δ` and Eq. (6).
  have hlower : (1 - ε) * Real.sqrt (t * dA) ≤ l1l2Norm Φ := by
    have hF_avg : 1 - ε ≤ ((1 : ℝ) / t) * ∑ k : Fin t,
        clFidelity (margMeasDistA (U k) ψ) (unifDist dA) := by
      have h1 : ∀ k : Fin t, 1 - tvDist (margMeasDistA (U k) ψ) (unifDist dA) ≤
          clFidelity (margMeasDistA (U k) ψ) (unifDist dA) := fun k => by
        have hfg := (tvDist_between_fidelity (isProbDist_margMeasDistA (U k) ψ)
          (isProbDist_unifDist hdA)).1
        linarith
      have hsum := Finset.sum_le_sum (s := Finset.univ) fun k _ => h1 k
      simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one] at hsum
      have hdiv := mul_le_mul_of_nonneg_left hsum (show (0 : ℝ) ≤ 1 / t by positivity)
      rw [mul_sub, show (1 / (t : ℝ)) * t = 1 by field_simp [ne_of_gt ht_pos]] at hdiv
      linarith [hbound ψ]
    have hF_norm : ((1 : ℝ) / t) * ∑ k : Fin t,
        clFidelity (margMeasDistA (U k) ψ) (unifDist dA) =
        l1l2Norm Φ / Real.sqrt (t * dA) := by
      simp_rw [fidelity_unif_eq_l1l2Norm_eq6, ← Finset.mul_sum]
      rw [hΦ_eq, Real.sqrt_mul (le_of_lt ht_pos)]
      have hst : Real.sqrt t ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr ht_pos)
      have hsd : Real.sqrt dA ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hdA_pos)
      field_simp [hst, hsd, ne_of_gt ht_pos]
      rw [Real.sq_sqrt (le_of_lt ht_pos)]
      ring
    rw [hF_norm] at hF_avg
    have hstd : 0 < Real.sqrt (t * dA) := Real.sqrt_pos.mpr (mul_pos ht_pos hdA_pos)
    exact (le_div_iff₀ hstd).mp hF_avg
  -- Upper bound Eq. (8) from Cauchy–Schwarz `l1l2Norm_le_sqrt_card_mul_l2`.
  have hupper : l1l2Norm Φ ≤ Real.sqrt (t * dA) := by
    have hcs := l1l2Norm_le_sqrt_card_mul_l2 Φ
    have hcard : (Fintype.card (Fin t × Fin dA) : ℝ) = (t : ℝ) * dA := by
      simp [Fintype.card_prod, Nat.cast_mul]
    have hnormΦ : ∑ x : (Fin t × Fin dA) × Fin dB, ‖Φ x‖ ^ 2 = 1 := by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
      have hterm : ∀ k : Fin t, ∑ a : Fin dA, ∑ b : Fin dB, ‖Φ ((k, a), b)‖ ^ 2 = (1 : ℝ) / t := by
        intro k
        have h1 : ∀ a b, ‖Φ ((k, a), b)‖ ^ 2 =
            ((1 : ℝ) / t) * ‖Matrix.mulVec (U k).val ψ.vec (a, b)‖ ^ 2 := fun a b => by
          dsimp only [Φ]
          rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity), mul_pow,
            one_div, inv_pow, Real.sq_sqrt (le_of_lt ht_pos), one_div]
        simp_rw [h1, ← Finset.mul_sum]
        rw [← Fintype.sum_prod_type (f := fun x => ‖Matrix.mulVec (U k).val ψ.vec x‖ ^ 2),
          unitary_sum_norm_sq, ψ.norm_sq_eq_one, mul_one]
      simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt ht_pos]
    rw [hcard, hnormΦ, Real.sqrt_one, mul_one] at hcs
    exact hcs
  exact ⟨hlower, hupper⟩

/-!
## Section 3: Information Locking from Metric Uncertainty Relations (Sec. 3.1 & 3.2)
-/

/-- A quantum encoding `E : Fin dA → Fin t → Matrix C C ℂ` of classical messages `x ∈ [dA]`
using classical key `k ∈ [t]`. -/
abbrev QuantumEncoding (dA t : ℕ) (C : Type*) :=
  Fin dA → Fin t → Matrix C C ℂ

/-- Average ciphertext state `E_avg(x) = (1/t) ∑_k E(x, k)` for message `x` when the key
is unknown (uniformly random in `[t]`). -/
noncomputable def avgCiphertext {dA t : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : QuantumEncoding dA t C) (x : Fin dA) : Matrix C C ℂ :=
  ((1 / (t : ℝ) : ℝ) : ℂ) • ∑ k : Fin t, E x k

/-- Outcome probability `P(I = M | X = x) = Re(Tr(M · E_avg(x)))` of POVM element `M` on the
key-averaged ciphertext for message `x`. -/
noncomputable def outcomeProbGivenMsg {dA t : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : QuantumEncoding dA t C) (M : Matrix C C ℂ) (x : Fin dA) : ℝ :=
  ((M * avgCiphertext E x).trace).re

/-- Marginal outcome probability `P(I = M) = ∑_x pX(x) P(I = M | X = x)`. -/
noncomputable def outcomeProb {dA t : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : QuantumEncoding dA t C) (pX : Fin dA → ℝ) (M : Matrix C C ℂ) : ℝ :=
  ∑ x : Fin dA, pX x * outcomeProbGivenMsg E M x

/-- Posterior distribution `p_{X | I = M}(x) = pX(x) P(I = M | X = x) / P(I = M)`. -/
noncomputable def posteriorMsgDist {dA t : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (E : QuantumEncoding dA t C) (pX : Fin dA → ℝ) (M : Matrix C C ℂ) : Fin dA → ℝ :=
  fun x => pX x * outcomeProbGivenMsg E M x / outcomeProb E pX M

/-- Min-entropy condition `H_∞(X) ≥ ℓ`, i.e., `∀ x, pX(x) ≤ 2^(-ℓ)`. -/
def HasMinEntropy {dA : ℕ} (pX : Fin dA → ℝ) (ℓ : ℝ) : Prop :=
  IsProbDist pX ∧ ∀ x : Fin dA, pX x ≤ (2 : ℝ) ^ (-ℓ)

/-- **Definition 3.1 of Fawzi–Hayden–Sen 2013 (`(ℓ, ε)`-Locking Scheme)**:
An encoding `E : [2^n] × [t] → S(C)` is `(ℓ, ε)`-locking if:
1. Each `E(x, k)` is a density matrix;
2. Distinct messages under the same key are perfectly distinguishable (orthogonal supports:
   `E(x, k) * E(x', k) = 0` for `x ≠ x'`, implying trace distance `1`);
3. For every message distribution `pX` with min-entropy `H_∞(X) ≥ ℓ` and every positive
   semidefinite measurement operator `M` with positive outcome probability `P(I = M) > 0`,
   the posterior satisfies `Δ(p_{X | I = M}, pX) ≤ ε`. -/
def IsLockingScheme (n t : ℕ) {C : Type*} [Fintype C] [DecidableEq C]
    (E : QuantumEncoding (2 ^ n) t C) (ℓ ε : ℝ) : Prop :=
  0 < t ∧
  (∀ x k, IsDensityMat (E x k)) ∧
  (∀ k x x', x ≠ x' → E x k * E x' k = 0) ∧
  (∀ (pX : Fin (2 ^ n) → ℝ) (M : Matrix C C ℂ),
    HasMinEntropy pX ℓ → M.PosSemidef → 0 < outcomeProb E pX M →
    tvDist (posteriorMsgDist E pX M) pX ≤ ε)

/-- A finite POVM `{M_i}_{i : ι}` on `C`: each `M_i ≥ 0` and `∑_i M_i = 1`. -/
def IsPOVM {ι C : Type*} [Fintype ι] [Fintype C] [DecidableEq C]
    (M : ι → Matrix C C ℂ) : Prop :=
  (∀ i, (M i).PosSemidef) ∧ ∑ i : ι, M i = 1

/-- Helper: `0 ≤ Re(Tr(M * ρ))` whenever `M ≥ 0` and `ρ ≥ 0`. -/
theorem re_trace_mul_nonneg {C : Type*} [Fintype C] [DecidableEq C]
    {M ρ : Matrix C C ℂ} (hM : M.PosSemidef) (hρ : ρ.PosSemidef) :
    0 ≤ (M * ρ).trace.re := by
  -- Use `M = Aᴴ * A` (via `hM.posSemidef_sqrt` or `hρ` spectral decomposition).
  have hH := hρ.isHermitian
  let U := hH.eigenvectorUnitary
  let lam := hH.eigenvalues
  have hspec : ρ = U.val * Matrix.diagonal (RCLike.ofReal ∘ lam) * Matrix.conjTranspose U.val := by
    simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, U, lam] using
      hH.spectral_theorem
  have htr : (M * ρ).trace =
      ∑ r : C, (lam r : ℂ) * dotProduct (star (fun x => U.val x r)) (Matrix.mulVec M (fun x => U.val x r)) := by
    rw [hspec]
    have hcyc : (M * (U.val * Matrix.diagonal (RCLike.ofReal ∘ lam) * Matrix.conjTranspose U.val)).trace =
        (Matrix.diagonal (RCLike.ofReal ∘ lam) * (Matrix.conjTranspose U.val * M * U.val)).trace := by
      have h1 : M * (U.val * Matrix.diagonal (RCLike.ofReal ∘ lam) * Matrix.conjTranspose U.val) =
          (M * U.val) * (Matrix.diagonal (RCLike.ofReal ∘ lam) * Matrix.conjTranspose U.val) := by
        simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace]
    refine Finset.sum_congr rfl fun r _ => ?_
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Function.comp_apply]
    change (lam r : ℂ) * _ = (lam r : ℂ) * _
    congr 1
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.mulVec, dotProduct,
      Pi.star_apply, RCLike.star_def, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => by ring
  rw [htr, Complex.re_sum]
  refine Finset.sum_nonneg fun r _ => ?_
  have hq : 0 ≤ dotProduct (star (fun x => U.val x r)) (Matrix.mulVec M (fun x => U.val x r)) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp hM).2 (fun x => U.val x r)
  have hq_re : 0 ≤ (dotProduct (star (fun x => U.val x r)) (Matrix.mulVec M (fun x => U.val x r))).re :=
    (Complex.nonneg_iff.mp hq).1
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  exact mul_nonneg (hρ.eigenvalues_nonneg r) hq_re

theorem avgCiphertext_isDensityMat {dA t : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {E : QuantumEncoding dA t C} (ht : 0 < t) (hE : ∀ x k, IsDensityMat (E x k)) (x : Fin dA) :
    IsDensityMat (avgCiphertext E x) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  constructor
  · have hsum_psd : (∑ k : Fin t, E x k).PosSemidef := by
      have hfin : ∀ s : Finset (Fin t), (∑ k ∈ s, E x k).PosSemidef := by
        intro s
        induction s using Finset.induction_on with
        | empty => simpa using Matrix.PosSemidef.zero
        | insert a s ha ih =>
          rw [Finset.sum_insert ha]
          exact (hE x a).1.add ih
      exact hfin Finset.univ
    have hsmul : ((1 / (t : ℝ) : ℝ) : ℂ) • (∑ k : Fin t, E x k) =
        (1 / (t : ℝ)) • (∑ k : Fin t, E x k) := by
      ext i j; simp [Complex.real_smul]
    rw [avgCiphertext, hsmul]
    exact hsum_psd.smul (by positivity)
  · simp only [avgCiphertext, Matrix.trace_smul, smul_eq_mul, Matrix.trace_sum]
    have htr : ∑ k : Fin t, (E x k).trace = (t : ℂ) := by
      simp_rw [(hE x _).2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
    rw [htr]
    have ht0 : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp ht)
    push_cast
    field_simp [ht0]

theorem outcomeProbGivenMsg_nonneg {dA t : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {E : QuantumEncoding dA t C} (ht : 0 < t) (hE : ∀ x k, IsDensityMat (E x k))
    {M : Matrix C C ℂ} (hM : M.PosSemidef) (x : Fin dA) :
    0 ≤ outcomeProbGivenMsg E M x :=
  re_trace_mul_nonneg hM (avgCiphertext_isDensityMat ht hE x).1

theorem isProbDist_posteriorMsgDist {dA t : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    {E : QuantumEncoding dA t C} (ht : 0 < t) (hE : ∀ x k, IsDensityMat (E x k))
    {pX : Fin dA → ℝ} (hpX : IsProbDist pX) {M : Matrix C C ℂ} (hM : M.PosSemidef)
    (hpos : 0 < outcomeProb E pX M) :
    IsProbDist (posteriorMsgDist E pX M) := by
  refine ⟨fun x => div_nonneg
    (mul_nonneg (hpX.1 x) (outcomeProbGivenMsg_nonneg ht hE hM x)) (le_of_lt hpos), ?_⟩
  simp only [posteriorMsgDist, ← Finset.sum_div]
  exact div_self (ne_of_gt hpos)

theorem sum_outcomeProb_eq_one {dA t : ℕ} {ι C : Type*} [Fintype ι] [Fintype C] [DecidableEq C]
    {E : QuantumEncoding dA t C} (ht : 0 < t) (hE : ∀ x k, IsDensityMat (E x k))
    {pX : Fin dA → ℝ} (hpX : IsProbDist pX)
    {M : ι → Matrix C C ℂ} (hM : IsPOVM M) :
    ∑ i : ι, outcomeProb E pX (M i) = 1 := by
  simp only [outcomeProb, outcomeProbGivenMsg]
  rw [Finset.sum_comm]
  have hx : ∀ x : Fin dA,
      ∑ i : ι, pX x * ((M i * avgCiphertext E x).trace).re = pX x := fun x => by
    rw [← Finset.mul_sum, ← Complex.re_sum, ← Matrix.trace_sum, ← Finset.sum_mul, hM.2,
      Matrix.one_mul, (avgCiphertext_isDensityMat ht hE x).2, Complex.one_re, mul_one]
  simp_rw [hx]
  exact hpX.2

/-- **Proposition 3.2 of Fawzi–Hayden–Sen 2013 (Accessible Information Bound for Locking Schemes)**:
Let `ε ∈ [0, 1]` and let `E : [2^n] × [t] → S(C)` be an `(n, ε)`-locking scheme (`X` uniform on
`[2^n]`). Then for every POVM `{M_i}_{i : ι}` on `C`, the classical mutual information between
`X` and the measurement outcome `I` satisfies
`I(X; I) = H₂(X) - ∑_i P(I = i) H₂(X | I = i) ≤ ε n + h₂(ε)`. -/
theorem locking_implies_accessible_info_bound_prop3_2
    {n t : ℕ} {ι C : Type*} [Fintype ι] [Fintype C] [DecidableEq C]
    {E : QuantumEncoding (2 ^ n) t C} {ε : ℝ}
    (hε1 : ε ≤ 1) (hLock : IsLockingScheme n t E n ε)
    {M : ι → Matrix C C ℂ} (hM : IsPOVM M) :
    shannonEntropy (unifDist (2 ^ n)) -
      ∑ i : ι, outcomeProb E (unifDist (2 ^ n)) (M i) *
        shannonEntropy (posteriorMsgDist E (unifDist (2 ^ n)) (M i)) ≤
      ε * (n : ℝ) + binEntropy ε := by
  obtain ⟨ht, hE_dens, _, hLockCond⟩ := hLock
  have hd_pos : 0 < 2 ^ n := Nat.two_pow_pos n
  have hunif_prob : IsProbDist (unifDist (2 ^ n)) := isProbDist_unifDist hd_pos
  have hunif_min : HasMinEntropy (unifDist (2 ^ n)) n := by
    refine ⟨hunif_prob, fun _ => ?_⟩
    simp only [unifDist, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
      one_div, Nat.cast_pow, Nat.cast_ofNat, le_refl]
  have hlog : Real.logb 2 (2 ^ n : ℕ) = (n : ℝ) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one (by norm_num), mul_one]
  have hHX : shannonEntropy (unifDist (2 ^ n)) = (n : ℝ) := by
    rw [shannonEntropy_unif hd_pos, hlog]
  have hprob_nn : ∀ i : ι, 0 ≤ outcomeProb E (unifDist (2 ^ n)) (M i) := fun i =>
    Finset.sum_nonneg fun x _ =>
      mul_nonneg (hunif_prob.1 x) (outcomeProbGivenMsg_nonneg ht hE_dens (hM.1 i) x)
  have hprob_sum : ∑ i : ι, outcomeProb E (unifDist (2 ^ n)) (M i) = 1 :=
    sum_outcomeProb_eq_one ht hE_dens hunif_prob hM
  have hterm : ∀ i : ι,
      outcomeProb E (unifDist (2 ^ n)) (M i) * ((1 - ε) * (n : ℝ) - binEntropy ε) ≤
        outcomeProb E (unifDist (2 ^ n)) (M i) *
          shannonEntropy (posteriorMsgDist E (unifDist (2 ^ n)) (M i)) := fun i => by
    by_cases h0 : outcomeProb E (unifDist (2 ^ n)) (M i) = 0
    · simp [h0]
    · have hpos : 0 < outcomeProb E (unifDist (2 ^ n)) (M i) :=
        lt_of_le_of_ne (hprob_nn i) (Ne.symm h0)
      have hpost_prob := isProbDist_posteriorMsgDist ht hE_dens hunif_prob (hM.1 i) hpos
      have htv : tvDist (posteriorMsgDist E (unifDist (2 ^ n)) (M i)) (unifDist (2 ^ n)) ≤ ε :=
        hLockCond (unifDist (2 ^ n)) (M i) hunif_min (hM.1 i) hpos
      have hent := shannonEntropy_ge_of_tvDist_le hd_pos hpost_prob htv hε1
      rw [hlog] at hent
      exact mul_le_mul_of_nonneg_left hent (le_of_lt hpos)
  have hsum := Finset.sum_le_sum (s := Finset.univ) fun i _ => hterm i
  rw [← Finset.sum_mul, hprob_sum, one_mul] at hsum
  rw [hHX]
  linarith

/-- Encoding of **Theorem 3.3 of Fawzi–Hayden–Sen 2013**:
`E(x, k) = (1 / dB) ∑_{b ∈ [dB]} U_k† (|x⟩⟨x| ⊗ |b⟩⟨b|) U_k`. -/
noncomputable def metricURLockingEncoding {dA dB t : ℕ}
    (U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) :
    QuantumEncoding dA t (Fin dA × Fin dB) :=
  fun x k =>
    ((1 / (dB : ℝ) : ℝ) : ℂ) •
      (Matrix.conjTranspose (U k).val *
        Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0) *
        (U k).val)

/-- Each ciphertext `E(x, k)` in Theorem 3.3 is a valid density matrix (`E(x, k) ≥ 0`, `Tr = 1`). -/
theorem lockingEncoding_isDensityMat {dA dB t : ℕ} (hdB : 0 < dB)
    (U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ) (x : Fin dA) (k : Fin t) :
    IsDensityMat (metricURLockingEncoding U x k) := by
  have hdB_pos : (0 : ℝ) < dB := Nat.cast_pos.mpr hdB
  let D : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ :=
    Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0)
  have hD_psd : D.PosSemidef := by
    refine Matrix.posSemidef_diagonal_iff.mpr fun p => ?_
    split_ifs <;> simp
  constructor
  · have hconj : (Matrix.conjTranspose (U k).val * D * (U k).val).PosSemidef :=
      hD_psd.conjTranspose_mul_mul_same (U k).val
    have hsmul : ((1 / (dB : ℝ) : ℝ) : ℂ) • (Matrix.conjTranspose (U k).val * D * (U k).val) =
        (1 / (dB : ℝ)) • (Matrix.conjTranspose (U k).val * D * (U k).val) := by
      ext i j; simp [Complex.real_smul]
    rw [metricURLockingEncoding, hsmul]
    exact hconj.smul (by positivity)
  · simp only [metricURLockingEncoding, Matrix.trace_smul, smul_eq_mul]
    have hU : (U k).val * Matrix.conjTranspose (U k).val = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (U k).2
    have htrD : (Matrix.conjTranspose (U k).val * D * (U k).val).trace = (dB : ℂ) := by
      rw [Matrix.trace_mul_cycle, hU, Matrix.one_mul, Matrix.trace_diagonal,
        Fintype.sum_prod_type]
      have h1 : ∀ a : Fin dA, (∑ _b : Fin dB, if a = x then (1 : ℂ) else 0) =
          if a = x then (dB : ℂ) else 0 := fun a => by
        split_ifs <;> simp
      simp_rw [h1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    change ((1 / (dB : ℝ) : ℝ) : ℂ) * (Matrix.conjTranspose (U k).val * D * (U k).val).trace = 1
    rw [htrD]
    have hdB0 : (dB : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdB)
    push_cast
    field_simp [hdB0]

/-- Distinct messages under the same key are strictly orthogonal: `E(x, k) * E(x', k) = 0`. -/
theorem lockingEncoding_orthogonal {dA dB t : ℕ}
    (U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ)
    (k : Fin t) {x x' : Fin dA} (hne : x ≠ x') :
    metricURLockingEncoding U x k * metricURLockingEncoding U x' k = 0 := by
  have hU : (U k).val * Matrix.conjTranspose (U k).val = 1 :=
    Matrix.mem_unitaryGroup_iff.mp (U k).2
  simp only [metricURLockingEncoding, Matrix.smul_mul, Matrix.mul_smul]
  have hprod :
      (Matrix.conjTranspose (U k).val *
        Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0) * (U k).val) *
      (Matrix.conjTranspose (U k).val *
        Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x' then (1 : ℂ) else 0) * (U k).val) =
      0 := by
    have hmid :
        Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0) *
        ((U k).val * Matrix.conjTranspose (U k).val) *
        Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x' then (1 : ℂ) else 0) = 0 := by
      rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      ext p q
      simp only [Matrix.diagonal_apply, Matrix.zero_apply]
      split_ifs with h1 h2 h3
      · exact absurd (h2.symm.trans h3) hne
      · simp
      · simp
      · simp
      · rfl
    calc (Matrix.conjTranspose (U k).val *
            Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0) * (U k).val) *
          (Matrix.conjTranspose (U k).val *
            Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x' then (1 : ℂ) else 0) * (U k).val)
        = Matrix.conjTranspose (U k).val *
            (Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0) *
              ((U k).val * Matrix.conjTranspose (U k).val) *
              Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x' then (1 : ℂ) else 0)) *
            (U k).val := by simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hmid, Matrix.mul_zero, Matrix.zero_mul]
  rw [hprod, smul_zero, smul_zero]

/-- Exact squared-difference identity for distinct ciphertexts in Theorem 3.3:
`(E(x, k) - E(x', k))² = (1 / dB) (E(x, k) + E(x', k))`, confirming exact trace distance `1`
(eigenvalues `+1/dB` with multiplicity `dB` and `-1/dB` with multiplicity `dB`, so
`(1/2) Tr|E(x, k) - E(x', k)| = (1/2) (dB · (1/dB) + dB · (1/dB)) = 1`). -/
theorem lockingEncoding_diff_sq {dA dB t : ℕ}
    (U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ)
    (k : Fin t) {x x' : Fin dA} (hne : x ≠ x') :
    (metricURLockingEncoding U x k - metricURLockingEncoding U x' k) *
      (metricURLockingEncoding U x k - metricURLockingEncoding U x' k) =
    ((1 / (dB : ℝ) : ℝ) : ℂ) •
      (metricURLockingEncoding U x k + metricURLockingEncoding U x' k) := by
  have hsq : ∀ y : Fin dA,
      metricURLockingEncoding U y k * metricURLockingEncoding U y k =
        ((1 / (dB : ℝ) : ℝ) : ℂ) • metricURLockingEncoding U y k := fun y => by
    have hU : (U k).val * Matrix.conjTranspose (U k).val = 1 :=
      Matrix.mem_unitaryGroup_iff.mp (U k).2
    simp only [metricURLockingEncoding, Matrix.smul_mul, Matrix.mul_smul]
    congr 1; congr 1
    have hdiag :
        Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = y then (1 : ℂ) else 0) *
        ((U k).val * Matrix.conjTranspose (U k).val) *
        Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = y then (1 : ℂ) else 0) =
        Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = y then (1 : ℂ) else 0) := by
      rw [hU, Matrix.mul_one, Matrix.diagonal_mul_diagonal]
      ext p q; simp only [Matrix.diagonal_apply]; split_ifs <;> simp
    calc (Matrix.conjTranspose (U k).val *
            Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = y then (1 : ℂ) else 0) * (U k).val) *
          (Matrix.conjTranspose (U k).val *
            Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = y then (1 : ℂ) else 0) * (U k).val)
        = Matrix.conjTranspose (U k).val *
            (Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = y then (1 : ℂ) else 0) *
              ((U k).val * Matrix.conjTranspose (U k).val) *
              Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = y then (1 : ℂ) else 0)) *
            (U k).val := by simp only [Matrix.mul_assoc]
      _ = Matrix.conjTranspose (U k).val *
            Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = y then (1 : ℂ) else 0) *
            (U k).val := by rw [hdiag]
  rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
    lockingEncoding_orthogonal U k hne, lockingEncoding_orthogonal U k hne.symm,
    hsq x, hsq x', sub_zero, zero_sub, sub_neg_eq_add, smul_add]

/-- **Eq. (25)–(26) Outcome Probability Identity (Theorem 3.3)**:
For any measurement operator `M` on `A ⊗ B`,
`P(I = M | X = x) = (1 / (t dB)) ∑_k p^A_{U_k M U_k†}(x)`. -/
theorem lockingEncoding_outcomeProbGivenMsg {dA dB t : ℕ}
    (U : Fin t → Matrix.unitaryGroup (Fin dA × Fin dB) ℂ)
    (M : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (x : Fin dA) :
    outcomeProbGivenMsg (metricURLockingEncoding U) M x =
      ((1 : ℝ) / dB) * (((1 : ℝ) / t) * ∑ k : Fin t, margMeasDistA_mat (U k) M x) := by
  simp only [outcomeProbGivenMsg, avgCiphertext, metricURLockingEncoding,
    Matrix.mul_smul, Finset.mul_sum, Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
  have htr : ∀ k : Fin t,
      (M * (Matrix.conjTranspose (U k).val *
        Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0) *
        (U k).val)).trace.re = margMeasDistA_mat (U k) M x := fun k => by
    have hcyc :
        (M * (Matrix.conjTranspose (U k).val *
          Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0) *
          (U k).val)).trace =
        (Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0) *
          ((U k).val * M * Matrix.conjTranspose (U k).val)).trace := by
      have h1 : M * (Matrix.conjTranspose (U k).val *
          Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0) *
          (U k).val) =
          (M * Matrix.conjTranspose (U k).val) *
            (Matrix.diagonal (fun p : Fin dA × Fin dB => if p.1 = x then (1 : ℂ) else 0) *
              (U k).val) := by simp only [Matrix.mul_assoc]
      rw [h1, Matrix.trace_mul_comm]
      simp only [Matrix.mul_assoc]
    rw [hcyc, Matrix.trace, Fintype.sum_prod_type]
    simp only [Matrix.diag_apply, Matrix.diagonal_mul, Complex.re_sum]
    have ha : ∀ a : Fin dA,
        (∑ b : Fin dB, ((if a = x then (1 : ℂ) else 0) *
          ((U k).val * M * Matrix.conjTranspose (U k).val) (a, b) (a, b)).re) =
        if a = x then margMeasDistA_mat (U k) M x else 0 := fun a => by
      split_ifs with hax
      · subst hax; simp [margMeasDistA_mat]
      · simp
    simp_rw [ha]
    simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, htr k]
  ring

/-- Core posterior trace-distance bound for Theorem 3.3:
If `q : Fin dA → ℝ` is a probability distribution with `Δ(q, unif([dA])) ≤ ε`, and `pX` is a
probability distribution with `∀ x, pX x ≤ M_bound` and `α = ∑_x pX x * q x`, then whenever
`0 < (1 / dA) - M_bound * ε`:
1. `α ≥ (1 / dA) - M_bound * ε > 0`, and
2. `Δ(fun x => pX x * q x / α, pX) ≤ (3 / 2) * M_bound * ε / ((1 / dA) - M_bound * ε)`. -/
theorem posterior_tvDist_le_of_minEntropy {dA : ℕ} (hdA : 0 < dA)
    {pX q : Fin dA → ℝ} (hpX : IsProbDist pX) (hq : IsProbDist q)
    {M_bound ε : ℝ} (hM : ∀ x, pX x ≤ M_bound) (hε : tvDist q (unifDist dA) ≤ ε)
    (hgap : 0 < (1 : ℝ) / dA - M_bound * ε) :
    let α := ∑ x : Fin dA, pX x * q x
    0 < α ∧
    tvDist (fun x => pX x * q x / α) pX ≤
      2 * M_bound * ε / ((1 : ℝ) / dA - M_bound * ε) := by
  intro α
  have hunif := isProbDist_unifDist hdA
  have hM_nn : 0 ≤ M_bound := le_trans (hpX.1 ⟨0, hdA⟩) (hM ⟨0, hdA⟩)
  have hε_nn : 0 ≤ ε := le_trans (tvDist_nonneg _ _) hε
  have hα_diff : |α - (1 : ℝ) / dA| ≤ M_bound * ε := by
    have heq : α - (1 : ℝ) / dA = ∑ x : Fin dA, pX x * (q x - unifDist dA x) := by
      simp only [α, unifDist, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hpX.2, one_mul]
    rw [heq]
    exact (abs_sum_mul_sub_le_tvDist hq.2 hunif.2 hpX.1 hM).trans
      (mul_le_mul_of_nonneg_left hε hM_nn)
  have hα_lb : (1 : ℝ) / dA - M_bound * ε ≤ α := by
    have h := (abs_le.mp hα_diff).1; linarith
  have hα_pos : 0 < α := lt_of_lt_of_le hgap hα_lb
  refine ⟨hα_pos, ?_⟩
  have hsum_bound : ∑ x : Fin dA, |pX x * q x / α - pX x| ≤ (3 * M_bound * ε) / α := by
    have hfactor : ∀ x : Fin dA,
        |pX x * q x / α - pX x| = (1 / α) * (pX x * |q x - α|) := fun x => by
      have h1 : pX x * q x / α - pX x = (1 / α) * (pX x * (q x - α)) := by
        field_simp [ne_of_gt hα_pos]
      rw [h1, abs_mul, abs_of_pos (show 0 < 1 / α by positivity),
        abs_mul, abs_of_nonneg (hpX.1 x)]
    simp_rw [hfactor, ← Finset.mul_sum]
    have htri : ∑ x : Fin dA, pX x * |q x - α| ≤
        ∑ x : Fin dA, (M_bound * |q x - unifDist dA x| + pX x * |unifDist dA x - α|) := by
      refine Finset.sum_le_sum fun x _ => ?_
      have h1 : |q x - α| ≤ |q x - unifDist dA x| + |unifDist dA x - α| := abs_sub_le _ _ _
      have h2 := mul_le_mul_of_nonneg_left h1 (hpX.1 x)
      have h3 := mul_le_mul_of_nonneg_right (hM x) (abs_nonneg (q x - unifDist dA x))
      linarith
    rw [Finset.sum_add_distrib, ← Finset.mul_sum] at htri
    have htv2 : ∑ x : Fin dA, |q x - unifDist dA x| ≤ 2 * ε := by
      simp only [tvDist] at hε; linarith
    have hterm1 : M_bound * ∑ x : Fin dA, |q x - unifDist dA x| ≤ 2 * M_bound * ε := by
      have := mul_le_mul_of_nonneg_left htv2 hM_nn; linarith
    have hterm2 : ∑ x : Fin dA, pX x * |unifDist dA x - α| ≤ M_bound * ε := by
      have hconst : ∀ x : Fin dA, |unifDist dA x - α| = |α - (1 : ℝ) / dA| := fun _ => by
        simp only [unifDist]; exact abs_sub_comm _ _
      simp_rw [hconst, ← Finset.sum_mul, hpX.2, one_mul]
      exact hα_diff
    calc (1 / α) * ∑ x : Fin dA, pX x * |q x - α|
        ≤ (1 / α) * (3 * M_bound * ε) :=
          mul_le_mul_of_nonneg_left (by linarith) (by positivity)
      _ = (3 * M_bound * ε) / α := by ring
  calc tvDist (fun x => pX x * q x / α) pX
      ≤ (1 / 2 : ℝ) * ((3 * M_bound * ε) / α) :=
        mul_le_mul_of_nonneg_left hsum_bound (by norm_num)
    _ ≤ (2 * M_bound * ε) / α := by
        have : 0 ≤ M_bound * ε := mul_nonneg hM_nn hε_nn
        have hnum : (1 / 2 : ℝ) * (3 * M_bound * ε) ≤ 2 * M_bound * ε := by linarith
        simpa [mul_div_assoc] using div_le_div_of_nonneg_right hnum (le_of_lt hα_pos)
    _ ≤ (2 * M_bound * ε) / ((1 : ℝ) / dA - M_bound * ε) :=
        div_le_div_of_nonneg_left (by positivity) hgap hα_lb

/-- **Theorem 3.3 (Part 1, Uniform Messages) of Fawzi–Hayden–Sen 2013**:
Let `{U_0, …, U_{t-1}}` satisfy an `ε`-metric uncertainty relation on `A ⊗ B` with `dA = 2^n`.
Then `E(x, k) = (1/dB) ∑_b U_k† (|x⟩⟨x| ⊗ |b⟩⟨b|) U_k` is an `(n, ε)`-locking scheme
(i.e. `ε`-locking for uniform `X`, against all positive semidefinite POVM elements `M`). -/
theorem metricUR_implies_uniform_locking_thm3_3 {n dB t : ℕ}
    {U : Fin t → Matrix.unitaryGroup (Fin (2 ^ n) × Fin dB) ℂ} {ε : ℝ}
    (hUR : SatisfiesMetricUR U ε) :
    IsLockingScheme n t (metricURLockingEncoding U) n ε := by
  have ⟨ht, hdA, hdB, _⟩ := hUR
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hdB_pos : (0 : ℝ) < dB := Nat.cast_pos.mpr hdB
  refine ⟨ht, fun x k => lockingEncoding_isDensityMat hdB U x k,
    fun k x x' hne => lockingEncoding_orthogonal U k hne, fun pX M hpX hM hpos => ?_⟩
  -- Every distribution on `Fin (2^n)` with min-entropy `n` is the uniform distribution!
  have hpX_unif : pX = unifDist (2 ^ n) := by
    have hle : ∀ x : Fin (2 ^ n), pX x ≤ unifDist (2 ^ n) x := fun x => by
      have hx := hpX.2 x
      simpa only [unifDist, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast,
        one_div, Nat.cast_pow, Nat.cast_ofNat] using hx
    have hsum_eq : ∑ x : Fin (2 ^ n), (unifDist (2 ^ n) x - pX x) = 0 := by
      rw [Finset.sum_sub_distrib, (isProbDist_unifDist hdA).2, hpX.1.2, sub_self]
    funext x
    have hx0 := (Finset.sum_eq_zero_iff_of_nonneg fun y _ => sub_nonneg.mpr (hle y)).mp
      hsum_eq x (Finset.mem_univ x)
    linarith
  rw [hpX_unif] at hpos ⊢
  -- Normalize `M` to density matrix `ρ = M / Tr(M)`.
  obtain ⟨lam, v, hlam_nn, hlam_sum, hdecomp⟩ := margMeasDistA_mat_posSemidef_decomp hM
  have htr_pos : 0 < M.trace.re := by
    by_contra hle
    push Not at hle
    have hlam0 : ∀ r, lam r = 0 := fun r =>
      le_antisymm (by
        have h1 : lam r ≤ ∑ r', lam r' :=
          Finset.single_le_sum (fun r' _ => hlam_nn r') (Finset.mem_univ r)
        linarith [hlam_sum]) (hlam_nn r)
    have hprob0 : outcomeProb (metricURLockingEncoding U) (unifDist (2 ^ n)) M = 0 := by
      simp only [outcomeProb, lockingEncoding_outcomeProbGivenMsg]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hm0 : ∀ k, margMeasDistA_mat (U k) M x = 0 := fun k => by
        rw [hdecomp (U k) x]; exact Finset.sum_eq_zero fun r _ => by simp [hlam0 r]
      simp_rw [hm0]; simp
    linarith
  let ρ : Matrix (Fin (2 ^ n) × Fin dB) (Fin (2 ^ n) × Fin dB) ℂ :=
    ((1 / M.trace.re : ℝ) : ℂ) • M
  have htr_im : M.trace.im = 0 := by
    have hH := hM.isHermitian
    let eigs := hH.eigenvalues
    let Ue := hH.eigenvectorUnitary
    have hunit : Matrix.conjTranspose Ue.val * Ue.val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp Ue.2
    have hspecM : M = Ue.val * Matrix.diagonal (RCLike.ofReal ∘ eigs) *
        Matrix.conjTranspose Ue.val := by
      simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Ue, eigs] using
        hH.spectral_theorem
    have htrC : M.trace = ∑ r, (eigs r : ℂ) := by
      rw [hspecM, Matrix.trace_mul_cycle, hunit, Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    rw [htrC, Complex.im_sum]
    exact Finset.sum_eq_zero fun _ _ => Complex.ofReal_im _
  have hρ_dens : IsDensityMat ρ := by
    refine ⟨?_, ?_⟩
    · have hsmul : ρ = (1 / M.trace.re) • M := by ext i j; simp [ρ, Complex.real_smul]
      rw [hsmul]
      exact hM.smul (by positivity)
    · simp only [ρ, Matrix.trace_smul, smul_eq_mul]
      have htrC : M.trace = (M.trace.re : ℂ) := Complex.ext rfl (by simpa using htr_im)
      rw [htrC]
      have h0 : (M.trace.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htr_pos)
      rw [Complex.ofReal_div, Complex.ofReal_one]
      field_simp [h0]
      simp only [Complex.ofReal_re]
  -- Express `p_{X | I = M}(x) = (1/t) ∑_k p^A_{U_k ρ U_k†}(x)`.
  have hmarg_scale : ∀ k x, margMeasDistA_mat (U k) M x =
      M.trace.re * margMeasDistA_mat (U k) ρ x := fun k x => by
    simp only [margMeasDistA_mat, ρ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Finset.mul_sum]
    field_simp [ne_of_gt htr_pos]
  have hmarg_sum1 : ∀ k, ∑ x : Fin (2 ^ n), margMeasDistA_mat (U k) ρ x = 1 := fun k => by
    have hsum1 : ∑ r, lam r / M.trace.re = 1 := by
      rw [← Finset.sum_div, hlam_sum, div_self (ne_of_gt htr_pos)]
    have hterm : ∀ x, margMeasDistA_mat (U k) ρ x =
        ∑ r, (lam r / M.trace.re) * margMeasDistA (U k) (v r) x := fun x => by
      have h1 := hmarg_scale k x
      rw [hdecomp (U k) x] at h1
      have h2 : margMeasDistA_mat (U k) ρ x =
          (∑ r, lam r * margMeasDistA (U k) (v r) x) / M.trace.re := by
        field_simp [ne_of_gt htr_pos] at h1 ⊢; linarith
      rw [h2, Finset.sum_div]
      refine Finset.sum_congr rfl fun r _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    have hr : ∀ r, ∑ x : Fin (2 ^ n), (lam r / M.trace.re) * margMeasDistA (U k) (v r) x =
        lam r / M.trace.re := fun r => by
      rw [← Finset.mul_sum, (isProbDist_margMeasDistA (U k) (v r)).2, mul_one]
    simp_rw [hr]
    exact hsum1
  have hpost_eq : posteriorMsgDist (metricURLockingEncoding U) (unifDist (2 ^ n)) M =
      fun x => ((1 : ℝ) / t) * ∑ k : Fin t, margMeasDistA_mat (U k) ρ x := by
    have hout : outcomeProb (metricURLockingEncoding U) (unifDist (2 ^ n)) M =
        (1 / (2 ^ n : ℝ)) * (M.trace.re / dB) := by
      simp only [outcomeProb, unifDist, lockingEncoding_outcomeProbGivenMsg]
      simp_rw [hmarg_scale, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      simp_rw [hmarg_sum1, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one]
      push_cast
      field_simp [ne_of_gt ht_pos, ne_of_gt hdB_pos]
    funext x
    simp only [posteriorMsgDist, hout, unifDist, lockingEncoding_outcomeProbGivenMsg]
    simp_rw [hmarg_scale, ← Finset.mul_sum]
    have hdA0 : ((2 ^ n : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hdA)
    push_cast at hdA0 ⊢
    field_simp [hdA0, ne_of_gt hdB_pos, ne_of_gt htr_pos, ne_of_gt ht_pos]
  rw [hpost_eq]
  have hw_sum : ∑ _k : Fin t, ((1 : ℝ) / t) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [ne_of_gt ht_pos]
  have havg_eq : (fun x => ((1 : ℝ) / t) * ∑ k : Fin t, margMeasDistA_mat (U k) ρ x) =
      fun x => ∑ k : Fin t, ((1 : ℝ) / t) * margMeasDistA_mat (U k) ρ x := by
    funext x; exact Finset.mul_sum ..
  rw [havg_eq]
  calc tvDist (fun x => ∑ k : Fin t, ((1 : ℝ) / t) * margMeasDistA_mat (U k) ρ x) (unifDist (2 ^ n))
      ≤ ∑ k : Fin t, ((1 : ℝ) / t) * tvDist (margMeasDistA_mat (U k) ρ) (unifDist (2 ^ n)) :=
        tvDist_convex_sum (fun _ => (1 : ℝ) / t) (fun _ => by positivity) hw_sum
          (fun k => margMeasDistA_mat (U k) ρ) (unifDist (2 ^ n))
    _ = ((1 : ℝ) / t) * ∑ k : Fin t, tvDist (margMeasDistA_mat (U k) ρ) (unifDist (2 ^ n)) :=
        (Finset.mul_sum ..).symm
    _ ≤ ε := metricUR_mixed_states hUR hρ_dens

/-- **Theorem 3.3 (Part 2, General Min-Entropy `ℓ`) of Fawzi–Hayden–Sen 2013**:
Let `{U_0, …, U_{t-1}}` satisfy an `ε`-metric uncertainty relation on `A ⊗ B` with `dA = 2^n`,
and let `ℓ : ℝ` satisfy `2^(ℓ - n) > ε`. Then `E(x, k) = (1/dB) ∑_b U_k† (|x⟩⟨x| ⊗ |b⟩⟨b|) U_k`
is `(ℓ, 2ε / (2^(ℓ - n) - ε))`-locking for all distributions with min-entropy `H_∞(X) ≥ ℓ`
and all positive semidefinite POVM elements `M`. -/
theorem metricUR_implies_minEntropy_locking_thm3_3 {n dB t : ℕ}
    {U : Fin t → Matrix.unitaryGroup (Fin (2 ^ n) × Fin dB) ℂ} {ε ℓ : ℝ}
    (hUR : SatisfiesMetricUR U ε)
    (hgap : ε < (2 : ℝ) ^ (ℓ - (n : ℝ))) :
    IsLockingScheme n t (metricURLockingEncoding U) ℓ
      ((2 * ε) / ((2 : ℝ) ^ (ℓ - (n : ℝ)) - ε)) := by
  have ⟨ht, hdA, hdB, _⟩ := hUR
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr ht
  have hdB_pos : (0 : ℝ) < dB := Nat.cast_pos.mpr hdB
  refine ⟨ht, fun x k => lockingEncoding_isDensityMat hdB U x k,
    fun k x x' hne => lockingEncoding_orthogonal U k hne, fun pX M hpX hM hpos => ?_⟩
  obtain ⟨lam, v, hlam_nn, hlam_sum, hdecomp⟩ := margMeasDistA_mat_posSemidef_decomp hM
  have htr_pos : 0 < M.trace.re := by
    by_contra hle
    push Not at hle
    have hlam0 : ∀ r, lam r = 0 := fun r =>
      le_antisymm (by
        have h1 : lam r ≤ ∑ r', lam r' :=
          Finset.single_le_sum (fun r' _ => hlam_nn r') (Finset.mem_univ r)
        linarith [hlam_sum]) (hlam_nn r)
    have hprob0 : outcomeProb (metricURLockingEncoding U) pX M = 0 := by
      simp only [outcomeProb, lockingEncoding_outcomeProbGivenMsg]
      refine Finset.sum_eq_zero fun x _ => ?_
      have hm0 : ∀ k, margMeasDistA_mat (U k) M x = 0 := fun k => by
        rw [hdecomp (U k) x]; exact Finset.sum_eq_zero fun r _ => by simp [hlam0 r]
      simp_rw [hm0]; simp
    linarith
  let ρ : Matrix (Fin (2 ^ n) × Fin dB) (Fin (2 ^ n) × Fin dB) ℂ :=
    ((1 / M.trace.re : ℝ) : ℂ) • M
  have htr_im : M.trace.im = 0 := by
    have hH := hM.isHermitian
    let eigs := hH.eigenvalues
    let Ue := hH.eigenvectorUnitary
    have hunit : Matrix.conjTranspose Ue.val * Ue.val = 1 :=
      Matrix.mem_unitaryGroup_iff'.mp Ue.2
    have hspecM : M = Ue.val * Matrix.diagonal (RCLike.ofReal ∘ eigs) *
        Matrix.conjTranspose Ue.val := by
      simpa only [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Ue, eigs] using
        hH.spectral_theorem
    have htrC : M.trace = ∑ r, (eigs r : ℂ) := by
      rw [hspecM, Matrix.trace_mul_cycle, hunit, Matrix.one_mul, Matrix.trace_diagonal]
      rfl
    rw [htrC, Complex.im_sum]
    exact Finset.sum_eq_zero fun _ _ => Complex.ofReal_im _
  have hρ_dens : IsDensityMat ρ := by
    refine ⟨?_, ?_⟩
    · have hsmul : ρ = (1 / M.trace.re) • M := by ext i j; simp [ρ, Complex.real_smul]
      rw [hsmul]
      exact hM.smul (by positivity)
    · simp only [ρ, Matrix.trace_smul, smul_eq_mul]
      have htrC : M.trace = (M.trace.re : ℂ) := Complex.ext rfl (by simpa using htr_im)
      rw [htrC]
      have h0 : (M.trace.re : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (ne_of_gt htr_pos)
      rw [Complex.ofReal_div, Complex.ofReal_one]
      field_simp [h0]
      simp only [Complex.ofReal_re]
  have hmarg_scale : ∀ k x, margMeasDistA_mat (U k) M x =
      M.trace.re * margMeasDistA_mat (U k) ρ x := fun k x => by
    simp only [margMeasDistA_mat, ρ, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply,
      smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
      ← Finset.mul_sum]
    field_simp [ne_of_gt htr_pos]
  let q : Fin (2 ^ n) → ℝ := fun x => ((1 : ℝ) / t) * ∑ k : Fin t, margMeasDistA_mat (U k) ρ x
  have hmarg_decomp : ∀ k x, margMeasDistA_mat (U k) ρ x =
      ∑ r, (lam r / M.trace.re) * margMeasDistA (U k) (v r) x := fun k x => by
    have h1 := hmarg_scale k x
    rw [hdecomp (U k) x] at h1
    have h2 : margMeasDistA_mat (U k) ρ x =
        (∑ r, lam r * margMeasDistA (U k) (v r) x) / M.trace.re := by
      field_simp [ne_of_gt htr_pos] at h1 ⊢; linarith
    rw [h2, Finset.sum_div]
    refine Finset.sum_congr rfl fun r _ => by ring
  have hq_prob : IsProbDist q := by
    have hsum1 : ∑ r, lam r / M.trace.re = 1 := by
      rw [← Finset.sum_div, hlam_sum, div_self (ne_of_gt htr_pos)]
    refine ⟨fun x => mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => ?_), ?_⟩
    · rw [hmarg_decomp k x]
      exact Finset.sum_nonneg fun r _ =>
        mul_nonneg (div_nonneg (hlam_nn r) (le_of_lt htr_pos))
          ((isProbDist_margMeasDistA (U k) (v r)).1 x)
    · simp only [q, ← Finset.mul_sum]
      rw [Finset.sum_comm]
      have hk : ∀ k : Fin t, ∑ x : Fin (2 ^ n), margMeasDistA_mat (U k) ρ x = 1 := fun k => by
        simp_rw [hmarg_decomp k]
        rw [Finset.sum_comm]
        have hr : ∀ r, ∑ x : Fin (2 ^ n), (lam r / M.trace.re) * margMeasDistA (U k) (v r) x =
            lam r / M.trace.re := fun r => by
          rw [← Finset.mul_sum, (isProbDist_margMeasDistA (U k) (v r)).2, mul_one]
        simp_rw [hr]; exact hsum1
      simp_rw [hk, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
      field_simp [ne_of_gt ht_pos]
  have hq_tv : tvDist q (unifDist (2 ^ n)) ≤ ε := by
    have hw_sum : ∑ _k : Fin t, ((1 : ℝ) / t) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp [ne_of_gt ht_pos]
    have hq_eq : q = fun x => ∑ k : Fin t, ((1 : ℝ) / t) * margMeasDistA_mat (U k) ρ x := by
      funext x; exact Finset.mul_sum ..
    rw [hq_eq]
    calc tvDist (fun x => ∑ k : Fin t, ((1 : ℝ) / t) * margMeasDistA_mat (U k) ρ x) (unifDist (2 ^ n))
        ≤ ∑ k : Fin t, ((1 : ℝ) / t) * tvDist (margMeasDistA_mat (U k) ρ) (unifDist (2 ^ n)) :=
          tvDist_convex_sum (fun _ => (1 : ℝ) / t) (fun _ => by positivity) hw_sum
            (fun k => margMeasDistA_mat (U k) ρ) (unifDist (2 ^ n))
      _ = ((1 : ℝ) / t) * ∑ k : Fin t, tvDist (margMeasDistA_mat (U k) ρ) (unifDist (2 ^ n)) :=
          (Finset.mul_sum ..).symm
      _ ≤ ε := metricUR_mixed_states hUR hρ_dens
  have hpost_eq : posteriorMsgDist (metricURLockingEncoding U) pX M =
      fun x => pX x * q x / (∑ y : Fin (2 ^ n), pX y * q y) := by
    have hc_pos : 0 < M.trace.re / dB := div_pos htr_pos hdB_pos
    have hgiven : ∀ x, outcomeProbGivenMsg (metricURLockingEncoding U) M x =
        (M.trace.re / dB) * q x := fun x => by
      simp only [lockingEncoding_outcomeProbGivenMsg, q]
      simp_rw [hmarg_scale, ← Finset.mul_sum]
      ring
    funext x
    simp only [posteriorMsgDist, outcomeProb, hgiven]
    have hsum : ∑ y : Fin (2 ^ n), pX y * (M.trace.re / dB * q y) =
        (M.trace.re / dB) * ∑ y : Fin (2 ^ n), pX y * q y := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun y _ => by ring
    rw [hsum]
    have hnum : pX x * (M.trace.re / dB * q x) = (M.trace.re / dB) * (pX x * q x) := by ring
    rw [hnum, mul_div_mul_left _ _ (ne_of_gt hc_pos)]
  rw [hpost_eq]
  have h2pow_pos : (0 : ℝ) < (2 : ℝ) ^ (-ℓ) := Real.rpow_pos_of_pos (by norm_num) _
  have hratio : (1 : ℝ) / (2 ^ n : ℕ) = (2 : ℝ) ^ (-ℓ) * (2 : ℝ) ^ (ℓ - (n : ℝ)) := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    have hexp : -ℓ + (ℓ - (n : ℝ)) = -(n : ℝ) := by ring
    rw [hexp, Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), Real.rpow_natCast, one_div]
    norm_cast
  have hgap' : 0 < (1 : ℝ) / (2 ^ n : ℕ) - (2 : ℝ) ^ (-ℓ) * ε := by
    rw [hratio, ← mul_sub]
    exact mul_pos h2pow_pos (sub_pos.mpr hgap)
  have hmain := (posterior_tvDist_le_of_minEntropy hdA hpX.1 hq_prob hpX.2 hq_tv hgap').2
  have hsimp : 2 * (2 : ℝ) ^ (-ℓ) * ε / ((1 : ℝ) / (2 ^ n : ℕ) - (2 : ℝ) ^ (-ℓ) * ε) =
      (2 * ε) / ((2 : ℝ) ^ (ℓ - (n : ℝ)) - ε) := by
    rw [hratio, ← mul_sub]
    have hnum : 2 * (2 : ℝ) ^ (-ℓ) * ε = (2 : ℝ) ^ (-ℓ) * (2 * ε) := by ring
    rw [hnum, mul_div_mul_left _ _ (ne_of_gt h2pow_pos)]
  rwa [hsimp] at hmain

end QatlibQuantumInformation.Papers.MetricUR13
