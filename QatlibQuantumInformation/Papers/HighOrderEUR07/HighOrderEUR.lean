module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.SpecificFunctions.Basic
public import Mathlib.Topology.Order.IntermediateValue
public import QatlibQuantumInformation.Concepts.ShannonEntropy.ConditionalEntropy

@[expose] public section

/-!
# Tight high-order entropic quantum uncertainty relation (Damgård–Fehr–Renner–Salvail–Schaffner)

This module formalizes the core mathematical results of
I. B. Damgård, S. Fehr, R. Renner, L. Salvail, and C. Schaffner,
*A Tight High-Order Entropic Quantum Uncertainty Relation With Applications*,
arXiv:quant-ph/0612014v2 (2007):

- Smooth min-entropy and conditional smooth min-entropy for finite distributions (Sec. 2.2),
  together with the chain rule (Lemma 2.1).
- Finite discrete martingale difference sequences and Azuma's inequality (Definition 2.2 and
  Lemma 2.3), proved unconditionally from elementary convexity and exponential bounds.
- The analytic inversion estimate `x > y / (4 log₂(1 / y))` (Lemma A.1).
- The sequential Shannon-to-smooth-min-entropy conversion theorem (Theorem 3.1), proved via
  truncated log-likelihood martingales and Azuma's inequality.
- The high-order entropic uncertainty relation for `n`-register random-basis measurements
  (Theorem 3.3) and its BB84 (`h = 1/2`, Corollary 3.4) and six-state (`h = 2/3`) corollaries.
- The Min-Entropy-Splitting Lemma (Lemma 4.2) and its conditional corollary (Corollary 4.3).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.HighOrderEUR07

open scoped BigOperators
open QatlibQuantumInformation.Concepts.ShannonEntropy

section SmoothMinEntropy

/-- Predicate stating that `p : X → ℝ` is a finite probability distribution. -/
def IsProb {X : Type*} [Fintype X] (p : X → ℝ) : Prop :=
  (∀ x, 0 ≤ p x) ∧ ∑ x, p x = 1

/-- Smooth min-entropy lower bound `H_∞^ε(X) ≥ r` (Sec. 2.2 of arXiv:quant-ph/0612014v2):
there exists a sub-normalized event distribution `q(x) = P_{XE}(x)` satisfying
`0 ≤ q(x) ≤ p(x)`, `∑_x q(x) ≥ 1 - ε`, and `q(x) ≤ 2^(-r)` for all `x`. -/
def HasSmoothMinEntropyGE {X : Type*} [Fintype X] (p : X → ℝ) (ε r : ℝ) : Prop :=
  ∃ q : X → ℝ,
    (∀ x, 0 ≤ q x ∧ q x ≤ p x) ∧
    1 - ε ≤ ∑ x, q x ∧
    ∀ x, q x ≤ (2 : ℝ) ^ (-r)

/-- Conditional smooth min-entropy lower bound `H_∞^ε(X | Y) ≥ r`
(Sec. 2.2 of arXiv:quant-ph/0612014v2):
there exists a sub-normalized joint event distribution `q(x, y) = P_{XYE}(x, y)` satisfying
`0 ≤ q(x, y) ≤ p(x, y)`, `∑_{x,y} q(x, y) ≥ 1 - ε`, and `q(x, y) ≤ P_Y(y) · 2^(-r)` for all
`x, y`, which is equivalent to `P_{XE|Y}(x|y) ≤ 2^(-r)` wherever `P_Y(y) > 0`. -/
def HasCondSmoothMinEntropyGE {X Y : Type*} [Fintype X] [Fintype Y]
    (p : X → Y → ℝ) (ε r : ℝ) : Prop :=
  ∃ q : X → Y → ℝ,
    (∀ x y, 0 ≤ q x y ∧ q x y ≤ p x y) ∧
    1 - ε ≤ ∑ x, ∑ y, q x y ∧
    ∀ x y, q x y ≤ marginalRight p y * (2 : ℝ) ^ (-r)

/-- Support size `|{y : P_Y(y) > 0}|` used for max-entropy `H_0(Y) = log₂ |supp(P_Y)|`. -/
def supportCard {Y : Type*} [Fintype Y] (pY : Y → ℝ) : ℕ :=
  (Finset.univ.filter fun y => 0 < pY y).card

/-- Chain rule for smooth min-entropy (Lemma 2.1 of arXiv:quant-ph/0612014v2):
if `H_∞^ε(XY) ≥ r` and `Y` has positive support size `M = |supp(P_Y)|`, then for every `ε' > 0`,
`H_∞^(ε + ε')(X | Y) ≥ r - log₂(M) - log₂(1 / ε')`. -/
theorem lemma2_1_chain_rule {X Y : Type*} [Fintype X] [Fintype Y]
    {p : X → Y → ℝ} (hp : ∀ x y, 0 ≤ p x y)
    {ε ε' r : ℝ} (hε' : 0 < ε')
    (hM : 0 < supportCard (marginalRight p))
    (hXY : HasSmoothMinEntropyGE (fun xy : X × Y => p xy.1 xy.2) ε r) :
    HasCondSmoothMinEntropyGE p (ε + ε')
      (r - Real.logb 2 (supportCard (marginalRight p) : ℝ) - Real.logb 2 (1 / ε')) := by
  classical
  obtain ⟨q0, hq0_bounds, hq0_sum, hq0_max⟩ := hXY
  set M : ℝ := (supportCard (marginalRight p) : ℝ)
  have hM_pos : 0 < M := Nat.cast_pos.mpr hM
  let good : Y → Prop := fun y => ε' / M ≤ marginalRight p y
  let q : X → Y → ℝ := fun x y => if good y then q0 (x, y) else 0
  refine ⟨q, ?_, ?_, ?_⟩
  · intro x y
    by_cases hg : good y
    · simp only [q, hg, ↓reduceIte]
      exact hq0_bounds (x, y)
    · simp only [q, hg, ↓reduceIte]
      exact ⟨le_rfl, hp x y⟩
  · have hbad_le :
        ∑ y : Y, (if ¬good y then ∑ x : X, q0 (x, y) else 0) ≤ ε' := by
      have hterm : ∀ y : Y,
          (if ¬good y then ∑ x : X, q0 (x, y) else 0) ≤
            if 0 < marginalRight p y then ε' / M else 0 := by
        intro y
        by_cases hg : good y
        · simp only [hg, not_true_eq_false, ↓reduceIte]
          split_ifs
          · positivity
          · exact le_rfl
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          have hsum_le : ∑ x : X, q0 (x, y) ≤ marginalRight p y :=
            Finset.sum_le_sum fun x _ => (hq0_bounds (x, y)).2
          by_cases hpos : 0 < marginalRight p y
          · simp only [hpos, ↓reduceIte]
            have hlt : marginalRight p y < ε' / M := lt_of_not_ge hg
            linarith
          · simp only [hpos, ↓reduceIte]
            have hzero : marginalRight p y ≤ 0 := le_of_not_gt hpos
            linarith
      calc
        ∑ y : Y, (if ¬good y then ∑ x : X, q0 (x, y) else 0)
            ≤ ∑ y : Y, (if 0 < marginalRight p y then ε' / M else 0) :=
              Finset.sum_le_sum fun y _ => hterm y
        _ = (Finset.univ.filter fun y => 0 < marginalRight p y).card • (ε' / M) := by
              rw [← Finset.sum_filter, Finset.sum_const]
        _ = M * (ε' / M) := by simp [M, supportCard, nsmul_eq_mul]
        _ = ε' := mul_div_cancel₀ ε' hM_pos.ne'
    have hsplit :
        ∑ x : X, ∑ y : Y, q0 (x, y) =
          (∑ x : X, ∑ y : Y, q x y) +
            ∑ y : Y, (if ¬good y then ∑ x : X, q0 (x, y) else 0) := by
      rw [Finset.sum_comm (f := fun x y => q0 (x, y)),
        Finset.sum_comm (f := fun x y => q x y), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun y _ => ?_
      by_cases hg : good y
      · simp [q, hg]
      · simp [q, hg]
    have hq0_prod : ∑ x : X, ∑ y : Y, q0 (x, y) = ∑ xy : X × Y, q0 xy := by
      rw [Fintype.sum_prod_type]
    linarith
  · intro x y
    by_cases hg : good y
    · simp only [q, hg, ↓reduceIte]
      have hpow :
          (2 : ℝ) ^ (-(r - Real.logb 2 M - Real.logb 2 (1 / ε'))) =
            (M / ε') * (2 : ℝ) ^ (-r) := by
        have h1 : -(r - Real.logb 2 M - Real.logb 2 (1 / ε')) =
            Real.logb 2 M + Real.logb 2 (1 / ε') + (-r) := by ring
        rw [h1, Real.rpow_add two_pos, Real.rpow_add two_pos,
          Real.rpow_logb two_pos (by norm_num) hM_pos,
          Real.rpow_logb two_pos (by norm_num) (one_div_pos.mpr hε')]
        ring
      rw [hpow]
      have hmul : (ε' / M) * (M / ε') = 1 := by field_simp [hM_pos.ne', hε'.ne']
      have hcoef : 1 ≤ marginalRight p y * (M / ε') := by
        calc (1 : ℝ) = (ε' / M) * (M / ε') := hmul.symm
          _ ≤ marginalRight p y * (M / ε') :=
              mul_le_mul_of_nonneg_right hg (div_nonneg hM_pos.le hε'.le)
      calc q0 (x, y) ≤ (2 : ℝ) ^ (-r) := hq0_max (x, y)
        _ = 1 * (2 : ℝ) ^ (-r) := (one_mul _).symm
        _ ≤ (marginalRight p y * (M / ε')) * (2 : ℝ) ^ (-r) :=
            mul_le_mul_of_nonneg_right hcoef (Real.rpow_nonneg (by norm_num) _)
        _ = marginalRight p y * ((M / ε') * (2 : ℝ) ^ (-r)) := by ring
    · simp only [q, hg, ↓reduceIte]
      have hm_nn : 0 ≤ marginalRight p y := Finset.sum_nonneg fun a _ => hp a y
      exact mul_nonneg hm_nn (Real.rpow_nonneg (by norm_num) _)

end SmoothMinEntropy

section AzumaInequality

/-- Elementary hyperbolic bound `cosh u ≤ exp (u ^ 2 / 2)` for all `u : ℝ`. -/
theorem cosh_le_exp_half_sq (u : ℝ) : Real.cosh u ≤ Real.exp (u ^ 2 / 2) := by
  have hnonneg : ∀ t : ℝ, 0 ≤ t → Real.cosh t ≤ Real.exp (t ^ 2 / 2) := by
    intro t ht
    let f : ℝ → ℝ := fun x => Real.exp (-(x ^ 2 / 2)) * Real.cosh x
    have hf_deriv : ∀ x : ℝ,
        HasDerivAt f (Real.exp (-(x ^ 2 / 2)) * (Real.sinh x - x * Real.cosh x)) x := by
      intro x
      have h1 : HasDerivAt (fun y : ℝ => -(y ^ 2 / 2)) (-x) x := by
        have hsq : HasDerivAt (fun y : ℝ => y ^ 2) (2 * x) x := by
          simpa using hasDerivAt_pow 2 x
        convert (hsq.div_const 2).neg using 1
        ring
      have h2 : HasDerivAt (fun y : ℝ => Real.exp (-(y ^ 2 / 2)))
          (Real.exp (-(x ^ 2 / 2)) * (-x)) x := h1.exp
      have h3 : HasDerivAt Real.cosh (Real.sinh x) x := Real.hasDerivAt_cosh x
      convert h2.mul h3 using 1
      ring
    have hg_nonpos : ∀ x : ℝ, 0 ≤ x → Real.sinh x - x * Real.cosh x ≤ 0 := by
      intro x hx
      let g : ℝ → ℝ := fun y => Real.sinh y - y * Real.cosh y
      have hg_deriv : ∀ y : ℝ, HasDerivAt g (-(y * Real.sinh y)) y := by
        intro y
        have h1 := Real.hasDerivAt_sinh y
        have h2 := (hasDerivAt_id y).mul (Real.hasDerivAt_cosh y)
        have hsub := h1.sub h2
        have hfun : (Real.sinh - id * Real.cosh) = g := by
          funext z; simp [g]
        have hval : Real.cosh y - (1 * Real.cosh y + id y * Real.sinh y) = -(y * Real.sinh y) := by
          simp only [id_eq]; ring
        rwa [hfun, hval] at hsub
      have hanti : AntitoneOn g (Set.Icc 0 x) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 x)
        · exact fun y _ => (hg_deriv y).continuousAt.continuousWithinAt
        · exact fun y _ => (hg_deriv y).differentiableAt.differentiableWithinAt
        · intro y hy
          rw [interior_Icc] at hy
          rw [(hg_deriv y).deriv]
          have hsinh_nn : 0 ≤ Real.sinh y := Real.sinh_nonneg_iff.mpr hy.1.le
          nlinarith [hy.1]
      have hle := hanti ⟨le_rfl, hx⟩ ⟨hx, le_rfl⟩ hx
      have hg0 : g 0 = 0 := by simp [g]
      linarith
    have hanti_f : AntitoneOn f (Set.Icc 0 t) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 t)
      · exact fun y _ => (hf_deriv y).continuousAt.continuousWithinAt
      · exact fun y _ => (hf_deriv y).differentiableAt.differentiableWithinAt
      · intro y hy
        rw [interior_Icc] at hy
        rw [(hf_deriv y).deriv]
        exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (hg_nonpos y hy.1.le)
    have hle := hanti_f ⟨le_rfl, ht⟩ ⟨ht, le_rfl⟩ ht
    have hf0 : f 0 = 1 := by simp [f]
    have hft : Real.exp (-(t ^ 2 / 2)) * Real.cosh t ≤ 1 := by linarith
    calc Real.cosh t
        = Real.exp (t ^ 2 / 2) * (Real.exp (-(t ^ 2 / 2)) * Real.cosh t) := by
            rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (t ^ 2 / 2) * 1 := mul_le_mul_of_nonneg_left hft (Real.exp_pos _).le
      _ = Real.exp (t ^ 2 / 2) := mul_one _
  by_cases hu : 0 ≤ u
  · exact hnonneg u hu
  · have h := hnonneg (-u) (by linarith)
    simpa [Real.cosh_neg] using h

/-- Convexity bound for `exp(t x)` on `[-c, c]` (key step in Hoeffding/Azuma):
for `c > 0` and `|x| ≤ c`, `exp(t x) ≤ cosh(t c) + (x / c) * sinh(t c)`. -/
theorem exp_le_linear_cosh_sinh {c x : ℝ} (hc : 0 < c) (hx : |x| ≤ c) (t : ℝ) :
    Real.exp (t * x) ≤ Real.cosh (t * c) + (x / c) * Real.sinh (t * c) := by
  have hx1 : -c ≤ x := (abs_le.mp hx).1
  have hx2 : x ≤ c := (abs_le.mp hx).2
  set a : ℝ := (c + x) / (2 * c)
  set b : ℝ := (c - x) / (2 * c)
  have ha : 0 ≤ a := div_nonneg (by linarith) (by linarith)
  have hb : 0 ≤ b := div_nonneg (by linarith) (by linarith)
  have hab : a + b = 1 := by
    simp only [a, b]
    field_simp [hc.ne']
    ring
  have hcomb : a • (t * c) + b • (-(t * c)) = t * x := by
    simp only [smul_eq_mul, a, b]
    field_simp [hc.ne']
    ring
  have hconv := convexOn_exp.2 (Set.mem_univ (t * c)) (Set.mem_univ (-(t * c))) ha hb hab
  rw [hcomb] at hconv
  simp only [smul_eq_mul] at hconv
  have hrhs : a * Real.exp (t * c) + b * Real.exp (-(t * c)) =
      Real.cosh (t * c) + (x / c) * Real.sinh (t * c) := by
    rw [Real.cosh_eq, Real.sinh_eq]
    simp only [a, b]
    field_simp [hc.ne']
    ring
  linarith

/-- Martingale difference sequence relative to a finite filtration `proj : ∀ i : Fin n, Ω → Hist i`
(generalizing Definition 2.2 of arXiv:quant-ph/0612014v2):
for each step `i`, `R i` has zero expectation on every fiber of `proj i`, and the previous steps
`R j` (`j < i`) are `proj i`-measurable. -/
def IsMartingaleDiff {Ω : Type*} [Fintype Ω] {n : ℕ}
    (μ : Ω → ℝ) {Hist : Fin n → Type*} [∀ i, DecidableEq (Hist i)]
    (proj : ∀ i : Fin n, Ω → Hist i) (R : Fin n → Ω → ℝ) : Prop :=
  (∀ (i : Fin n) (ω₁ ω₂ : Ω), proj i ω₁ = proj i ω₂ →
    ∀ (j : Fin n), j < i → R j ω₁ = R j ω₂) ∧
  (∀ (i : Fin n) (h : Hist i),
    ∑ ω ∈ Finset.univ.filter (fun ω => proj i ω = h), μ ω * R i ω = 0)

/-- Finite-space Azuma inequality (Lemma 2.3 of arXiv:quant-ph/0612014v2) relative to any
filtration whose `i`-th fiber determines `R_0, …, R_{i-1}`:
if `|R_i(ω)| ≤ c` everywhere on the support of `μ` and `E[R_i | F_i] = 0`, then for all `λ > 0`,
`Pr[∑_i R_i ≥ λ n] ≤ exp(-λ² n / (2 c²))`. -/
theorem lemma2_3_azuma {Ω : Type*} [Fintype Ω] {n : ℕ}
    {μ : Ω → ℝ} (hμ : IsProb μ)
    {Hist : Fin n → Type*} [∀ i, DecidableEq (Hist i)]
    (proj : ∀ i : Fin n, Ω → Hist i)
    (R : Fin n → Ω → ℝ)
    {c lam : ℝ} (hc : 0 < c) (hlam : 0 < lam)
    (hbound : ∀ (i : Fin n) (ω : Ω), μ ω ≠ 0 → |R i ω| ≤ c)
    (hmart_meas : ∀ (i : Fin n) (ω₁ ω₂ : Ω), proj i ω₁ = proj i ω₂ →
      ∀ (j : Fin n), j < i → R j ω₁ = R j ω₂)
    (hmart_zero : ∀ (i : Fin n) (h : Hist i),
      ∑ ω ∈ Finset.univ.filter (fun ω => proj i ω = h), μ ω * R i ω = 0) :
    ∑ ω ∈ Finset.univ.filter (fun ω => lam * (n : ℝ) ≤ ∑ i : Fin n, R i ω), μ ω ≤
      Real.exp (-(lam ^ 2 * (n : ℝ)) / (2 * c ^ 2)) := by
  classical
  -- Prove the exponential MGF bound by induction on k ≤ n for arbitrary t : ℝ.
  have hmgf : ∀ (t : ℝ) (k : ℕ) (hk : k ≤ n),
      ∑ ω : Ω, μ ω * Real.exp (t * ∑ i : Fin n, if (i : ℕ) < k then R i ω else 0) ≤
        Real.exp ((k : ℝ) * (t * c) ^ 2 / 2) := by
    intro t k
    induction k with
    | zero =>
      intro _
      simp [hμ.2]
    | succ k ih =>
      intro hk
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hk_lt⟩
      let Sprev : Ω → ℝ := fun ω => ∑ i : Fin n, if (i : ℕ) < k then R i ω else 0
      have hSnext : ∀ ω : Ω,
          (∑ i : Fin n, if (i : ℕ) < k + 1 then R i ω else 0) = Sprev ω + R idx ω := by
        intro ω
        simp only [Sprev]
        have hstep : ∀ i : Fin n,
            (if (i : ℕ) < k + 1 then R i ω else 0) =
              (if (i : ℕ) < k then R i ω else 0) + (if i = idx then R i ω else 0) := by
          intro i
          by_cases hlt : (i : ℕ) < k
          · have hlt1 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
            have hne : i ≠ idx := fun h => by subst h; exact Nat.lt_irrefl k hlt
            simp [hlt, hlt1, hne]
          · by_cases heq : i = idx
            · subst heq
              simp [idx]
            · have hnot : ¬((i : ℕ) < k + 1) := by
                intro hlt1
                have hle : (i : ℕ) ≤ k := Nat.lt_succ_iff.mp hlt1
                have hge : k ≤ (i : ℕ) := Nat.le_of_not_lt hlt
                exact heq (Fin.ext (le_antisymm hle hge))
              simp [hlt, heq, hnot]
        simp_rw [hstep, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      -- Step 1: pointwise convexity bound on exp(t * R idx ω)
      have hstep_le :
          ∑ ω : Ω, μ ω * Real.exp (t * (Sprev ω + R idx ω)) ≤
            ∑ ω : Ω, μ ω * Real.exp (t * Sprev ω) *
              (Real.cosh (t * c) + (R idx ω / c) * Real.sinh (t * c)) := by
        refine Finset.sum_le_sum fun ω _ => ?_
        by_cases h0 : μ ω = 0
        · simp [h0]
        · rw [mul_add, Real.exp_add, ← mul_assoc]
          have hpos : 0 ≤ μ ω * Real.exp (t * Sprev ω) :=
            mul_nonneg (hμ.1 ω) (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_left (exp_le_linear_cosh_sinh hc (hbound idx ω h0) t) hpos
      -- Step 2: martingale cancellation of the sinh term via fiber decomposition of proj idx
      have hcancel :
          ∑ ω : Ω, μ ω * Real.exp (t * Sprev ω) * ((R idx ω / c) * Real.sinh (t * c)) = 0 := by
        have hfib := Finset.sum_fiberwise_of_maps_to
          (s := (Finset.univ : Finset Ω))
          (t := Finset.univ.image (proj idx))
          (g := proj idx)
          (fun ω _ => Finset.mem_image_of_mem _ (Finset.mem_univ ω))
          (fun ω => μ ω * Real.exp (t * Sprev ω) * ((R idx ω / c) * Real.sinh (t * c)))
        rw [← hfib]
        refine Finset.sum_eq_zero fun h hh => ?_
        rcases Finset.mem_image.mp hh with ⟨ω₀, _, rfl⟩
        have hconst : ∀ ω ∈ Finset.univ.filter (fun ω => proj idx ω = proj idx ω₀),
            Sprev ω = Sprev ω₀ := by
          intro ω hω
          have hpeq : proj idx ω = proj idx ω₀ := (Finset.mem_filter.mp hω).2
          refine Finset.sum_congr rfl fun j _ => ?_
          split_ifs with hjk
          · exact hmart_meas idx ω ω₀ hpeq j hjk
          · rfl
        have hpull :
            ∑ ω ∈ Finset.univ.filter (fun ω => proj idx ω = proj idx ω₀),
              μ ω * Real.exp (t * Sprev ω) * ((R idx ω / c) * Real.sinh (t * c)) =
            (Real.exp (t * Sprev ω₀) * Real.sinh (t * c) / c) *
              ∑ ω ∈ Finset.univ.filter (fun ω => proj idx ω = proj idx ω₀), μ ω * R idx ω := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun ω hω => ?_
          rw [hconst ω hω]
          ring
        rw [hpull, hmart_zero idx (proj idx ω₀), mul_zero]
      -- Step 3: combine with cosh ≤ exp((t c)² / 2) and induction hypothesis
      calc
        ∑ ω : Ω, μ ω * Real.exp (t * ∑ i : Fin n, if (i : ℕ) < k + 1 then R i ω else 0)
            = ∑ ω : Ω, μ ω * Real.exp (t * (Sprev ω + R idx ω)) := by
              refine Finset.sum_congr rfl fun ω _ => by rw [hSnext ω]
        _ ≤ ∑ ω : Ω, μ ω * Real.exp (t * Sprev ω) *
              (Real.cosh (t * c) + (R idx ω / c) * Real.sinh (t * c)) := hstep_le
        _ = (∑ ω : Ω, μ ω * Real.exp (t * Sprev ω) * Real.cosh (t * c)) +
              ∑ ω : Ω, μ ω * Real.exp (t * Sprev ω) * ((R idx ω / c) * Real.sinh (t * c)) := by
              simp_rw [mul_add, Finset.sum_add_distrib]
        _ = Real.cosh (t * c) * ∑ ω : Ω, μ ω * Real.exp (t * Sprev ω) := by
              rw [hcancel, add_zero, Finset.mul_sum]
              refine Finset.sum_congr rfl fun ω _ => by ring
        _ ≤ Real.exp ((t * c) ^ 2 / 2) * Real.exp ((k : ℝ) * (t * c) ^ 2 / 2) := by
              have hsum_nn : 0 ≤ ∑ ω : Ω, μ ω * Real.exp (t * Sprev ω) :=
                Finset.sum_nonneg fun ω _ => mul_nonneg (hμ.1 ω) (Real.exp_pos _).le
              exact mul_le_mul (cosh_le_exp_half_sq (t * c)) (ih (Nat.le_of_succ_le hk))
                hsum_nn (Real.exp_pos _).le
        _ = Real.exp (((k + 1 : ℕ) : ℝ) * (t * c) ^ 2 / 2) := by
              rw [← Real.exp_add]
              congr 1
              push_cast
              ring
  -- Markov's inequality with t = lam / c²
  set t : ℝ := lam / c ^ 2
  have ht_pos : 0 < t := div_pos hlam (sq_pos_of_pos hc)
  have hfull : ∑ ω : Ω, μ ω * Real.exp (t * ∑ i : Fin n, R i ω) ≤
      Real.exp ((n : ℝ) * (t * c) ^ 2 / 2) := by
    have h0 := hmgf t n le_rfl
    have heq : ∀ ω : Ω, (∑ i : Fin n, if (i : ℕ) < n then R i ω else 0) = ∑ i : Fin n, R i ω := by
      intro ω
      refine Finset.sum_congr rfl fun i _ => by simp [i.isLt]
    simpa [heq] using h0
  have hmarkov :
      Real.exp (t * (lam * (n : ℝ))) *
          ∑ ω ∈ Finset.univ.filter (fun ω => lam * (n : ℝ) ≤ ∑ i : Fin n, R i ω), μ ω ≤
        ∑ ω : Ω, μ ω * Real.exp (t * ∑ i : Fin n, R i ω) := by
    rw [Finset.mul_sum]
    calc
      ∑ ω ∈ Finset.univ.filter (fun ω => lam * (n : ℝ) ≤ ∑ i : Fin n, R i ω),
          Real.exp (t * (lam * (n : ℝ))) * μ ω
          ≤ ∑ ω ∈ Finset.univ.filter (fun ω => lam * (n : ℝ) ≤ ∑ i : Fin n, R i ω),
              μ ω * Real.exp (t * ∑ i : Fin n, R i ω) := by
            refine Finset.sum_le_sum fun ω hω => ?_
            have hge : lam * (n : ℝ) ≤ ∑ i : Fin n, R i ω := (Finset.mem_filter.mp hω).2
            rw [mul_comm]
            exact mul_le_mul_of_nonneg_left
              (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hge ht_pos.le)) (hμ.1 ω)
      _ ≤ ∑ ω : Ω, μ ω * Real.exp (t * ∑ i : Fin n, R i ω) := by
            refine Finset.sum_le_univ_sum_of_nonneg fun ω =>
              mul_nonneg (hμ.1 ω) (Real.exp_pos _).le
  have hcomb :
      Real.exp (t * (lam * (n : ℝ))) *
          ∑ ω ∈ Finset.univ.filter (fun ω => lam * (n : ℝ) ≤ ∑ i : Fin n, R i ω), μ ω ≤
        Real.exp ((n : ℝ) * (t * c) ^ 2 / 2) := le_trans hmarkov hfull
  have hdiv :
      ∑ ω ∈ Finset.univ.filter (fun ω => lam * (n : ℝ) ≤ ∑ i : Fin n, R i ω), μ ω ≤
        Real.exp ((n : ℝ) * (t * c) ^ 2 / 2 - t * (lam * (n : ℝ))) := by
    rw [Real.exp_sub, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact hcomb
  have hexp_eq :
      (n : ℝ) * (t * c) ^ 2 / 2 - t * (lam * (n : ℝ)) = -(lam ^ 2 * (n : ℝ)) / (2 * c ^ 2) := by
    simp only [t]
    field_simp [hc.ne']
    ring
  rwa [hexp_eq] at hdiv

end AzumaInequality

section AnalyticLemmaA1

/-- Analytic inversion estimate (Lemma A.1 of arXiv:quant-ph/0612014v2):
for any `0 < x < exp(-1)` such that `y = x * log₂(1 / x) < 1 / 4`, we have
`y / (4 * log₂(1 / y)) < x`. -/
theorem lemmaA1_inverse_bound {x : ℝ} (hx0 : 0 < x) (hx1 : x < Real.exp (-1))
    (hy_lt : x * Real.logb 2 (1 / x) < 1 / 4) :
    (x * Real.logb 2 (1 / x)) / (4 * Real.logb 2 (1 / (x * Real.logb 2 (1 / x)))) < x := by
  set u : ℝ := Real.logb 2 (1 / x)
  set y : ℝ := x * u
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hx_lt1 : x < 1 := lt_trans hx1 (by rw [Real.exp_lt_one_iff]; norm_num)
  have h1x_gt1 : 1 < 1 / x := (one_lt_div hx0).mpr hx_lt1
  have hu_pos : 0 < u := Real.logb_pos one_lt_two h1x_gt1
  have hy_pos : 0 < y := mul_pos hx0 hu_pos
  have h1y_gt1 : 1 < 1 / y := (one_lt_div hy_pos).mpr (lt_trans hy_lt (by norm_num))
  have hlogy_pos : 0 < Real.logb 2 (1 / y) := Real.logb_pos one_lt_two h1y_gt1
  have hlogy_eq : Real.logb 2 (1 / y) = u - Real.logb 2 u := by
    have h1y : 1 / y = (1 / x) / u := by
      simp only [y]
      field_simp [hx0.ne', hu_pos.ne']
    rw [h1y, Real.logb_div (one_div_pos.mpr hx0).ne' hu_pos.ne']
  -- Suffices to show 4 * (u - log₂ u) > u, i.e., 3 * ln 2 * u > 4 * ln u.
  have hkey : u < 4 * (u - Real.logb 2 u) := by
    have hlog2_gt : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlog2_lt : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
    have hln_le : Real.log u ≤ Real.log 2 + u / 2 - 1 := by
      have h1 : Real.log (u / 2) ≤ u / 2 - 1 := Real.log_le_sub_one_of_pos (by positivity)
      have h2 : Real.log (u / 2) = Real.log u - Real.log 2 :=
        Real.log_div hu_pos.ne' (by norm_num)
      linarith
    have h3u : 4 * Real.log u < 3 * Real.log 2 * u := by nlinarith
    have hlogb : Real.logb 2 u = Real.log u / Real.log 2 := rfl
    rw [hlogb]
    have h4 : 4 * (Real.log u / Real.log 2) < 3 * u := by
      rw [mul_div_assoc', div_lt_iff₀ hlog2_pos]
      linarith
    linarith
  rw [div_lt_iff₀ (by positivity : 0 < 4 * Real.logb 2 (1 / y))]
  calc y = x * u := rfl
    _ < x * (4 * (u - Real.logb 2 u)) := mul_lt_mul_of_pos_left hkey hx0
    _ = x * (4 * Real.logb 2 (1 / y)) := by rw [hlogy_eq]

/-- Monotonicity of `t ↦ t * log₂(1 / t)` on `[0, exp(-1)]`. -/
lemma negMulLogb_mono_on {a b : ℝ} (ha0 : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ Real.exp (-1)) :
    Real.negMulLog a / Real.log 2 ≤ Real.negMulLog b / Real.log 2 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine div_le_div_of_nonneg_right ?_ hlog2.le
  have hmono : MonotoneOn Real.negMulLog (Set.Icc 0 (Real.exp (-1))) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.exp (-1)))
    · exact Real.continuous_negMulLog.continuousOn
    · intro x hx
      rw [interior_Icc] at hx
      exact (Real.hasDerivAt_negMulLog hx.1.ne').differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(Real.hasDerivAt_negMulLog hx.1.ne').deriv]
      have hlog_le : Real.log x ≤ -1 := by
        rw [← Real.log_exp (-1)]
        exact Real.log_le_log hx.1 hx.2.le
      linarith
  exact hmono ⟨ha0, le_trans hab hb⟩ ⟨le_trans ha0 hab, hb⟩ hab

end AnalyticLemmaA1

section Theorem3_1

/-- Prefix restriction of a sequence `z : Fin n → Z` to its first `k` coordinates (`k ≤ n`). -/
def takePrefix {Z : Type*} {n : ℕ} (k : ℕ) (hk : k ≤ n) (z : Fin n → Z) : Fin k → Z :=
  fun j => z ⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩

/-- Marginal probability of a prefix `u : Fin k → Z` under `P : (Fin n → Z) → ℝ`. -/
def prefixProb {Z : Type*} [Fintype Z] {n : ℕ} (P : (Fin n → Z) → ℝ)
    {k : ℕ} (hk : k ≤ n) (u : Fin k → Z) : ℝ :=
  open Classical in
  ∑ z ∈ Finset.univ.filter (fun z : Fin n → Z => takePrefix k hk z = u), P z

/-- Conditional probability `P(Z_i = a | Z_{<i} = u)` for step `i : Fin n`. -/
def stepCondProb {Z : Type*} [Fintype Z] {n : ℕ} (P : (Fin n → Z) → ℝ)
    (i : Fin n) (u : Fin i.1 → Z) (a : Z) : ℝ :=
  open Classical in
  (∑ z ∈ Finset.univ.filter
    (fun z : Fin n → Z => takePrefix i.1 i.isLt.le z = u ∧ z i = a), P z) /
      prefixProb P i.isLt.le u

/-- Prefix marginal sums of conditional probabilities equal 1 whenever `prefixProb > 0`. -/
lemma stepCondProb_sum_one {Z : Type*} [Fintype Z] {n : ℕ} {P : (Fin n → Z) → ℝ}
    (i : Fin n) (u : Fin i.1 → Z) (hpos : 0 < prefixProb P i.isLt.le u) :
    ∑ a : Z, stepCondProb P i u a = 1 := by
  classical
  unfold stepCondProb
  rw [← Finset.sum_div, div_eq_one_iff_eq hpos.ne']
  unfold prefixProb
  have hfib := Finset.sum_fiberwise_of_maps_to
    (s := Finset.univ.filter (fun z : Fin n → Z => takePrefix i.1 i.isLt.le z = u))
    (t := (Finset.univ : Finset Z))
    (g := fun z : Fin n → Z => z i)
    (fun _ _ => Finset.mem_univ _)
    P
  rw [← hfib]
  refine Finset.sum_congr rfl fun a _ => ?_
  refine Finset.sum_congr ?_ (fun _ _ => rfl)
  ext z
  simp [and_comm]

/-- Nonnegativity of `stepCondProb`. -/
lemma stepCondProb_nonneg {Z : Type*} [Fintype Z] {n : ℕ} {P : (Fin n → Z) → ℝ}
    (hP : ∀ z, 0 ≤ P z) (i : Fin n) (u : Fin i.1 → Z) (a : Z) :
    0 ≤ stepCondProb P i u a :=
  div_nonneg (Finset.sum_nonneg fun z _ => hP z) (Finset.sum_nonneg fun z _ => hP z)

/-- Upper bound `stepCondProb ≤ 1`. -/
lemma stepCondProb_le_one {Z : Type*} [Fintype Z] {n : ℕ} {P : (Fin n → Z) → ℝ}
    (hP : ∀ z, 0 ≤ P z) (i : Fin n) (u : Fin i.1 → Z) (a : Z) :
    stepCondProb P i u a ≤ 1 := by
  classical
  unfold stepCondProb
  by_cases h0 : prefixProb P i.isLt.le u = 0
  · simp [h0]
  · have hpos : 0 < prefixProb P i.isLt.le u :=
      lt_of_le_of_ne (Finset.sum_nonneg fun z _ => hP z) (Ne.symm h0)
    rw [div_le_one hpos]
    unfold prefixProb
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun z _ _ => hP z)
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact hz.1

/-- Product chain rule for a finite sequence distribution:
if `P z > 0`, then `∏ i : Fin n, stepCondProb P i (takePrefix i _ z) (z i) = P z`. -/
theorem prod_stepCondProb_eq {Z : Type*} [Fintype Z] {n : ℕ} {P : (Fin n → Z) → ℝ}
    (hP : IsProb P) {z : Fin n → Z} (hz : 0 < P z) :
    ∏ i : Fin n, stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) = P z := by
  classical
  -- Show by induction on k ≤ n that ∏_{i < k} stepCondProb = prefixProb k.
  have hind : ∀ (k : ℕ) (hk : k ≤ n),
      ∏ i : Fin n, (if (i : ℕ) < k then stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) else 1) =
        prefixProb P hk (takePrefix k hk z) := by
    intro k
    induction k with
    | zero =>
      intro hk
      simp only [Nat.not_lt_zero, ↓reduceIte, Finset.prod_const_one]
      unfold prefixProb
      have hall : Finset.univ.filter (fun w : Fin n → Z => takePrefix 0 hk w = takePrefix 0 hk z) =
          Finset.univ := by
        ext w
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        funext j
        exact Fin.elim0 j
      rw [hall, hP.2]
    | succ k ih =>
      intro hk
      have hk_lt : k < n := Nat.lt_of_succ_le hk
      let idx : Fin n := ⟨k, hk_lt⟩
      have hprod_split :
          ∏ i : Fin n,
              (if (i : ℕ) < k + 1 then stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) else 1) =
            (∏ i : Fin n,
              (if (i : ℕ) < k then stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) else 1)) *
              stepCondProb P idx (takePrefix k hk_lt.le z) (z idx) := by
        have hpt : ∀ i : Fin n,
            (if (i : ℕ) < k + 1 then stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) else 1) =
              (if (i : ℕ) < k then stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) else 1) *
                (if i = idx then stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) else 1) := by
          intro i
          by_cases hlt : (i : ℕ) < k
          · have hlt1 : (i : ℕ) < k + 1 := Nat.lt_succ_of_lt hlt
            have hne : i ≠ idx := fun h => by subst h; exact Nat.lt_irrefl k hlt
            simp [hlt, hlt1, hne]
          · by_cases heq : i = idx
            · subst heq
              simp [idx]
            · have hnot : ¬((i : ℕ) < k + 1) := by
                intro hlt1
                exact heq (Fin.ext (le_antisymm (Nat.lt_succ_iff.mp hlt1) (Nat.le_of_not_lt hlt)))
              simp [hlt, heq, hnot]
        simp_rw [hpt, Finset.prod_mul_distrib, Finset.prod_ite_eq']
        simp [idx]
      rw [hprod_split, ih hk_lt.le]
      have hpref_pos : 0 < prefixProb P hk_lt.le (takePrefix k hk_lt.le z) := by
        unfold prefixProb
        have hmem : z ∈ Finset.univ.filter (fun w => takePrefix k hk_lt.le w = takePrefix k hk_lt.le z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩
        exact lt_of_lt_of_le hz (Finset.single_le_sum (fun w _ => hP.1 w) hmem)
      unfold stepCondProb
      rw [mul_div_cancel₀ _ hpref_pos.ne']
      unfold prefixProb
      refine Finset.sum_congr ?_ (fun _ _ => rfl)
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hpref, hzi⟩
        funext j
        by_cases hjk : (j : ℕ) < k
        · exact congrFun hpref ⟨j.1, hjk⟩
        · have hj_eq : (j : ℕ) = k :=
            le_antisymm (Nat.lt_succ_iff.mp j.isLt) (Nat.le_of_not_lt hjk)
          have hfin : (⟨j.1, Nat.lt_of_lt_of_le j.2 hk⟩ : Fin n) = idx := Fin.ext hj_eq
          simpa [takePrefix, hfin] using hzi
      · intro hfull
        refine ⟨?_, ?_⟩
        · funext j
          exact congrFun hfull ⟨j.1, Nat.lt_succ_of_lt j.2⟩
        · exact congrFun hfull ⟨k, Nat.lt_succ_self k⟩
  have hfull := hind n le_rfl
  have hlhs :
      (∏ i : Fin n, if (i : ℕ) < n then stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) else 1) =
        ∏ i : Fin n, stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) := by
    refine Finset.prod_congr rfl fun i _ => by simp [i.isLt]
  have hrhs : prefixProb P le_rfl (takePrefix n le_rfl z) = P z := by
    unfold prefixProb
    have hsing : Finset.univ.filter (fun w : Fin n → Z => takePrefix n le_rfl w = takePrefix n le_rfl z) =
        {z} := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hw; funext j; exact congrFun hw j
      · intro hw; subst hw; rfl
    rw [hsing, Finset.sum_singleton]
  rw [← hlhs, hfull, hrhs]

/-- Sequential Shannon-entropy to smooth min-entropy theorem
(Theorem 3.1 of arXiv:quant-ph/0612014v2):
let `Z₁, …, Zₙ` take values in a finite alphabet `Z` (`|Z| ≥ 2`) with joint distribution `P`,
and suppose every step `i` satisfies the conditional Shannon entropy bound
`H(Z_i | Z_{<i} = u) ≥ h` whenever `P(Z_{<i} = u) > 0`.
Then for every `0 < λ < 1 / 2`,
`H_∞^ε(Z₁, …, Zₙ) ≥ (h - 2 λ) n` with
`ε = exp(-λ² n / (32 (log₂(|Z| / λ))²))`. -/
theorem theorem3_1_sequential_smooth_min_entropy {Z : Type*} [Fintype Z] {n : ℕ}
    (hZ : 2 ≤ Fintype.card Z)
    {P : (Fin n → Z) → ℝ} (hP : IsProb P)
    {h lam : ℝ} (_hh : 0 ≤ h) (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hent : ∀ (i : Fin n) (u : Fin i.1 → Z), 0 < prefixProb P i.isLt.le u →
      h ≤ shannonEntropyBit (stepCondProb P i u)) :
    HasSmoothMinEntropyGE P
      (Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (Real.logb 2 ((Fintype.card Z : ℝ) / lam)) ^ 2)))
      ((h - 2 * lam) * (n : ℝ)) := by
  classical
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  set cardZ : ℝ := (Fintype.card Z : ℝ)
  have hcardZ_ge2 : (2 : ℝ) ≤ cardZ := by dsimp [cardZ]; exact_mod_cast hZ
  have hcardZ_pos : 0 < cardZ := by linarith
  -- Step 1: find δ ∈ (0, exp(-1)) solving cardZ * δ * log₂(1 / δ) = lam via IVT.
  let φ : ℝ → ℝ := fun t => cardZ * (Real.negMulLog t / Real.log 2)
  have hφ_cont : ContinuousOn φ (Set.Icc 0 (Real.exp (-1))) := by
    refine Continuous.continuousOn ?_
    exact continuous_const.mul (Real.continuous_negMulLog.div_const _)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hφe : lam < φ (Real.exp (-1)) := by
    have he_val : φ (Real.exp (-1)) = cardZ / (Real.exp 1 * Real.log 2) := by
      unfold φ Real.negMulLog
      rw [Real.log_exp, Real.exp_neg]
      field_simp [hlog2_pos.ne', (Real.exp_pos 1).ne']
    rw [he_val]
    have hexp_lt : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
    have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
    have hden_pos : 0 < Real.exp 1 * Real.log 2 := mul_pos (Real.exp_pos 1) hlog2_pos
    rw [lt_div_iff₀ hden_pos]
    nlinarith
  have hmem : lam ∈ Set.Icc (φ 0) (φ (Real.exp (-1))) := ⟨by linarith, hφe.le⟩
  obtain ⟨δ, hδ_mem, hδ_eq⟩ := intermediate_value_Icc (Real.exp_pos (-1)).le hφ_cont hmem
  have hδ_pos : 0 < δ := by
    rcases lt_or_eq_of_le hδ_mem.1 with hlt | heq
    · exact hlt
    · exfalso; rw [← heq, hφ0] at hδ_eq; linarith
  have hδ_lt_e : δ < Real.exp (-1) := by
    rcases lt_or_eq_of_le hδ_mem.2 with hlt | heq
    · exact hlt
    · exfalso; rw [heq] at hδ_eq; linarith
  have hδ_log_eq : cardZ * (δ * Real.logb 2 (1 / δ)) = lam := by
    have h1 : Real.negMulLog δ / Real.log 2 = δ * Real.logb 2 (1 / δ) := by
      unfold Real.negMulLog Real.logb
      rw [one_div, Real.log_inv]
      ring
    simpa [φ, h1] using hδ_eq
  -- Step 2: apply Lemma A.1 to bound c = log₂(1/δ) < 4 * log₂(cardZ / lam).
  set c : ℝ := Real.logb 2 (1 / δ)
  have hδ_lt1 : δ < 1 := lt_trans hδ_lt_e (by rw [Real.exp_lt_one_iff]; norm_num)
  have hc_pos : 0 < c := Real.logb_pos one_lt_two ((one_lt_div hδ_pos).mpr hδ_lt1)
  have hy_val : δ * Real.logb 2 (1 / δ) = lam / cardZ := by
    rw [eq_div_iff hcardZ_pos.ne', mul_comm]
    exact hδ_log_eq
  have hy_lt : δ * Real.logb 2 (1 / δ) < 1 / 4 := by
    rw [hy_val, div_lt_iff₀ hcardZ_pos]
    nlinarith
  have hA1 := lemmaA1_inverse_bound hδ_pos hδ_lt_e hy_lt
  rw [hy_val] at hA1
  have h1y_eq : 1 / (lam / cardZ) = cardZ / lam := by field_simp [hcardZ_pos.ne', hlam0.ne']
  rw [h1y_eq] at hA1
  have hlogZ_pos : 0 < Real.logb 2 (cardZ / lam) := by
    refine Real.logb_pos one_lt_two ?_
    rw [one_lt_div hlam0]
    linarith
  have hc_lt : c < 4 * Real.logb 2 (cardZ / lam) := by
    have hc_eq : c = (lam / cardZ) / δ := by
      rw [eq_div_iff hδ_pos.ne', mul_comm]
      exact hy_val
    rw [hc_eq, div_lt_iff₀ hδ_pos]
    have hmul := mul_lt_mul_of_pos_right hA1 (by positivity : 0 < 4 * Real.logb 2 (cardZ / lam))
    rw [div_mul_cancel₀ _ (by positivity : 4 * Real.logb 2 (cardZ / lam) ≠ 0)] at hmul
    linarith
  -- Step 3: define truncated log-likelihood S̃_i and its martingale difference R_i.
  let Stilde : Fin n → (Fin n → Z) → ℝ := fun i z =>
    let p := stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i)
    if δ ≤ p then Real.logb 2 p else 0
  let condExp : (i : Fin n) → (Fin i.1 → Z) → ℝ := fun i u =>
    ∑ a : Z, stepCondProb P i u a * (if δ ≤ stepCondProb P i u a then Real.logb 2 (stepCondProb P i u a) else 0)
  let R : Fin n → (Fin n → Z) → ℝ := fun i z =>
    Stilde i z - condExp i (takePrefix i.1 i.isLt.le z)
  -- Bounds on Stilde and condExp: both lie in [-c, 0], so |R_i| ≤ c.
  have hStilde_bounds : ∀ (i : Fin n) (z : Fin n → Z), -c ≤ Stilde i z ∧ Stilde i z ≤ 0 := by
    intro i z
    simp only [Stilde]
    set p := stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i)
    split_ifs with hδp
    · have hp_pos : 0 < p := lt_of_lt_of_le hδ_pos hδp
      have hp_le1 : p ≤ 1 := stepCondProb_le_one hP.1 i _ _
      constructor
      · have hlog_ge : Real.logb 2 δ ≤ Real.logb 2 p :=
          Real.logb_le_logb_of_le one_lt_two hδ_pos hδp
        have hnegc : -c = Real.logb 2 δ := by
          simp only [c, one_div, Real.logb_inv, neg_neg]
        linarith
      · exact Real.logb_nonpos one_lt_two hp_pos.le hp_le1
    · exact ⟨by linarith, le_rfl⟩
  have hcondExp_bounds : ∀ (i : Fin n) (u : Fin i.1 → Z),
      0 < prefixProb P i.isLt.le u → -c ≤ condExp i u ∧ condExp i u ≤ 0 := by
    intro i u hupos
    have hsum1 := stepCondProb_sum_one i u hupos
    have hpt_bounds : ∀ a : Z,
        -c * stepCondProb P i u a ≤
            stepCondProb P i u a * (if δ ≤ stepCondProb P i u a then Real.logb 2 (stepCondProb P i u a) else 0) ∧
          stepCondProb P i u a * (if δ ≤ stepCondProb P i u a then Real.logb 2 (stepCondProb P i u a) else 0) ≤ 0 := by
      intro a
      set p := stepCondProb P i u a
      have hp_nn : 0 ≤ p := stepCondProb_nonneg hP.1 i u a
      have hp_le1 : p ≤ 1 := stepCondProb_le_one hP.1 i u a
      split_ifs with hδp
      · have hp_pos : 0 < p := lt_of_lt_of_le hδ_pos hδp
        have hlog_ge : -c ≤ Real.logb 2 p := by
          have hnegc : -c = Real.logb 2 δ := by simp only [c, one_div, Real.logb_inv, neg_neg]
          rw [hnegc]
          exact Real.logb_le_logb_of_le one_lt_two hδ_pos hδp
        have hlog_le : Real.logb 2 p ≤ 0 := Real.logb_nonpos one_lt_two hp_pos.le hp_le1
        exact ⟨by nlinarith, mul_nonpos_of_nonneg_of_nonpos hp_nn hlog_le⟩
      · exact ⟨by nlinarith, by simp⟩
    constructor
    · calc -c = -c * ∑ a : Z, stepCondProb P i u a := by rw [hsum1, mul_one]
        _ = ∑ a : Z, -c * stepCondProb P i u a := Finset.mul_sum ..
        _ ≤ condExp i u := Finset.sum_le_sum fun a _ => (hpt_bounds a).1
    · exact Finset.sum_nonpos fun a _ => (hpt_bounds a).2
  have hR_bound : ∀ (i : Fin n) (z : Fin n → Z), P z ≠ 0 → |R i z| ≤ c := by
    intro i z hz0
    have hupos : 0 < prefixProb P i.isLt.le (takePrefix i.1 i.isLt.le z) := by
      unfold prefixProb
      have hzpos : 0 < P z := lt_of_le_of_ne (hP.1 z) (Ne.symm hz0)
      have hmem : z ∈ Finset.univ.filter
          (fun w : Fin n → Z => takePrefix i.1 i.isLt.le w = takePrefix i.1 i.isLt.le z) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩
      exact lt_of_lt_of_le hzpos (Finset.single_le_sum (fun w _ => hP.1 w) hmem)
    have hS := hStilde_bounds i z
    have hE := hcondExp_bounds i (takePrefix i.1 i.isLt.le z) hupos
    rw [abs_le]
    constructor <;> simp only [R] <;> linarith
  -- Step 4: verify martingale difference condition relative to prefix filtration takePrefix i.
  have hmart_meas : ∀ (i : Fin n) (z₁ z₂ : Fin n → Z),
      takePrefix i.1 i.isLt.le z₁ = takePrefix i.1 i.isLt.le z₂ →
      ∀ (j : Fin n), j < i → R j z₁ = R j z₂ := by
    intro i z₁ z₂ hpref j hji
    have hzj : z₁ j = z₂ j := congrFun hpref ⟨j.1, hji⟩
    have hpref_j : takePrefix j.1 j.isLt.le z₁ = takePrefix j.1 j.isLt.le z₂ := by
      funext l
      exact congrFun hpref ⟨l.1, lt_trans l.2 hji⟩
    simp only [R, Stilde, hzj, hpref_j]
  have hmart_zero : ∀ (i : Fin n) (u : Fin i.1 → Z),
      ∑ z ∈ Finset.univ.filter (fun z : Fin n → Z => takePrefix i.1 i.isLt.le z = u),
        P z * R i z = 0 := by
    intro i u
    by_cases hu0 : prefixProb P i.isLt.le u = 0
    · refine Finset.sum_eq_zero fun z hz => ?_
      have hP0 : P z = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg (fun w _ => hP.1 w)).mp hu0 z hz
      simp [hP0]
    · have hupos : 0 < prefixProb P i.isLt.le u :=
        lt_of_le_of_ne (Finset.sum_nonneg fun w _ => hP.1 w) (Ne.symm hu0)
      have hsplit :
          ∑ z ∈ Finset.univ.filter (fun z : Fin n → Z => takePrefix i.1 i.isLt.le z = u),
            P z * R i z =
          (∑ z ∈ Finset.univ.filter (fun z : Fin n → Z => takePrefix i.1 i.isLt.le z = u),
            P z * Stilde i z) -
          (prefixProb P i.isLt.le u) * condExp i u := by
        simp only [R, mul_sub, Finset.sum_sub_distrib]
        congr 1
        unfold prefixProb
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun z hz => ?_
        have heq : takePrefix i.1 i.isLt.le z = u := (Finset.mem_filter.mp hz).2
        rw [heq]
      rw [hsplit, sub_eq_zero]
      -- Fiber the first sum by z i = a
      have hfib := Finset.sum_fiberwise_of_maps_to
        (s := Finset.univ.filter (fun z : Fin n → Z => takePrefix i.1 i.isLt.le z = u))
        (t := (Finset.univ : Finset Z))
        (g := fun z : Fin n → Z => z i)
        (fun _ _ => Finset.mem_univ _)
        (fun z => P z * Stilde i z)
      rw [← hfib]
      unfold condExp
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hset :
          (Finset.univ.filter (fun z : Fin n → Z => takePrefix i.1 i.isLt.le z = u)).filter
            (fun z => z i = a) =
          Finset.univ.filter (fun z : Fin n → Z => takePrefix i.1 i.isLt.le z = u ∧ z i = a) := by
        ext z; simp
      rw [hset]
      have hconst : ∀ z ∈ Finset.univ.filter
          (fun z : Fin n → Z => takePrefix i.1 i.isLt.le z = u ∧ z i = a),
          Stilde i z = if δ ≤ stepCondProb P i u a then Real.logb 2 (stepCondProb P i u a) else 0 := by
        intro z hz
        obtain ⟨hpz, hza⟩ := (Finset.mem_filter.mp hz).2
        simp only [Stilde, hpz, hza]
      rw [Finset.sum_congr rfl fun z hz => by rw [hconst z hz], ← Finset.sum_mul]
      unfold stepCondProb
      rw [← mul_assoc, mul_div_cancel₀ _ hupos.ne']
  -- Step 5: truncation bias bound: condExp i u ≤ -h + lam whenever prefixProb > 0.
  have hcondExp_le : ∀ (i : Fin n) (u : Fin i.1 → Z),
      0 < prefixProb P i.isLt.le u → condExp i u ≤ -h + lam := by
    intro i u hupos
    have hH : h ≤ shannonEntropyBit (stepCondProb P i u) := hent i u hupos
    have hdiff : condExp i u + shannonEntropyBit (stepCondProb P i u) ≤ lam := by
      have hsh_eq : shannonEntropyBit (stepCondProb P i u) =
          ∑ a : Z, Real.negMulLog (stepCondProb P i u a) / Real.log 2 := by
        unfold shannonEntropyBit shannonEntropyNat
        rw [Finset.sum_div]
      rw [hsh_eq]
      unfold condExp
      rw [← Finset.sum_add_distrib]
      have hpt : ∀ a : Z,
          stepCondProb P i u a *
              (if δ ≤ stepCondProb P i u a then Real.logb 2 (stepCondProb P i u a) else 0) +
            Real.negMulLog (stepCondProb P i u a) / Real.log 2 ≤
          Real.negMulLog δ / Real.log 2 := by
        intro a
        set p := stepCondProb P i u a
        have hp_nn : 0 ≤ p := stepCondProb_nonneg hP.1 i u a
        split_ifs with hδp
        · have hcancel : p * Real.logb 2 p + Real.negMulLog p / Real.log 2 = 0 := by
            unfold Real.logb Real.negMulLog
            ring
          rw [hcancel]
          exact div_nonneg (Real.negMulLog_nonneg hδ_pos.le hδ_lt1.le) hlog2_pos.le
        · have hlt : p < δ := lt_of_not_ge hδp
          rw [mul_zero, zero_add]
          exact negMulLogb_mono_on hp_nn hlt.le hδ_lt_e.le
      calc
        ∑ a : Z, (stepCondProb P i u a *
              (if δ ≤ stepCondProb P i u a then Real.logb 2 (stepCondProb P i u a) else 0) +
            Real.negMulLog (stepCondProb P i u a) / Real.log 2)
            ≤ ∑ _a : Z, Real.negMulLog δ / Real.log 2 := Finset.sum_le_sum fun a _ => hpt a
        _ = cardZ * (Real.negMulLog δ / Real.log 2) := by simp [cardZ]
        _ = lam := hδ_eq
    linarith
  -- Step 6: show that P z ≥ 2^(-(h - 2*lam)*n) implies ∑ i, R i z ≥ lam * n.
  have hbad_sub :
      Finset.univ.filter (fun z : Fin n → Z => (2 : ℝ) ^ (-((h - 2 * lam) * (n : ℝ))) ≤ P z) ⊆
        Finset.univ.filter (fun z : Fin n → Z => lam * (n : ℝ) ≤ ∑ i : Fin n, R i z) := by
    intro z hz
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    have hPz_pos : 0 < P z := lt_of_lt_of_le (Real.rpow_pos_of_pos two_pos _) hz
    have hstep_ge : ∀ i : Fin n,
        Real.logb 2 (stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i)) + h - lam ≤ R i z := by
      intro i
      have hupos : 0 < prefixProb P i.isLt.le (takePrefix i.1 i.isLt.le z) := by
        unfold prefixProb
        have hmem : z ∈ Finset.univ.filter
            (fun w : Fin n → Z => takePrefix i.1 i.isLt.le w = takePrefix i.1 i.isLt.le z) :=
          Finset.mem_filter.mpr ⟨Finset.mem_univ z, rfl⟩
        exact lt_of_lt_of_le hPz_pos (Finset.single_le_sum (fun w _ => hP.1 w) hmem)
      have hE := hcondExp_le i (takePrefix i.1 i.isLt.le z) hupos
      have hS_ge : Real.logb 2 (stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i)) ≤ Stilde i z := by
        simp only [Stilde]
        set p := stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i)
        split_ifs with hδp
        · exact le_rfl
        · exact Real.logb_nonpos one_lt_two (stepCondProb_nonneg hP.1 i _ _)
            (stepCondProb_le_one hP.1 i _ _)
      simp only [R]
      linarith
    have hsum_log :
        ∑ i : Fin n, Real.logb 2 (stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i)) =
          Real.logb 2 (P z) := by
      have hprod := prod_stepCondProb_eq hP hPz_pos
      have hpos_each : ∀ i : Fin n,
          0 < stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) := by
        intro i
        by_contra hnp
        have hzero : stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i) = 0 :=
          le_antisymm (le_of_not_gt hnp) (stepCondProb_nonneg hP.1 i _ _)
        have hprod0 : ∏ j : Fin n, stepCondProb P j (takePrefix j.1 j.isLt.le z) (z j) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ i) hzero
        linarith
      rw [← hprod]
      unfold Real.logb
      rw [← Finset.sum_div, ← Real.log_prod fun i _ => (hpos_each i).ne']
    have hlogP : -((h - 2 * lam) * (n : ℝ)) ≤ Real.logb 2 (P z) := by
      have h1 := Real.logb_le_logb_of_le one_lt_two (Real.rpow_pos_of_pos two_pos _) hz
      rwa [Real.logb_rpow two_pos (by norm_num)] at h1
    have hsum_ge :
        ∑ i : Fin n, (Real.logb 2 (stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i)) + h - lam) ≤
          ∑ i : Fin n, R i z := Finset.sum_le_sum fun i _ => hstep_ge i
    have hsum_simp :
        ∑ i : Fin n, (Real.logb 2 (stepCondProb P i (takePrefix i.1 i.isLt.le z) (z i)) + h - lam) =
          Real.logb 2 (P z) + (h - lam) * (n : ℝ) := by
      simp_rw [add_sub_assoc, Finset.sum_add_distrib, hsum_log, Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    linarith
  -- Step 7: apply Azuma's inequality and compare exponents via c < 4 log₂(|Z|/λ).
  have hazuma := lemma2_3_azuma hP (fun i => takePrefix i.1 i.isLt.le) R hc_pos hlam0
    hR_bound hmart_meas hmart_zero
  have hexp_le :
      Real.exp (-(lam ^ 2 * (n : ℝ)) / (2 * c ^ 2)) ≤
        Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (Real.logb 2 (cardZ / lam)) ^ 2)) := by
    apply Real.exp_le_exp.mpr
    have hc2_lt : 2 * c ^ 2 < 32 * (Real.logb 2 (cardZ / lam)) ^ 2 := by nlinarith
    have hnum_nn : 0 ≤ lam ^ 2 * (n : ℝ) := by positivity
    have hdiv_le :
        (lam ^ 2 * (n : ℝ)) / (32 * (Real.logb 2 (cardZ / lam)) ^ 2) ≤
          (lam ^ 2 * (n : ℝ)) / (2 * c ^ 2) :=
      div_le_div_of_nonneg_left hnum_nn (by positivity) hc2_lt.le
    rw [neg_div, neg_div]
    linarith
  -- Step 8: construct the smooth event distribution q by zeroing out the bad set.
  let bad : Finset (Fin n → Z) :=
    Finset.univ.filter (fun z : Fin n → Z => (2 : ℝ) ^ (-((h - 2 * lam) * (n : ℝ))) ≤ P z)
  let q : (Fin n → Z) → ℝ := fun z => if z ∈ bad then 0 else P z
  refine ⟨q, ?_, ?_, ?_⟩
  · intro z
    by_cases hz : z ∈ bad
    · simp [q, hz, hP.1 z]
    · simp [q, hz, hP.1 z]
  · have hbad_mass : ∑ z ∈ bad, P z ≤
        Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (Real.logb 2 (cardZ / lam)) ^ 2)) :=
      le_trans (Finset.sum_le_sum_of_subset_of_nonneg hbad_sub (fun z _ _ => hP.1 z))
        (le_trans hazuma hexp_le)
    have hsum_split : (∑ z : Fin n → Z, q z) + ∑ z ∈ bad, P z = 1 := by
      rw [← hP.2]
      have hbad_eq : ∑ z ∈ bad, P z = ∑ z : Fin n → Z, (if z ∈ bad then P z else 0) := by
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.univ_inter]
      have hadd : ∀ z : Fin n → Z, q z + (if z ∈ bad then P z else 0) = P z := by
        intro z; by_cases hz : z ∈ bad <;> simp [q, hz]
      calc (∑ z : Fin n → Z, q z) + ∑ z ∈ bad, P z
          = (∑ z : Fin n → Z, q z) + ∑ z : Fin n → Z, (if z ∈ bad then P z else 0) := by
              rw [hbad_eq]
        _ = ∑ z : Fin n → Z, (q z + if z ∈ bad then P z else 0) :=
              (Finset.sum_add_distrib).symm
        _ = ∑ z : Fin n → Z, P z := Finset.sum_congr rfl fun z _ => hadd z
    linarith
  · intro z
    by_cases hz : z ∈ bad
    · simp only [q, hz, ↓reduceIte]
      exact Real.rpow_nonneg (by norm_num) _
    · simp only [q, hz, ↓reduceIte]
      have hnot : ¬((2 : ℝ) ^ (-((h - 2 * lam) * (n : ℝ))) ≤ P z) := by
        intro hle
        exact hz (Finset.mem_filter.mpr ⟨Finset.mem_univ z, hle⟩)
      exact (lt_of_not_ge hnot).le

end Theorem3_1

section RandomBasisEUR

/-- Joint probability distribution `P(x, θ) = |B|^(-n) * P(x | θ)` of measurement outcomes
`x : Fin n → X` and uniformly random independent basis choices `θ : Fin n → B`. -/
def randomBasisJoint {X B : Type*} [Fintype B] {n : ℕ}
    (condP : (Fin n → B) → (Fin n → X) → ℝ) (x : Fin n → X) (θ : Fin n → B) : ℝ :=
  condP θ x / ((Fintype.card B : ℝ) ^ n)

/-- Equivalence between pairs of sequences `(Fin n → X) × (Fin n → B)` and sequences of pairs
`Fin n → X × B`. -/
def seqProdEquiv {X B : Type*} {n : ℕ} : ((Fin n → X) × (Fin n → B)) ≃ (Fin n → X × B) where
  toFun p i := (p.1 i, p.2 i)
  invFun z := (fun i => (z i).1, fun i => (z i).2)
  left_inv p := by ext i <;> rfl
  right_inv z := by ext i <;> rfl

/-- High-order entropic uncertainty relation for `n`-register random-basis measurements
(Theorem 3.3 of arXiv:quant-ph/0612014v2):
given a finite basis set `B` (`|B| ≥ 1`) and outcome alphabet `X` (`|X| = d ≥ 2`, so `|B| d ≥ 2`),
if the `n`-register conditional outcome distribution `condP θ x` satisfies the uniform-basis
sequential average Shannon-entropy bound `H(X_i | Θ_i, Z_{<i} = u) ≥ h` (which holds with the
single-register average entropic uncertainty bound `h` of Definition 3.2 for every `n`-qudit
quantum state `ρ ∈ P(H_d^{⊗ n})`), then for every `0 < λ < 1 / 2`,
`H_∞^ε(X | Θ) ≥ (h - 2 λ) n` with
`ε = exp(-λ² n / (32 (log₂(|B| · d / λ))²))`. -/
theorem theorem3_3_random_basis_eur {X B : Type*} [Fintype X] [Fintype B] {n : ℕ}
    (hB : 1 ≤ Fintype.card B) (hX : 2 ≤ Fintype.card X)
    {condP : (Fin n → B) → (Fin n → X) → ℝ}
    (hcondP_nn : ∀ θ x, 0 ≤ condP θ x)
    (hcondP_sum : ∀ θ, ∑ x, condP θ x = 1)
    {h lam : ℝ} (hh : 0 ≤ h) (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hseq : ∀ (i : Fin n) (u : Fin i.1 → X × B),
      0 < prefixProb (fun z : Fin n → X × B =>
        randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i.isLt.le u →
      h + Real.logb 2 (Fintype.card B : ℝ) ≤
        shannonEntropyBit (stepCondProb
          (fun z : Fin n → X × B =>
            randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i u)) :
    HasCondSmoothMinEntropyGE (randomBasisJoint condP)
      (Real.exp (-(lam ^ 2 * (n : ℝ)) /
        (32 * (Real.logb 2 ((Fintype.card B : ℝ) * (Fintype.card X : ℝ) / lam)) ^ 2)))
      ((h - 2 * lam) * (n : ℝ)) := by
  classical
  let Pz : (Fin n → X × B) → ℝ := fun z =>
    randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)
  have hB_pos : (0 : ℝ) < (Fintype.card B : ℝ) := by exact_mod_cast (Nat.lt_of_lt_of_le Nat.zero_lt_one hB)
  have hBn_pos : (0 : ℝ) < (Fintype.card B : ℝ) ^ n := pow_pos hB_pos n
  have hPz_prob : IsProb Pz := by
    constructor
    · intro z
      exact div_nonneg (hcondP_nn _ _) hBn_pos.le
    · have heq : ∑ z : Fin n → X × B, Pz z =
          ∑ p : (Fin n → X) × (Fin n → B), randomBasisJoint condP p.1 p.2 := by
        refine (Fintype.sum_equiv seqProdEquiv.symm _ _ fun z => rfl)
      rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
      unfold randomBasisJoint
      have hinner : ∀ θ : Fin n → B,
          ∑ x : Fin n → X, condP θ x / ((Fintype.card B : ℝ) ^ n) =
            1 / ((Fintype.card B : ℝ) ^ n) := by
        intro θ
        rw [← Finset.sum_div, hcondP_sum θ]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        nsmul_eq_mul]
      push_cast
      exact mul_one_div_cancel hBn_pos.ne'
  have hcard_ge2 : 2 ≤ Fintype.card (X × B) := by
    rw [Fintype.card_prod]
    exact le_trans hX (Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le Nat.zero_lt_one hB))
  have hhB : 0 ≤ h + Real.logb 2 (Fintype.card B : ℝ) := by
    have hlogB : 0 ≤ Real.logb 2 (Fintype.card B : ℝ) :=
      Real.logb_nonneg one_lt_two (by exact_mod_cast hB)
    linarith
  have hthm := theorem3_1_sequential_smooth_min_entropy hcard_ge2 hPz_prob hhB hlam0 hlam1 hseq
  obtain ⟨qz, hqz_bounds, hqz_sum, hqz_max⟩ := hthm
  have hcard_eq : (Fintype.card (X × B) : ℝ) = (Fintype.card B : ℝ) * (Fintype.card X : ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul, mul_comm]
  rw [hcard_eq] at hqz_sum
  let q : (Fin n → X) → (Fin n → B) → ℝ := fun x θ => qz (seqProdEquiv (x, θ))
  refine ⟨q, ?_, ?_, ?_⟩
  · intro x θ
    exact hqz_bounds (seqProdEquiv (x, θ))
  · have hsum_eq : ∑ x : Fin n → X, ∑ θ : Fin n → B, q x θ = ∑ z : Fin n → X × B, qz z := by
      rw [← Fintype.sum_prod_type (f := fun p : (Fin n → X) × (Fin n → B) => q p.1 p.2)]
      exact Fintype.sum_equiv seqProdEquiv _ _ fun p => rfl
    rw [hsum_eq]
    exact hqz_sum
  · intro x θ
    have hmarg : marginalRight (randomBasisJoint condP) θ = 1 / ((Fintype.card B : ℝ) ^ n) := by
      unfold marginalRight randomBasisJoint
      rw [← Finset.sum_div, hcondP_sum θ]
    rw [hmarg]
    have hpow_eq :
        (2 : ℝ) ^ (-((h + Real.logb 2 (Fintype.card B : ℝ) - 2 * lam) * (n : ℝ))) =
          (1 / ((Fintype.card B : ℝ) ^ n)) * (2 : ℝ) ^ (-((h - 2 * lam) * (n : ℝ))) := by
      have hexp :
          -((h + Real.logb 2 (Fintype.card B : ℝ) - 2 * lam) * (n : ℝ)) =
            -((n : ℝ) * Real.logb 2 (Fintype.card B : ℝ)) + (-((h - 2 * lam) * (n : ℝ))) := by
        ring
      rw [hexp, Real.rpow_add two_pos, Real.rpow_neg two_pos.le,
        mul_comm (n : ℝ), Real.rpow_mul two_pos.le,
        Real.rpow_logb two_pos (by norm_num) hB_pos, Real.rpow_natCast, one_div]
    calc q x θ ≤ (2 : ℝ) ^ (-((h + Real.logb 2 (Fintype.card B : ℝ) - 2 * lam) * (n : ℝ))) :=
          hqz_max (seqProdEquiv (x, θ))
      _ = (1 / ((Fintype.card B : ℝ) ^ n)) * (2 : ℝ) ^ (-((h - 2 * lam) * (n : ℝ))) := hpow_eq

/-- BB84 high-order entropic uncertainty relation (Corollary 3.4 of arXiv:quant-ph/0612014v2):
specialization of `theorem3_3_random_basis_eur` to `n` qubits (`d = 2`) measured independently in
the two BB84 bases (`|B| = 2`) with Maassen–Uffink average bound `h = 1/2`, giving
`H_∞^ε(X | Θ) ≥ (1/2 - 2 λ) n` with `ε = exp(-λ² n / (32 (2 - log₂ λ)²))`. -/
theorem corollary3_4_bb84_eur {n : ℕ}
    {condP : (Fin n → Fin 2) → (Fin n → Fin 2) → ℝ}
    (hcondP_nn : ∀ θ x, 0 ≤ condP θ x)
    (hcondP_sum : ∀ θ, ∑ x, condP θ x = 1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hseq : ∀ (i : Fin n) (u : Fin i.1 → Fin 2 × Fin 2),
      0 < prefixProb (fun z : Fin n → Fin 2 × Fin 2 =>
        randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i.isLt.le u →
      (1 / 2 : ℝ) + 1 ≤
        shannonEntropyBit (stepCondProb
          (fun z : Fin n → Fin 2 × Fin 2 =>
            randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i u)) :
    HasCondSmoothMinEntropyGE (randomBasisJoint condP)
      (Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (2 - Real.logb 2 lam) ^ 2)))
      (((1 / 2 : ℝ) - 2 * lam) * (n : ℝ)) := by
  have hlog2_2 : Real.logb 2 (Fintype.card (Fin 2) : ℝ) = 1 := by simp
  have hseq' : ∀ (i : Fin n) (u : Fin i.1 → Fin 2 × Fin 2),
      0 < prefixProb (fun z : Fin n → Fin 2 × Fin 2 =>
        randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i.isLt.le u →
      (1 / 2 : ℝ) + Real.logb 2 (Fintype.card (Fin 2) : ℝ) ≤
        shannonEntropyBit (stepCondProb
          (fun z : Fin n → Fin 2 × Fin 2 =>
            randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i u) := by
    simpa [hlog2_2] using hseq
  have hres := theorem3_3_random_basis_eur (X := Fin 2) (B := Fin 2)
    (by simp) (by simp) hcondP_nn hcondP_sum (h := 1 / 2) (by norm_num) hlam0 hlam1 hseq'
  have hlog4 : Real.logb 2 ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ) / lam) =
      2 - Real.logb 2 lam := by
    have h4 : ((Fintype.card (Fin 2) : ℝ) * (Fintype.card (Fin 2) : ℝ)) = (2 : ℝ) ^ (2 : ℕ) := by
      norm_num
    rw [h4, Real.logb_div (by positivity) hlam0.ne', Real.logb_pow,
      Real.logb_self_eq_one one_lt_two, mul_one]
    norm_num
  rwa [hlog4] at hres

/-- Six-state high-order entropic uncertainty relation (Sec. 3 remark after Corollary 3.4 of
arXiv:quant-ph/0612014v2): specialization to `|B| = 3`, `d = 2`, and Sánchez-Ruiz bound `h = 2/3`. -/
theorem six_state_eur {n : ℕ}
    {condP : (Fin n → Fin 3) → (Fin n → Fin 2) → ℝ}
    (hcondP_nn : ∀ θ x, 0 ≤ condP θ x)
    (hcondP_sum : ∀ θ, ∑ x, condP θ x = 1)
    {lam : ℝ} (hlam0 : 0 < lam) (hlam1 : lam < 1 / 2)
    (hseq : ∀ (i : Fin n) (u : Fin i.1 → Fin 2 × Fin 3),
      0 < prefixProb (fun z : Fin n → Fin 2 × Fin 3 =>
        randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i.isLt.le u →
      (2 / 3 : ℝ) + Real.logb 2 3 ≤
        shannonEntropyBit (stepCondProb
          (fun z : Fin n → Fin 2 × Fin 3 =>
            randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i u)) :
    HasCondSmoothMinEntropyGE (randomBasisJoint condP)
      (Real.exp (-(lam ^ 2 * (n : ℝ)) / (32 * (Real.logb 2 (6 / lam)) ^ 2)))
      (((2 / 3 : ℝ) - 2 * lam) * (n : ℝ)) := by
  have hseq' : ∀ (i : Fin n) (u : Fin i.1 → Fin 2 × Fin 3),
      0 < prefixProb (fun z : Fin n → Fin 2 × Fin 3 =>
        randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i.isLt.le u →
      (2 / 3 : ℝ) + Real.logb 2 (Fintype.card (Fin 3) : ℝ) ≤
        shannonEntropyBit (stepCondProb
          (fun z : Fin n → Fin 2 × Fin 3 =>
            randomBasisJoint condP (fun j => (z j).1) (fun j => (z j).2)) i u) := by
    simpa using hseq
  have hres := theorem3_3_random_basis_eur (X := Fin 2) (B := Fin 3)
    (by simp) (by simp) hcondP_nn hcondP_sum (h := 2 / 3) (by norm_num) hlam0 hlam1 hseq'
  have h6 : (Fintype.card (Fin 3) : ℝ) * (Fintype.card (Fin 2) : ℝ) = 6 := by norm_num
  rwa [h6] at hres

end RandomBasisEUR

section MinEntropySplitting

/-- Marginal over `X₀` of a joint distribution `p : X₀ × X₁ → ℝ`. -/
def margSecond {X₀ X₁ : Type*} [Fintype X₀] (p : X₀ × X₁ → ℝ) (x₁ : X₁) : ℝ :=
  ∑ x₀ : X₀, p (x₀, x₁)

/-- Marginal over `X₁` of a joint distribution `p : X₀ × X₁ → ℝ`. -/
def margFirst {X₀ X₁ : Type*} [Fintype X₁] (p : X₀ × X₁ → ℝ) (x₀ : X₀) : ℝ :=
  ∑ x₁ : X₁, p (x₀, x₁)

/-- Min-Entropy-Splitting Lemma (Lemma 4.2 and Appendix A.3 of arXiv:quant-ph/0612014v2):
given a joint distribution `p` on `X₀ × X₁` with `H_∞^ε(X₀ X₁) ≥ α`, there exists a joint
extension `pExt : X₀ × X₁ × Fin 2 → ℝ` (with binary choice bit `C ∈ Fin 2`) whose marginal
on `X₀ × X₁` equals `p` and whose selected-variable marginal `(X_{1 - C}, C)` on
`(X₀ ⊕ X₁) × Fin 2` satisfies `H_∞^ε(X_{1 - C}, C) ≥ α / 2`. -/
theorem lemma4_2_min_entropy_splitting {X₀ X₁ : Type*} [Fintype X₀] [Fintype X₁]
    {p : X₀ × X₁ → ℝ} (hp : IsProb p) {ε α : ℝ}
    (hH : HasSmoothMinEntropyGE p ε α) :
    ∃ (pExt : X₀ × X₁ → Fin 2 → ℝ),
      (∀ x c, 0 ≤ pExt x c) ∧
      (∀ x, pExt x 0 + pExt x 1 = p x) ∧
      HasSmoothMinEntropyGE
        (fun yc : (X₀ ⊕ X₁) × Fin 2 =>
          match yc with
          | (Sum.inr x₁, 0) => ∑ x₀ : X₀, pExt (x₀, x₁) 0
          | (Sum.inl x₀, 1) => ∑ x₁ : X₁, pExt (x₀, x₁) 1
          | _ => 0)
        ε (α / 2) := by
  classical
  obtain ⟨q, hq_bounds, hq_sum, hq_max⟩ := hH
  -- Define C = 1 iff margSecond q x₁ ≥ 2^(-α/2), else C = 0 (Appendix A.3).
  let high : X₁ → Prop := fun x₁ => (2 : ℝ) ^ (-(α / 2)) ≤ margSecond q x₁
  let pExt : X₀ × X₁ → Fin 2 → ℝ := fun x c =>
    if c = 1 then (if high x.2 then p x else 0) else (if high x.2 then 0 else p x)
  let qExt : X₀ × X₁ → Fin 2 → ℝ := fun x c =>
    if c = 1 then (if high x.2 then q x else 0) else (if high x.2 then 0 else q x)
  let qSel : (X₀ ⊕ X₁) × Fin 2 → ℝ := fun yc =>
    match yc with
    | (Sum.inr x₁, 0) => ∑ x₀ : X₀, qExt (x₀, x₁) 0
    | (Sum.inl x₀, 1) => ∑ x₁ : X₁, qExt (x₀, x₁) 1
    | _ => 0
  refine ⟨pExt, ?_, ?_, ⟨qSel, ?_, ?_, ?_⟩⟩
  · intro x c
    fin_cases c <;> simp only [pExt] <;> split_ifs <;> simp [hp.1 x]
  · intro x
    by_cases hh : high x.2 <;> simp [pExt, hh]
  · rintro ⟨y, c⟩
    cases y with
    | inl x₀ =>
      fin_cases c
      · simp [qSel]
      · simp only [qSel]
        constructor
        · exact Finset.sum_nonneg fun x₁ _ => by
            by_cases hh : high x₁ <;> simp [qExt, hh, (hq_bounds (x₀, x₁)).1]
        · exact Finset.sum_le_sum fun x₁ _ => by
            by_cases hh : high x₁ <;> simp [qExt, pExt, hh, (hq_bounds (x₀, x₁)).2]
    | inr x₁ =>
      fin_cases c
      · simp only [qSel]
        constructor
        · exact Finset.sum_nonneg fun x₀ _ => by
            by_cases hh : high x₁ <;> simp [qExt, hh, (hq_bounds (x₀, x₁)).1]
        · exact Finset.sum_le_sum fun x₀ _ => by
            by_cases hh : high x₁ <;> simp [qExt, pExt, hh, (hq_bounds (x₀, x₁)).2]
      · simp [qSel]
  · -- Total weight of qSel equals ∑ q ≥ 1 - ε.
    have hsum_eq : ∑ yc : (X₀ ⊕ X₁) × Fin 2, qSel yc = ∑ x : X₀ × X₁, q x := by
      rw [Fintype.sum_prod_type, Fintype.sum_sum_type]
      have hleft : ∑ x₀ : X₀, ∑ c : Fin 2, qSel (Sum.inl x₀, c) =
          ∑ x₀ : X₀, ∑ x₁ : X₁, if high x₁ then q (x₀, x₁) else 0 := by
        refine Finset.sum_congr rfl fun x₀ _ => ?_
        simp [Fin.sum_univ_two, qSel, qExt]
      have hright : ∑ x₁ : X₁, ∑ c : Fin 2, qSel (Sum.inr x₁, c) =
          ∑ x₁ : X₁, ∑ x₀ : X₀, if high x₁ then 0 else q (x₀, x₁) := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        by_cases hh : high x₁ <;> simp [Fin.sum_univ_two, qSel, qExt, hh]
      rw [hleft, hright, Finset.sum_comm (f := fun x₁ x₀ => if high x₁ then 0 else q (x₀, x₁)),
        ← Finset.sum_add_distrib, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun x₀ _ => ?_
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun x₁ _ => ?_
      by_cases hh : high x₁ <;> simp [hh]
    rw [hsum_eq]
    exact hq_sum
  · -- Pointwise bound qSel(y, c) ≤ 2^(-α/2).
    rintro ⟨y, c⟩
    cases y with
    | inl x₀ =>
      fin_cases c
      · simp only [qSel]; exact Real.rpow_nonneg (by norm_num) _
      · simp only [qSel, qExt]
        -- For each high x₁, q(x₀, x₁) ≤ 2^(-α) = 2^(-α/2) * 2^(-α/2) ≤ 2^(-α/2) * margSecond q x₁.
        have hterm : ∀ x₁ : X₁,
            (if high x₁ then q (x₀, x₁) else 0) ≤ (2 : ℝ) ^ (-(α / 2)) * margSecond q x₁ := by
          intro x₁
          split_ifs with hh
          · have hsq : (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (-(α / 2)) * (2 : ℝ) ^ (-(α / 2)) := by
              rw [← Real.rpow_add two_pos]; congr 1; ring
            calc q (x₀, x₁) ≤ (2 : ℝ) ^ (-α) := hq_max (x₀, x₁)
              _ = (2 : ℝ) ^ (-(α / 2)) * (2 : ℝ) ^ (-(α / 2)) := hsq
              _ ≤ (2 : ℝ) ^ (-(α / 2)) * margSecond q x₁ :=
                  mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num) _)
          · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
              (Finset.sum_nonneg fun a _ => (hq_bounds (a, x₁)).1)
        have hsum_q_le1 : ∑ x₁ : X₁, margSecond q x₁ ≤ 1 := by
          unfold margSecond
          rw [Finset.sum_comm, ← Fintype.sum_prod_type]
          calc ∑ x : X₀ × X₁, q x ≤ ∑ x : X₀ × X₁, p x :=
                Finset.sum_le_sum fun x _ => (hq_bounds x).2
            _ = 1 := hp.2
        have h1eq : (∑ x₁ : X₁, if ((1 : Fin 2) = 1) then (if high x₁ then q (x₀, x₁) else 0)
              else (if high x₁ then 0 else q (x₀, x₁))) =
            ∑ x₁ : X₁, (if high x₁ then q (x₀, x₁) else 0) := by simp
        calc (∑ x₁ : X₁, if (1 : Fin 2) = 1 then (if high x₁ then q (x₀, x₁) else 0)
                else (if high x₁ then 0 else q (x₀, x₁)))
            = ∑ x₁ : X₁, (if high x₁ then q (x₀, x₁) else 0) := h1eq
          _ ≤ ∑ x₁ : X₁, (2 : ℝ) ^ (-(α / 2)) * margSecond q x₁ :=
              Finset.sum_le_sum fun x₁ _ => hterm x₁
          _ = (2 : ℝ) ^ (-(α / 2)) * ∑ x₁ : X₁, margSecond q x₁ := (Finset.mul_sum ..).symm
          _ ≤ (2 : ℝ) ^ (-(α / 2)) * 1 :=
              mul_le_mul_of_nonneg_left hsum_q_le1 (Real.rpow_nonneg (by norm_num) _)
          _ = (2 : ℝ) ^ (-(α / 2)) := mul_one _
    | inr x₁ =>
      fin_cases c
      · change (∑ x₀ : X₀, qExt (x₀, x₁) 0) ≤ (2 : ℝ) ^ (-(α / 2))
        by_cases hh : high x₁
        · simp [qExt, hh, Real.rpow_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
        · have heq : (∑ x₀ : X₀, qExt (x₀, x₁) 0) = margSecond q x₁ := by
            simp [qExt, margSecond, hh]
          rw [heq]
          exact (lt_of_not_ge hh).le
      · simp only [qSel]; exact Real.rpow_nonneg (by norm_num) _

/-- Conditional Min-Entropy-Splitting Corollary (Corollary 4.3 of arXiv:quant-ph/0612014v2):
given a joint distribution `p : (X₀ × X₁) → Z → ℝ` with `H_∞^ε(X₀ X₁ | Z) ≥ α`, for every
`ε' > 0` there exists a binary extension `C ∈ Fin 2` (defined conditionally on `(X₀, X₁, Z)`)
such that `H_∞^(ε + ε')(X_{1 - C} | Z, C) ≥ α / 2 - 1 - log₂(1 / ε')`. -/
theorem corollary4_3_cond_min_entropy_splitting {X₀ X₁ Z : Type*}
    [Fintype X₀] [Fintype X₁] [Fintype Z]
    {p : (X₀ × X₁) → Z → ℝ}
    (hp_nn : ∀ x z, 0 ≤ p x z)
    (hp_sum : ∑ x, ∑ z, p x z = 1)
    {ε ε' α : ℝ} (hε' : 0 < ε')
    (hH : HasCondSmoothMinEntropyGE p ε α) :
    ∃ (pExt : (X₀ × X₁) → Z → Fin 2 → ℝ),
      (∀ x z c, 0 ≤ pExt x z c) ∧
      (∀ x z, pExt x z 0 + pExt x z 1 = p x z) ∧
      HasCondSmoothMinEntropyGE
        (fun (y : X₀ ⊕ X₁) (zc : Z × Fin 2) =>
          match y, zc.2 with
          | Sum.inr x₁, 0 => ∑ x₀ : X₀, pExt (x₀, x₁) zc.1 0
          | Sum.inl x₀, 1 => ∑ x₁ : X₁, pExt (x₀, x₁) zc.1 1
          | _, _ => 0)
        (ε + ε') (α / 2 - 1 - Real.logb 2 (1 / ε')) := by
  classical
  obtain ⟨q, hq_bounds, hq_sum, hq_max⟩ := hH
  -- For each z, split on q(·, z) using threshold P_Z(z) * 2^(-α/2).
  let high : Z → X₁ → Prop := fun z x₁ =>
    marginalRight p z * (2 : ℝ) ^ (-(α / 2)) ≤ ∑ x₀ : X₀, q (x₀, x₁) z
  let pExt : (X₀ × X₁) → Z → Fin 2 → ℝ := fun x z c =>
    if c = 1 then (if high z x.2 then p x z else 0) else (if high z x.2 then 0 else p x z)
  let qExt : (X₀ × X₁) → Z → Fin 2 → ℝ := fun x z c =>
    if c = 1 then (if high z x.2 then q x z else 0) else (if high z x.2 then 0 else q x z)
  let pSel : (X₀ ⊕ X₁) → Z × Fin 2 → ℝ := fun y zc =>
    match y, zc.2 with
    | Sum.inr x₁, 0 => ∑ x₀ : X₀, pExt (x₀, x₁) zc.1 0
    | Sum.inl x₀, 1 => ∑ x₁ : X₁, pExt (x₀, x₁) zc.1 1
    | _, _ => 0
  let qSel0 : (X₀ ⊕ X₁) → Z × Fin 2 → ℝ := fun y zc =>
    match y, zc.2 with
    | Sum.inr x₁, 0 => ∑ x₀ : X₀, qExt (x₀, x₁) zc.1 0
    | Sum.inl x₀, 1 => ∑ x₁ : X₁, qExt (x₀, x₁) zc.1 1
    | _, _ => 0
  -- Drop pairs (z, c) whose marginal P_{ZC}(z, c) < (ε' / 2) * P_Z(z).
  let goodZC : Z × Fin 2 → Prop := fun zc =>
    (ε' / 2) * marginalRight p zc.1 ≤ marginalRight pSel zc
  let qSel : (X₀ ⊕ X₁) → Z × Fin 2 → ℝ := fun y zc => if goodZC zc then qSel0 y zc else 0
  have hqSel0_le_pSel : ∀ y zc, 0 ≤ qSel0 y zc ∧ qSel0 y zc ≤ pSel y zc := by
    intro y ⟨z, c⟩
    cases y with
    | inl x₀ =>
      fin_cases c
      · simp [qSel0, pSel]
      · simp only [qSel0, pSel]
        exact ⟨Finset.sum_nonneg fun x₁ _ => by
            by_cases hh : high z x₁ <;> simp [qExt, hh, (hq_bounds (x₀, x₁) z).1],
          Finset.sum_le_sum fun x₁ _ => by
            by_cases hh : high z x₁ <;> simp [qExt, pExt, hh, (hq_bounds (x₀, x₁) z).2]⟩
    | inr x₁ =>
      fin_cases c
      · simp only [qSel0, pSel]
        exact ⟨Finset.sum_nonneg fun x₀ _ => by
            by_cases hh : high z x₁ <;> simp [qExt, hh, (hq_bounds (x₀, x₁) z).1],
          Finset.sum_le_sum fun x₀ _ => by
            by_cases hh : high z x₁ <;> simp [qExt, pExt, hh, (hq_bounds (x₀, x₁) z).2]⟩
      · simp [qSel0, pSel]
  refine ⟨pExt, ?_, ?_, ⟨qSel, ?_, ?_, ?_⟩⟩
  · intro x z c
    fin_cases c <;> simp only [pExt] <;> split_ifs <;> simp [hp_nn x z]
  · intro x z
    by_cases hh : high z x.2 <;> simp [pExt, hh]
  · intro y zc
    by_cases hg : goodZC zc
    · simp only [qSel, hg, ↓reduceIte]; exact hqSel0_le_pSel y zc
    · simp only [qSel, hg, ↓reduceIte]
      exact ⟨le_rfl, le_trans (hqSel0_le_pSel y zc).1 (hqSel0_le_pSel y zc).2⟩
  · -- Total weight of qSel is at least (∑ q) - ε' ≥ 1 - (ε + ε').
    have hqSel0_sum : ∑ y : X₀ ⊕ X₁, ∑ zc : Z × Fin 2, qSel0 y zc =
        ∑ x : X₀ × X₁, ∑ z : Z, q x z := by
      rw [Finset.sum_comm]
      calc ∑ zc : Z × Fin 2, ∑ y : X₀ ⊕ X₁, qSel0 y zc
          = ∑ z : Z, ∑ c : Fin 2, ∑ y : X₀ ⊕ X₁, qSel0 y (z, c) := Fintype.sum_prod_type _
        _ = ∑ z : Z, ∑ x : X₀ × X₁, q x z := by
            refine Finset.sum_congr rfl fun z _ => ?_
            rw [Fin.sum_univ_two, Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
            have h0 : ∑ x₀ : X₀, qSel0 (Sum.inl x₀) (z, 0) = 0 := by simp [qSel0]
            have h1 : ∑ x₁ : X₁, qSel0 (Sum.inr x₁) (z, 1) = 0 := by simp [qSel0]
            rw [h0, h1, zero_add, add_zero]
            simp only [qSel0, qExt, zero_ne_one, ↓reduceIte]
            rw [Finset.sum_comm (f := fun x₁ x₀ => if high z x₁ then 0 else q (x₀, x₁) z),
              ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x₀ _ => ?_
            rw [← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun x₁ _ => ?_
            by_cases hh : high z x₁ <;> simp [hh]
        _ = ∑ x : X₀ × X₁, ∑ z : Z, q x z := Finset.sum_comm
    have hsum_marg : ∑ z : Z, marginalRight p z = 1 := by
      unfold marginalRight
      rw [Finset.sum_comm]
      exact hp_sum
    have hbad_le :
        ∑ zc : Z × Fin 2, (if ¬goodZC zc then ∑ y : X₀ ⊕ X₁, qSel0 y zc else 0) ≤ ε' := by
      have hterm : ∀ zc : Z × Fin 2,
          (if ¬goodZC zc then ∑ y : X₀ ⊕ X₁, qSel0 y zc else 0) ≤
            (ε' / 2) * marginalRight p zc.1 := by
        intro zc
        by_cases hg : goodZC zc
        · simp only [hg, not_true_eq_false, ↓reduceIte]
          exact mul_nonneg (by linarith) (Finset.sum_nonneg fun a _ => hp_nn a zc.1)
        · simp only [hg, not_false_eq_true, ↓reduceIte]
          have hsum_le : ∑ y : X₀ ⊕ X₁, qSel0 y zc ≤ marginalRight pSel zc :=
            Finset.sum_le_sum fun y _ => (hqSel0_le_pSel y zc).2
          have hlt : marginalRight pSel zc < (ε' / 2) * marginalRight p zc.1 :=
            lt_of_not_ge hg
          linarith
      calc
        ∑ zc : Z × Fin 2, (if ¬goodZC zc then ∑ y : X₀ ⊕ X₁, qSel0 y zc else 0)
            ≤ ∑ zc : Z × Fin 2, (ε' / 2) * marginalRight p zc.1 :=
              Finset.sum_le_sum fun zc _ => hterm zc
        _ = ∑ z : Z, ∑ _c : Fin 2, (ε' / 2) * marginalRight p z := Fintype.sum_prod_type _
        _ = ∑ z : Z, ε' * marginalRight p z := by
              refine Finset.sum_congr rfl fun z _ => ?_
              simp; ring
        _ = ε' * ∑ z : Z, marginalRight p z := (Finset.mul_sum ..).symm
        _ = ε' := by rw [hsum_marg, mul_one]
    have hsplit :
        ∑ y : X₀ ⊕ X₁, ∑ zc : Z × Fin 2, qSel0 y zc =
          (∑ y : X₀ ⊕ X₁, ∑ zc : Z × Fin 2, qSel y zc) +
            ∑ zc : Z × Fin 2, (if ¬goodZC zc then ∑ y : X₀ ⊕ X₁, qSel0 y zc else 0) := by
      rw [Finset.sum_comm (f := fun y zc => qSel0 y zc),
        Finset.sum_comm (f := fun y zc => qSel y zc), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun zc _ => ?_
      by_cases hg : goodZC zc <;> simp [qSel, hg]
    linarith
  · intro y ⟨z, c⟩
    by_cases hg : goodZC (z, c)
    · simp only [qSel, hg, ↓reduceIte]
      have hqSel0_le : qSel0 y (z, c) ≤ marginalRight p z * (2 : ℝ) ^ (-(α / 2)) := by
        cases y with
        | inl x₀ =>
          fin_cases c
          · simp only [qSel0]
            exact mul_nonneg (Finset.sum_nonneg fun a _ => hp_nn a z)
              (Real.rpow_nonneg (by norm_num) _)
          · simp only [qSel0, qExt, ↓reduceIte]
            by_cases hm0 : marginalRight p z = 0
            · have hq0 : ∀ x₁ : X₁, q (x₀, x₁) z = 0 := fun x₁ => by
                have hle := hq_max (x₀, x₁) z
                rw [hm0, zero_mul] at hle
                exact le_antisymm hle (hq_bounds (x₀, x₁) z).1
              simp [hm0, hq0]
            · have hm_pos : 0 < marginalRight p z :=
                lt_of_le_of_ne (Finset.sum_nonneg fun a _ => hp_nn a z) (Ne.symm hm0)
              have hterm : ∀ x₁ : X₁,
                  (if high z x₁ then q (x₀, x₁) z else 0) ≤
                    (2 : ℝ) ^ (-(α / 2)) * ∑ a : X₀, q (a, x₁) z := by
                intro x₁
                split_ifs with hh
                · have hsq : (2 : ℝ) ^ (-α) = (2 : ℝ) ^ (-(α / 2)) * (2 : ℝ) ^ (-(α / 2)) := by
                    rw [← Real.rpow_add two_pos]; congr 1; ring
                  calc q (x₀, x₁) z ≤ marginalRight p z * (2 : ℝ) ^ (-α) := hq_max (x₀, x₁) z
                    _ = (2 : ℝ) ^ (-(α / 2)) * (marginalRight p z * (2 : ℝ) ^ (-(α / 2))) := by
                        rw [hsq]; ring
                    _ ≤ (2 : ℝ) ^ (-(α / 2)) * ∑ a : X₀, q (a, x₁) z :=
                        mul_le_mul_of_nonneg_left hh (Real.rpow_nonneg (by norm_num) _)
                · exact mul_nonneg (Real.rpow_nonneg (by norm_num) _)
                    (Finset.sum_nonneg fun a _ => (hq_bounds (a, x₁) z).1)
              have hsum_q_le : ∑ x₁ : X₁, ∑ a : X₀, q (a, x₁) z ≤ marginalRight p z := by
                rw [Finset.sum_comm, ← Fintype.sum_prod_type (f := fun a : X₀ × X₁ => q a z)]
                exact Finset.sum_le_sum fun a _ => (hq_bounds a z).2
              calc ∑ x₁ : X₁, (if high z x₁ then q (x₀, x₁) z else 0)
                  ≤ ∑ x₁ : X₁, (2 : ℝ) ^ (-(α / 2)) * ∑ a : X₀, q (a, x₁) z :=
                    Finset.sum_le_sum fun x₁ _ => hterm x₁
                _ = (2 : ℝ) ^ (-(α / 2)) * ∑ x₁ : X₁, ∑ a : X₀, q (a, x₁) z :=
                    (Finset.mul_sum ..).symm
                _ ≤ (2 : ℝ) ^ (-(α / 2)) * marginalRight p z :=
                    mul_le_mul_of_nonneg_left hsum_q_le (Real.rpow_nonneg (by norm_num) _)
                _ = marginalRight p z * (2 : ℝ) ^ (-(α / 2)) := mul_comm _ _
        | inr x₁ =>
          fin_cases c
          · change (∑ x₀ : X₀, qExt (x₀, x₁) z 0) ≤ marginalRight p z * (2 : ℝ) ^ (-(α / 2))
            by_cases hh : high z x₁
            · have hz0 : (∑ x₀ : X₀, qExt (x₀, x₁) z 0) = 0 := by simp [qExt, hh]
              rw [hz0]
              exact mul_nonneg (Finset.sum_nonneg fun a _ => hp_nn a z)
                (Real.rpow_nonneg (by norm_num) _)
            · have hsum : (∑ x₀ : X₀, qExt (x₀, x₁) z 0) = ∑ x₀ : X₀, q (x₀, x₁) z := by
                simp [qExt, hh]
              rw [hsum]
              exact (lt_of_not_ge hh).le
          · simp only [qSel0]
            exact mul_nonneg (Finset.sum_nonneg fun a _ => hp_nn a z)
              (Real.rpow_nonneg (by norm_num) _)
      have hpow : (2 : ℝ) ^ (-(α / 2 - 1 - Real.logb 2 (1 / ε'))) =
          (2 / ε') * (2 : ℝ) ^ (-(α / 2)) := by
        have h1 : -(α / 2 - 1 - Real.logb 2 (1 / ε')) =
            1 + Real.logb 2 (1 / ε') + (-(α / 2)) := by ring
        rw [h1, Real.rpow_add two_pos, Real.rpow_add two_pos, Real.rpow_one,
          Real.rpow_logb two_pos (by norm_num) (one_div_pos.mpr hε')]
        ring
      rw [hpow]
      have hmz : marginalRight p z ≤ (2 / ε') * marginalRight pSel (z, c) := by
        have hmul := mul_le_mul_of_nonneg_left hg (div_nonneg (by norm_num : (0 : ℝ) ≤ 2) hε'.le)
        have hcancel : (2 / ε') * ((ε' / 2) * marginalRight p z) = marginalRight p z := by
          field_simp [hε'.ne']
        linarith
      calc qSel0 y (z, c) ≤ marginalRight p z * (2 : ℝ) ^ (-(α / 2)) := hqSel0_le
        _ ≤ ((2 / ε') * marginalRight pSel (z, c)) * (2 : ℝ) ^ (-(α / 2)) :=
            mul_le_mul_of_nonneg_right hmz (Real.rpow_nonneg (by norm_num) _)
        _ = marginalRight pSel (z, c) * ((2 / ε') * (2 : ℝ) ^ (-(α / 2))) := by ring
    · simp only [qSel, hg, ↓reduceIte]
      exact mul_nonneg (Finset.sum_nonneg fun a _ =>
        le_trans (hqSel0_le_pSel a (z, c)).1 (hqSel0_le_pSel a (z, c)).2)
        (Real.rpow_nonneg (by norm_num) _)

end MinEntropySplitting

end QatlibQuantumInformation.Papers.HighOrderEUR07
