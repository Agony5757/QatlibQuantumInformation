module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds

@[expose] public section

/-!
# Conditional Shannon entropy and Markov data processing

This module defines finite-alphabet Shannon entropy and conditional Shannon entropy in both
nats and bits, proves the Markov-chain data-processing lower bound
`H(X | Y) ≥ ∑ λ, w λ * H(X | Λ = λ)` via concavity of `Real.negMulLog`, and establishes the
quadratic lower bound `1 - t ^ 2 ≤ binaryEntropyBit ((1 + t) / 2)` on `[-1, 1]`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Concepts.ShannonEntropy

open scoped BigOperators

/-- Natural-logarithm Shannon entropy `∑ x, -p x * log (p x)` of a finite weight function. -/
def shannonEntropyNat {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  ∑ x, Real.negMulLog (p x)

/-- Base-2 Shannon entropy `H₂(p) = shannonEntropyNat p / log 2` in bits. -/
def shannonEntropyBit {X : Type*} [Fintype X] (p : X → ℝ) : ℝ :=
  shannonEntropyNat p / Real.log 2

/-- Binary Shannon entropy in nats: `h(p) = -p log p - (1 - p) log (1 - p)`. -/
def binaryEntropyNat (p : ℝ) : ℝ :=
  Real.negMulLog p + Real.negMulLog (1 - p)

/-- Binary Shannon entropy in bits: `h₂(p) = binaryEntropyNat p / log 2`. -/
def binaryEntropyBit (p : ℝ) : ℝ :=
  binaryEntropyNat p / Real.log 2

/-- Right marginal `q(y) = ∑ x, p(x, y)` of a joint distribution on `X × Y`. -/
def marginalRight {X Y : Type*} [Fintype X] (p : X → Y → ℝ) (y : Y) : ℝ :=
  ∑ x, p x y

/-- Conditional Shannon entropy `H(X | Y)` in nats for a joint weight function `p(x, y)`. -/
def condEntropyNat {X Y : Type*} [Fintype X] [Fintype Y] (p : X → Y → ℝ) : ℝ :=
  ∑ y, marginalRight p y * shannonEntropyNat (fun x => p x y / marginalRight p y)

/-- Conditional Shannon entropy `H₂(X | Y)` in bits for a joint weight function `p(x, y)`. -/
def condEntropyBit {X Y : Type*} [Fintype X] [Fintype Y] (p : X → Y → ℝ) : ℝ :=
  condEntropyNat p / Real.log 2

/-- Shannon entropy in nats of a nonnegative distribution bounded by `1` is nonnegative. -/
theorem shannonEntropyNat_nonneg {X : Type*} [Fintype X] {p : X → ℝ}
    (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1) : 0 ≤ shannonEntropyNat p :=
  Finset.sum_nonneg fun x _ => Real.negMulLog_nonneg (h0 x) (h1 x)

/-- Shannon entropy in bits of a nonnegative distribution bounded by `1` is nonnegative. -/
theorem shannonEntropyBit_nonneg {X : Type*} [Fintype X] {p : X → ℝ}
    (h0 : ∀ x, 0 ≤ p x) (h1 : ∀ x, p x ≤ 1) : 0 ≤ shannonEntropyBit p :=
  div_nonneg (shannonEntropyNat_nonneg h0 h1) (Real.log_pos one_lt_two).le

/-- Chain rule for conditional Shannon entropy in nats:
`H(X | Y) = H(X, Y) - H(Y)` for any nonnegative joint weights `p(x, y)`. -/
theorem condEntropyNat_eq_sub {X Y : Type*} [Fintype X] [Fintype Y] {p : X → Y → ℝ}
    (hp : ∀ x y, 0 ≤ p x y) :
    condEntropyNat p =
      (∑ y, ∑ x, Real.negMulLog (p x y)) - ∑ y, Real.negMulLog (marginalRight p y) := by
  unfold condEntropyNat shannonEntropyNat
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  by_cases hq : marginalRight p y = 0
  · have hzero : ∀ x, p x y = 0 := by
      have hsum : ∑ x, p x y = 0 := hq
      intro x
      exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ => hp a y).mp hsum x (Finset.mem_univ x)
    simp [hq, hzero]
  · have hterm : ∀ x, Real.negMulLog (p x y) =
        (p x y / marginalRight p y) * Real.negMulLog (marginalRight p y) +
          marginalRight p y * Real.negMulLog (p x y / marginalRight p y) := by
      intro x
      have hmul : marginalRight p y * (p x y / marginalRight p y) = p x y :=
        mul_div_cancel₀ _ hq
      conv_lhs => rw [← hmul]
      exact Real.negMulLog_mul (marginalRight p y) (p x y / marginalRight p y)
    simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hdiv : (∑ x, p x y / marginalRight p y) = 1 := by
      rw [← Finset.sum_div]
      exact div_self hq
    rw [hdiv, one_mul, add_sub_cancel_left]

/-- Data-processing inequality for conditional Shannon entropy in nats under a Markov
factorization `p(x, y) = ∑ l, w l * k l y * r l x`: conditioning on the post-processed
variable `Y` leaves at least the average entropy given the latent variable `Λ`. -/
theorem condEntropyNat_ge_of_markov {Λ X Y : Type*} [Fintype Λ] [Fintype X] [Fintype Y]
    {w : Λ → ℝ} {k : Λ → Y → ℝ} {r : Λ → X → ℝ} {p : X → Y → ℝ}
    (hw0 : ∀ l, 0 ≤ w l)
    (hk0 : ∀ l y, 0 ≤ k l y) (hk1 : ∀ l, ∑ y, k l y = 1)
    (hr0 : ∀ l x, 0 ≤ r l x) (hr1 : ∀ l, ∑ x, r l x = 1)
    (hp : ∀ x y, p x y = ∑ l, w l * k l y * r l x) :
    ∑ l, w l * shannonEntropyNat (r l) ≤ condEntropyNat p := by
  have hq_eq : ∀ y, marginalRight p y = ∑ l, w l * k l y := by
    intro y
    unfold marginalRight
    simp_rw [hp]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [← Finset.mul_sum, hr1 l, mul_one]
  have hstep : ∀ y, ∑ l, w l * k l y * shannonEntropyNat (r l) ≤
      marginalRight p y * shannonEntropyNat (fun x => p x y / marginalRight p y) := by
    intro y
    by_cases hq : marginalRight p y = 0
    · have hwk_zero : ∀ l, w l * k l y = 0 := by
        have hsum : ∑ l, w l * k l y = 0 := (hq_eq y).symm.trans hq
        intro l
        exact (Finset.sum_eq_zero_iff_of_nonneg fun a _ =>
          mul_nonneg (hw0 a) (hk0 a y)).mp hsum l (Finset.mem_univ l)
      simp [hq, hwk_zero]
    · have hq_pos : 0 < marginalRight p y := by
        have hq_nonneg : 0 ≤ marginalRight p y := by
          rw [hq_eq y]
          exact Finset.sum_nonneg fun l _ => mul_nonneg (hw0 l) (hk0 l y)
        exact lt_of_le_of_ne hq_nonneg (Ne.symm hq)
      have hα0 : ∀ l ∈ (Finset.univ : Finset Λ), 0 ≤ w l * k l y / marginalRight p y :=
        fun l _ => div_nonneg (mul_nonneg (hw0 l) (hk0 l y)) hq_pos.le
      have hα1 : ∑ l ∈ (Finset.univ : Finset Λ), w l * k l y / marginalRight p y = 1 := by
        rw [← Finset.sum_div, ← hq_eq y, div_self hq]
      have hjensen : ∀ x,
          ∑ l, (w l * k l y / marginalRight p y) * Real.negMulLog (r l x) ≤
            Real.negMulLog (p x y / marginalRight p y) := by
        intro x
        have hconv : ∑ l ∈ (Finset.univ : Finset Λ), (w l * k l y / marginalRight p y) • r l x =
            p x y / marginalRight p y := by
          rw [hp x y, Finset.sum_div]
          refine Finset.sum_congr rfl fun l _ => ?_
          simp only [smul_eq_mul]
          ring
        rw [← hconv]
        simpa [smul_eq_mul] using
          Real.concaveOn_negMulLog.le_map_sum hα0 hα1 (fun l _ => hr0 l x)
      have hsumx :
          ∑ x, ∑ l, (w l * k l y / marginalRight p y) * Real.negMulLog (r l x) ≤
            shannonEntropyNat (fun x => p x y / marginalRight p y) :=
        Finset.sum_le_sum fun x _ => hjensen x
      have hmul := mul_le_mul_of_nonneg_left hsumx hq_pos.le
      refine le_trans ?_ hmul
      unfold shannonEntropyNat
      rw [Finset.mul_sum]
      conv_rhs =>
        arg 2
        ext x
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine le_of_eq (Finset.sum_congr rfl fun l _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun x _ => ?_
      have hcancel : marginalRight p y * (w l * k l y / marginalRight p y) = w l * k l y :=
        mul_div_cancel₀ _ hq
      calc
        w l * k l y * Real.negMulLog (r l x)
            = (marginalRight p y * (w l * k l y / marginalRight p y)) * Real.negMulLog (r l x) := by
              rw [hcancel]
        _ = marginalRight p y * ((w l * k l y / marginalRight p y) * Real.negMulLog (r l x)) := by
              ring
  calc
    ∑ l, w l * shannonEntropyNat (r l)
        = ∑ l, w l * (∑ y, k l y) * shannonEntropyNat (r l) := by
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [hk1 l, mul_one]
    _ = ∑ y, ∑ l, w l * k l y * shannonEntropyNat (r l) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => ?_
          rw [Finset.mul_sum, Finset.sum_mul]
    _ ≤ condEntropyNat p := Finset.sum_le_sum fun y _ => hstep y

/-- Data-processing inequality for conditional Shannon entropy in bits under a Markov
factorization `p(x, y) = ∑ l, w l * k l y * r l x`. -/
theorem condEntropyBit_ge_of_markov {Λ X Y : Type*} [Fintype Λ] [Fintype X] [Fintype Y]
    {w : Λ → ℝ} {k : Λ → Y → ℝ} {r : Λ → X → ℝ} {p : X → Y → ℝ}
    (hw0 : ∀ l, 0 ≤ w l)
    (hk0 : ∀ l y, 0 ≤ k l y) (hk1 : ∀ l, ∑ y, k l y = 1)
    (hr0 : ∀ l x, 0 ≤ r l x) (hr1 : ∀ l, ∑ x, r l x = 1)
    (hp : ∀ x y, p x y = ∑ l, w l * k l y * r l x) :
    ∑ l, w l * shannonEntropyBit (r l) ≤ condEntropyBit p := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  unfold condEntropyBit shannonEntropyBit
  have hlhs : ∑ l, w l * (shannonEntropyNat (r l) / Real.log 2) =
      (∑ l, w l * shannonEntropyNat (r l)) / Real.log 2 := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun l _ => ?_
    ring
  rw [hlhs]
  exact div_le_div_of_nonneg_right
    (condEntropyNat_ge_of_markov hw0 hk0 hk1 hr0 hr1 hp) hlog2.le

/-- Shannon entropy in bits of a normalized distribution on `Fin 2` equals the binary entropy
of its first probability. -/
theorem shannonEntropyBit_fin2 {p : Fin 2 → ℝ} (hsum : p 0 + p 1 = 1) :
    shannonEntropyBit p = binaryEntropyBit (p 0) := by
  have hp1 : p 1 = 1 - p 0 := by linarith
  simp [shannonEntropyBit, shannonEntropyNat, binaryEntropyBit, binaryEntropyNat,
    Fin.sum_univ_two, hp1]

/-- Binary entropy in bits is symmetric around `1 / 2`: `h₂(1 - p) = h₂(p)`. -/
theorem binaryEntropyBit_one_sub (p : ℝ) : binaryEntropyBit (1 - p) = binaryEntropyBit p := by
  simp [binaryEntropyBit, binaryEntropyNat, sub_sub_cancel, add_comm]

/-- Auxiliary function `g(t) = binaryEntropyNat ((1 + t) / 2) - (1 - t ^ 2) * log 2`. -/
private def entropyGap (t : ℝ) : ℝ :=
  binaryEntropyNat ((1 + t) / 2) - (1 - t ^ 2) * Real.log 2

/-- Derivative of `entropyGap` on `(-1, 1)`. -/
private def entropyGapDeriv (t : ℝ) : ℝ :=
  Real.log ((1 - t) / (1 + t)) / 2 + 2 * t * Real.log 2

private lemma hasDerivAt_entropyGap {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt entropyGap (entropyGapDeriv t) t := by
  have hp_pos : 0 < (1 + t) / 2 := by linarith
  have hm_pos : 0 < (1 - t) / 2 := by linarith
  have h1 : HasDerivAt (fun x : ℝ => (1 + x) / 2) (1 / 2) t :=
    ((hasDerivAt_id t).const_add (1 : ℝ)).div_const 2
  have h2 : HasDerivAt (fun x : ℝ => (1 - x) / 2) (-1 / 2) t := by
    simpa [neg_div] using ((hasDerivAt_id t).const_sub (1 : ℝ)).div_const 2
  have hn1 : HasDerivAt (fun x : ℝ => Real.negMulLog ((1 + x) / 2))
      ((-Real.log ((1 + t) / 2) - 1) * (1 / 2)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_negMulLog hp_pos.ne') h1
  have hn2 : HasDerivAt (fun x : ℝ => Real.negMulLog ((1 - x) / 2))
      ((-Real.log ((1 - t) / 2) - 1) * (-1 / 2)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_negMulLog hm_pos.ne') h2
  have hpoly : HasDerivAt (fun x : ℝ => (1 - x ^ 2) * Real.log 2)
      (-(2 * t) * Real.log 2) t := by
    have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
      simpa using hasDerivAt_pow 2 t
    simpa using (hsq.const_sub (1 : ℝ)).mul_const (Real.log 2)
  have hcomb := (hn1.add hn2).sub hpoly
  have hfun : (fun x : ℝ => Real.negMulLog ((1 + x) / 2) + Real.negMulLog ((1 - x) / 2) -
      (1 - x ^ 2) * Real.log 2) = entropyGap := by
    funext x
    unfold entropyGap binaryEntropyNat
    have hsub : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
    rw [hsub]
  have hdiv : ((1 - t) / 2) / ((1 + t) / 2) = (1 - t) / (1 + t) := by
    field_simp
  have hlog : Real.log ((1 - t) / (1 + t)) =
      Real.log ((1 - t) / 2) - Real.log ((1 + t) / 2) := by
    rw [← hdiv, Real.log_div hm_pos.ne' hp_pos.ne']
  have hval : ((-Real.log ((1 + t) / 2) - 1) * (1 / 2) +
      (-Real.log ((1 - t) / 2) - 1) * (-1 / 2) - -(2 * t) * Real.log 2) =
      entropyGapDeriv t := by
    unfold entropyGapDeriv
    rw [hlog]
    ring
  rw [← hfun, ← hval]
  exact hcomb

private lemma hasDerivAt_entropyGapDeriv {t : ℝ} (ht1 : -1 < t) (ht2 : t < 1) :
    HasDerivAt entropyGapDeriv (2 * Real.log 2 - 1 / (1 - t ^ 2)) t := by
  have hp_pos : 0 < 1 + t := by linarith
  have hm_pos : 0 < 1 - t := by linarith
  have hnum : HasDerivAt (fun x : ℝ => 1 - x) (-1) t :=
    (hasDerivAt_id t).const_sub (1 : ℝ)
  have hden : HasDerivAt (fun x : ℝ => 1 + x) 1 t :=
    (hasDerivAt_id t).const_add (1 : ℝ)
  have hquot : HasDerivAt (fun x : ℝ => (1 - x) / (1 + x))
      ((-1 * (1 + t) - (1 - t) * 1) / (1 + t) ^ 2) t :=
    hnum.div hden hp_pos.ne'
  have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 - x) / (1 + x)) / 2)
      (((-1 * (1 + t) - (1 - t) * 1) / (1 + t) ^ 2) / ((1 - t) / (1 + t)) / 2) t :=
    (hquot.log (div_pos hm_pos hp_pos).ne').div_const 2
  have hlin : HasDerivAt (fun x : ℝ => 2 * x * Real.log 2) (2 * Real.log 2) t := by
    have h0 : HasDerivAt (fun x : ℝ => (2 * Real.log 2) * x) (2 * Real.log 2) t := by
      simpa using (hasDerivAt_id t).const_mul (2 * Real.log 2)
    have hf : (fun x : ℝ => (2 * Real.log 2) * x) = fun x : ℝ => 2 * x * Real.log 2 := by
      funext x; ring
    rwa [hf] at h0
  have hsum := hlog.add hlin
  have hfun : (fun x : ℝ => Real.log ((1 - x) / (1 + x)) / 2 + 2 * x * Real.log 2) =
      entropyGapDeriv := rfl
  have hval : ((-1 * (1 + t) - (1 - t) * 1) / (1 + t) ^ 2 / ((1 - t) / (1 + t)) / 2 +
      2 * Real.log 2) = 2 * Real.log 2 - 1 / (1 - t ^ 2) := by
    have hne1 : 1 - t ≠ 0 := hm_pos.ne'
    have hne2 : 1 + t ≠ 0 := hp_pos.ne'
    have hne3 : 1 - t ^ 2 ≠ 0 := by nlinarith
    field_simp [hne1, hne2, hne3]
    ring
  rw [← hfun, ← hval]
  exact hsum

private lemma continuousOn_entropyGap : ContinuousOn entropyGap (Set.Icc 0 1) := by
  unfold entropyGap binaryEntropyNat
  refine Continuous.continuousOn ?_
  have hc1 : Continuous fun t : ℝ => Real.negMulLog ((1 + t) / 2) :=
    Real.continuous_negMulLog.comp ((continuous_const.add continuous_id).div_const 2)
  have hc2 : Continuous fun t : ℝ => Real.negMulLog (1 - (1 + t) / 2) :=
    Real.continuous_negMulLog.comp
      (continuous_const.sub ((continuous_const.add continuous_id).div_const 2))
  have hc3 : Continuous fun t : ℝ => (1 - t ^ 2) * Real.log 2 :=
    (continuous_const.sub (continuous_id.pow 2)).mul continuous_const
  exact (hc1.add hc2).sub hc3

/-- Exact quadratic lower bound on the binary entropy in bits:
`1 - t ^ 2 ≤ binaryEntropyBit ((1 + t) / 2)` for every `t ∈ [-1, 1]`. -/
theorem binaryEntropyBit_half_one_add_ge_one_sub_sq {t : ℝ} (ht1 : -1 ≤ t) (ht2 : t ≤ 1) :
    1 - t ^ 2 ≤ binaryEntropyBit ((1 + t) / 2) := by
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by
    linarith [Real.log_two_gt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  have hnonneg_nonneg : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → 0 ≤ entropyGap s := by
    intro s hs0 hs1
    set c : ℝ := Real.sqrt (1 - 1 / (2 * Real.log 2)) with hc_def
    have hinv_lt : 1 / (2 * Real.log 2) < 1 := by
      rw [div_lt_one (by linarith)]
      linarith
    have hinv_pos : 0 < 1 / (2 * Real.log 2) := by positivity
    have hrad_pos : 0 < 1 - 1 / (2 * Real.log 2) := by linarith
    have hc_pos : 0 < c := Real.sqrt_pos.mpr hrad_pos
    have hc_sq : c ^ 2 = 1 - 1 / (2 * Real.log 2) := Real.sq_sqrt hrad_pos.le
    have hc_lt_one : c < 1 := by
      have : c ^ 2 < 1 ^ 2 := by linarith
      nlinarith
    have hg0 : entropyGap 0 = 0 := by
      unfold entropyGap binaryEntropyNat
      norm_num [Real.negMulLog]
      rw [one_div, Real.log_inv]
      ring
    have hg1 : entropyGap 1 = 0 := by
      unfold entropyGap binaryEntropyNat
      norm_num [Real.negMulLog]
    have hgd0 : entropyGapDeriv 0 = 0 := by
      simp [entropyGapDeriv]
    have hmono_deriv : MonotoneOn entropyGapDeriv (Set.Icc 0 c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      · intro x hx
        have hx1 : -1 < x := by linarith [hx.1]
        have hx2 : x < 1 := by linarith [hx.2]
        exact (hasDerivAt_entropyGapDeriv hx1 hx2).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx1 : -1 < x := by linarith [hx.1]
        have hx2 : x < 1 := by linarith [hx.2]
        exact (hasDerivAt_entropyGapDeriv hx1 hx2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        have hx1 : -1 < x := by linarith [hx.1]
        have hx2 : x < 1 := by linarith [hx.2]
        rw [(hasDerivAt_entropyGapDeriv hx1 hx2).deriv]
        have hden : 1 / (2 * Real.log 2) ≤ 1 - x ^ 2 := by nlinarith [hx.1, hx.2, hc_sq]
        have h1 : 1 / (1 - x ^ 2) ≤ 2 * Real.log 2 := by
          rw [div_le_iff₀ (by linarith)]
          have := mul_le_mul_of_nonneg_left hden (by linarith : (0 : ℝ) ≤ 2 * Real.log 2)
          have hcancel : 2 * Real.log 2 * (1 / (2 * Real.log 2)) = 1 := by field_simp
          linarith
        linarith
    have hanti_deriv : AntitoneOn entropyGapDeriv (Set.Ico c 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Ico c 1)
      · intro x hx
        have hx1 : -1 < x := by linarith [hx.1]
        have hx2 : x < 1 := hx.2
        exact (hasDerivAt_entropyGapDeriv hx1 hx2).continuousAt.continuousWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        have hx1 : -1 < x := by linarith [hx.1]
        have hx2 : x < 1 := hx.2
        exact (hasDerivAt_entropyGapDeriv hx1 hx2).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Ico] at hx
        have hx1 : -1 < x := by linarith [hx.1]
        have hx2 : x < 1 := hx.2
        rw [(hasDerivAt_entropyGapDeriv hx1 hx2).deriv]
        have hden_pos : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
        have hden_le : 1 - x ^ 2 ≤ 1 / (2 * Real.log 2) := by nlinarith [hx.1, hx.2, hc_sq]
        have h1 : 2 * Real.log 2 ≤ 1 / (1 - x ^ 2) := by
          rw [le_div_iff₀ hden_pos]
          have := mul_le_mul_of_nonneg_left hden_le (by linarith : (0 : ℝ) ≤ 2 * Real.log 2)
          have hcancel : 2 * Real.log 2 * (1 / (2 * Real.log 2)) = 1 := by field_simp
          linarith
        linarith
    have hmono_left : MonotoneOn entropyGap (Set.Icc 0 c) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 c)
      · exact continuousOn_entropyGap.mono (Set.Icc_subset_Icc_right hc_lt_one.le)
      · intro x hx
        rw [interior_Icc] at hx
        exact (hasDerivAt_entropyGap (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
      · intro x hx
        rw [interior_Icc] at hx
        rw [(hasDerivAt_entropyGap (by linarith [hx.1]) (by linarith [hx.2])).deriv]
        have hge := hmono_deriv ⟨le_rfl, hc_pos.le⟩ ⟨hx.1.le, hx.2.le⟩ hx.1.le
        linarith
    have hgc : 0 ≤ entropyGap c := by
      have := hmono_left ⟨le_rfl, hc_pos.le⟩ ⟨hc_pos.le, le_rfl⟩ hc_pos.le
      linarith
    by_cases hsc : s ≤ c
    · have := hmono_left ⟨le_rfl, hc_pos.le⟩ ⟨hs0, hsc⟩ hs0
      linarith
    · push Not at hsc
      by_cases hs_eq1 : s = 1
      · rw [hs_eq1, hg1]
      · have hs_lt1 : s < 1 := lt_of_le_of_ne hs1 hs_eq1
        by_contra hneg
        push Not at hneg
        have hdiff_cs : DifferentiableOn ℝ entropyGap (Set.Ioo c s) := fun x hx =>
          (hasDerivAt_entropyGap (by linarith [hx.1]) (by linarith [hx.2])).differentiableAt.differentiableWithinAt
        obtain ⟨u, hu, hdu⟩ := exists_deriv_eq_slope entropyGap hsc
          (continuousOn_entropyGap.mono fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩)
          hdiff_cs
        have hdu_neg : entropyGapDeriv u < 0 := by
          have heq : deriv entropyGap u = entropyGapDeriv u :=
            (hasDerivAt_entropyGap (by linarith [hu.1]) (by linarith [hu.2])).deriv
          rw [← heq, hdu]
          exact div_neg_of_neg_of_pos (by linarith) (by linarith)
        have hdiff_s1 : DifferentiableOn ℝ entropyGap (Set.Ioo s 1) := fun x hx =>
          (hasDerivAt_entropyGap (by linarith [hx.1]) hx.2).differentiableAt.differentiableWithinAt
        obtain ⟨v, hv, hdv⟩ := exists_deriv_eq_slope entropyGap hs_lt1
          (continuousOn_entropyGap.mono fun x hx => ⟨by linarith [hx.1], hx.2⟩)
          hdiff_s1
        have hdv_pos : 0 < entropyGapDeriv v := by
          have heq : deriv entropyGap v = entropyGapDeriv v :=
            (hasDerivAt_entropyGap (by linarith [hv.1]) hv.2).deriv
          rw [← heq, hdv]
          exact div_pos (by linarith) (by linarith)
        have huv : u ≤ v := by linarith [hu.2, hv.1]
        have hanti := hanti_deriv ⟨hu.1.le, by linarith [hu.2]⟩ ⟨by linarith [hv.1], hv.2⟩ huv
        linarith
  have hgap : 0 ≤ entropyGap t := by
    by_cases ht0 : 0 ≤ t
    · exact hnonneg_nonneg t ht0 ht2
    · have hsym : entropyGap t = entropyGap (-t) := by
        unfold entropyGap binaryEntropyNat
        have h1 : 1 - (1 + t) / 2 = (1 + -t) / 2 := by ring
        have h2 : 1 - (1 + -t) / 2 = (1 + t) / 2 := by ring
        rw [h1, h2, add_comm]
        ring
      rw [hsym]
      exact hnonneg_nonneg (-t) (by linarith) (by linarith)
  unfold binaryEntropyBit
  rw [le_div_iff₀ hlog2_pos]
  unfold entropyGap at hgap
  linarith

end QatlibQuantumInformation.Concepts.ShannonEntropy
