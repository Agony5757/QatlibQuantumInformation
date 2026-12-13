module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Analysis.MeanInequalitiesPow
public import Mathlib.Analysis.Convex.SpecificFunctions.Pow
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Algebra.BigOperators.Field

/-!
# Formulation of the uncertainty relations in terms of the Rényi entropies

Formalization of the finite-dimensional part of:
Iwo Białynicki-Birula, "Formulation of the uncertainty relations in terms of the Rényi
entropies", Phys. Rev. A 74, 052101 (2006), arXiv:quant-ph/0608116v2.

## Main results

- **Eqs. (1)–(2)**: Rényi entropy `H_α = (1/(1-α)) ln Σ p_k^α` and Shannon entropy
  (`renyiEntropy`, `shannonEntropy`), and the limit `H_α → H` as `α → 1`
  (`renyiEntropy_tendsto_shannon`).
- **Eq. (31)**: for amplitudes `a`, `ã` related by the unitary discrete Fourier transform (32)
  on `ZMod N` and conjugate exponents `1/α + 1/β = 2` (`α ≠ 1`),
  `H_α(ρ̃) + H_β(ρ) ≥ ln N`, for `α > 1` (`renyi_ur_eq31_of_gt`), for all admissible `α`
  (`renyi_ur_eq31`, via the inverse transform), and in the symmetrized form (42)–(43)
  (`symmetrized_renyi_ur_eq31`).
- **Section VI (Eqs. 34–37)**: the relation extends to binary mixtures of states, by the
  Minkowski inequality for `α ≥ 1` and its reverse for `β ≤ 1` (`lnorm_add_le_of_convex`,
  `lnorm_add_ge_of_concave`, `renyi_ur_eq31_mixed_of_gt`).
- **Saturation**: states localized in "position" or "momentum" space saturate Eq. (31)
  (`renyi_ur_eq31_eq_of_localized`).

## Scope note

The sharp `(p, q)`-norm bound (33) for the discrete Fourier transform (Hausdorff–Young with the
sharp constant, Refs. [36, 37]; `DFTNormPair`) is an explicit hypothesis, as in the paper.
The continuous position–momentum, angle–angular-momentum and `ϕ`–`M_z` relations
(Eqs. 7, 9, 25, 26, 38–41, 44–46), which rest on the Babenko–Beckner inequality (16), are
not formalized.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.RenyiEUR06

open scoped BigOperators Topology

variable {ι : Type} [Fintype ι]

/-! ### Section 1: Rényi entropies (Eqs. 1–2) -/

/-- **Eq. (1)**: Rényi entropy of order `α`, `H_α = (1/(1-α)) ln (∑_k p_k^α)` (natural logarithm),
of a finite probability distribution `p`. -/
def renyiEntropy (α : ℝ) (p : ι → ℝ) : ℝ := (1 / (1 - α)) * Real.log (∑ k, p k ^ α)

/-- **Eq. (2)**: Shannon entropy `H = -∑_k p_k ln p_k`, the `α → 1` limit of `H_α`. -/
def shannonEntropy (p : ι → ℝ) : ℝ := -∑ k, p k * Real.log (p k)

theorem rpow_one_le_of_le_one {x β : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hβ1 : β ≤ 1) :
    x ^ (1 : ℝ) ≤ x ^ β := by
  rcases eq_or_lt_of_le hx0 with h | hpos
  · subst h
    by_cases hβ : β = 0
    · simp [hβ]
    · rw [Real.zero_rpow (by norm_num), Real.zero_rpow hβ]
  · rw [Real.rpow_def_of_pos hpos, Real.rpow_def_of_pos hpos]
    refine Real.exp_le_exp.mpr ?_
    nlinarith [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hβ1) (Real.log_nonpos hpos.le hx1)]

/-- For a probability vector `q` and `β ≤ 1`, `∑_k q_k^β ≥ 1`. -/
theorem one_le_sum_rpow {q : ι → ℝ} (hq0 : ∀ k, 0 ≤ q k) (hq1 : ∑ k, q k = 1)
    {β : ℝ} (hβ1 : β ≤ 1) : 1 ≤ ∑ k, q k ^ β := by
  have h : ∑ k, q k ≤ ∑ k, q k ^ β := by
    refine Finset.sum_le_sum fun k _ => ?_
    have hk := rpow_one_le_of_le_one (hq0 k)
      ((Finset.single_le_sum (fun j _ => hq0 j) (Finset.mem_univ k)).trans_eq hq1) hβ1
    rwa [Real.rpow_one] at hk
  rw [← hq1]
  exact h

/-! ### Section 5: N-level systems — conjugate exponents of Eq. (31) -/

/-- For `α > 1` and the conjugate exponent `β` (`1/α + 1/β = 2`), `β = α/(2α - 1) ∈ (0, 1]`. -/
theorem conj_beta_eq {α β : ℝ} (hα : 1 < α) (hβα : 1 / α + 1 / β = 2) : β = α / (2 * α - 1) := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hv : 1 / β = 2 - 1 / α := by linarith [hβα]
  have hβ0 : β ≠ 0 := by
    intro h
    rw [h] at hv
    simp only [div_zero] at hv
    have hhalf : 1 / α = 2 := by linarith [hv]
    have h2 : (1 : ℝ) = 2 * α := (div_eq_iff hα0.ne').mp hhalf
    linarith
  have hmul : β + α = 2 * α * β := by
    rw [← hβα]
    field_simp [hα0.ne', hβ0]
  have hden : 0 < 2 * α - 1 := by linarith
  exact (eq_div_iff hden.ne').mpr (by nlinarith [hmul])

theorem conj_beta_pos {α β : ℝ} (hα : 1 < α) (hβα : 1 / α + 1 / β = 2) : 0 < β := by
  rw [conj_beta_eq hα hβα]
  exact div_pos (lt_trans zero_lt_one hα) (by linarith)

theorem conj_beta_le_one {α β : ℝ} (hα : 1 < α) (hβα : 1 / α + 1 / β = 2) : β ≤ 1 := by
  rw [conj_beta_eq hα hβα]
  exact (div_le_one (by linarith)).mpr (by linarith)

theorem conj_beta_ne_zero {α β : ℝ} (hα : 1 < α) (hβα : 1 / α + 1 / β = 2) : β ≠ 0 :=
  (conj_beta_pos hα hβα).ne'

/-- **Eq. (31), key step.** Let `α > 1`, `1/α + 1/β = 2`, let `Q` be a probability vector and
suppose the `(α, β)`-norm bound `(∑ P_k^α)^{1/α} ≤ N^{1/(2α) - 1/(2β)} (∑ Q_k^β)^{1/β}` holds
with `N ≥ 1`. Taking logarithms gives `H_α(P) + H_β(Q) ≥ ln N`. -/
theorem renyi_entropy_ge_log_of_norm_bound {P Q : ι → ℝ} {α β N : ℝ}
    (hα : 1 < α) (hβα : 1 / α + 1 / β = 2) (hQ0 : ∀ k, 0 ≤ Q k) (hQ1 : ∑ k, Q k = 1)
    (hN : 1 ≤ N) (hS : 0 < ∑ k, P k ^ α)
    (hnorm : (∑ k, P k ^ α) ^ (1 / α) ≤
      N ^ (1 / (2 * α) - 1 / (2 * β)) * (∑ k, Q k ^ β) ^ (1 / β)) :
    renyiEntropy α P + renyiEntropy β Q ≥ Real.log N := by
  have hα0 : 0 < α := lt_trans zero_lt_one hα
  have hα1 : α ≠ 1 := ne_of_gt hα
  have hv : 1 / β = 2 - 1 / α := by linarith [hβα]
  have hβ0 : β ≠ 0 := conj_beta_ne_zero hα hβα
  have hβ1 : β ≤ 1 := conj_beta_le_one hα hβα
  have hβ1ne : β ≠ 1 := by
    intro h
    rw [conj_beta_eq hα hβα] at h
    have := (div_eq_one_iff_eq (by linarith : (2 : ℝ) * α - 1 ≠ 0)).mp h
    linarith
  have hmul : β + α = 2 * α * β := by
    rw [← hβα]
    field_simp [hα0.ne', hβ0]
  have hT1 : 1 ≤ ∑ k, Q k ^ β := one_le_sum_rpow hQ0 hQ1 hβ1
  have hTpos : 0 < ∑ k, Q k ^ β := lt_of_lt_of_le zero_lt_one hT1
  have hN0 : 0 < N := lt_of_lt_of_le zero_lt_one hN
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hS (1 / α)) hnorm
  rw [Real.log_mul (Real.rpow_pos_of_pos hN0 (1 / (2 * α) - 1 / (2 * β))).ne'
      (Real.rpow_pos_of_pos hTpos (1 / β)).ne',
    Real.log_rpow hN0 (1 / (2 * α) - 1 / (2 * β)), Real.log_rpow hTpos (1 / β),
    Real.log_rpow hS (1 / α)] at hlog
  -- `1/(2α) - 1/(2β) = 1/α - 1 < 0`
  have hw : 1 / (2 * α) - 1 / (2 * β) = 1 / α - 1 := by
    rw [show (1 : ℝ) / (2 * α) = (1 / α) / 2 from by rw [div_div, mul_comm],
      show (1 : ℝ) / (2 * β) = (1 / β) / 2 from by rw [div_div, mul_comm], hv]
    ring
  have h2 : 1 / α - 1 ≠ 0 := by
    intro h
    have h1a : 1 / α = 1 := by linarith
    exact hα1 ((div_eq_one_iff_eq hα0.ne').mp h1a).symm
  have hwlt : 1 / (2 * α) - 1 / (2 * β) < 0 := by
    rw [hw]
    have := (div_lt_one hα0).mpr hα
    linarith
  have hkey1 : (1 : ℝ) / (1 - α) = (1 / α) / (1 / (2 * α) - 1 / (2 * β)) := by
    rw [hw]
    field_simp [hα0.ne', hα1, h2]
  have hkey2 : (1 : ℝ) / (1 - β) = -((1 / β) / (1 / (2 * α) - 1 / (2 * β))) := by
    rw [hw]
    field_simp [hα0.ne', hβ0, hβ1ne, h2]
    nlinarith [hmul]
  rw [renyiEntropy, renyiEntropy, hkey1, hkey2]
  have hE : (1 / α / (1 / (2 * α) - 1 / (2 * β))) * Real.log (∑ k, P k ^ α) +
      -(1 / β / (1 / (2 * α) - 1 / (2 * β))) * Real.log (∑ k, Q k ^ β) =
      ((1 / α) * Real.log (∑ k, P k ^ α) - (1 / β) * Real.log (∑ k, Q k ^ β)) /
        (1 / (2 * α) - 1 / (2 * β)) := by ring
  rw [hE, ge_iff_le, le_div_iff_of_neg hwlt]
  nlinarith [hlog]

/-! ### Section 5: N-level systems (Eqs. 31–33) -/

/-- A pair of amplitude vectors `a = amp` and `ã = fourier` related by the unitary discrete
Fourier transform (32) on `ℂ^{ZMod N}`, carrying the sharp `(p, q)`-norm bounds (33) of the
transform and of its inverse (Refs. [36, 37]) as explicit fields, together with Plancherel's
identity `∑_k |ã_k|² = ∑_l |a_l|²`. -/
structure DFTNormPair (N : ℕ) [NeZero N] where
  /-- position-space amplitudes `a_l` -/
  amp : ZMod N → ℂ
  /-- momentum-space amplitudes `ã_k` -/
  fourier : ZMod N → ℂ
  /-- Plancherel: the unitary DFT preserves the squared `ℓ²`-norm -/
  norm_sq : ∑ k, ‖fourier k‖ ^ 2 = ∑ l, ‖amp l‖ ^ 2
  /-- **Eq. (33)**, first inequality: `‖ã‖_p ≤ N^{1/(2p) - 1/(2q)} ‖a‖_q` for `p ≥ 2`,
  `1/p + 1/q = 1` -/
  hy : ∀ p q : ℝ, 2 ≤ p → 1 / p + 1 / q = 1 →
    (∑ k, ‖fourier k‖ ^ p) ^ (1 / p) ≤
      (N : ℝ) ^ (1 / (2 * p) - 1 / (2 * q)) * (∑ l, ‖amp l‖ ^ q) ^ (1 / q)
  /-- **Eq. (33)**, second inequality: `‖a‖_p ≤ N^{1/(2p) - 1/(2q)} ‖ã‖_q` for `p ≥ 2`,
  `1/p + 1/q = 1` -/
  hyInv : ∀ p q : ℝ, 2 ≤ p → 1 / p + 1 / q = 1 →
    (∑ l, ‖amp l‖ ^ p) ^ (1 / p) ≤
      (N : ℝ) ^ (1 / (2 * p) - 1 / (2 * q)) * (∑ k, ‖fourier k‖ ^ q) ^ (1 / q)

theorem abs_sq_rpow (x : ℝ) (hx : 0 ≤ x) (α : ℝ) : (x ^ 2) ^ α = x ^ (2 * α) := by
  rw [← Real.rpow_natCast, ← Real.rpow_mul hx]
  push_cast
  rfl

/-- Squared form of the norm bound (33): `(∑ |ã_k|^{2α})^{1/α} ≤ N^{1/(2α)-1/(2β)} (∑ |a_l|^{2β})^{1/β}`
for `α > 1`, `1/α + 1/β = 2`. -/
theorem norm_bound_sq_of_hy {N : ℕ} [NeZero N] {F A : ZMod N → ℂ}
    (hy : ∀ p q : ℝ, 2 ≤ p → 1 / p + 1 / q = 1 →
      (∑ k, ‖F k‖ ^ p) ^ (1 / p) ≤
        (N : ℝ) ^ (1 / (2 * p) - 1 / (2 * q)) * (∑ l, ‖A l‖ ^ q) ^ (1 / q))
    {α β : ℝ} (hα : 1 < α) (hβ0 : β ≠ 0) (hβα : 1 / α + 1 / β = 2) :
    (∑ k, ‖F k‖ ^ (2 * α)) ^ (1 / α) ≤
      (N : ℝ) ^ (1 / (2 * α) - 1 / (2 * β)) * (∑ l, ‖A l‖ ^ (2 * β)) ^ (1 / β) := by
  have hpq : (1 : ℝ) / (2 * α) + 1 / (2 * β) = 1 := by
    rw [show (1 : ℝ) / (2 * α) = (1 / α) / 2 from by rw [div_div, mul_comm],
      show (1 : ℝ) / (2 * β) = (1 / β) / 2 from by rw [div_div, mul_comm], ← add_div, hβα]
    norm_num
  have h := hy (2 * α) (2 * β) (by linarith) hpq
  have hSnn : 0 ≤ ∑ k, ‖F k‖ ^ (2 * α) :=
    Finset.sum_nonneg fun k _ => Real.rpow_nonneg (Complex.norm_nonneg _) (2 * α)
  have hAnn : 0 ≤ ∑ l, ‖A l‖ ^ (2 * β) :=
    Finset.sum_nonneg fun l _ => Real.rpow_nonneg (Complex.norm_nonneg _) (2 * β)
  have hAnn' : 0 ≤ (∑ l, ‖A l‖ ^ (2 * β)) ^ (1 / (2 * β)) := Real.rpow_nonneg hAnn _
  have hCnn : 0 ≤ (N : ℝ) ^ (1 / (2 * (2 * α)) - 1 / (2 * (2 * β))) :=
    Real.rpow_nonneg (Nat.cast_nonneg N) _
  have hsq : ((∑ k, ‖F k‖ ^ (2 * α)) ^ (1 / (2 * α))) ^ (2 : ℝ) ≤
      (((N : ℝ) ^ (1 / (2 * (2 * α)) - 1 / (2 * (2 * β)))) *
        (∑ l, ‖A l‖ ^ (2 * β)) ^ (1 / (2 * β))) ^ (2 : ℝ) :=
    Real.rpow_le_rpow (Real.rpow_nonneg hSnn _) h (by norm_num)
  rw [Real.mul_rpow hCnn hAnn'] at hsq
  have hαne : (α : ℝ) ≠ 0 := ne_of_gt (lt_trans zero_lt_one hα)
  have hF : ((∑ k, ‖F k‖ ^ (2 * α)) ^ (1 / (2 * α))) ^ (2 : ℝ) =
      (∑ k, ‖F k‖ ^ (2 * α)) ^ (1 / α) := by
    rw [← Real.rpow_mul hSnn]
    congr 1
    field_simp [hαne]
  have hA : ((∑ l, ‖A l‖ ^ (2 * β)) ^ (1 / (2 * β))) ^ (2 : ℝ) =
      (∑ l, ‖A l‖ ^ (2 * β)) ^ (1 / β) := by
    rw [← Real.rpow_mul hAnn]
    congr 1
    field_simp [hβ0]
  have hN : 0 ≤ (N : ℝ) := Nat.cast_nonneg N
  have hNe : ((N : ℝ) ^ (1 / (2 * (2 * α)) - 1 / (2 * (2 * β)))) ^ (2 : ℝ) =
      (N : ℝ) ^ (1 / (2 * α) - 1 / (2 * β)) := by
    rw [← Real.rpow_mul hN]
    congr 1
    field_simp [hαne, hβ0]
  rw [hF, hA, hNe] at hsq
  exact hsq

/-- The probability distributions `ρ_k = |ã_k|²` and `ρ_l = |a_l|²` of a normalized DFT pair are
probability vectors, and `ρ̃` is not identically zero. -/
theorem fourier_prob_nonzero {N : ℕ} [NeZero N] (D : DFTNormPair N) {α : ℝ}
    (hnorm : ∑ l, ‖D.amp l‖ ^ 2 = 1) :
    0 < ∑ k, (‖D.fourier k‖ ^ 2) ^ α := by
  have hF2 : ∑ k, ‖D.fourier k‖ ^ 2 = 1 := D.norm_sq.trans hnorm
  by_contra h
  have hz : ∑ k, (‖D.fourier k‖ ^ 2) ^ α = 0 :=
    le_antisymm (le_of_not_gt h) (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (sq_nonneg _) α)
  have hterm : ∀ k, (‖D.fourier k‖ ^ 2) ^ α = 0 := fun k =>
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Real.rpow_nonneg (sq_nonneg _) α).mp hz k
      (Finset.mem_univ k)
  have habs : ∀ k, ‖D.fourier k‖ = 0 := fun k =>
    pow_eq_zero_iff two_ne_zero |>.mp ((Real.rpow_eq_zero_iff_of_nonneg (sq_nonneg _)).mp (hterm k)).1
  have hzero : (∑ k, ‖D.fourier k‖ ^ 2 : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [habs k, zero_pow two_ne_zero]
  rw [hF2] at hzero
  norm_num at hzero

/-- **Eq. (31) for `α > 1`** (the case `α > β`, proved from the first inequality of (33)):
for a normalized DFT pair and conjugate exponents `1/α + 1/β = 2`,
`H_α(ρ̃) + H_β(ρ) ≥ ln N` with `ρ_k = |ã_k|²`, `ρ_l = |a_l|²`. -/
theorem renyi_ur_eq31_of_gt {N : ℕ} [NeZero N] (D : DFTNormPair N)
    (hnorm : ∑ l, ‖D.amp l‖ ^ 2 = 1)
    {α β : ℝ} (hα : 1 < α) (hβα : 1 / α + 1 / β = 2) :
    renyiEntropy α (fun k => ‖D.fourier k‖ ^ 2) +
        renyiEntropy β (fun l => ‖D.amp l‖ ^ 2) ≥ Real.log N := by
  have hsumF : ∑ k, (‖D.fourier k‖ ^ 2) ^ α = ∑ k, ‖D.fourier k‖ ^ (2 * α) :=
    Finset.sum_congr rfl fun k _ => abs_sq_rpow _ (Complex.norm_nonneg _) α
  have hsumA : ∑ l, (‖D.amp l‖ ^ 2) ^ β = ∑ l, ‖D.amp l‖ ^ (2 * β) :=
    Finset.sum_congr rfl fun l _ => abs_sq_rpow _ (Complex.norm_nonneg _) β
  have hN : 1 ≤ (N : ℝ) :=
    (Nat.one_le_cast (α := ℝ)).mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  refine renyi_entropy_ge_log_of_norm_bound (P := fun k => ‖D.fourier k‖ ^ 2)
    (Q := fun l => ‖D.amp l‖ ^ 2) hα hβα (fun l => sq_nonneg _) hnorm hN ?_ ?_
  · exact fourier_prob_nonzero D hnorm
  · show (∑ k, (‖D.fourier k‖ ^ 2) ^ α) ^ (1 / α) ≤ _
    rw [hsumF, hsumA]
    exact norm_bound_sq_of_hy D.hy hα (conj_beta_ne_zero hα hβα) hβα

/-- The pair with the roles of `a` and `ã` exchanged (the inverse discrete Fourier transform). -/
def DFTNormPair.swap (N : ℕ) [NeZero N] (D : DFTNormPair N) : DFTNormPair N where
  amp := D.fourier
  fourier := D.amp
  norm_sq := D.norm_sq.symm
  hy := D.hyInv
  hyInv := D.hy

/-- **Eq. (31)**: for a normalized DFT pair, `1/2 < α ≠ 1` and the conjugate exponent
`β` (`1/α + 1/β = 2`), `H_α(ρ̃) + H_β(ρ) ≥ ln N`. The case `α < 1` (`α < β` in the paper) follows
by applying the case `α > 1` to the inverse transform. -/
theorem renyi_ur_eq31 {N : ℕ} [NeZero N] (D : DFTNormPair N)
    (hnorm : ∑ l, ‖D.amp l‖ ^ 2 = 1)
    {α β : ℝ} (hα2 : 1 / 2 < α) (hα : α ≠ 1) (hβα : 1 / α + 1 / β = 2) :
    renyiEntropy α (fun k => ‖D.fourier k‖ ^ 2) +
        renyiEntropy β (fun l => ‖D.amp l‖ ^ 2) ≥ Real.log N := by
  rcases lt_or_gt_of_ne hα with h1 | h1
  · have hα0 : 0 < α := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hα2
    have hv : 1 / β = 2 - 1 / α := by linarith [hβα]
    have hinvα : 1 < 1 / α := (lt_div_iff₀ hα0).mpr (by simp [h1])
    have hinv2 : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
    have hpos : 0 < 1 / β := by linarith
    have hβpos : 0 < β := (one_div_pos).mp hpos
    have hβgt : 1 < β := (div_lt_one hβpos).mp (by linarith [hinvα])
    have hnorm' : ∑ l, ‖D.swap.amp l‖ ^ 2 = 1 := by
      show ∑ k, ‖D.fourier k‖ ^ 2 = 1
      exact D.norm_sq.trans hnorm
    have h := renyi_ur_eq31_of_gt D.swap hnorm' hβgt (by rw [add_comm]; exact hβα)
    simpa [DFTNormPair.swap, add_comm] using h
  · exact renyi_ur_eq31_of_gt D hnorm h1 hβα

/-! ### Saturation of Eq. (31) (localized states) -/

/-- **Saturation of Eq. (31)**: if all amplitude is concentrated at one site (`|a_l|² = δ_{l,l₀}`)
then `|ã_k|² = 1/N` is uniform and `H_α(ρ̃) + H_β(ρ) = ln N` for every `α ≠ 1`: states localized
in "position" (or, symmetrically, "momentum") space saturate the relation. -/
theorem renyi_entropy_uniform_add_delta {N : ℕ} [NeZero N] (l₀ : ZMod N)
    {α β : ℝ} (hα : α ≠ 1) (hβ : β ≠ 0) :
    renyiEntropy α (fun _k : ZMod N => 1 / (N : ℝ)) +
        renyiEntropy β (fun l : ZMod N => if l = l₀ then (1 : ℝ) else 0) =
      Real.log N := by
  have hN : (0 : ℝ) < N := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))
  have hcard : Fintype.card (ZMod N) = N := ZMod.card N
  have hsumF : ∑ k : ZMod N, (1 / (N : ℝ)) ^ α = N * (1 / (N : ℝ)) ^ α := by
    simp only [Finset.sum_const, Finset.card_univ, hcard, nsmul_eq_mul]
  have hsumA : ∑ l : ZMod N, (if l = l₀ then (1 : ℝ) else 0) ^ β = 1 := by
    rw [Finset.sum_eq_single l₀]
    · simp
    · intro l _ hl
      simp [hl, Real.zero_rpow hβ]
    · intro h
      exact absurd (Finset.mem_univ l₀) h
  simp only [renyiEntropy]
  rw [hsumF, hsumA, Real.log_one, mul_zero, add_zero]
  have hlog : Real.log (N * (1 / (N : ℝ)) ^ α) = (1 - α) * Real.log N := by
    rw [Real.log_mul (hN.ne') (by
      have := Real.rpow_pos_of_pos (one_div_pos.mpr hN) α
      positivity), Real.log_rpow (one_div_pos.mpr hN) α,
      Real.log_div (by norm_num : (1 : ℝ) ≠ 0) (hN.ne'), Real.log_one, zero_sub]
    ring
  rw [hlog, ← mul_assoc, div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hα)), one_mul]

/-- **Saturation of Eq. (31)** for a DFT pair localized in position space. -/
theorem renyi_ur_eq31_eq_of_localized {N : ℕ} [NeZero N] (D : DFTNormPair N) (l₀ : ZMod N)
    (hloc : ∀ l, ‖D.amp l‖ ^ 2 = if l = l₀ then 1 else 0)
    (hflat : ∀ k, ‖D.fourier k‖ ^ 2 = 1 / (N : ℝ))
    {α β : ℝ} (hα : α ≠ 1) (hβ : β ≠ 0) :
    renyiEntropy α (fun k => ‖D.fourier k‖ ^ 2) +
        renyiEntropy β (fun l => ‖D.amp l‖ ^ 2) = Real.log N := by
  have hF : (fun k => ‖D.fourier k‖ ^ 2) = fun _ => 1 / (N : ℝ) := funext hflat
  have hA : (fun l => ‖D.amp l‖ ^ 2) = fun l => if l = l₀ then 1 else 0 := funext hloc
  rw [hF, hA]
  exact renyi_entropy_uniform_add_delta l₀ hα hβ

/-! ### Section 1 (continued): the limit `α → 1` (Eq. 2) -/

theorem hasDerivAt_log_sum_rpow {p : ι → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    HasDerivAt (fun α : ℝ => Real.log (∑ k, p k ^ α)) (∑ k, p k * Real.log (p k)) 1 := by
  have hsum1 : ∑ k, p k ^ (1 : ℝ) = 1 := by
    calc ∑ k, p k ^ (1 : ℝ) = ∑ k, p k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact Real.rpow_one (p k)
      _ = 1 := hp1
  have hder : HasDerivAt (fun α : ℝ => ∑ k, p k ^ α) (∑ k, p k * Real.log (p k)) 1 := by
    refine HasDerivAt.fun_sum fun k _ => ?_
    rcases eq_or_ne (p k) 0 with hk | hk
    · simp only [hk, zero_mul]
      have h0 : HasDerivAt (fun α : ℝ => (0 : ℝ) ^ α) 0 1 := by
        refine HasDerivAt.congr_of_eventuallyEq (hasDerivAt_const (1 : ℝ) (0 : ℝ)) ?_
        filter_upwards [(isOpen_Ioi (a := (0 : ℝ))).mem_nhds (by norm_num)] with α hα
        exact Real.zero_rpow (ne_of_gt hα)
      exact h0
    · have hpos : 0 < p k := lt_of_le_of_ne (hp0 k) (Ne.symm hk)
      have hpow : (fun α : ℝ => p k ^ α) = fun α => Real.exp (Real.log (p k) * α) := by
        funext α
        rw [Real.rpow_def_of_pos hpos]
      have h := (Real.hasDerivAt_exp (Real.log (p k) * 1)).comp (1 : ℝ)
        ((hasDerivAt_id 1).const_mul (Real.log (p k)))
      rw [show Real.exp (Real.log (p k) * 1) = p k from by rw [mul_one, Real.exp_log hpos]] at h
      simp only [mul_one] at h
      have hgoal : HasDerivAt (fun α : ℝ => p k ^ α) (p k * Real.log (p k)) 1 := by
        rw [hpow]
        exact h
      exact hgoal
  have hder' := HasDerivAt.log hder (by simp only [hsum1]; exact one_ne_zero)
  simpa only [hsum1, div_one] using hder'

/-- **Eq. (2)**: for a probability vector, `H_α → H` as `α → 1` (`α ≠ 1`). -/
theorem renyiEntropy_tendsto_shannon {p : ι → ℝ} (hp0 : ∀ k, 0 ≤ p k) (hp1 : ∑ k, p k = 1) :
    Filter.Tendsto (fun α => renyiEntropy α p) (𝓝[≠] 1) (𝓝 (shannonEntropy p)) := by
  have hsum1 : ∑ k, p k ^ (1 : ℝ) = 1 := by
    calc ∑ k, p k ^ (1 : ℝ) = ∑ k, p k := by
          refine Finset.sum_congr rfl fun k _ => ?_
          exact Real.rpow_one (p k)
      _ = 1 := hp1
  have hf1 : Real.log (∑ k, p k ^ (1 : ℝ)) = 0 := by rw [hsum1, Real.log_one]
  have hder : HasDerivAt (fun α : ℝ => Real.log (∑ k, p k ^ α)) (∑ k, p k * Real.log (p k)) 1 :=
    hasDerivAt_log_sum_rpow hp0 hp1
  have hslope := hder.tendsto_slope
  have hent : (fun α => renyiEntropy α p) =
      fun α : ℝ => -(slope (fun α : ℝ => Real.log (∑ k, p k ^ α)) 1 α) := by
    funext α
    have hz : ∀ a : ℝ, a -ᵥ (0 : ℝ) = a := fun a => by simp
    simp only [renyiEntropy, slope, hf1, smul_eq_mul, hz]
    rw [one_div, show (1 : ℝ) - α = -(α - 1) from by ring, inv_neg, neg_mul]
  have hslope2 : Filter.Tendsto
      (fun α : ℝ => slope (fun α : ℝ => Real.log (∑ k, p k ^ α)) 1 α) (𝓝[≠] (1 : ℝ))
      (𝓝 (∑ k, p k * Real.log (p k))) := hslope
  have hslope' := hslope2.neg
  rw [← hent] at hslope'
  exact hslope'

/-! ### Section 8: symmetrized Rényi entropies (Eqs. 42–43) -/

/-- **Eqs. (42)–(43)**: symmetrized Rényi entropy `H_s = (H_α + H_β)/2` with
`α = 1/(1-s)`, `β = 1/(1+s)`. -/
def symmetrizedRenyi (s : ℝ) (p : ι → ℝ) : ℝ :=
  (renyiEntropy (1 / (1 - s)) p + renyiEntropy (1 / (1 + s)) p) / 2

theorem symmetrizedRenyi_symm (s : ℝ) (p : ι → ℝ) : symmetrizedRenyi (-s) p = symmetrizedRenyi s p := by
  unfold symmetrizedRenyi
  rw [show (1 : ℝ) / (1 - -s) = 1 / (1 + s) from by ring_nf,
    show (1 : ℝ) / (1 + -s) = 1 / (1 - s) from by ring_nf]
  ring

theorem symmetrized_exponents_conj {s : ℝ} (hs : s ≠ 1) (hs' : s ≠ -1) :
    1 / (1 / (1 - s)) + 1 / (1 / (1 + s)) = 2 := by
  have h1 : (1 : ℝ) - s ≠ 0 := sub_ne_zero.mpr (Ne.symm hs)
  have h1' : (1 : ℝ) + s ≠ 0 := by
    intro h
    apply hs'
    linarith
  have e1 : (1 : ℝ) / (1 / (1 - s)) = 1 - s := by field_simp [h1]
  have e2 : (1 : ℝ) / (1 / (1 + s)) = 1 + s := by field_simp [h1']
  rw [e1, e2]
  ring

/-- **Symmetrized form of Eq. (31)** (cf. Eq. (45)): for `-1 < s < 1`, `s ≠ 0`, the symmetrized
Rényi entropies of a normalized DFT pair satisfy `H_s(ρ̃) + H_s(ρ) ≥ ln N`. -/
theorem symmetrized_renyi_ur_eq31 {N : ℕ} [NeZero N] (D : DFTNormPair N)
    (hnorm : ∑ l, ‖D.amp l‖ ^ 2 = 1)
    {s : ℝ} (hs0 : -1 < s) (hs1 : s < 1) (hs : s ≠ 0) :
    symmetrizedRenyi s (fun k => ‖D.fourier k‖ ^ 2) +
        symmetrizedRenyi s (fun l => ‖D.amp l‖ ^ 2) ≥ Real.log N := by
  have hconj : 1 / (1 / (1 - s)) + 1 / (1 / (1 + s)) = 2 :=
    symmetrized_exponents_conj (by linarith) (by linarith)
  have hα : 1 / 2 < 1 / (1 - s) := (lt_div_iff₀ (by linarith : (0 : ℝ) < 1 - s)).mpr (by linarith)
  have hα1 : 1 / (1 - s) ≠ 1 := by
    intro h
    have h1 : (1 : ℝ) - s ≠ 0 := by linarith
    have h2 := (div_eq_one_iff_eq h1).mp h
    exact hs (by linarith)
  have hβ : 1 / 2 < 1 / (1 + s) := (lt_div_iff₀ (by linarith : (0 : ℝ) < 1 + s)).mpr (by linarith)
  have hβ1 : 1 / (1 + s) ≠ 1 := by
    intro h
    have h1 : (1 : ℝ) + s ≠ 0 := by linarith
    have h2 := (div_eq_one_iff_eq h1).mp h
    exact hs (by linarith)
  have h1 := renyi_ur_eq31 D hnorm hα hα1 hconj
  have h2 := renyi_ur_eq31 D hnorm hβ hβ1 (by rw [add_comm]; exact hconj)
  unfold symmetrizedRenyi
  linarith

/-! ### Section 6: Minkowski inequalities for mixtures (Eqs. 34–37) -/

/-- The discrete `ℓ^p`-quasi-norm `(∑_k f_k^p)^{1/p}` of a nonnegative function. -/
def lnorm (p : ℝ) (f : ι → ℝ) : ℝ := (∑ k, f k ^ p) ^ (1 / p)

theorem lnorm_nonneg {p : ℝ} {f : ι → ℝ} (hf : ∀ k, 0 ≤ f k) : 0 ≤ lnorm p f :=
  Real.rpow_nonneg (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hf k) p) (1 / p)

theorem lnorm_smul {p c : ℝ} (hp : 0 < p) (hc : 0 ≤ c) {f : ι → ℝ} (hf : ∀ k, 0 ≤ f k) :
    lnorm p (fun k => c * f k) = c * lnorm p f := by
  have hS : 0 ≤ ∑ k, f k ^ p := Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hf k) p
  change (∑ k, (c * f k) ^ p) ^ (1 / p) = c * (∑ k, f k ^ p) ^ (1 / p)
  have hsum : ∑ k, (c * f k) ^ p = c ^ p * ∑ k, f k ^ p := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ => Real.mul_rpow hc (hf k)
  rw [hsum, Real.mul_rpow (Real.rpow_nonneg hc p) hS, ← Real.rpow_mul hc,
    mul_one_div_cancel hp.ne', Real.rpow_one]

private theorem sum_pow_eq_zero_of_lnorm_zero {p : ℝ} {f : ι → ℝ} (_hp : 0 < p)
    (hf : ∀ k, 0 ≤ f k) (h : lnorm p f = 0) : ∀ k, f k = 0 := by
  intro k
  have h1 : ∑ k, f k ^ p = 0 :=
    ((Real.rpow_eq_zero_iff_of_nonneg (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hf k) p)).mp
      h).1
  have h2 : f k ^ p = 0 :=
    (Finset.sum_eq_zero_iff_of_nonneg fun j _ => Real.rpow_nonneg (hf j) p).mp h1 k
      (Finset.mem_univ k)
  exact ((Real.rpow_eq_zero_iff_of_nonneg (hf k)).mp h2).1

theorem rpow_convex_pointwise {p : ℝ} (hp : 1 ≤ p) (x y lam mu : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hlm : lam + mu = 1) :
    (lam * x + mu * y) ^ p ≤ lam * x ^ p + mu * y ^ p := by
  rcases convexOn_rpow hp with ⟨-, h2⟩
  simpa using h2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hlam hmu hlm

theorem rpow_concave_pointwise {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (x y lam mu : ℝ) (hx : 0 ≤ x)
    (hy : 0 ≤ y) (hlam : 0 ≤ lam) (hmu : 0 ≤ mu) (hlm : lam + mu = 1) :
    lam * x ^ p + mu * y ^ p ≤ (lam * x + mu * y) ^ p := by
  rcases Real.concaveOn_rpow hp0 hp1 with ⟨-, h2⟩
  simpa using h2 (Set.mem_Ici.mpr hx) (Set.mem_Ici.mpr hy) hlam hmu hlm

private theorem lnorm_add_pow_inv {p : ℝ} (hp : 0 < p) {f g : ι → ℝ}
    (h : 0 < lnorm p f + lnorm p g) :
    ((lnorm p f + lnorm p g) ^ p) ^ (1 / p) = lnorm p f + lnorm p g := by
  rw [← Real.rpow_mul h.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Minkowski inequality (Eqs. 34a, 35a)** for `p ≥ 1`: `‖f + g‖_p ≤ ‖f‖_p + ‖g‖_p`. -/
theorem lnorm_add_le_of_convex {p : ℝ} (hp : 0 < p) {f g : ι → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hg : ∀ k, 0 ≤ g k)
    (hcv : ∀ x y lam mu : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ lam → 0 ≤ mu → lam + mu = 1 →
      (lam * x + mu * y) ^ p ≤ lam * x ^ p + mu * y ^ p) :
    lnorm p (fun k => f k + g k) ≤ lnorm p f + lnorm p g := by
  have hA : 0 ≤ lnorm p f := lnorm_nonneg hf
  have hB : 0 ≤ lnorm p g := lnorm_nonneg hg
  rcases hA.eq_or_lt with hA0 | hApos
  · have hsum : ∑ k, (f k + g k) ^ p = ∑ k, g k ^ p := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_pow_eq_zero_of_lnorm_zero hp hf hA0.symm k, zero_add]
    refine le_of_eq ?_
    show (∑ k, (f k + g k) ^ p) ^ (1 / p) = lnorm p f + lnorm p g
    rw [hsum, ← hA0, zero_add]
    rfl
  rcases hB.eq_or_lt with hB0 | hBpos
  · have hsum : ∑ k, (f k + g k) ^ p = ∑ k, f k ^ p := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_pow_eq_zero_of_lnorm_zero hp hg hB0.symm k, add_zero]
    refine le_of_eq ?_
    show (∑ k, (f k + g k) ^ p) ^ (1 / p) = lnorm p f + lnorm p g
    rw [hsum, ← hB0, add_zero]
    rfl
  have hAB : 0 < lnorm p f + lnorm p g := add_pos hApos hBpos
  have hdecomp : ∀ k, (f k + g k) / (lnorm p f + lnorm p g) =
      lnorm p f / (lnorm p f + lnorm p g) * (f k / lnorm p f) +
        lnorm p g / (lnorm p f + lnorm p g) * (g k / lnorm p g) := by
    intro k
    field_simp [hApos.ne', hBpos.ne', hAB.ne']
  have hsumf : ∑ k, (f k / lnorm p f) ^ p = 1 := by
    rw [show (∑ k, (f k / lnorm p f) ^ p) = ∑ k, f k ^ p / (lnorm p f) ^ p from
        Finset.sum_congr rfl fun k _ => Real.div_rpow (hf k) hApos.le p, ← Finset.sum_div]
    have hApow : (∑ k, f k ^ p) = (lnorm p f) ^ p := by
      show (∑ k, f k ^ p) = ((∑ k, f k ^ p) ^ (1 / p)) ^ p
      rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hf k) p),
        one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [hApow]
    exact div_self (Real.rpow_pos_of_pos hApos p).ne'
  have hsumg : ∑ k, (g k / lnorm p g) ^ p = 1 := by
    rw [show (∑ k, (g k / lnorm p g) ^ p) = ∑ k, g k ^ p / (lnorm p g) ^ p from
        Finset.sum_congr rfl fun k _ => Real.div_rpow (hg k) hBpos.le p, ← Finset.sum_div]
    have hBpow : (∑ k, g k ^ p) = (lnorm p g) ^ p := by
      show (∑ k, g k ^ p) = ((∑ k, g k ^ p) ^ (1 / p)) ^ p
      rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hg k) p),
        one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [hBpow]
    exact div_self (Real.rpow_pos_of_pos hBpos p).ne'
  have hwm : lnorm p f / (lnorm p f + lnorm p g) + lnorm p g / (lnorm p f + lnorm p g) = 1 :=
    (add_div _ _ _).symm |>.trans (div_self hAB.ne')
  have h1 : ∑ k, ((f k + g k) / (lnorm p f + lnorm p g)) ^ p ≤ 1 := by
    calc ∑ k, ((f k + g k) / (lnorm p f + lnorm p g)) ^ p
        = ∑ k, (lnorm p f / (lnorm p f + lnorm p g) * (f k / lnorm p f) +
            lnorm p g / (lnorm p f + lnorm p g) * (g k / lnorm p g)) ^ p := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hdecomp k]
      _ ≤ ∑ k, (lnorm p f / (lnorm p f + lnorm p g) * (f k / lnorm p f) ^ p +
            lnorm p g / (lnorm p f + lnorm p g) * (g k / lnorm p g) ^ p) := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact hcv _ _ _ _ (div_nonneg (hf k) hApos.le) (div_nonneg (hg k) hBpos.le)
            (div_nonneg hApos.le hAB.le) (div_nonneg hBpos.le hAB.le) hwm
      _ = lnorm p f / (lnorm p f + lnorm p g) * (∑ k, (f k / lnorm p f) ^ p) +
            lnorm p g / (lnorm p f + lnorm p g) * (∑ k, (g k / lnorm p g) ^ p) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ = 1 := by rw [hsumf, hsumg, mul_one, mul_one, hwm]
  have h2 : ∑ k, (f k + g k) ^ p =
      (lnorm p f + lnorm p g) ^ p * ∑ k, ((f k + g k) / (lnorm p f + lnorm p g)) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← @Real.mul_rpow _ _ p hAB.le (div_nonneg (add_nonneg (hf k) (hg k)) hAB.le)]
    congr 1
    field_simp [hAB.ne']
  have key : ∑ k, (f k + g k) ^ p ≤ (lnorm p f + lnorm p g) ^ p := by
    rw [h2]
    calc (lnorm p f + lnorm p g) ^ p * ∑ k, ((f k + g k) / (lnorm p f + lnorm p g)) ^ p
        ≤ (lnorm p f + lnorm p g) ^ p * 1 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hAB.le p)
      _ = (lnorm p f + lnorm p g) ^ p := mul_one _
  have hfin := Real.rpow_le_rpow
    (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (add_nonneg (hf k) (hg k)) p) key
    ((one_div_pos.mpr hp).le)
  rw [lnorm_add_pow_inv hp hAB] at hfin
  exact hfin

/-- **Reverse Minkowski inequality (Eqs. 34b, 35b)** for `0 < p ≤ 1`:
`‖f‖_p + ‖g‖_p ≤ ‖f + g‖_p`. -/
theorem lnorm_add_ge_of_concave {p : ℝ} (hp : 0 < p) {f g : ι → ℝ} (hf : ∀ k, 0 ≤ f k)
    (hg : ∀ k, 0 ≤ g k)
    (hcv : ∀ x y lam mu : ℝ, 0 ≤ x → 0 ≤ y → 0 ≤ lam → 0 ≤ mu → lam + mu = 1 →
      lam * x ^ p + mu * y ^ p ≤ (lam * x + mu * y) ^ p) :
    lnorm p f + lnorm p g ≤ lnorm p (fun k => f k + g k) := by
  have hA : 0 ≤ lnorm p f := lnorm_nonneg hf
  have hB : 0 ≤ lnorm p g := lnorm_nonneg hg
  rcases hA.eq_or_lt with hA0 | hApos
  · have hsum : ∑ k, (f k + g k) ^ p = ∑ k, g k ^ p := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_pow_eq_zero_of_lnorm_zero hp hf hA0.symm k, zero_add]
    refine le_of_eq ?_
    show lnorm p f + lnorm p g = (∑ k, (f k + g k) ^ p) ^ (1 / p)
    rw [hsum, ← hA0, zero_add]
    rfl
  rcases hB.eq_or_lt with hB0 | hBpos
  · have hsum : ∑ k, (f k + g k) ^ p = ∑ k, f k ^ p := by
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [sum_pow_eq_zero_of_lnorm_zero hp hg hB0.symm k, add_zero]
    refine le_of_eq ?_
    show lnorm p f + lnorm p g = (∑ k, (f k + g k) ^ p) ^ (1 / p)
    rw [hsum, ← hB0, add_zero]
    rfl
  have hAB : 0 < lnorm p f + lnorm p g := add_pos hApos hBpos
  have hdecomp : ∀ k, (f k + g k) / (lnorm p f + lnorm p g) =
      lnorm p f / (lnorm p f + lnorm p g) * (f k / lnorm p f) +
        lnorm p g / (lnorm p f + lnorm p g) * (g k / lnorm p g) := by
    intro k
    field_simp [hApos.ne', hBpos.ne', hAB.ne']
  have hsumf : ∑ k, (f k / lnorm p f) ^ p = 1 := by
    rw [show (∑ k, (f k / lnorm p f) ^ p) = ∑ k, f k ^ p / (lnorm p f) ^ p from
        Finset.sum_congr rfl fun k _ => Real.div_rpow (hf k) hApos.le p, ← Finset.sum_div]
    have hApow : (∑ k, f k ^ p) = (lnorm p f) ^ p := by
      show (∑ k, f k ^ p) = ((∑ k, f k ^ p) ^ (1 / p)) ^ p
      rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hf k) p),
        one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [hApow]
    exact div_self (Real.rpow_pos_of_pos hApos p).ne'
  have hsumg : ∑ k, (g k / lnorm p g) ^ p = 1 := by
    rw [show (∑ k, (g k / lnorm p g) ^ p) = ∑ k, g k ^ p / (lnorm p g) ^ p from
        Finset.sum_congr rfl fun k _ => Real.div_rpow (hg k) hBpos.le p, ← Finset.sum_div]
    have hBpow : (∑ k, g k ^ p) = (lnorm p g) ^ p := by
      show (∑ k, g k ^ p) = ((∑ k, g k ^ p) ^ (1 / p)) ^ p
      rw [← Real.rpow_mul (Finset.sum_nonneg fun k _ => Real.rpow_nonneg (hg k) p),
        one_div_mul_cancel hp.ne', Real.rpow_one]
    rw [hBpow]
    exact div_self (Real.rpow_pos_of_pos hBpos p).ne'
  have hwm : lnorm p f / (lnorm p f + lnorm p g) + lnorm p g / (lnorm p f + lnorm p g) = 1 :=
    (add_div _ _ _).symm |>.trans (div_self hAB.ne')
  have h1 : 1 ≤ ∑ k, ((f k + g k) / (lnorm p f + lnorm p g)) ^ p := by
    calc (1 : ℝ) = lnorm p f / (lnorm p f + lnorm p g) * (∑ k, (f k / lnorm p f) ^ p) +
            lnorm p g / (lnorm p f + lnorm p g) * (∑ k, (g k / lnorm p g) ^ p) := by
          rw [hsumf, hsumg, mul_one, mul_one, hwm]
      _ = ∑ k, (lnorm p f / (lnorm p f + lnorm p g) * (f k / lnorm p f) ^ p +
            lnorm p g / (lnorm p f + lnorm p g) * (g k / lnorm p g) ^ p) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ ∑ k, (lnorm p f / (lnorm p f + lnorm p g) * (f k / lnorm p f) +
            lnorm p g / (lnorm p f + lnorm p g) * (g k / lnorm p g)) ^ p := by
          refine Finset.sum_le_sum fun k _ => ?_
          exact hcv _ _ _ _ (div_nonneg (hf k) hApos.le) (div_nonneg (hg k) hBpos.le)
            (div_nonneg hApos.le hAB.le) (div_nonneg hBpos.le hAB.le) hwm
      _ = ∑ k, ((f k + g k) / (lnorm p f + lnorm p g)) ^ p := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [hdecomp k]
  have h2 : ∑ k, (f k + g k) ^ p =
      (lnorm p f + lnorm p g) ^ p * ∑ k, ((f k + g k) / (lnorm p f + lnorm p g)) ^ p := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [← @Real.mul_rpow _ _ p hAB.le (div_nonneg (add_nonneg (hf k) (hg k)) hAB.le)]
    congr 1
    field_simp [hAB.ne']
  have key : (lnorm p f + lnorm p g) ^ p ≤ ∑ k, (f k + g k) ^ p := by
    rw [h2]
    calc (lnorm p f + lnorm p g) ^ p = (lnorm p f + lnorm p g) ^ p * 1 := (mul_one _).symm
      _ ≤ (lnorm p f + lnorm p g) ^ p *
            ∑ k, ((f k + g k) / (lnorm p f + lnorm p g)) ^ p :=
            mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hAB.le p)
  have hfin := Real.rpow_le_rpow (Real.rpow_nonneg hAB.le p) key ((one_div_pos.mpr hp).le)
  rw [lnorm_add_pow_inv hp hAB] at hfin
  exact hfin

/-! ### Section 6: mixed states (Eqs. 34–37 → Eq. 31 for mixtures) -/

theorem fourier_exists_pos {N : ℕ} [NeZero N] (D : DFTNormPair N)
    (hnorm : ∑ l, ‖D.amp l‖ ^ 2 = 1) :
    ∃ k, 0 < ‖D.fourier k‖ ^ 2 := by
  have hF2 : ∑ k, ‖D.fourier k‖ ^ 2 = 1 := D.norm_sq.trans hnorm
  obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero (by rw [hF2]; exact one_ne_zero)
  exact ⟨k, lt_of_le_of_ne (sq_nonneg _) (Ne.symm hk)⟩

/-- **Section VI (Eqs. 34–37), discrete form, `α > 1`**: for two normalized DFT pairs `D₁`, `D₂`
and weights `lam, 1 - lam ≥ 0`, the mixtures `lamρ̃₁ + (1-lam)ρ̃₂`, `lamρ₁ + (1-lam)ρ₂` (the measurement
distributions of the mixed state `lam|ψ₁⟩⟨ψ₁| + (1-lam)|ψ₂⟩⟨ψ₂|`) satisfy
`H_α(lamρ̃₁ + (1-lam)ρ̃₂) + H_β(lamρ₁ + (1-lam)ρ₂) ≥ ln N`: the Minkowski inequality (34a) is applied
to the `α`-norms, the reverse Minkowski inequality (34b) to the `β`-norms, and the pure-state
bound to each component. -/
theorem renyi_ur_eq31_mixed_of_gt {N : ℕ} [NeZero N] (D₁ D₂ : DFTNormPair N)
    (hn1 : ∑ l, ‖D₁.amp l‖ ^ 2 = 1) (hn2 : ∑ l, ‖D₂.amp l‖ ^ 2 = 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {α β : ℝ} (hα : 1 < α) (hβα : 1 / α + 1 / β = 2) :
    renyiEntropy α (fun k => lam * ‖D₁.fourier k‖ ^ 2 + (1 - lam) * ‖D₂.fourier k‖ ^ 2) +
        renyiEntropy β (fun l => lam * ‖D₁.amp l‖ ^ 2 + (1 - lam) * ‖D₂.amp l‖ ^ 2) ≥
      Real.log N := by
  have hmu : 0 ≤ 1 - lam := by linarith
  have hβpos : 0 < β := conj_beta_pos hα hβα
  have hβ1 : β ≤ 1 := conj_beta_le_one hα hβα
  have hβ0 : β ≠ 0 := conj_beta_ne_zero hα hβα
  set P₁ : ZMod N → ℝ := fun k => ‖D₁.fourier k‖ ^ 2 with hP₁
  set P₂ : ZMod N → ℝ := fun k => ‖D₂.fourier k‖ ^ 2 with hP₂
  set Q₁ : ZMod N → ℝ := fun l => ‖D₁.amp l‖ ^ 2 with hQ₁
  set Q₂ : ZMod N → ℝ := fun l => ‖D₂.amp l‖ ^ 2 with hQ₂
  have hP₁0 : ∀ k, 0 ≤ P₁ k := fun k => sq_nonneg _
  have hP₂0 : ∀ k, 0 ≤ P₂ k := fun k => sq_nonneg _
  have hQ₁0 : ∀ l, 0 ≤ Q₁ l := fun l => sq_nonneg _
  have hQ₂0 : ∀ l, 0 ≤ Q₂ l := fun l => sq_nonneg _
  have hPm : ∀ k, 0 ≤ lam * P₁ k + (1 - lam) * P₂ k := fun k =>
    add_nonneg (mul_nonneg hlam0 (hP₁0 k)) (mul_nonneg hmu (hP₂0 k))
  have hQm : ∀ l, 0 ≤ lam * Q₁ l + (1 - lam) * Q₂ l := fun l =>
    add_nonneg (mul_nonneg hlam0 (hQ₁0 l)) (mul_nonneg hmu (hQ₂0 l))
  have hQ1 : ∑ l, (lam * Q₁ l + (1 - lam) * Q₂ l) = 1 := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hn1, hn2]
    ring
  have hS : 0 < ∑ k, (lam * P₁ k + (1 - lam) * P₂ k) ^ α := by
    have hpos : ∃ k, 0 < lam * P₁ k + (1 - lam) * P₂ k := by
      rcases eq_or_lt_of_le hlam0 with hlam | hlam
      · obtain ⟨k, hk⟩ := fourier_exists_pos D₂ hn2
        exact ⟨k, by rw [← hlam]; positivity⟩
      · obtain ⟨k, hk⟩ := fourier_exists_pos D₁ hn1
        exact ⟨k, by positivity⟩
    obtain ⟨k, hk⟩ := hpos
    exact Finset.sum_pos' (fun k _ => Real.rpow_nonneg (hPm k) α)
      ⟨k, Finset.mem_univ k, Real.rpow_pos_of_pos hk α⟩
  have hN : 1 ≤ (N : ℝ) :=
    (Nat.one_le_cast (α := ℝ)).mpr (Nat.one_le_iff_ne_zero.mpr (NeZero.ne N))
  refine renyi_entropy_ge_log_of_norm_bound hα hβα hQm hQ1 hN hS ?_
  have hC0 : 0 ≤ (N : ℝ) ^ (1 / (2 * α) - 1 / (2 * β)) := Real.rpow_nonneg (Nat.cast_nonneg N) _
  -- (34a): Minkowski for the `α`-norms
  have h1 : (∑ k, (lam * P₁ k + (1 - lam) * P₂ k) ^ α) ^ (1 / α) ≤
      lam * lnorm α P₁ + (1 - lam) * lnorm α P₂ := by
    have h := lnorm_add_le_of_convex (p := α) (by linarith) (f := fun k => lam * P₁ k)
      (g := fun k => (1 - lam) * P₂ k) (fun k => mul_nonneg hlam0 (hP₁0 k))
      (fun k => mul_nonneg hmu (hP₂0 k)) (rpow_convex_pointwise hα.le)
    rw [lnorm_smul (by linarith) hlam0 hP₁0, lnorm_smul (by linarith) hmu hP₂0] at h
    exact h
  -- pure-state bound for each component
  have hb1 : lnorm α P₁ ≤ (N : ℝ) ^ (1 / (2 * α) - 1 / (2 * β)) * lnorm β Q₁ := by
    unfold lnorm
    rw [show (∑ k, P₁ k ^ α) = ∑ k, ‖D₁.fourier k‖ ^ (2 * α) from
        Finset.sum_congr rfl fun k _ => abs_sq_rpow _ (Complex.norm_nonneg _) α,
      show (∑ l, Q₁ l ^ β) = ∑ l, ‖D₁.amp l‖ ^ (2 * β) from
        Finset.sum_congr rfl fun l _ => abs_sq_rpow _ (Complex.norm_nonneg _) β]
    exact norm_bound_sq_of_hy D₁.hy hα hβ0 hβα
  have hb2 : lnorm α P₂ ≤ (N : ℝ) ^ (1 / (2 * α) - 1 / (2 * β)) * lnorm β Q₂ := by
    unfold lnorm
    rw [show (∑ k, P₂ k ^ α) = ∑ k, ‖D₂.fourier k‖ ^ (2 * α) from
        Finset.sum_congr rfl fun k _ => abs_sq_rpow _ (Complex.norm_nonneg _) α,
      show (∑ l, Q₂ l ^ β) = ∑ l, ‖D₂.amp l‖ ^ (2 * β) from
        Finset.sum_congr rfl fun l _ => abs_sq_rpow _ (Complex.norm_nonneg _) β]
    exact norm_bound_sq_of_hy D₂.hy hα hβ0 hβα
  -- (34b): reverse Minkowski for the `β`-norms
  have hc : lam * lnorm β Q₁ + (1 - lam) * lnorm β Q₂ ≤
      lnorm β (fun l => lam * Q₁ l + (1 - lam) * Q₂ l) := by
    rw [← lnorm_smul (by linarith) hlam0 hQ₁0, ← lnorm_smul (by linarith) hmu hQ₂0]
    exact lnorm_add_ge_of_concave (p := β) (by linarith) (fun k => mul_nonneg hlam0 (hQ₁0 k))
      (fun k => mul_nonneg hmu (hQ₂0 k)) (rpow_concave_pointwise hβpos.le hβ1)
  show (∑ k, (lam * P₁ k + (1 - lam) * P₂ k) ^ α) ^ (1 / α) ≤ _
  calc (∑ k, (lam * P₁ k + (1 - lam) * P₂ k) ^ α) ^ (1 / α)
      ≤ lam * ((N : ℝ) ^ (1 / (2 * α) - 1 / (2 * β)) * lnorm β Q₁) +
          (1 - lam) * ((N : ℝ) ^ (1 / (2 * α) - 1 / (2 * β)) * lnorm β Q₂) :=
        h1.trans (add_le_add (mul_le_mul_of_nonneg_left hb1 hlam0) (mul_le_mul_of_nonneg_left hb2 hmu))
    _ = (N : ℝ) ^ (1 / (2 * α) - 1 / (2 * β)) * (lam * lnorm β Q₁ + (1 - lam) * lnorm β Q₂) := by ring
    _ ≤ (N : ℝ) ^ (1 / (2 * α) - 1 / (2 * β)) *
          (∑ l, (lam * Q₁ l + (1 - lam) * Q₂ l) ^ β) ^ (1 / β) :=
      mul_le_mul_of_nonneg_left hc hC0

/-- **Section VI (Eqs. 34–37)**: the mixture bound for every admissible `α ≠ 1`
(`1/2 < α`), the case `α < 1` being obtained from the inverse transforms. -/
theorem renyi_ur_eq31_mixed {N : ℕ} [NeZero N] (D₁ D₂ : DFTNormPair N)
    (hn1 : ∑ l, ‖D₁.amp l‖ ^ 2 = 1) (hn2 : ∑ l, ‖D₂.amp l‖ ^ 2 = 1)
    {lam : ℝ} (hlam0 : 0 ≤ lam) (hlam1 : lam ≤ 1)
    {α β : ℝ} (hα2 : 1 / 2 < α) (hα : α ≠ 1) (hβα : 1 / α + 1 / β = 2) :
    renyiEntropy α (fun k => lam * ‖D₁.fourier k‖ ^ 2 + (1 - lam) * ‖D₂.fourier k‖ ^ 2) +
        renyiEntropy β (fun l => lam * ‖D₁.amp l‖ ^ 2 + (1 - lam) * ‖D₂.amp l‖ ^ 2) ≥
      Real.log N := by
  rcases lt_or_gt_of_ne hα with h1 | h1
  · have hα0 : 0 < α := lt_trans (by norm_num : (0 : ℝ) < 1 / 2) hα2
    have hv : 1 / β = 2 - 1 / α := by linarith [hβα]
    have hinvα : 1 < 1 / α := (lt_div_iff₀ hα0).mpr (by simp [h1])
    have hinv2 : 1 / α < 2 := (div_lt_iff₀ hα0).mpr (by linarith)
    have hpos : 0 < 1 / β := by linarith
    have hβpos : 0 < β := (one_div_pos).mp hpos
    have hβgt : 1 < β := (div_lt_one hβpos).mp (by linarith [hinvα])
    have hn1' : ∑ l, ‖D₁.swap.amp l‖ ^ 2 = 1 := by
      show ∑ k, ‖D₁.fourier k‖ ^ 2 = 1
      exact D₁.norm_sq.trans hn1
    have hn2' : ∑ l, ‖D₂.swap.amp l‖ ^ 2 = 1 := by
      show ∑ k, ‖D₂.fourier k‖ ^ 2 = 1
      exact D₂.norm_sq.trans hn2
    have h := renyi_ur_eq31_mixed_of_gt D₁.swap D₂.swap hn1' hn2' hlam0 hlam1 hβgt
      (by rw [add_comm]; exact hβα)
    simpa [DFTNormPair.swap, add_comm] using h
  · exact renyi_ur_eq31_mixed_of_gt D₁ D₂ hn1 hn2 hlam0 hlam1 h1 hβα

end QatlibQuantumInformation.Papers.RenyiEUR06

end
