module

public import Mathlib.Tactic.LinearCombination
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import QatlibQuantumInformation.Papers.GaussGeomQD11.CovarianceForm

@[expose] public section

/-!
# Gaussian geometric discord of squeezed thermal states (Sec. 3)

Formalization of the minimisation of Eq. (11) for two-mode squeezed thermal states (`d = ±c`) and
of the asymptotic families of Sec. 3 of Gerardo Adesso, Davide Girolami, *Gaussian geometric
discord*, `arXiv:1110.2532v1` (Int. J. Quantum Inf. 9, 1773 (2011)).

Writing the integrand of Eq. (11) as `F = φ/(mψ) + 1/√(PQ) − 4/ψ` with
`φ = √((bλ + m)(b + λm)/λ)`, `ψ = √(AB/λ)`, `P = ab − c²`, `Q = ab − d²`, one has
`φ ≥ b + m` and `ψ ≥ √(PQ) + am`, hence `F ≥ 1/√(PQ) + (b − 3m)/(mψ)`. For `m ≥ b/3` the last
term decreases with `ψ`, which reduces the problem to the one-dimensional function
`g(m) = (b − 3m)/(m(ab − c² + am))` of the `λ = 1` seed state; `g(m) − g(m*) = (m − m*)²s/(…)`
with `m* = (ab + √(ab)√(4ab − 3c²))/(3a)` and `s = √(ab)√(4ab − 3c²)`.

## Main results
1. `ggdF_eq`, `ggdPhi_ge`, `ggdPsi_ge`, `ggdF_lower`, `ggdF_nonneg`: the rewriting of Eq. (11)
   and nonnegativity of the integrand on the physical domain.
2. `ggdG_sub`, `ggdF_eq12`, `ggdF_sts_ge`: `g` has its unique minimum at `m*` and
   `Eq. (12) ≤ F(m, λ)` for all `m > 0`, `λ > 0`; `ggdEq12_inf_pos`: the infimum over `m > 0`
   equals Eq. (12).
3. `ggdSts_eq`: over the admissible domain `m ≥ 1` (Eq. (10)) the GGD equals Eq. (12) when
   `1 ≤ m*`, and is attained at the boundary `m = 1` otherwise (see the errata).
4. `ggdMstar_printed_counterexample`, `ggdSts_swap_asymmetry`: counterexamples for the errata.
5. `ggdFam13_tendsto`, `ggdFam18_tendsto`: `D_G → 0` along the families (13) and (18).
6. `ggdMstar_family13`, `ggdMstar_family14`: `m* ≥ 1` for the families (13) and (14), so Eq. (12)
   applies to them despite the erratum.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.GaussGeomQD11

open scoped BigOperators Matrix
open Filter

/-- `φ = √((bλ + m)(b + λm)/λ)`, the numerator square root of Eq. (11). -/
def ggdPhi (b m lam : ℝ) : ℝ := Real.sqrt ((b * lam + m) * (b + lam * m) / lam)

/-- `ψ = √(AB/λ)` with `A`, `B` of Eq. (11). -/
def ggdPsi (a b c d m lam : ℝ) : ℝ := Real.sqrt (ggdA a b c m lam * ggdB a b d m lam / lam)

theorem ggd_ab_pos {a b c : ℝ} (hP : 0 < a * b - c ^ 2) : 0 < a * b :=
  lt_of_lt_of_le hP (by nlinarith [sq_nonneg c])

theorem ggd_h4 {a b c : ℝ} (hP : 0 < a * b - c ^ 2) : 0 < 4 * a * b - 3 * c ^ 2 := by
  nlinarith [sq_nonneg c]

theorem ggdA_pos {a b c m lam : ℝ} (ha : 0 < a) (hP : 0 < a * b - c ^ 2) (hm : 0 < m)
    (hlam : 0 < lam) : 0 < ggdA a b c m lam := by
  rw [ggdA]; nlinarith [mul_pos ha (mul_pos hlam hm)]

theorem ggdB_pos {a b d m lam : ℝ} (ha : 0 < a) (hQ : 0 < a * b - d ^ 2) (hm : 0 < m)
    (hlam : 0 < lam) : 0 < ggdB a b d m lam := by
  rw [ggdB]; nlinarith [mul_pos hlam hQ, mul_pos ha hm]

theorem ggdPsi_pos {a b c d m lam : ℝ} (hA : 0 < ggdA a b c m lam) (hB : 0 < ggdB a b d m lam)
    (hlam : 0 < lam) : 0 < ggdPsi a b c d m lam := by
  rw [ggdPsi]; positivity

/-- Rewriting of the integrand of Eq. (11) on the physical domain. -/
theorem ggdF_eq (a b c d m lam : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2)
    (hQ : 0 < a * b - d ^ 2) (hm : 0 < m) (hlam : 0 < lam) :
    ggdF a b c d m lam = ggdPhi b m lam / (m * ggdPsi a b c d m lam)
      + 1 / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) - 4 / ggdPsi a b c d m lam := by
  have hA := ggdA_pos ha hP hm hlam
  have hB := ggdB_pos ha hQ hm hlam
  have hpsi := ggdPsi_pos hA hB hlam
  have hY : 0 < (b * lam + m) * (b + lam * m) / lam := by positivity
  have hfirst : 1 / Real.sqrt (m ^ 2 * ggdA a b c m lam * ggdB a b d m lam /
      ((b * lam + m) * (b + lam * m))) = ggdPhi b m lam / (m * ggdPsi a b c d m lam) := by
    have e : m ^ 2 * ggdA a b c m lam * ggdB a b d m lam / ((b * lam + m) * (b + lam * m)) =
        m ^ 2 * (ggdA a b c m lam * ggdB a b d m lam / lam) /
          ((b * lam + m) * (b + lam * m) / lam) := by
      field_simp
    have hX : 0 ≤ ggdA a b c m lam * ggdB a b d m lam / lam := by positivity
    rw [e, Real.sqrt_div (mul_nonneg (sq_nonneg m) hX), Real.sqrt_mul (sq_nonneg m),
      Real.sqrt_sq hm.le, ggdPhi, ggdPsi]
    field_simp
  have hthird : 4 / Real.sqrt (ggdA a b c m lam * ggdB a b d m lam / lam) = 4 / ggdPsi a b c d m lam := by
    rw [ggdPsi]
  rw [ggdF, hfirst, hthird]
  ring

/-- `φ ≥ b + m`. -/
theorem ggdPhi_ge (b m lam : ℝ) (hb : 0 ≤ b) (hm : 0 ≤ m) (hlam : 0 < lam) :
    b + m ≤ ggdPhi b m lam := by
  have h : 0 ≤ b * m * (lam - 1) ^ 2 := mul_nonneg (mul_nonneg hb hm) (sq_nonneg _)
  have hr : 0 ≤ (b * lam + m) * (b + lam * m) / lam := by positivity
  rw [ggdPhi, Real.le_sqrt (add_nonneg hb hm) hr]
  field_simp
  nlinarith

/-- AM–GM: `2√(xy) ≤ x + y` for `x, y ≥ 0`. -/
theorem ggd_two_mul_sqrt_le (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) : 2 * Real.sqrt (x * y) ≤ x + y := by
  rw [Real.sqrt_mul hx]
  nlinarith [sq_nonneg (Real.sqrt x - Real.sqrt y), Real.sq_sqrt hx, Real.sq_sqrt hy]

/-- Cauchy–Schwarz form: `√(PQ) + √(XY) ≤ √((P + X)(Q + Y))` for nonnegative arguments. -/
theorem ggd_sqrt_add_sqrt_le (P Q X Y : ℝ) (hP : 0 ≤ P) (hQ : 0 ≤ Q) (hX : 0 ≤ X) (hY : 0 ≤ Y) :
    Real.sqrt (P * Q) + Real.sqrt (X * Y) ≤ Real.sqrt ((P + X) * (Q + Y)) := by
  have hnonneg : 0 ≤ Real.sqrt (P * Q) + Real.sqrt (X * Y) :=
    add_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hr : 0 ≤ (P + X) * (Q + Y) := mul_nonneg (add_nonneg hP hX) (add_nonneg hQ hY)
  rw [Real.le_sqrt hnonneg hr]
  have hs : Real.sqrt (P * Q) * Real.sqrt (X * Y) = Real.sqrt (P * Y * (X * Q)) := by
    rw [← Real.sqrt_mul (mul_nonneg hP hQ)]
    congr 1
    ring
  have ham := ggd_two_mul_sqrt_le (P * Y) (X * Q) (mul_nonneg hP hY) (mul_nonneg hX hQ)
  nlinarith [Real.sq_sqrt (mul_nonneg hP hQ), Real.sq_sqrt (mul_nonneg hX hY), hs, ham]

/-- `ψ ≥ √(PQ) + am`, where `P = ab − c²`, `Q = ab − d²`. -/
theorem ggdPsi_ge (a b c d m lam : ℝ) (ha : 0 ≤ a) (hm : 0 ≤ m) (hlam : 0 < lam)
    (hP : 0 ≤ a * b - c ^ 2) (hQ : 0 ≤ a * b - d ^ 2) :
    Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) + a * m ≤ ggdPsi a b c d m lam := by
  have hXY : Real.sqrt ((a * lam * m) * (a * m / lam)) = a * m := by
    have e : a * lam * m * (a * m / lam) = (a * m) ^ 2 := by
      field_simp
    rw [e, Real.sqrt_sq (mul_nonneg ha hm)]
  have e2 : (a * b - c ^ 2 + a * lam * m) * (a * b - d ^ 2 + a * m / lam) =
      ggdA a b c m lam * ggdB a b d m lam / lam := by
    unfold ggdA ggdB
    field_simp
    ring
  rw [ggdPsi, ← e2]
  calc Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) + a * m
      = Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) + Real.sqrt ((a * lam * m) * (a * m / lam)) := by
        rw [hXY]
    _ ≤ Real.sqrt ((a * b - c ^ 2 + a * lam * m) * (a * b - d ^ 2 + a * m / lam)) :=
      ggd_sqrt_add_sqrt_le _ _ _ _ hP hQ (mul_nonneg (mul_nonneg ha hlam.le) hm)
        (div_nonneg (mul_nonneg ha hm) hlam.le)

/-- Lower bound `F ≥ 1/√(PQ) + (b − 3m)/(mψ)`. -/
theorem ggdF_lower (a b c d m lam : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2)
    (hQ : 0 < a * b - d ^ 2) (hm : 0 < m) (hlam : 0 < lam) :
    1 / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) + (b - 3 * m) / (m * ggdPsi a b c d m lam)
      ≤ ggdF a b c d m lam := by
  have hpsi := ggdPsi_pos (ggdA_pos ha hP hm hlam) (ggdB_pos ha hQ hm hlam) hlam
  have key : ggdPhi b m lam / (m * ggdPsi a b c d m lam) - 4 / ggdPsi a b c d m lam
      - (b - 3 * m) / (m * ggdPsi a b c d m lam) = (ggdPhi b m lam - (b + m)) / (m * ggdPsi a b c d m lam) := by
    field_simp
    ring
  have hnon : 0 ≤ (ggdPhi b m lam - (b + m)) / (m * ggdPsi a b c d m lam) :=
    div_nonneg (sub_nonneg.2 (ggdPhi_ge b m lam hb.le hm.le hlam)) (mul_pos hm hpsi).le
  rw [ggdF_eq a b c d m lam ha hb hP hQ hm hlam]
  linarith [key, hnon]

/-- `√((ab − c²)(ab − d²)) ≤ ab`. -/
theorem ggd_sqrtPQ_le (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hd : 0 ≤ a * b - d ^ 2) : Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) ≤ a * b := by
  rw [Real.sqrt_le_iff]
  refine ⟨mul_nonneg ha hb, ?_⟩
  nlinarith [mul_le_mul_of_nonneg_left hd (sq_nonneg c), mul_nonneg (mul_nonneg ha hb) (sq_nonneg d)]

/-- Nonnegativity of the integrand of Eq. (11) on the physical domain. -/
theorem ggdF_nonneg (a b c d m lam : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2)
    (hQ : 0 < a * b - d ^ 2) (hm : 0 < m) (hlam : 0 < lam) : 0 ≤ ggdF a b c d m lam := by
  have hpsi := ggdPsi_pos (ggdA_pos ha hP hm hlam) (ggdB_pos ha hQ hm hlam) hlam
  have hsqrtPQ : 0 < Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) := Real.sqrt_pos.2 (mul_pos hP hQ)
  have hφ := ggdPhi_ge b m lam hb.le hm.le hlam
  have hψ := ggdPsi_ge a b c d m lam ha.le hm.le hlam hP.le hQ.le
  have hpq := ggd_sqrtPQ_le a b c d ha.le hb.le hQ.le
  have hXY : 1 ≤ Real.sqrt ((b / m) * (a * m / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)))) := by
    rw [Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 1) (by positivity)]
    have e : (b / m) * (a * m / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2))) =
        a * b / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) := by
      field_simp
    rw [one_pow, e]
    exact (le_div_iff₀ hsqrtPQ).2 (by nlinarith [hpq])
  have ham := ggd_two_mul_sqrt_le (b / m) (a * m / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)))
    (div_nonneg hb.le hm.le) (div_nonneg (mul_nonneg ha.le hm.le) hsqrtPQ.le)
  have h3 : 2 ≤ b / m + a * m / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) := by
    have h2 := mul_le_mul_of_nonneg_left hXY (show (0 : ℝ) ≤ 2 by norm_num)
    nlinarith [ham]
  have e1 : (b + m) / m = 1 + b / m := by
    field_simp
    ring
  have e2 : (Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) + a * m)
      / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) = 1
      + a * m / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) := by
    field_simp
  have h1 : 1 + b / m ≤ ggdPhi b m lam / m := by rw [← e1]; exact div_le_div_of_nonneg_right hφ hm.le
  have h2 : 1 + a * m / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2))
      ≤ ggdPsi a b c d m lam / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) := by
    rw [← e2]
    exact div_le_div_of_nonneg_right hψ hsqrtPQ.le
  rw [ggdF_eq a b c d m lam ha hb hP hQ hm hlam]
  have hfinal : 0 ≤ (ggdPhi b m lam / m + ggdPsi a b c d m lam
      / Real.sqrt ((a * b - c ^ 2) * (a * b - d ^ 2)) - 4) / ggdPsi a b c d m lam :=
    div_nonneg (by linarith) hpsi.le
  convert hfinal using 1
  field_simp [hpsi.ne', hm.ne', ne_of_gt hsqrtPQ]

/-- Eq. (11) at `lam = 1` for a squeezed thermal state (`d = c`):
`F(m, 1) = (b − 3m)/(m(ab − c² + am)) + 1/(ab − c²)`. -/
theorem ggdF_sts_one (a b c m : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2)
    (hm : 0 < m) : ggdF a b c c m 1 = (b - 3 * m) / (m * (a * b - c ^ 2 + a * m)) + 1 / (a * b - c ^ 2) := by
  have hA : 0 < a * b - c ^ 2 + a * m := add_pos_of_pos_of_nonneg hP (mul_nonneg ha hm.le)
  have hb' : 0 < b + m := by positivity
  have eA : ggdA a b c m 1 = a * b - c ^ 2 + a * m := by
    unfold ggdA
    ring
  have eB : ggdB a b c m 1 = a * b - c ^ 2 + a * m := by
    unfold ggdB
    ring
  rw [ggdF, eA, eB, show b * 1 + m = b + m from by ring, show b + 1 * m = b + m from by ring,
    show a * b - c ^ 2 = a * b - c ^ 2 by rfl]
  have e1 : Real.sqrt (m ^ 2 * (a * b - c ^ 2 + a * m) * (a * b - c ^ 2 + a * m) / ((b + m) * (b + m))) =
      m * (a * b - c ^ 2 + a * m) / (b + m) := by
    rw [show m ^ 2 * (a * b - c ^ 2 + a * m) * (a * b - c ^ 2 + a * m) / ((b + m) * (b + m))
      = (m * (a * b - c ^ 2 + a * m)) ^ 2 / (b + m) ^ 2 from by ring,
      Real.sqrt_div (sq_nonneg _), Real.sqrt_sq (mul_nonneg hm.le hA.le), Real.sqrt_sq hb'.le]
  have e2 : Real.sqrt ((a * b - c ^ 2 + a * m) * (a * b - c ^ 2 + a * m) / 1) = a * b - c ^ 2 + a * m := by
    rw [show (a * b - c ^ 2 + a * m) * (a * b - c ^ 2 + a * m) / 1 = (a * b - c ^ 2 + a * m) ^ 2 from by ring,
      Real.sqrt_sq hA.le]
  have e3 : Real.sqrt ((a * b - c ^ 2) * (a * b - c ^ 2)) = a * b - c ^ 2 := by
    rw [show (a * b - c ^ 2) * (a * b - c ^ 2) = (a * b - c ^ 2) ^ 2 from by ring, Real.sqrt_sq hP.le]
  rw [e1, e2, e3]
  field_simp
  ring

/-- The one-dimensional function `g(m) = (b − 3m)/(m(P + am))`. -/
def ggdG (b P m a : ℝ) : ℝ := (b - 3 * m) / (m * (P + a * m))

/-- Difference quotient of `g`. -/
theorem ggdG_sub_general (b P m m' a : ℝ) (hP : 0 < P) (hm : 0 < m) (hm' : 0 < m') (ha : 0 < a) :
    ggdG b P m a - ggdG b P m' a = (m' - m) * (b * P + a * b * (m' + m) - 3 * a * m * m')
      / (m * m' * (P + a * m) * (P + a * m')) := by
  unfold ggdG
  field_simp
  ring

/-- Corrected `m* = (ab + √(ab)√(4ab − 3c²))/(3a)`: the stationary point of `g`. -/
def ggdMstar (a b c : ℝ) : ℝ :=
  (a * b + Real.sqrt (a * b) * Real.sqrt (4 * a * b - 3 * c ^ 2)) / (3 * a)

theorem ggdMstar_quad (a b c : ℝ) (ha : 0 < a) (hP : 0 < a * b - c ^ 2) :
    3 * a * (ggdMstar a b c) ^ 2 = 2 * a * b * (ggdMstar a b c) + b * (a * b - c ^ 2) := by
  have hab := ggd_ab_pos hP
  have h4 := ggd_h4 hP
  unfold ggdMstar
  set s := Real.sqrt (a * b) with hs_def
  set t := Real.sqrt (4 * a * b - 3 * c ^ 2) with ht_def
  have hs2 : s ^ 2 = a * b := Real.sq_sqrt hab.le
  have ht2 : t ^ 2 = 4 * a * b - 3 * c ^ 2 := Real.sq_sqrt h4.le
  field_simp
  linear_combination t ^ 2 * hs2 + (a * b) * ht2

theorem ggdMstar_sub (a b c : ℝ) (ha : 0 < a) :
    3 * a * (ggdMstar a b c) - a * b = Real.sqrt (a * b) * Real.sqrt (4 * a * b - 3 * c ^ 2) := by
  unfold ggdMstar
  field_simp
  ring

theorem ggdMstar_pos (a b c : ℝ) (ha : 0 < a) (hP : 0 < a * b - c ^ 2) : 0 < ggdMstar a b c := by
  have hab := ggd_ab_pos hP
  have h4 := ggd_h4 hP
  unfold ggdMstar
  positivity

/-- `g` has a unique minimum at `m*`. -/
theorem ggdG_sub (a b c m : ℝ) (ha : 0 < a) (hP : 0 < a * b - c ^ 2) (hm : 0 < m) :
    ggdG b (a * b - c ^ 2) m a - ggdG b (a * b - c ^ 2) (ggdMstar a b c) a =
      (m - ggdMstar a b c) ^ 2 * (3 * a * (ggdMstar a b c) - a * b)
        / (m * ggdMstar a b c * (a * b - c ^ 2 + a * m) * (a * b - c ^ 2 + a * ggdMstar a b c)) := by
  have hms := ggdMstar_pos a b c ha hP
  have hPm : 0 < a * b - c ^ 2 + a * ggdMstar a b c := add_pos_of_pos_of_nonneg hP (mul_nonneg ha.le hms.le)
  have hPm' : 0 < a * b - c ^ 2 + a * m := add_pos_of_pos_of_nonneg hP (mul_nonneg ha.le hm.le)
  rw [ggdG_sub_general b (a * b - c ^ 2) m (ggdMstar a b c) a hP hm hms ha]
  have hstar := ggdMstar_quad a b c ha hP
  have e : (ggdMstar a b c - m) * (b * (a * b - c ^ 2) + a * b * (ggdMstar a b c + m)
      - 3 * a * m * ggdMstar a b c) =
      (m - ggdMstar a b c) ^ 2 * (3 * a * (ggdMstar a b c) - a * b) := by
    linear_combination -(ggdMstar a b c - m) * hstar
  rw [e]

/-- Eq. (12): closed form of the GGD of two-mode squeezed thermal states. -/
def ggdEq12 (a b c : ℝ) : ℝ :=
  1 / (a * b - c ^ 2) - 9 / (Real.sqrt (4 * a * b - 3 * c ^ 2) + Real.sqrt (a * b)) ^ 2

theorem ggdEq12_neg_sub (a b c : ℝ) (hP : 0 < a * b - c ^ 2) : ggdEq12 a b c < 1 / (a * b - c ^ 2) := by
  have hab := ggd_ab_pos hP
  have h4 := ggd_h4 hP
  unfold ggdEq12
  have : 0 < 9 / (Real.sqrt (4 * a * b - 3 * c ^ 2) + Real.sqrt (a * b)) ^ 2 := by positivity
  linarith

/-- The corrected `m*` reproduces Eq. (12): `F(m*, 1) = Eq. (12)`. -/
theorem ggdF_eq12 (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2) :
    ggdF a b c c (ggdMstar a b c) 1 = ggdEq12 a b c := by
  have hab := ggd_ab_pos hP
  have h4 := ggd_h4 hP
  have hm := ggdMstar_pos a b c ha hP
  rw [ggdF_sts_one a b c (ggdMstar a b c) ha.le hb hP hm]
  unfold ggdEq12 ggdMstar
  set s := Real.sqrt (a * b) with hs_def
  set t := Real.sqrt (4 * a * b - 3 * c ^ 2) with ht_def
  have hs0 : 0 < s := Real.sqrt_pos.2 hab
  have ht0 : 0 < t := Real.sqrt_pos.2 h4
  have hs2 : s ^ 2 = a * b := Real.sq_sqrt hab.le
  have ht2 : t ^ 2 = 4 * a * b - 3 * c ^ 2 := Real.sq_sqrt h4.le
  have e1 : b - 3 * ((a * b + s * t) / (3 * a)) = -(s * t) / a := by
    field_simp
    ring
  have e2 : a * b - c ^ 2 + a * ((a * b + s * t) / (3 * a)) = t * (t + s) / 3 := by
    have hc : c ^ 2 = (4 * a * b - t ^ 2) / 3 := by rw [ht2]; ring
    have hm' : a * ((a * b + s * t) / (3 * a)) = (a * b + s * t) / 3 := by
      field_simp
    rw [hm', hc]
    ring
  rw [e1, e2]
  have hA : (-(s * t) / a) / ((a * b + s * t) / (3 * a) * (t * (t + s) / 3)) = -9 / (t + s) ^ 2 := by
    field_simp [← hs2]
    nlinarith [hs2]
  rw [hA]
  ring

/-- Eq. (12) is a lower bound of the integrand of Eq. (11) on the whole domain `m > 0`, `λ > 0`. -/
theorem ggdF_sts_ge (a b c m lam : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2)
    (hm : 0 < m) (hlam : 0 < lam) : ggdEq12 a b c ≤ ggdF a b c c m lam := by
  have hmstar := ggdMstar_pos a b c ha hP
  have hpsi := ggdPsi_pos (ggdA_pos ha hP hm hlam) (ggdB_pos ha hP hm hlam) hlam
  have hsq : Real.sqrt ((a * b - c ^ 2) * (a * b - c ^ 2)) = a * b - c ^ 2 := by
    rw [show (a * b - c ^ 2) * (a * b - c ^ 2) = (a * b - c ^ 2) ^ 2 from by ring, Real.sqrt_sq hP.le]
  have hψ : a * b - c ^ 2 + a * m ≤ ggdPsi a b c c m lam := by
    have := ggdPsi_ge a b c c m lam ha.le hm.le hlam hP.le hP.le
    rw [hsq] at this
    exact this
  have hkey := ggdF_lower a b c c m lam ha hb hP hP hm hlam
  rw [hsq] at hkey
  have hE : ggdEq12 a b c = (b - 3 * ggdMstar a b c)
      / (ggdMstar a b c * (a * b - c ^ 2 + a * ggdMstar a b c)) + 1 / (a * b - c ^ 2) := by
    rw [← ggdF_eq12 a b c ha hb hP, ggdF_sts_one a b c (ggdMstar a b c) ha.le hb hP hmstar]
  rw [hE]
  by_cases hb3 : 0 < b - 3 * m
  · have hg : (b - 3 * ggdMstar a b c) / (ggdMstar a b c * (a * b - c ^ 2 + a * ggdMstar a b c)) < 0 := by
      have hneg := ggdEq12_neg_sub a b c hP
      rw [hE] at hneg
      linarith
    have hpos : 0 < (b - 3 * m) / (m * ggdPsi a b c c m lam) := div_pos hb3 (mul_pos hm hpsi)
    linarith [hpos, hg, hkey]
  · have hb3' : b - 3 * m ≤ 0 := le_of_not_gt hb3
    have h1 : (b - 3 * m) * ggdPsi a b c c m lam ≤ (b - 3 * m) * (a * b - c ^ 2 + a * m) :=
      mul_le_mul_of_nonpos_left hψ hb3'
    have h2 := mul_le_mul_of_nonneg_left h1 hm.le
    have hdiv : (b - 3 * m) / (m * (a * b - c ^ 2 + a * m))
        ≤ (b - 3 * m) / (m * ggdPsi a b c c m lam) := by
      rw [div_le_div_iff₀ (mul_pos hm (add_pos_of_pos_of_nonneg hP (mul_nonneg ha.le hm.le)))
        (mul_pos hm hpsi)]
      nlinarith [h2]
    have hmin := ggdG_sub a b c m ha hP hm
    unfold ggdG at hmin
    have hsq' : 0 ≤ (m - ggdMstar a b c) ^ 2 * (3 * a * (ggdMstar a b c) - a * b)
        / (m * ggdMstar a b c * (a * b - c ^ 2 + a * m) * (a * b - c ^ 2 + a * ggdMstar a b c)) := by
      rw [ggdMstar_sub a b c ha]
      positivity
    linarith [hmin, hsq', hdiv, hkey]

/-- GGD of the squeezed thermal state `(a, b, c)`: Eq. (11) over admissible seed states. -/
def ggdSts (a b c : ℝ) : ℝ := ⨅ p : GpovmParam, ggdF a b c c p.m p.lam

theorem ggdSts_bdd (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2) :
    BddBelow (Set.range fun p : GpovmParam => ggdF a b c c p.m p.lam) :=
  ⟨ggdEq12 a b c, by
    rintro x ⟨p, rfl⟩
    exact ggdF_sts_ge a b c p.m p.lam ha hb hP (lt_of_lt_of_le zero_lt_one p.hm) p.hlam⟩

/-- Over the whole domain `m > 0`, `λ > 0` (ignoring the constraint `m ≥ 1` of Eq. (10)), the
infimum of Eq. (11) equals Eq. (12). -/
theorem ggdEq12_inf_pos (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2) :
    ⨅ p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2}, ggdF a b c c p.1.1 p.1.2 = ggdEq12 a b c := by
  have : Nonempty {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} := ⟨⟨(1, 1), one_pos, one_pos⟩⟩
  have hbdd : BddBelow (Set.range fun p : {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2} =>
      ggdF a b c c p.1.1 p.1.2) :=
    ⟨ggdEq12 a b c, by
      rintro x ⟨p, rfl⟩
      exact ggdF_sts_ge a b c p.1.1 p.1.2 ha hb hP p.2.1 p.2.2⟩
  have hm := ggdMstar_pos a b c ha hP
  apply le_antisymm
  · apply ciInf_le_of_le hbdd (⟨(ggdMstar a b c, 1), hm, one_pos⟩ :
      {p : ℝ × ℝ // 0 < p.1 ∧ 0 < p.2})
    rw [ggdF_eq12 a b c ha hb hP]
  · exact (le_ciInf_iff hbdd).2 (fun p => ggdF_sts_ge a b c p.1.1 p.1.2 ha hb hP p.2.1 p.2.2)

/-- On the admissible domain `m ≥ 1` the infimum equals Eq. (12) when `1 ≤ m*`. -/
theorem ggdSts_eq_of_mstar_ge (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2)
    (h : 1 ≤ ggdMstar a b c) : ggdSts a b c = ggdEq12 a b c := by
  have hbdd := ggdSts_bdd a b c ha hb hP
  unfold ggdSts
  apply le_antisymm
  · apply ciInf_le_of_le hbdd (⟨ggdMstar a b c, 1, 0, h, one_pos⟩ : GpovmParam)
    rw [ggdF_eq12 a b c ha hb hP]
  · exact (le_ciInf_iff hbdd).2 fun p =>
      ggdF_sts_ge a b c p.m p.lam ha hb hP (lt_of_lt_of_le zero_lt_one p.hm) p.hlam

/-- `g` is nondecreasing on `[1, ∞)` when `m* < 1`. -/
theorem ggdG_mono_of_one_le (a b c m : ℝ) (ha : 0 < a) (hP : 0 < a * b - c ^ 2) (h1 : 1 ≤ m)
    (hlt : ggdMstar a b c < 1) : ggdG b (a * b - c ^ 2) 1 a ≤ ggdG b (a * b - c ^ 2) m a := by
  have hm : 0 < m := lt_of_lt_of_le zero_lt_one h1
  have hmstar := ggdMstar_pos a b c ha hP
  have h4 := ggd_h4 hP
  have hK : 0 < 3 * a * (ggdMstar a b c) - a * b := by
    have hab := ggd_ab_pos hP
    rw [ggdMstar_sub a b c ha]
    positivity
  have hC : 0 < ggdMstar a b c * (a * b - c ^ 2 + a * ggdMstar a b c) := by positivity
  have hcoef : 0 ≤ (a * b - c ^ 2 + a) - (1 - ggdMstar a b c) ^ 2 * a := by
    have hx2 : (0 : ℝ) ≤ 2 - ggdMstar a b c := by nlinarith [hlt]
    have := mul_nonneg (mul_nonneg ha.le hmstar.le) hx2
    nlinarith
  have hD1 : 0 ≤ (1 - ggdMstar a b c) * ((a * b - c ^ 2) * (1 + ggdMstar a b c) + 2 * a * ggdMstar a b c) :=
    mul_nonneg (sub_nonneg.2 (le_of_lt hlt)) (by positivity)
  have hprod' := mul_nonneg (sub_nonneg.2 h1) (add_nonneg hD1 (mul_nonneg (sub_nonneg.2 h1) hcoef))
  have key : (1 - ggdMstar a b c) ^ 2 * (m * (a * b - c ^ 2 + a * m))
      ≤ (m - ggdMstar a b c) ^ 2 * (a * b - c ^ 2 + a) := by
    nlinarith [hprod']
  have h1' := ggdG_sub a b c 1 ha hP zero_lt_one
  have hm' := ggdG_sub a b c m ha hP hm
  unfold ggdG at h1' hm' ⊢
  simp only [one_mul, mul_one] at h1' hm' ⊢
  have hAA : (1 - ggdMstar a b c) ^ 2 * (3 * a * (ggdMstar a b c) - a * b)
        / (ggdMstar a b c * (a * b - c ^ 2 + a) * (a * b - c ^ 2 + a * ggdMstar a b c))
      ≤ (m - ggdMstar a b c) ^ 2 * (3 * a * (ggdMstar a b c) - a * b)
        / (m * ggdMstar a b c * (a * b - c ^ 2 + a * m) * (a * b - c ^ 2 + a * ggdMstar a b c)) := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hprod := mul_le_mul_of_nonneg_left key (mul_nonneg hK.le hC.le)
    nlinarith [hprod]
  linarith [h1', hm', hAA]

/-- When `m* < 1` the admissible infimum is attained at the boundary `m = 1`. -/
theorem ggdSts_eq_of_mstar_lt (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2)
    (h : ggdMstar a b c < 1) :
    ggdSts a b c = 1 / (a * b - c ^ 2) + (b - 3) / (a * b - c ^ 2 + a) := by
  have hbdd := ggdSts_bdd a b c ha hb hP
  have hbs : b < 3 := by
    have hd : b / 3 ≤ ggdMstar a b c := by
      unfold ggdMstar
      rw [le_div_iff₀ (by positivity : 0 < 3 * a)]
      nlinarith [mul_nonneg (Real.sqrt_nonneg (a * b)) (Real.sqrt_nonneg (4 * a * b - 3 * c ^ 2))]
    nlinarith [hd, h]
  unfold ggdSts
  apply le_antisymm
  · apply ciInf_le_of_le hbdd (⟨1, 1, 0, le_rfl, one_pos⟩ : GpovmParam)
    rw [ggdF_sts_one a b c 1 ha.le hb hP one_pos]
    ring_nf
    exact le_rfl
  · refine (le_ciInf_iff hbdd).2 fun p => ?_
    have hpm : 0 < p.m := lt_of_lt_of_le zero_lt_one p.hm
    have hb3 : b - 3 * p.m ≤ 0 := by nlinarith [p.hm, hbs]
    have hpsi := ggdPsi_pos (ggdA_pos ha hP hpm p.hlam) (ggdB_pos ha hP hpm p.hlam) p.hlam
    have hsq : Real.sqrt ((a * b - c ^ 2) * (a * b - c ^ 2)) = a * b - c ^ 2 := by
      rw [show (a * b - c ^ 2) * (a * b - c ^ 2) = (a * b - c ^ 2) ^ 2 from by ring, Real.sqrt_sq hP.le]
    have hψ : a * b - c ^ 2 + a * p.m ≤ ggdPsi a b c c p.m p.lam := by
      have := ggdPsi_ge a b c c p.m p.lam ha.le hpm.le p.hlam hP.le hP.le
      rw [hsq] at this
      exact this
    have hPpm : 0 < a * b - c ^ 2 + a * p.m := add_pos_of_pos_of_nonneg hP (mul_nonneg ha.le hpm.le)
    have h1 : (b - 3 * p.m) * ggdPsi a b c c p.m p.lam ≤ (b - 3 * p.m) * (a * b - c ^ 2 + a * p.m) :=
      mul_le_mul_of_nonpos_left hψ hb3
    have h2 := mul_le_mul_of_nonneg_left h1 hpm.le
    have hdiv : (b - 3 * p.m) / (p.m * (a * b - c ^ 2 + a * p.m))
        ≤ (b - 3 * p.m) / (p.m * ggdPsi a b c c p.m p.lam) := by
      rw [div_le_div_iff₀ (mul_pos hpm hPpm) (mul_pos hpm hpsi)]
      nlinarith [h2]
    have hkey := ggdF_lower a b c c p.m p.lam ha hb hP hP hpm p.hlam
    rw [hsq] at hkey
    have hmono := ggdG_mono_of_one_le a b c p.m ha hP p.hm h
    unfold ggdG at hmono
    simp only [one_mul, mul_one] at hmono
    linarith [hkey, hdiv, hmono]

/-- GGD of a squeezed thermal state over admissible seed states (Eq. (10)). -/
theorem ggdSts_eq (a b c : ℝ) (ha : 0 < a) (hb : 0 < b) (hP : 0 < a * b - c ^ 2) :
    ggdSts a b c = if 1 ≤ ggdMstar a b c then ggdEq12 a b c
      else 1 / (a * b - c ^ 2) + (b - 3) / (a * b - c ^ 2 + a) := by
  by_cases h : 1 ≤ ggdMstar a b c
  · rw [ite_eq_left h, ggdSts_eq_of_mstar_ge a b c ha hb hP h]
  · rw [ite_eq_right h, ggdSts_eq_of_mstar_lt a b c ha hb hP (lt_of_not_ge h)]

/-- The printed optimiser `m_p = (√(ab)√(4ab − 3c²) + √(ab))/(3a)` is a typo: for `(a, b, c) = (4, 1, 0)`
it equals `5/6`, `F(5/6, 1) = 1/220`, while Eq. (12) gives `0`, attained at the corrected
`m* = 1`. -/
theorem ggdMstar_printed_counterexample :
    (Real.sqrt (4 * 1) * Real.sqrt (4 * 4 * 1 - 3 * 0) + Real.sqrt (4 * 1)) / (3 * 4) = 5 / 6
      ∧ ggdF 4 1 0 0 (5 / 6) 1 = 1 / 220 ∧ ggdEq12 4 1 0 = 0 ∧ ggdMstar 4 1 0 = 1 := by
  have h4 : Real.sqrt (4 : ℝ) = 2 := by
    have h := Real.sqrt_sq (show (0 : ℝ) ≤ 2 by norm_num)
    norm_num at h
    exact h
  have h16 : Real.sqrt (16 : ℝ) = 4 := by
    have h := Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num)
    norm_num at h
    exact h
  have hF : ggdF 4 1 0 0 (5 / 6) 1 = 1 / 220 := by
    rw [ggdF_sts_one 4 1 0 (5 / 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num)]
    norm_num
  refine ⟨?_, hF, ?_, ?_⟩
  · norm_num [h4, h16]
  · unfold ggdEq12
    norm_num [h4, h16]
  · unfold ggdMstar
    norm_num [h4, h16]

/-- Erratum for Eq. (12): the optimiser `m*` must satisfy the constraint `m ≥ 1` of Eq. (10). For
`(a, b, c) = (3, 1, √2)` (a valid standard form, `ab − 1 = 2 ≥ c²`) the corrected `m* = (1 + √2)/3`
is below `1`, so the admissible infimum is attained at the boundary `(m, λ) = (1, 1)` and equals
`1/2`, whereas Eq. (12) gives `6√2 − 8 ≈ 0.485`. For the swapped state `(1, 3, √2)`, `m* = 1 + √2`
is admissible and the GGD equals Eq. (12): the "unexpected" symmetry under party swap fails on the
admissible domain. -/
theorem ggdSts_swap_asymmetry :
    ggdMstar 3 1 (Real.sqrt 2) = (1 + Real.sqrt 2) / 3
      ∧ ggdMstar 3 1 (Real.sqrt 2) < 1
      ∧ ggdEq12 3 1 (Real.sqrt 2) = 6 * Real.sqrt 2 - 8
      ∧ ggdEq12 1 3 (Real.sqrt 2) = 6 * Real.sqrt 2 - 8
      ∧ ggdSts 3 1 (Real.sqrt 2) = 1 / 2
      ∧ ggdSts 1 3 (Real.sqrt 2) = 6 * Real.sqrt 2 - 8
      ∧ 6 * Real.sqrt 2 - 8 ≠ 1 / 2 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h2' : 1 < Real.sqrt 2 := by
    have h : Real.sqrt 1 < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 2)
    rwa [Real.sqrt_one] at h
  have h6 : Real.sqrt 6 ^ 2 = 6 := Real.sq_sqrt (by norm_num)
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h18 : Real.sqrt (18 : ℝ) = 3 * Real.sqrt 2 := by
    have e : (18 : ℝ) = 9 * 2 := by norm_num
    rw [e, Real.sqrt_mul (by norm_num)]
    have h9 : Real.sqrt (9 : ℝ) = 3 := by
      have h := Real.sqrt_sq (show (0 : ℝ) ≤ 3 by norm_num)
      norm_num at h
      exact h
    rw [h9]
  have hprod : Real.sqrt 3 * Real.sqrt 6 = 3 * Real.sqrt 2 := by
    rw [← Real.sqrt_mul (show (0 : ℝ) ≤ 3 by norm_num)]
    have e : (3 : ℝ) * 6 = 18 := by norm_num
    rw [e]
    exact h18
  have hE : ggdEq12 3 1 (Real.sqrt 2) = 6 * Real.sqrt 2 - 8 := by
    unfold ggdEq12
    rw [show (4 : ℝ) * 3 * 1 - 3 * Real.sqrt 2 ^ 2 = 6 from by rw [h2]; norm_num,
      show Real.sqrt (3 * 1) = Real.sqrt 3 from by norm_num]
    have hE' : (Real.sqrt 6 + Real.sqrt 3) ^ 2 = 9 + 6 * Real.sqrt 2 := by
      rw [add_sq, h6, h3]
      linear_combination 2 * hprod
    rw [hE', h2]
    have hne : (9 : ℝ) + 6 * Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    nlinarith [h2]
  have hE' : ggdEq12 1 3 (Real.sqrt 2) = 6 * Real.sqrt 2 - 8 := by
    unfold ggdEq12
    rw [show (4 : ℝ) * 1 * 3 - 3 * Real.sqrt 2 ^ 2 = 6 from by rw [h2]; norm_num,
      show Real.sqrt (1 * 3) = Real.sqrt 3 from by norm_num]
    have hE'' : (Real.sqrt 6 + Real.sqrt 3) ^ 2 = 9 + 6 * Real.sqrt 2 := by
      rw [add_sq, h6, h3]
      linear_combination 2 * hprod
    rw [hE'', h2]
    have hne : (9 : ℝ) + 6 * Real.sqrt 2 ≠ 0 := by positivity
    field_simp [hne]
    nlinarith [h2]
  have hP : (0 : ℝ) < 3 * 1 - Real.sqrt 2 ^ 2 := by rw [h2]; norm_num
  have hP' : (0 : ℝ) < 1 * 3 - Real.sqrt 2 ^ 2 := by rw [h2]; norm_num
  have hm1 : ggdMstar 3 1 (Real.sqrt 2) = (1 + Real.sqrt 2) / 3 := by
    unfold ggdMstar
    rw [show (4 : ℝ) * 3 * 1 - 3 * Real.sqrt 2 ^ 2 = 6 from by rw [h2]; norm_num,
      show Real.sqrt (3 * 1) = Real.sqrt 3 from by norm_num, hprod]
    ring
  have hm2 : ggdMstar 1 3 (Real.sqrt 2) = 1 + Real.sqrt 2 := by
    unfold ggdMstar
    rw [show (4 : ℝ) * 1 * 3 - 3 * Real.sqrt 2 ^ 2 = 6 from by rw [h2]; norm_num,
      show Real.sqrt (1 * 3) = Real.sqrt 3 from by norm_num, hprod]
    ring
  have hm1' : ggdMstar 3 1 (Real.sqrt 2) < 1 := by
    rw [hm1, div_lt_iff₀ (by norm_num : (0 : ℝ) < 3)]
    nlinarith [h2']
  have hm2' : 1 ≤ ggdMstar 1 3 (Real.sqrt 2) := by
    rw [hm2]
    nlinarith [Real.sqrt_nonneg 2]
  have hS1 : ggdSts 3 1 (Real.sqrt 2) = 1 / 2 := by
    rw [ggdSts_eq 3 1 (Real.sqrt 2) (by norm_num) (by norm_num) hP, ite_eq_right (not_le.2 hm1'), h2]
    norm_num
  have hS2 : ggdSts 1 3 (Real.sqrt 2) = 6 * Real.sqrt 2 - 8 := by
    rw [ggdSts_eq 1 3 (Real.sqrt 2) (by norm_num) (by norm_num) hP', ite_eq_left hm2', hE']
  refine ⟨hm1, hm1', hE, hE', hS1, hS2, ?_⟩
  intro heq
  have hrt : Real.sqrt 2 = 17 / 12 := by nlinarith [heq]
  have : (17 / 12 : ℝ) ^ 2 = 2 := by
    rw [← hrt]
    exact h2
  norm_num at this

/-- For the family (13), `b = 1 + ε`, `c² = (a + 1)ε` with `0 < ε ≤ a − 1`, the optimiser `m*` is
admissible, so Eq. (12) does give the GGD of these states. -/
theorem ggdMstar_family13 (a ε : ℝ) (ha : 0 < a) (hε : 0 < ε) (h : ε ≤ a - 1) :
    1 ≤ ggdMstar a (1 + ε) (Real.sqrt ((a + 1) * ε)) := by
  have hc : Real.sqrt ((a + 1) * ε) ^ 2 = (a + 1) * ε := Real.sq_sqrt (by positivity)
  have h4 : 0 < 4 * a * (1 + ε) - 3 * ((a + 1) * ε) := by nlinarith [h]
  unfold ggdMstar
  rw [le_div_iff₀ (by positivity : 0 < 3 * a), ← sub_nonneg, hc]
  have hst : Real.sqrt (a * (1 + ε)) * Real.sqrt (4 * a * (1 + ε) - 3 * ((a + 1) * ε)) =
      Real.sqrt (a * (1 + ε) * (4 * a * (1 + ε) - 3 * ((a + 1) * ε))) :=
    (Real.sqrt_mul (by positivity) _).symm
  rw [hst]
  by_cases h2 : ε ≤ 2
  · have key : a * (2 - ε) ≤ Real.sqrt (a * (1 + ε) * (4 * a * (1 + ε) - 3 * ((a + 1) * ε))) := by
      rw [Real.le_sqrt (by nlinarith [h2]) (mul_nonneg (mul_nonneg ha.le (by linarith [hε])) h4.le)]
      have hprod : 0 ≤ a * ε * (3 * a - 1 - ε) := mul_nonneg (mul_nonneg ha.le hε.le) (by nlinarith [h])
      have hdiff : a * (1 + ε) * (4 * a * (1 + ε) - 3 * ((a + 1) * ε)) - (a * (2 - ε)) ^ 2
          = 3 * (a * ε * (3 * a - 1 - ε)) := by ring
      linarith [hprod]
    have hnn : 0 ≤ Real.sqrt (a * (1 + ε) * (4 * a * (1 + ε) - 3 * ((a + 1) * ε))) := Real.sqrt_nonneg _
    nlinarith
  · have hnn : 0 ≤ Real.sqrt (a * (1 + ε) * (4 * a * (1 + ε) - 3 * ((a + 1) * ε))) := Real.sqrt_nonneg _
    nlinarith

/-- For the family (14), `a = b − ε`, `c² = (b + 1)(b − ε − 1)` with `1 ≤ b`, `0 ≤ ε ≤ b − 1`, the
optimiser `m*` is admissible as well, so Eq. (12) is unaffected by the erratum for this family. -/
theorem ggdMstar_family14 (b ε : ℝ) (hb : 1 ≤ b) (hε : 0 ≤ ε) (h : ε ≤ b - 1) :
    1 ≤ ggdMstar (b - ε) b (Real.sqrt ((b + 1) * (b - ε - 1))) := by
  have ha : 0 < b - ε := by linarith
  have hc : Real.sqrt ((b + 1) * (b - ε - 1)) ^ 2 = (b + 1) * (b - ε - 1) :=
    Real.sq_sqrt (mul_nonneg (by linarith [hb] : 0 ≤ b + 1) (by linarith [h] : 0 ≤ b - ε - 1))
  have hb0 : 0 ≤ b := by linarith [hb]
  have hY : 0 ≤ 4 * (b - ε) * b - 3 * ((b + 1) * (b - ε - 1)) := by
    nlinarith [mul_nonneg hb0 ha.le]
  unfold ggdMstar
  rw [le_div_iff₀ (by linarith : 0 < 3 * (b - ε))]
  have hst : Real.sqrt ((b - ε) * b) * Real.sqrt (4 * (b - ε) * b
      - 3 * Real.sqrt ((b + 1) * (b - ε - 1)) ^ 2)
      = Real.sqrt ((b - ε) * b * (4 * (b - ε) * b - 3 * ((b + 1) * (b - ε - 1)))) := by
    rw [hc]
    exact (Real.sqrt_mul (mul_nonneg ha.le hb0) _).symm
  rw [hst]
  by_cases hb3 : 3 ≤ b
  · have hr : 0 ≤ (b - ε) * b - 3 * (b - ε) := by
      nlinarith [mul_nonneg ha.le (sub_nonneg.2 hb3)]
    have hs : 0 ≤ Real.sqrt ((b - ε) * b * (4 * (b - ε) * b - 3 * ((b + 1) * (b - ε - 1)))) :=
      Real.sqrt_nonneg _
    linarith
  · have hb3' : b < 3 := lt_of_not_ge hb3
    have hr : 0 < (b - ε) * (3 - b) := mul_pos ha (by linarith [hb3'])
    have key : (b - ε) * (3 - b) ≤ Real.sqrt ((b - ε) * b
        * (4 * (b - ε) * b - 3 * ((b + 1) * (b - ε - 1)))) := by
      rw [Real.le_sqrt hr.le (by positivity)]
      have h1 : 0 ≤ 2 * b * (b - 1) := mul_nonneg (by linarith [hb]) (sub_nonneg.2 hb)
      have h2 : 0 ≤ ε * (3 - b) := mul_nonneg hε (by linarith [hb3'])
      have hprod : 0 ≤ (b - ε) * (2 * b * (b - 1) + ε * (3 - b)) := mul_nonneg ha.le (add_nonneg h1 h2)
      have hdiff : (b - ε) * b * (4 * (b - ε) * b - 3 * ((b + 1) * (b - ε - 1)))
          - ((b - ε) * (3 - b)) ^ 2 = 3 * ((b - ε) * (2 * b * (b - 1) + ε * (3 - b))) := by ring
      linarith [hprod]
    have e : (b - ε) * b + (b - ε) * (3 - b) = 3 * (b - ε) := by ring
    linarith [key]

/-- Family (13): `b = 1 + x(a − 1)`, `c = d = √((a + 1) x(a − 1))`, `0 < x < 1`. -/
noncomputable def ggdFam13 (x a : ℝ) : ℝ :=
  ggdSts a (1 + x * (a - 1)) (Real.sqrt ((a + 1) * x * (a - 1)))

theorem ggdFam13_lower (x a : ℝ) (hx : 0 < x) (hx1 : x < 1) (ha : 1 ≤ a) : 0 ≤ ggdFam13 x a := by
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hc : a * (1 + x * (a - 1)) - Real.sqrt ((a + 1) * x * (a - 1)) ^ 2 = a - x * (a - 1) := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hP : 0 < a * (1 + x * (a - 1)) - Real.sqrt ((a + 1) * x * (a - 1)) ^ 2 := by
    rw [hc]
    nlinarith [mul_pos (sub_pos.2 hx1) ha', hx]
  have hb : 0 < 1 + x * (a - 1) := by nlinarith [mul_nonneg hx.le (sub_nonneg.2 ha)]
  unfold ggdFam13 ggdSts
  exact (le_ciInf_iff (ggdSts_bdd a _ _ ha' hb hP)).2 fun p =>
    ggdF_nonneg a _ _ _ p.m p.lam ha' hb hP hP (lt_of_lt_of_le zero_lt_one p.hm) p.hlam

theorem ggdFam13_upper (x a : ℝ) (hx : 0 < x) (hx1 : x < 1) (ha : 1 + 2 / x ≤ a) :
    ggdFam13 x a ≤ 1 / (a - x * (a - 1)) := by
  have hx' : (0 : ℝ) ≤ x := hx.le
  have hxp : (0 : ℝ) < 2 / x := by positivity
  have ha1 : 1 ≤ a := by linarith [ha]
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha1
  have hb : 3 ≤ 1 + x * (a - 1) := by
    have h2 : 2 / x ≤ a - 1 := by linarith [ha]
    have hk := mul_le_mul_of_nonneg_left h2 hx'
    have e : x * (2 / x) = 2 := by field_simp
    rw [e] at hk
    linarith [hk]
  have hm : 1 ≤ (1 + x * (a - 1)) / 3 := by nlinarith [hb]
  have hmp : 0 < (1 + x * (a - 1)) / 3 := lt_of_lt_of_le zero_lt_one hm
  have hc : a * (1 + x * (a - 1)) - Real.sqrt ((a + 1) * x * (a - 1)) ^ 2 = a - x * (a - 1) := by
    rw [Real.sq_sqrt (by positivity)]
    ring
  have hP : 0 < a * (1 + x * (a - 1)) - Real.sqrt ((a + 1) * x * (a - 1)) ^ 2 := by
    rw [hc]
    nlinarith [mul_pos (sub_pos.2 hx1) ha', hx]
  have hb : 0 < 1 + x * (a - 1) := by nlinarith [mul_nonneg hx.le (sub_nonneg.2 ha1)]
  unfold ggdFam13 ggdSts
  apply ciInf_le_of_le (ggdSts_bdd a _ _ ha' hb hP)
    (⟨(1 + x * (a - 1)) / 3, 1, 0, hm, one_pos⟩ : GpovmParam)
  rw [ggdF_sts_one a _ _ _ ha'.le hb hP hmp, hc,
    show 1 + x * (a - 1) - 3 * ((1 + x * (a - 1)) / 3) = 0 from by ring, zero_div, zero_add]

theorem ggdFam13_tendsto (x : ℝ) (hx : 0 < x) (hx1 : x < 1) :
    Tendsto (ggdFam13 x) atTop (nhds 0) := by
  have h0 : ∀ᶠ a in atTop, (0 : ℝ) ≤ ggdFam13 x a := by
    filter_upwards [eventually_ge_atTop 1] with a ha
    exact ggdFam13_lower x a hx hx1 ha
  have h1 : ∀ᶠ a in atTop, ggdFam13 x a ≤ 1 / (a - x * (a - 1)) := by
    filter_upwards [eventually_ge_atTop (1 + 2 / x)] with a ha
    exact ggdFam13_upper x a hx hx1 ha
  have h2 : Tendsto (fun a : ℝ => 1 / (a - x * (a - 1))) atTop (nhds 0) := by
    have hmul : Tendsto (fun a : ℝ => (1 - x) * a) atTop atTop :=
      Filter.Tendsto.const_mul_atTop (sub_pos.2 hx1) Filter.tendsto_id
    have hax : Tendsto (fun a : ℝ => (1 - x) * a + x) atTop atTop :=
      hmul.atTop_add tendsto_const_nhds
    have hnew : Tendsto (fun a : ℝ => ((1 - x) * a + x)⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hax
    have e2 : (fun a : ℝ => 1 / ((1 - x) * a + x)) =ᶠ[atTop] (fun a : ℝ => ((1 - x) * a + x)⁻¹) :=
      Filter.Eventually.of_forall (fun _ => one_div _)
    have e : (fun a : ℝ => 1 / (a - x * (a - 1))) =ᶠ[atTop] fun a : ℝ => 1 / ((1 - x) * a + x) := by
      filter_upwards [] with a
      congr 1
      ring
    have e3 : (fun a : ℝ => 1 / (a - x * (a - 1))) =ᶠ[atTop] (fun a : ℝ => ((1 - x) * a + x)⁻¹) :=
      e.trans e2
    exact Filter.Tendsto.congr' e3.symm hnew
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 h0 h1

/-- Family (18): `b = a`, `c = a − 1`, `d = 0` (not a squeezed thermal state). -/
noncomputable def ggdFam18 (a : ℝ) : ℝ := ⨅ p : GpovmParam, ggdF a a (a - 1) 0 p.m p.lam

theorem ggdFam18_lower (a : ℝ) (ha : 1 ≤ a) : 0 ≤ ggdFam18 a := by
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have hP : 0 < a * a - (a - 1) ^ 2 := by nlinarith [ha]
  have hQ : 0 < a * a - 0 ^ 2 := lt_of_lt_of_le (mul_pos ha' ha') (by simp)
  unfold ggdFam18
  exact (le_ciInf_iff (⟨0, by
    rintro y ⟨p, rfl⟩
    exact ggdF_nonneg a a (a - 1) 0 p.m p.lam ha' ha' hP hQ (lt_of_lt_of_le zero_lt_one p.hm) p.hlam⟩ :
    BddBelow _)).2 fun p =>
    ggdF_nonneg a a (a - 1) 0 p.m p.lam ha' ha' hP hQ (lt_of_lt_of_le zero_lt_one p.hm) p.hlam

theorem ggdFam18_upper (a : ℝ) (ha : 1 ≤ a) : ggdFam18 a ≤ 1 / Real.sqrt a + 1 / a := by
  have ha' : 0 < a := lt_of_lt_of_le zero_lt_one ha
  have h2a : 0 < 2 * a - 1 := by nlinarith [ha]
  have hP : 0 < a * a - (a - 1) ^ 2 := by nlinarith [ha]
  have hQ : 0 < a * a - 0 ^ 2 := lt_of_lt_of_le (mul_pos ha' ha') (by simp)
  unfold ggdFam18
  have hbdd : BddBelow (Set.range fun p : GpovmParam => ggdF a a (a - 1) 0 p.m p.lam) :=
    ⟨0, by
      rintro y ⟨p, rfl⟩
      exact ggdF_nonneg a a (a - 1) 0 p.m p.lam ha' ha' hP hQ (lt_of_lt_of_le zero_lt_one p.hm) p.hlam⟩
  apply ciInf_le_of_le hbdd (⟨1, 1, 0, le_rfl, one_pos⟩ : GpovmParam)
  rw [ggdF_eq a a (a - 1) 0 1 1 ha' ha' hP hQ one_pos one_pos]
  have hphi : ggdPhi a 1 1 = a + 1 := by
    unfold ggdPhi
    rw [show (a * 1 + 1) * (a + 1 * 1) / 1 = (a + 1) ^ 2 from by ring, Real.sqrt_sq (by positivity)]
  have hpsi : ggdPsi a a (a - 1) 0 1 1 = Real.sqrt ((3 * a - 1) * a * (a + 1)) := by
    unfold ggdPsi
    congr 1
    unfold ggdA ggdB
    ring
  have hsqrt : Real.sqrt ((a * a - (a - 1) ^ 2) * (a * a - 0 ^ 2)) = a * Real.sqrt (2 * a - 1) := by
    rw [show (a * a - (a - 1) ^ 2) * (a * a - 0 ^ 2) = (2 * a - 1) * a ^ 2 from by ring,
      Real.sqrt_mul h2a.le, Real.sqrt_sq ha'.le]
    ring
  rw [hphi, hpsi, hsqrt]
  have h1 : (a + 1) / (1 * Real.sqrt ((3 * a - 1) * a * (a + 1))) + 1 / (a * Real.sqrt (2 * a - 1))
      - 4 / Real.sqrt ((3 * a - 1) * a * (a + 1)) =
      (a - 3) / Real.sqrt ((3 * a - 1) * a * (a + 1)) + 1 / (a * Real.sqrt (2 * a - 1)) := by
    field_simp
    ring
  rw [h1]
  have h3a : 0 < 3 * a - 1 := by linarith [ha]
  have hsqrt_pos : 0 < Real.sqrt ((3 * a - 1) * a * (a + 1)) := by positivity
  have h2 : (a - 3) / Real.sqrt ((3 * a - 1) * a * (a + 1)) ≤ a / Real.sqrt ((3 * a - 1) * a * (a + 1)) :=
    div_le_div_of_nonneg_right (by linarith) hsqrt_pos.le
  have h3 : Real.sqrt (a * a * a) ≤ Real.sqrt ((3 * a - 1) * a * (a + 1)) := by
    apply Real.sqrt_le_sqrt
    nlinarith [ha]
  have h4 : a / Real.sqrt ((3 * a - 1) * a * (a + 1)) ≤ a / Real.sqrt (a * a * a) :=
    div_le_div_of_nonneg_left ha'.le (Real.sqrt_pos.2 (mul_pos (mul_pos ha' ha') ha')) h3
  have h5 : Real.sqrt (a * a * a) = a * Real.sqrt a := by
    rw [show a * a * a = a ^ 2 * a from by ring, Real.sqrt_mul (sq_nonneg a), Real.sqrt_sq ha'.le]
  rw [h5] at h4
  have h6 : a / (a * Real.sqrt a) = 1 / Real.sqrt a := by
    field_simp
  rw [h6] at h4
  have h7 : 1 / (a * Real.sqrt (2 * a - 1)) ≤ 1 / a := by
    have hs1 : 1 ≤ Real.sqrt (2 * a - 1) := Real.one_le_sqrt.2 (by nlinarith [ha])
    exact (div_le_div_iff₀ (mul_pos ha' (Real.sqrt_pos.2 h2a)) ha').2 (by nlinarith [mul_le_mul_of_nonneg_left hs1 ha'.le])
  linarith

theorem ggdFam18_tendsto : Tendsto ggdFam18 atTop (nhds 0) := by
  have h0 : ∀ᶠ a in atTop, (0 : ℝ) ≤ ggdFam18 a := by
    filter_upwards [eventually_ge_atTop 1] with a ha
    exact ggdFam18_lower a ha
  have h1 : ∀ᶠ a in atTop, ggdFam18 a ≤ 1 / Real.sqrt a + 1 / a := by
    filter_upwards [eventually_ge_atTop 1] with a ha
    exact ggdFam18_upper a ha
  have h2 : Tendsto (fun a : ℝ => (1 : ℝ) / Real.sqrt a + 1 / a) atTop (nhds 0) := by
    have hs : Tendsto (fun a : ℝ => 1 / Real.sqrt a) atTop (nhds 0) := by
      have h := (tendsto_inv_atTop_zero.comp Real.tendsto_sqrt_atTop :
        Tendsto (fun a : ℝ => (Real.sqrt a)⁻¹) atTop (nhds 0))
      simpa only [one_div, Function.comp_def] using h
    have hi : Tendsto (fun a : ℝ => 1 / a) atTop (nhds 0) := by
      simpa only [one_div] using (tendsto_inv_atTop_zero : Tendsto (fun a : ℝ => a⁻¹) atTop (nhds 0))
    simpa only [zero_add] using hs.add hi
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h2 h0 h1
