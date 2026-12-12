module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Convex.Jensen
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.Algebra.Order.LiminfLimsup
public import QatlibQuantumInformation.Concepts.ShannonEntropy.ConditionalEntropy

@[expose] public section

/-!
# Asymptotic entropic uncertainty relations (Adamczak–Latała–Puchała–Życzkowski 2015)

This module formalizes the deterministic majorization, entropy, and asymptotic limit results of
R. Adamczak, R. Latała, Z. Puchała, and K. Życzkowski,
*Asymptotic entropic uncertainty relations*, arXiv:1412.7065v2 (2015; J. Math. Phys. 57, 032204):

- Unconditional proof of Schur concavity of Shannon entropy (`Majorizes x y → H(y) ≤ H(x)`)
  for nonnegative non-increasing finite vectors via Abel summation and tangent bounds on
  `Real.negMulLog` (Sec. II, p. 3).
- Direct-sum strong majorization entropic uncertainty corollaries for two measurements
  (Theorem 3, Eq. (9)) and `L` measurements (Sec. II, Eq. (11)).
- Unconditional proof that every `N × N` unitary matrix has `max_{i,j} |U_{ij}|² ≥ 1 / N`,
  hence `R₁ = ((1 + c)/2)² > 1 / 4`, and full unconditional proof of **Proposition 12**
  (Sec. IV, Eq. (27) and Appendix D, Eqs. (D4)–(D8)):
  for every `N ≥ 4` and any unitary matrix `U`,
  `H(Q) ≤ (3 / 4) ln(N - 1) + (1 / 4) ln 4 + (3 / 4) ln(4 / 3)`.
- Comparison of Coles–Piani and Maassen–Uffink bounds (Eqs. (1)–(2)) and deterministic upper
  bound `min_ψ (1 / L) ∑_i H(p^(ψ, i)) ≤ ((L - 1) / L) ln N` together with the
  **Corollary 18** Wehner–Winter limit theorem `h(L) = 1 - 1 / L` (Sec. V, Eqs. (68)–(69)).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.AsympEUR15

open scoped BigOperators Matrix
open Filter
open QatlibQuantumInformation.Concepts.ShannonEntropy

section SchurConcavity

/-- Majorization `x ≺ y` for two non-increasing vectors `x, y : Fin m → ℝ`
(Sec. II, p. 3 of arXiv:1412.7065v2):
both vectors are non-increasing, every prefix sum of `x` is at most the corresponding prefix
sum of `y`, and their total sums are equal. -/
def Majorizes {m : ℕ} (x y : Fin m → ℝ) : Prop :=
  Antitone x ∧
  Antitone y ∧
  (∀ k : ℕ, k ≤ m →
    (∑ i : Fin m, if (i : ℕ) < k then x i else 0) ≤
      ∑ i : Fin m, if (i : ℕ) < k then y i else 0) ∧
  ∑ i : Fin m, x i = ∑ i : Fin m, y i

/-- Fundamental tangent inequality for `Real.negMulLog`:
for every `x > 0` and `y ≥ 0`,
`Real.negMulLog x - Real.negMulLog y ≥ (-Real.log x - 1) * (x - y)`. -/
theorem negMulLog_sub_ge_tangent {x y : ℝ} (hx : 0 < x) (hy : 0 ≤ y) :
    (-Real.log x - 1) * (x - y) ≤ Real.negMulLog x - Real.negMulLog y := by
  rcases eq_or_lt_of_le hy with rfl | hy_pos
  · unfold Real.negMulLog
    simp only [zero_mul, neg_zero, sub_zero]
    linarith
  · have hlog : Real.log (x / y) ≤ x / y - 1 := Real.log_le_sub_one_of_pos (div_pos hx hy_pos)
    rw [Real.log_div hx.ne' hy_pos.ne'] at hlog
    have hmul := mul_le_mul_of_nonneg_left hlog hy_pos.le
    have hcancel : y * (x / y - 1) = x - y := by field_simp [hy_pos.ne']
    rw [hcancel] at hmul
    unfold Real.negMulLog
    nlinarith

/-- Discrete Abel summation identity for prefixes of length `r ≤ m`:
`∑_{i < r} d_i * a_i = ∑_{k < r - 1} (d_k - d_{k+1}) * S_{k+1} + d_{r-1} * S_r`
where `S_j = ∑_{i < j} a_i`. -/
lemma abel_summation_prefix {m : ℕ} (d a : Fin m → ℝ) (r : ℕ) (hr : 0 < r) (hrm : r ≤ m) :
    (∑ i : Fin m, if (i : ℕ) < r then d i * a i else 0) =
      (∑ k : Fin (r - 1),
          (d ⟨k.1, by omega⟩ - d ⟨k.1 + 1, by omega⟩) *
            (∑ i : Fin m, if (i : ℕ) < k.1 + 1 then a i else 0)) +
        d ⟨r - 1, by omega⟩ * (∑ i : Fin m, if (i : ℕ) < r then a i else 0) := by
  induction r with
  | zero => exact absurd hr (lt_irrefl 0)
  | succ r' ih =>
    cases r' with
    | zero =>
      have h0 : ∀ f : Fin m → ℝ, (∑ i : Fin m, if (i : ℕ) < 1 then f i else 0) = f ⟨0, by omega⟩ := by
        intro f
        have hpt : ∀ i : Fin m,
            (if (i : ℕ) < 1 then f i else 0) = if i = ⟨0, by omega⟩ then f i else 0 := by
          intro i
          by_cases h : i = ⟨0, by omega⟩
          · rw [h]; simp
          · have hne : (i : ℕ) ≠ 0 := fun h0 => h (Fin.ext h0)
            have hnot : ¬((i : ℕ) < 1) := by omega
            simp [h, hnot]
        simp_rw [hpt, Finset.sum_ite_eq']
        simp
      rw [h0 (fun i => d i * a i), h0 a]
      simp
    | succ r'' =>
      set s := r'' + 1
      have hs_pos : 0 < s := Nat.succ_pos r''
      have hs_le : s ≤ m := by omega
      have hih := ih hs_pos hs_le
      let idx : Fin m := ⟨s, by omega⟩
      have hsplit : ∀ f : Fin m → ℝ,
          (∑ i : Fin m, if (i : ℕ) < s + 1 then f i else 0) =
            (∑ i : Fin m, if (i : ℕ) < s then f i else 0) + f idx := by
        intro f
        have hpt : ∀ i : Fin m,
            (if (i : ℕ) < s + 1 then f i else 0) =
              (if (i : ℕ) < s then f i else 0) + (if i = idx then f i else 0) := by
          intro i
          by_cases hlt : (i : ℕ) < s
          · have hne : i ≠ idx := fun h => by
              have : (i : ℕ) = s := congrArg Fin.val h
              omega
            have hlt1 : (i : ℕ) < s + 1 := Nat.lt_succ_of_lt hlt
            simp [hlt, hlt1, hne]
          · by_cases heq : i = idx
            · rw [heq]
              simp [idx]
            · have hne_val : (i : ℕ) ≠ s := fun hv => heq (Fin.ext hv)
              have hnot : ¬((i : ℕ) < s + 1) := by omega
              simp [hlt, heq, hnot]
        simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_ite_eq']
        simp
      have hsum_succ :
          (∑ k : Fin s,
              (d ⟨k.1, by omega⟩ - d ⟨k.1 + 1, by omega⟩) *
                (∑ i : Fin m, if (i : ℕ) < k.1 + 1 then a i else 0)) =
            (∑ k : Fin (s - 1),
                (d ⟨k.1, by omega⟩ - d ⟨k.1 + 1, by omega⟩) *
                  (∑ i : Fin m, if (i : ℕ) < k.1 + 1 then a i else 0)) +
              (d ⟨s - 1, by omega⟩ - d ⟨s, by omega⟩) *
                (∑ i : Fin m, if (i : ℕ) < s then a i else 0) := by
        have hfin : ∑ k : Fin (r'' + 1),
              (d ⟨k.1, by omega⟩ - d ⟨k.1 + 1, by omega⟩) *
                (∑ i : Fin m, if (i : ℕ) < k.1 + 1 then a i else 0) =
            (∑ k : Fin r'',
                (d ⟨k.1, by omega⟩ - d ⟨k.1 + 1, by omega⟩) *
                  (∑ i : Fin m, if (i : ℕ) < k.1 + 1 then a i else 0)) +
              (d ⟨r'', by omega⟩ - d ⟨r'' + 1, by omega⟩) *
                (∑ i : Fin m, if (i : ℕ) < r'' + 1 then a i else 0) :=
          Fin.sum_univ_castSucc _
        simpa [s] using hfin
      rw [hsplit (fun i => d i * a i), hih, hsplit a]
      have hsub_eq : s + 1 - 1 = s := Nat.add_sub_cancel s 1
      change (∑ k : Fin (s - 1),
            (d ⟨k.1, by omega⟩ - d ⟨k.1 + 1, by omega⟩) *
              (∑ i : Fin m, if (i : ℕ) < k.1 + 1 then a i else 0)) +
          d ⟨s - 1, by omega⟩ * (∑ i : Fin m, if (i : ℕ) < s then a i else 0) +
          d ⟨s, by omega⟩ * a ⟨s, by omega⟩ =
        (∑ k : Fin s,
            (d ⟨k.1, by omega⟩ - d ⟨k.1 + 1, by omega⟩) *
              (∑ i : Fin m, if (i : ℕ) < k.1 + 1 then a i else 0)) +
          d ⟨s, by omega⟩ * ((∑ i : Fin m, if (i : ℕ) < s then a i else 0) + a ⟨s, by omega⟩)
      rw [hsum_succ]
      ring

/-- Unconditional Schur concavity of Shannon entropy (Sec. II, p. 3 of arXiv:1412.7065v2):
for any two nonnegative non-increasing finite vectors `x, y : Fin m → ℝ` with `x ≺ y`,
`shannonEntropyNat y ≤ shannonEntropyNat x`. -/
theorem shannonEntropyNat_schur_concave {m : ℕ} {x y : Fin m → ℝ}
    (hx0 : ∀ i, 0 ≤ x i) (hy0 : ∀ i, 0 ≤ y i) (hmaj : Majorizes x y) :
    shannonEntropyNat y ≤ shannonEntropyNat x := by
  classical
  obtain ⟨hx_anti, hy_anti, hpref, htot⟩ := hmaj
  -- Count positive entries of x; since x is antitone and nonnegative, x i > 0 ↔ i.1 < r.
  let posSet : Finset (Fin m) := Finset.univ.filter fun i : Fin m => 0 < x i
  set r : ℕ := posSet.card
  have hrm : r ≤ m := by
    calc r ≤ (Finset.univ : Finset (Fin m)).card := Finset.card_filter_le _ _
      _ = m := by simp
  have hpos_iff : ∀ i : Fin m, 0 < x i ↔ (i : ℕ) < r := by
    intro i
    -- Show posSet = univ.filter (fun j => j.1 < r).
    have hpos_down : ∀ a b : Fin m, a ≤ b → 0 < x b → 0 < x a := fun a b hab hb =>
      lt_of_lt_of_le hb (hx_anti hab)
    constructor
    · intro hxi
      by_contra hnot
      have hge : r ≤ (i : ℕ) := Nat.le_of_not_lt hnot
      have hsub : (Finset.univ.filter fun j : Fin m => (j : ℕ) ≤ (i : ℕ)) ⊆ posSet := by
        intro j hj
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        exact hpos_down j i hj hxi
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter fun j : Fin m => (j : ℕ) ≤ (i : ℕ)).card = (i : ℕ) + 1 := by
        have hbij : (Finset.univ.filter fun j : Fin m => (j : ℕ) ≤ (i : ℕ)).card =
            (Finset.range ((i : ℕ) + 1)).card := by
          refine Finset.card_bij (fun j _ => (j : ℕ))
            (fun j hj => Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hj).2))
            (fun j₁ _ j₂ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
                dsimp only; have := Finset.mem_range.mp hk; omega⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      omega
    · intro hir
      by_contra hnot
      have hxi0 : x i = 0 := le_antisymm (le_of_not_gt hnot) (hx0 i)
      have hsub : posSet ⊆ Finset.univ.filter fun j : Fin m => (j : ℕ) < (i : ℕ) := by
        intro j hj
        simp only [posSet, Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
        by_contra hge
        have hij : i ≤ j := Nat.le_of_not_lt hge
        have hle := hx_anti hij
        linarith
      have hcard_le := Finset.card_le_card hsub
      have hcard_eq : (Finset.univ.filter fun j : Fin m => (j : ℕ) < (i : ℕ)).card = (i : ℕ) := by
        have hbij : (Finset.univ.filter fun j : Fin m => (j : ℕ) < (i : ℕ)).card =
            (Finset.range (i : ℕ)).card := by
          refine Finset.card_bij (fun j _ => (j : ℕ))
            (fun j hj => Finset.mem_range.mpr (Finset.mem_filter.mp hj).2)
            (fun j₁ _ j₂ _ h => Fin.ext h)
            (fun k hk => ⟨⟨k, by have := Finset.mem_range.mp hk; omega⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hk⟩, rfl⟩)
        rw [hbij, Finset.card_range]
      omega
  have hx_zero_ge : ∀ i : Fin m, ¬((i : ℕ) < r) → x i = 0 := fun i hi =>
    le_antisymm (le_of_not_gt fun hpos => hi ((hpos_iff i).mp hpos)) (hx0 i)
  -- Since x i = 0 for i ≥ r and ∑_{i<r} x i ≤ ∑_{i<r} y i ≤ ∑ y = ∑ x = ∑_{i<r} x i,
  -- we get ∑_{i<r} x i = ∑_{i<r} y i and y i = 0 for all i ≥ r!
  have hx_pref_eq_tot : (∑ i : Fin m, if (i : ℕ) < r then x i else 0) = ∑ i : Fin m, x i := by
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : (i : ℕ) < r
    · simp [hi]
    · simp [hi, hx_zero_ge i hi]
  have hy_pref_le_tot : (∑ i : Fin m, if (i : ℕ) < r then y i else 0) ≤ ∑ i : Fin m, y i := by
    refine Finset.sum_le_sum fun i _ => ?_
    split_ifs
    · exact le_rfl
    · exact hy0 i
  have hpref_r_eq :
      (∑ i : Fin m, if (i : ℕ) < r then x i else 0) =
        ∑ i : Fin m, if (i : ℕ) < r then y i else 0 := by
    have hle := hpref r hrm
    linarith
  have hy_zero_ge : ∀ i : Fin m, ¬((i : ℕ) < r) → y i = 0 := by
    have htail_zero : (∑ i : Fin m, if (i : ℕ) < r then (0 : ℝ) else y i) = 0 := by
      have hsplit : (∑ i : Fin m, y i) =
          (∑ i : Fin m, if (i : ℕ) < r then y i else 0) +
            (∑ i : Fin m, if (i : ℕ) < r then (0 : ℝ) else y i) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        split_ifs <;> ring
      linarith
    intro i hi
    have hmem := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => by split_ifs; exact le_rfl; exact hy0 j)).mp
      htail_zero i (Finset.mem_univ i)
    simpa [hi] using hmem
  rcases eq_or_lt_of_le (Nat.zero_le r) with hr0 | hr_pos
  · -- r = 0: both x and y are identically zero.
    have hx_all0 : ∀ i : Fin m, x i = 0 := fun i => hx_zero_ge i (by omega)
    have hy_all0 : ∀ i : Fin m, y i = 0 := fun i => hy_zero_ge i (by omega)
    simp [shannonEntropyNat, hx_all0, hy_all0]
  · -- r > 0: apply tangent bound on i < r and Abel summation!
    let d : Fin m → ℝ := fun i => -Real.log (x i) - 1
    have hdiff_eq :
        shannonEntropyNat x - shannonEntropyNat y =
          ∑ i : Fin m, if (i : ℕ) < r then (Real.negMulLog (x i) - Real.negMulLog (y i)) else 0 := by
      unfold shannonEntropyNat
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : (i : ℕ) < r
      · simp [hi]
      · simp [hi, hx_zero_ge i hi, hy_zero_ge i hi]
    have htan_sum :
        (∑ i : Fin m, if (i : ℕ) < r then d i * (x i - y i) else 0) ≤
          ∑ i : Fin m, if (i : ℕ) < r then (Real.negMulLog (x i) - Real.negMulLog (y i)) else 0 := by
      refine Finset.sum_le_sum fun i _ => ?_
      by_cases hi : (i : ℕ) < r
      · simp only [hi, ↓reduceIte]
        exact negMulLog_sub_ge_tangent ((hpos_iff i).mpr hi) (hy0 i)
      · simp [hi]
    have habel := abel_summation_prefix d (fun i => x i - y i) r hr_pos hrm
    have hlast_zero : (∑ i : Fin m, if (i : ℕ) < r then (x i - y i) else 0) = 0 := by
      have hsub : (∑ i : Fin m, if (i : ℕ) < r then (x i - y i) else 0) =
          (∑ i : Fin m, if (i : ℕ) < r then x i else 0) -
            ∑ i : Fin m, if (i : ℕ) < r then y i else 0 := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
      linarith
    have habel_nn : 0 ≤ ∑ i : Fin m, if (i : ℕ) < r then d i * (x i - y i) else 0 := by
      rw [habel, hlast_zero, mul_zero, add_zero]
      refine Finset.sum_nonneg fun k _ => ?_
      have hk1_pos : 0 < x ⟨k.1 + 1, by omega⟩ := (hpos_iff _).mpr (by dsimp only; omega)
      have hx_le : x ⟨k.1 + 1, by omega⟩ ≤ x ⟨k.1, by omega⟩ :=
        hx_anti (show (⟨k.1, by omega⟩ : Fin m) ≤ ⟨k.1 + 1, by omega⟩ from Nat.le_succ _)
      have hd_nonpos : d ⟨k.1, by omega⟩ - d ⟨k.1 + 1, by omega⟩ ≤ 0 := by
        simp only [d]
        have hlog_le : Real.log (x ⟨k.1 + 1, by omega⟩) ≤ Real.log (x ⟨k.1, by omega⟩) :=
          Real.log_le_log hk1_pos hx_le
        linarith
      have hS_nonpos : (∑ i : Fin m, if (i : ℕ) < k.1 + 1 then (x i - y i) else 0) ≤ 0 := by
        have hsub : (∑ i : Fin m, if (i : ℕ) < k.1 + 1 then (x i - y i) else 0) =
            (∑ i : Fin m, if (i : ℕ) < k.1 + 1 then x i else 0) -
              ∑ i : Fin m, if (i : ℕ) < k.1 + 1 then y i else 0 := by
          rw [← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun i _ => by split_ifs <;> ring
        have hle := hpref (k.1 + 1) (by omega)
        linarith
      exact mul_nonneg_of_nonpos_of_nonpos hd_nonpos hS_nonpos
    linarith

/-- Direct-sum strong majorization entropic uncertainty corollary (Theorem 3, Eq. (9) of
arXiv:1412.7065v2): if the non-increasing rearrangement `z` of `p ⊕ q` is majorized by
`w = (1, r₁, …, r_K)` (with `w 0 = 1`), then `shannonEntropyNat r ≤ shannonEntropyNat z`
(and hence `H(r) ≤ H(p) + H(q)`). -/
theorem theorem3_direct_sum_entropy_bound {K : ℕ} {z : Fin (K + 1) → ℝ} {r : Fin K → ℝ}
    (hz0 : ∀ i, 0 ≤ z i) (hr0 : ∀ j, 0 ≤ r j)
    (hmaj : Majorizes z (Fin.cons 1 r)) :
    shannonEntropyNat r ≤ shannonEntropyNat z := by
  have hschur := shannonEntropyNat_schur_concave hz0
    (fun i => Fin.cases (by norm_num) hr0 i) hmaj
  have hcons : shannonEntropyNat (Fin.cons 1 r) = shannonEntropyNat r := by
    unfold shannonEntropyNat
    rw [Fin.sum_univ_succ]
    simp [Real.negMulLog]
  rwa [hcons] at hschur

end SchurConcavity

section Proposition12

/-- For every `N × N` unitary matrix `U` (`N ≥ 1`), the maximum squared entry satisfies
`1 / N ≤ max_{i,j} |U_{ij}|²` (used in Proposition 12 to show `R₁ = ((1 + c)/2)² ≥ 1/4`). -/
theorem unitary_max_entry_sq_ge_inv {N : ℕ} (hN : 0 < N) (U : Matrix (Fin N) (Fin N) ℂ)
    (hU : Uᴴ * U = 1) :
    ∃ i j : Fin N, (1 : ℝ) / (N : ℝ) ≤ ‖U i j‖ ^ 2 := by
  -- The sum of squared norms of column 0 equals (Uᴴ * U)_{0,0} = 1.
  let j0 : Fin N := ⟨0, hN⟩
  have hcol : ∑ i : Fin N, ‖U i j0‖ ^ 2 = 1 := by
    have hdiag : (Uᴴ * U) j0 j0 = 1 := by rw [hU]; simp
    have hre : ((Uᴴ * U) j0 j0).re = 1 := by rw [hdiag]; simp
    rw [Matrix.mul_apply] at hre
    have hterm : ∀ i : Fin N, (Uᴴ j0 i * U i j0).re = ‖U i j0‖ ^ 2 := by
      intro i
      rw [Matrix.conjTranspose_apply, Complex.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [Complex.re_sum] at hre
    simp_rw [hterm] at hre
    exact hre
  by_contra hno
  push Not at hno
  have hlt : ∑ i : Fin N, ‖U i j0‖ ^ 2 < ∑ _i : Fin N, (1 : ℝ) / (N : ℝ) := by
    refine Finset.sum_lt_sum_of_nonempty ?_ fun i _ => hno i j0
    exact ⟨j0, Finset.mem_univ j0⟩
  have hsum_inv : ∑ _i : Fin N, (1 : ℝ) / (N : ℝ) = 1 := by
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    exact mul_one_div_cancel hNpos.ne'
  linarith

/-- For any `c ≥ 0`, `R₁ = ((1 + c) / 2)² ≥ 1 / 4`. -/
theorem tensor_majorization_R1_ge_quarter {c : ℝ} (hc : 0 ≤ c) :
    (1 / 4 : ℝ) ≤ ((1 + c) / 2) ^ 2 := by
  nlinarith

/-- Exact derivative of the Appendix D upper-bound function
`f(t) = binaryEntropyNat t + (1 - t) * log(N - 1)` on `(0, 1)`. -/
private lemma hasDerivAt_prop12_bound {N : ℕ} (hN : 2 ≤ N) {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    HasDerivAt (fun x : ℝ => binaryEntropyNat x + (1 - x) * Real.log ((N : ℝ) - 1))
      (Real.log ((1 - t) / (((N : ℝ) - 1) * t))) t := by
  have h1t : 0 < 1 - t := by linarith
  have hN1 : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have h1 : HasDerivAt Real.negMulLog (-Real.log t - 1) t := Real.hasDerivAt_negMulLog ht0.ne'
  have h2 : HasDerivAt (fun x : ℝ => Real.negMulLog (1 - x))
      ((-Real.log (1 - t) - 1) * (-1)) t :=
    HasDerivAt.comp t (Real.hasDerivAt_negMulLog h1t.ne') ((hasDerivAt_id t).const_sub (1 : ℝ))
  have h3 : HasDerivAt (fun x : ℝ => (1 - x) * Real.log ((N : ℝ) - 1))
      ((-1) * Real.log ((N : ℝ) - 1)) t :=
    ((hasDerivAt_id t).const_sub (1 : ℝ)).mul_const (Real.log ((N : ℝ) - 1))
  have hcomb := (h1.add h2).add h3
  have hfun : ((Real.negMulLog + fun x : ℝ => Real.negMulLog (1 - x)) +
      fun x : ℝ => (1 - x) * Real.log ((N : ℝ) - 1)) =
      fun x : ℝ => binaryEntropyNat x + (1 - x) * Real.log ((N : ℝ) - 1) := by
    funext x; rfl
  have hval : (-Real.log t - 1) + (-Real.log (1 - t) - 1) * (-1) + (-1) * Real.log ((N : ℝ) - 1) =
      Real.log ((1 - t) / (((N : ℝ) - 1) * t)) := by
    rw [Real.log_div h1t.ne' (mul_pos hN1 ht0).ne', Real.log_mul hN1.ne' ht0.ne']
    ring
  rw [hfun, hval] at hcomb
  exact hcomb

/-- **Proposition 12** (Sec. IV, Eq. (27) and Appendix D, Eqs. (D4)–(D8) of arXiv:1412.7065v2):
for every dimension `N ≥ 4` and every probability distribution `Q : Fin N → ℝ` whose first
atom satisfies `Q 0 ≥ 1 / 4` (which holds for the tensor-product majorization vector
`Q = (R₁, R₂ - R₁, …, R_N - R_{N-1})` of ANY `N × N` unitary matrix `U`),
`H(Q) ≤ (3 / 4) * ln(N - 1) + (1 / 4) * ln 4 + (3 / 4) * ln(4 / 3)`. -/
theorem proposition12_tensor_majorization_ceiling {N : ℕ} (hN : 4 ≤ N)
    {Q : Fin N → ℝ} (hQ0 : ∀ i, 0 ≤ Q i) (hQsum : ∑ i, Q i = 1)
    (hfirst : (1 / 4 : ℝ) ≤ Q ⟨0, by omega⟩) :
    shannonEntropyNat Q ≤
      (3 / 4 : ℝ) * Real.log ((N : ℝ) - 1) +
        (1 / 4 : ℝ) * Real.log 4 + (3 / 4 : ℝ) * Real.log (4 / 3) := by
  set q1 : ℝ := Q ⟨0, by omega⟩
  have hq1_le1 : q1 ≤ 1 := by
    calc q1 ≤ ∑ i : Fin N, Q i := Finset.single_le_sum (fun i _ => hQ0 i) (Finset.mem_univ _)
      _ = 1 := hQsum
  have hN1_ge3 : (3 : ℝ) ≤ (N : ℝ) - 1 := by
    have : (4 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hN1_pos : (0 : ℝ) < (N : ℝ) - 1 := by linarith
  -- Step 1 (Eq. D8): H(Q) ≤ binaryEntropyNat q1 + (1 - q1) * ln(N - 1) via concavity of negMulLog.
  let tail : Finset (Fin N) := Finset.univ.erase ⟨0, by omega⟩
  have htail_card : tail.card = N - 1 := by
    simp [tail]
  have htail_sum : ∑ i ∈ tail, Q i = 1 - q1 := by
    have hadd := Finset.add_sum_erase (Finset.univ : Finset (Fin N)) Q (Finset.mem_univ ⟨0, by omega⟩)
    linarith
  have hstep_D8 :
      shannonEntropyNat Q ≤ binaryEntropyNat q1 + (1 - q1) * Real.log ((N : ℝ) - 1) := by
    have hsplit : shannonEntropyNat Q = Real.negMulLog q1 + ∑ i ∈ tail, Real.negMulLog (Q i) := by
      unfold shannonEntropyNat
      exact (Finset.add_sum_erase Finset.univ (fun i => Real.negMulLog (Q i))
        (Finset.mem_univ ⟨0, by omega⟩)).symm
    rw [hsplit]
    unfold binaryEntropyNat
    -- By concavity of Real.negMulLog on [0, ∞) with uniform weights 1 / (N - 1) on tail:
    have hweights_nn : ∀ i ∈ tail, (0 : ℝ) ≤ 1 / ((N : ℝ) - 1) := fun _ _ =>
      div_nonneg zero_le_one hN1_pos.le
    have hweights_sum : ∑ _i ∈ tail, (1 : ℝ) / ((N : ℝ) - 1) = 1 := by
      rw [Finset.sum_const, htail_card, nsmul_eq_mul, Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
      exact mul_one_div_cancel hN1_pos.ne'
    have hjensen := Real.concaveOn_negMulLog.le_map_sum hweights_nn hweights_sum
      (fun i _ => hQ0 i)
    have havg : ∑ i ∈ tail, (1 / ((N : ℝ) - 1)) • Q i = (1 - q1) / ((N : ℝ) - 1) := by
      simp only [smul_eq_mul, ← Finset.mul_sum, htail_sum]
      ring
    rw [havg] at hjensen
    have havg_lhs : ∑ i ∈ tail, (1 / ((N : ℝ) - 1)) • Real.negMulLog (Q i) =
        (∑ i ∈ tail, Real.negMulLog (Q i)) / ((N : ℝ) - 1) := by
      simp only [smul_eq_mul, ← Finset.mul_sum]
      ring
    rw [havg_lhs, div_le_iff₀ hN1_pos] at hjensen
    have hmul_rhs :
        Real.negMulLog ((1 - q1) / ((N : ℝ) - 1)) * ((N : ℝ) - 1) =
          Real.negMulLog (1 - q1) + (1 - q1) * Real.log ((N : ℝ) - 1) := by
      rcases eq_or_lt_of_le (show 0 ≤ 1 - q1 by linarith) with h0 | hpos
      · have h1q : 1 - q1 = 0 := h0.symm
        simp [h1q, Real.negMulLog]
      · unfold Real.negMulLog
        rw [Real.log_div hpos.ne' hN1_pos.ne']
        field_simp [hN1_pos.ne']
        ring
    linarith
  -- Step 2: f(t) = binaryEntropyNat t + (1 - t) * ln(N - 1) is antitone on [1/4, 1] (since 1/N ≤ 1/4).
  let f : ℝ → ℝ := fun t => binaryEntropyNat t + (1 - t) * Real.log ((N : ℝ) - 1)
  have hf_cont : ContinuousOn f (Set.Icc (1 / 4 : ℝ) 1) := by
    refine Continuous.continuousOn ?_
    unfold f binaryEntropyNat
    exact (Real.continuous_negMulLog.add
      (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).add
      ((continuous_const.sub continuous_id).mul continuous_const)
  have hf_anti : AntitoneOn f (Set.Icc (1 / 4 : ℝ) 1) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc (1 / 4 : ℝ) 1) hf_cont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hasDerivAt_prop12_bound (by omega) (by linarith [ht.1]) ht.2).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Icc] at ht
      have ht0 : 0 < t := by linarith [ht.1]
      rw [(hasDerivAt_prop12_bound (by omega) ht0 ht.2).deriv]
      apply Real.log_nonpos (div_nonneg (by linarith [ht.2]) (mul_pos hN1_pos ht0).le)
      rw [div_le_one (mul_pos hN1_pos ht0)]
      nlinarith [ht.1, hN1_ge3]
  have hf_le : f q1 ≤ f (1 / 4 : ℝ) :=
    hf_anti ⟨le_rfl, by norm_num⟩ ⟨hfirst, hq1_le1⟩ hfirst
  -- Step 3: simplify f(1/4) to (3/4) ln(N - 1) + (1/4) ln 4 + (3/4) ln(4/3).
  have hf_quarter :
      f (1 / 4 : ℝ) =
        (3 / 4 : ℝ) * Real.log ((N : ℝ) - 1) +
          (1 / 4 : ℝ) * Real.log 4 + (3 / 4 : ℝ) * Real.log (4 / 3) := by
    unfold f binaryEntropyNat Real.negMulLog
    have h14 : (1 / 4 : ℝ) = (4 : ℝ)⁻¹ := by norm_num
    have h34 : (1 - (1 / 4 : ℝ)) = (4 / 3 : ℝ)⁻¹ := by norm_num
    have h34' : (1 - (1 / 4 : ℝ)) = (3 / 4 : ℝ) := by norm_num
    rw [h34']
    conv_lhs =>
      rw [show Real.log (1 / 4 : ℝ) = -Real.log 4 by rw [h14, Real.log_inv],
        show Real.log (3 / 4 : ℝ) = -Real.log (4 / 3) by
          rw [show (3 / 4 : ℝ) = (4 / 3 : ℝ)⁻¹ by norm_num, Real.log_inv]]
    ring
  linarith

end Proposition12

section ColesPianiAndWehnerWinter

/-- Maassen–Uffink bound `B_MU(c) = -ln(c²)` (Eq. (1) of arXiv:1412.7065v2). -/
def boundMU (c : ℝ) : ℝ := -Real.log (c ^ 2)

/-- Coles–Piani improved bound `B_CP(c, c₂) = -ln(c²) + ((1 - c) / 2) * ln(c² / c₂²)`
(Eq. (2) of arXiv:1412.7065v2). -/
def boundCP (c c2 : ℝ) : ℝ :=
  -Real.log (c ^ 2) + ((1 - c) / 2) * Real.log (c ^ 2 / c2 ^ 2)

/-- Coles–Piani bound dominates Maassen–Uffink whenever `0 < c₂ ≤ c ≤ 1` (Sec. II, Eq. (2)). -/
theorem boundMU_le_boundCP {c c2 : ℝ} (hc2 : 0 < c2) (hcc2 : c2 ≤ c) (hc1 : c ≤ 1) :
    boundMU c ≤ boundCP c c2 := by
  unfold boundMU boundCP
  have h1 : 0 ≤ (1 - c) / 2 := by linarith
  have h2 : 0 ≤ Real.log (c ^ 2 / c2 ^ 2) := by
    apply Real.log_nonneg
    rw [one_le_div (sq_pos_of_pos hc2)]
    nlinarith
  linarith [mul_nonneg h1 h2]

/-- Maximum Shannon entropy bound: any finite probability distribution on `Fin N` (`N ≥ 1`)
has Shannon entropy in nats at most `ln N`. -/
theorem shannonEntropyNat_le_log_card {N : ℕ} (hN : 0 < N) {p : Fin N → ℝ}
    (hp0 : ∀ i, 0 ≤ p i) (hpsum : ∑ i, p i = 1) :
    shannonEntropyNat p ≤ Real.log (N : ℝ) := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hweights_nn : ∀ _i ∈ (Finset.univ : Finset (Fin N)), (0 : ℝ) ≤ 1 / (N : ℝ) :=
    fun _ _ => div_nonneg zero_le_one hN_pos.le
  have hweights_sum : ∑ _i ∈ (Finset.univ : Finset (Fin N)), (1 : ℝ) / (N : ℝ) = 1 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    exact mul_one_div_cancel hN_pos.ne'
  have hjensen := Real.concaveOn_negMulLog.le_map_sum hweights_nn hweights_sum (fun i _ => hp0 i)
  have havg : ∑ i : Fin N, (1 / (N : ℝ)) • p i = 1 / (N : ℝ) := by
    simp only [smul_eq_mul, ← Finset.mul_sum, hpsum, mul_one]
  rw [havg] at hjensen
  have hlhs : ∑ i : Fin N, (1 / (N : ℝ)) • Real.negMulLog (p i) = shannonEntropyNat p / (N : ℝ) := by
    unfold shannonEntropyNat
    simp only [smul_eq_mul, ← Finset.mul_sum]
    ring
  rw [hlhs, div_le_iff₀ hN_pos] at hjensen
  have hrhs : Real.negMulLog (1 / (N : ℝ)) * (N : ℝ) = Real.log (N : ℝ) := by
    unfold Real.negMulLog
    rw [one_div, Real.log_inv]
    field_simp [hN_pos.ne']
  linarith

/-- Deterministic Wehner–Winter upper bound for any `L ≥ 1` measurements in dimension `N ≥ 1`:
evaluating on a basis state of the first measurement gives `H(p^(1)) = 0` and `H(p^(i)) ≤ ln N`
for `i ≥ 2`, hence `(1 / L) ∑_{i=1}^L H(p^(i)) ≤ ((L - 1) / L) * ln N`. -/
theorem wehner_winter_upper_bound {L N : ℕ} (hL : 0 < L) (hN : 0 < N)
    (P : Fin L → Fin N → ℝ)
    (hP0 : ∀ l j, 0 ≤ P l j) (hPsum : ∀ l, ∑ j, P l j = 1)
    (hbasis : shannonEntropyNat (P ⟨0, hL⟩) = 0) :
    (1 / (L : ℝ)) * (∑ l : Fin L, shannonEntropyNat (P l)) ≤
      (((L : ℝ) - 1) / (L : ℝ)) * Real.log (N : ℝ) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (Fin L))
    (fun l => shannonEntropyNat (P l)) (Finset.mem_univ ⟨0, hL⟩)
  have htail_le : ∑ l ∈ (Finset.univ : Finset (Fin L)).erase ⟨0, hL⟩, shannonEntropyNat (P l) ≤
      ((L : ℝ) - 1) * Real.log (N : ℝ) := by
    calc ∑ l ∈ (Finset.univ : Finset (Fin L)).erase ⟨0, hL⟩, shannonEntropyNat (P l)
        ≤ ∑ _l ∈ (Finset.univ : Finset (Fin L)).erase ⟨0, hL⟩, Real.log (N : ℝ) :=
          Finset.sum_le_sum fun l _ => shannonEntropyNat_le_log_card hN (hP0 l) (hPsum l)
      _ = (((Finset.univ : Finset (Fin L)).erase ⟨0, hL⟩).card : ℝ) * Real.log (N : ℝ) := by
          simp [nsmul_eq_mul]
      _ = ((L : ℝ) - 1) * Real.log (N : ℝ) := by
          simp [Nat.cast_sub (Nat.succ_le_of_lt hL)]
  have hsum_le : ∑ l : Fin L, shannonEntropyNat (P l) ≤ ((L : ℝ) - 1) * Real.log (N : ℝ) := by
    linarith
  calc (1 / (L : ℝ)) * (∑ l : Fin L, shannonEntropyNat (P l))
      ≤ (1 / (L : ℝ)) * (((L : ℝ) - 1) * Real.log (N : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum_le (div_nonneg zero_le_one hL_pos.le)
    _ = (((L : ℝ) - 1) / (L : ℝ)) * Real.log (N : ℝ) := by ring

/-- **Corollary 18** (Wehner–Winter conjecture limit theorem, Sec. V, Eqs. (68)–(69) of
arXiv:1412.7065v2):
if `M(N)` denotes `max_{U₁,…,U_L} min_ψ (1 / L) ∑_i H(p^(ψ,i))` and satisfies both the
deterministic upper bound `M(N) ≤ ((L - 1) / L) ln N` and the Theorem 16 existence lower bound
`((L - 1) / L) ln N - C₃ ≤ M(N)` for all sufficiently large `N`, then the normalized Wehner–Winter
constant converges to `h(L) = 1 - 1 / L`:
`Tendsto (fun N => M N / Real.log N) atTop (nhds (1 - 1 / L))`. -/
theorem corollary18_wehner_winter_limit {L : ℕ} (hL : 2 ≤ L) (C3 : ℝ) (M : ℕ → ℝ)
    (hupper : ∀ᶠ N : ℕ in atTop, M N ≤ (((L : ℝ) - 1) / (L : ℝ)) * Real.log (N : ℝ))
    (hlower : ∀ᶠ N : ℕ in atTop, (((L : ℝ) - 1) / (L : ℝ)) * Real.log (N : ℝ) - C3 ≤ M N) :
    Tendsto (fun N : ℕ => M N / Real.log (N : ℝ)) atTop (nhds (1 - 1 / (L : ℝ))) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by
    have : (2 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
    linarith
  have htarget : ((L : ℝ) - 1) / (L : ℝ) = 1 - 1 / (L : ℝ) := by
    field_simp [hL_pos.ne']
  have hlog_pos_ev : ∀ᶠ N : ℕ in atTop, 0 < Real.log (N : ℝ) := by
    filter_upwards [eventually_ge_atTop 2] with N hN
    exact Real.log_pos (by exact_mod_cast (Nat.lt_of_lt_of_le Nat.one_lt_two hN))
  have hle_ev : ∀ᶠ N : ℕ in atTop, M N / Real.log (N : ℝ) ≤ 1 - 1 / (L : ℝ) := by
    filter_upwards [hupper, hlog_pos_ev] with N hup hlp
    rw [div_le_iff₀ hlp, ← htarget]
    exact hup
  have hge_ev : ∀ᶠ N : ℕ in atTop, (1 - 1 / (L : ℝ)) - C3 / Real.log (N : ℝ) ≤ M N / Real.log (N : ℝ) := by
    filter_upwards [hlower, hlog_pos_ev] with N hlo hlp
    rw [← htarget, le_div_iff₀ hlp, sub_mul, div_mul_cancel₀ _ hlp.ne']
    exact hlo
  have hlog_atTop : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hC3_zero : Tendsto (fun N : ℕ => C3 / Real.log (N : ℝ)) atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop hlog_atTop
  have hlow_lim : Tendsto (fun N : ℕ => (1 - 1 / (L : ℝ)) - C3 / Real.log (N : ℝ)) atTop
      (nhds (1 - 1 / (L : ℝ))) := by
    simpa using tendsto_const_nhds.sub hC3_zero
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow_lim tendsto_const_nhds hge_ev hle_ev

end ColesPianiAndWehnerWinter

end QatlibQuantumInformation.Papers.AsympEUR15
