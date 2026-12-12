module

public import QatlibQuantumInformation.Papers.JointLocMeas11.WidthBridge

@[expose] public section

/-!
# Werner Geometric Distance, l∞ Distance, and the C³ Converse Counterexample

Formalization of Sections IV–V (Proposition 1, Theorems 3–4, Corollary 1, and the Section V
three-dimensional counterexample) of:
Takayuki Miyadera, *Uncertainty Relations for Joint Localizability and Joint Measurability in
Finite-Dimensional Systems*, J. Math. Phys. 52, 072105 (2011), doi:10.1063/1.3614503,
arXiv:1104.2096v2.

## Main results
* `IsLipschitz1`, `wernerDist`, `proposition1_werner_errorBar_le` (Sec. IV.A, Proposition 1):
  Busch–Pearson bound `W_ε(E₁, E) ≤ (2 / ε) D_W(E₁, E)` for any POVM `E₁` and PVM `E` on a finite
  metric space.
* `theorem3_werner_joint_measurability` (Theorem 3): for any PVMs `A, B` and approximate joint
  POVM `M`, there exists a state `ρ` with `D_W(M₁, A) ≥ (ε₁ / 2) W_{ε₁+ε₂}(ρ^A)` and
  `D_W(M₂, B) ≥ (ε₂ / 2) W_{ε₁+ε₂}(ρ^B)`.
* `linfDist`, `minLocErr`, `theorem4_linf_joint_measurability`, `corollary1_linf_overlap_bound`
  (Sec. IV.B, Theorem 4 & Corollary 1): `l∞`-distance trade-off
  `D_∞(M₁, A) + D_∞(M₂, B) ≥ LE(ρ^A) + LE(ρ^B) ≥ 1 - max_{x,y} c_{x,y}`.
* `sec5_c3_jointly_localizable_not_jointly_measurable` (Sec. V): explicit pair of 3-outcome PVMs
  on `ℂ³ = ℂ ⊕ ℂ²` that admit a simultaneous sharp eigenstate (`|0⟩`) yet are not jointly
  measurable.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.JointLocMeas11

open scoped BigOperators ComplexOrder RealInnerProductSpace Matrix
open QatlibQuantumInformation.Concepts.POVM

/-! ### Section IV.A: Werner's geometric distance, Proposition 1, and Theorem 3 -/

section WernerDistance

variable {Ω ΩA ΩB d : Type} [Fintype Ω] [Fintype ΩA] [Fintype ΩB] [Fintype d] [DecidableEq d]

/-- The 1-Lipschitz ball `Λ = {f : Ω → ℝ | ∀ x y, |f x - f y| ≤ d(x, y)}` (Sec. IV.A). -/
def IsLipschitz1 (m : FiniteMetric Ω) (f : Ω → ℝ) : Prop :=
  ∀ x y : Ω, |f x - f y| ≤ m.dist x y

omit [Fintype Ω] in
/-- Distance from a fixed base point `x₀` is 1-Lipschitz. -/
theorem dist_isLipschitz1 (m : FiniteMetric Ω) (x₀ : Ω) :
    IsLipschitz1 m (fun y => m.dist x₀ y) := by
  intro y z
  rw [abs_le]
  constructor
  · have h := m.triangle x₀ y z
    linarith
  · have h := m.triangle x₀ z y
    rw [m.symm z y] at h
    linarith

/-- Werner's geometric distance `D_W(F₁, F₂)` between two POVMs on a finite metric space `(Ω, m)`
(Sec. IV.A): the supremum over states `ρ` and 1-Lipschitz functions `f ∈ Λ` of
`|∑ x, f(x) (Tr(ρ F₁(x)) - Tr(ρ F₂(x)))|`. -/
def wernerDist (m : FiniteMetric Ω) (F₁ F₂ : POVM Ω d) : ℝ :=
  sSup {r : ℝ | ∃ (ρ : MState d) (f : Ω → ℝ), IsLipschitz1 m f ∧
    r = |∑ x : Ω, f x * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ))|}

/-- The set defining `wernerDist` is bounded above by `coverDiam m` (since subtracting `f(x₀)`
leaves the zero-sum expectation unchanged and `|f(x) - f(x₀)| ≤ coverDiam m / 2`). -/
theorem wernerDist_bddAbove (m : FiniteMetric Ω) (F₁ F₂ : POVM Ω d) :
    BddAbove {r : ℝ | ∃ (ρ : MState d) (f : Ω → ℝ), IsLipschitz1 m f ∧
      r = |∑ x : Ω, f x * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ))|} := by
  refine ⟨coverDiam m, ?_⟩
  rintro r ⟨ρ, f, hf, rfl⟩
  by_cases hne : Nonempty Ω
  · let x₀ : Ω := Classical.arbitrary Ω
    have hshift :
        ∑ x : Ω, f x * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ)) =
          ∑ x : Ω, (f x - f x₀) * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ)) := by
      have hzero : ∑ x : Ω, f x₀ * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ)) = 0 := by
        rw [← Finset.mul_sum, Finset.sum_sub_distrib, (F₁.measure ρ).normalized,
          (F₂.measure ρ).normalized, sub_self, mul_zero]
      have hsub :
          ∑ x : Ω, (f x - f x₀) * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ)) =
            (∑ x : Ω, f x * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ))) -
              ∑ x : Ω, f x₀ * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ)) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by ring
      linarith
    rw [hshift]
    have hbound : ∀ x : Ω, |f x - f x₀| ≤ coverDiam m / 2 := by
      intro x
      have h1 : |f x - f x₀| ≤ m.dist x x₀ := hf x x₀
      have h2 : m.dist x x₀ ≤ coverDiam m / 2 := by
        have hmem : x₀ ∈ metricBall m x (coverDiam m) := by
          rw [metricBall_coverDiam_eq_univ]; exact Finset.mem_univ _
        exact (Finset.mem_filter.mp hmem).2
      exact h1.trans h2
    calc |∑ x : Ω, (f x - f x₀) * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ))|
        ≤ ∑ x : Ω, |(f x - f x₀) * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ))| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ x : Ω, (coverDiam m / 2) * ((F₁.measure ρ x : ℝ) + (F₂.measure ρ x : ℝ)) := by
          refine Finset.sum_le_sum fun x _ => ?_
          rw [abs_mul]
          have hdiff : |(F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ)| ≤
              (F₁.measure ρ x : ℝ) + (F₂.measure ρ x : ℝ) := by
            have h1 := (F₁.measure ρ x).zero_le_coe
            have h2 := (F₂.measure ρ x).zero_le_coe
            rw [abs_le]; constructor <;> linarith
          exact mul_le_mul (hbound x) hdiff (abs_nonneg _) (by linarith [coverDiam_nonneg m])
      _ = (coverDiam m / 2) * ((∑ x : Ω, (F₁.measure ρ x : ℝ)) + ∑ x : Ω, (F₂.measure ρ x : ℝ)) := by
          rw [← Finset.mul_sum, Finset.sum_add_distrib]
      _ = coverDiam m := by
          rw [(F₁.measure ρ).normalized, (F₂.measure ρ).normalized]; ring
  · have : IsEmpty Ω := not_nonempty_iff.mp hne
    simp [coverDiam_nonneg]

/-- Werner distance is nonnegative (whenever `d` is nonempty). -/
theorem wernerDist_nonneg [Nonempty d] (m : FiniteMetric Ω) (F₁ F₂ : POVM Ω d) :
    0 ≤ wernerDist m F₁ F₂ := by
  have hmem : (0 : ℝ) ∈ {r : ℝ | ∃ (ρ : MState d) (f : Ω → ℝ), IsLipschitz1 m f ∧
      r = |∑ x : Ω, f x * ((F₁.measure ρ x : ℝ) - (F₂.measure ρ x : ℝ))|} := by
    refine ⟨MState.uniform, fun _ => 0, fun x y => by simp [m.nonneg x y], by simp⟩
  exact le_csSup (wernerDist_bddAbove m F₁ F₂) hmem

/-- Proposition 1 (Busch–Pearson, Sec. IV.A): for any POVM `E₁`, any PVM `E` on a finite metric
space `(Ω, m)`, and any `ε ∈ (0, 1]`,
`W_ε(E₁, E) ≤ (2 / ε) D_W(E₁, E)`. -/
theorem proposition1_werner_errorBar_le [Nonempty d]
    (m : FiniteMetric Ω) (E₁ E : POVM Ω d) {ε : ℝ} (hε : 0 < ε) :
    errorBarWidth m E₁ E ε ≤ (2 / ε) * wernerDist m E₁ E := by
  classical
  set w : ℝ := (2 / ε) * wernerDist m E₁ E
  have hw_nn : 0 ≤ w := mul_nonneg (div_nonneg (by norm_num) hε.le) (wernerDist_nonneg m E₁ E)
  apply csInf_le ⟨0, fun _ h => h.1⟩
  refine ⟨hw_nn, fun x₀ ρ hρ => ?_⟩
  -- For f(y) = d(x₀, y) ∈ Λ: ∑ y, d(x₀, y) E₁(y) ≤ D_W(E₁, E)
  have hE_only : ∀ y : Ω, y ≠ x₀ → (E.measure ρ y : ℝ) = 0 := by
    intro y hy
    have hsum : ∑ z : Ω, (E.measure ρ z : ℝ) = 1 := (E.measure ρ).normalized
    have hsub : (E.measure ρ x₀ : ℝ) + (E.measure ρ y : ℝ) ≤ ∑ z : Ω, (E.measure ρ z : ℝ) := by
      have hpair : ({x₀, y} : Finset Ω) ⊆ Finset.univ := Finset.subset_univ _
      calc (E.measure ρ x₀ : ℝ) + (E.measure ρ y : ℝ)
          = ∑ z ∈ ({x₀, y} : Finset Ω), (E.measure ρ z : ℝ) := by
            rw [Finset.sum_pair hy.symm]
        _ ≤ ∑ z ∈ Finset.univ, (E.measure ρ z : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hpair fun z _ _ => (E.measure ρ z).zero_le_coe
    linarith [(E.measure ρ y).zero_le_coe]
  have hE_exp : ∑ y : Ω, m.dist x₀ y * (E.measure ρ y : ℝ) = 0 := by
    refine Finset.sum_eq_zero fun y _ => ?_
    by_cases h : y = x₀
    · rw [h, m.self_eq_zero, zero_mul]
    · rw [hE_only y h, mul_zero]
  have hDW : ∑ y : Ω, m.dist x₀ y * (E₁.measure ρ y : ℝ) ≤ wernerDist m E₁ E := by
    have hsum_eq :
        ∑ y : Ω, m.dist x₀ y * (E₁.measure ρ y : ℝ) =
          |∑ y : Ω, m.dist x₀ y * ((E₁.measure ρ y : ℝ) - (E.measure ρ y : ℝ))| := by
      have hsub :
          ∑ y : Ω, m.dist x₀ y * ((E₁.measure ρ y : ℝ) - (E.measure ρ y : ℝ)) =
            ∑ y : Ω, m.dist x₀ y * (E₁.measure ρ y : ℝ) := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, hE_exp, sub_zero]
      rw [hsub, abs_of_nonneg]
      exact Finset.sum_nonneg fun y _ => mul_nonneg (m.nonneg x₀ y) (E₁.measure ρ y).zero_le_coe
    rw [hsum_eq]
    exact le_csSup (wernerDist_bddAbove m E₁ E) ⟨ρ, fun y => m.dist x₀ y, dist_isLipschitz1 m x₀, rfl⟩
  -- Markov inequality outside metricBall m x₀ w:
  by_cases hw0 : w = 0
  · have hD0 : wernerDist m E₁ E = 0 := by
      have hpos : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε
      nlinarith
    have hall0 : ∀ y : Ω, y ≠ x₀ → (E₁.measure ρ y : ℝ) = 0 := by
      intro y hy
      have hpos_d : 0 < m.dist x₀ y :=
        lt_of_le_of_ne (m.nonneg x₀ y) (fun h => hy (m.eq_of_dist_eq_zero x₀ y h.symm).symm)
      have hle : m.dist x₀ y * (E₁.measure ρ y : ℝ) ≤ 0 := by
        calc m.dist x₀ y * (E₁.measure ρ y : ℝ)
            ≤ ∑ z : Ω, m.dist x₀ z * (E₁.measure ρ z : ℝ) :=
              Finset.single_le_sum (fun z _ => mul_nonneg (m.nonneg x₀ z) (E₁.measure ρ z).zero_le_coe)
                (Finset.mem_univ y)
          _ ≤ 0 := by linarith
      nlinarith [(E₁.measure ρ y).zero_le_coe]
    have hx₀_eq : (E₁.measure ρ x₀ : ℝ) = 1 := by
      have h1 := (E₁.measure ρ).normalized
      rw [Finset.sum_eq_single x₀] at h1
      · exact h1
      · intro y _ hy; exact hall0 y hy
      · intro hx; exact absurd (Finset.mem_univ x₀) hx
    have hmem : x₀ ∈ metricBall m x₀ w := self_mem_metricBall m x₀ hw_nn
    calc 1 - ε ≤ 1 := by linarith
      _ = (E₁.measure ρ x₀ : ℝ) := hx₀_eq.symm
      _ ≤ ∑ y ∈ metricBall m x₀ w, (E₁.measure ρ y : ℝ) :=
          Finset.single_le_sum (fun y _ => (E₁.measure ρ y).zero_le_coe) hmem
  · have hw_pos : 0 < w := lt_of_le_of_ne hw_nn (Ne.symm hw0)
    have htail :
        (w / 2) * ∑ y ∈ (metricBall m x₀ w)ᶜ, (E₁.measure ρ y : ℝ) ≤
          ∑ y : Ω, m.dist x₀ y * (E₁.measure ρ y : ℝ) := by
      rw [Finset.mul_sum]
      calc ∑ y ∈ (metricBall m x₀ w)ᶜ, (w / 2) * (E₁.measure ρ y : ℝ)
          ≤ ∑ y ∈ (metricBall m x₀ w)ᶜ, m.dist x₀ y * (E₁.measure ρ y : ℝ) := by
            refine Finset.sum_le_sum fun y hy => ?_
            have hgt : w / 2 < m.dist x₀ y := by
              rw [Finset.mem_compl, metricBall, Finset.mem_filter] at hy
              push Not at hy
              exact hy (Finset.mem_univ y)
            exact mul_le_mul_of_nonneg_right hgt.le (E₁.measure ρ y).zero_le_coe
        _ ≤ ∑ y ∈ Finset.univ, m.dist x₀ y * (E₁.measure ρ y : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              fun y _ _ => mul_nonneg (m.nonneg x₀ y) (E₁.measure ρ y).zero_le_coe
    have hcomp :
        (∑ y ∈ metricBall m x₀ w, (E₁.measure ρ y : ℝ)) +
            (∑ y ∈ (metricBall m x₀ w)ᶜ, (E₁.measure ρ y : ℝ)) = 1 := by
      rw [Finset.sum_add_sum_compl, (E₁.measure ρ).normalized]
    have htail_le : ∑ y ∈ (metricBall m x₀ w)ᶜ, (E₁.measure ρ y : ℝ) ≤ ε := by
      have h1 : (w / 2) * ∑ y ∈ (metricBall m x₀ w)ᶜ, (E₁.measure ρ y : ℝ) ≤ wernerDist m E₁ E :=
        htail.trans hDW
      have h2 : w / 2 = wernerDist m E₁ E / ε := by simp only [w]; ring
      have hD_pos : 0 < wernerDist m E₁ E := by
        have hpos : (0 : ℝ) < 2 / ε := div_pos (by norm_num) hε
        nlinarith [wernerDist_nonneg m E₁ E]
      rw [h2] at h1
      have h3 : wernerDist m E₁ E * ∑ y ∈ (metricBall m x₀ w)ᶜ, (E₁.measure ρ y : ℝ) ≤
          wernerDist m E₁ E * ε := by
        have hmul := mul_le_mul_of_nonneg_right h1 hε.le
        have hlhs : wernerDist m E₁ E / ε * (∑ y ∈ (metricBall m x₀ w)ᶜ, (E₁.measure ρ y : ℝ)) * ε =
            wernerDist m E₁ E * ∑ y ∈ (metricBall m x₀ w)ᶜ, (E₁.measure ρ y : ℝ) := by
          field_simp [ne_of_gt hε]
        linarith
      exact le_of_mul_le_mul_left h3 hD_pos
    linarith

/-- Theorem 3 (Sec. IV.A): combining Proposition 1 with Theorem 1, for any PVMs `A, B` on finite
metric spaces, any joint POVM `M` on `ΩA × ΩB`, and any `ε₁, ε₂ > 0`, there exists a state `ρ`
satisfying `D_W(M₁, A) ≥ (ε₁ / 2) W_{ε₁+ε₂}(ρ^A)` and `D_W(M₂, B) ≥ (ε₂ / 2) W_{ε₁+ε₂}(ρ^B)`. -/
theorem theorem3_werner_joint_measurability [Nonempty d]
    (mA : FiniteMetric ΩA) (mB : FiniteMetric ΩB)
    (A : POVM ΩA d) (B : POVM ΩB d) (hA : IsPVM A) (hB : IsPVM B)
    (M : POVM (ΩA × ΩB) d) {ε₁ ε₂ : ℝ} (hε₁ : 0 < ε₁) (hε₂ : 0 < ε₂) :
    ∃ ρ : MState d,
      (ε₁ / 2) * overallWidth mA (A.measure ρ) (ε₁ + ε₂) ≤ wernerDist mA (marginalFst M) A ∧
      (ε₂ / 2) * overallWidth mB (B.measure ρ) (ε₁ + ε₂) ≤ wernerDist mB (marginalSnd M) B := by
  rcases theorem1_width_bridge mA mB A B hA hB M hε₁.le hε₂.le with ⟨ρ, h1, h2⟩
  have hp1 := proposition1_werner_errorBar_le mA (marginalFst M) A hε₁
  have hp2 := proposition1_werner_errorBar_le mB (marginalSnd M) B hε₂
  refine ⟨ρ, ?_, ?_⟩
  · have hle : overallWidth mA (A.measure ρ) (ε₁ + ε₂) ≤ (2 / ε₁) * wernerDist mA (marginalFst M) A :=
      h1.trans hp1
    have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hε₁.le (by norm_num : (0 : ℝ) ≤ 2))
    have hsimp : (ε₁ / 2) * ((2 / ε₁) * wernerDist mA (marginalFst M) A) =
        wernerDist mA (marginalFst M) A := by field_simp [ne_of_gt hε₁]
    linarith
  · have hle : overallWidth mB (B.measure ρ) (ε₁ + ε₂) ≤ (2 / ε₂) * wernerDist mB (marginalSnd M) B :=
      h2.trans hp2
    have hmul := mul_le_mul_of_nonneg_left hle (div_nonneg hε₂.le (by norm_num : (0 : ℝ) ≤ 2))
    have hsimp : (ε₂ / 2) * ((2 / ε₂) * wernerDist mB (marginalSnd M) B) =
        wernerDist mB (marginalSnd M) B := by field_simp [ne_of_gt hε₂]
    linarith

end WernerDistance

/-! ### Section IV.B: l∞ distance, minimum localization error, Theorem 4, and Corollary 1 -/

section LinfDistance

variable {Ω ΩA ΩB d : Type} [Fintype Ω] [Fintype ΩA] [Fintype ΩB] [Fintype d] [DecidableEq d]

/-- The `l∞` distance `D_∞(E¹, E²) = sup_ρ max_x |Tr(ρ (E¹_x - E²_x))|` (Sec. IV.B). -/
def linfDist (E₁ E₂ : POVM Ω d) : ℝ :=
  sSup {r : ℝ | ∃ (ρ : MState d) (x : Ω), r = |(E₁.measure ρ x : ℝ) - (E₂.measure ρ x : ℝ)|}

theorem linfDist_bddAbove (E₁ E₂ : POVM Ω d) :
    BddAbove {r : ℝ | ∃ (ρ : MState d) (x : Ω), r = |(E₁.measure ρ x : ℝ) - (E₂.measure ρ x : ℝ)|} := by
  refine ⟨1, ?_⟩
  rintro r ⟨ρ, x, rfl⟩
  have h10 := (E₁.measure ρ x).zero_le_coe
  have h11 := (E₁.measure ρ x).coe_le_one
  have h20 := (E₂.measure ρ x).zero_le_coe
  have h21 := (E₂.measure ρ x).coe_le_one
  rw [abs_le]
  constructor <;> linarith

/-- Minimum localization error `LE(p) = 1 - max_{x ∈ Ω} p(x)` (Sec. IV.B). -/
def minLocErr [Nonempty Ω] (p : ProbDistribution Ω) : ℝ :=
  1 - Finset.univ.sup' Finset.univ_nonempty (fun x : Ω => (p x : ℝ))

theorem minLocErr_le_one_sub [Nonempty Ω] (p : ProbDistribution Ω) (x : Ω) :
    minLocErr p ≤ 1 - (p x : ℝ) := by
  unfold minLocErr
  have h : (p x : ℝ) ≤ Finset.univ.sup' Finset.univ_nonempty (fun z : Ω => (p z : ℝ)) :=
    Finset.le_sup' (f := fun z : Ω => (p z : ℝ)) (Finset.mem_univ x)
  linarith

/-- Theorem 4 (Sec. IV.B): for any pair of PVMs `A, B` on finite outcome spaces and any approximate
joint POVM `M` on `ΩA × ΩB`, there exists a state `ρ : MState d` satisfying
`LE(ρ^A) + LE(ρ^B) ≤ D_∞(M₁, A) + D_∞(M₂, B)`. -/
theorem theorem4_linf_joint_measurability [Nonempty d] [Nonempty ΩA] [Nonempty ΩB]
    (A : POVM ΩA d) (B : POVM ΩB d) (hA : IsPVM A) (hB : IsPVM B)
    (M : POVM (ΩA × ΩB) d) :
    ∃ ρ : MState d,
      minLocErr (A.measure ρ) + minLocErr (B.measure ρ) ≤
        linfDist (marginalFst M) A + linfDist (marginalSnd M) B := by
  have hd_pos : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos (α := d)
  set d₁ : ℝ := linfDist (marginalFst M) A
  set d₂ : ℝ := linfDist (marginalSnd M) B
  have hA_each : ∀ x : ΩA,
      (1 - d₁) * ((A.mats x).mat.trace).re ≤
        ∑ y : ΩB, ((A.mats x).mat * (M.mats (x, y)).mat).trace.re := by
    intro x
    have htr_nn := (psd_trace_nonneg_and_eq_zero (A.nonneg x)).1
    rcases lt_or_eq_of_le htr_nn with hpos | hzero
    · let ρx := stateOfPSD (A.nonneg x) hpos
      have hself : (A.measure ρx x : ℝ) = 1 := pvm_stateOfPSD_measure_self hA hpos
      have hdist : |((marginalFst M).measure ρx x : ℝ) - (A.measure ρx x : ℝ)| ≤ d₁ :=
        le_csSup (linfDist_bddAbove (marginalFst M) A) ⟨ρx, x, rfl⟩
      rw [hself] at hdist
      have hle : 1 - d₁ ≤ ((marginalFst M).measure ρx x : ℝ) := by
        linarith [(abs_le.mp hdist).1]
      rw [measure_stateOfPSD, le_div_iff₀ hpos] at hle
      have hrew :
          (((marginalFst M).mats x).mat * (A.mats x).mat).trace.re =
            ∑ y : ΩB, ((A.mats x).mat * (M.mats (x, y)).mat).trace.re := by
        change ((∑ y : ΩB, M.mats (x, y)).mat * (A.mats x).mat).trace.re = _
        rw [HermitianMat.mat_finset_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun y _ => by rw [Matrix.trace_mul_comm]
      linarith
    · have hAx0 : A.mats x = 0 := (psd_trace_nonneg_and_eq_zero (A.nonneg x)).2 hzero.symm
      rw [← hzero, mul_zero, hAx0]
      simp
  have hB_each : ∀ y : ΩB,
      (1 - d₂) * ((B.mats y).mat.trace).re ≤
        ∑ x : ΩA, ((B.mats y).mat * (M.mats (x, y)).mat).trace.re := by
    intro y
    have htr_nn := (psd_trace_nonneg_and_eq_zero (B.nonneg y)).1
    rcases lt_or_eq_of_le htr_nn with hpos | hzero
    · let σy := stateOfPSD (B.nonneg y) hpos
      have hself : (B.measure σy y : ℝ) = 1 := pvm_stateOfPSD_measure_self hB hpos
      have hdist : |((marginalSnd M).measure σy y : ℝ) - (B.measure σy y : ℝ)| ≤ d₂ :=
        le_csSup (linfDist_bddAbove (marginalSnd M) B) ⟨σy, y, rfl⟩
      rw [hself] at hdist
      have hle : 1 - d₂ ≤ ((marginalSnd M).measure σy y : ℝ) := by
        linarith [(abs_le.mp hdist).1]
      rw [measure_stateOfPSD, le_div_iff₀ hpos] at hle
      have hrew :
          (((marginalSnd M).mats y).mat * (B.mats y).mat).trace.re =
            ∑ x : ΩA, ((B.mats y).mat * (M.mats (x, y)).mat).trace.re := by
        change ((∑ x : ΩA, M.mats (x, y)).mat * (B.mats y).mat).trace.re = _
        rw [HermitianMat.mat_finset_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
        refine Finset.sum_congr rfl fun x _ => by rw [Matrix.trace_mul_comm]
      linarith
    · have hBy0 : B.mats y = 0 := (psd_trace_nonneg_and_eq_zero (B.nonneg y)).2 hzero.symm
      rw [← hzero, mul_zero, hBy0]
      simp
  have hA_tr : ∑ x : ΩA, ((A.mats x).mat.trace).re = (Fintype.card d : ℝ) := by
    have hnorm : ∑ x : ΩA, (A.mats x).mat = 1 := by
      simpa using congrArg HermitianMat.mat A.normalized
    rw [← Complex.re_sum, ← Matrix.trace_sum, hnorm, Matrix.trace_one]; simp
  have hB_tr : ∑ y : ΩB, ((B.mats y).mat.trace).re = (Fintype.card d : ℝ) := by
    have hnorm : ∑ y : ΩB, (B.mats y).mat = 1 := by
      simpa using congrArg HermitianMat.mat B.normalized
    rw [← Complex.re_sum, ← Matrix.trace_sum, hnorm, Matrix.trace_one]; simp
  have hM_tr : ∑ p : ΩA × ΩB, ((M.mats p).mat.trace).re = (Fintype.card d : ℝ) := by
    have hnorm : ∑ p : ΩA × ΩB, (M.mats p).mat = 1 := by
      simpa using congrArg HermitianMat.mat M.normalized
    rw [← Complex.re_sum, ← Matrix.trace_sum, hnorm, Matrix.trace_one]; simp
  have hA_tot :
      (1 - d₁) * (Fintype.card d : ℝ) ≤
        ∑ p : ΩA × ΩB, ((A.mats p.1).mat * (M.mats p).mat).trace.re := by
    rw [Fintype.sum_prod_type, ← hA_tr, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hA_each x
  have hB_tot :
      (1 - d₂) * (Fintype.card d : ℝ) ≤
        ∑ p : ΩA × ΩB, ((B.mats p.2).mat * (M.mats p).mat).trace.re := by
    rw [Fintype.sum_prod_type, Finset.sum_comm, ← hB_tr, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => hB_each y
  let w : ΩA × ΩB → ℝ := fun p => ((M.mats p).mat.trace).re
  let g : ΩA × ΩB → ℝ := fun p =>
    ((A.mats p.1).mat * (M.mats p).mat).trace.re + ((B.mats p.2).mat * (M.mats p).mat).trace.re
  have hpig : ∃ p ∈ Finset.univ, 0 < w p ∧ (2 - d₁ - d₂) * w p ≤ g p := by
    apply exists_pos_weight_ge Finset.univ w g
    · intro p _; exact (psd_trace_nonneg_and_eq_zero (M.nonneg p)).1
    · rw [show ∑ p ∈ Finset.univ, w p = (Fintype.card d : ℝ) from hM_tr]; exact hd_pos
    · intro p _ hw0
      have hMp0 : M.mats p = 0 := (psd_trace_nonneg_and_eq_zero (M.nonneg p)).2 hw0
      simp [g, hMp0]
    · rw [show ∑ p ∈ Finset.univ, w p = (Fintype.card d : ℝ) from hM_tr,
        show ∑ p ∈ Finset.univ, g p =
          (∑ p : ΩA × ΩB, ((A.mats p.1).mat * (M.mats p).mat).trace.re) +
            (∑ p : ΩA × ΩB, ((B.mats p.2).mat * (M.mats p).mat).trace.re)
          from Finset.sum_add_distrib]
      linarith
  rcases hpig with ⟨⟨x, y⟩, _, hw_pos, hge⟩
  let ρ : MState d := stateOfPSD (M.nonneg (x, y)) hw_pos
  have hsum_prob : 2 - d₁ - d₂ ≤ (A.measure ρ x : ℝ) + (B.measure ρ y : ℝ) := by
    rw [measure_stateOfPSD, measure_stateOfPSD, ← add_div, le_div_iff₀ hw_pos]
    exact hge
  refine ⟨ρ, ?_⟩
  have h1 := minLocErr_le_one_sub (A.measure ρ) x
  have h2 := minLocErr_le_one_sub (B.measure ρ) y
  linarith

/-- Corollary 1 (Sec. IV.B): combining Theorem 4 with the Landau–Pollak inequality yields
`1 - c ≤ D_∞(M₁, A) + D_∞(M₂, B)` whenever `c ≥ 0` bounds all projection overlaps
`Re Tr(ρ A_x B_y) ≤ c √(Re Tr(ρ A_x) Re Tr(ρ B_y))` (in particular `c = max_{x,y} ‖A_x B_y‖_op`
or `c = max_{x,y} √(Re Tr(A_x B_y))`). -/
theorem corollary1_linf_overlap_bound [Nonempty d] [Nonempty ΩA] [Nonempty ΩB]
    (A : POVM ΩA d) (B : POVM ΩB d) (hA : IsPVM A) (hB : IsPVM B)
    (M : POVM (ΩA × ΩB) d) {c : ℝ} (hc : 0 ≤ c)
    (hoverlap : ∀ (ρ : MState d) (x : ΩA) (y : ΩB),
      (((A.mats x).mat * (B.mats y).mat * ρ.m).trace).re ≤
        c * Real.sqrt ((((A.mats x).mat * ρ.m).trace).re * (((B.mats y).mat * ρ.m).trace).re)) :
    1 - c ≤ linfDist (marginalFst M) A + linfDist (marginalSnd M) B := by
  rcases theorem4_linf_joint_measurability A B hA hB M with ⟨ρ, h4⟩
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun x : ΩA => (A.measure ρ x : ℝ)) with
    ⟨x₀, _, hx₀⟩
  rcases Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun y : ΩB => (B.measure ρ y : ℝ)) with
    ⟨y₀, _, hy₀⟩
  have hLP := landau_pollak_general ρ (A.mats x₀).2 (hA.idem x₀) (B.mats y₀).2 (hB.idem y₀)
    hc (hoverlap ρ x₀ y₀)
  have hLP' : (A.measure ρ x₀ : ℝ) + (B.measure ρ y₀ : ℝ) ≤ 1 + c := by
    have hA_eq : (A.measure ρ x₀ : ℝ) = (((A.mats x₀).mat * ρ.m).trace).re :=
      hermitian_inner_eq_re_trace (A.mats x₀) ρ.M
    have hB_eq : (B.measure ρ y₀ : ℝ) = (((B.mats y₀).mat * ρ.m).trace).re :=
      hermitian_inner_eq_re_trace (B.mats y₀) ρ.M
    rw [hA_eq, hB_eq]
    exact hLP
  have hLE_A : minLocErr (A.measure ρ) = 1 - (A.measure ρ x₀ : ℝ) := by
    unfold minLocErr; rw [← hx₀]
  have hLE_B : minLocErr (B.measure ρ) = 1 - (B.measure ρ y₀ : ℝ) := by
    unfold minLocErr; rw [← hy₀]
  linarith

end LinfDistance

/-! ### Section V: Three-Dimensional Counterexample (`ℂ³ = ℂ ⊕ ℂ²`) -/

section Sec5Counterexample

/-- Basis projection `|0⟩⟨0|` on `ℂ³`. -/
def c3E0Mat : Matrix (Fin 3) (Fin 3) ℂ := !![1, 0, 0; 0, 0, 0; 0, 0, 0]
/-- Basis projection `|1⟩⟨1|` on `ℂ³`. -/
def c3E1Mat : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 1, 0; 0, 0, 0]
/-- Basis projection `|2⟩⟨2|` on `ℂ³`. -/
def c3E2Mat : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 0, 0; 0, 0, 1]
/-- Conjugate projection `|+₁₂⟩⟨+₁₂|` on `ℂ³`. -/
def c3B1Mat : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 1 / 2, 1 / 2; 0, 1 / 2, 1 / 2]
/-- Conjugate projection `|-₁₂⟩⟨-₁₂|` on `ℂ³`. -/
def c3B2Mat : Matrix (Fin 3) (Fin 3) ℂ := !![0, 0, 0; 0, 1 / 2, -1 / 2; 0, -1 / 2, 1 / 2]

lemma c3E0Mat_herm : c3E0Mat.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat]

lemma c3E1Mat_herm : c3E1Mat.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [c3E1Mat]

lemma c3E2Mat_herm : c3E2Mat.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [c3E2Mat]

lemma c3B1Mat_herm : c3B1Mat.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [c3B1Mat]

lemma c3B2Mat_herm : c3B2Mat.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [c3B2Mat]

/-- Section V counterexample PVM `A` on `ℂ³ = ℂ ⊕ ℂ²`: `A₀ = |0⟩⟨0|`, `A₁ = |1⟩⟨1|`, `A₂ = |2⟩⟨2|`. -/
def c3PVM_A : POVM (Fin 3) (Fin 3) where
  mats i :=
    match i with
    | 0 => ⟨c3E0Mat, c3E0Mat_herm⟩
    | 1 => ⟨c3E1Mat, c3E1Mat_herm⟩
    | 2 => ⟨c3E2Mat, c3E2Mat_herm⟩
  nonneg i := by
    fin_cases i
    · rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg c3E0Mat_herm fun v => ?_
      change 0 ≤ star v ⬝ᵥ c3E0Mat *ᵥ v
      have hfac : star v ⬝ᵥ c3E0Mat *ᵥ v = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
        simp [c3E0Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_three, mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hfac, Complex.zero_le_real]; positivity
    · rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg c3E1Mat_herm fun v => ?_
      change 0 ≤ star v ⬝ᵥ c3E1Mat *ᵥ v
      have hfac : star v ⬝ᵥ c3E1Mat *ᵥ v = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
        simp [c3E1Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_three, mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hfac, Complex.zero_le_real]; positivity
    · rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg c3E2Mat_herm fun v => ?_
      change 0 ≤ star v ⬝ᵥ c3E2Mat *ᵥ v
      have hfac : star v ⬝ᵥ c3E2Mat *ᵥ v = ((‖v 2‖ ^ 2 : ℝ) : ℂ) := by
        simp [c3E2Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_three, mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hfac, Complex.zero_le_real]; positivity
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, Fin.sum_univ_three]
    change c3E0Mat + c3E1Mat + c3E2Mat = 1
    ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, c3E1Mat, c3E2Mat]

/-- Section V counterexample PVM `B` on `ℂ³ = ℂ ⊕ ℂ²`: `B₀ = |0⟩⟨0|`, `B₁ = |+₁₂⟩⟨+₁₂|`, `B₂ = |-₁₂⟩⟨-₁₂|`. -/
def c3PVM_B : POVM (Fin 3) (Fin 3) where
  mats i :=
    match i with
    | 0 => ⟨c3E0Mat, c3E0Mat_herm⟩
    | 1 => ⟨c3B1Mat, c3B1Mat_herm⟩
    | 2 => ⟨c3B2Mat, c3B2Mat_herm⟩
  nonneg i := by
    fin_cases i
    · rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg c3E0Mat_herm fun v => ?_
      change 0 ≤ star v ⬝ᵥ c3E0Mat *ᵥ v
      have hfac : star v ⬝ᵥ c3E0Mat *ᵥ v = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
        simp [c3E0Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_three, mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hfac, Complex.zero_le_real]; positivity
    · rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg c3B1Mat_herm fun v => ?_
      change 0 ≤ star v ⬝ᵥ c3B1Mat *ᵥ v
      have hfac : star v ⬝ᵥ c3B1Mat *ᵥ v = (((1 / 2 : ℝ) * ‖v 1 + v 2‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : star v ⬝ᵥ c3B1Mat *ᵥ v = (1 / 2 : ℂ) * (star (v 1 + v 2) * (v 1 + v 2)) := by
          simp [c3B1Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
        rw [h1, Complex.star_def, mul_comm (starRingEnd ℂ (v 1 + v 2)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [hfac, Complex.zero_le_real]; positivity
    · rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg c3B2Mat_herm fun v => ?_
      change 0 ≤ star v ⬝ᵥ c3B2Mat *ᵥ v
      have hfac : star v ⬝ᵥ c3B2Mat *ᵥ v = (((1 / 2 : ℝ) * ‖v 1 - v 2‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : star v ⬝ᵥ c3B2Mat *ᵥ v = (1 / 2 : ℂ) * (star (v 1 - v 2) * (v 1 - v 2)) := by
          simp [c3B2Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_three]; ring
        rw [h1, Complex.star_def, mul_comm (starRingEnd ℂ (v 1 - v 2)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [hfac, Complex.zero_le_real]; positivity
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, Fin.sum_univ_three]
    change c3E0Mat + c3B1Mat + c3B2Mat = 1
    ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, c3B1Mat, c3B2Mat] <;> norm_num

/-- Section V converse counterexample: on `ℂ³ = ℂ ⊕ ℂ²`, the PVMs `c3PVM_A` and `c3PVM_B` are
jointly sharply localizable (the state `|0⟩⟨0|` gives probability `1` for outcome `0` of both),
yet they are NOT jointly measurable (`¬ JointlyMeasurablePair c3PVM_A c3PVM_B`). -/
theorem sec5_c3_jointly_localizable_not_jointly_measurable :
    IsPVM c3PVM_A ∧ IsPVM c3PVM_B ∧
      (∃ ρ : MState (Fin 3), (c3PVM_A.measure ρ 0 : ℝ) = 1 ∧ (c3PVM_B.measure ρ 0 : ℝ) = 1) ∧
      ¬ JointlyMeasurablePair c3PVM_A c3PVM_B := by
  have hA : IsPVM c3PVM_A :=
    { idem := fun i => by
        fin_cases i
        · change c3E0Mat * c3E0Mat = c3E0Mat
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · change c3E1Mat * c3E1Mat = c3E1Mat
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E1Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · change c3E2Mat * c3E2Mat = c3E2Mat
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E2Mat, Matrix.mul_apply, Fin.sum_univ_three]
      orth := fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change c3E0Mat * c3E1Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, c3E1Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · change c3E0Mat * c3E2Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, c3E2Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · change c3E1Mat * c3E0Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, c3E1Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · exact absurd rfl hij
        · change c3E1Mat * c3E2Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E1Mat, c3E2Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · change c3E2Mat * c3E0Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, c3E2Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · change c3E2Mat * c3E1Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E1Mat, c3E2Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · exact absurd rfl hij }
  have hB : IsPVM c3PVM_B :=
    { idem := fun i => by
        fin_cases i
        · change c3E0Mat * c3E0Mat = c3E0Mat
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · change c3B1Mat * c3B1Mat = c3B1Mat
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [c3B1Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
        · change c3B2Mat * c3B2Mat = c3B2Mat
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [c3B2Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
      orth := fun i j hij => by
        fin_cases i <;> fin_cases j
        · exact absurd rfl hij
        · change c3E0Mat * c3B1Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, c3B1Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · change c3E0Mat * c3B2Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, c3B2Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · change c3B1Mat * c3E0Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, c3B1Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · exact absurd rfl hij
        · change c3B1Mat * c3B2Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [c3B1Mat, c3B2Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
        · change c3B2Mat * c3E0Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;> simp [c3E0Mat, c3B2Mat, Matrix.mul_apply, Fin.sum_univ_three]
        · change c3B2Mat * c3B1Mat = 0
          ext a b; fin_cases a <;> fin_cases b <;>
            simp [c3B1Mat, c3B2Mat, Matrix.mul_apply, Fin.sum_univ_three] <;> norm_num
        · exact absurd rfl hij }
  have hloc : ∃ ρ : MState (Fin 3), (c3PVM_A.measure ρ 0 : ℝ) = 1 ∧ (c3PVM_B.measure ρ 0 : ℝ) = 1 := by
    have htr0 : 0 < ((c3PVM_A.mats 0).mat.trace).re := by
      change 0 < c3E0Mat.trace.re
      simp [c3E0Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_three]
    refine ⟨stateOfPSD (c3PVM_A.nonneg 0) htr0, pvm_stateOfPSD_measure_self hA htr0, ?_⟩
    rw [measure_stateOfPSD]
    change (c3E0Mat * c3E0Mat).trace.re / c3E0Mat.trace.re = 1
    simp [c3E0Mat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_three]
  have hnotjm : ¬ JointlyMeasurablePair c3PVM_A c3PVM_B := by
    rw [jointlyMeasurablePair_iff_exists_marginal]
    rintro ⟨M, hMA, hMB⟩
    -- Each M_{a,b} restricted to {1, 2} is PSD; for a = 0 or b = 0 its {1,2}-block is 0!
    have hblock0_row : ∀ b : Fin 3, ∀ i j : Fin 2, (M.mats (0, b)).mat i.succ j.succ = 0 := by
      intro b i j
      have hle : M.mats (0, b) ≤ c3PVM_A.mats 0 := by
        rw [hMA]
        have hsum : M.mats (0, b) + ∑ b' ∈ Finset.univ.erase b, M.mats (0, b') =
            (marginalFst M).mats 0 := by
          change M.mats (0, b) + ∑ b' ∈ Finset.univ.erase b, M.mats (0, b') = ∑ b' : Fin 3, M.mats (0, b')
          exact Finset.add_sum_erase Finset.univ (fun b' => M.mats (0, b')) (Finset.mem_univ b)
        have hrest : 0 ≤ ∑ b' ∈ Finset.univ.erase b, M.mats (0, b') :=
          Finset.sum_nonneg fun b' _ => M.nonneg (0, b')
        have h1 : M.mats (0, b) ≤ M.mats (0, b) + ∑ b' ∈ Finset.univ.erase b, M.mats (0, b') :=
          le_add_of_nonneg_right hrest
        rwa [hsum] at h1
      have hdiag0 : ∀ k : Fin 2, (M.mats (0, b)).mat k.succ k.succ = 0 := by
        intro k
        have hpsd := Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp (M.nonneg (0, b)))
        have hdiff := Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hle))
        let ek : Fin 3 → ℂ := Pi.single k.succ 1
        have hge0 : 0 ≤ star ek ⬝ᵥ (M.mats (0, b)).mat *ᵥ ek := hpsd.2 ek
        have hle0 : 0 ≤ star ek ⬝ᵥ (c3PVM_A.mats 0 - M.mats (0, b)).mat *ᵥ ek := hdiff.2 ek
        have hv1 : star ek ⬝ᵥ (M.mats (0, b)).mat *ᵥ ek = (M.mats (0, b)).mat k.succ k.succ := by
          simp [ek, dotProduct, Matrix.mulVec, Pi.single_apply]
        have hv2 : star ek ⬝ᵥ (c3PVM_A.mats 0 - M.mats (0, b)).mat *ᵥ ek =
            -(M.mats (0, b)).mat k.succ k.succ := by
          have hk0 : (c3PVM_A.mats 0).mat k.succ k.succ = 0 := by
            change c3E0Mat k.succ k.succ = 0
            fin_cases k <;> simp [c3E0Mat]
          rw [HermitianMat.mat_sub]
          have hsub : star ek ⬝ᵥ ((c3PVM_A.mats 0).mat - (M.mats (0, b)).mat) *ᵥ ek =
              (c3PVM_A.mats 0).mat k.succ k.succ - (M.mats (0, b)).mat k.succ k.succ := by
            simp [ek, dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [hsub, hk0, zero_sub]
        rw [hv1] at hge0
        rw [hv2] at hle0
        exact le_antisymm (neg_nonneg.mp hle0) hge0
      have hS := HermitianMat.sqrt_sq (M.nonneg (0, b))
      have hSH := (M.mats (0, b)).sqrt.2
      have hcol0 : ∀ k : Fin 2, ∀ r : Fin 3, (M.mats (0, b)).sqrt.mat r k.succ = 0 := by
        intro k r
        have h0 := congrFun (congrFun hS k.succ) k.succ
        rw [hdiag0 k] at h0
        have hre := congrArg Complex.re h0
        simp only [Matrix.mul_apply, Complex.re_sum, Complex.zero_re] at hre
        have hterm : ∀ t : Fin 3,
            ((M.mats (0, b)).sqrt.mat k.succ t * (M.mats (0, b)).sqrt.mat t k.succ).re =
              ‖(M.mats (0, b)).sqrt.mat t k.succ‖ ^ 2 := by
          intro t
          have hkt : (M.mats (0, b)).sqrt.mat k.succ t = star ((M.mats (0, b)).sqrt.mat t k.succ) := by
            have := congrFun (congrFun hSH k.succ) t
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hkt, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
        simp_rw [hterm] at hre
        have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp hre r (Finset.mem_univ r)
        have hn : ‖(M.mats (0, b)).sqrt.mat r k.succ‖ = 0 := by
          nlinarith [norm_nonneg ((M.mats (0, b)).sqrt.mat r k.succ)]
        exact norm_eq_zero.mp hn
      have hij := congrFun (congrFun hS i.succ) j.succ
      rw [← hij, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hcol0 j r, mul_zero]
    have hblock0_col : ∀ a : Fin 3, ∀ i j : Fin 2, (M.mats (a, 0)).mat i.succ j.succ = 0 := by
      intro a i j
      have hle : M.mats (a, 0) ≤ c3PVM_B.mats 0 := by
        rw [hMB]
        have hsum : M.mats (a, 0) + ∑ a' ∈ Finset.univ.erase a, M.mats (a', 0) =
            (marginalSnd M).mats 0 := by
          change M.mats (a, 0) + ∑ a' ∈ Finset.univ.erase a, M.mats (a', 0) = ∑ a' : Fin 3, M.mats (a', 0)
          exact Finset.add_sum_erase Finset.univ (fun a' => M.mats (a', 0)) (Finset.mem_univ a)
        have hrest : 0 ≤ ∑ a' ∈ Finset.univ.erase a, M.mats (a', 0) :=
          Finset.sum_nonneg fun a' _ => M.nonneg (a', 0)
        have h1 : M.mats (a, 0) ≤ M.mats (a, 0) + ∑ a' ∈ Finset.univ.erase a, M.mats (a', 0) :=
          le_add_of_nonneg_right hrest
        rwa [hsum] at h1
      have hdiag0 : ∀ k : Fin 2, (M.mats (a, 0)).mat k.succ k.succ = 0 := by
        intro k
        have hpsd := Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp (M.nonneg (a, 0)))
        have hdiff := Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp (sub_nonneg.mpr hle))
        let ek : Fin 3 → ℂ := Pi.single k.succ 1
        have hge0 : 0 ≤ star ek ⬝ᵥ (M.mats (a, 0)).mat *ᵥ ek := hpsd.2 ek
        have hle0 : 0 ≤ star ek ⬝ᵥ (c3PVM_B.mats 0 - M.mats (a, 0)).mat *ᵥ ek := hdiff.2 ek
        have hv1 : star ek ⬝ᵥ (M.mats (a, 0)).mat *ᵥ ek = (M.mats (a, 0)).mat k.succ k.succ := by
          simp [ek, dotProduct, Matrix.mulVec, Pi.single_apply]
        have hv2 : star ek ⬝ᵥ (c3PVM_B.mats 0 - M.mats (a, 0)).mat *ᵥ ek =
            -(M.mats (a, 0)).mat k.succ k.succ := by
          have hk0 : (c3PVM_B.mats 0).mat k.succ k.succ = 0 := by
            change c3E0Mat k.succ k.succ = 0
            fin_cases k <;> simp [c3E0Mat]
          rw [HermitianMat.mat_sub]
          have hsub : star ek ⬝ᵥ ((c3PVM_B.mats 0).mat - (M.mats (a, 0)).mat) *ᵥ ek =
              (c3PVM_B.mats 0).mat k.succ k.succ - (M.mats (a, 0)).mat k.succ k.succ := by
            simp [ek, dotProduct, Matrix.mulVec, Pi.single_apply]
          rw [hsub, hk0, zero_sub]
        rw [hv1] at hge0
        rw [hv2] at hle0
        exact le_antisymm (neg_nonneg.mp hle0) hge0
      have hS := HermitianMat.sqrt_sq (M.nonneg (a, 0))
      have hSH := (M.mats (a, 0)).sqrt.2
      have hcol0 : ∀ k : Fin 2, ∀ r : Fin 3, (M.mats (a, 0)).sqrt.mat r k.succ = 0 := by
        intro k r
        have h0 := congrFun (congrFun hS k.succ) k.succ
        rw [hdiag0 k] at h0
        have hre := congrArg Complex.re h0
        simp only [Matrix.mul_apply, Complex.re_sum, Complex.zero_re] at hre
        have hterm : ∀ t : Fin 3,
            ((M.mats (a, 0)).sqrt.mat k.succ t * (M.mats (a, 0)).sqrt.mat t k.succ).re =
              ‖(M.mats (a, 0)).sqrt.mat t k.succ‖ ^ 2 := by
          intro t
          have hkt : (M.mats (a, 0)).sqrt.mat k.succ t = star ((M.mats (a, 0)).sqrt.mat t k.succ) := by
            have := congrFun (congrFun hSH k.succ) t
            simpa [Matrix.conjTranspose_apply] using this.symm
          rw [hkt, Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
            Complex.ofReal_re]
        simp_rw [hterm] at hre
        have hr0 := (Finset.sum_eq_zero_iff_of_nonneg (fun t _ => sq_nonneg _)).mp hre r (Finset.mem_univ r)
        have hn : ‖(M.mats (a, 0)).sqrt.mat r k.succ‖ = 0 := by
          nlinarith [norm_nonneg ((M.mats (a, 0)).sqrt.mat r k.succ)]
        exact norm_eq_zero.mp hn
      have hij := congrFun (congrFun hS i.succ) j.succ
      rw [← hij, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun r _ => ?_
      rw [hcol0 j r, mul_zero]
    -- Build the 2x2 restricted joint POVM M₂ on Fin 2 × Fin 2
    let restrictMat (H : HermitianMat (Fin 3) ℂ) : HermitianMat (Fin 2) ℂ :=
      ⟨Matrix.of fun i j => H.mat i.succ j.succ, by
        ext i j
        have := congrFun (congrFun H.2 i.succ) j.succ
        simpa [Matrix.conjTranspose_apply] using this⟩
    have hrestrict_nn : ∀ H : HermitianMat (Fin 3) ℂ, 0 ≤ H → 0 ≤ restrictMat H := by
      intro H hH
      rw [HermitianMat.zero_le_iff] at hH ⊢
      have hH' := Matrix.posSemidef_iff_dotProduct_mulVec.mp hH
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (restrictMat H).2 fun v => ?_
      let w : Fin 3 → ℂ := ![0, v 0, v 1]
      have hw : star v ⬝ᵥ (restrictMat H).mat *ᵥ v = star w ⬝ᵥ H.mat *ᵥ w := by
        change star v ⬝ᵥ (Matrix.of fun i j => H.mat i.succ j.succ) *ᵥ v = _
        simp [w, dotProduct, Matrix.mulVec, Fin.sum_univ_two, Fin.sum_univ_three]
      rw [hw]
      exact hH'.2 w
    let M₂ : POVM (Fin 2 × Fin 2) (Fin 2) :=
      { mats := fun p => restrictMat (M.mats (p.1.succ, p.2.succ))
        nonneg := fun p => hrestrict_nn _ (M.nonneg _)
        normalized := by
          apply HermitianMat.ext
          rw [HermitianMat.mat_finset_sum]
          ext i j
          have hnorm := congrArg HermitianMat.mat M.normalized
          rw [HermitianMat.mat_finset_sum] at hnorm
          have hnorm_ij := congrFun (congrFun hnorm i.succ) j.succ
          simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_three] at hnorm_ij
          simp only [Matrix.sum_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
          change (M.mats (1, 1)).mat i.succ j.succ + (M.mats (1, 2)).mat i.succ j.succ +
              ((M.mats (2, 1)).mat i.succ j.succ + (M.mats (2, 2)).mat i.succ j.succ) =
            (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
          have h00 := hblock0_row 0 i j
          have h01 := hblock0_row 1 i j
          have h02 := hblock0_row 2 i j
          have h10 := hblock0_col 1 i j
          have h20 := hblock0_col 2 i j
          have h1 : (1 : Matrix (Fin 2) (Fin 2) ℂ) i j = (1 : Matrix (Fin 3) (Fin 3) ℂ) i.succ j.succ := by
            fin_cases i <;> fin_cases j <;> simp
          have h1_rhs : (1 : HermitianMat (Fin 3) ℂ).mat i.succ j.succ =
              (1 : Matrix (Fin 3) (Fin 3) ℂ) i.succ j.succ := rfl
          rw [h1_rhs] at hnorm_ij
          rw [h1, ← hnorm_ij, h00, h01, h02, h10, h20]
          ring }
    -- Its marginals are qubitZPVM and qubitXPVM, contradicting Example 1 (2 ≤ 1 + 1/√2)!
    have hM₂_Z : marginalFst M₂ = qubitZPVM := by
      apply povm_ext
      intro z
      apply HermitianMat.ext
      change (∑ x : Fin 2, M₂.mats (z, x)).mat = (qubitZPVM.mats z).mat
      rw [HermitianMat.mat_finset_sum]
      ext i j
      have hA_mat := (congrArg HermitianMat.mat (congrFun (congrArg POVM.mats hMA) z.succ)).symm
      change (∑ y : Fin 3, M.mats (z.succ, y)).mat = (c3PVM_A.mats z.succ).mat at hA_mat
      rw [HermitianMat.mat_finset_sum] at hA_mat
      have hA_ij := congrFun (congrFun hA_mat i.succ) j.succ
      simp only [Matrix.sum_apply, Fin.sum_univ_three] at hA_ij
      simp only [Matrix.sum_apply, Fin.sum_univ_two]
      change (M.mats (z.succ, 1)).mat i.succ j.succ + (M.mats (z.succ, 2)).mat i.succ j.succ =
        (qubitZPVM.mats z).mat i j
      have hz0 := hblock0_col z.succ i j
      have hmatch : (c3PVM_A.mats z.succ).mat i.succ j.succ = (qubitZPVM.mats z).mat i j := by
        fin_cases z
        · change c3E1Mat i.succ j.succ = z0Mat i j
          fin_cases i <;> fin_cases j <;> simp [c3E1Mat, z0Mat]
        · change c3E2Mat i.succ j.succ = z1Mat i j
          fin_cases i <;> fin_cases j <;> simp [c3E2Mat, z1Mat]
      rw [← hmatch, ← hA_ij, hz0, zero_add]
    have hM₂_X : marginalSnd M₂ = qubitXPVM := by
      apply povm_ext
      intro x
      apply HermitianMat.ext
      change (∑ z : Fin 2, M₂.mats (z, x)).mat = (qubitXPVM.mats x).mat
      rw [HermitianMat.mat_finset_sum]
      ext i j
      have hB_mat := (congrArg HermitianMat.mat (congrFun (congrArg POVM.mats hMB) x.succ)).symm
      change (∑ z : Fin 3, M.mats (z, x.succ)).mat = (c3PVM_B.mats x.succ).mat at hB_mat
      rw [HermitianMat.mat_finset_sum] at hB_mat
      have hB_ij := congrFun (congrFun hB_mat i.succ) j.succ
      simp only [Matrix.sum_apply, Fin.sum_univ_three] at hB_ij
      simp only [Matrix.sum_apply, Fin.sum_univ_two]
      change (M.mats (1, x.succ)).mat i.succ j.succ + (M.mats (2, x.succ)).mat i.succ j.succ =
        (qubitXPVM.mats x).mat i j
      have hx0 := hblock0_row x.succ i j
      have hmatch : (c3PVM_B.mats x.succ).mat i.succ j.succ = (qubitXPVM.mats x).mat i j := by
        fin_cases x
        · change c3B1Mat i.succ j.succ = x0Mat i j
          fin_cases i <;> fin_cases j <;> simp [c3B1Mat, x0Mat]
        · change c3B2Mat i.succ j.succ = x1Mat i j
          fin_cases i <;> fin_cases j <;> simp [c3B2Mat, x1Mat]
      rw [← hmatch, ← hB_ij, hx0, zero_add]
    have hfid := example1_qubit_min_fidelity_sum M₂
    rw [hM₂_Z, hM₂_X] at hfid
    have hz0_tr : 0 < ((qubitZPVM.mats 0).mat.trace).re := by
      change 0 < z0Mat.trace.re; simp [z0Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hz1_tr : 0 < ((qubitZPVM.mats 1).mat.trace).re := by
      change 0 < z1Mat.trace.re; simp [z1Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hx0_tr : 0 < ((qubitXPVM.mats 0).mat.trace).re := by
      change 0 < x0Mat.trace.re; simp [x0Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hx1_tr : 0 < ((qubitXPVM.mats 1).mat.trace).re := by
      change 0 < x1Mat.trace.re; simp [x1Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
    have hz0 : (qubitZPVM.measure (stateOfPSD (qubitZPVM.nonneg 0) hz0_tr) 0 : ℝ) = 1 :=
      pvm_stateOfPSD_measure_self qubitZPVM_isPVM hz0_tr
    have hz1 : (qubitZPVM.measure (stateOfPSD (qubitZPVM.nonneg 1) hz1_tr) 1 : ℝ) = 1 :=
      pvm_stateOfPSD_measure_self qubitZPVM_isPVM hz1_tr
    have hx0 : (qubitXPVM.measure (stateOfPSD (qubitXPVM.nonneg 0) hx0_tr) 0 : ℝ) = 1 :=
      pvm_stateOfPSD_measure_self qubitXPVM_isPVM hx0_tr
    have hx1 : (qubitXPVM.measure (stateOfPSD (qubitXPVM.nonneg 1) hx1_tr) 1 : ℝ) = 1 :=
      pvm_stateOfPSD_measure_self qubitXPVM_isPVM hx1_tr
    rw [hz0, hz1, hx0, hx1, min_self] at hfid
    have hsqrt2 : (1 : ℝ) < Real.sqrt 2 := by
      have hsq : (1 : ℝ) ^ 2 < (Real.sqrt 2) ^ 2 := by rw [Real.sq_sqrt (by norm_num)]; norm_num
      nlinarith [Real.sqrt_nonneg 2]
    have hlt1 : 1 / Real.sqrt 2 < 1 := by
      rw [div_lt_one (by linarith)]
      exact hsqrt2
    linarith
  exact ⟨hA, hB, hloc, hnotjm⟩

end Sec5Counterexample

end QatlibQuantumInformation.Papers.JointLocMeas11
