module

public import Mathlib.Analysis.Matrix.Spectrum
public import QatlibQuantumInformation.Concepts.POVM.JointMeasurability

@[expose] public section

/-!
# Joint Localizability and Joint Measurability: Width Bridge and Landau–Pollak Bounds

Formalization of Sections II–III (Eqs. (3)–(11), Theorems 1–2, and Example 1) of:
Takayuki Miyadera, *Uncertainty Relations for Joint Localizability and Joint Measurability in
Finite-Dimensional Systems*, J. Math. Phys. 52, 072105 (2011), doi:10.1063/1.3614503,
arXiv:1104.2096v2.

## Main results
* `IsPVM`, `metricBall`, `overallWidth`, `errorBarWidth` (Sec. II, Eq. (3)): finite-outcome
  projection-valued measures, Busch–Pearson overall width `W_ε(p)`, and error bar width `W_ε(E₁, E)`.
* `theorem1_sum_witness` & `theorem1_width_bridge` (Theorem 1, Eqs. (8)–(10)): for any pair of
  PVMs `A, B` on finite metric spaces and any approximate joint POVM `M` with marginals `M₁, M₂`,
  there exists a state `ρ` such that `W_{ε₁+ε₂}(ρ^A) ≤ W_{ε₁}(M₁, A)` and
  `W_{ε₁+ε₂}(ρ^B) ≤ W_{ε₂}(M₂, B)`.
* `landau_pollak_proj_bound` & `landau_pollak_hs_bound` (Sec. II.A & III): unconditional
  mixed-state Landau–Pollak inequality `Tr(ρ P) + Tr(ρ Q) ≤ 1 + c` whenever `P Q` has spectral
  norm bound `c`, and its Hilbert–Schmidt corollary `Tr(ρ P) + Tr(ρ Q) ≤ 1 + √(Re Tr(P Q))`.
* `theorem2_joint_localizability` & `theorem2_joint_measurability` (Theorem 2(i)–(ii)):
  ball-cardinality product lower bounds for both overall width and error bar width.
* `example1_qubit_width_bounds` & `example1_qubit_min_fidelity_sum` (Example 1, Eq. (11)):
  qubit `X`/`Z` specialization and `min_z Tr(|z⟩⟨z| M₁_z) + min_x Tr(|x⟩⟨x| M₂_x) ≤ 1 + 1/√2`.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.JointLocMeas11

open scoped BigOperators ComplexOrder RealInnerProductSpace Matrix
open QatlibQuantumInformation.Concepts.POVM

section MetricAndWidths

variable {Ω ΩA ΩB d : Type} [Fintype Ω] [Fintype ΩA] [Fintype ΩB] [Fintype d] [DecidableEq d]

/-- A finite metric on `Ω` (Miyadera Sec. II.A, footnote [13]). -/
structure FiniteMetric (Ω : Type) where
  /-- Distance function `dist : Ω → Ω → ℝ`. -/
  dist : Ω → Ω → ℝ
  /-- Symmetry `d(x, y) = d(y, x)`. -/
  symm : ∀ x y, dist x y = dist y x
  /-- Zero self-distance `d(x, x) = 0`. -/
  self_eq_zero : ∀ x, dist x x = 0
  /-- Nonnegativity `0 ≤ d(x, y)`. -/
  nonneg : ∀ x y, 0 ≤ dist x y
  /-- Positivity for distinct points `d(x, y) = 0 → x = y`. -/
  eq_of_dist_eq_zero : ∀ x y, dist x y = 0 → x = y
  /-- Triangle inequality `d(x, z) ≤ d(x, y) + d(y, z)`. -/
  triangle : ∀ x y z, dist x z ≤ dist x y + dist y z

/-- Closed ball `O_d(x, L) = {y ∈ Ω | d(x, y) ≤ L / 2}` (Sec. II.A). -/
def metricBall (m : FiniteMetric Ω) (x : Ω) (L : ℝ) : Finset Ω :=
  Finset.univ.filter (fun y => m.dist x y ≤ L / 2)

/-- Membership in `metricBall` is symmetric in `x` and `y`. -/
theorem mem_metricBall_symm (m : FiniteMetric Ω) (x y : Ω) (L : ℝ) :
    y ∈ metricBall m x L ↔ x ∈ metricBall m y L := by
  simp [metricBall, m.symm x y]

/-- For `L ≥ 0`, every point belongs to its own ball `O_d(x, L)`. -/
theorem self_mem_metricBall (m : FiniteMetric Ω) (x : Ω) {L : ℝ} (hL : 0 ≤ L) :
    x ∈ metricBall m x L := by
  simp only [metricBall, Finset.mem_filter, Finset.mem_univ, true_and, m.self_eq_zero]
  linarith

/-- Ball monotonicity in the diameter `L`. -/
theorem metricBall_mono (m : FiniteMetric Ω) (x : Ω) {L₁ L₂ : ℝ} (h : L₁ ≤ L₂) :
    metricBall m x L₁ ⊆ metricBall m x L₂ := by
  intro y hy
  simp only [metricBall, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
  linarith

/-- A finite-outcome POVM `E : POVM Ω d` is a projection-valued measure (PVM) if its effects are
mutually orthogonal projections (`E_x² = E_x`, and `E_x E_y = 0` for `x ≠ y`). -/
structure IsPVM (E : POVM Ω d) : Prop where
  /-- Each effect is idempotent: `E_x * E_x = E_x`. -/
  idem : ∀ x, (E.mats x).mat * (E.mats x).mat = (E.mats x).mat
  /-- Distinct effects are orthogonal: `x ≠ y → E_x * E_y = 0`. -/
  orth : ∀ x y, x ≠ y → (E.mats x).mat * (E.mats y).mat = 0

/-- Admissible widths for the overall width `W_ε(p)` of a probability distribution `p` on `(Ω, m)`. -/
def overallWidthSet (m : FiniteMetric Ω) (p : ProbDistribution Ω) (ε : ℝ) : Set ℝ :=
  {w : ℝ | 0 ≤ w ∧ ∃ x : Ω, 1 - ε ≤ ∑ y ∈ metricBall m x w, (p y : ℝ)}

/-- Overall width `W_ε(p) = inf {w ≥ 0 | ∃ x, p(O_d(x, w)) ≥ 1 - ε}` (Sec. II.A). -/
def overallWidth (m : FiniteMetric Ω) (p : ProbDistribution Ω) (ε : ℝ) : ℝ :=
  sInf (overallWidthSet m p ε)

/-- Admissible widths for the finite-outcome error bar width `W_ε(E₁, E)` (Eq. (3)). -/
def errorBarWidthSet (m : FiniteMetric Ω) (E₁ E : POVM Ω d) (ε : ℝ) : Set ℝ :=
  {w : ℝ | 0 ≤ w ∧ ∀ x : Ω, ∀ ρ : MState d,
    (E.measure ρ x : ℝ) = 1 → 1 - ε ≤ ∑ y ∈ metricBall m x w, (E₁.measure ρ y : ℝ)}

/-- Error bar width `W_ε(E₁, E)` of a POVM `E₁` relative to a PVM `E` on a finite metric space
(Eq. (3)). -/
def errorBarWidth (m : FiniteMetric Ω) (E₁ E : POVM Ω d) (ε : ℝ) : ℝ :=
  sInf (errorBarWidthSet m E₁ E ε)

/-- Twice the sum of all pairwise distances is a uniform diameter upper bound `D ≥ 0` covering all
of `Ω` from any center `x`. -/
def coverDiam (m : FiniteMetric Ω) : ℝ :=
  2 * ∑ x : Ω, ∑ y : Ω, m.dist x y

theorem coverDiam_nonneg (m : FiniteMetric Ω) : 0 ≤ coverDiam m := by
  unfold coverDiam
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun y _ => m.nonneg x y)

theorem metricBall_coverDiam_eq_univ (m : FiniteMetric Ω) (x : Ω) :
    metricBall m x (coverDiam m) = Finset.univ := by
  ext y
  simp only [metricBall, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, coverDiam]
  have h1 : m.dist x y ≤ ∑ z : Ω, m.dist x z :=
    Finset.single_le_sum (fun z _ => m.nonneg x z) (Finset.mem_univ y)
  have h2 : (∑ z : Ω, m.dist x z) ≤ ∑ a : Ω, ∑ b : Ω, m.dist a b :=
    Finset.single_le_sum (fun a _ => Finset.sum_nonneg fun b _ => m.nonneg a b) (Finset.mem_univ x)
  linarith

/-- On a finite metric space, `overallWidthSet` is nonempty whenever `Ω` is nonempty and `0 ≤ ε`. -/
theorem overallWidthSet_nonempty [Nonempty Ω] (m : FiniteMetric Ω) (p : ProbDistribution Ω)
    {ε : ℝ} (hε : 0 ≤ ε) : (overallWidthSet m p ε).Nonempty := by
  refine ⟨coverDiam m, coverDiam_nonneg m, Classical.arbitrary Ω, ?_⟩
  rw [metricBall_coverDiam_eq_univ, p.normalized]
  linarith

/-- On a finite metric space, `errorBarWidthSet` is nonempty whenever `0 ≤ ε`. -/
theorem errorBarWidthSet_nonempty (m : FiniteMetric Ω) (E₁ E : POVM Ω d)
    {ε : ℝ} (hε : 0 ≤ ε) : (errorBarWidthSet m E₁ E ε).Nonempty := by
  refine ⟨coverDiam m, coverDiam_nonneg m, fun x ρ _ => ?_⟩
  rw [metricBall_coverDiam_eq_univ, (E₁.measure ρ).normalized]
  linarith

/-- On a finite metric space, any admissible set that is upward-closed and determined by ball
memberships attains its infimum: there exists `w* = sInf S` with `w* ∈ S`. -/
theorem sInf_mem_of_ball_closed (m : FiniteMetric Ω) (S : Set ℝ)
    (hS_ne : S.Nonempty) (hS_nn : ∀ w ∈ S, 0 ≤ w)
    (hS_ball : ∀ w₁ w₂, 0 ≤ w₁ → 0 ≤ w₂ → (∀ x, metricBall m x w₁ = metricBall m x w₂) →
      w₁ ∈ S → w₂ ∈ S) :
    sInf S ∈ S := by
  -- Every finite set of distances {2 d(x,y)} is discrete; pick the smallest gap above sInf S
  set w0 : ℝ := sInf S
  have hw0_nn : 0 ≤ w0 := Real.sInf_nonneg hS_nn
  let above : Finset (Ω × Ω) := Finset.univ.filter (fun p => w0 < 2 * m.dist p.1 p.2)
  have hstep : ∃ w ∈ S, ∀ x : Ω, metricBall m x w = metricBall m x w0 := by
    by_cases hab : above.Nonempty
    · let δ : ℝ := above.inf' hab (fun p => 2 * m.dist p.1 p.2)
      have hδ_gt : w0 < δ := by
        rw [Finset.lt_inf'_iff]
        intro p hp
        exact (Finset.mem_filter.mp hp).2
      have hlt := Real.lt_sInf_add_pos hS_ne (sub_pos.mpr hδ_gt)
      rcases hlt with ⟨w, hwS, hwlt⟩
      have hw_lt_δ : w < δ := by linarith
      have hw0_le_w : w0 ≤ w := csInf_le ⟨0, hS_nn⟩ hwS
      refine ⟨w, hwS, fun x => ?_⟩
      ext y
      simp only [metricBall, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hy
        by_contra hnot
        have hgt : w0 < 2 * m.dist x y := by linarith
        have hmem : (x, y) ∈ above := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩
        have hle : δ ≤ 2 * m.dist x y := Finset.inf'_le (f := fun p : Ω × Ω => 2 * m.dist p.1 p.2) hmem
        linarith
      · intro hy; linarith
    · rcases hS_ne with ⟨w, hwS⟩
      have hw0_le_w : w0 ≤ w := csInf_le ⟨0, hS_nn⟩ hwS
      refine ⟨w, hwS, fun x => ?_⟩
      ext y
      simp only [metricBall, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro _
        by_contra hnot
        exact hab ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, by linarith⟩⟩
      · intro hy; linarith
  rcases hstep with ⟨w, hwS, hball⟩
  exact hS_ball w w0 (hS_nn w hwS) hw0_nn hball hwS

/-- The overall width `W_ε(p)` is attained on a finite metric space. -/
theorem overallWidth_mem [Nonempty Ω] (m : FiniteMetric Ω) (p : ProbDistribution Ω)
    {ε : ℝ} (hε : 0 ≤ ε) :
    overallWidth m p ε ∈ overallWidthSet m p ε :=
  sInf_mem_of_ball_closed m (overallWidthSet m p ε) (overallWidthSet_nonempty m p hε)
    (fun _ hw => hw.1)
    (fun _ _ _ hw2 hb ⟨_, x, hx⟩ => ⟨hw2, x, by rwa [← hb x]⟩)

/-- The error bar width `W_ε(E₁, E)` is attained on a finite metric space. -/
theorem errorBarWidth_mem (m : FiniteMetric Ω) (E₁ E : POVM Ω d) {ε : ℝ} (hε : 0 ≤ ε) :
    errorBarWidth m E₁ E ε ∈ errorBarWidthSet m E₁ E ε :=
  sInf_mem_of_ball_closed m (errorBarWidthSet m E₁ E ε) (errorBarWidthSet_nonempty m E₁ E hε)
    (fun _ hw => hw.1)
    (fun _ _ _ hw2 hb ⟨_, h⟩ => ⟨hw2, fun x ρ hρ => by rw [← hb x]; exact h x ρ hρ⟩)

/-- The overall width is nonnegative. -/
theorem overallWidth_nonneg (m : FiniteMetric Ω) (p : ProbDistribution Ω) (ε : ℝ) :
    0 ≤ overallWidth m p ε :=
  Real.sInf_nonneg fun _ hw => hw.1

/-- The error bar width is nonnegative. -/
theorem errorBarWidth_nonneg (m : FiniteMetric Ω) (E₁ E : POVM Ω d) (ε : ℝ) :
    0 ≤ errorBarWidth m E₁ E ε :=
  Real.sInf_nonneg fun _ hw => hw.1

end MetricAndWidths

/-! ### Helper matrix lemmas: normalized state from PSD effect & trace linearity -/

section MatrixHelpers

variable {Ω d : Type} [Fintype Ω] [Fintype d] [DecidableEq d]

omit [DecidableEq d] in
/-- Inner product `⟪A, B⟫` on `HermitianMat d ℂ` equals `Re Tr(A B)`. -/
theorem hermitian_inner_eq_re_trace (A B : HermitianMat d ℂ) :
    ⟪A, B⟫ = ((A.mat * B.mat).trace).re := by
  exact HermitianMat.inner_eq_re_trace A B

/-- If `E : HermitianMat d ℂ` is PSD (`0 ≤ E`), then `0 ≤ Re Tr(E)` and `Re Tr(E) = 0 → E = 0`. -/
theorem psd_trace_nonneg_and_eq_zero {E : HermitianMat d ℂ} (hE : 0 ≤ E) :
    0 ≤ (E.mat.trace).re ∧ ((E.mat.trace).re = 0 → E = 0) := by
  have hsq : E.sqrt.mat * E.sqrt.mat = E.mat := HermitianMat.sqrt_sq hE
  have hH : E.sqrt.matᴴ = E.sqrt.mat := E.sqrt.2
  have hmul : E.mat = E.sqrt.matᴴ * E.sqrt.mat := by rw [hH, hsq]
  have htr : (E.mat.trace).re = ∑ i : d, ∑ j : d, ‖E.sqrt.mat j i‖ ^ 2 := by
    rw [hmul]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  refine ⟨?_, ?_⟩
  · rw [htr]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  · intro h0
    rw [htr] at h0
    have hS0 : E.sqrt.mat = 0 := by
      ext j i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg (fun a _ =>
        Finset.sum_nonneg fun b _ => sq_nonneg _)).mp h0 i (Finset.mem_univ i)
      have hj := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg _)).mp hi j (Finset.mem_univ j)
      have hn : ‖E.sqrt.mat j i‖ = 0 := by nlinarith [norm_nonneg (E.sqrt.mat j i)]
      exact norm_eq_zero.mp hn
    apply HermitianMat.ext
    rw [← hsq, hS0, Matrix.zero_mul]
    rfl

/-- Given a nonzero PSD Hermitian matrix `E` (`0 ≤ E` and `0 < Re Tr(E)`), its normalization
`E / Tr(E)` is a valid mixed quantum state `MState d`. -/
def stateOfPSD {E : HermitianMat d ℂ} (hE : 0 ≤ E) (htr : 0 < (E.mat.trace).re) : MState d where
  M := ((E.mat.trace).re⁻¹) • E
  nonneg := smul_nonneg (inv_nonneg.mpr htr.le) hE
  tr := by
    simp only [HermitianMat.trace_smul]
    change (E.mat.trace).re⁻¹ * (E.mat.trace).re = 1
    exact inv_mul_cancel₀ (ne_of_gt htr)

/-- Measurement probability of an effect `F` on `stateOfPSD hE htr` equals `Re Tr(F E) / Re Tr(E)`. -/
theorem measure_stateOfPSD {E : HermitianMat d ℂ} (hE : 0 ≤ E) (htr : 0 < (E.mat.trace).re)
    (F : POVM Ω d) (y : Ω) :
    (F.measure (stateOfPSD hE htr) y : ℝ) =
      ((F.mats y).mat * E.mat).trace.re / (E.mat.trace).re := by
  change ⟪F.mats y, ((E.mat.trace).re⁻¹) • E⟫ = _
  rw [real_inner_smul_right, hermitian_inner_eq_re_trace]
  ring

/-- For a PVM `A` and any outcome `x` with `0 < Re Tr(A_x)`, the normalized projection state
`ρ_x = A_x / Tr(A_x)` satisfies `A.measure ρ_x x = 1`. -/
theorem pvm_stateOfPSD_measure_self {A : POVM Ω d} (hA : IsPVM A) {x : Ω}
    (htr : 0 < ((A.mats x).mat.trace).re) :
    (A.measure (stateOfPSD (A.nonneg x) htr) x : ℝ) = 1 := by
  rw [measure_stateOfPSD, hA.idem x, div_self (ne_of_gt htr)]

/-- Weighted averaging (pigeonhole): if `0 ≤ w i` for all `i`, `0 < ∑ w i`, and
`c * ∑ w i ≤ ∑ g i`, then some `i` has `0 < w i` and `c * w i ≤ g i`. -/
theorem exists_pos_weight_ge {ι : Type*} (s : Finset ι) (w g : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i) (hpos : 0 < ∑ i ∈ s, w i)
    (hzero : ∀ i ∈ s, w i = 0 → g i = 0) {c : ℝ}
    (hsum : c * ∑ i ∈ s, w i ≤ ∑ i ∈ s, g i) :
    ∃ i ∈ s, 0 < w i ∧ c * w i ≤ g i := by
  by_contra hnot
  push Not at hnot
  have hlt : ∀ i ∈ s, g i ≤ c * w i := by
    intro i hi
    rcases lt_or_eq_of_le (hw i hi) with hgt | heq
    · exact le_of_lt (hnot i hi hgt)
    · rw [← heq, hzero i hi heq.symm, mul_zero]
  have hex : ∃ i ∈ s, 0 < w i := by
    by_contra hall
    push Not at hall
    have h0 : ∑ i ∈ s, w i = 0 := Finset.sum_eq_zero fun i hi => le_antisymm (hall i hi) (hw i hi)
    linarith
  rcases hex with ⟨i₀, hi₀, hw₀⟩
  have hstrict : ∑ i ∈ s, g i < ∑ i ∈ s, c * w i :=
    Finset.sum_lt_sum hlt ⟨i₀, hi₀, hnot i₀ hi₀ hw₀⟩
  rw [← Finset.mul_sum] at hstrict
  linarith

end MatrixHelpers

/-! ### Theorem 1: Remote-state-preparation bridge between error bar width and overall width -/

section Theorem1

variable {ΩA ΩB d : Type} [Fintype ΩA] [Fintype ΩB] [Fintype d] [DecidableEq d]

/-- Core inequality Eq. (8) in Miyadera's proof of Theorem 1: for any pair of PVMs `A, B` on finite
metric spaces, any joint POVM `M` on `ΩA × ΩB` with marginals `M₁, M₂`, and any admissible error-bar
widths `w₁ ∈ errorBarWidthSet mA M₁ A ε₁` and `w₂ ∈ errorBarWidthSet mB M₂ B ε₂`, there exist
`(x', y')` and a quantum state `ρ` (`= M_{x'y'} / Tr(M_{x'y'})`) satisfying
`ρ^A(O(x', w₁)) + ρ^B(O(y', w₂)) ≥ 2 - ε₁ - ε₂`. -/
theorem theorem1_eq8_witness [Nonempty d]
    (mA : FiniteMetric ΩA) (mB : FiniteMetric ΩB)
    (A : POVM ΩA d) (B : POVM ΩB d) (hA : IsPVM A) (hB : IsPVM B)
    (M : POVM (ΩA × ΩB) d) {ε₁ ε₂ w₁ w₂ : ℝ}
    (hw₁ : w₁ ∈ errorBarWidthSet mA (marginalFst M) A ε₁)
    (hw₂ : w₂ ∈ errorBarWidthSet mB (marginalSnd M) B ε₂) :
    ∃ (x' : ΩA) (y' : ΩB) (ρ : MState d),
      2 - ε₁ - ε₂ ≤
        (∑ x ∈ metricBall mA x' w₁, (A.measure ρ x : ℝ)) +
          (∑ y ∈ metricBall mB y' w₂, (B.measure ρ y : ℝ)) := by
  classical
  have hd_pos : 0 < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos (α := d)
  -- Step 1: Summed error-bar bound for A (Eq. (4) & Eq. (5))
  have hA_each : ∀ x : ΩA,
      (1 - ε₁) * ((A.mats x).mat.trace).re ≤
        ∑ x' ∈ metricBall mA x w₁, ∑ y' : ΩB, ((M.mats (x', y')).mat * (A.mats x).mat).trace.re := by
    intro x
    have htr_nn := (psd_trace_nonneg_and_eq_zero (A.nonneg x)).1
    rcases lt_or_eq_of_le htr_nn with hpos | hzero
    · have hmeas := hw₁.2 x (stateOfPSD (A.nonneg x) hpos) (pvm_stateOfPSD_measure_self hA hpos)
      have hrew :
          ∑ x' ∈ metricBall mA x w₁, ((marginalFst M).measure (stateOfPSD (A.nonneg x) hpos) x' : ℝ) =
            (∑ x' ∈ metricBall mA x w₁, ∑ y' : ΩB,
              ((M.mats (x', y')).mat * (A.mats x).mat).trace.re) / ((A.mats x).mat.trace).re := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun x' _ => ?_
        rw [measure_stateOfPSD]
        congr 1
        change ((∑ y' : ΩB, M.mats (x', y')).mat * (A.mats x).mat).trace.re = _
        rw [HermitianMat.mat_finset_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      rw [hrew, le_div_iff₀ hpos] at hmeas
      exact hmeas
    · have hAx0 : A.mats x = 0 := (psd_trace_nonneg_and_eq_zero (A.nonneg x)).2 hzero.symm
      rw [← hzero, mul_zero]
      have hzero_sum :
          ∑ x' ∈ metricBall mA x w₁, ∑ y' : ΩB, ((M.mats (x', y')).mat * (A.mats x).mat).trace.re = 0 := by
        refine Finset.sum_eq_zero fun x' _ => Finset.sum_eq_zero fun y' _ => ?_
        rw [hAx0]; simp
      linarith
  have hB_each : ∀ y : ΩB,
      (1 - ε₂) * ((B.mats y).mat.trace).re ≤
        ∑ y' ∈ metricBall mB y w₂, ∑ x' : ΩA, ((M.mats (x', y')).mat * (B.mats y).mat).trace.re := by
    intro y
    have htr_nn := (psd_trace_nonneg_and_eq_zero (B.nonneg y)).1
    rcases lt_or_eq_of_le htr_nn with hpos | hzero
    · have hmeas := hw₂.2 y (stateOfPSD (B.nonneg y) hpos) (pvm_stateOfPSD_measure_self hB hpos)
      have hrew :
          ∑ y' ∈ metricBall mB y w₂, ((marginalSnd M).measure (stateOfPSD (B.nonneg y) hpos) y' : ℝ) =
            (∑ y' ∈ metricBall mB y w₂, ∑ x' : ΩA,
              ((M.mats (x', y')).mat * (B.mats y).mat).trace.re) / ((B.mats y).mat.trace).re := by
        rw [Finset.sum_div]
        refine Finset.sum_congr rfl fun y' _ => ?_
        rw [measure_stateOfPSD]
        congr 1
        change ((∑ x' : ΩA, M.mats (x', y')).mat * (B.mats y).mat).trace.re = _
        rw [HermitianMat.mat_finset_sum, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
      rw [hrew, le_div_iff₀ hpos] at hmeas
      exact hmeas
    · have hBy0 : B.mats y = 0 := (psd_trace_nonneg_and_eq_zero (B.nonneg y)).2 hzero.symm
      rw [← hzero, mul_zero]
      have hzero_sum :
          ∑ y' ∈ metricBall mB y w₂, ∑ x' : ΩA, ((M.mats (x', y')).mat * (B.mats y).mat).trace.re = 0 := by
        refine Finset.sum_eq_zero fun y' _ => Finset.sum_eq_zero fun x' _ => ?_
        rw [hBy0]; simp
      linarith
  -- Sum over x ∈ ΩA and swap sums using symmetry of mA
  have hA_tr_sum : ∑ x : ΩA, ((A.mats x).mat.trace).re = (Fintype.card d : ℝ) := by
    have hnorm : ∑ x : ΩA, (A.mats x).mat = 1 := by
      simpa using congrArg HermitianMat.mat A.normalized
    rw [← Complex.re_sum, ← Matrix.trace_sum, hnorm, Matrix.trace_one]
    simp
  have hB_tr_sum : ∑ y : ΩB, ((B.mats y).mat.trace).re = (Fintype.card d : ℝ) := by
    have hnorm : ∑ y : ΩB, (B.mats y).mat = 1 := by
      simpa using congrArg HermitianMat.mat B.normalized
    rw [← Complex.re_sum, ← Matrix.trace_sum, hnorm, Matrix.trace_one]
    simp
  have hM_tr_sum : ∑ p : ΩA × ΩB, ((M.mats p).mat.trace).re = (Fintype.card d : ℝ) := by
    have hnorm : ∑ p : ΩA × ΩB, (M.mats p).mat = 1 := by
      simpa using congrArg HermitianMat.mat M.normalized
    rw [← Complex.re_sum, ← Matrix.trace_sum, hnorm, Matrix.trace_one]
    simp
  have hA_swap :
      ∑ x : ΩA, ∑ x' ∈ metricBall mA x w₁, ∑ y' : ΩB,
          ((M.mats (x', y')).mat * (A.mats x).mat).trace.re =
        ∑ p : ΩA × ΩB, ∑ x ∈ metricBall mA p.1 w₁,
          ((A.mats x).mat * (M.mats p).mat).trace.re := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ x : ΩA,
        ∑ x' ∈ metricBall mA x w₁, ∑ y' : ΩB, ((M.mats (x', y')).mat * (A.mats x).mat).trace.re =
          ∑ x' : ΩA, ∑ y' : ΩB,
            if x' ∈ metricBall mA x w₁ then ((A.mats x).mat * (M.mats (x', y')).mat).trace.re else 0 := by
      intro x
      have hfilt : Finset.univ.filter (fun x' => x' ∈ metricBall mA x w₁) = metricBall mA x w₁ := by
        ext x'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hite : ∀ x' : ΩA,
          (∑ y' : ΩB,
            if x' ∈ metricBall mA x w₁ then ((A.mats x).mat * (M.mats (x', y')).mat).trace.re else 0) =
          if x' ∈ metricBall mA x w₁ then
            ∑ y' : ΩB, ((A.mats x).mat * (M.mats (x', y')).mat).trace.re
          else 0 := by
        intro x'
        by_cases hx' : x' ∈ metricBall mA x w₁ <;> simp [hx']
      simp_rw [hite]
      rw [← Finset.sum_filter, hfilt]
      refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
      rw [Matrix.trace_mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun y' _ => ?_
    simp_rw [mem_metricBall_symm mA _ x' w₁]
    rw [← Finset.sum_filter]
    congr 1
    ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hB_swap :
      ∑ y : ΩB, ∑ y' ∈ metricBall mB y w₂, ∑ x' : ΩA,
          ((M.mats (x', y')).mat * (B.mats y).mat).trace.re =
        ∑ p : ΩA × ΩB, ∑ y ∈ metricBall mB p.2 w₂,
          ((B.mats y).mat * (M.mats p).mat).trace.re := by
    rw [Fintype.sum_prod_type]
    have h1 : ∀ y : ΩB,
        ∑ y' ∈ metricBall mB y w₂, ∑ x' : ΩA, ((M.mats (x', y')).mat * (B.mats y).mat).trace.re =
          ∑ y' : ΩB, ∑ x' : ΩA,
            if y' ∈ metricBall mB y w₂ then ((B.mats y).mat * (M.mats (x', y')).mat).trace.re else 0 := by
      intro y
      have hfilt : Finset.univ.filter (fun y' => y' ∈ metricBall mB y w₂) = metricBall mB y w₂ := by
        ext y'; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hite : ∀ y' : ΩB,
          (∑ x' : ΩA,
            if y' ∈ metricBall mB y w₂ then ((B.mats y).mat * (M.mats (x', y')).mat).trace.re else 0) =
          if y' ∈ metricBall mB y w₂ then
            ∑ x' : ΩA, ((B.mats y).mat * (M.mats (x', y')).mat).trace.re
          else 0 := by
        intro y'
        by_cases hy' : y' ∈ metricBall mB y w₂ <;> simp [hy']
      simp_rw [hite]
      rw [← Finset.sum_filter, hfilt]
      refine Finset.sum_congr rfl fun y' _ => Finset.sum_congr rfl fun x' _ => ?_
      rw [Matrix.trace_mul_comm]
    simp_rw [h1]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext y'
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
    simp_rw [mem_metricBall_symm mB _ y' w₂]
    rw [← Finset.sum_filter]
    congr 1
    ext y; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have hA_tot :
      (1 - ε₁) * (Fintype.card d : ℝ) ≤
        ∑ p : ΩA × ΩB, ∑ x ∈ metricBall mA p.1 w₁, ((A.mats x).mat * (M.mats p).mat).trace.re := by
    rw [← hA_swap, ← hA_tr_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun x _ => hA_each x
  have hB_tot :
      (1 - ε₂) * (Fintype.card d : ℝ) ≤
        ∑ p : ΩA × ΩB, ∑ y ∈ metricBall mB p.2 w₂, ((B.mats y).mat * (M.mats p).mat).trace.re := by
    rw [← hB_swap, ← hB_tr_sum, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => hB_each y
  -- Combine and apply weighted pigeonhole on M_{x'y'}
  let w : ΩA × ΩB → ℝ := fun p => ((M.mats p).mat.trace).re
  let g : ΩA × ΩB → ℝ := fun p =>
    (∑ x ∈ metricBall mA p.1 w₁, ((A.mats x).mat * (M.mats p).mat).trace.re) +
      (∑ y ∈ metricBall mB p.2 w₂, ((B.mats y).mat * (M.mats p).mat).trace.re)
  have hpig : ∃ p ∈ Finset.univ, 0 < w p ∧ (2 - ε₁ - ε₂) * w p ≤ g p := by
    apply exists_pos_weight_ge Finset.univ w g
    · intro p _; exact (psd_trace_nonneg_and_eq_zero (M.nonneg p)).1
    · rw [show ∑ p ∈ Finset.univ, w p = (Fintype.card d : ℝ) from hM_tr_sum]; exact hd_pos
    · intro p _ hw0
      have hMp0 : M.mats p = 0 := (psd_trace_nonneg_and_eq_zero (M.nonneg p)).2 hw0
      simp [g, hMp0]
    · rw [show ∑ p ∈ Finset.univ, w p = (Fintype.card d : ℝ) from hM_tr_sum,
        show ∑ p ∈ Finset.univ, g p =
          (∑ p : ΩA × ΩB, ∑ x ∈ metricBall mA p.1 w₁, ((A.mats x).mat * (M.mats p).mat).trace.re) +
            (∑ p : ΩA × ΩB, ∑ y ∈ metricBall mB p.2 w₂, ((B.mats y).mat * (M.mats p).mat).trace.re)
          from Finset.sum_add_distrib]
      linarith
  rcases hpig with ⟨⟨x', y'⟩, _, hw_pos, hge⟩
  let ρ : MState d := stateOfPSD (M.nonneg (x', y')) hw_pos
  refine ⟨x', y', ρ, ?_⟩
  have hrewA :
      ∑ x ∈ metricBall mA x' w₁, (A.measure ρ x : ℝ) =
        (∑ x ∈ metricBall mA x' w₁, ((A.mats x).mat * (M.mats (x', y')).mat).trace.re) / w (x', y') := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => measure_stateOfPSD _ _ A x
  have hrewB :
      ∑ y ∈ metricBall mB y' w₂, (B.measure ρ y : ℝ) =
        (∑ y ∈ metricBall mB y' w₂, ((B.mats y).mat * (M.mats (x', y')).mat).trace.re) / w (x', y') := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun y _ => measure_stateOfPSD _ _ B y
  rw [hrewA, hrewB, ← add_div, le_div_iff₀ hw_pos]
  exact hge

/-- Theorem 1 (Eqs. (9)–(10)): for any pair of PVMs `A, B` on finite metric spaces, any joint POVM
`M` on `ΩA × ΩB` with marginals `M₁ = marginalFst M` and `M₂ = marginalSnd M`, and any
`ε₁, ε₂ ∈ [0, 1]` with `ε₁ + ε₂ ≤ 1`, there exists a state `ρ : MState d` satisfying
`W_{ε₁+ε₂}(ρ^A) ≤ W_{ε₁}(M₁, A)` and `W_{ε₁+ε₂}(ρ^B) ≤ W_{ε₂}(M₂, B)`. -/
theorem theorem1_width_bridge [Nonempty d]
    (mA : FiniteMetric ΩA) (mB : FiniteMetric ΩB)
    (A : POVM ΩA d) (B : POVM ΩB d) (hA : IsPVM A) (hB : IsPVM B)
    (M : POVM (ΩA × ΩB) d) {ε₁ ε₂ : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) :
    ∃ ρ : MState d,
      overallWidth mA (A.measure ρ) (ε₁ + ε₂) ≤ errorBarWidth mA (marginalFst M) A ε₁ ∧
      overallWidth mB (B.measure ρ) (ε₁ + ε₂) ≤ errorBarWidth mB (marginalSnd M) B ε₂ := by
  have hw₁ := errorBarWidth_mem mA (marginalFst M) A hε₁
  have hw₂ := errorBarWidth_mem mB (marginalSnd M) B hε₂
  rcases theorem1_eq8_witness mA mB A B hA hB M hw₁ hw₂ with ⟨x', y', ρ, hsum⟩
  have hA_le1 : ∑ x ∈ metricBall mA x' (errorBarWidth mA (marginalFst M) A ε₁), (A.measure ρ x : ℝ) ≤ 1 := by
    calc _ ≤ ∑ x : ΩA, (A.measure ρ x : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun x => (A.measure ρ x).zero_le_coe
      _ = 1 := (A.measure ρ).normalized
  have hB_le1 : ∑ y ∈ metricBall mB y' (errorBarWidth mB (marginalSnd M) B ε₂), (B.measure ρ y : ℝ) ≤ 1 := by
    calc _ ≤ ∑ y : ΩB, (B.measure ρ y : ℝ) :=
          Finset.sum_le_univ_sum_of_nonneg fun y => (B.measure ρ y).zero_le_coe
      _ = 1 := (B.measure ρ).normalized
  refine ⟨ρ, ?_, ?_⟩
  · apply csInf_le ⟨0, fun _ hw => hw.1⟩
    exact ⟨hw₁.1, x', by linarith⟩
  · apply csInf_le ⟨0, fun _ hw => hw.1⟩
    exact ⟨hw₂.1, y', by linarith⟩

end Theorem1

/-! ### Landau–Pollak Inequality and Theorem 2 -/

section LandauPollakAndTheorem2

variable {ΩA ΩB d : Type} [Fintype ΩA] [Fintype ΩB] [Fintype d] [DecidableEq d]

/-- Unconditional mixed-state Landau–Pollak inequality: for any density matrix `ρ`, any two
orthogonal projections `P, Q` (`Pᴴ = P = P²`, `Qᴴ = Q = Q²`), and any spectral-norm bound `c ≥ 0`
satisfying `Re Tr(ρ P Q) ≤ c * √(Re Tr(ρ P) * Re Tr(ρ Q))`,
`Re Tr(ρ P) + Re Tr(ρ Q) ≤ 1 + c`. -/
theorem landau_pollak_general (ρ : MState d) {P Q : Matrix d d ℂ}
    (hPH : P.IsHermitian) (hP2 : P * P = P) (hQH : Q.IsHermitian) (hQ2 : Q * Q = Q)
    {c : ℝ} (hc : 0 ≤ c)
    (hPQ : ((P * Q * ρ.m).trace).re ≤
      c * Real.sqrt (((P * ρ.m).trace).re * ((Q * ρ.m).trace).re)) :
    ((P * ρ.m).trace).re + ((Q * ρ.m).trace).re ≤ 1 + c := by
  set S : Matrix d d ℂ := ρ.M.sqrt.mat
  have hSH : Sᴴ = S := ρ.M.sqrt.2
  have hS2 : S * S = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
  set p : ℝ := ((P * ρ.m).trace).re
  set q : ℝ := ((Q * ρ.m).trace).re
  have hp_nn : 0 ≤ p := by
    have heq : (P * ρ.m).trace = ((P * S)ᴴ * (P * S)).trace := by
      rw [← hS2, Matrix.conjTranspose_mul, hPH.eq, hSH]
      calc (P * (S * S)).trace = ((P * S) * S).trace := by simp [Matrix.mul_assoc]
        _ = (S * (P * S)).trace := Matrix.trace_mul_comm _ _
        _ = (S * ((P * P) * S)).trace := by rw [hP2]
        _ = (S * P * (P * S)).trace := by simp [Matrix.mul_assoc]
    have htr : ((P * S)ᴴ * (P * S)).trace.re = ∑ i : d, ∑ j : d, ‖(P * S) j i‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    change (P * ρ.m).trace.re ≥ 0
    rw [heq, htr]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hq_nn : 0 ≤ q := by
    have heq : (Q * ρ.m).trace = ((Q * S)ᴴ * (Q * S)).trace := by
      rw [← hS2, Matrix.conjTranspose_mul, hQH.eq, hSH]
      calc (Q * (S * S)).trace = ((Q * S) * S).trace := by simp [Matrix.mul_assoc]
        _ = (S * (Q * S)).trace := Matrix.trace_mul_comm _ _
        _ = (S * ((Q * Q) * S)).trace := by rw [hQ2]
        _ = (S * Q * (Q * S)).trace := by simp [Matrix.mul_assoc]
    have htr : ((Q * S)ᴴ * (Q * S)).trace.re = ∑ i : d, ∑ j : d, ‖(Q * S) j i‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    change (Q * ρ.m).trace.re ≥ 0
    rw [heq, htr]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  -- Hilbert-Schmidt Cauchy-Schwarz between U = S and V = (P + Q) * S:
  -- 0 ≤ Re Tr((V - (p + q) U)ᴴ (V - (p + q) U)) = Re Tr(Vᴴ V) - (p + q)²
  set V : Matrix d d ℂ := (P + Q) * S
  set s : ℝ := p + q
  have hnonneg : 0 ≤ (((V - (s : ℂ) • S)ᴴ * (V - (s : ℂ) • S)).trace).re := by
    have htr :
        (((V - (s : ℂ) • S)ᴴ * (V - (s : ℂ) • S)).trace).re =
          ∑ i : d, ∑ j : d, ‖(V - (s : ℂ) • S) j i‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [htr]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hSV : ((Sᴴ * V).trace).re = s := by
    rw [hSH]
    have h1 : (S * ((P + Q) * S)).trace = ((P + Q) * ρ.m).trace := by
      calc (S * ((P + Q) * S)).trace = ((S * (P + Q)) * S).trace := by simp [Matrix.mul_assoc]
        _ = (S * (S * (P + Q))).trace := Matrix.trace_mul_comm _ _
        _ = (ρ.m * (P + Q)).trace := by rw [← Matrix.mul_assoc, hS2]
        _ = ((P + Q) * ρ.m).trace := Matrix.trace_mul_comm _ _
    rw [h1, add_mul, Matrix.trace_add, Complex.add_re]
  have hVS : ((Vᴴ * S).trace).re = s := by
    have hconj : (Vᴴ * S).trace = star (Sᴴ * V).trace := by
      rw [← Matrix.trace_conjTranspose]
      congr 1
      simp [Matrix.conjTranspose_mul]
    rw [hconj, Complex.star_def, Complex.conj_re, hSV]
  have hSS : ((Sᴴ * S).trace).re = 1 := by
    rw [hSH, hS2, ρ.tr', Complex.one_re]
  have hVV : ((Vᴴ * V).trace).re = s + 2 * ((P * Q * ρ.m).trace).re := by
    have h1 : (Vᴴ * V).trace = ((P + Q) * (P + Q) * ρ.m).trace := by
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_add, hPH.eq, hQH.eq, hSH]
      calc (S * (P + Q) * ((P + Q) * S)).trace
          = ((S * ((P + Q) * (P + Q))) * S).trace := by simp [Matrix.mul_assoc]
        _ = (S * (S * ((P + Q) * (P + Q)))).trace := Matrix.trace_mul_comm _ _
        _ = (ρ.m * ((P + Q) * (P + Q))).trace := by rw [← Matrix.mul_assoc, hS2]
        _ = ((P + Q) * (P + Q) * ρ.m).trace := Matrix.trace_mul_comm _ _
    have h2 : (P + Q) * (P + Q) = P + Q + P * Q + Q * P := by
      simp only [add_mul, mul_add, hP2, hQ2]; abel
    have hQP : ((Q * P * ρ.m).trace).re = ((P * Q * ρ.m).trace).re := by
      have hconj : star (P * Q * ρ.m).trace = (Q * P * ρ.m).trace := by
        rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
          ρ.Hermitian.eq, hPH.eq, hQH.eq]
        exact Matrix.trace_mul_comm _ _
      rw [← hconj, Complex.star_def, Complex.conj_re]
    rw [h1, h2, add_mul, add_mul, add_mul, Matrix.trace_add, Matrix.trace_add, Matrix.trace_add,
      Complex.add_re, Complex.add_re, Complex.add_re, hQP]
    simp only [s, p, q]; ring
  have hexp :
      (((V - (s : ℂ) • S)ᴴ * (V - (s : ℂ) • S)).trace).re =
        ((Vᴴ * V).trace).re - s ^ 2 := by
    have hmat :
        (V - (s : ℂ) • S)ᴴ * (V - (s : ℂ) • S) =
          Vᴴ * V - (s : ℂ) • (Vᴴ * S) - (s : ℂ) • (Sᴴ * V) + ((s ^ 2 : ℝ) : ℂ) • (Sᴴ * S) := by
      simp only [Matrix.conjTranspose_sub, Matrix.conjTranspose_smul, Complex.star_def,
        Complex.conj_ofReal, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, smul_smul,
        sq, Complex.ofReal_mul]
      abel
    rw [hmat, Matrix.trace_add, Matrix.trace_sub, Matrix.trace_sub, Matrix.trace_smul,
      Matrix.trace_smul, Matrix.trace_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
      Complex.add_re, Complex.sub_re, Complex.sub_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hVS, hSV, hSS]
    ring
  have hquad : s ^ 2 ≤ s + 2 * ((P * Q * ρ.m).trace).re := by linarith
  -- AM-GM: 2 √(p q) ≤ p + q = s
  have hamgm : 2 * Real.sqrt (p * q) ≤ s := by
    have hsq : (2 * Real.sqrt (p * q)) ^ 2 ≤ s ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hp_nn hq_nn)]
      nlinarith [sq_nonneg (p - q)]
    nlinarith [Real.sqrt_nonneg (p * q), add_nonneg hp_nn hq_nn]
  have hkey : s ^ 2 ≤ (1 + c) * s := by
    have h1 : 2 * ((P * Q * ρ.m).trace).re ≤ c * s := by
      calc 2 * ((P * Q * ρ.m).trace).re
          ≤ 2 * (c * Real.sqrt (p * q)) := by linarith
        _ = c * (2 * Real.sqrt (p * q)) := by ring
        _ ≤ c * s := mul_le_mul_of_nonneg_left hamgm hc
    linarith
  by_cases hs0 : s = 0
  · linarith
  · have hs_pos : 0 < s := lt_of_le_of_ne (add_nonneg hp_nn hq_nn) (Ne.symm hs0)
    nlinarith

/-- Hilbert–Schmidt trace bound for projections:
`Re Tr(ρ P Q) ≤ √(Re Tr(P Q)) · √(Re Tr(ρ P) · Re Tr(ρ Q))`, yielding the Landau–Pollak bound
`Re Tr(ρ P) + Re Tr(ρ Q) ≤ 1 + √(Re Tr(P Q))` used in Miyadera's Theorem 2. -/
theorem landau_pollak_hs_bound (ρ : MState d) {P Q : Matrix d d ℂ}
    (hPH : P.IsHermitian) (hP2 : P * P = P) (hQH : Q.IsHermitian) (hQ2 : Q * Q = Q) :
    ((P * ρ.m).trace).re + ((Q * ρ.m).trace).re ≤ 1 + Real.sqrt ((P * Q).trace.re) := by
  set S : Matrix d d ℂ := ρ.M.sqrt.mat
  have hSH : Sᴴ = S := ρ.M.sqrt.2
  have hS2 : S * S = ρ.m := HermitianMat.sqrt_sq ρ.pos.le
  -- First show Re Tr(P Q) = ‖P Q‖_HS² ≥ 0
  have hPQ_hs : ((P * Q).trace).re = (((P * Q)ᴴ * (P * Q)).trace).re := by
    have h : ((P * Q)ᴴ * (P * Q)).trace = (P * Q).trace := by
      rw [Matrix.conjTranspose_mul, hPH.eq, hQH.eq]
      calc (Q * P * (P * Q)).trace = (Q * (P * P) * Q).trace := by simp [Matrix.mul_assoc]
        _ = ((Q * P) * Q).trace := by rw [hP2]
        _ = (Q * (Q * P)).trace := Matrix.trace_mul_comm _ _
        _ = ((Q * Q) * P).trace := by simp [Matrix.mul_assoc]
        _ = (Q * P).trace := by rw [hQ2]
        _ = (P * Q).trace := Matrix.trace_mul_comm _ _
    rw [h]
  -- Helper: Frobenius norm squared of any matrix X
  have hfrob : ∀ X : Matrix d d ℂ, ((Xᴴ * X).trace).re = ∑ i : d, ∑ j : d, ‖X j i‖ ^ 2 := by
    intro X
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Complex.re_sum]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  -- For any X, Y, Z: |Tr(Xᴴ Y Z)| ≤ ‖X‖_HS * ‖Y‖_HS * ‖Z‖_HS
  -- Here Tr(ρ P Q) = Tr((P S)ᴴ * (P Q) * (Q S))!
  set X : Matrix d d ℂ := P * S
  set Y : Matrix d d ℂ := P * Q
  set Z : Matrix d d ℂ := Q * S
  have htr_eq : (P * Q * ρ.m).trace = (Xᴴ * Y * Z).trace := by
    rw [← hS2, Matrix.conjTranspose_mul, hPH.eq, hSH]
    calc (P * Q * (S * S)).trace
        = ((P * Q * S) * S).trace := by simp [Matrix.mul_assoc]
      _ = (S * (P * Q * S)).trace := Matrix.trace_mul_comm _ _
      _ = (S * ((P * P) * (Q * Q) * S)).trace := by rw [hP2, hQ2]
      _ = (S * P * (P * Q) * (Q * S)).trace := by simp [Matrix.mul_assoc]
  have hX2 : ((Xᴴ * X).trace).re = ((P * ρ.m).trace).re := by
    have h : (Xᴴ * X).trace = (P * ρ.m).trace := by
      rw [Matrix.conjTranspose_mul, hPH.eq, hSH, ← hS2]
      calc (S * P * (P * S)).trace = (S * ((P * P) * S)).trace := by simp [Matrix.mul_assoc]
        _ = (S * (P * S)).trace := by rw [hP2]
        _ = ((P * S) * S).trace := Matrix.trace_mul_comm _ _
        _ = (P * (S * S)).trace := by simp [Matrix.mul_assoc]
    rw [h]
  have hZ2 : ((Zᴴ * Z).trace).re = ((Q * ρ.m).trace).re := by
    have h : (Zᴴ * Z).trace = (Q * ρ.m).trace := by
      rw [Matrix.conjTranspose_mul, hQH.eq, hSH, ← hS2]
      calc (S * Q * (Q * S)).trace = (S * ((Q * Q) * S)).trace := by simp [Matrix.mul_assoc]
        _ = (S * (Q * S)).trace := by rw [hQ2]
        _ = ((Q * S) * S).trace := Matrix.trace_mul_comm _ _
        _ = (Q * (S * S)).trace := by simp [Matrix.mul_assoc]
    rw [h]
  -- Submultiplicativity + CS: |Tr(Xᴴ (Y Z))|² ≤ ‖X‖_HS² * ‖Y Z‖_HS² ≤ ‖X‖_HS² * ‖Y‖_HS² * ‖Z‖_HS²
  have hCS_mat : ∀ A B : Matrix d d ℂ,
      ‖(Aᴴ * B).trace‖ ^ 2 ≤ ((Aᴴ * A).trace).re * ((Bᴴ * B).trace).re := by
    intro A B
    have hAB : (Aᴴ * B).trace = ∑ p : d × d, star (A p.1 p.2) * B p.1 p.2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type]
      rw [Finset.sum_comm]
    have hAA : ((Aᴴ * A).trace).re = ∑ p : d × d, ‖A p.1 p.2‖ ^ 2 := by
      rw [hfrob, Fintype.sum_prod_type, Finset.sum_comm]
    have hBB : ((Bᴴ * B).trace).re = ∑ p : d × d, ‖B p.1 p.2‖ ^ 2 := by
      rw [hfrob, Fintype.sum_prod_type, Finset.sum_comm]
    rw [hAB, hAA, hBB]
    calc ‖∑ p : d × d, star (A p.1 p.2) * B p.1 p.2‖ ^ 2
        ≤ (∑ p : d × d, ‖star (A p.1 p.2) * B p.1 p.2‖) ^ 2 := by
          have h1 := norm_sum_le Finset.univ (fun p : d × d => star (A p.1 p.2) * B p.1 p.2)
          exact pow_le_pow_left₀ (norm_nonneg _) h1 2
      _ = (∑ p : d × d, ‖A p.1 p.2‖ * ‖B p.1 p.2‖) ^ 2 := by
          congr 1; refine Finset.sum_congr rfl fun p _ => by rw [norm_mul, norm_star]
      _ ≤ (∑ p : d × d, ‖A p.1 p.2‖ ^ 2) * (∑ p : d × d, ‖B p.1 p.2‖ ^ 2) :=
          Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hsubmult : ∀ A B : Matrix d d ℂ,
      (((A * B)ᴴ * (A * B)).trace).re ≤ ((Aᴴ * A).trace).re * ((Bᴴ * B).trace).re := by
    intro A B
    rw [hfrob, hfrob, hfrob]
    calc ∑ i : d, ∑ j : d, ‖(A * B) j i‖ ^ 2
        = ∑ j : d, ∑ i : d, ‖∑ k : d, A j k * B k i‖ ^ 2 := by
          rw [Finset.sum_comm]
          simp only [Matrix.mul_apply]
      _ ≤ ∑ j : d, ∑ i : d, (∑ k : d, ‖A j k‖ ^ 2) * (∑ k : d, ‖B k i‖ ^ 2) := by
          refine Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun i _ => ?_
          calc ‖∑ k : d, A j k * B k i‖ ^ 2
              ≤ (∑ k : d, ‖A j k * B k i‖) ^ 2 :=
                pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
            _ = (∑ k : d, ‖A j k‖ * ‖B k i‖) ^ 2 := by
                congr 1; refine Finset.sum_congr rfl fun k _ => norm_mul _ _
            _ ≤ (∑ k : d, ‖A j k‖ ^ 2) * (∑ k : d, ‖B k i‖ ^ 2) :=
                Finset.sum_mul_sq_le_sq_mul_sq _ _ _
      _ = (∑ k : d, ∑ j : d, ‖A j k‖ ^ 2) * (∑ i : d, ∑ k : d, ‖B k i‖ ^ 2) := by
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
          congr 1
          rw [Finset.sum_comm]
  have hbound :
      ((P * Q * ρ.m).trace).re ≤
        Real.sqrt ((P * Q).trace.re) * Real.sqrt (((P * ρ.m).trace).re * ((Q * ρ.m).trace).re) := by
    have hre_le : ((P * Q * ρ.m).trace).re ≤ ‖(Xᴴ * (Y * Z)).trace‖ := by
      rw [htr_eq, Matrix.mul_assoc]
      exact Complex.re_le_norm _
    have hnorm_sq :
        ‖(Xᴴ * (Y * Z)).trace‖ ^ 2 ≤
          ((Yᴴ * Y).trace).re * (((Xᴴ * X).trace).re * ((Zᴴ * Z).trace).re) := by
      have h1 := hCS_mat X (Y * Z)
      have h2 := hsubmult Y Z
      have hXnn : 0 ≤ ((Xᴴ * X).trace).re := by
        rw [hfrob]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
      nlinarith
    rw [← hPQ_hs, hX2, hZ2] at hnorm_sq
    have hYnn : 0 ≤ ((P * Q).trace).re := by
      rw [hPQ_hs, hfrob]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hXnn : 0 ≤ ((P * ρ.m).trace).re := by
      rw [← hX2, hfrob]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hZnn : 0 ≤ ((Q * ρ.m).trace).re := by
      rw [← hZ2, hfrob]; exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
    have hsq_rhs :
        (Real.sqrt ((P * Q).trace.re) *
          Real.sqrt (((P * ρ.m).trace).re * ((Q * ρ.m).trace).re)) ^ 2 =
          ((P * Q).trace).re * (((P * ρ.m).trace).re * ((Q * ρ.m).trace).re) := by
      rw [mul_pow, Real.sq_sqrt hYnn, Real.sq_sqrt (mul_nonneg hXnn hZnn)]
    have hle_norm :
        ‖(Xᴴ * (Y * Z)).trace‖ ≤
          Real.sqrt ((P * Q).trace.re) *
            Real.sqrt (((P * ρ.m).trace).re * ((Q * ρ.m).trace).re) := by
      have hsq_le :
          ‖(Xᴴ * (Y * Z)).trace‖ ^ 2 ≤
            (Real.sqrt ((P * Q).trace.re) *
              Real.sqrt (((P * ρ.m).trace).re * ((Q * ρ.m).trace).re)) ^ 2 := by
        rw [hsq_rhs]
        exact hnorm_sq
      have hrhs_nn : 0 ≤ Real.sqrt ((P * Q).trace.re) *
          Real.sqrt (((P * ρ.m).trace).re * ((Q * ρ.m).trace).re) :=
        mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      nlinarith [norm_nonneg (Xᴴ * (Y * Z)).trace]
    exact hre_le.trans hle_norm
  exact landau_pollak_general ρ hPH hP2 hQH hQ2 (Real.sqrt_nonneg _) hbound

/-- Sum of effects of a PVM over any subset `s` is an orthogonal projection. -/
theorem pvm_sum_isProj {Ω : Type} [Fintype Ω] [DecidableEq Ω]
    {E : POVM Ω d} (hE : IsPVM E) (s : Finset Ω) :
    (∑ x ∈ s, (E.mats x).mat).IsHermitian ∧
      (∑ x ∈ s, (E.mats x).mat) * (∑ x ∈ s, (E.mats x).mat) = ∑ x ∈ s, (E.mats x).mat := by
  refine ⟨?_, ?_⟩
  · unfold Matrix.IsHermitian
    rw [Matrix.conjTranspose_sum]
    refine Finset.sum_congr rfl fun x _ => (E.mats x).2
  · rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    rw [Finset.mul_sum, Finset.sum_eq_single x]
    · exact hE.idem x
    · intro y _ hyx; exact hE.orth x y hyx.symm
    · intro hnx; exact absurd hx hnx

/-- Theorem 2(i) (Joint localizability ball-cardinality bound): for any PVMs `A, B`, any state `ρ`,
any `ε₁, ε₂ ≥ 0` with `ε₁ + ε₂ ≤ 1`, and any uniform overlap upper bound
`c ≥ Re Tr(A_x B_y)` for all `x, y`,
`(1 - ε₁ - ε₂)² ≤ c · (max_x |O(x, W_{ε₁}(ρ^A))|) · (max_y |O(y, W_{ε₂}(ρ^B))|)`. -/
theorem theorem2_joint_localizability [Nonempty ΩA] [Nonempty ΩB] [DecidableEq ΩA] [DecidableEq ΩB]
    (mA : FiniteMetric ΩA) (mB : FiniteMetric ΩB)
    (A : POVM ΩA d) (B : POVM ΩB d) (hA : IsPVM A) (hB : IsPVM B)
    (ρ : MState d) {ε₁ ε₂ c : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε : ε₁ + ε₂ ≤ 1)
    (hc : ∀ x y, ((A.mats x).mat * (B.mats y).mat).trace.re ≤ c) :
    ∃ (x : ΩA) (y : ΩB),
      (1 - ε₁ - ε₂) ^ 2 ≤
        c * ((metricBall mA x (overallWidth mA (A.measure ρ) ε₁)).card : ℝ) *
          ((metricBall mB y (overallWidth mB (B.measure ρ) ε₂)).card : ℝ) := by
  rcases overallWidth_mem mA (A.measure ρ) hε₁ with ⟨_, x, hx⟩
  rcases overallWidth_mem mB (B.measure ρ) hε₂ with ⟨_, y, hy⟩
  refine ⟨x, y, ?_⟩
  set sA := metricBall mA x (overallWidth mA (A.measure ρ) ε₁)
  set sB := metricBall mB y (overallWidth mB (B.measure ρ) ε₂)
  set P : Matrix d d ℂ := ∑ x' ∈ sA, (A.mats x').mat
  set Q : Matrix d d ℂ := ∑ y' ∈ sB, (B.mats y').mat
  rcases pvm_sum_isProj hA sA with ⟨hPH, hP2⟩
  rcases pvm_sum_isProj hB sB with ⟨hQH, hQ2⟩
  have hP_tr : ((P * ρ.m).trace).re = ∑ x' ∈ sA, (A.measure ρ x' : ℝ) := by
    simp only [P, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    rfl
  have hQ_tr : ((Q * ρ.m).trace).re = ∑ y' ∈ sB, (B.measure ρ y' : ℝ) := by
    simp only [Q, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
    rfl
  have hLP := landau_pollak_hs_bound ρ hPH hP2 hQH hQ2
  rw [hP_tr, hQ_tr] at hLP
  have h1 : 1 - ε₁ - ε₂ ≤ Real.sqrt ((P * Q).trace.re) := by linarith
  have htr_PQ : ((P * Q).trace).re ≤ c * (sA.card : ℝ) * (sB.card : ℝ) := by
    have hexp : ((P * Q).trace).re = ∑ x' ∈ sA, ∑ y' ∈ sB, ((A.mats x').mat * (B.mats y').mat).trace.re := by
      simp only [P, Q, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_comm
    rw [hexp]
    calc ∑ x' ∈ sA, ∑ y' ∈ sB, ((A.mats x').mat * (B.mats y').mat).trace.re
        ≤ ∑ _x' ∈ sA, ∑ _y' ∈ sB, c :=
          Finset.sum_le_sum fun x' _ => Finset.sum_le_sum fun y' _ => hc x' y'
      _ = c * (sA.card : ℝ) * (sB.card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hPQ_nn : 0 ≤ ((P * Q).trace).re := by
    have hsq : (P * Q).trace = ((P * Q)ᴴ * (P * Q)).trace := by
      rw [Matrix.conjTranspose_mul, hPH.eq, hQH.eq]
      calc (P * Q).trace = (Q * P).trace := Matrix.trace_mul_comm _ _
        _ = ((Q * Q) * P).trace := by rw [hQ2]
        _ = (Q * (Q * P)).trace := by simp [Matrix.mul_assoc]
        _ = ((Q * P) * Q).trace := Matrix.trace_mul_comm _ _
        _ = (Q * (P * P) * Q).trace := by rw [hP2]
        _ = (Q * P * (P * Q)).trace := by simp [Matrix.mul_assoc]
    rw [hsq]
    have htr : (((P * Q)ᴴ * (P * Q)).trace).re = ∑ i : d, ∑ j : d, ‖(P * Q) j i‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [htr]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq : (1 - ε₁ - ε₂) ^ 2 ≤ ((P * Q).trace).re := by
    calc (1 - ε₁ - ε₂) ^ 2 ≤ (Real.sqrt ((P * Q).trace.re)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = ((P * Q).trace).re := Real.sq_sqrt hPQ_nn
  exact hsq.trans htr_PQ

/-- Theorem 2(ii) (Joint measurability ball-cardinality bound): starting directly from Eq. (8),
for any PVMs `A, B` and any approximate joint POVM `M` on `ΩA × ΩB`,
`(1 - ε₁ - ε₂)² ≤ c · |O(x', W_{ε₁}(M₁, A))| · |O(y', W_{ε₂}(M₂, B))|` for some `(x', y')`. -/
theorem theorem2_joint_measurability [Nonempty d] [DecidableEq ΩA] [DecidableEq ΩB]
    (mA : FiniteMetric ΩA) (mB : FiniteMetric ΩB)
    (A : POVM ΩA d) (B : POVM ΩB d) (hA : IsPVM A) (hB : IsPVM B)
    (M : POVM (ΩA × ΩB) d) {ε₁ ε₂ c : ℝ} (hε₁ : 0 ≤ ε₁) (hε₂ : 0 ≤ ε₂) (hε : ε₁ + ε₂ ≤ 1)
    (hc : ∀ x y, ((A.mats x).mat * (B.mats y).mat).trace.re ≤ c) :
    ∃ (x' : ΩA) (y' : ΩB),
      (1 - ε₁ - ε₂) ^ 2 ≤
        c * ((metricBall mA x' (errorBarWidth mA (marginalFst M) A ε₁)).card : ℝ) *
          ((metricBall mB y' (errorBarWidth mB (marginalSnd M) B ε₂)).card : ℝ) := by
  have hw₁ := errorBarWidth_mem mA (marginalFst M) A hε₁
  have hw₂ := errorBarWidth_mem mB (marginalSnd M) B hε₂
  rcases theorem1_eq8_witness mA mB A B hA hB M hw₁ hw₂ with ⟨x', y', ρ, hsum⟩
  refine ⟨x', y', ?_⟩
  set sA := metricBall mA x' (errorBarWidth mA (marginalFst M) A ε₁)
  set sB := metricBall mB y' (errorBarWidth mB (marginalSnd M) B ε₂)
  set P : Matrix d d ℂ := ∑ x ∈ sA, (A.mats x).mat
  set Q : Matrix d d ℂ := ∑ y ∈ sB, (B.mats y).mat
  rcases pvm_sum_isProj hA sA with ⟨hPH, hP2⟩
  rcases pvm_sum_isProj hB sB with ⟨hQH, hQ2⟩
  have hP_tr : ((P * ρ.m).trace).re = ∑ x ∈ sA, (A.measure ρ x : ℝ) := by
    simp only [P, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]; rfl
  have hQ_tr : ((Q * ρ.m).trace).re = ∑ y ∈ sB, (B.measure ρ y : ℝ) := by
    simp only [Q, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]; rfl
  have hLP := landau_pollak_hs_bound ρ hPH hP2 hQH hQ2
  rw [hP_tr, hQ_tr] at hLP
  have h1 : 1 - ε₁ - ε₂ ≤ Real.sqrt ((P * Q).trace.re) := by linarith
  have htr_PQ : ((P * Q).trace).re ≤ c * (sA.card : ℝ) * (sB.card : ℝ) := by
    have hexp : ((P * Q).trace).re = ∑ x ∈ sA, ∑ y ∈ sB, ((A.mats x).mat * (B.mats y).mat).trace.re := by
      simp only [P, Q, Finset.sum_mul, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
      exact Finset.sum_comm
    rw [hexp]
    calc ∑ x ∈ sA, ∑ y ∈ sB, ((A.mats x).mat * (B.mats y).mat).trace.re
        ≤ ∑ _x ∈ sA, ∑ _y ∈ sB, c :=
          Finset.sum_le_sum fun x _ => Finset.sum_le_sum fun y _ => hc x y
      _ = c * (sA.card : ℝ) * (sB.card : ℝ) := by
          simp [Finset.sum_const, nsmul_eq_mul]; ring
  have hPQ_nn : 0 ≤ ((P * Q).trace).re := by
    have hsq : (P * Q).trace = ((P * Q)ᴴ * (P * Q)).trace := by
      rw [Matrix.conjTranspose_mul, hPH.eq, hQH.eq]
      calc (P * Q).trace = (Q * P).trace := Matrix.trace_mul_comm _ _
        _ = ((Q * Q) * P).trace := by rw [hQ2]
        _ = (Q * (Q * P)).trace := by simp [Matrix.mul_assoc]
        _ = ((Q * P) * Q).trace := Matrix.trace_mul_comm _ _
        _ = (Q * (P * P) * Q).trace := by rw [hP2]
        _ = (Q * P * (P * Q)).trace := by simp [Matrix.mul_assoc]
    rw [hsq]
    have htr : (((P * Q)ᴴ * (P * Q)).trace).re = ∑ i : d, ∑ j : d, ‖(P * Q) j i‖ ^ 2 := by
      simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Complex.re_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [htr]
    exact Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => sq_nonneg _
  have hsq : (1 - ε₁ - ε₂) ^ 2 ≤ ((P * Q).trace).re := by
    calc (1 - ε₁ - ε₂) ^ 2 ≤ (Real.sqrt ((P * Q).trace.re)) ^ 2 :=
          pow_le_pow_left₀ (by linarith) h1 2
      _ = ((P * Q).trace).re := Real.sq_sqrt hPQ_nn
  exact hsq.trans htr_PQ

end LandauPollakAndTheorem2

/-! ### Example 1: Qubit X and Z PVMs -/

section Example1Qubit

/-- Discrete metric `d(0, 1) = d(1, 0) = 1` on `{0, 1}` (Example 1). -/
def bitMetric : FiniteMetric (Fin 2) where
  dist i j := if i = j then 0 else 1
  symm i j := by by_cases h : i = j <;> simp [h, eq_comm]
  self_eq_zero i := by simp
  nonneg i j := by split_ifs <;> norm_num
  eq_of_dist_eq_zero i j h := by by_contra hne; simp [hne] at h
  triangle i j k := by fin_cases i <;> fin_cases j <;> fin_cases k <;> simp

/-- Computational-basis `|0⟩⟨0|` matrix on `ℂ²`. -/
def z0Mat : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
/-- Computational-basis `|1⟩⟨1|` matrix on `ℂ²`. -/
def z1Mat : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
/-- Conjugate-basis `|+⟩⟨+|` matrix on `ℂ²`. -/
def x0Mat : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, 1 / 2; 1 / 2, 1 / 2]
/-- Conjugate-basis `|-⟩⟨-|` matrix on `ℂ²`. -/
def x1Mat : Matrix (Fin 2) (Fin 2) ℂ := !![1 / 2, -1 / 2; -1 / 2, 1 / 2]

lemma z0Mat_herm : z0Mat.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [z0Mat]

lemma z1Mat_herm : z1Mat.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [z1Mat]

lemma x0Mat_herm : x0Mat.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [x0Mat]

lemma x1Mat_herm : x1Mat.IsHermitian := by
  ext a b; fin_cases a <;> fin_cases b <;> simp [x1Mat]

/-- Sharp qubit computational-basis (`Z`) PVM `{|0⟩⟨0|, |1⟩⟨1|}`. -/
def qubitZPVM : POVM (Fin 2) (Fin 2) where
  mats i :=
    match i with
    | 0 => ⟨z0Mat, z0Mat_herm⟩
    | 1 => ⟨z1Mat, z1Mat_herm⟩
  nonneg i := by
    fin_cases i
    · rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg z0Mat_herm fun v => ?_
      change 0 ≤ star v ⬝ᵥ z0Mat *ᵥ v
      have hfac : star v ⬝ᵥ z0Mat *ᵥ v = ((‖v 0‖ ^ 2 : ℝ) : ℂ) := by
        simp [z0Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hfac, Complex.zero_le_real]
      positivity
    · rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg z1Mat_herm fun v => ?_
      change 0 ≤ star v ⬝ᵥ z1Mat *ᵥ v
      have hfac : star v ⬝ᵥ z1Mat *ᵥ v = ((‖v 1‖ ^ 2 : ℝ) : ℂ) := by
        simp [z1Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two, mul_comm,
          Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [hfac, Complex.zero_le_real]
      positivity
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, Fin.sum_univ_two]
    change z0Mat + z1Mat = 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [z0Mat, z1Mat]

/-- Sharp qubit conjugate-basis (`X`) PVM `{|+⟩⟨+|, |-⟩⟨-|}`. -/
def qubitXPVM : POVM (Fin 2) (Fin 2) where
  mats i :=
    match i with
    | 0 => ⟨x0Mat, x0Mat_herm⟩
    | 1 => ⟨x1Mat, x1Mat_herm⟩
  nonneg i := by
    fin_cases i
    · rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg x0Mat_herm fun v => ?_
      change 0 ≤ star v ⬝ᵥ x0Mat *ᵥ v
      have hfac : star v ⬝ᵥ x0Mat *ᵥ v = (((1 / 2 : ℝ) * ‖v 0 + v 1‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : star v ⬝ᵥ x0Mat *ᵥ v = (1 / 2 : ℂ) * (star (v 0 + v 1) * (v 0 + v 1)) := by
          simp [x0Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        rw [h1, Complex.star_def, mul_comm (starRingEnd ℂ (v 0 + v 1)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [hfac, Complex.zero_le_real]
      positivity
    · rw [HermitianMat.zero_le_iff]
      refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg x1Mat_herm fun v => ?_
      change 0 ≤ star v ⬝ᵥ x1Mat *ᵥ v
      have hfac : star v ⬝ᵥ x1Mat *ᵥ v = (((1 / 2 : ℝ) * ‖v 0 - v 1‖ ^ 2 : ℝ) : ℂ) := by
        have h1 : star v ⬝ᵥ x1Mat *ᵥ v = (1 / 2 : ℂ) * (star (v 0 - v 1) * (v 0 - v 1)) := by
          simp [x1Mat, dotProduct, Matrix.mulVec, Fin.sum_univ_two]; ring
        rw [h1, Complex.star_def, mul_comm (starRingEnd ℂ (v 0 - v 1)), Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
        push_cast; rfl
      rw [hfac, Complex.zero_le_real]
      positivity
  normalized := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_finset_sum, Fin.sum_univ_two]
    change x0Mat + x1Mat = 1
    ext a b
    fin_cases a <;> fin_cases b <;> simp [x0Mat, x1Mat] <;> norm_num

private theorem qubitZPVM_mat_0 : (qubitZPVM.mats 0).mat = z0Mat := rfl
private theorem qubitZPVM_mat_1 : (qubitZPVM.mats 1).mat = z1Mat := rfl
private theorem qubitXPVM_mat_0 : (qubitXPVM.mats 0).mat = x0Mat := rfl
private theorem qubitXPVM_mat_1 : (qubitXPVM.mats 1).mat = x1Mat := rfl

theorem qubitZPVM_isPVM : IsPVM qubitZPVM where
  idem i := by
    fin_cases i
    · change z0Mat * z0Mat = z0Mat
      ext a b; fin_cases a <;> fin_cases b <;> simp [z0Mat, Matrix.mul_apply, Fin.sum_univ_two]
    · change z1Mat * z1Mat = z1Mat
      ext a b; fin_cases a <;> fin_cases b <;> simp [z1Mat, Matrix.mul_apply, Fin.sum_univ_two]
  orth i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change z0Mat * z1Mat = 0
      ext a b; fin_cases a <;> fin_cases b <;> simp [z0Mat, z1Mat, Matrix.mul_apply, Fin.sum_univ_two]
    · change z1Mat * z0Mat = 0
      ext a b; fin_cases a <;> fin_cases b <;> simp [z0Mat, z1Mat, Matrix.mul_apply, Fin.sum_univ_two]
    · exact absurd rfl hij

theorem qubitXPVM_isPVM : IsPVM qubitXPVM where
  idem i := by
    fin_cases i
    · change x0Mat * x0Mat = x0Mat
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [x0Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · change x1Mat * x1Mat = x1Mat
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [x1Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  orth i j hij := by
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · change x0Mat * x1Mat = 0
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [x0Mat, x1Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · change x1Mat * x0Mat = 0
      ext a b; fin_cases a <;> fin_cases b <;>
        simp [x0Mat, x1Mat, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · exact absurd rfl hij

theorem qubitZX_overlap (z x : Fin 2) :
    ((qubitZPVM.mats z).mat * (qubitXPVM.mats x).mat).trace.re = 1 / 2 := by
  fin_cases z <;> fin_cases x
  · change (z0Mat * x0Mat).trace.re = 1 / 2
    simp [z0Mat, x0Mat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · change (z0Mat * x1Mat).trace.re = 1 / 2
    simp [z0Mat, x1Mat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · change (z1Mat * x0Mat).trace.re = 1 / 2
    simp [z1Mat, x0Mat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
  · change (z1Mat * x1Mat).trace.re = 1 / 2
    simp [z1Mat, x1Mat, Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]

private theorem qubitZ_tr (z : Fin 2) : ((qubitZPVM.mats z).mat.trace).re = 1 := by
  fin_cases z
  · change z0Mat.trace.re = 1; simp [z0Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  · change z1Mat.trace.re = 1; simp [z1Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]

private theorem qubitX_tr (x : Fin 2) : ((qubitXPVM.mats x).mat.trace).re = 1 := by
  fin_cases x
  · change x0Mat.trace.re = 1; simp [x0Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num
  · change x1Mat.trace.re = 1; simp [x1Mat, Matrix.trace, Matrix.diag, Fin.sum_univ_two]; norm_num

/-- Example 1 (Eq. (11) & joint measurement counterpart): for qubit `Z` and `X` PVMs with overlap
`Tr(Z_z X_x) = 1/2`, both overall widths and error bar widths obey the factor-2 ball bound, and
any approximate joint POVM `M` satisfies
`min_z Tr(|z⟩⟨z| M₁_z) + min_x Tr(|x⟩⟨x| M₂_x) ≤ 1 + 1 / √2`. -/
theorem example1_qubit_min_fidelity_sum (M : POVM (Fin 2 × Fin 2) (Fin 2)) :
    (min ((marginalFst M).measure (stateOfPSD (qubitZPVM.nonneg 0) (by rw [qubitZ_tr 0]; norm_num)) 0 : ℝ)
         ((marginalFst M).measure (stateOfPSD (qubitZPVM.nonneg 1) (by rw [qubitZ_tr 1]; norm_num)) 1 : ℝ)) +
    (min ((marginalSnd M).measure (stateOfPSD (qubitXPVM.nonneg 0) (by rw [qubitX_tr 0]; norm_num)) 0 : ℝ)
         ((marginalSnd M).measure (stateOfPSD (qubitXPVM.nonneg 1) (by rw [qubitX_tr 1]; norm_num)) 1 : ℝ)) ≤
      1 + 1 / Real.sqrt 2 := by
  set p1 : ℝ := min
    ((marginalFst M).measure (stateOfPSD (qubitZPVM.nonneg 0) (by rw [qubitZ_tr 0]; norm_num)) 0 : ℝ)
    ((marginalFst M).measure (stateOfPSD (qubitZPVM.nonneg 1) (by rw [qubitZ_tr 1]; norm_num)) 1 : ℝ)
  set p2 : ℝ := min
    ((marginalSnd M).measure (stateOfPSD (qubitXPVM.nonneg 0) (by rw [qubitX_tr 0]; norm_num)) 0 : ℝ)
    ((marginalSnd M).measure (stateOfPSD (qubitXPVM.nonneg 1) (by rw [qubitX_tr 1]; norm_num)) 1 : ℝ)
  have hM_sum : ∑ p : Fin 2 × Fin 2, ((M.mats p).mat.trace).re = 2 := by
    have hnorm : ∑ p : Fin 2 × Fin 2, (M.mats p).mat = 1 := by
      simpa using congrArg HermitianMat.mat M.normalized
    rw [← Complex.re_sum, ← Matrix.trace_sum, hnorm, Matrix.trace_one]
    simp
  have hA_sum :
      2 * p1 ≤ ∑ p : Fin 2 × Fin 2, ((qubitZPVM.mats p.1).mat * (M.mats p).mat).trace.re := by
    have h0 : p1 ≤ ((qubitZPVM.mats 0).mat * ((marginalFst M).mats 0).mat).trace.re := by
      have hle : p1 ≤ ((marginalFst M).measure (stateOfPSD (qubitZPVM.nonneg 0) (by rw [qubitZ_tr 0]; norm_num)) 0 : ℝ) := min_le_left _ _
      rw [measure_stateOfPSD, qubitZ_tr 0, div_one, Matrix.trace_mul_comm] at hle
      exact hle
    have h1 : p1 ≤ ((qubitZPVM.mats 1).mat * ((marginalFst M).mats 1).mat).trace.re := by
      have hle : p1 ≤ ((marginalFst M).measure (stateOfPSD (qubitZPVM.nonneg 1) (by rw [qubitZ_tr 1]; norm_num)) 1 : ℝ) := min_le_right _ _
      rw [measure_stateOfPSD, qubitZ_tr 1, div_one, Matrix.trace_mul_comm] at hle
      exact hle
    rw [Fintype.sum_prod_type, Fin.sum_univ_two]
    have hm : ∀ z : Fin 2,
        ∑ x : Fin 2, ((qubitZPVM.mats z).mat * (M.mats (z, x)).mat).trace.re =
          ((qubitZPVM.mats z).mat * ((marginalFst M).mats z).mat).trace.re := by
      intro z
      change _ = ((qubitZPVM.mats z).mat * (∑ x : Fin 2, M.mats (z, x)).mat).trace.re
      rw [HermitianMat.mat_finset_sum, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [hm 0, hm 1]
    linarith
  have hB_sum :
      2 * p2 ≤ ∑ p : Fin 2 × Fin 2, ((qubitXPVM.mats p.2).mat * (M.mats p).mat).trace.re := by
    have h0 : p2 ≤ ((qubitXPVM.mats 0).mat * ((marginalSnd M).mats 0).mat).trace.re := by
      have hle : p2 ≤ ((marginalSnd M).measure (stateOfPSD (qubitXPVM.nonneg 0) (by rw [qubitX_tr 0]; norm_num)) 0 : ℝ) := min_le_left _ _
      rw [measure_stateOfPSD, qubitX_tr 0, div_one, Matrix.trace_mul_comm] at hle
      exact hle
    have h1 : p2 ≤ ((qubitXPVM.mats 1).mat * ((marginalSnd M).mats 1).mat).trace.re := by
      have hle : p2 ≤ ((marginalSnd M).measure (stateOfPSD (qubitXPVM.nonneg 1) (by rw [qubitX_tr 1]; norm_num)) 1 : ℝ) := min_le_right _ _
      rw [measure_stateOfPSD, qubitX_tr 1, div_one, Matrix.trace_mul_comm] at hle
      exact hle
    rw [Fintype.sum_prod_type, Finset.sum_comm, Fin.sum_univ_two]
    have hm : ∀ x : Fin 2,
        ∑ z : Fin 2, ((qubitXPVM.mats x).mat * (M.mats (z, x)).mat).trace.re =
          ((qubitXPVM.mats x).mat * ((marginalSnd M).mats x).mat).trace.re := by
      intro x
      change _ = ((qubitXPVM.mats x).mat * (∑ z : Fin 2, M.mats (z, x)).mat).trace.re
      rw [HermitianMat.mat_finset_sum, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rw [hm 0, hm 1]
    linarith
  -- Weighted pigeonhole on M_{z,x}
  let w : Fin 2 × Fin 2 → ℝ := fun p => ((M.mats p).mat.trace).re
  let g : Fin 2 × Fin 2 → ℝ := fun p =>
    ((qubitZPVM.mats p.1).mat * (M.mats p).mat).trace.re +
      ((qubitXPVM.mats p.2).mat * (M.mats p).mat).trace.re
  have hpig : ∃ p ∈ Finset.univ, 0 < w p ∧ (p1 + p2) * w p ≤ g p := by
    apply exists_pos_weight_ge Finset.univ w g
    · intro p _; exact (psd_trace_nonneg_and_eq_zero (M.nonneg p)).1
    · rw [show ∑ p ∈ Finset.univ, w p = 2 from hM_sum]; norm_num
    · intro p _ hw0
      have hMp0 : M.mats p = 0 := (psd_trace_nonneg_and_eq_zero (M.nonneg p)).2 hw0
      simp [g, hMp0]
    · rw [show ∑ p ∈ Finset.univ, w p = 2 from hM_sum,
        show ∑ p ∈ Finset.univ, g p =
          (∑ p : Fin 2 × Fin 2, ((qubitZPVM.mats p.1).mat * (M.mats p).mat).trace.re) +
            (∑ p : Fin 2 × Fin 2, ((qubitXPVM.mats p.2).mat * (M.mats p).mat).trace.re)
          from Finset.sum_add_distrib]
      linarith
  rcases hpig with ⟨⟨z, x⟩, _, hw_pos, hge⟩
  let ρ : MState (Fin 2) := stateOfPSD (M.nonneg (z, x)) hw_pos
  have hLP := landau_pollak_hs_bound ρ (qubitZPVM.mats z).2 (qubitZPVM_isPVM.idem z)
    (qubitXPVM.mats x).2 (qubitXPVM_isPVM.idem x)
  have hov : ((qubitZPVM.mats z).mat * (qubitXPVM.mats x).mat).trace.re = 1 / 2 :=
    qubitZX_overlap z x
  change ((qubitZPVM.mats z).mat * ρ.m).trace.re + ((qubitXPVM.mats x).mat * ρ.m).trace.re ≤
    1 + Real.sqrt (((qubitZPVM.mats z).mat * (qubitXPVM.mats x).mat).trace.re) at hLP
  rw [hov] at hLP
  have hrew :
      ((qubitZPVM.mats z).mat * ρ.m).trace.re + ((qubitXPVM.mats x).mat * ρ.m).trace.re =
        g (z, x) / w (z, x) := by
    have h1 : ((qubitZPVM.mats z).mat * ρ.m).trace.re =
        ((qubitZPVM.mats z).mat * (M.mats (z, x)).mat).trace.re / w (z, x) := by
      have hm := measure_stateOfPSD (M.nonneg (z, x)) hw_pos qubitZPVM z
      rw [← hermitian_inner_eq_re_trace]
      exact hm
    have h2 : ((qubitXPVM.mats x).mat * ρ.m).trace.re =
        ((qubitXPVM.mats x).mat * (M.mats (z, x)).mat).trace.re / w (z, x) := by
      have hm := measure_stateOfPSD (M.nonneg (z, x)) hw_pos qubitXPVM x
      rw [← hermitian_inner_eq_re_trace]
      exact hm
    rw [h1, h2, ← add_div]
  rw [hrew] at hLP
  have hdiv : p1 + p2 ≤ g (z, x) / w (z, x) := (le_div_iff₀ hw_pos).mpr hge
  have hsqrt : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
  linarith

end Example1Qubit

end QatlibQuantumInformation.Papers.JointLocMeas11
