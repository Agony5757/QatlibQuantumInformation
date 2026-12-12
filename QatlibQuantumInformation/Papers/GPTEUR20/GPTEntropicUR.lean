module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QatlibQuantumInformation.Concepts.ShannonEntropy.ConditionalEntropy

@[expose] public section

/-!
# Entropic Uncertainty Relations in a Class of Generalized Probabilistic Theories (Takakura–Miyadera 2020)

This module formalizes the mathematical framework and main theorems of
R. Takakura and T. Miyadera,
*Entropic Uncertainty Relations in a Class of Generalized Probabilistic Theories*,
arXiv:2006.05671v1 (2020):

- **Section 3.1 (Entropic PURs from Landau–Pollak bounds, Eqs. (3.1.2)–(3.1.6))**:
  for any finite probability distribution `p`, `exp (-H(p)) ≤ max_x p(x)`; hence any
  Landau–Pollak bound `max_x a_x(ω) + max_y b_y(ω) ≤ γ` yields the entropic preparation
  uncertainty relation `H(A(ω)) + H(B(ω)) ≥ -2 log (γ / 2)` (Eq. (3.1.4)), together with its
  quantum Deutsch specialization `H(A) + H(B) ≥ 2 log (2 / (1 + c))` (Eqs. (3.1.5)–(3.1.6)).
- **Section 3.2 (Entropic MURs in Self-Dual and Weakly Self-Dual GPTs, Theorem 3.2.1 & Eq. (3.2.13))**:
  using `Concepts.ShannonEntropy.condEntropyNat` and Markov data processing
  `condEntropyNat_ge_of_markov`, we prove that any state-space entropic PUR
  `H(A(ω)) + H(B(ω)) ≥ Γ` implies the Buscemi-type entropic measurement uncertainty relation
  `N(M_A; A) + N(M_B; B) ≥ Γ` for every approximate joint measurement `M` of `(A, B)`, in both
  self-dual GPTs (`T = id`, Theorem 3.2.1) and weakly self-dual GPTs equipped with an orthogonal
  unit-preserving cone isomorphism `T` (covering even-sided regular polygon theories, Theorem 3.3.1).
- **Sections 2.3 & 3.3 (Regular Polygon Theories `Ω_n` and Disc `Ω_∞`, Tables 1–3, Eqs. (3.3.14)–(3.3.21))**:
  explicit Euclidean realizations in `ℝ³`, self-duality (`n` odd and `n = ∞`) and weak
  self-duality via `π/n` rotation (`n` even), exact eigenstate identities (Eq. (3.2.7)),
  all four outcome-pair formulas in Tables 1, 2, and 3, convex-hull lifting from vertices
  (Eqs. (3.3.14)–(3.3.18)), and exact tight orthogonal-measurement constants `γ_{A_i, B_j}` for
  `n ≡ 4 (mod 8)` (Eq. (3.3.19)), `n ≡ 0 (mod 8)` (Eq. (3.3.20)), and `n = ∞` (Eq. (3.3.21)).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.GPTEUR20

open scoped BigOperators InnerProductSpace
open QatlibQuantumInformation.Concepts.ShannonEntropy

section EntropicPUR

/-- **Min-entropy vs. Shannon entropy bound** (Sec. 3.1, unnumbered display before Eq. (3.1.4)):
for any finite probability distribution `p` with `p x ≤ M` for all `x` and `0 < M`,
`exp (-H(p)) ≤ M`. -/
theorem exp_neg_shannonEntropyNat_le_of_forall_le {X : Type*} [Fintype X]
    {p : X → ℝ} {M : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hM : 0 < M) (hle : ∀ x, p x ≤ M) :
    Real.exp (-shannonEntropyNat p) ≤ M := by
  have hlog_bound : -Real.log M ≤ shannonEntropyNat p := by
    unfold shannonEntropyNat
    have hsum_term : ∑ x : X, p x * (-Real.log M) ≤ ∑ x : X, Real.negMulLog (p x) := by
      apply Finset.sum_le_sum
      intro x _
      by_cases hx : p x = 0
      · simp [hx]
      · have hx_pos : 0 < p x := lt_of_le_of_ne (hp0 x) (Ne.symm hx)
        have hlog : Real.log (p x) ≤ Real.log M := Real.log_le_log hx_pos (hle x)
        rw [Real.negMulLog]
        nlinarith
    have hlhs : ∑ x : X, p x * (-Real.log M) = -Real.log M := by
      rw [← Finset.sum_mul, hp1, one_mul]
    linarith
  calc
    Real.exp (-shannonEntropyNat p) ≤ Real.exp (Real.log M) :=
      Real.exp_le_exp.mpr (by linarith)
    _ = M := Real.exp_log hM

/-- **Landau–Pollak to Entropic PUR (Eq. (3.1.4)) in nats**:
if two finite-outcome probability distributions `p, q` satisfy `p x ≤ M_p`, `q y ≤ M_q`, and
`M_p + M_q ≤ γ` with `0 < γ`, then `H(p) + H(q) ≥ -2 log (γ / 2)`. -/
theorem landau_pollak_entropic_pur_nat {X Y : Type*} [Fintype X] [Fintype Y]
    {p : X → ℝ} {q : Y → ℝ} {Mp Mq γ : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hMp : 0 < Mp) (hpM : ∀ x, p x ≤ Mp)
    (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) (hMq : 0 < Mq) (hqM : ∀ y, q y ≤ Mq)
    (hγ : Mp + Mq ≤ γ) :
    -2 * Real.log (γ / 2) ≤ shannonEntropyNat p + shannonEntropyNat q := by
  have hγ_pos : 0 < γ := by linarith
  have h1 : Real.exp (-shannonEntropyNat p) ≤ Mp :=
    exp_neg_shannonEntropyNat_le_of_forall_le hp0 hp1 hMp hpM
  have h2 : Real.exp (-shannonEntropyNat q) ≤ Mq :=
    exp_neg_shannonEntropyNat_le_of_forall_le hq0 hq1 hMq hqM
  have hamgm : 2 * Real.exp (-(shannonEntropyNat p + shannonEntropyNat q) / 2) ≤
      Real.exp (-shannonEntropyNat p) + Real.exp (-shannonEntropyNat q) := by
    set a := Real.exp (-shannonEntropyNat p / 2)
    set b := Real.exp (-shannonEntropyNat q / 2)
    have ha2 : a ^ 2 = Real.exp (-shannonEntropyNat p) := by
      simp only [a, sq, ← Real.exp_add]; congr 1; ring
    have hb2 : b ^ 2 = Real.exp (-shannonEntropyNat q) := by
      simp only [b, sq, ← Real.exp_add]; congr 1; ring
    have hab : a * b = Real.exp (-(shannonEntropyNat p + shannonEntropyNat q) / 2) := by
      simp only [a, b, ← Real.exp_add]; congr 1; ring
    nlinarith [sq_nonneg (a - b)]
  have hexp_le : Real.exp (-(shannonEntropyNat p + shannonEntropyNat q) / 2) ≤ γ / 2 := by
    linarith
  have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
  rw [Real.log_exp] at hlog
  linarith

/-- **Landau–Pollak to Entropic PUR (Eq. (3.1.4)) in bits**. -/
theorem landau_pollak_entropic_pur_bit {X Y : Type*} [Fintype X] [Fintype Y]
    {p : X → ℝ} {q : Y → ℝ} {Mp Mq γ : ℝ}
    (hp0 : ∀ x, 0 ≤ p x) (hp1 : ∑ x, p x = 1) (hMp : 0 < Mp) (hpM : ∀ x, p x ≤ Mp)
    (hq0 : ∀ y, 0 ≤ q y) (hq1 : ∑ y, q y = 1) (hMq : 0 < Mq) (hqM : ∀ y, q y ≤ Mq)
    (hγ : Mp + Mq ≤ γ) :
    -2 * Real.logb 2 (γ / 2) ≤ shannonEntropyBit p + shannonEntropyBit q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hnat := landau_pollak_entropic_pur_nat hp0 hp1 hMp hpM hq0 hq1 hMq hqM hγ
  unfold shannonEntropyBit Real.logb
  have hdiv := div_le_div_of_nonneg_right hnat hlog2.le
  have hlhs : -2 * Real.log (γ / 2) / Real.log 2 = -2 * (Real.log (γ / 2) / Real.log 2) := by ring
  have hrhs : (shannonEntropyNat p + shannonEntropyNat q) / Real.log 2 =
      shannonEntropyNat p / Real.log 2 + shannonEntropyNat q / Real.log 2 := add_div _ _ _
  linarith

/-- **Quantum Landau–Pollak and Deutsch Entropic PUR (Eqs. (3.1.5)–(3.1.6))**:
for any two unit vectors `a, b` and unit state `ψ` in a complex inner product space,
`|⟨a, ψ⟩|² + |⟨b, ψ⟩|² ≤ 1 + |⟨a, b⟩|`.
Consequently, for any two finite orthonormal bases `{a_x}`, `{b_y}` with overlap
`c = max_{x,y} |⟨a_x, b_y⟩|`, every unit state `ψ` satisfies
`H({|⟨a_x, ψ⟩|²}) + H({|⟨b_y, ψ⟩|²}) ≥ 2 log (2 / (1 + c))`. -/
theorem quantum_landau_pollak_pair {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {a b ψ : H} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hψ : ‖ψ‖ = 1) :
    ‖inner ℂ a ψ‖ ^ 2 + ‖inner ℂ b ψ‖ ^ 2 ≤ 1 + ‖inner ℂ a b‖ := by
  let α : ℂ := inner ℂ a ψ
  let β : ℂ := inner ℂ b ψ
  let w : H := α • a + β • b
  have hinner : inner ℂ w ψ = ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) := by
    simp only [w, inner_add_left, inner_smul_left, α, β]
    have h1 : (starRingEnd ℂ) (inner ℂ a ψ) * inner ℂ a ψ = ((‖inner ℂ a ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h2 : (starRingEnd ℂ) (inner ℂ b ψ) * inner ℂ b ψ = ((‖inner ℂ b ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h1, h2, Complex.ofReal_add]
  have hcs : (‖α‖ ^ 2 + ‖β‖ ^ 2) ^ 2 ≤ ‖w‖ ^ 2 := by
    have h1 : ‖inner ℂ w ψ‖ ≤ ‖w‖ * ‖ψ‖ := norm_inner_le_norm w ψ
    rw [hinner, hψ, mul_one, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (by positivity : 0 ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2)] at h1
    nlinarith [norm_nonneg w, sq_nonneg ‖α‖, sq_nonneg ‖β‖]
  have hw_sq : ‖w‖ ^ 2 ≤ (‖α‖ ^ 2 + ‖β‖ ^ 2) * (1 + ‖inner ℂ a b‖) := by
    have hexpand : ((‖w‖ ^ 2 : ℝ) : ℂ) = inner ℂ w w := by
      rw [Complex.ofReal_pow]
      exact (inner_self_eq_norm_sq_to_K w).symm
    have hre := congrArg Complex.re hexpand
    simp only [Complex.ofReal_re] at hre
    have hww : inner ℂ w w =
        ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) +
          (starRingEnd ℂ) α * β * inner ℂ a b +
          (starRingEnd ℂ) β * α * inner ℂ b a := by
      have h1 : (starRingEnd ℂ) α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : (starRingEnd ℂ) β * β = ((‖β‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      calc
        inner ℂ w w = inner ℂ (α • a + β • b) (α • a + β • b) := rfl
        _ = (starRingEnd ℂ) α * α * inner ℂ a a + (starRingEnd ℂ) α * β * inner ℂ a b +
            (starRingEnd ℂ) β * α * inner ℂ b a + (starRingEnd ℂ) β * β * inner ℂ b b := by
          simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right]
          ring
        _ = ((‖α‖ ^ 2 + ‖β‖ ^ 2 : ℝ) : ℂ) +
            (starRingEnd ℂ) α * β * inner ℂ a b +
            (starRingEnd ℂ) β * α * inner ℂ b a := by
          rw [inner_self_eq_norm_sq_to_K a, inner_self_eq_norm_sq_to_K b, ha, hb,
            h1, h2, Complex.ofReal_add]
          simp only [map_one, one_pow, mul_one]
          ring
    rw [hww] at hre
    have hcross1 : ((starRingEnd ℂ) α * β * inner ℂ a b).re ≤ ‖α‖ * ‖β‖ * ‖inner ℂ a b‖ := by
      calc
        ((starRingEnd ℂ) α * β * inner ℂ a b).re ≤ ‖(starRingEnd ℂ) α * β * inner ℂ a b‖ :=
          Complex.re_le_norm _
        _ = ‖α‖ * ‖β‖ * ‖inner ℂ a b‖ := by simp only [norm_mul, Complex.norm_conj]
    have hcross2 : ((starRingEnd ℂ) β * α * inner ℂ b a).re ≤ ‖α‖ * ‖β‖ * ‖inner ℂ a b‖ := by
      calc
        ((starRingEnd ℂ) β * α * inner ℂ b a).re ≤ ‖(starRingEnd ℂ) β * α * inner ℂ b a‖ :=
          Complex.re_le_norm _
        _ = ‖β‖ * ‖α‖ * ‖inner ℂ b a‖ := by simp only [norm_mul, Complex.norm_conj]
        _ = ‖α‖ * ‖β‖ * ‖inner ℂ a b‖ := by rw [norm_inner_symm b a]; ring
    have h2ab : 2 * (‖α‖ * ‖β‖) ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 := by nlinarith [sq_nonneg (‖α‖ - ‖β‖)]
    have hre_bound : ‖w‖ ^ 2 ≤ ‖α‖ ^ 2 + ‖β‖ ^ 2 + 2 * (‖α‖ * ‖β‖) * ‖inner ℂ a b‖ := by
      simp only [Complex.add_re, Complex.ofReal_re] at hre
      linarith
    nlinarith [norm_nonneg (inner ℂ a b)]
  by_cases hz : ‖α‖ ^ 2 + ‖β‖ ^ 2 = 0
  · linarith [norm_nonneg (inner ℂ a b)]
  · have hpos : 0 < ‖α‖ ^ 2 + ‖β‖ ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hz)
    nlinarith

/-- **Deutsch's Entropic PUR (Eq. (3.1.6))** derived directly from Eqs. (3.1.4)–(3.1.5). -/
theorem quantum_deutsch_entropic_pur {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {X Y : Type*} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {a : X → H} {b : Y → H} {ψ : H} {c : ℝ}
    (ha_norm : ∀ x, ‖a x‖ = 1) (hb_norm : ∀ y, ‖b y‖ = 1) (hψ : ‖ψ‖ = 1)
    (ha_sum : ∑ x, ‖inner ℂ (a x) ψ‖ ^ 2 = 1)
    (hb_sum : ∑ y, ‖inner ℂ (b y) ψ‖ ^ 2 = 1)
    (hc_bound : ∀ x y, ‖inner ℂ (a x) (b y)‖ ≤ c) :
    2 * Real.log (2 / (1 + c)) ≤
      shannonEntropyNat (fun x => ‖inner ℂ (a x) ψ‖ ^ 2) +
        shannonEntropyNat (fun y => ‖inner ℂ (b y) ψ‖ ^ 2) := by
  let p : X → ℝ := fun x => ‖inner ℂ (a x) ψ‖ ^ 2
  let q : Y → ℝ := fun y => ‖inner ℂ (b y) ψ‖ ^ 2
  let Mp : ℝ := Finset.univ.sup' Finset.univ_nonempty p
  let Mq : ℝ := Finset.univ.sup' Finset.univ_nonempty q
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty p
  obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty q
  have hMp_pos : 0 < Mp := by
    by_contra hle
    push Not at hle
    have hzero : ∑ x : X, p x ≤ 0 := Finset.sum_nonpos fun x _ =>
      (Finset.le_sup' p (Finset.mem_univ x)).trans hle
    linarith [ha_sum]
  have hMq_pos : 0 < Mq := by
    by_contra hle
    push Not at hle
    have hzero : ∑ y : Y, q y ≤ 0 := Finset.sum_nonpos fun y _ =>
      (Finset.le_sup' q (Finset.mem_univ y)).trans hle
    linarith [hb_sum]
  have hγ : Mp + Mq ≤ 1 + c := by
    have hpair := quantum_landau_pollak_pair (ha_norm x₀) (hb_norm y₀) hψ
    have hco := hc_bound x₀ y₀
    change p x₀ + q y₀ ≤ 1 + ‖inner ℂ (a x₀) (b y₀)‖ at hpair
    linarith [hx₀, hy₀]
  have h1c_pos : 0 < 1 + c := by linarith
  have hpur := landau_pollak_entropic_pur_nat
    (fun x => sq_nonneg _) ha_sum hMp_pos (fun x => Finset.le_sup' p (Finset.mem_univ x))
    (fun y => sq_nonneg _) hb_sum hMq_pos (fun y => Finset.le_sup' q (Finset.mem_univ y)) hγ
  have hlog_eq : 2 * Real.log (2 / (1 + c)) = -2 * Real.log ((1 + c) / 2) := by
    rw [Real.log_div (by norm_num) h1c_pos.ne', Real.log_div h1c_pos.ne' (by norm_num)]
    ring
  linarith

end EntropicPUR

section EntropicMUR

/-- A **weakly self-dual GPT** on a real inner product space `V` with unit effect `u`, state space
`Ω`, effect cone `V₊^*`, and an orthogonal `u`-preserving cone isomorphism `coneIso : V ≃ₗᵢ[ℝ] V`
mapping nonzero effects to normalized states:
for every `e ∈ effectCone`, `0 ≤ ⟪u, e⟫_ℝ`, and if `0 < ⟪u, e⟫_ℝ`, then
`(⟪u, e⟫_ℝ)⁻¹ • coneIso e ∈ Ω`.

When `coneIso = LinearIsometryEquiv.refl ℝ V`, this is an exact self-dual GPT (Sec. 3.2,
Theorem 3.2.1); when `coneIso` is rotation by `π / n` in `ℝ³`, this captures even-sided regular
polygon theories (Sec. 3.3, Theorem 3.3.1). -/
structure WeaklySelfDualGPT (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] where
  /-- State space `Ω ⊆ V`. -/
  stateSpace : Set V
  /-- Positive effect cone `V₊^* ⊆ V`. -/
  effectCone : Set V
  /-- Unit effect `u ∈ V`. -/
  unitEffect : V
  /-- Every state `ω ∈ Ω` satisfies `⟪u, ω⟫ = 1`. -/
  unit_on_state : ∀ ω ∈ stateSpace, ⟪unitEffect, ω⟫_ℝ = 1
  /-- Unit normalization `⟪u, u⟫ = 1` (Eq. (3.2.8)). -/
  unit_norm_sq : ⟪unitEffect, unitEffect⟫_ℝ = 1
  /-- Effects are nonnegative on states: `⟪e, ω⟫ ≥ 0`. -/
  effect_nonneg_on_state : ∀ e ∈ effectCone, ∀ ω ∈ stateSpace, 0 ≤ ⟪e, ω⟫_ℝ
  /-- Orthogonal cone isomorphism `T : V ≃ₗᵢ[ℝ] V` mapping `V₊^*` into `V₊`. -/
  coneIso : V ≃ₗᵢ[ℝ] V
  /-- `T` preserves the unit effect: `T u = u`. -/
  coneIso_unit : coneIso unitEffect = unitEffect
  /-- Nonnegativity of `⟪u, e⟫` on effects. -/
  unit_inner_effect_nonneg : ∀ e ∈ effectCone, 0 ≤ ⟪unitEffect, e⟫_ℝ
  /-- An effect with zero overlap against the maximally mixed state `u` is zero (`0 ∉ aff(Ω)`). -/
  effect_eq_zero_of_unit_inner_eq_zero : ∀ e ∈ effectCone, ⟪unitEffect, e⟫_ℝ = 0 → e = 0
  /-- Normalization of any nonzero effect under `T` yields a state in `Ω`. -/
  normalize_effect_mem : ∀ e ∈ effectCone, 0 < ⟪unitEffect, e⟫_ℝ →
    (⟪unitEffect, e⟫_ℝ)⁻¹ • coneIso e ∈ stateSpace

/-- A **self-dual GPT** (`V₊ = V₊^*`, Sec. 3.2) is a `WeaklySelfDualGPT` with `coneIso = id`. -/
def WeaklySelfDualGPT.ofSelfDual {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (Ω : Set V) (u : V)
    (hu_state : ∀ ω ∈ Ω, ⟪u, ω⟫_ℝ = 1)
    (hu_norm : ⟪u, u⟫_ℝ = 1)
    (hself : ∀ ω₁ ∈ Ω, ∀ ω₂ ∈ Ω, 0 ≤ ⟪ω₁, ω₂⟫_ℝ) :
    WeaklySelfDualGPT V where
  stateSpace := Ω
  effectCone := {e : V | ∃ k : ℝ, 0 ≤ k ∧ ∃ ω ∈ Ω, e = k • ω}
  unitEffect := u
  unit_on_state := hu_state
  unit_norm_sq := hu_norm
  effect_nonneg_on_state := by
    rintro e ⟨k, hk, ω₁, hω₁, rfl⟩ ω₂ hω₂
    rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_nonneg hk (hself ω₁ hω₁ ω₂ hω₂)
  coneIso := LinearIsometryEquiv.refl ℝ V
  coneIso_unit := rfl
  unit_inner_effect_nonneg := by
    rintro e ⟨k, hk, ω, hω, rfl⟩
    rw [inner_smul_right, hu_state ω hω, mul_one]
    exact hk
  effect_eq_zero_of_unit_inner_eq_zero := by
    rintro e ⟨k, _, ω, hω, rfl⟩ h0
    rw [inner_smul_right, hu_state ω hω, mul_one] at h0
    simp [h0]
  normalize_effect_mem := by
    rintro e ⟨k, hk, ω, hω, rfl⟩ hpos
    have hinner : ⟪u, k • ω⟫_ℝ = k := by rw [inner_smul_right, hu_state ω hω, mul_one]
    rw [hinner] at hpos ⊢
    change k⁻¹ • (k • ω) ∈ Ω
    rw [smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]
    exact hω

/-- A finite-outcome GPT measurement `{e_x}_{x ∈ X}`: effects in `effectCone` summing to `u`. -/
structure GPTMeasurement {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    (G : WeaklySelfDualGPT V) (X : Type*) [Fintype X] where
  effect : X → V
  effect_mem : ∀ x, effect x ∈ G.effectCone
  sum_eq_unit : ∑ x, effect x = G.unitEffect

/-- Outcome probability distribution `{⟪e_x, ω⟫}` of measurement `E` on state `ω`. -/
def GPTMeasurement.prob {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : WeaklySelfDualGPT V} {X : Type*} [Fintype X]
    (E : GPTMeasurement G X) (ω : V) (x : X) : ℝ :=
  ⟪E.effect x, ω⟫_ℝ

/-- Joint probability distribution `p(x, x̂) = ⟪e_x, T m_{x̂}⟫` (Eq. (3.2.9)). -/
def gptJointProb {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : WeaklySelfDualGPT V} {X Xhat : Type*} [Fintype X] [Fintype Xhat]
    (E : GPTMeasurement G X) (M : GPTMeasurement G Xhat) (x : X) (xhat : Xhat) : ℝ :=
  ⟪E.effect x, G.coneIso (M.effect xhat)⟫_ℝ

/-- Buscemi-type entropic measurement error `N(M; E) = H(E | M)` in nats (Eq. (3.2.11)). -/
def gptEntropicNoiseNat {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : WeaklySelfDualGPT V} {X Xhat : Type*} [Fintype X] [Fintype Xhat]
    (E : GPTMeasurement G X) (M : GPTMeasurement G Xhat) : ℝ :=
  condEntropyNat (gptJointProb E M)

/-- Buscemi-type entropic measurement error `N₂(M; E) = H₂(E | M)` in bits. -/
def gptEntropicNoiseBit {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : WeaklySelfDualGPT V} {X Xhat : Type*} [Fintype X] [Fintype Xhat]
    (E : GPTMeasurement G X) (M : GPTMeasurement G Xhat) : ℝ :=
  condEntropyBit (gptJointProb E M)

/-- Left marginal `M^A` of an approximate joint measurement `M` on `Xhat × Yhat`. -/
def GPTMeasurement.marginalLeft {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : WeaklySelfDualGPT V} {Xhat Yhat : Type*} [Fintype Xhat] [Fintype Yhat]
    (M : GPTMeasurement G (Xhat × Yhat))
    (hadd : ∀ xhat, ∑ yhat : Yhat, M.effect (xhat, yhat) ∈ G.effectCone) :
    GPTMeasurement G Xhat where
  effect xhat := ∑ yhat : Yhat, M.effect (xhat, yhat)
  effect_mem := hadd
  sum_eq_unit := by
    rw [← Fintype.sum_prod_type', M.sum_eq_unit]

/-- Right marginal `M^B` of an approximate joint measurement `M` on `Xhat × Yhat`. -/
def GPTMeasurement.marginalRight {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : WeaklySelfDualGPT V} {Xhat Yhat : Type*} [Fintype Xhat] [Fintype Yhat]
    (M : GPTMeasurement G (Xhat × Yhat))
    (hadd : ∀ yhat, ∑ xhat : Xhat, M.effect (xhat, yhat) ∈ G.effectCone) :
    GPTMeasurement G Yhat where
  effect yhat := ∑ xhat : Xhat, M.effect (xhat, yhat)
  effect_mem := hadd
  sum_eq_unit := by
    rw [Finset.sum_comm, ← Fintype.sum_prod_type', M.sum_eq_unit]

lemma gptJointProb_marginalRight {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : WeaklySelfDualGPT V} {X Xhat : Type*} [Fintype X] [Fintype Xhat]
    (E : GPTMeasurement G X) (M : GPTMeasurement G Xhat) (xhat : Xhat) :
    Concepts.ShannonEntropy.marginalRight (gptJointProb E M) xhat =
      ⟪G.unitEffect, M.effect xhat⟫_ℝ := by
  unfold Concepts.ShannonEntropy.marginalRight gptJointProb
  calc
    ∑ x : X, ⟪E.effect x, G.coneIso (M.effect xhat)⟫_ℝ
      = ⟪G.unitEffect, G.coneIso (M.effect xhat)⟫_ℝ := by rw [← sum_inner, E.sum_eq_unit]
    _ = ⟪G.coneIso G.unitEffect, G.coneIso (M.effect xhat)⟫_ℝ := by rw [G.coneIso_unit]
    _ = ⟪G.unitEffect, M.effect xhat⟫_ℝ := G.coneIso.inner_map_map _ _

lemma gptJointProb_nonneg {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {G : WeaklySelfDualGPT V} {X Xhat : Type*} [Fintype X] [Fintype Xhat]
    (E : GPTMeasurement G X) (M : GPTMeasurement G Xhat) (x : X) (xhat : Xhat) :
    0 ≤ gptJointProb E M x xhat := by
  have hm := G.unit_inner_effect_nonneg (M.effect xhat) (M.effect_mem xhat)
  by_cases h0 : ⟪G.unitEffect, M.effect xhat⟫_ℝ = 0
  · have hzero := G.effect_eq_zero_of_unit_inner_eq_zero (M.effect xhat) (M.effect_mem xhat) h0
    simp [gptJointProb, hzero]
  · have hpos : 0 < ⟪G.unitEffect, M.effect xhat⟫_ℝ := lt_of_le_of_ne hm (Ne.symm h0)
    have hmem := G.normalize_effect_mem (M.effect xhat) (M.effect_mem xhat) hpos
    have hnonneg := G.effect_nonneg_on_state (E.effect x) (E.effect_mem x) _ hmem
    have hTm : G.coneIso (M.effect xhat) =
        ⟪G.unitEffect, M.effect xhat⟫_ℝ •
          ((⟪G.unitEffect, M.effect xhat⟫_ℝ)⁻¹ • G.coneIso (M.effect xhat)) := by
      rw [smul_smul, mul_inv_cancel₀ hpos.ne', one_smul]
    unfold gptJointProb
    rw [hTm, inner_smul_right]
    exact mul_nonneg hpos.le hnonneg

/-- **Eq. (3.2.11) identity**: `N(M; E) = ∑_{x̂} ⟨u, m_{x̂}⟩ H({⟨e_x, ω_{x̂}⟩}_x)` where
`ω_{x̂} = (⟨u, m_{x̂}⟩)⁻¹ • T(m_{x̂}) ∈ Ω`. -/
theorem gptEntropicNoiseNat_eq_sum_state_entropy {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : WeaklySelfDualGPT V} {X Xhat : Type*} [Fintype X] [Fintype Xhat]
    (E : GPTMeasurement G X) (M : GPTMeasurement G Xhat) :
    gptEntropicNoiseNat E M =
      ∑ xhat : Xhat, ⟪G.unitEffect, M.effect xhat⟫_ℝ *
        shannonEntropyNat (E.prob ((⟪G.unitEffect, M.effect xhat⟫_ℝ)⁻¹ • G.coneIso (M.effect xhat))) := by
  unfold gptEntropicNoiseNat condEntropyNat
  refine Finset.sum_congr rfl fun xhat _ => ?_
  rw [gptJointProb_marginalRight]
  congr 2
  ext x
  simp only [gptJointProb, GPTMeasurement.prob, inner_smul_right]
  ring

/-- **Data-processing inequality for left marginal**: `H(A | M) ≤ H(A | M^A)` (proof of
Theorem 3.2.1, p. 10), derived via `Concepts.ShannonEntropy.condEntropyNat_ge_of_markov`. -/
theorem gptEntropicNoiseNat_marginalLeft_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : WeaklySelfDualGPT V} {X Xhat Yhat : Type*}
    [Fintype X] [Fintype Xhat] [Fintype Yhat] [DecidableEq Xhat]
    (A : GPTMeasurement G X) (M : GPTMeasurement G (Xhat × Yhat))
    (hadd : ∀ xhat, ∑ yhat : Yhat, M.effect (xhat, yhat) ∈ G.effectCone) :
    gptEntropicNoiseNat A M ≤ gptEntropicNoiseNat A (M.marginalLeft hadd) := by
  let w : Xhat × Yhat → ℝ := fun z => ⟪G.unitEffect, M.effect z⟫_ℝ
  let k : Xhat × Yhat → Xhat → ℝ := fun z xhat => if z.1 = xhat then 1 else 0
  let r : Xhat × Yhat → X → ℝ := fun z x =>
    if w z = 0 then (if 0 < Fintype.card X then (1 : ℝ) / (Fintype.card X : ℝ) else 0)
    else gptJointProb A M x z / w z
  by_cases hX : IsEmpty X
  · simp [gptEntropicNoiseNat, condEntropyNat, shannonEntropyNat]
  · have hXcard : 0 < Fintype.card X := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hX)
    have hXne : (Fintype.card X : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hXcard.ne'
    have hw0 : ∀ z, 0 ≤ w z := fun z => G.unit_inner_effect_nonneg (M.effect z) (M.effect_mem z)
    have hk0 : ∀ z xhat, 0 ≤ k z xhat := fun z xhat => by
      dsimp only [k]; split_ifs <;> norm_num
    have hk1 : ∀ z, ∑ xhat : Xhat, k z xhat = 1 := fun z => by
      simp [k]
    have hr0 : ∀ z x, 0 ≤ r z x := fun z x => by
      dsimp only [r]
      split_ifs with hz
      · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      · exact div_nonneg (gptJointProb_nonneg A M x z) (hw0 z)
    have hr1 : ∀ z, ∑ x : X, r z x = 1 := fun z => by
      dsimp only [r]
      split_ifs with hz
      · simp [hXne]
      · rw [← Finset.sum_div]
        have hsum : ∑ x : X, gptJointProb A M x z = w z := gptJointProb_marginalRight A M z
        rw [hsum, div_self hz]
    have hp : ∀ x xhat, gptJointProb A (M.marginalLeft hadd) x xhat =
        ∑ z : Xhat × Yhat, w z * k z xhat * r z x := by
      intro x xhat
      have hlhs : gptJointProb A (M.marginalLeft hadd) x xhat =
          ∑ yhat : Yhat, gptJointProb A M x (xhat, yhat) := by
        simp [gptJointProb, GPTMeasurement.marginalLeft, map_sum, inner_sum]
      rw [hlhs, Fintype.sum_prod_type]
      rw [Finset.sum_eq_single xhat]
      · refine Finset.sum_congr rfl fun yhat _ => ?_
        simp only [k, ↓reduceIte, mul_one, r]
        by_cases hz : w (xhat, yhat) = 0
        · simp only [hz, ↓reduceIte, zero_mul]
          have hzero := G.effect_eq_zero_of_unit_inner_eq_zero (M.effect (xhat, yhat))
            (M.effect_mem (xhat, yhat)) hz
          simp [gptJointProb, hzero]
        · simp only [hz, ↓reduceIte]
          exact (mul_div_cancel₀ _ hz).symm
      · intro xhat' _ hne
        apply Finset.sum_eq_zero
        intro yhat _
        simp [k, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hmarkov := condEntropyNat_ge_of_markov hw0 hk0 hk1 hr0 hr1 hp
    refine le_trans ?_ hmarkov
    unfold gptEntropicNoiseNat condEntropyNat
    refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_)
    rw [gptJointProb_marginalRight]
    by_cases hz : w z = 0
    · simp only [w] at hz; simp [w, hz]
    · simp only [w, r, hz, ↓reduceIte]

/-- **Data-processing inequality for right marginal**: `H(B | M) ≤ H(B | M^B)` (proof of
Theorem 3.2.1, p. 10), derived via `Concepts.ShannonEntropy.condEntropyNat_ge_of_markov`. -/
theorem gptEntropicNoiseNat_marginalRight_ge {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : WeaklySelfDualGPT V} {Y Xhat Yhat : Type*}
    [Fintype Y] [Fintype Xhat] [Fintype Yhat] [DecidableEq Yhat]
    (B : GPTMeasurement G Y) (M : GPTMeasurement G (Xhat × Yhat))
    (hadd : ∀ yhat, ∑ xhat : Xhat, M.effect (xhat, yhat) ∈ G.effectCone) :
    gptEntropicNoiseNat B M ≤ gptEntropicNoiseNat B (M.marginalRight hadd) := by
  let w : Xhat × Yhat → ℝ := fun z => ⟪G.unitEffect, M.effect z⟫_ℝ
  let k : Xhat × Yhat → Yhat → ℝ := fun z yhat => if z.2 = yhat then 1 else 0
  let r : Xhat × Yhat → Y → ℝ := fun z y =>
    if w z = 0 then (if 0 < Fintype.card Y then (1 : ℝ) / (Fintype.card Y : ℝ) else 0)
    else gptJointProb B M y z / w z
  by_cases hY : IsEmpty Y
  · simp [gptEntropicNoiseNat, condEntropyNat, shannonEntropyNat]
  · have hYcard : 0 < Fintype.card Y := Fintype.card_pos_iff.mpr (not_isEmpty_iff.mp hY)
    have hYne : (Fintype.card Y : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hYcard.ne'
    have hw0 : ∀ z, 0 ≤ w z := fun z => G.unit_inner_effect_nonneg (M.effect z) (M.effect_mem z)
    have hk0 : ∀ z yhat, 0 ≤ k z yhat := fun z yhat => by
      dsimp only [k]; split_ifs <;> norm_num
    have hk1 : ∀ z, ∑ yhat : Yhat, k z yhat = 1 := fun z => by
      simp [k]
    have hr0 : ∀ z y, 0 ≤ r z y := fun z y => by
      dsimp only [r]
      split_ifs with hz
      · exact div_nonneg zero_le_one (Nat.cast_nonneg _)
      · exact div_nonneg (gptJointProb_nonneg B M y z) (hw0 z)
    have hr1 : ∀ z, ∑ y : Y, r z y = 1 := fun z => by
      dsimp only [r]
      split_ifs with hz
      · simp [hYne]
      · rw [← Finset.sum_div]
        have hsum : ∑ y : Y, gptJointProb B M y z = w z := gptJointProb_marginalRight B M z
        rw [hsum, div_self hz]
    have hp : ∀ y yhat, gptJointProb B (M.marginalRight hadd) y yhat =
        ∑ z : Xhat × Yhat, w z * k z yhat * r z y := by
      intro y yhat
      have hlhs : gptJointProb B (M.marginalRight hadd) y yhat =
          ∑ xhat : Xhat, gptJointProb B M y (xhat, yhat) := by
        simp [gptJointProb, GPTMeasurement.marginalRight, map_sum, inner_sum]
      rw [hlhs, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun xhat _ => ?_
      rw [Finset.sum_eq_single yhat]
      · simp only [k, ↓reduceIte, mul_one, r]
        by_cases hz : w (xhat, yhat) = 0
        · simp only [hz, ↓reduceIte, zero_mul]
          have hzero := G.effect_eq_zero_of_unit_inner_eq_zero (M.effect (xhat, yhat))
            (M.effect_mem (xhat, yhat)) hz
          simp [gptJointProb, hzero]
        · simp only [hz, ↓reduceIte]
          exact (mul_div_cancel₀ _ hz).symm
      · intro yhat' _ hne; simp [k, hne]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    have hmarkov := condEntropyNat_ge_of_markov hw0 hk0 hk1 hr0 hr1 hp
    refine le_trans ?_ hmarkov
    unfold gptEntropicNoiseNat condEntropyNat
    refine le_of_eq (Finset.sum_congr rfl fun z _ => ?_)
    rw [gptJointProb_marginalRight]
    by_cases hz : w z = 0
    · simp only [w] at hz; simp [w, hz]
    · simp only [w, r, hz, ↓reduceIte]

/-- **Takakura–Miyadera Theorem 3.2.1 & Theorem 3.3.1 (Entropic PUR implies Entropic MUR,
Eq. (3.2.13))** in any self-dual or weakly self-dual GPT (in nats):
if `H(A(ω)) + H(B(ω)) ≥ Γ` for all states `ω ∈ Ω`, then for every approximate joint measurement
`M` with marginals `M^A, M^B`, both
`H(A | M) + H(B | M) ≥ Γ` (Eq. (3.2.13)) and `N(M^A; A) + N(M^B; B) ≥ Γ`. -/
theorem theorem3_2_1_gpt_entropic_mur_nat {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : WeaklySelfDualGPT V}
    {X Y Xhat Yhat : Type*} [Fintype X] [Fintype Y] [Fintype Xhat] [Fintype Yhat]
    [DecidableEq Xhat] [DecidableEq Yhat]
    (A : GPTMeasurement G X) (B : GPTMeasurement G Y)
    (M : GPTMeasurement G (Xhat × Yhat))
    (haddA : ∀ xhat, ∑ yhat : Yhat, M.effect (xhat, yhat) ∈ G.effectCone)
    (haddB : ∀ yhat, ∑ xhat : Xhat, M.effect (xhat, yhat) ∈ G.effectCone)
    {Γ : ℝ}
    (hPUR : ∀ ω ∈ G.stateSpace, shannonEntropyNat (A.prob ω) + shannonEntropyNat (B.prob ω) ≥ Γ) :
    Γ ≤ gptEntropicNoiseNat A M + gptEntropicNoiseNat B M ∧
      Γ ≤ gptEntropicNoiseNat A (M.marginalLeft haddA) +
          gptEntropicNoiseNat B (M.marginalRight haddB) := by
  have hsum_weights : ∑ z : Xhat × Yhat, ⟪G.unitEffect, M.effect z⟫_ℝ = 1 := by
    rw [← inner_sum, M.sum_eq_unit, G.unit_norm_sq]
  have hEq3_2_13 : Γ ≤ gptEntropicNoiseNat A M + gptEntropicNoiseNat B M := by
    rw [gptEntropicNoiseNat_eq_sum_state_entropy A M,
      gptEntropicNoiseNat_eq_sum_state_entropy B M, ← Finset.sum_add_distrib]
    have hstep : ∑ z : Xhat × Yhat, ⟪G.unitEffect, M.effect z⟫_ℝ * Γ ≤
        ∑ z : Xhat × Yhat,
          (⟪G.unitEffect, M.effect z⟫_ℝ *
            shannonEntropyNat (A.prob ((⟪G.unitEffect, M.effect z⟫_ℝ)⁻¹ • G.coneIso (M.effect z))) +
           ⟪G.unitEffect, M.effect z⟫_ℝ *
            shannonEntropyNat (B.prob ((⟪G.unitEffect, M.effect z⟫_ℝ)⁻¹ • G.coneIso (M.effect z)))) := by
      apply Finset.sum_le_sum
      intro z _
      have hw := G.unit_inner_effect_nonneg (M.effect z) (M.effect_mem z)
      by_cases h0 : ⟪G.unitEffect, M.effect z⟫_ℝ = 0
      · simp [h0]
      · have hpos : 0 < ⟪G.unitEffect, M.effect z⟫_ℝ := lt_of_le_of_ne hw (Ne.symm h0)
        have hmem := G.normalize_effect_mem (M.effect z) (M.effect_mem z) hpos
        have hpur_z := hPUR _ hmem
        rw [← mul_add]
        exact mul_le_mul_of_nonneg_left hpur_z hpos.le
    rw [← Finset.sum_mul, hsum_weights, one_mul] at hstep
    exact hstep
  have hdpA := gptEntropicNoiseNat_marginalLeft_ge A M haddA
  have hdpB := gptEntropicNoiseNat_marginalRight_ge B M haddB
  exact ⟨hEq3_2_13, by linarith⟩

/-- **Theorem 3.2.1 & Theorem 3.3.1 in bits**. -/
theorem theorem3_2_1_gpt_entropic_mur_bit {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : WeaklySelfDualGPT V}
    {X Y Xhat Yhat : Type*} [Fintype X] [Fintype Y] [Fintype Xhat] [Fintype Yhat]
    [DecidableEq Xhat] [DecidableEq Yhat]
    (A : GPTMeasurement G X) (B : GPTMeasurement G Y)
    (M : GPTMeasurement G (Xhat × Yhat))
    (haddA : ∀ xhat, ∑ yhat : Yhat, M.effect (xhat, yhat) ∈ G.effectCone)
    (haddB : ∀ yhat, ∑ xhat : Xhat, M.effect (xhat, yhat) ∈ G.effectCone)
    {Γ : ℝ}
    (hPUR : ∀ ω ∈ G.stateSpace, shannonEntropyBit (A.prob ω) + shannonEntropyBit (B.prob ω) ≥ Γ) :
    Γ ≤ gptEntropicNoiseBit A (M.marginalLeft haddA) +
        gptEntropicNoiseBit B (M.marginalRight haddB) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hPUR_nat : ∀ ω ∈ G.stateSpace,
      shannonEntropyNat (A.prob ω) + shannonEntropyNat (B.prob ω) ≥ Γ * Real.log 2 := by
    intro ω hω
    have h := hPUR ω hω
    unfold shannonEntropyBit at h
    have h1 : (shannonEntropyNat (A.prob ω) + shannonEntropyNat (B.prob ω)) / Real.log 2 ≥ Γ := by
      rwa [add_div]
    exact (le_div_iff₀ hlog2).mp h1
  have hnat := (theorem3_2_1_gpt_entropic_mur_nat A B M haddA haddB hPUR_nat).2
  unfold gptEntropicNoiseBit condEntropyBit
  rw [← add_div]
  exact (le_div_iff₀ hlog2).mpr hnat

/-- **Combined Landau–Pollak GPT Entropic PUR & MUR** (Eq. (3.1.4) + Theorem 3.2.1):
if `max_x a_x(ω) + max_y b_y(ω) ≤ γ` for all `ω ∈ Ω`, then both
`H(A(ω)) + H(B(ω)) ≥ -2 log (γ / 2)` for all `ω ∈ Ω` and
`N(M^A; A) + N(M^B; B) ≥ -2 log (γ / 2)` for every approximate joint measurement `M`. -/
theorem landau_pollak_gpt_entropic_pur_and_mur {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {G : WeaklySelfDualGPT V}
    {X Y Xhat Yhat : Type*} [Fintype X] [Fintype Y] [Fintype Xhat] [Fintype Yhat]
    [Nonempty X] [Nonempty Y] [DecidableEq Xhat] [DecidableEq Yhat]
    (A : GPTMeasurement G X) (B : GPTMeasurement G Y)
    (M : GPTMeasurement G (Xhat × Yhat))
    (haddA : ∀ xhat, ∑ yhat : Yhat, M.effect (xhat, yhat) ∈ G.effectCone)
    (haddB : ∀ yhat, ∑ xhat : Xhat, M.effect (xhat, yhat) ∈ G.effectCone)
    {γ : ℝ}
    (hLP : ∀ ω ∈ G.stateSpace, ∀ x y, A.prob ω x + B.prob ω y ≤ γ) :
    (∀ ω ∈ G.stateSpace, -2 * Real.log (γ / 2) ≤
      shannonEntropyNat (A.prob ω) + shannonEntropyNat (B.prob ω)) ∧
    (-2 * Real.log (γ / 2) ≤
      gptEntropicNoiseNat A (M.marginalLeft haddA) +
        gptEntropicNoiseNat B (M.marginalRight haddB)) := by
  have hPUR : ∀ ω ∈ G.stateSpace, -2 * Real.log (γ / 2) ≤
      shannonEntropyNat (A.prob ω) + shannonEntropyNat (B.prob ω) := by
    intro ω hω
    have hA0 : ∀ x, 0 ≤ A.prob ω x := fun x => G.effect_nonneg_on_state _ (A.effect_mem x) ω hω
    have hB0 : ∀ y, 0 ≤ B.prob ω y := fun y => G.effect_nonneg_on_state _ (B.effect_mem y) ω hω
    have hA1 : ∑ x : X, A.prob ω x = 1 := by
      simp only [GPTMeasurement.prob, ← sum_inner, A.sum_eq_unit, G.unit_on_state ω hω]
    have hB1 : ∑ y : Y, B.prob ω y = 1 := by
      simp only [GPTMeasurement.prob, ← sum_inner, B.sum_eq_unit, G.unit_on_state ω hω]
    let MA := Finset.univ.sup' Finset.univ_nonempty (A.prob ω)
    let MB := Finset.univ.sup' Finset.univ_nonempty (B.prob ω)
    obtain ⟨x₀, _, hx₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (A.prob ω)
    obtain ⟨y₀, _, hy₀⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (B.prob ω)
    have hMA_pos : 0 < MA := by
      by_contra hle; push Not at hle
      have hzero : ∑ x : X, A.prob ω x ≤ 0 := Finset.sum_nonpos fun x _ =>
        (Finset.le_sup' (A.prob ω) (Finset.mem_univ x)).trans hle
      linarith [hA1]
    have hMB_pos : 0 < MB := by
      by_contra hle; push Not at hle
      have hzero : ∑ y : Y, B.prob ω y ≤ 0 := Finset.sum_nonpos fun y _ =>
        (Finset.le_sup' (B.prob ω) (Finset.mem_univ y)).trans hle
      linarith [hB1]
    have hsum_M : MA + MB ≤ γ := by
      have := hLP ω hω x₀ y₀
      linarith [hx₀, hy₀]
    exact landau_pollak_entropic_pur_nat
      hA0 hA1 hMA_pos (fun x => Finset.le_sup' (A.prob ω) (Finset.mem_univ x))
      hB0 hB1 hMB_pos (fun y => Finset.le_sup' (B.prob ω) (Finset.mem_univ y)) hsum_M
  exact ⟨hPUR, (theorem3_2_1_gpt_entropic_mur_nat A B M haddA haddB hPUR).2⟩

end EntropicMUR

section RegularPolygonTheories

/-- Helper constructor for vectors in `ℝ³ = EuclideanSpace ℝ (Fin 3)`. -/
def vec3 (x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.equiv 2 (Fin 3 → ℝ) |>.symm ![x, y, z]

lemma inner_vec3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪vec3 x₁ y₁ z₁, vec3 x₂ y₂ z₂⟫_ℝ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  simp only [vec3, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_three]
  change x₂ * x₁ + y₂ * y₁ + z₂ * z₁ = x₁ * x₂ + y₁ * y₂ + z₁ * z₂
  ring

/-- Unit effect `u = (0, 0, 1)` for all regular polygon theories `Ω_n` and disc `Ω_∞`. -/
def polyUnit : EuclideanSpace ℝ (Fin 3) := vec3 0 0 1

/-- Polygon radius `r_n = √(1 / cos(π / n))` (Eq. (2.3.4)). -/
def polyRadius (n : ℕ) : ℝ := Real.sqrt (1 / Real.cos (Real.pi / (n : ℝ)))

lemma polyRadius_sq {n : ℕ} (hn : 3 ≤ n) :
    polyRadius n ^ 2 = 1 / Real.cos (Real.pi / (n : ℝ)) := by
  have hcos_pos : 0 < Real.cos (Real.pi / (n : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn3 : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have hlt : Real.pi / (n : ℝ) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]
      nlinarith [Real.pi_pos]
    exact ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos], hlt⟩
  exact Real.sq_sqrt (div_nonneg zero_le_one hcos_pos.le)

/-- Pure state `ω_n^ext(k) = (r_n cos(2πk/n), r_n sin(2πk/n), 1)` (Eq. (2.3.3)). -/
def polyPureState (n : ℕ) (k : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (polyRadius n * Real.cos (2 * Real.pi * (k : ℝ) / (n : ℝ)))
       (polyRadius n * Real.sin (2 * Real.pi * (k : ℝ) / (n : ℝ))) 1

/-- Pure indecomposable effect for even `n`:
`e_n^ext(i) = (1/2)(r_n cos((2i-1)π/n), r_n sin((2i-1)π/n), 1)` (Eq. (2.3.5)). -/
def polyPureEffectEven (n : ℕ) (i : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 ((1 / 2) * polyRadius n * Real.cos ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ)))
       ((1 / 2) * polyRadius n * Real.sin ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ))) (1 / 2)

/-- Pure indecomposable effect for odd `n`:
`e_n^ext(i) = (1 / (1 + r_n²))(r_n cos(2iπ/n), r_n sin(2iπ/n), 1)` (Eq. (2.3.6)). -/
def polyPureEffectOdd (n : ℕ) (i : ℤ) : EuclideanSpace ℝ (Fin 3) :=
  let c := 1 / (1 + polyRadius n ^ 2)
  vec3 (c * polyRadius n * Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ)))
       (c * polyRadius n * Real.sin (2 * Real.pi * (i : ℝ) / (n : ℝ))) c

/-- Disc (`n = ∞`) pure state `ω_∞^ext(θ) = (cos θ, sin θ, 1)` (Eq. (2.3.9)). -/
def discPureState (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (Real.cos θ) (Real.sin θ) 1

/-- Disc (`n = ∞`) pure effect `e_∞^ext(θ) = (1/2)(cos θ, sin θ, 1)` (Eq. (2.3.9)). -/
def discPureEffect (θ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  vec3 ((1 / 2) * Real.cos θ) ((1 / 2) * Real.sin θ) (1 / 2)

/-- Rotation by angle `α` in the `(x, y)`-plane of `ℝ³`, fixing `polyUnit = (0, 0, 1)`. -/
def rotXY (α : ℝ) (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  vec3 (Real.cos α * v 0 - Real.sin α * v 1)
       (Real.sin α * v 0 + Real.cos α * v 1) (v 2)

/-- **Weak self-duality and eigenstate identity (Eq. (3.2.7)) for even-sided polygons (`n ≥ 4`)**:
rotating `2 e_n^ext(i)` by `π/n` produces the exact pure state `ω_n^ext(i)`, and
`⟪e_n^ext(i), ω_n^ext(i)⟫ = 1`, `⟪u - e_n^ext(i), ω_n^ext(i)⟫ = 0`, grounding Theorem 3.3.1. -/
theorem poly_even_weaklySelfDual_eigenstate {n : ℕ} (hn : 4 ≤ n) (i : ℤ) :
    (2 : ℝ) • rotXY (Real.pi / (n : ℝ)) (polyPureEffectEven n i) = polyPureState n i ∧
    ⟪polyPureEffectEven n i, polyPureState n i⟫_ℝ = 1 ∧
    ⟪polyUnit - polyPureEffectEven n i, polyPureState n i⟫_ℝ = 0 := by
  have hn3 : 3 ≤ n := by omega
  have hr2 := polyRadius_sq hn3
  have hcos_pos : 0 < Real.cos (Real.pi / (n : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
    have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hlt : Real.pi / (n : ℝ) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
    exact ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos], hlt⟩
  have hangle : Real.pi / (n : ℝ) + (2 * (i : ℝ) - 1) * Real.pi / (n : ℝ) =
      2 * Real.pi * (i : ℝ) / (n : ℝ) := by ring
  have hrot : (2 : ℝ) • rotXY (Real.pi / (n : ℝ)) (polyPureEffectEven n i) = polyPureState n i := by
    ext j
    fin_cases j
    · simp only [rotXY, polyPureEffectEven, polyPureState, vec3, PiLp.smul_apply, smul_eq_mul]
      change 2 * (Real.cos (Real.pi / ↑n) * (1 / 2 * polyRadius n * Real.cos ((2 * ↑i - 1) * Real.pi / ↑n)) -
        Real.sin (Real.pi / ↑n) * (1 / 2 * polyRadius n * Real.sin ((2 * ↑i - 1) * Real.pi / ↑n))) =
        polyRadius n * Real.cos (2 * Real.pi * ↑i / ↑n)
      rw [← hangle, Real.cos_add]
      ring
    · simp only [rotXY, polyPureEffectEven, polyPureState, vec3, PiLp.smul_apply, smul_eq_mul]
      change 2 * (Real.sin (Real.pi / ↑n) * (1 / 2 * polyRadius n * Real.cos ((2 * ↑i - 1) * Real.pi / ↑n)) +
        Real.cos (Real.pi / ↑n) * (1 / 2 * polyRadius n * Real.sin ((2 * ↑i - 1) * Real.pi / ↑n))) =
        polyRadius n * Real.sin (2 * Real.pi * ↑i / ↑n)
      rw [← hangle, Real.sin_add]
      ring
    · simp only [rotXY, polyPureEffectEven, polyPureState, vec3, PiLp.smul_apply, smul_eq_mul]
      change 2 * (1 / 2 : ℝ) = 1
      norm_num
  have heig : ⟪polyPureEffectEven n i, polyPureState n i⟫_ℝ = 1 := by
    unfold polyPureEffectEven polyPureState
    rw [inner_vec3]
    have hdiff : (2 * (i : ℝ) - 1) * Real.pi / (n : ℝ) - 2 * Real.pi * (i : ℝ) / (n : ℝ) =
        -(Real.pi / (n : ℝ)) := by ring
    have htrig : Real.cos ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ)) *
          Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ)) +
        Real.sin ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ)) *
          Real.sin (2 * Real.pi * (i : ℝ) / (n : ℝ)) =
        Real.cos (Real.pi / (n : ℝ)) := by
      rw [← Real.cos_sub, hdiff, Real.cos_neg]
    calc
      1 / 2 * polyRadius n * Real.cos ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ)) *
          (polyRadius n * Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ))) +
        1 / 2 * polyRadius n * Real.sin ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ)) *
          (polyRadius n * Real.sin (2 * Real.pi * (i : ℝ) / (n : ℝ))) + 1 / 2 * 1
        = 1 / 2 * polyRadius n ^ 2 *
            (Real.cos ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ)) *
              Real.cos (2 * Real.pi * (i : ℝ) / (n : ℝ)) +
             Real.sin ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ)) *
              Real.sin (2 * Real.pi * (i : ℝ) / (n : ℝ))) + 1 / 2 := by ring
      _ = 1 / 2 * (1 / Real.cos (Real.pi / (n : ℝ))) * Real.cos (Real.pi / (n : ℝ)) + 1 / 2 := by
            rw [hr2, htrig]
      _ = 1 := by field_simp [hcos_pos.ne']; ring
  have hcomp : ⟪polyUnit - polyPureEffectEven n i, polyPureState n i⟫_ℝ = 0 := by
    rw [inner_sub_left, heig]
    have hu : ⟪polyUnit, polyPureState n i⟫_ℝ = 1 := by
      unfold polyUnit polyPureState; rw [inner_vec3]; ring
    linarith
  exact ⟨hrot, heig, hcomp⟩

/-- **Self-duality and eigenstate identity (Eq. (3.2.7)) for odd-sided polygons (`n ≥ 3`)**:
`(1 + r_n²) e_n^ext(i) = ω_n^ext(i)` and `⟪e_n^ext(i), ω_n^ext(i)⟫ = 1`. -/
theorem poly_odd_selfDual_eigenstate {n : ℕ} (hn : 3 ≤ n) (i : ℤ) :
    (1 + polyRadius n ^ 2) • polyPureEffectOdd n i = polyPureState n i ∧
    ⟪polyPureEffectOdd n i, polyPureState n i⟫_ℝ = 1 := by
  have _hr2 := polyRadius_sq hn
  have hden_pos : 0 < 1 + polyRadius n ^ 2 := by positivity
  have hscale : (1 + polyRadius n ^ 2) • polyPureEffectOdd n i = polyPureState n i := by
    ext j
    fin_cases j
    · simp only [polyPureEffectOdd, polyPureState, vec3, PiLp.smul_apply, smul_eq_mul]
      change (1 + polyRadius n ^ 2) *
          (1 / (1 + polyRadius n ^ 2) * polyRadius n * Real.cos (2 * Real.pi * ↑i / ↑n)) =
        polyRadius n * Real.cos (2 * Real.pi * ↑i / ↑n)
      field_simp [hden_pos.ne']
    · simp only [polyPureEffectOdd, polyPureState, vec3, PiLp.smul_apply, smul_eq_mul]
      change (1 + polyRadius n ^ 2) *
          (1 / (1 + polyRadius n ^ 2) * polyRadius n * Real.sin (2 * Real.pi * ↑i / ↑n)) =
        polyRadius n * Real.sin (2 * Real.pi * ↑i / ↑n)
      field_simp [hden_pos.ne']
    · simp only [polyPureEffectOdd, polyPureState, vec3, PiLp.smul_apply, smul_eq_mul]
      change (1 + polyRadius n ^ 2) * (1 / (1 + polyRadius n ^ 2)) = 1
      field_simp [hden_pos.ne']
  have heig : ⟪polyPureEffectOdd n i, polyPureState n i⟫_ℝ = 1 := by
    unfold polyPureEffectOdd polyPureState
    rw [inner_vec3]
    have hsq := Real.cos_sq_add_sin_sq (2 * Real.pi * (i : ℝ) / (n : ℝ))
    field_simp [hden_pos.ne']
    nlinarith
  exact ⟨hscale, heig⟩

/-- **Self-duality and eigenstate identity for the disc (`n = ∞`, Eq. (2.3.9))**. -/
theorem disc_selfDual_eigenstate (θ : ℝ) :
    (2 : ℝ) • discPureEffect θ = discPureState θ ∧
    ⟪discPureEffect θ, discPureState θ⟫_ℝ = 1 := by
  refine ⟨?_, ?_⟩
  · ext j
    fin_cases j
    · simp only [discPureEffect, discPureState, vec3, PiLp.smul_apply, smul_eq_mul]
      change 2 * (1 / 2 * Real.cos θ) = Real.cos θ; ring
    · simp only [discPureEffect, discPureState, vec3, PiLp.smul_apply, smul_eq_mul]
      change 2 * (1 / 2 * Real.sin θ) = Real.sin θ; ring
    · simp only [discPureEffect, discPureState, vec3, PiLp.smul_apply, smul_eq_mul]
      change 2 * (1 / 2 : ℝ) = 1; norm_num
  · unfold discPureEffect discPureState
    rw [inner_vec3]
    have hsq := Real.cos_sq_add_sin_sq θ
    nlinarith

/-- **Table 1 (exact outcome-pair sums for even `n`)**:
for `θ_i = (2i - 1)π/n`, `θ_j = (2j - 1)π/n`, `φ_k = 2kπ/n`, and binary ideal measurements
`a_0 = e_n^ext(i)`, `a_1 = u - a_0`, `b_0 = e_n^ext(j)`, `b_1 = u - b_0`,
all four Table 1 identities hold identically. -/
theorem table1_even_polygon_sums (n : ℕ) (i j k : ℤ) :
    let θi : ℝ := (2 * (i : ℝ) - 1) * Real.pi / (n : ℝ)
    let θj : ℝ := (2 * (j : ℝ) - 1) * Real.pi / (n : ℝ)
    let φk : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
    let a0 := polyPureEffectEven n i
    let a1 := polyUnit - a0
    let b0 := polyPureEffectEven n j
    let b1 := polyUnit - b0
    let ω := polyPureState n k
    let r2 := polyRadius n ^ 2
    ⟪a0 + b0, ω⟫_ℝ = 1 + r2 * Real.cos ((θi + θj) / 2 - φk) * Real.cos ((θi - θj) / 2) ∧
    ⟪a1 + b0, ω⟫_ℝ = 1 + r2 * Real.sin ((θi + θj) / 2 - φk) * Real.sin ((θi - θj) / 2) ∧
    ⟪a0 + b1, ω⟫_ℝ = 1 - r2 * Real.sin ((θi + θj) / 2 - φk) * Real.sin ((θi - θj) / 2) ∧
    ⟪a1 + b1, ω⟫_ℝ = 1 - r2 * Real.cos ((θi + θj) / 2 - φk) * Real.cos ((θi - θj) / 2) := by
  intro θi θj φk a0 a1 b0 b1 ω r2
  have ha0 : ⟪a0, ω⟫_ℝ = (1 + r2 * Real.cos (θi - φk)) / 2 := by
    simp only [a0, ω, polyPureEffectEven, polyPureState, inner_vec3, r2, θi, φk]
    rw [Real.cos_sub]
    ring
  have hb0 : ⟪b0, ω⟫_ℝ = (1 + r2 * Real.cos (θj - φk)) / 2 := by
    simp only [b0, ω, polyPureEffectEven, polyPureState, inner_vec3, r2, θj, φk]
    rw [Real.cos_sub]
    ring
  have hu : ⟪polyUnit, ω⟫_ℝ = 1 := by
    simp only [polyUnit, ω, polyPureState, inner_vec3]; ring
  set A : ℝ := (θi + θj) / 2 - φk
  set B : ℝ := (θi - θj) / 2
  have h1 : θi - φk = A + B := by simp [A, B]; ring
  have h2 : θj - φk = A - B := by simp [A, B]; ring
  have hcos_sum : Real.cos (θi - φk) + Real.cos (θj - φk) = 2 * Real.cos A * Real.cos B := by
    rw [h1, h2, Real.cos_add A B, Real.cos_sub A B]; ring
  have hcos_diff : Real.cos (θj - φk) - Real.cos (θi - φk) = 2 * Real.sin A * Real.sin B := by
    rw [h1, h2, Real.cos_add A B, Real.cos_sub A B]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_add_left, ha0, hb0]
    linear_combination (r2 / 2) * hcos_sum
  · rw [inner_add_left, inner_sub_left, hu, ha0, hb0]
    linear_combination (r2 / 2) * hcos_diff
  · rw [inner_add_left, inner_sub_left, hu, ha0, hb0]
    linear_combination -(r2 / 2) * hcos_diff
  · rw [inner_add_left, inner_sub_left, inner_sub_left, hu, ha0, hb0]
    linear_combination -(r2 / 2) * hcos_sum

/-- **Table 2 (exact outcome-pair sums for odd `n`)**:
for `θ_i = 2iπ/n`, `θ_j = 2jπ/n`, `φ_k = 2kπ/n`, all four Table 2 identities hold identically. -/
theorem table2_odd_polygon_sums (n : ℕ) (i j k : ℤ) :
    let θi : ℝ := 2 * Real.pi * (i : ℝ) / (n : ℝ)
    let θj : ℝ := 2 * Real.pi * (j : ℝ) / (n : ℝ)
    let φk : ℝ := 2 * Real.pi * (k : ℝ) / (n : ℝ)
    let a0 := polyPureEffectOdd n i
    let a1 := polyUnit - a0
    let b0 := polyPureEffectOdd n j
    let b1 := polyUnit - b0
    let ω := polyPureState n k
    let r2 := polyRadius n ^ 2
    ⟪a0 + b0, ω⟫_ℝ = 2 / (1 + r2) + (2 * r2 / (1 + r2)) *
        Real.cos ((θi + θj) / 2 - φk) * Real.cos ((θi - θj) / 2) ∧
    ⟪a1 + b0, ω⟫_ℝ = 1 + (2 * r2 / (1 + r2)) *
        Real.sin ((θi + θj) / 2 - φk) * Real.sin ((θi - θj) / 2) ∧
    ⟪a0 + b1, ω⟫_ℝ = 1 - (2 * r2 / (1 + r2)) *
        Real.sin ((θi + θj) / 2 - φk) * Real.sin ((θi - θj) / 2) ∧
    ⟪a1 + b1, ω⟫_ℝ = (2 * r2 / (1 + r2)) - (2 * r2 / (1 + r2)) *
        Real.cos ((θi + θj) / 2 - φk) * Real.cos ((θi - θj) / 2) := by
  intro θi θj φk a0 a1 b0 b1 ω r2
  have hden : (1 + r2) ≠ 0 := by positivity
  have ha0 : ⟪a0, ω⟫_ℝ = (1 + r2 * Real.cos (θi - φk)) / (1 + r2) := by
    simp only [a0, ω, polyPureEffectOdd, polyPureState, inner_vec3, r2, θi, φk]
    rw [Real.cos_sub]
    field_simp [hden]
    ring
  have hb0 : ⟪b0, ω⟫_ℝ = (1 + r2 * Real.cos (θj - φk)) / (1 + r2) := by
    simp only [b0, ω, polyPureEffectOdd, polyPureState, inner_vec3, r2, θj, φk]
    rw [Real.cos_sub]
    field_simp [hden]
    ring
  have hu : ⟪polyUnit, ω⟫_ℝ = 1 := by
    simp only [polyUnit, ω, polyPureState, inner_vec3]; ring
  set A : ℝ := (θi + θj) / 2 - φk
  set B : ℝ := (θi - θj) / 2
  have h1 : θi - φk = A + B := by simp [A, B]; ring
  have h2 : θj - φk = A - B := by simp [A, B]; ring
  have hcos_sum : Real.cos (θi - φk) + Real.cos (θj - φk) = 2 * Real.cos A * Real.cos B := by
    rw [h1, h2, Real.cos_add A B, Real.cos_sub A B]; ring
  have hcos_diff : Real.cos (θj - φk) - Real.cos (θi - φk) = 2 * Real.sin A * Real.sin B := by
    rw [h1, h2, Real.cos_add A B, Real.cos_sub A B]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_add_left, ha0, hb0]
    linear_combination (r2 / (1 + r2)) * hcos_sum
  · rw [inner_add_left, inner_sub_left, hu, ha0, hb0]
    linear_combination (r2 / (1 + r2)) * hcos_diff
  · rw [inner_add_left, inner_sub_left, hu, ha0, hb0]
    linear_combination -(r2 / (1 + r2)) * hcos_diff
  · rw [inner_add_left, inner_sub_left, inner_sub_left, hu, ha0, hb0]
    have hsplit : (1 - (1 + r2 * Real.cos (θi - φk)) / (1 + r2)) +
        (1 - (1 + r2 * Real.cos (θj - φk)) / (1 + r2)) =
        (2 * r2 / (1 + r2)) - (r2 / (1 + r2)) * (Real.cos (θi - φk) + Real.cos (θj - φk)) := by
      field_simp [hden]; ring
    rw [hsplit, hcos_sum]
    ring

/-- **Table 3 (exact outcome-pair sums for the disc `n = ∞`)**:
all four Table 3 identities hold identically. -/
theorem table3_disc_sums (θi θj φ : ℝ) :
    let a0 := discPureEffect θi
    let a1 := polyUnit - a0
    let b0 := discPureEffect θj
    let b1 := polyUnit - b0
    let ω := discPureState φ
    ⟪a0 + b0, ω⟫_ℝ = 1 + Real.cos ((θi + θj) / 2 - φ) * Real.cos ((θi - θj) / 2) ∧
    ⟪a1 + b0, ω⟫_ℝ = 1 + Real.sin ((θi + θj) / 2 - φ) * Real.sin ((θi - θj) / 2) ∧
    ⟪a0 + b1, ω⟫_ℝ = 1 - Real.sin ((θi + θj) / 2 - φ) * Real.sin ((θi - θj) / 2) ∧
    ⟪a1 + b1, ω⟫_ℝ = 1 - Real.cos ((θi + θj) / 2 - φ) * Real.cos ((θi - θj) / 2) := by
  intro a0 a1 b0 b1 ω
  have ha0 : ⟪a0, ω⟫_ℝ = (1 + Real.cos (θi - φ)) / 2 := by
    simp only [a0, ω, discPureEffect, discPureState, inner_vec3]; rw [Real.cos_sub]; ring
  have hb0 : ⟪b0, ω⟫_ℝ = (1 + Real.cos (θj - φ)) / 2 := by
    simp only [b0, ω, discPureEffect, discPureState, inner_vec3]; rw [Real.cos_sub]; ring
  have hu : ⟪polyUnit, ω⟫_ℝ = 1 := by
    simp only [polyUnit, ω, discPureState, inner_vec3]; ring
  set A : ℝ := (θi + θj) / 2 - φ
  set B : ℝ := (θi - θj) / 2
  have h1 : θi - φ = A + B := by simp [A, B]; ring
  have h2 : θj - φ = A - B := by simp [A, B]; ring
  have hcos_sum : Real.cos (θi - φ) + Real.cos (θj - φ) = 2 * Real.cos A * Real.cos B := by
    rw [h1, h2, Real.cos_add A B, Real.cos_sub A B]; ring
  have hcos_diff : Real.cos (θj - φ) - Real.cos (θi - φ) = 2 * Real.sin A * Real.sin B := by
    rw [h1, h2, Real.cos_add A B, Real.cos_sub A B]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [inner_add_left, ha0, hb0]; linarith
  · rw [inner_add_left, inner_sub_left, hu, ha0, hb0]; linarith
  · rw [inner_add_left, inner_sub_left, hu, ha0, hb0]; linarith
  · rw [inner_add_left, inner_sub_left, inner_sub_left, hu, ha0, hb0]; linarith

/-- **Eqs. (3.3.14)–(3.3.16) convex-hull lifting**:
if a pair of linear effects `a, b` satisfies `⟪a + b, ω_k⟫ ≤ γ` on every pure vertex `ω_k`,
then every convex combination `ω = ∑ k, w_k ω_k` satisfies `⟪a + b, ω⟫ ≤ γ`. -/
theorem convex_hull_sum_effect_le {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
    {ι : Type*} [Fintype ι] {v : ι → V} {w : ι → ℝ} {a b : V} {γ : ℝ}
    (hw0 : ∀ k, 0 ≤ w k) (hw1 : ∑ k, w k = 1)
    (hvert : ∀ k, ⟪a + b, v k⟫_ℝ ≤ γ) :
    ⟪a, ∑ k, w k • v k⟫_ℝ + ⟪b, ∑ k, w k • v k⟫_ℝ ≤ γ := by
  rw [← inner_add_left, inner_sum]
  calc
    ∑ k, ⟪a + b, w k • v k⟫_ℝ = ∑ k, w k * ⟪a + b, v k⟫_ℝ := by
      refine Finset.sum_congr rfl fun k _ => by rw [inner_smul_right]
    _ ≤ ∑ k, w k * γ := Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hvert k) (hw0 k)
    _ = γ := by rw [← Finset.sum_mul, hw1, one_mul]

/-- **Eq. (3.3.19) (`n ≡ 4 (mod 8)`, orthogonal measurements `θ_i - θ_j = π / 2`)**:
for `n = 8 m + 4` and `j = i - (2 m + 1)` (so `θ_i - θ_j = π / 2`), all four outcome-pair sums
on every vertex `ω_n^ext(k)` are bounded above by `1 + r_n² / √2`, and this exact maximum is
attained at the vertex `k* = i - (m + 1)` (`φ_{k*} = θ_i - π / 4`). -/
theorem eq3_3_19_mod8_eq4_gamma (m : ℕ) (i : ℤ) :
    let n : ℕ := 8 * m + 4
    let j : ℤ := i - (2 * (m : ℤ) + 1)
    let a0 := polyPureEffectEven n i
    let a1 := polyUnit - a0
    let b0 := polyPureEffectEven n j
    let b1 := polyUnit - b0
    let γ : ℝ := 1 + polyRadius n ^ 2 / Real.sqrt 2
    (∀ k : ℤ,
      ⟪a0 + b0, polyPureState n k⟫_ℝ ≤ γ ∧
      ⟪a1 + b0, polyPureState n k⟫_ℝ ≤ γ ∧
      ⟪a0 + b1, polyPureState n k⟫_ℝ ≤ γ ∧
      ⟪a1 + b1, polyPureState n k⟫_ℝ ≤ γ) ∧
    ⟪a0 + b0, polyPureState n (i - ((m : ℤ) + 1))⟫_ℝ = γ := by
  intro n j a0 a1 b0 b1 γ
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hdiff : ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ) -
      (2 * (j : ℝ) - 1) * Real.pi / (n : ℝ)) / 2 = Real.pi / 4 := by
    have hn_cast : (n : ℝ) = 8 * (m : ℝ) + 4 := by simp [n]
    have hj_cast : (j : ℝ) = (i : ℝ) - (2 * (m : ℝ) + 1) := by simp [j]
    rw [hj_cast, hn_cast]
    field_simp [show (8 * (m : ℝ) + 4 : ℝ) ≠ 0 by positivity]
    ring
  have hcos_pi4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linarith
  have hsin_pi4 : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linarith
  have hr2_nn : 0 ≤ polyRadius n ^ 2 := sq_nonneg _
  have hsqrt_pos : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨fun k => ?_, ?_⟩
  · have ht := table1_even_polygon_sums n i j k
    dsimp only at ht
    rw [hdiff, hcos_pi4, hsin_pi4] at ht
    have h1 := Real.cos_le_one (((2 * (i : ℝ) - 1) * Real.pi / ↑n +
      (2 * (j : ℝ) - 1) * Real.pi / ↑n) / 2 - 2 * Real.pi * ↑k / ↑n)
    have h2 := Real.neg_one_le_cos (((2 * (i : ℝ) - 1) * Real.pi / ↑n +
      (2 * (j : ℝ) - 1) * Real.pi / ↑n) / 2 - 2 * Real.pi * ↑k / ↑n)
    have h3 := Real.sin_le_one (((2 * (i : ℝ) - 1) * Real.pi / ↑n +
      (2 * (j : ℝ) - 1) * Real.pi / ↑n) / 2 - 2 * Real.pi * ↑k / ↑n)
    have h4 := Real.neg_one_le_sin (((2 * (i : ℝ) - 1) * Real.pi / ↑n +
      (2 * (j : ℝ) - 1) * Real.pi / ↑n) / 2 - 2 * Real.pi * ↑k / ↑n)
    have hcoeff_nn : 0 ≤ polyRadius n ^ 2 * (1 / Real.sqrt 2) := by positivity
    have hγ_eq : γ = 1 + polyRadius n ^ 2 * (1 / Real.sqrt 2) := by simp [γ]; ring
    rw [hγ_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ht.1]; nlinarith
    · rw [ht.2.1]; nlinarith
    · rw [ht.2.2.1]; nlinarith
    · rw [ht.2.2.2]; nlinarith
  · have ht := table1_even_polygon_sums n i j (i - ((m : ℤ) + 1))
    dsimp only at ht
    rw [hdiff, hcos_pi4] at ht
    have hzero : ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ) +
        (2 * (j : ℝ) - 1) * Real.pi / (n : ℝ)) / 2 -
        2 * Real.pi * ((i - ((m : ℤ) + 1) : ℤ) : ℝ) / (n : ℝ) = 0 := by
      have hn_cast : (n : ℝ) = 8 * (m : ℝ) + 4 := by simp [n]
      have hj_cast : (j : ℝ) = (i : ℝ) - (2 * (m : ℝ) + 1) := by simp [j]
      push_cast
      rw [hj_cast, hn_cast]
      field_simp [show (8 * (m : ℝ) + 4 : ℝ) ≠ 0 by positivity]
      ring
    rw [ht.1, hzero, Real.cos_zero, mul_one]
    simp [γ]; ring

/-- Helper trigonometric bound for odd multiples of `π / (2 d)`: for any `d ≥ 1` and `q : ℤ`,
`|cos ((2q + 1) π / (2 d))| ≤ cos (π / (2 d))`. -/
private lemma abs_cos_odd_mul_pi_div_even_le {d : ℕ} (hd : 1 ≤ d) (q : ℤ) :
    |Real.cos ((2 * (q : ℝ) + 1) * Real.pi / ((2 * d : ℕ) : ℝ))| ≤
      Real.cos (Real.pi / ((2 * d : ℕ) : ℝ)) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have h2d_pos : (0 : ℝ) < ((2 * d : ℕ) : ℝ) := by positivity
  let n : ℤ := 2 * (d : ℤ)
  let r : ℤ := (2 * q + 1) % n
  let t : ℤ := (2 * q + 1) / n
  have hn_pos : 0 < n := by omega
  have hdiv : 2 * q + 1 = n * t + r := (Int.mul_ediv_add_emod (2 * q + 1) n).symm
  have hr_ge0 : 0 ≤ r := Int.emod_nonneg (2 * q + 1) (by omega)
  have hr_lt : r < n := Int.emod_lt_of_pos (2 * q + 1) hn_pos
  have hr_ge1 : 1 ≤ r := by
    by_contra h
    have hr0 : r = 0 := by omega
    have heven : 2 * q + 1 = 2 * ((d : ℤ) * t) := by
      have : 2 * q + 1 = (2 * (d : ℤ)) * t + 0 := by simpa [n, hr0] using hdiv
      linarith
    omega
  have hr_le : r ≤ n - 1 := by omega
  have hangle : (2 * (q : ℝ) + 1) * Real.pi / ((2 * d : ℕ) : ℝ) =
      (r : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ) + (t : ℝ) * Real.pi := by
    have hdivR : (2 * (q : ℝ) + 1) = ((2 * d : ℕ) : ℝ) * (t : ℝ) + (r : ℝ) := by
      have : (2 * q + 1 : ℤ) = (2 * (d : ℤ)) * t + r := hdiv
      exact_mod_cast this
    rw [hdivR]
    field_simp [h2d_pos.ne']
    ring
  have habs_shift : |Real.cos ((r : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ) + (t : ℝ) * Real.pi)| =
      |Real.cos ((r : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ))| := by
    rw [Real.cos_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
  rw [hangle, habs_shift]
  have hpi_div_le : Real.pi / ((2 * d : ℕ) : ℝ) ≤ Real.pi / 2 := by
    have h2 : (2 : ℝ) ≤ ((2 * d : ℕ) : ℝ) := by exact_mod_cast (show 2 ≤ 2 * d by omega)
    rw [div_le_div_iff₀ h2d_pos (by norm_num : (0 : ℝ) < 2)]
    nlinarith [Real.pi_pos]
  by_cases hrd : r ≤ (d : ℤ)
  · have hθ_ge : Real.pi / ((2 * d : ℕ) : ℝ) ≤ (r : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ) := by
      have hr1R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr_ge1
      rw [div_le_div_iff₀ h2d_pos h2d_pos]
      nlinarith [mul_pos Real.pi_pos h2d_pos]
    have hθ_le : (r : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ) ≤ Real.pi / 2 := by
      have hrdR : (r : ℝ) ≤ (d : ℝ) := by exact_mod_cast hrd
      rw [div_le_div_iff₀ h2d_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast; nlinarith [Real.pi_pos]
    have hcos_nn : 0 ≤ Real.cos ((r : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos h2d_pos], hθ_le⟩
    rw [abs_of_nonneg hcos_nn]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le h2d_pos.le)
      (by linarith [Real.pi_pos]) hθ_ge
  · have hr_gt : (d : ℤ) < r := by omega
    let r' : ℤ := n - r
    have hr'_ge1 : 1 ≤ r' := by omega
    have hr'_le : r' ≤ (d : ℤ) := by omega
    have hsupp : (r : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ) =
        Real.pi - (r' : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ) := by
      have hr'R : (r' : ℝ) = ((2 * d : ℕ) : ℝ) - (r : ℝ) := by
        have : r' = 2 * (d : ℤ) - r := rfl
        exact_mod_cast this
      rw [hr'R]
      field_simp [h2d_pos.ne']
      ring
    rw [hsupp, Real.cos_pi_sub, abs_neg]
    have hθ_ge : Real.pi / ((2 * d : ℕ) : ℝ) ≤ (r' : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ) := by
      have hr1R : (1 : ℝ) ≤ (r' : ℝ) := by exact_mod_cast hr'_ge1
      rw [div_le_div_iff₀ h2d_pos h2d_pos]
      nlinarith [mul_pos Real.pi_pos h2d_pos]
    have hθ_le : (r' : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ) ≤ Real.pi / 2 := by
      have hrdR : (r' : ℝ) ≤ (d : ℝ) := by exact_mod_cast hr'_le
      rw [div_le_div_iff₀ h2d_pos (by norm_num : (0 : ℝ) < 2)]
      push_cast; nlinarith [Real.pi_pos]
    have hcos_nn : 0 ≤ Real.cos ((r' : ℝ) * Real.pi / ((2 * d : ℕ) : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos h2d_pos], hθ_le⟩
    rw [abs_of_nonneg hcos_nn]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (div_nonneg Real.pi_pos.le h2d_pos.le)
      (by linarith [Real.pi_pos]) hθ_ge

/-- **Eq. (3.3.20) (`n ≡ 0 (mod 8)`, orthogonal measurements `θ_i - θ_j = π / 2`)**:
for `n = 8 m` (`m ≥ 1`) and `j = i - 2 m` (so `θ_i - θ_j = π / 2`), all four outcome-pair sums
on every vertex `ω_n^ext(k)` are bounded above by `1 + 1 / √2`, and this exact maximum is
attained at the two adjacent vertices `k* = i - m` (`φ_{k*} = θ_i - π / 4 + π / n`) and
`k* = i - m - 1` (`φ_{k*} = θ_i - π / 4 - π / n`). -/
theorem eq3_3_20_mod8_eq0_gamma {m : ℕ} (hm : 1 ≤ m) (i : ℤ) :
    let n : ℕ := 8 * m
    let j : ℤ := i - 2 * (m : ℤ)
    let a0 := polyPureEffectEven n i
    let a1 := polyUnit - a0
    let b0 := polyPureEffectEven n j
    let b1 := polyUnit - b0
    let γ : ℝ := 1 + 1 / Real.sqrt 2
    (∀ k : ℤ,
      ⟪a0 + b0, polyPureState n k⟫_ℝ ≤ γ ∧
      ⟪a1 + b0, polyPureState n k⟫_ℝ ≤ γ ∧
      ⟪a0 + b1, polyPureState n k⟫_ℝ ≤ γ ∧
      ⟪a1 + b1, polyPureState n k⟫_ℝ ≤ γ) ∧
    ⟪a0 + b0, polyPureState n (i - (m : ℤ))⟫_ℝ = γ ∧
    ⟪a0 + b0, polyPureState n (i - (m : ℤ) - 1)⟫_ℝ = γ := by
  intro n j a0 a1 b0 b1 γ
  have hn3 : 3 ≤ n := by omega
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have hr2 := polyRadius_sq hn3
  have hcos_pos : 0 < Real.cos (Real.pi / (n : ℝ)) := by
    apply Real.cos_pos_of_mem_Ioo
    have hn3' : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have hlt : Real.pi / (n : ℝ) < Real.pi / 2 := by
      rw [div_lt_div_iff₀ hn_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith [Real.pi_pos]
    exact ⟨by linarith [Real.pi_pos, div_pos Real.pi_pos hn_pos], hlt⟩
  have hr2_cos : polyRadius n ^ 2 * Real.cos (Real.pi / (n : ℝ)) = 1 := by
    rw [hr2]; field_simp [hcos_pos.ne']
  have hdiff : ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ) -
      (2 * (j : ℝ) - 1) * Real.pi / (n : ℝ)) / 2 = Real.pi / 4 := by
    have hn_cast : (n : ℝ) = 8 * (m : ℝ) := by simp [n]
    have hj_cast : (j : ℝ) = (i : ℝ) - 2 * (m : ℝ) := by simp [j]
    rw [hj_cast, hn_cast]
    field_simp [show (8 * (m : ℝ) : ℝ) ≠ 0 by positivity]
    ring
  have hcos_pi4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linarith
  have hsin_pi4 : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linarith
  have hmid : ∀ k : ℤ,
      ((2 * (i : ℝ) - 1) * Real.pi / (n : ℝ) + (2 * (j : ℝ) - 1) * Real.pi / (n : ℝ)) / 2 -
        2 * Real.pi * (k : ℝ) / (n : ℝ) =
      (2 * ((i - (m : ℤ) - k - 1 : ℤ) : ℝ) + 1) * Real.pi / ((2 * (4 * m) : ℕ) : ℝ) := by
    intro k
    have hn_cast : (n : ℝ) = 8 * (m : ℝ) := by simp [n]
    have hj_cast : (j : ℝ) = (i : ℝ) - 2 * (m : ℝ) := by simp [j]
    push_cast
    rw [hj_cast, hn_cast]
    field_simp [show (8 * (m : ℝ) : ℝ) ≠ 0 by positivity]
    ring
  have h2_4m : ((2 * (4 * m) : ℕ) : ℝ) = (n : ℝ) := by simp [n]; ring
  have hcoeff_nn : 0 ≤ polyRadius n ^ 2 * (1 / Real.sqrt 2) := by positivity
  refine ⟨fun k => ?_, ?_, ?_⟩
  · have ht := table1_even_polygon_sums n i j k
    dsimp only at ht
    rw [hdiff, hcos_pi4, hsin_pi4, hmid k] at ht
    set q : ℤ := i - (m : ℤ) - k - 1
    have hcos_bd : |Real.cos ((2 * (q : ℝ) + 1) * Real.pi / ((2 * (4 * m) : ℕ) : ℝ))| ≤
        Real.cos (Real.pi / (n : ℝ)) := by
      rw [← h2_4m]
      exact abs_cos_odd_mul_pi_div_even_le (by omega) q
    have hsin_bd : |Real.sin ((2 * (q : ℝ) + 1) * Real.pi / ((2 * (4 * m) : ℕ) : ℝ))| ≤
        Real.cos (Real.pi / (n : ℝ)) := by
      have hsin_eq : Real.sin ((2 * (q : ℝ) + 1) * Real.pi / ((2 * (4 * m) : ℕ) : ℝ)) =
          Real.cos ((2 * ((2 * (m : ℤ) - q - 1 : ℤ) : ℝ) + 1) * Real.pi /
            ((2 * (4 * m) : ℕ) : ℝ)) := by
        rw [← Real.cos_pi_div_two_sub]
        congr 1
        push_cast
        field_simp [show (4 * (m : ℝ) : ℝ) ≠ 0 by positivity]
        ring
      rw [hsin_eq, ← h2_4m]
      exact abs_cos_odd_mul_pi_div_even_le (by omega) (2 * (m : ℤ) - q - 1)
    have hcos_pair := abs_le.mp hcos_bd
    have hsin_pair := abs_le.mp hsin_bd
    have hprod : polyRadius n ^ 2 * Real.cos (Real.pi / (n : ℝ)) * (1 / Real.sqrt 2) =
        1 / Real.sqrt 2 := by rw [hr2_cos, one_mul]
    have hγ_eq : γ = 1 + polyRadius n ^ 2 * Real.cos (Real.pi / (n : ℝ)) * (1 / Real.sqrt 2) := by
      simp [γ, hr2_cos]
    rw [hγ_eq]
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ht.1]; nlinarith
    · rw [ht.2.1]; nlinarith
    · rw [ht.2.2.1]; nlinarith
    · rw [ht.2.2.2]; nlinarith
  · have ht := table1_even_polygon_sums n i j (i - (m : ℤ))
    dsimp only at ht
    rw [hdiff, hcos_pi4, hmid (i - (m : ℤ))] at ht
    have harg : (2 * ((i - (m : ℤ) - (i - (m : ℤ)) - 1 : ℤ) : ℝ) + 1) * Real.pi /
        ((2 * (4 * m) : ℕ) : ℝ) = -(Real.pi / (n : ℝ)) := by
      rw [h2_4m]; push_cast; ring
    rw [ht.1, harg, Real.cos_neg]
    have : polyRadius n ^ 2 * Real.cos (Real.pi / (n : ℝ)) * (1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by
      rw [hr2_cos, one_mul]
    simp only [γ]; linarith
  · have ht := table1_even_polygon_sums n i j (i - (m : ℤ) - 1)
    dsimp only at ht
    rw [hdiff, hcos_pi4, hmid (i - (m : ℤ) - 1)] at ht
    have harg : (2 * ((i - (m : ℤ) - (i - (m : ℤ) - 1) - 1 : ℤ) : ℝ) + 1) * Real.pi /
        ((2 * (4 * m) : ℕ) : ℝ) = Real.pi / (n : ℝ) := by
      rw [h2_4m]; push_cast; ring
    rw [ht.1, harg]
    have : polyRadius n ^ 2 * Real.cos (Real.pi / (n : ℝ)) * (1 / Real.sqrt 2) = 1 / Real.sqrt 2 := by
      rw [hr2_cos, one_mul]
    simp only [γ]; linarith

/-- **Eq. (3.3.21) (Disc `n = ∞`, orthogonal measurements `θ_i - θ_j = π / 2`)**:
all four outcome-pair sums on every disc pure state `ω_∞^ext(φ)` are bounded above by
`1 + 1 / √2`, and this exact maximum is attained at `φ = θ_i - π / 4`. -/
theorem eq3_3_21_disc_gamma (θi : ℝ) :
    let θj : ℝ := θi - Real.pi / 2
    let a0 := discPureEffect θi
    let a1 := polyUnit - a0
    let b0 := discPureEffect θj
    let b1 := polyUnit - b0
    let γ : ℝ := 1 + 1 / Real.sqrt 2
    (∀ φ : ℝ,
      ⟪a0 + b0, discPureState φ⟫_ℝ ≤ γ ∧
      ⟪a1 + b0, discPureState φ⟫_ℝ ≤ γ ∧
      ⟪a0 + b1, discPureState φ⟫_ℝ ≤ γ ∧
      ⟪a1 + b1, discPureState φ⟫_ℝ ≤ γ) ∧
    ⟪a0 + b0, discPureState (θi - Real.pi / 4)⟫_ℝ = γ := by
  intro θj a0 a1 b0 b1 γ
  have hdiff : (θi - θj) / 2 = Real.pi / 4 := by simp [θj]; ring
  have hcos_pi4 : Real.cos (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linarith
  have hsin_pi4 : Real.sin (Real.pi / 4) = 1 / Real.sqrt 2 := by
    rw [Real.sin_pi_div_four]
    have hsq : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hne]; linarith
  have hpos : 0 ≤ 1 / Real.sqrt 2 := by positivity
  refine ⟨fun φ => ?_, ?_⟩
  · have ht := table3_disc_sums θi θj φ
    dsimp only at ht
    rw [hdiff, hcos_pi4, hsin_pi4] at ht
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [ht.1]; nlinarith [Real.cos_le_one ((θi + θj) / 2 - φ)]
    · rw [ht.2.1]; nlinarith [Real.sin_le_one ((θi + θj) / 2 - φ)]
    · rw [ht.2.2.1]; nlinarith [Real.neg_one_le_sin ((θi + θj) / 2 - φ)]
    · rw [ht.2.2.2]; nlinarith [Real.neg_one_le_cos ((θi + θj) / 2 - φ)]
  · have ht := table3_disc_sums θi θj (θi - Real.pi / 4)
    dsimp only at ht
    rw [hdiff, hcos_pi4] at ht
    have h0 : (θi + θj) / 2 - (θi - Real.pi / 4) = 0 := by simp [θj]; ring
    rw [ht.1, h0, Real.cos_zero, one_mul]

end RegularPolygonTheories

end QatlibQuantumInformation.Papers.GPTEUR20
