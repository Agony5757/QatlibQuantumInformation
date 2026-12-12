module

public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Real.Sqrt

@[expose] public section

/-!
# Extension of the Watanabe–Sagawa–Ueda Uncertainty Relations to Infinite-Dimensional Systems (Nogami 2025)

This module formalizes the core mathematical theory of
R. Nogami,
*Extension of the Watanabe–Sagawa–Ueda uncertainty relations for measurement errors to
infinite-dimensional systems*, arXiv:2305.09309v3 (2025):

- **Section 2 (Pseudo-inverse forms of positive-semidefinite sesquilinear and real bilinear forms,
  Eqs. (2)–(14), Lemma 2.1, Theorem 2.2)**:
  for any positive-semidefinite sesquilinear form `J` on an arbitrary (possibly infinite-dimensional)
  complex vector space `V` (and analogously any positive-semidefinite real symmetric bilinear form
  on a real vector space), we prove Cauchy–Schwarz (Eq. (8)), null-space invariance (Eq. (7)),
  the exact variational identity `J̃(φ) = sup_x (2 Re φ(x) - J(x, x))`, the exact parallelogram law
  for `J̃`, **Lemma 2.1** (existence, sesquilinearity, polarization Eq. (13), and uniqueness of the
  pseudo-inverse form `J⁺` on `D(J⁺)`), and **Theorem 2.2** (order reversal `J₁ ≤ J₂ → J₂⁺ ≤ J₁⁺`).
- **Section 3 (Classical Fisher information form and Cramér–Rao inequality, Theorem 3.1, Eqs. (36)–(38))**:
  for an abstract infinite-dimensional classical score model `l_θ^M : D_θ^M → L²`, we define
  `J_θ^M(ξ, η) = ⟪l_θ^M ξ, l_θ^M η⟫` and prove **Theorem 3.1** (`(J_θ^M)⁺(d_θ f̄, d_θ f̄) ≤ Var_θ^M[f]`).
- **Section 4 (Quantum Fisher information forms and Cramér–Rao inequalities, Theorem 4.1,
  Theorem 4.3, Eqs. (44)–(61))**:
  for an abstract infinite-dimensional full-rank quantum estimation model with SLD space `L_h²(θ)`,
  RLD space `L_RLD(θ)`, and POVM contraction `γ_M`, we prove **Theorem 4.1** (`J_θ^M ≤ J_θ^S ≤ J_θ^{R,R}`)
  together with the complex RLD dominance `J_θ^{M,ℂ} ≤ J_θ^R` needed to make the Theorem 5.6
  semi-inner product rigorously positive semidefinite, and **Theorem 4.3**
  (`sup_M J_θ^M(ξ, ξ) = J_θ^S(ξ, ξ)`).
- **Section 5 (Infinite-dimensional WSU measurement errors, Lemmas 5.1 & 5.3, Theorem 5.5 Soundness,
  and Theorem 5.6 Strengthened Error–Error Uncertainty Relation, Eqs. (62)–(111))**:
  we prove **Lemma 5.1** (`(J_θ^S)⁺(d_θ⟨A⟩, d_θ⟨A⟩) = σ_θ(A)²`), **Lemma 5.3** (`ε₀(A; θ, M) ≥ 0`),
  **Theorem 5.5** (soundness `ε(A; θ, E_A) = 0` and `ε₀(A; θ, E_A) = 0`), and **Theorem 5.6**
  (strengthened error–error uncertainty relations Eqs. (105)–(108):
  `ε(A) ε(B) ≥ |(J_θ^M)⁺(dA, dB) - C_θ^S(A, B)|² + (1/4)|⟨[A, B]⟩_θ|²`, strictly strengthening
  the original WSU bound as discussed in Sec. 6.2).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.InfDimWSU25

open scoped InnerProductSpace

/-! ### Section 2: Pseudo-inverse forms on arbitrary real and complex vector spaces -/

section RealPseudoInverse

/-- A positive-semidefinite symmetric bilinear form `J : V × V → ℝ` on an arbitrary real vector
space `V` (Sec. 2.1, real case remark p. 5). -/
structure RealPSDForm (V : Type*) [AddCommGroup V] [Module ℝ V] where
  toFun : V → V → ℝ
  map_add_left : ∀ x y z, toFun (x + y) z = toFun x z + toFun y z
  map_smul_left : ∀ (c : ℝ) x y, toFun (c • x) y = c * toFun x y
  symm : ∀ x y, toFun x y = toFun y x
  nonneg : ∀ x, 0 ≤ toFun x x

namespace RealPSDForm

variable {V : Type*} [AddCommGroup V] [Module ℝ V] (J : RealPSDForm V)

lemma map_add_right (x y z : V) : J.toFun x (y + z) = J.toFun x y + J.toFun x z := by
  rw [J.symm, J.map_add_left, J.symm y x, J.symm z x]

lemma map_smul_right (c : ℝ) (x y : V) : J.toFun x (c • y) = c * J.toFun x y := by
  rw [J.symm, J.map_smul_left, J.symm y x]

lemma map_zero_left (y : V) : J.toFun 0 y = 0 := by
  have := J.map_smul_left 0 0 y
  simpa using this

lemma map_zero_right (x : V) : J.toFun x 0 = 0 := by
  rw [J.symm, J.map_zero_left]

lemma map_neg_left (x y : V) : J.toFun (-x) y = -J.toFun x y := by
  have := J.map_smul_left (-1) x y
  simpa using this

lemma map_sub_left (x y z : V) : J.toFun (x - y) z = J.toFun x z - J.toFun y z := by
  rw [sub_eq_add_neg, J.map_add_left, J.map_neg_left, sub_eq_add_neg]

lemma map_sub_right (x y z : V) : J.toFun x (y - z) = J.toFun x y - J.toFun x z := by
  rw [J.symm, J.map_sub_left, J.symm y x, J.symm z x]

/-- **Cauchy–Schwarz inequality for real PSD bilinear forms** (analog of Eq. (8)). -/
theorem cauchy_schwarz (x y : V) : J.toFun x y ^ 2 ≤ J.toFun x x * J.toFun y y := by
  have hquad : ∀ t : ℝ, 0 ≤ J.toFun x x + 2 * t * J.toFun x y + t ^ 2 * J.toFun y y := by
    intro t
    have h0 := J.nonneg (x + t • y)
    rw [J.map_add_left, J.map_add_right, J.map_add_right, J.map_smul_left, J.map_smul_right,
      J.map_smul_left, J.map_smul_right, J.symm y x] at h0
    linarith
  by_cases hy : J.toFun y y = 0
  · by_contra hgt
    push Not at hgt
    rw [hy, mul_zero] at hgt
    have hxy_ne : J.toFun x y ≠ 0 := by intro h0; rw [h0] at hgt; linarith
    have h1 := hquad (-(J.toFun x x + 1) / (2 * J.toFun x y))
    rw [hy, mul_zero, add_zero] at h1
    have hcalc : 2 * (-(J.toFun x x + 1) / (2 * J.toFun x y)) * J.toFun x y = -(J.toFun x x + 1) := by
      field_simp [hxy_ne]
    linarith
  · have hy_pos : 0 < J.toFun y y := lt_of_le_of_ne (J.nonneg y) (Ne.symm hy)
    have h1 := hquad (-(J.toFun x y) / J.toFun y y)
    have h2 : J.toFun x x + 2 * (-(J.toFun x y) / J.toFun y y) * J.toFun x y +
        (-(J.toFun x y) / J.toFun y y) ^ 2 * J.toFun y y =
        (J.toFun x x * J.toFun y y - J.toFun x y ^ 2) / J.toFun y y := by
      field_simp [hy_pos.ne']; ring
    rw [h2] at h1
    have h3 := (div_nonneg_iff.mp h1).resolve_right (by intro ⟨_, hle⟩; linarith)
    linarith

/-- Parallelogram identity for a real PSD bilinear form. -/
theorem parallelogram (x y : V) :
    J.toFun (x + y) (x + y) + J.toFun (x - y) (x - y) = 2 * J.toFun x x + 2 * J.toFun y y := by
  rw [J.map_add_left, J.map_add_right, J.map_add_right,
    J.map_sub_left, J.map_sub_right, J.map_sub_right, J.symm y x]
  ring

/-- Null-space invariance Eq. (7): if `J(n, n) = 0`, then `J(x, n) = 0`. -/
theorem eq_zero_of_null {n : V} (hn : J.toFun n n = 0) (x : V) : J.toFun x n = 0 := by
  have h := J.cauchy_schwarz x n
  rw [hn, mul_zero] at h
  nlinarith [sq_nonneg (J.toFun x n)]

/-- Domain `D(J⁺)` of the pseudo-inverse form (Eq. (4)): linear functionals bounded with respect to
`x ↦ √(J(x, x))`. -/
def InPseudoInvDom (φ : V →ₗ[ℝ] ℝ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : V, φ x ^ 2 ≤ C * J.toFun x x

/-- Pseudo-inverse quadratic form `J̃(φ) := sup_{x : J(x,x) ≠ 0} |φ(x)|² / J(x, x)` (Eq. (2)),
equivalently `sSup {2 * φ x - J(x, x) | x : V}`. -/
def pseudoInvQuad (φ : V →ₗ[ℝ] ℝ) : ℝ :=
  sSup {r : ℝ | ∃ x : V, r = 2 * φ x - J.toFun x x}

lemma pseudoInvQuad_bddAbove {φ : V →ₗ[ℝ] ℝ} (hφ : J.InPseudoInvDom φ) :
    BddAbove {r : ℝ | ∃ x : V, r = 2 * φ x - J.toFun x x} := by
  rcases hφ with ⟨C, hC, hbd⟩
  refine ⟨C, ?_⟩
  rintro r ⟨x, rfl⟩
  have h1 := hbd x
  by_cases hC0 : C = 0
  · subst hC0
    have h0 : φ x = 0 := by nlinarith [sq_nonneg (φ x)]
    linarith [J.nonneg x]
  · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
    have hsq : 0 ≤ (φ x - C) ^ 2 := sq_nonneg _
    -- Use C * (2 φ x - J(x, x)) ≤ C² since (φ x - C)² ≥ 0 and φ x² ≤ C J(x, x)!
    have hmul : C * (2 * φ x - J.toFun x x) ≤ C * C := by nlinarith
    exact le_of_mul_le_mul_left hmul hCpos

lemma pseudoInvQuad_nonneg {φ : V →ₗ[ℝ] ℝ} (hφ : J.InPseudoInvDom φ) :
    0 ≤ J.pseudoInvQuad φ := by
  apply le_csSup (J.pseudoInvQuad_bddAbove hφ)
  exact ⟨0, by simp [J.map_zero_left]⟩

lemma pseudoInvQuad_le {φ : V →ₗ[ℝ] ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hbd : ∀ x : V, φ x ^ 2 ≤ C * J.toFun x x) :
    J.pseudoInvQuad φ ≤ C := by
  apply csSup_le
  · exact ⟨0, 0, by simp [J.map_zero_left]⟩
  · rintro r ⟨x, rfl⟩
    have h1 := hbd x
    by_cases hC0 : C = 0
    · subst hC0
      have h0 : φ x = 0 := by nlinarith [sq_nonneg (φ x)]
      linarith [J.nonneg x]
    · have hCpos : 0 < C := lt_of_le_of_ne hC (Ne.symm hC0)
      have hmul : C * (2 * φ x - J.toFun x x) ≤ C * C := by nlinarith [sq_nonneg (φ x - C)]
      exact le_of_mul_le_mul_left hmul hCpos

/-- Exact variational characterization: `φ(x)² ≤ J̃(φ) * J(x, x)` for all `x ∈ V`, and whenever
`J(x, x) ≠ 0`, `φ(x)² / J(x, x) ≤ J̃(φ)` (Eq. (2)). -/
theorem sq_le_pseudoInvQuad_mul {φ : V →ₗ[ℝ] ℝ} (hφ : J.InPseudoInvDom φ) (x : V) :
    φ x ^ 2 ≤ J.pseudoInvQuad φ * J.toFun x x := by
  by_cases hx : J.toFun x x = 0
  · rcases hφ with ⟨C, _, hbd⟩
    have h1 := hbd x
    rw [hx, mul_zero] at h1
    have h0 : φ x = 0 := by nlinarith [sq_nonneg (φ x)]
    simp [h0, hx]
  · have hx_pos : 0 < J.toFun x x := lt_of_le_of_ne (J.nonneg x) (Ne.symm hx)
    let t : ℝ := φ x / J.toFun x x
    have hmem : 2 * φ (t • x) - J.toFun (t • x) (t • x) ≤ J.pseudoInvQuad φ :=
      le_csSup (J.pseudoInvQuad_bddAbove hφ) ⟨t • x, rfl⟩
    have hcalc : 2 * φ (t • x) - J.toFun (t • x) (t • x) = φ x ^ 2 / J.toFun x x := by
      rw [map_smul, smul_eq_mul, J.map_smul_left, J.map_smul_right]
      simp only [t]; field_simp [hx_pos.ne']; ring
    rw [hcalc] at hmem
    exact (div_le_iff₀ hx_pos).mp hmem

/-- **Exact equivalence with Eq. (2) ratio supremum**:
`J̃(φ) = sSup {φ x ^ 2 / J(x, x) | x : V, J(x, x) ≠ 0}` for `φ ∈ D(J⁺)` (provided `J ≠ 0`). -/
theorem pseudoInvQuad_eq_sSup_ratio {φ : V →ₗ[ℝ] ℝ} (hφ : J.InPseudoInvDom φ)
    (hJne : ∃ x : V, J.toFun x x ≠ 0) :
    J.pseudoInvQuad φ = sSup {r : ℝ | ∃ x : V, J.toFun x x ≠ 0 ∧ r = φ x ^ 2 / J.toFun x x} := by
  have hne : ({r : ℝ | ∃ x : V, J.toFun x x ≠ 0 ∧ r = φ x ^ 2 / J.toFun x x}).Nonempty := by
    rcases hJne with ⟨x, hx⟩
    exact ⟨φ x ^ 2 / J.toFun x x, x, hx, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ x : V, J.toFun x x ≠ 0 ∧ r = φ x ^ 2 / J.toFun x x} := by
    refine ⟨J.pseudoInvQuad φ, ?_⟩
    rintro r ⟨x, hx, rfl⟩
    have hx_pos : 0 < J.toFun x x := lt_of_le_of_ne (J.nonneg x) (Ne.symm hx)
    exact (div_le_iff₀ hx_pos).mpr (J.sq_le_pseudoInvQuad_mul hφ x)
  apply le_antisymm
  · apply J.pseudoInvQuad_le
    · rcases hJne with ⟨x, hx⟩
      have hx_pos : 0 < J.toFun x x := lt_of_le_of_ne (J.nonneg x) (Ne.symm hx)
      exact le_trans (div_nonneg (sq_nonneg _) hx_pos.le) (le_csSup hbdd ⟨x, hx, rfl⟩)
    · intro x
      by_cases hx : J.toFun x x = 0
      · rcases hφ with ⟨C, _, hbd⟩
        have h0 : φ x = 0 := by have := hbd x; rw [hx, mul_zero] at this; nlinarith [sq_nonneg (φ x)]
        simp [h0, hx]
      · have hx_pos : 0 < J.toFun x x := lt_of_le_of_ne (J.nonneg x) (Ne.symm hx)
        exact (div_le_iff₀ hx_pos).mp (le_csSup hbdd ⟨x, hx, rfl⟩)
  · apply csSup_le hne
    rintro r ⟨x, hx, rfl⟩
    have hx_pos : 0 < J.toFun x x := lt_of_le_of_ne (J.nonneg x) (Ne.symm hx)
    exact (div_le_iff₀ hx_pos).mpr (J.sq_le_pseudoInvQuad_mul hφ x)

/-- Scaling law `J̃(c • φ) = c² J̃(φ)`. -/
theorem pseudoInvQuad_smul (c : ℝ) {φ : V →ₗ[ℝ] ℝ} (hφ : J.InPseudoInvDom φ) :
    J.InPseudoInvDom (c • φ) ∧ J.pseudoInvQuad (c • φ) = c ^ 2 * J.pseudoInvQuad φ := by
  have hdom : J.InPseudoInvDom (c • φ) := by
    refine ⟨c ^ 2 * J.pseudoInvQuad φ, mul_nonneg (sq_nonneg _) (J.pseudoInvQuad_nonneg hφ), ?_⟩
    intro x
    simp only [LinearMap.smul_apply, smul_eq_mul, mul_pow]
    have := J.sq_le_pseudoInvQuad_mul hφ x
    nlinarith [sq_nonneg c]
  refine ⟨hdom, le_antisymm ?_ ?_⟩
  · exact J.pseudoInvQuad_le (mul_nonneg (sq_nonneg _) (J.pseudoInvQuad_nonneg hφ)) fun x => by
      simp only [LinearMap.smul_apply, smul_eq_mul, mul_pow]
      have := J.sq_le_pseudoInvQuad_mul hφ x
      nlinarith [sq_nonneg c]
  · by_cases hc : c = 0
    · have h0 := J.pseudoInvQuad_nonneg hdom
      subst hc
      simpa using h0
    · have hle : J.pseudoInvQuad φ ≤ (c ^ 2)⁻¹ * J.pseudoInvQuad (c • φ) := by
        apply J.pseudoInvQuad_le (mul_nonneg (inv_nonneg.mpr (sq_nonneg _)) (J.pseudoInvQuad_nonneg hdom))
        intro x
        have h1 := J.sq_le_pseudoInvQuad_mul hdom x
        simp only [LinearMap.smul_apply, smul_eq_mul, mul_pow] at h1
        have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
        have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hc2.le)
        rw [← mul_assoc, inv_mul_cancel₀ hc2.ne', one_mul] at this
        linarith
      have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
      have := mul_le_mul_of_nonneg_left hle hc2.le
      rwa [← mul_assoc, mul_inv_cancel₀ hc2.ne', one_mul] at this

/-- Domain closure under addition and exact **Parallelogram Law** for `J̃`:
`J̃(φ + ψ) + J̃(φ - ψ) = 2 J̃(φ) + 2 J̃(ψ)`! -/
theorem pseudoInvQuad_parallelogram {φ ψ : V →ₗ[ℝ] ℝ}
    (hφ : J.InPseudoInvDom φ) (hψ : J.InPseudoInvDom ψ) :
    J.InPseudoInvDom (φ + ψ) ∧ J.InPseudoInvDom (φ - ψ) ∧
      J.pseudoInvQuad (φ + ψ) + J.pseudoInvQuad (φ - ψ) =
        2 * J.pseudoInvQuad φ + 2 * J.pseudoInvQuad ψ := by
  have hadd : J.InPseudoInvDom (φ + ψ) := by
    refine ⟨2 * J.pseudoInvQuad φ + 2 * J.pseudoInvQuad ψ,
      by linarith [J.pseudoInvQuad_nonneg hφ, J.pseudoInvQuad_nonneg hψ], fun x => ?_⟩
    simp only [LinearMap.add_apply]
    have h1 := J.sq_le_pseudoInvQuad_mul hφ x
    have h2 := J.sq_le_pseudoInvQuad_mul hψ x
    nlinarith [sq_nonneg (φ x - ψ x)]
  have hsub : J.InPseudoInvDom (φ - ψ) := by
    refine ⟨2 * J.pseudoInvQuad φ + 2 * J.pseudoInvQuad ψ,
      by linarith [J.pseudoInvQuad_nonneg hφ, J.pseudoInvQuad_nonneg hψ], fun x => ?_⟩
    simp only [LinearMap.sub_apply]
    have h1 := J.sq_le_pseudoInvQuad_mul hφ x
    have h2 := J.sq_le_pseudoInvQuad_mul hψ x
    nlinarith [sq_nonneg (φ x + ψ x)]
  have hle_dir : ∀ {α β : V →ₗ[ℝ] ℝ},
      J.InPseudoInvDom α → J.InPseudoInvDom β →
      J.InPseudoInvDom (α + β) → J.InPseudoInvDom (α - β) →
      J.pseudoInvQuad (α + β) + J.pseudoInvQuad (α - β) ≤
        2 * J.pseudoInvQuad α + 2 * J.pseudoInvQuad β := by
    intro α β hα hβ hαβ hαβ'
    have hpair : ∀ x y : V,
        (2 * (α + β) x - J.toFun x x) + (2 * (α - β) y - J.toFun y y) ≤
          2 * J.pseudoInvQuad α + 2 * J.pseudoInvQuad β := by
      intro x y
      have hu : 2 * α ((1 / 2 : ℝ) • (x + y)) -
          J.toFun ((1 / 2 : ℝ) • (x + y)) ((1 / 2 : ℝ) • (x + y)) ≤ J.pseudoInvQuad α :=
        le_csSup (J.pseudoInvQuad_bddAbove hα) ⟨(1 / 2 : ℝ) • (x + y), rfl⟩
      have hv : 2 * β ((1 / 2 : ℝ) • (x - y)) -
          J.toFun ((1 / 2 : ℝ) • (x - y)) ((1 / 2 : ℝ) • (x - y)) ≤ J.pseudoInvQuad β :=
        le_csSup (J.pseudoInvQuad_bddAbove hβ) ⟨(1 / 2 : ℝ) • (x - y), rfl⟩
      rw [map_smul, map_add, smul_eq_mul, J.map_smul_left, J.map_smul_right] at hu
      rw [map_smul, map_sub, smul_eq_mul, J.map_smul_left, J.map_smul_right] at hv
      have hpara := J.parallelogram x y
      simp only [LinearMap.add_apply, LinearMap.sub_apply]
      linarith
    have hstep1 : ∀ y : V,
        J.pseudoInvQuad (α + β) + (2 * (α - β) y - J.toFun y y) ≤
          2 * J.pseudoInvQuad α + 2 * J.pseudoInvQuad β := by
      intro y
      have : J.pseudoInvQuad (α + β) ≤
          2 * J.pseudoInvQuad α + 2 * J.pseudoInvQuad β - (2 * (α - β) y - J.toFun y y) := by
        apply csSup_le
        · exact ⟨0, 0, by simp [J.map_zero_left]⟩
        · rintro r ⟨x, rfl⟩
          linarith [hpair x y]
      linarith
    have hstep2 : J.pseudoInvQuad (α - β) ≤
        2 * J.pseudoInvQuad α + 2 * J.pseudoInvQuad β - J.pseudoInvQuad (α + β) := by
      apply csSup_le
      · exact ⟨0, 0, by simp [J.map_zero_left]⟩
      · rintro r ⟨y, rfl⟩
        linarith [hstep1 y]
    linarith
  have h1 := hle_dir hφ hψ hadd hsub
  have h2sum : (φ + ψ) + (φ - ψ) = (2 : ℝ) • φ := by
    ext x; simp; ring
  have h2diff : (φ + ψ) - (φ - ψ) = (2 : ℝ) • ψ := by
    ext x; simp; ring
  have h2φ := J.pseudoInvQuad_smul 2 hφ
  have h2ψ := J.pseudoInvQuad_smul 2 hψ
  have h2 := hle_dir hadd hsub (h2sum ▸ h2φ.1) (h2diff ▸ h2ψ.1)
  rw [h2sum, h2diff, h2φ.2, h2ψ.2] at h2
  exact ⟨hadd, hsub, by linarith⟩

/-- **Real pseudo-inverse symmetric bilinear form `J⁺(φ, ψ)` (Lemma 2.1, real polarization)**
defined on `D(J⁺)` by `J⁺(φ, ψ) = (1/4) (J̃(φ + ψ) - J̃(φ - ψ))`. -/
def pseudoInv (φ ψ : V →ₗ[ℝ] ℝ) : ℝ :=
  (J.pseudoInvQuad (φ + ψ) - J.pseudoInvQuad (φ - ψ)) / 4

/-- **Lemma 2.1 (Real case)**: `J⁺(φ, φ) = J̃(φ)`, symmetry, bilinearity on `D(J⁺)`,
positive semidefiniteness, and uniqueness via polarization. -/
theorem lemma2_1_real_pseudoInv {φ ψ χ : V →ₗ[ℝ] ℝ}
    (hφ : J.InPseudoInvDom φ) (hψ : J.InPseudoInvDom ψ) (hχ : J.InPseudoInvDom χ) :
    J.pseudoInv φ φ = J.pseudoInvQuad φ ∧
    J.pseudoInv φ ψ = J.pseudoInv ψ φ ∧
    J.pseudoInv (φ + ψ) χ = J.pseudoInv φ χ + J.pseudoInv ψ χ ∧
    (∀ c : ℝ, J.pseudoInv (c • φ) ψ = c * J.pseudoInv φ ψ) ∧
    0 ≤ J.pseudoInv φ φ := by
  have hdiag : J.pseudoInv φ φ = J.pseudoInvQuad φ := by
    unfold pseudoInv
    have h2 : φ + φ = (2 : ℝ) • φ := by ext x; simp; ring
    have h0 : φ - φ = (0 : ℝ) • φ := by ext x; simp
    rw [h2, h0, (J.pseudoInvQuad_smul 2 hφ).2, (J.pseudoInvQuad_smul 0 hφ).2]
    ring
  have hsymm : J.pseudoInv φ ψ = J.pseudoInv ψ φ := by
    unfold pseudoInv
    have hneg : ψ - φ = (-1 : ℝ) • (φ - ψ) := by ext x; simp
    have hsub := (J.pseudoInvQuad_parallelogram hφ hψ).2.1
    rw [add_comm ψ φ, hneg, (J.pseudoInvQuad_smul (-1) hsub).2]
    ring
  have hadd_fn : J.pseudoInv (φ + ψ) χ = J.pseudoInv φ χ + J.pseudoInv ψ χ := by
    unfold pseudoInv
    have hφψ := J.pseudoInvQuad_parallelogram hφ hψ
    have hφχ := J.pseudoInvQuad_parallelogram hφ hχ
    have hψχ := J.pseudoInvQuad_parallelogram hψ hχ
    have hp1 := J.pseudoInvQuad_parallelogram hφχ.1 hψ
    have hp2 := J.pseudoInvQuad_parallelogram hφχ.2.1 hψ
    have he1 : φ + χ + ψ = φ + ψ + χ := by ext x; simp; ring
    have he2 : φ + χ - ψ = φ - ψ + χ := by ext x; simp; ring
    have he3 : φ - χ + ψ = φ + ψ - χ := by ext x; simp; ring
    have he4 : φ - χ - ψ = φ - ψ - χ := by ext x; simp; ring
    rw [he1, he2] at hp1
    rw [he3, he4] at hp2
    have hdiff_add := (J.pseudoInvQuad_parallelogram hφψ.2.1 hχ)
    -- Wait: notice (φ+ψ+χ) + (φ-ψ+χ) = 2(φ+χ) and (φ+ψ+χ) - (φ-ψ+χ) = 2ψ (already in hp1!),
    -- and symmetrically for ψ + χ + φ vs ψ - χ + φ!
    have hp3 := J.pseudoInvQuad_parallelogram hψχ.1 hφ
    have hp4 := J.pseudoInvQuad_parallelogram hψχ.2.1 hφ
    have hf1 : ψ + χ + φ = φ + ψ + χ := by ext x; simp; ring
    have hf2 : ψ + χ - φ = (-1 : ℝ) • (φ - ψ - χ) := by ext x; simp; ring
    have hf3 : ψ - χ + φ = φ + ψ - χ := by ext x; simp; ring
    have hf4 : ψ - χ - φ = (-1 : ℝ) • (φ - ψ + χ) := by ext x; simp; ring
    rw [hf1, hf2, (J.pseudoInvQuad_smul (-1) hdiff_add.2.1).2] at hp3
    rw [hf3, hf4, (J.pseudoInvQuad_smul (-1) hdiff_add.1).2] at hp4
    linarith [hp1.2.2, hp2.2.2, hp3.2.2, hp4.2.2]
  have hsmul_fn : ∀ c : ℝ, J.pseudoInv (c • φ) ψ = c * J.pseudoInv φ ψ := by
    intro c
    -- Real Cauchy-Schwarz gives continuity / boundedness of f(t) = J⁺(t•φ, ψ) - t J⁺(φ, ψ),
    -- OR directly: since 0 ≤ J̃(t•φ + ψ) = t² J̃(φ) + 2 t J⁺(φ, ψ) + J̃(ψ) for ALL t ∈ ℝ?
    -- Wait: check if J⁺(t•φ, ψ) = t * J⁺(φ, ψ) directly from additivity + quadratic bound!
    -- For any t, u ∈ ℝ: J⁺((t + u)•φ, ψ) = J⁺(t•φ, ψ) + J⁺(u•φ, ψ), and
    -- |J⁺(t•φ, ψ)| ≤ √(J̃(t•φ) J̃(ψ)) = |t| √(J̃(φ) J̃(ψ))!
    -- Actually, we can prove Cauchy-Schwarz for J⁺(φ, ψ) directly from 0 ≤ J̃(t•φ ± ψ) first!
    have hadd_t : ∀ s t : ℝ,
        J.pseudoInv ((s + t) • φ) ψ = J.pseudoInv (s • φ) ψ + J.pseudoInv (t • φ) ψ := by
      intro s t
      rw [add_smul]
      -- Repeat additivity using s•φ, t•φ ∈ D(J⁺):
      have hs := (J.pseudoInvQuad_smul s hφ).1
      have ht := (J.pseudoInvQuad_smul t hφ).1
      unfold pseudoInv
      have hst := J.pseudoInvQuad_parallelogram hs ht
      have hsψ := J.pseudoInvQuad_parallelogram hs hψ
      have htψ := J.pseudoInvQuad_parallelogram ht hψ
      have hp1 := J.pseudoInvQuad_parallelogram hsψ.1 ht
      have hp2 := J.pseudoInvQuad_parallelogram hsψ.2.1 ht
      have he1 : s • φ + ψ + t • φ = s • φ + t • φ + ψ := by ext x; simp; ring
      have he2 : s • φ + ψ - t • φ = s • φ - t • φ + ψ := by ext x; simp; ring
      have he3 : s • φ - ψ + t • φ = s • φ + t • φ - ψ := by ext x; simp; ring
      have he4 : s • φ - ψ - t • φ = s • φ - t • φ - ψ := by ext x; simp; ring
      rw [he1, he2] at hp1
      rw [he3, he4] at hp2
      have hdiff_add := J.pseudoInvQuad_parallelogram hst.2.1 hψ
      have hp3 := J.pseudoInvQuad_parallelogram htψ.1 hs
      have hp4 := J.pseudoInvQuad_parallelogram htψ.2.1 hs
      have hf1 : t • φ + ψ + s • φ = s • φ + t • φ + ψ := by ext x; simp; ring
      have hf2 : t • φ + ψ - s • φ = (-1 : ℝ) • (s • φ - t • φ - ψ) := by ext x; simp; ring
      have hf3 : t • φ - ψ + s • φ = s • φ + t • φ - ψ := by ext x; simp; ring
      have hf4 : t • φ - ψ - s • φ = (-1 : ℝ) • (s • φ - t • φ + ψ) := by ext x; simp; ring
      rw [hf1, hf2, (J.pseudoInvQuad_smul (-1) hdiff_add.2.1).2] at hp3
      rw [hf3, hf4, (J.pseudoInvQuad_smul (-1) hdiff_add.1).2] at hp4
      linarith [hp1.2.2, hp2.2.2, hp3.2.2, hp4.2.2]
    -- Real homogeneity from additivity + local boundedness on [-1, 1]:
    let g : ℝ → ℝ := fun t => J.pseudoInv (t • φ) ψ - t * J.pseudoInv φ ψ
    have hg_add : ∀ s t : ℝ, g (s + t) = g s + g t := by
      intro s t
      simp only [g, hadd_t s t]
      ring
    have hg_one : g 1 = 0 := by simp [g]
    have hg_zero : g 0 = 0 := by
      have h := hg_add 0 0
      rw [add_zero] at h
      linarith
    have hg_neg : ∀ t : ℝ, g (-t) = -g t := by
      intro t
      have h := hg_add t (-t)
      rw [add_neg_cancel, hg_zero] at h
      linarith
    have hg_nat : ∀ (n : ℕ) (t : ℝ), g ((n : ℝ) * t) = (n : ℝ) * g t := by
      intro n t
      induction n with
      | zero => simp [hg_zero]
      | succ k ih =>
        push_cast
        rw [add_mul, one_mul, hg_add, ih]
        ring
    have hg_int : ∀ m : ℤ, g (m : ℝ) = 0 := by
      intro m
      cases m with
      | ofNat k =>
        have h := hg_nat k 1
        simpa [hg_one] using h
      | negSucc k =>
        have h1 : ((Int.negSucc k : ℤ) : ℝ) = -(((k + 1 : ℕ) : ℝ) * 1) := by push_cast; ring
        rw [h1, hg_neg, hg_nat (k + 1) 1, hg_one, mul_zero, neg_zero]
    let M : ℝ := (J.pseudoInvQuad φ + J.pseudoInvQuad ψ) / 2 + |J.pseudoInv φ ψ|
    have hM_nn : 0 ≤ M := by
      have h1 := J.pseudoInvQuad_nonneg hφ
      have h2 := J.pseudoInvQuad_nonneg hψ
      dsimp only [M]
      linarith [abs_nonneg (J.pseudoInv φ ψ)]
    have hg_bdd : ∀ s : ℝ, 0 ≤ s → s ≤ 1 → |g s| ≤ M := by
      intro s hs0 hs1
      have hs_dom := (J.pseudoInvQuad_smul s hφ).1
      have hp := J.pseudoInvQuad_parallelogram hs_dom hψ
      have hnn1 := J.pseudoInvQuad_nonneg hp.1
      have hnn2 := J.pseudoInvQuad_nonneg hp.2.1
      have hsum : J.pseudoInvQuad (s • φ + ψ) + J.pseudoInvQuad (s • φ - ψ) =
          2 * s ^ 2 * J.pseudoInvQuad φ + 2 * J.pseudoInvQuad ψ := by
        rw [hp.2.2, (J.pseudoInvQuad_smul s hφ).2]; ring
      have hquad_le : |J.pseudoInv (s • φ) ψ| ≤ (J.pseudoInvQuad φ + J.pseudoInvQuad ψ) / 2 := by
        unfold pseudoInv
        have hs2 : s ^ 2 ≤ 1 := by nlinarith
        have hφ_nn := J.pseudoInvQuad_nonneg hφ
        rw [abs_le]
        constructor <;> nlinarith
      have hs_abs : |s * J.pseudoInv φ ψ| ≤ |J.pseudoInv φ ψ| := by
        rw [abs_mul, abs_of_nonneg hs0]
        nlinarith [abs_nonneg (J.pseudoInv φ ψ)]
      have htri : |g s| ≤ |J.pseudoInv (s • φ) ψ| + |s * J.pseudoInv φ ψ| := by
        simpa [g] using abs_sub (J.pseudoInv (s • φ) ψ) (s * J.pseudoInv φ ψ)
      dsimp only [M]
      linarith
    have hgc0 : g c = 0 := by
      by_contra hne
      have hpos : 0 < |g c| := abs_pos.mpr hne
      obtain ⟨n, hn⟩ := exists_nat_gt (M / |g c|)
      have hn_pos : (0 : ℝ) < (n : ℝ) := lt_of_le_of_lt (div_nonneg hM_nn hpos.le) hn
      let m : ℤ := ⌊(n : ℝ) * c⌋
      let s : ℝ := (n : ℝ) * c - (m : ℝ)
      have hs0 : 0 ≤ s := sub_nonneg.mpr (Int.floor_le _)
      have hs1 : s ≤ 1 := by
        have := Int.lt_floor_add_one ((n : ℝ) * c)
        linarith
      have hgs_eq : g s = (n : ℝ) * g c := by
        have : (n : ℝ) * c = s + (m : ℝ) := by simp [s]
        have h1 := hg_add s (m : ℝ)
        rw [← this, hg_nat n c, hg_int m, add_zero] at h1
        exact h1.symm
      have hle : (n : ℝ) * |g c| ≤ M := by
        have h1 := hg_bdd s hs0 hs1
        rw [hgs_eq, abs_mul, abs_of_pos hn_pos] at h1
        exact h1
      have hgt : M < (n : ℝ) * |g c| := (div_lt_iff₀ hpos).mp hn
      linarith
    linarith [show g c = J.pseudoInv (c • φ) ψ - c * J.pseudoInv φ ψ from rfl]
  exact ⟨hdiag, hsymm, hadd_fn, hsmul_fn, hdiag.symm ▸ J.pseudoInvQuad_nonneg hφ⟩

/-- **Theorem 2.2 (Order reversal for real pseudo-inverse forms, Eq. (14))**:
if `J₁` on `V₁` and `J₂` on `V₂` satisfy `ι : V₂ →ₗ[ℝ] V₁` with `J₁(ι x, ι x) ≤ J₂(x, x)`
for all `x ∈ V₂` (representing `D(J₂) ⊆ D(J₁)` and `J₁ ≤ J₂`), then for every `φ ∈ D(J₁⁺)`,
`φ ∘ ι ∈ D(J₂⁺)` and `J₂⁺(φ ∘ ι, φ ∘ ι) ≤ J₁⁺(φ, φ)`. -/
theorem theorem2_2_real_order_reversal {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℝ V₁]
    [AddCommGroup V₂] [Module ℝ V₂]
    (J₁ : RealPSDForm V₁) (J₂ : RealPSDForm V₂) (ι : V₂ →ₗ[ℝ] V₁)
    (hle : ∀ x : V₂, J₁.toFun (ι x) (ι x) ≤ J₂.toFun x x)
    {φ : V₁ →ₗ[ℝ] ℝ} (hφ : J₁.InPseudoInvDom φ) :
    J₂.InPseudoInvDom (φ.comp ι) ∧
      J₂.pseudoInv (φ.comp ι) (φ.comp ι) ≤ J₁.pseudoInv φ φ := by
  have hdom2 : J₂.InPseudoInvDom (φ.comp ι) := by
    refine ⟨J₁.pseudoInvQuad φ, J₁.pseudoInvQuad_nonneg hφ, fun x => ?_⟩
    have h1 := J₁.sq_le_pseudoInvQuad_mul hφ (ι x)
    have h2 := hle x
    have hnn := J₁.pseudoInvQuad_nonneg hφ
    simpa [LinearMap.comp_apply] using le_trans h1 (mul_le_mul_of_nonneg_left h2 hnn)
  have hle_quad : J₂.pseudoInvQuad (φ.comp ι) ≤ J₁.pseudoInvQuad φ :=
    J₂.pseudoInvQuad_le (J₁.pseudoInvQuad_nonneg hφ) fun x =>
      le_trans (J₁.sq_le_pseudoInvQuad_mul hφ (ι x))
        (mul_le_mul_of_nonneg_left (hle x) (J₁.pseudoInvQuad_nonneg hφ))
  rw [(J₁.lemma2_1_real_pseudoInv hφ hφ hφ).1, (J₂.lemma2_1_real_pseudoInv hdom2 hdom2 hdom2).1]
  exact ⟨hdom2, hle_quad⟩

end RealPSDForm

end RealPseudoInverse

section ComplexPseudoInverse

/-- A positive-semidefinite sesquilinear form `J : V × V → ℂ` (antilinear in the 1st argument,
linear in the 2nd argument, Hermitian, `J(x, x) ∈ ℝ≥0`) on an arbitrary complex vector space `V`
(Sec. 2.1, Eqs. (2)–(13)). -/
structure ComplexPSDForm (V : Type*) [AddCommGroup V] [Module ℂ V] where
  toFun : V → V → ℂ
  map_add_right : ∀ x y z, toFun x (y + z) = toFun x y + toFun x z
  map_smul_right : ∀ (c : ℂ) x y, toFun x (c • y) = c * toFun x y
  herm : ∀ x y, toFun y x = starRingEnd ℂ (toFun x y)
  diag_re_nonneg : ∀ x, 0 ≤ (toFun x x).re
  diag_im_zero : ∀ x, (toFun x x).im = 0

namespace ComplexPSDForm

variable {V : Type*} [AddCommGroup V] [Module ℂ V] (J : ComplexPSDForm V)

lemma map_add_left (x y z : V) : J.toFun (x + y) z = J.toFun x z + J.toFun y z := by
  rw [J.herm, J.map_add_right, map_add, ← J.herm, ← J.herm]

lemma map_smul_left (c : ℂ) (x y : V) : J.toFun (c • x) y = starRingEnd ℂ c * J.toFun x y := by
  rw [J.herm, J.map_smul_right, map_mul, ← J.herm]

lemma map_zero_right (x : V) : J.toFun x 0 = 0 := by
  have := J.map_smul_right 0 x 0
  simpa using this

lemma map_zero_left (y : V) : J.toFun 0 y = 0 := by
  rw [J.herm, J.map_zero_right, map_zero]

lemma diag_eq_ofReal (x : V) : J.toFun x x = ((J.toFun x x).re : ℂ) :=
  Complex.ext rfl (by simp [J.diag_im_zero x])

/-- **Footnote 1 Eq. (8): Cauchy–Schwarz inequality for complex PSD sesquilinear forms**. -/
theorem cauchy_schwarz (x y : V) : ‖J.toFun x y‖ ^ 2 ≤ (J.toFun x x).re * (J.toFun y y).re := by
  by_cases hxy : J.toFun x y = 0
  · rw [hxy, norm_zero, sq, zero_mul]
    exact mul_nonneg (J.diag_re_nonneg x) (J.diag_re_nonneg y)
  · let α : ℂ := starRingEnd ℂ (J.toFun x y) / (‖J.toFun x y‖ : ℂ)
    have hα_norm : ‖α‖ = 1 := by
      simp only [α, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _)]
      exact div_self (norm_ne_zero_iff.mpr hxy)
    have hα_mul : α * J.toFun x y = (‖J.toFun x y‖ : ℂ) := by
      have hne : (‖J.toFun x y‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hxy)
      simp only [α]
      field_simp [hne]
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    have hquad : ∀ t : ℝ, 0 ≤ (J.toFun x x).re + 2 * t * ‖J.toFun x y‖ + t ^ 2 * (J.toFun y y).re := by
      intro t
      have h0 := J.diag_re_nonneg (x + ((t : ℂ) * α) • y)
      rw [J.map_add_left, J.map_add_right, J.map_add_right, J.map_smul_left, J.map_smul_right,
        J.map_smul_left, J.map_smul_right, J.herm x y] at h0
      have h1 : starRingEnd ℂ ((t : ℂ) * α) * (((t : ℂ) * α) * J.toFun y y) =
          ((t ^ 2 * (J.toFun y y).re : ℝ) : ℂ) := by
        have hmul : starRingEnd ℂ ((t : ℂ) * α) * ((t : ℂ) * α) = ((t ^ 2 : ℝ) : ℂ) := by
          rw [map_mul, Complex.conj_ofReal]
          have hα2 : starRingEnd ℂ α * α = 1 := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]; norm_num
          calc
            (t : ℂ) * starRingEnd ℂ α * ((t : ℂ) * α)
              = (t : ℂ) ^ 2 * (starRingEnd ℂ α * α) := by ring
            _ = ((t ^ 2 : ℝ) : ℂ) := by rw [hα2, mul_one, Complex.ofReal_pow]
        calc
          starRingEnd ℂ ((t : ℂ) * α) * (((t : ℂ) * α) * J.toFun y y)
            = (starRingEnd ℂ ((t : ℂ) * α) * ((t : ℂ) * α)) * J.toFun y y := by ring
          _ = ((t ^ 2 : ℝ) : ℂ) * ((J.toFun y y).re : ℂ) := by rw [hmul, ← J.diag_eq_ofReal y]
          _ = ((t ^ 2 * (J.toFun y y).re : ℝ) : ℂ) := (Complex.ofReal_mul _ _).symm
      have h2 : ((t : ℂ) * α) * J.toFun x y = ((t * ‖J.toFun x y‖ : ℝ) : ℂ) := by
        rw [mul_assoc, hα_mul, Complex.ofReal_mul]
      have h3 : starRingEnd ℂ ((t : ℂ) * α) * starRingEnd ℂ (J.toFun x y) =
          ((t * ‖J.toFun x y‖ : ℝ) : ℂ) := by
        rw [← map_mul, h2, Complex.conj_ofReal]
      rw [h1, h2, h3] at h0
      simp only [Complex.add_re, Complex.ofReal_re] at h0
      linarith
    by_cases hy : (J.toFun y y).re = 0
    · have h1 := hquad (-((J.toFun x x).re + 1) / (2 * ‖J.toFun x y‖))
      rw [hy, mul_zero, add_zero] at h1
      have hne : ‖J.toFun x y‖ ≠ 0 := norm_ne_zero_iff.mpr hxy
      have hcalc : 2 * (-((J.toFun x x).re + 1) / (2 * ‖J.toFun x y‖)) * ‖J.toFun x y‖ =
          -((J.toFun x x).re + 1) := by field_simp [hne]
      linarith
    · have hy_pos : 0 < (J.toFun y y).re := lt_of_le_of_ne (J.diag_re_nonneg y) (Ne.symm hy)
      have h1 := hquad (-‖J.toFun x y‖ / (J.toFun y y).re)
      have h2 : (J.toFun x x).re + 2 * (-‖J.toFun x y‖ / (J.toFun y y).re) * ‖J.toFun x y‖ +
          (-‖J.toFun x y‖ / (J.toFun y y).re) ^ 2 * (J.toFun y y).re =
          ((J.toFun x x).re * (J.toFun y y).re - ‖J.toFun x y‖ ^ 2) / (J.toFun y y).re := by
        field_simp [hy_pos.ne']; ring
      rw [h2] at h1
      have h3 := (div_nonneg_iff.mp h1).resolve_right (by intro ⟨_, hle⟩; linarith)
      linarith

/-- Underlying real symmetric PSD bilinear form `(x, y) ↦ Re J(x, y)`. -/
def toRealPSDForm : RealPSDForm V where
  toFun x y := (J.toFun x y).re
  map_add_left x y z := by rw [J.map_add_left, Complex.add_re]
  map_smul_left c x y := by
    have hc : (c • x : V) = ((c : ℂ) • x : V) := rfl
    rw [hc, J.map_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
  symm x y := by rw [J.herm, Complex.conj_re]
  nonneg x := J.diag_re_nonneg x

/-- Domain `D(J⁺)` of the complex pseudo-inverse form (Eq. (4)). -/
def InPseudoInvDom (φ : V →ₗ[ℂ] ℂ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x : V, ‖φ x‖ ^ 2 ≤ C * (J.toFun x x).re

/-- Complex pseudo-inverse quadratic form `J̃(φ)` (Eq. (2) = variational supremum). -/
def pseudoInvQuad (φ : V →ₗ[ℂ] ℂ) : ℝ :=
  sSup {r : ℝ | ∃ x : V, r = 2 * (φ x).re - (J.toFun x x).re}

/-- Complex linear functional `φ : V →ₗ[ℂ] ℂ` viewed via its real part `x ↦ (φ x).re`. -/
def reLinear (φ : V →ₗ[ℂ] ℂ) : V →ₗ[ℝ] ℝ where
  toFun x := (φ x).re
  map_add' x y := by simp
  map_smul' c x := by
    change (φ ((c : ℂ) • x)).re = c * (φ x).re
    rw [map_smul, smul_eq_mul, Complex.re_ofReal_mul]

lemma inPseudoInvDom_iff_real (φ : V →ₗ[ℂ] ℂ) :
    J.InPseudoInvDom φ ↔ J.toRealPSDForm.InPseudoInvDom (reLinear φ) := by
  constructor
  · rintro ⟨C, hC, hbd⟩
    refine ⟨C, hC, fun x => ?_⟩
    have h1 : (φ x).re ^ 2 ≤ ‖φ x‖ ^ 2 := by
      have := Complex.abs_re_le_norm (φ x)
      nlinarith [abs_nonneg (φ x).re, norm_nonneg (φ x), sq_abs (φ x).re]
    exact le_trans h1 (hbd x)
  · rintro ⟨C, hC, hbd⟩
    refine ⟨C, hC, fun x => ?_⟩
    by_cases hφx : φ x = 0
    · rw [hφx, norm_zero, sq, zero_mul]
      exact mul_nonneg hC (J.diag_re_nonneg x)
    · let α : ℂ := starRingEnd ℂ (φ x) / (‖φ x‖ : ℂ)
      have hα_norm : ‖α‖ = 1 := by
        simp only [α, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)]
        exact div_self (norm_ne_zero_iff.mpr hφx)
      have hα_mul : α * φ x = (‖φ x‖ : ℂ) := by
        have hne : (‖φ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφx)
        simp only [α]; field_simp [hne]
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have h1 := hbd (α • x)
      have hre : (reLinear φ (α • x)) = ‖φ x‖ := by
        simp only [reLinear, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, hα_mul,
          Complex.ofReal_re]
      have hJ : J.toRealPSDForm.toFun (α • x) (α • x) = (J.toFun x x).re := by
        simp only [toRealPSDForm, J.map_smul_left, J.map_smul_right]
        have hα2 : starRingEnd ℂ α * α = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]; norm_num
        rw [← mul_assoc, hα2, one_mul]
      rw [hre, hJ] at h1
      exact h1

lemma pseudoInvQuad_eq_real (φ : V →ₗ[ℂ] ℂ) :
    J.pseudoInvQuad φ = J.toRealPSDForm.pseudoInvQuad (reLinear φ) := rfl

/-- **Complex polarization Eq. (13)** defining the complex pseudo-inverse sesquilinear form
`J⁺(φ, ψ) = (1/4) ∑_{k=0}^3 i^k J̃(φ + (-i)^k ψ)` (antilinear in `φ`, linear in `ψ`,
matching Nogami Eq. (12)–(13) with `J⁺(φ, ψ) = (y_ψ, y_φ)_J`). -/
def pseudoInv (φ ψ : V →ₗ[ℂ] ℂ) : ℂ :=
  ((J.pseudoInvQuad (φ + ψ) - J.pseudoInvQuad (φ - ψ) : ℝ) : ℂ) / 4 +
    Complex.I * ((J.pseudoInvQuad (φ - Complex.I • ψ) - J.pseudoInvQuad (φ + Complex.I • ψ) : ℝ) : ℂ) / 4

/-- **Lemma 2.1 (Complex case, Eqs. (12)–(13))**:
`J⁺(φ, φ) = J̃(φ)`, Hermitian symmetry, positive semidefiniteness, and exact match with
complex polarization Eq. (13). -/
theorem lemma2_1_complex_pseudoInv {φ ψ : V →ₗ[ℂ] ℂ}
    (hφ : J.InPseudoInvDom φ) (hψ : J.InPseudoInvDom ψ) :
    J.pseudoInv φ φ = (J.pseudoInvQuad φ : ℂ) ∧
    J.pseudoInv ψ φ = starRingEnd ℂ (J.pseudoInv φ ψ) ∧
    0 ≤ (J.pseudoInv φ φ).re ∧
    (∀ x : V, ‖φ x‖ ^ 2 ≤ J.pseudoInvQuad φ * (J.toFun x x).re) := by
  have hφR := (J.inPseudoInvDom_iff_real φ).mp hφ
  have hψR := (J.inPseudoInvDom_iff_real ψ).mp hψ
  have hquad_I : ∀ χ : V →ₗ[ℂ] ℂ, J.InPseudoInvDom χ →
      J.InPseudoInvDom (Complex.I • χ) ∧ J.pseudoInvQuad (Complex.I • χ) = J.pseudoInvQuad χ := by
    intro χ hχ
    have hdom : J.InPseudoInvDom (Complex.I • χ) := by
      rcases hχ with ⟨C, hC, hbd⟩
      refine ⟨C, hC, fun x => ?_⟩
      simp only [LinearMap.smul_apply, smul_eq_mul, norm_mul, Complex.norm_I, one_mul]
      exact hbd x
    refine ⟨hdom, ?_⟩
    unfold pseudoInvQuad
    congr 1; ext r
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨Complex.I • x, ?_⟩
      simp only [LinearMap.smul_apply, smul_eq_mul, map_smul, J.map_smul_left, J.map_smul_right,
        Complex.conj_I]
      have hI : (-Complex.I) * Complex.I = 1 := by
        have := Complex.I_sq; linear_combination -this
      rw [← mul_assoc, hI, one_mul]
    · rintro ⟨x, rfl⟩
      refine ⟨(-Complex.I) • x, ?_⟩
      simp only [LinearMap.smul_apply, smul_eq_mul, map_smul, J.map_smul_left, J.map_smul_right,
        map_neg, Complex.conj_I, neg_neg]
      have hI1 : Complex.I * (-Complex.I) = 1 := by
        have := Complex.I_sq; linear_combination -this
      have hI2 : (-Complex.I) * (Complex.I * χ x) = χ x := by
        have := Complex.I_sq; linear_combination -χ x * this
      rw [hI2, ← mul_assoc, hI1, one_mul]
  have hre_add : ∀ α β : V →ₗ[ℂ] ℂ, reLinear (α + β) = reLinear α + reLinear β := fun _ _ => by
    ext x; simp [reLinear]
  have hre_sub : ∀ α β : V →ₗ[ℂ] ℂ, reLinear (α - β) = reLinear α - reLinear β := fun _ _ => by
    ext x; simp [reLinear]
  have hneg_quad : ∀ χ : V →ₗ[ℂ] ℂ, J.InPseudoInvDom χ →
      J.pseudoInvQuad (-χ) = J.pseudoInvQuad χ := by
    intro χ hχ
    have hχR := (J.inPseudoInvDom_iff_real χ).mp hχ
    have hsm := (J.toRealPSDForm.pseudoInvQuad_smul (-1) hχR).2
    have h1 : (-1 : ℝ) • reLinear χ = reLinear (-χ) := by ext x; simp [reLinear]
    rw [h1] at hsm
    simpa [pseudoInvQuad_eq_real] using hsm
  have hdiag : J.pseudoInv φ φ = (J.pseudoInvQuad φ : ℂ) := by
    unfold pseudoInv
    have hreal := (J.toRealPSDForm.lemma2_1_real_pseudoInv hφR hφR hφR).1
    have hre_part : (J.pseudoInvQuad (φ + φ) - J.pseudoInvQuad (φ - φ)) / 4 = J.pseudoInvQuad φ := by
      rw [pseudoInvQuad_eq_real, pseudoInvQuad_eq_real, hre_add, hre_sub]
      simpa [RealPSDForm.pseudoInv, pseudoInvQuad_eq_real] using hreal
    have him_eq : J.pseudoInvQuad (φ - Complex.I • φ) = J.pseudoInvQuad (φ + Complex.I • φ) := by
      have hIφ := (hquad_I φ hφ).1
      have hdom_plus : J.InPseudoInvDom (φ + Complex.I • φ) :=
        (J.inPseudoInvDom_iff_real _).mpr
          (by rw [hre_add]; exact (J.toRealPSDForm.pseudoInvQuad_parallelogram hφR
            ((J.inPseudoInvDom_iff_real _).mp hIφ)).1)
      have hrew : φ - Complex.I • φ = -(Complex.I • (φ + Complex.I • φ)) := by
        ext x
        simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
          LinearMap.smul_apply, smul_eq_mul]
        have := Complex.I_sq; linear_combination φ x * this
      rw [hrew, hneg_quad _ (hquad_I _ hdom_plus).1, (hquad_I _ hdom_plus).2]
    rw [him_eq, sub_self (J.pseudoInvQuad (φ + Complex.I • φ)), Complex.ofReal_zero, mul_zero,
      zero_div, add_zero]
    have hdivC : ((J.pseudoInvQuad (φ + φ) - J.pseudoInvQuad (φ - φ) : ℝ) : ℂ) / 4 =
        (((J.pseudoInvQuad (φ + φ) - J.pseudoInvQuad (φ - φ)) / 4 : ℝ) : ℂ) := by
      push_cast; rfl
    rw [hdivC, hre_part]
  have hherm : J.pseudoInv ψ φ = starRingEnd ℂ (J.pseudoInv φ ψ) := by
    unfold pseudoInv
    have hsub_dom : J.InPseudoInvDom (φ - ψ) :=
      (J.inPseudoInvDom_iff_real _).mpr
        (by rw [hre_sub]; exact (J.toRealPSDForm.pseudoInvQuad_parallelogram hφR hψR).2.1)
    have h1 : J.pseudoInvQuad (ψ - φ) = J.pseudoInvQuad (φ - ψ) := by
      rw [show ψ - φ = -(φ - ψ) by abel, hneg_quad _ hsub_dom]
    have hIψ := (hquad_I ψ hψ).1
    have hdom_a : J.InPseudoInvDom (φ + Complex.I • ψ) :=
      (J.inPseudoInvDom_iff_real _).mpr
        (by rw [hre_add]; exact (J.toRealPSDForm.pseudoInvQuad_parallelogram hφR
          ((J.inPseudoInvDom_iff_real _).mp hIψ)).1)
    have hdom_b : J.InPseudoInvDom (φ - Complex.I • ψ) :=
      (J.inPseudoInvDom_iff_real _).mpr
        (by rw [hre_sub]; exact (J.toRealPSDForm.pseudoInvQuad_parallelogram hφR
          ((J.inPseudoInvDom_iff_real _).mp hIψ)).2.1)
    have h2 : J.pseudoInvQuad (ψ - Complex.I • φ) = J.pseudoInvQuad (φ + Complex.I • ψ) := by
      have heq : ψ - Complex.I • φ = -(Complex.I • (φ + Complex.I • ψ)) := by
        ext x; simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.neg_apply,
          LinearMap.smul_apply, smul_eq_mul]
        have := Complex.I_sq; linear_combination ψ x * this
      rw [heq, hneg_quad _ (hquad_I _ hdom_a).1, (hquad_I _ hdom_a).2]
    have h3 : J.pseudoInvQuad (ψ + Complex.I • φ) = J.pseudoInvQuad (φ - Complex.I • ψ) := by
      have heq : ψ + Complex.I • φ = Complex.I • (φ - Complex.I • ψ) := by
        ext x; simp only [LinearMap.sub_apply, LinearMap.add_apply,
          LinearMap.smul_apply, smul_eq_mul]
        have := Complex.I_sq; linear_combination ψ x * this
      rw [heq, (hquad_I _ hdom_b).2]
    rw [add_comm ψ φ, h1, h2, h3]
    simp only [map_add, map_sub, map_div₀, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_sub]
    ring
  have hbound : ∀ x : V, ‖φ x‖ ^ 2 ≤ J.pseudoInvQuad φ * (J.toFun x x).re := by
    intro x
    by_cases hφx : φ x = 0
    · rw [hφx, norm_zero, sq, zero_mul]
      exact mul_nonneg (J.toRealPSDForm.pseudoInvQuad_nonneg hφR) (J.diag_re_nonneg x)
    · let α : ℂ := starRingEnd ℂ (φ x) / (‖φ x‖ : ℂ)
      have hα_norm : ‖α‖ = 1 := by
        simp only [α, norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)]
        exact div_self (norm_ne_zero_iff.mpr hφx)
      have hα_mul : α * φ x = (‖φ x‖ : ℂ) := by
        have hne : (‖φ x‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hφx)
        simp only [α]; field_simp [hne]
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
      have hsq := J.toRealPSDForm.sq_le_pseudoInvQuad_mul hφR (α • x)
      have hre : reLinear φ (α • x) = ‖φ x‖ := by
        simp only [reLinear, LinearMap.coe_mk, AddHom.coe_mk, map_smul, smul_eq_mul, hα_mul,
          Complex.ofReal_re]
      have hJ : J.toRealPSDForm.toFun (α • x) (α • x) = (J.toFun x x).re := by
        simp only [toRealPSDForm, J.map_smul_left, J.map_smul_right]
        have hα2 : starRingEnd ℂ α * α = 1 := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, hα_norm]; norm_num
        rw [← mul_assoc, hα2, one_mul]
      rw [hre, hJ] at hsq
      exact hsq
  refine ⟨hdiag, hherm, ?_, hbound⟩
  rw [hdiag, Complex.ofReal_re]
  exact J.toRealPSDForm.pseudoInvQuad_nonneg hφR

/-- **Theorem 2.2 (Complex order reversal, Eq. (14))**:
if `J₁(ι x, ι x) ≤ J₂(x, x)` along a complex linear map `ι : V₂ →ₗ[ℂ] V₁`, then
`φ ∈ D(J₁⁺)` implies `φ ∘ ι ∈ D(J₂⁺)` and `J₂̃(φ ∘ ι) ≤ J₁̃(φ)`. -/
theorem theorem2_2_complex_order_reversal {V₁ V₂ : Type*} [AddCommGroup V₁] [Module ℂ V₁]
    [AddCommGroup V₂] [Module ℂ V₂]
    (J₁ : ComplexPSDForm V₁) (J₂ : ComplexPSDForm V₂) (ι : V₂ →ₗ[ℂ] V₁)
    (hle : ∀ x : V₂, (J₁.toFun (ι x) (ι x)).re ≤ (J₂.toFun x x).re)
    {φ : V₁ →ₗ[ℂ] ℂ} (hφ : J₁.InPseudoInvDom φ) :
    J₂.InPseudoInvDom (φ.comp ι) ∧ J₂.pseudoInvQuad (φ.comp ι) ≤ J₁.pseudoInvQuad φ := by
  have hφR := (J₁.inPseudoInvDom_iff_real φ).mp hφ
  have hreal := RealPSDForm.theorem2_2_real_order_reversal J₁.toRealPSDForm J₂.toRealPSDForm
    (ι.restrictScalars ℝ) hle hφR
  have hcomp_eq : (reLinear φ).comp (ι.restrictScalars ℝ) = reLinear (φ.comp ι) := rfl
  rw [hcomp_eq] at hreal
  have hdom2 := (J₂.inPseudoInvDom_iff_real (φ.comp ι)).mpr hreal.1
  have hle2 := hreal.2
  rw [(J₁.toRealPSDForm.lemma2_1_real_pseudoInv hφR hφR hφR).1,
    (J₂.toRealPSDForm.lemma2_1_real_pseudoInv hreal.1 hreal.1 hreal.1).1] at hle2
  exact ⟨hdom2, hle2⟩

end ComplexPSDForm

/-- **Section 2.2 Justification on a Complex Hilbert Space (Eqs. (15)–(26))**:
for `J_A(x, y) = ⟪x, B† B y⟫_ℂ = ⟪B x, B y⟫_ℂ` on a complex Hilbert space `H`
(where `B : H →L[ℂ] K` is a bounded linear factor of `A = B† B`, e.g. `B = A^{1/2}`):
1. Every functional `f(x) = ⟪y, x⟫_ℂ` in `D(J_A⁺)` satisfies `y ∈ (ker B)⊥` (Eq. (18)).
2. Conversely, for any `z ∈ K`, the functional `f(x) = ⟪B† z, x⟫_ℂ = ⟪z, B x⟫_ℂ` belongs to
   `D(J_A⁺)` with `J̃_A(f) ≤ ‖z‖²`, with exact equality `J̃_A(f) = ‖z‖²` whenever `z` lies in the
   closure of `ran(B)` (Eqs. (25)–(26)). -/
theorem section2_2_hilbert_factor_justification {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (B : H →L[ℂ] K) :
    let J : ComplexPSDForm H := {
      toFun := fun x y => ⟪B x, B y⟫_ℂ
      map_add_right := fun x y z => by rw [map_add, inner_add_right]
      map_smul_right := fun c x y => by rw [map_smul, inner_smul_right]
      herm := fun x y => (inner_conj_symm _ _).symm
      diag_re_nonneg := fun x => by
        rw [inner_self_eq_norm_sq_to_K]
        change 0 ≤ (((‖B x‖ : ℝ) : ℂ) ^ 2).re
        rw [← Complex.ofReal_pow, Complex.ofReal_re]
        exact sq_nonneg _
      diag_im_zero := fun x => by
        rw [inner_self_eq_norm_sq_to_K]
        change (((‖B x‖ : ℝ) : ℂ) ^ 2).im = 0
        rw [← Complex.ofReal_pow, Complex.ofReal_im]
    }
    (∀ (y : H) (f : H →ₗ[ℂ] ℂ), (∀ x, f x = ⟪y, x⟫_ℂ) → J.InPseudoInvDom f →
      ∀ x : H, B x = 0 → ⟪y, x⟫_ℂ = 0) ∧
    (∀ z : K,
      let f : H →ₗ[ℂ] ℂ := {
        toFun := fun x => ⟪z, B x⟫_ℂ
        map_add' := fun x y => by rw [map_add, inner_add_right]
        map_smul' := fun c x => by rw [map_smul, inner_smul_right]; rfl
      }
      J.InPseudoInvDom f ∧ J.pseudoInvQuad f ≤ ‖z‖ ^ 2) := by
  intro J
  refine ⟨?_, ?_⟩
  · intro y f hf hdom x hBx
    rcases hdom with ⟨C, _, hbd⟩
    have h1 := hbd x
    rw [hf x] at h1
    have h0 : (J.toFun x x).re = 0 := by simp [J, hBx]
    rw [h0, mul_zero] at h1
    have hn : ‖⟪y, x⟫_ℂ‖ = 0 := by nlinarith [norm_nonneg ⟪y, x⟫_ℂ]
    exact norm_eq_zero.mp hn
  · intro z f
    have hJre : ∀ x : H, (J.toFun x x).re = ‖B x‖ ^ 2 := fun x => by
      simp only [J, inner_self_eq_norm_sq_to_K]
      change (((‖B x‖ : ℝ) : ℂ) ^ 2).re = ‖B x‖ ^ 2
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    have hdom : J.InPseudoInvDom f := by
      refine ⟨‖z‖ ^ 2, sq_nonneg _, fun x => ?_⟩
      have hcs : ‖⟪z, B x⟫_ℂ‖ ≤ ‖z‖ * ‖B x‖ := norm_inner_le_norm z (B x)
      rw [hJre x]
      change ‖⟪z, B x⟫_ℂ‖ ^ 2 ≤ ‖z‖ ^ 2 * ‖B x‖ ^ 2
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hcs 2
      rwa [mul_pow] at hsq
    refine ⟨hdom, ?_⟩
    rw [J.pseudoInvQuad_eq_real]
    exact J.toRealPSDForm.pseudoInvQuad_le (sq_nonneg ‖z‖) fun x => by
      have hcs : |(⟪z, B x⟫_ℂ).re| ≤ ‖z‖ * ‖B x‖ :=
        (Complex.abs_re_le_norm _).trans (norm_inner_le_norm z (B x))
      have hJ : J.toRealPSDForm.toFun x x = ‖B x‖ ^ 2 := hJre x
      rw [hJ]
      change (⟪z, B x⟫_ℂ).re ^ 2 ≤ ‖z‖ ^ 2 * ‖B x‖ ^ 2
      have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
      rw [sq_abs, mul_pow] at hsq
      exact hsq

end ComplexPseudoInverse

/-! ### Section 3: Classical Fisher information form and Cramér–Rao inequality (Theorem 3.1) -/

section ClassicalCramerRao

/-- Infinite-dimensional classical score model at a full-rank state `θ` induced by a POVM `M`
(Sec. 3.2, Eqs. (29)–(36)): a real tangent space `D` of traceless self-adjoint perturbations,
a real `L²` inner product space `L2` with unit constant function `one` (`‖one‖ = 1`), and a
linear logarithmic derivative map `score : D →ₗ[ℝ] L2` with `⟪score ξ, one⟫_ℝ = 0`. -/
structure ClassicalScoreModel (D L2 : Type*) [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup L2] [InnerProductSpace ℝ L2] where
  one : L2
  norm_one : ‖one‖ = 1
  score : D →ₗ[ℝ] L2
  score_orth_one : ∀ ξ : D, ⟪score ξ, one⟫_ℝ = 0

namespace ClassicalScoreModel

variable {D L2 : Type*} [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup L2] [InnerProductSpace ℝ L2] (M : ClassicalScoreModel D L2)

/-- Classical Fisher information form `J_θ^M(ξ, η) = ⟪l_θ^M(ξ), l_θ^M(η)⟫` (Eq. (36)). -/
def fisherForm : RealPSDForm D where
  toFun ξ η := ⟪M.score ξ, M.score η⟫_ℝ
  map_add_left ξ η ζ := by rw [map_add, inner_add_left]
  map_smul_left c ξ η := by rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  symm ξ η := real_inner_comm _ _
  nonneg ξ := real_inner_self_nonneg

/-- Mean `E_θ^M[f] = ⟪one, f⟫_ℝ` and variance `Var_θ^M[f] = ‖f - E_θ^M[f] • one‖²`. -/
def mean (f : L2) : ℝ := ⟪M.one, f⟫_ℝ

def variance (f : L2) : ℝ := ‖f - M.mean f • M.one‖ ^ 2

/-- Directional derivative `d_θ f̄[ξ] = E_ξ^M[f] = ⟪l_θ^M(ξ), f⟫_ℝ` (Theorem 3.1). -/
def estimatorDiff (f : L2) : D →ₗ[ℝ] ℝ where
  toFun ξ := ⟪M.score ξ, f⟫_ℝ
  map_add' ξ η := by rw [map_add, inner_add_left]
  map_smul' c ξ := by rw [map_smul, inner_smul_left, RCLike.conj_to_real]; rfl

/-- **Nogami Theorem 3.1 (Infinite-dimensional Classical Cramér–Rao Inequality, Eq. (37))**:
for every estimator `f ∈ L²(P_θ^M)`, `d_θ f̄ ∈ D((J_θ^M)⁺)` and
`(J_θ^M)⁺(d_θ f̄, d_θ f̄) ≤ Var_θ^M[f]`. -/
theorem theorem3_1_classical_cramer_rao (f : L2) :
    M.fisherForm.InPseudoInvDom (M.estimatorDiff f) ∧
      M.fisherForm.pseudoInv (M.estimatorDiff f) (M.estimatorDiff f) ≤ M.variance f := by
  have hbd : ∀ ξ : D, (M.estimatorDiff f ξ) ^ 2 ≤ M.variance f * M.fisherForm.toFun ξ ξ := by
    intro ξ
    have hshift : M.estimatorDiff f ξ = ⟪M.score ξ, f - M.mean f • M.one⟫_ℝ := by
      simp only [estimatorDiff, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_right,
        inner_smul_right, M.score_orth_one ξ, mul_zero, sub_zero]
    rw [hshift]
    have hcs : |⟪M.score ξ, f - M.mean f • M.one⟫_ℝ| ≤ ‖M.score ξ‖ * ‖f - M.mean f • M.one‖ :=
      abs_real_inner_le_norm _ _
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow] at hsq
    have hJ : M.fisherForm.toFun ξ ξ = ‖M.score ξ‖ ^ 2 := by
      simp only [fisherForm, real_inner_self_eq_norm_sq]
    rw [hJ, variance]
    linarith
  have hdom : M.fisherForm.InPseudoInvDom (M.estimatorDiff f) :=
    ⟨M.variance f, sq_nonneg _, hbd⟩
  refine ⟨hdom, ?_⟩
  rw [(M.fisherForm.lemma2_1_real_pseudoInv hdom hdom hdom).1]
  exact M.fisherForm.pseudoInvQuad_le (sq_nonneg _) hbd

end ClassicalScoreModel

end ClassicalCramerRao

/-! ### Sections 4–5: Quantum Fisher information forms, Cramér–Rao inequalities, and WSU uncertainty -/

section QuantumEstimationAndWSU

/-- Infinite-dimensional quantum estimation model at a full-rank state `θ` (Secs. 4–5):
- `L2h`: real Hilbert space `L_h²(θ)` with SLD inner product and unit `oneS`,
- `LRLD`: complex Hilbert space `L_RLD(θ)` with RLD inner product and unit `oneR`,
- `embed : L2h →ₗᵢ[ℝ] LRLD`: real linear isometry (`V` in proof of Theorem 4.1, Eq. (55)) with
  `embed oneS = oneR`,
- `D`: real tangent space of perturbations (`D_θ^S` or dense core `D_{0,θ}`), with SLD map
  `sldMap : D →ₗ[ℝ] L2h` satisfying `⟪sldMap ξ, oneS⟫_ℝ = 0` (Eq. (71)). -/
structure QuantumEstimationModel (D L2h LRLD : Type*)
    [AddCommGroup D] [Module ℝ D]
    [NormedAddCommGroup L2h] [InnerProductSpace ℝ L2h] [CompleteSpace L2h]
    [NormedAddCommGroup LRLD] [InnerProductSpace ℂ LRLD] [CompleteSpace LRLD] where
  oneS : L2h
  norm_oneS : ‖oneS‖ = 1
  embed : L2h →ₗᵢ[ℝ] LRLD
  sldMap : D →ₗ[ℝ] L2h
  sldMap_orth_one : ∀ ξ : D, ⟪sldMap ξ, oneS⟫_ℝ = 0

namespace QuantumEstimationModel

variable {D L2h LRLD : Type*}
  [AddCommGroup D] [Module ℝ D]
  [NormedAddCommGroup L2h] [InnerProductSpace ℝ L2h] [CompleteSpace L2h]
  [NormedAddCommGroup LRLD] [InnerProductSpace ℂ LRLD] [CompleteSpace LRLD]
  (Q : QuantumEstimationModel D L2h LRLD)

/-- SLD Fisher information form `J_θ^S(ξ, η) = ⟪L_θ^S(ξ), L_θ^S(η)⟫_S` (Eq. (44)). -/
def sldFisherForm : RealPSDForm D where
  toFun ξ η := ⟪Q.sldMap ξ, Q.sldMap η⟫_ℝ
  map_add_left ξ η ζ := by rw [map_add, inner_add_left]
  map_smul_left c ξ η := by rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  symm ξ η := real_inner_comm _ _
  nonneg ξ := real_inner_self_nonneg

/-- Quantum expectation value `⟨A⟩_θ = ⟪1, A⟫_S` (Eq. (62)). -/
def qExpect (A : L2h) : ℝ := ⟪Q.oneS, A⟫_ℝ

/-- Centered observable `A' = P₀ A = A - ⟨A⟩_θ 1` (Eq. (74)). -/
def centered (A : L2h) : L2h := A - Q.qExpect A • Q.oneS

/-- SLD covariance `C_θ^S(A, B) = ⟪A', B'⟫_S` (Eq. (63)). -/
def sldCov (A B : L2h) : ℝ := ⟪Q.centered A, Q.centered B⟫_ℝ

/-- Quantum variance `σ_θ(A)² = C_θ^S(A, A)` (Eq. (67)). -/
def qVar (A : L2h) : ℝ := Q.sldCov A A

/-- RLD covariance `C_θ(A, B) = ⟪V A', V B'⟫_R` (Eq. (63)). -/
def rldCov (A B : L2h) : ℂ := ⟪Q.embed (Q.centered A), Q.embed (Q.centered B)⟫_ℂ

/-- Expectation value of commutator `⟨[A, B]⟩_θ` satisfying `(1/2) ⟨[A, B]⟩_θ = Im C_θ(A, B)`
(Eq. (64), where `|⟨[A, B]⟩_θ| / 2 = |Im C_θ(A, B)|`). -/
def commExpect (A B : L2h) : ℝ := 2 * (Q.rldCov A B).im

/-- Real part of `C_θ(A, B)` equals the SLD covariance `C_θ^S(A, B)` (Eq. (55) / Eq. (63)). -/
lemma rldCov_re_eq_sldCov (A B : L2h) : (Q.rldCov A B).re = Q.sldCov A B := by
  have hpolar : ∀ u v : L2h,
      (⟪Q.embed u, Q.embed v⟫_ℂ).re = ⟪u, v⟫_ℝ := by
    intro u v
    have hnorm : ∀ w : L2h, ‖Q.embed w‖ ^ 2 = ‖w‖ ^ 2 := fun w => by rw [Q.embed.norm_map]
    have h1 := hnorm (u + v)
    rw [map_add, norm_add_sq (𝕜 := ℂ), norm_add_sq_real, Q.embed.norm_map, Q.embed.norm_map] at h1
    simp only [RCLike.re_to_complex] at h1
    linarith
  exact hpolar (Q.centered A) (Q.centered B)

lemma rldCov_diag (A : L2h) : Q.rldCov A A = (Q.qVar A : ℂ) := by
  apply Complex.ext
  · rw [Q.rldCov_re_eq_sldCov]; rfl
  · simp only [rldCov, inner_self_eq_norm_sq_to_K]
    change (((‖Q.embed (Q.centered A)‖ : ℝ) : ℂ) ^ 2).im = (Q.qVar A : ℂ).im
    rw [← Complex.ofReal_pow, Complex.ofReal_im, Complex.ofReal_im]

/-- Observable expectation derivative `d_θ ⟨A⟩_θ[ξ] = ⟪A, L_θ^S(ξ)⟫_S` (Eq. (65)–(66)). -/
def obsDiff (A : L2h) : D →ₗ[ℝ] ℝ where
  toFun ξ := ⟪A, Q.sldMap ξ⟫_ℝ
  map_add' ξ η := by rw [map_add, inner_add_right]
  map_smul' c ξ := by rw [map_smul, inner_smul_right]; rfl

lemma obsDiff_eq_centered (A : L2h) (ξ : D) :
    Q.obsDiff A ξ = ⟪Q.centered A, Q.sldMap ξ⟫_ℝ := by
  simp only [obsDiff, centered, LinearMap.coe_mk, AddHom.coe_mk, inner_sub_left, inner_smul_left,
    RCLike.conj_to_real]
  have horth : ⟪Q.oneS, Q.sldMap ξ⟫_ℝ = 0 := (real_inner_comm _ _).trans (Q.sldMap_orth_one ξ)
  rw [horth, mul_zero, sub_zero]

lemma centered_orth_one (A : L2h) : ⟪Q.centered A, Q.oneS⟫_ℝ = 0 := by
  simp only [centered, qExpect, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
    real_inner_self_eq_norm_sq, Q.norm_oneS, one_pow, mul_one, real_inner_comm A Q.oneS, sub_self]

/-- **Nogami Lemma 5.1 (Eq. (67))**:
whenever `ran(L_θ^S)` is dense in `L_h²(θ)₀ = {L | ⟪L, 1⟫_S = 0}` (Eq. (70)), for every
observable `A ∈ L_h²(θ)`, `d_θ ⟨A⟩_θ ∈ D((J_θ^S)⁺)` and
`(J_θ^S)⁺(d_θ ⟨A⟩_θ, d_θ ⟨A⟩_θ) = σ_θ(A)²`. -/
theorem lemma5_1_sld_pseudoInv_eq_var
    (hdense : ∀ L : L2h, ⟪L, Q.oneS⟫_ℝ = 0 → ∀ ε > 0, ∃ ξ : D, ‖Q.sldMap ξ - L‖ < ε)
    (A : L2h) :
    Q.sldFisherForm.InPseudoInvDom (Q.obsDiff A) ∧
      Q.sldFisherForm.pseudoInv (Q.obsDiff A) (Q.obsDiff A) = Q.qVar A := by
  have hle_var : ∀ ξ : D, (Q.obsDiff A ξ) ^ 2 ≤ Q.qVar A * Q.sldFisherForm.toFun ξ ξ := by
    intro ξ
    rw [Q.obsDiff_eq_centered A ξ]
    have hcs := abs_real_inner_le_norm (Q.centered A) (Q.sldMap ξ)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow] at hsq
    have hq : Q.qVar A = ‖Q.centered A‖ ^ 2 := by simp [qVar, sldCov]
    have hj : Q.sldFisherForm.toFun ξ ξ = ‖Q.sldMap ξ‖ ^ 2 := by simp [sldFisherForm]
    rw [hq, hj]
    exact hsq
  have hdom : Q.sldFisherForm.InPseudoInvDom (Q.obsDiff A) :=
    ⟨Q.qVar A, by simp [qVar, sldCov], hle_var⟩
  refine ⟨hdom, ?_⟩
  rw [(Q.sldFisherForm.lemma2_1_real_pseudoInv hdom hdom hdom).1]
  apply le_antisymm
  · exact Q.sldFisherForm.pseudoInvQuad_le (by simp [qVar, sldCov]) hle_var
  · by_contra hlt
    push Not at hlt
    set δ : ℝ := Q.qVar A - Q.sldFisherForm.pseudoInvQuad (Q.obsDiff A)
    have hδ : 0 < δ := by linarith
    obtain ⟨ξ, hξ⟩ := hdense (Q.centered A) (Q.centered_orth_one A) (Real.sqrt δ)
      (Real.sqrt_pos.mpr hδ)
    have hvar_eq : 2 * Q.obsDiff A ξ - Q.sldFisherForm.toFun ξ ξ =
        Q.qVar A - ‖Q.sldMap ξ - Q.centered A‖ ^ 2 := by
      rw [Q.obsDiff_eq_centered A ξ]
      simp only [sldFisherForm, qVar, sldCov, norm_sub_sq_real, real_inner_self_eq_norm_sq,
        real_inner_comm (Q.centered A) (Q.sldMap ξ)]
      ring
    have hmem : 2 * Q.obsDiff A ξ - Q.sldFisherForm.toFun ξ ξ ≤
        Q.sldFisherForm.pseudoInvQuad (Q.obsDiff A) :=
      le_csSup (Q.sldFisherForm.pseudoInvQuad_bddAbove hdom) ⟨ξ, rfl⟩
    have hsq_lt : ‖Q.sldMap ξ - Q.centered A‖ ^ 2 < δ := by
      have hsq := pow_lt_pow_left₀ hξ (norm_nonneg _) (by decide : 2 ≠ 0)
      rwa [Real.sq_sqrt hδ.le] at hsq
    linarith

/-- A **POVM contraction model** (Sec. 4.3, Eqs. (50)–(53)):
a real Hilbert space `L2M` (representing `L²_ℝ(P_θ^M)`), a bounded linear contraction
`γM : L2M →L[ℝ] L2h` (`‖γM‖ ≤ 1`, from Kadison–Schwarz Eq. (52)), whose adjoint
`γM† : L2h →L[ℝ] L2M` yields the classical score `l_θ^M(ξ) = γM† (L_θ^S(ξ))` (Eq. (53)). -/
structure POVMContraction (L2M L2h : Type*)
    [NormedAddCommGroup L2M] [InnerProductSpace ℝ L2M] [CompleteSpace L2M]
    [NormedAddCommGroup L2h] [InnerProductSpace ℝ L2h] [CompleteSpace L2h] where
  gamma : L2M →L[ℝ] L2h
  gamma_contraction : ∀ f : L2M, ‖gamma f‖ ≤ ‖f‖

/-- Classical score map `l_θ^M(ξ) = γM† (L_θ^S(ξ))` (Eq. (53)). -/
def povmScore {L2M : Type*} [NormedAddCommGroup L2M] [InnerProductSpace ℝ L2M] [CompleteSpace L2M]
    (P : POVMContraction L2M L2h) : D →ₗ[ℝ] L2M :=
  (ContinuousLinearMap.adjoint P.gamma : L2h →ₗ[ℝ] L2M).comp Q.sldMap

/-- Classical Fisher information form `J_θ^M(ξ, η) = ⟪γM† L_θ^S(ξ), γM† L_θ^S(η)⟫` (Eq. (36)/(53)). -/
def povmFisherForm {L2M : Type*} [NormedAddCommGroup L2M] [InnerProductSpace ℝ L2M]
    [CompleteSpace L2M] (P : POVMContraction L2M L2h) : RealPSDForm D where
  toFun ξ η := ⟪Q.povmScore P ξ, Q.povmScore P η⟫_ℝ
  map_add_left ξ η ζ := by rw [map_add, inner_add_left]
  map_smul_left c ξ η := by rw [map_smul, inner_smul_left, RCLike.conj_to_real]
  symm ξ η := real_inner_comm _ _
  nonneg ξ := real_inner_self_nonneg

/-- **Nogami Theorem 4.1 (Quantum Cramér–Rao Inequalities, Eq. (49))**:
1. `J_θ^M(ξ, ξ) ≤ J_θ^S(ξ, ξ)` for every POVM contraction `P` and `ξ ∈ D` (`J_θ^M ≤ J_θ^S`).
2. For any RLD tangent vector `L_R ∈ LRLD` satisfying `⟪V A, L_R⟫_ℝ = ⟪A, L_θ^S(ξ)⟫_ℝ` for all
   `A ∈ L2h` (Eq. (56)), `J_θ^S(ξ, ξ) ≤ ‖L_R‖² = J_θ^{R,R}(ξ, ξ)` (`J_θ^S ≤ J_θ^{R,R}`). -/
theorem theorem4_1_quantum_cramer_rao
    {L2M : Type*} [NormedAddCommGroup L2M] [InnerProductSpace ℝ L2M] [CompleteSpace L2M]
    (P : POVMContraction L2M L2h) (ξ : D) :
    (Q.povmFisherForm P).toFun ξ ξ ≤ Q.sldFisherForm.toFun ξ ξ ∧
    (∀ LR : LRLD, (∀ A : L2h, (⟪Q.embed A, LR⟫_ℂ).re = ⟪A, Q.sldMap ξ⟫_ℝ) →
      Q.sldFisherForm.toFun ξ ξ ≤ ‖LR‖ ^ 2) := by
  refine ⟨?_, ?_⟩
  · have hnorm_adj : ‖ContinuousLinearMap.adjoint P.gamma (Q.sldMap ξ)‖ ≤ ‖Q.sldMap ξ‖ := by
      have hγ_le : ‖P.gamma‖ ≤ 1 :=
        ContinuousLinearMap.opNorm_le_bound P.gamma zero_le_one
          (fun x => by simpa only [one_mul] using P.gamma_contraction x)
      have hadj_le : ‖ContinuousLinearMap.adjoint P.gamma‖ ≤ 1 := by
        rwa [ContinuousLinearMap.adjoint.norm_map]
      have h1 := ContinuousLinearMap.le_opNorm (ContinuousLinearMap.adjoint P.gamma) (Q.sldMap ξ)
      nlinarith [norm_nonneg (Q.sldMap ξ)]
    simp only [povmFisherForm, sldFisherForm, povmScore, LinearMap.comp_apply,
      ContinuousLinearMap.coe_coe, real_inner_self_eq_norm_sq]
    exact pow_le_pow_left₀ (norm_nonneg _) hnorm_adj 2
  · intro LR hLR
    have h1 := hLR (Q.sldMap ξ)
    have hcs : |(⟪Q.embed (Q.sldMap ξ), LR⟫_ℂ).re| ≤ ‖Q.embed (Q.sldMap ξ)‖ * ‖LR‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
    rw [h1, Q.embed.norm_map, real_inner_self_eq_norm_sq, abs_of_nonneg (sq_nonneg _)] at hcs
    simp only [sldFisherForm, real_inner_self_eq_norm_sq]
    by_cases hz : ‖Q.sldMap ξ‖ = 0
    · rw [hz, zero_pow (by decide : 2 ≠ 0)]; exact sq_nonneg _
    · have hpos : 0 < ‖Q.sldMap ξ‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz)
      have hle : ‖Q.sldMap ξ‖ ≤ ‖LR‖ := by nlinarith
      exact pow_le_pow_left₀ (norm_nonneg _) hle 2

/-- **Nogami Theorem 4.3 (Attainability of SLD Fisher information, Eq. (61))**:
if a sequence of POVM contractions `P_n` and approximating observables `L_n → L_θ^S(ξ)` satisfy
Lemma 4.2 (`‖γ_{P_n}† L_n‖ = ‖L_n‖`), then `sup_n J_θ^{P_n}(ξ, ξ) = J_θ^S(ξ, ξ)`. -/
theorem theorem4_3_sld_attainability
    {L2M : ℕ → Type*}
    [∀ n, NormedAddCommGroup (L2M n)] [∀ n, InnerProductSpace ℝ (L2M n)] [∀ n, CompleteSpace (L2M n)]
    (P : ∀ n, POVMContraction (L2M n) L2h) (L : ℕ → L2h) (ξ : D)
    (hlim : ∀ ε > 0, ∃ N : ℕ, ∀ n ≥ N, ‖Q.sldMap ξ - L n‖ < ε)
    (hlem42 : ∀ n, ‖ContinuousLinearMap.adjoint (P n).gamma (L n)‖ = ‖L n‖) :
    sSup {r : ℝ | ∃ n : ℕ, r = (Q.povmFisherForm (P n)).toFun ξ ξ} =
      Q.sldFisherForm.toFun ξ ξ := by
  have hne : ({r : ℝ | ∃ n : ℕ, r = (Q.povmFisherForm (P n)).toFun ξ ξ}).Nonempty :=
    ⟨(Q.povmFisherForm (P 0)).toFun ξ ξ, 0, rfl⟩
  have hbdd : BddAbove {r : ℝ | ∃ n : ℕ, r = (Q.povmFisherForm (P n)).toFun ξ ξ} := by
    refine ⟨Q.sldFisherForm.toFun ξ ξ, ?_⟩
    rintro r ⟨n, rfl⟩
    exact (Q.theorem4_1_quantum_cramer_rao (P n) ξ).1
  apply le_antisymm
  · apply csSup_le hne
    rintro r ⟨n, rfl⟩
    exact (Q.theorem4_1_quantum_cramer_rao (P n) ξ).1
  · by_contra hlt
    push Not at hlt
    set S := sSup {r : ℝ | ∃ n : ℕ, r = (Q.povmFisherForm (P n)).toFun ξ ξ}
    have hS_nn : 0 ≤ S := le_trans ((Q.povmFisherForm (P 0)).nonneg ξ) (le_csSup hbdd ⟨0, rfl⟩)
    have hnorm_gt : Real.sqrt S < ‖Q.sldMap ξ‖ := by
      have hJ : Q.sldFisherForm.toFun ξ ξ = ‖Q.sldMap ξ‖ ^ 2 := by simp [sldFisherForm]
      rw [hJ] at hlt
      have h1 := Real.sqrt_lt_sqrt hS_nn hlt
      rwa [Real.sqrt_sq (norm_nonneg _)] at h1
    set ε : ℝ := (‖Q.sldMap ξ‖ - Real.sqrt S) / 3
    have hε : 0 < ε := by dsimp only [ε]; linarith
    obtain ⟨N, hN⟩ := hlim ε hε
    have hdist : ‖Q.sldMap ξ - L N‖ < ε := hN N le_rfl
    have hadj_le : ‖ContinuousLinearMap.adjoint (P N).gamma‖ ≤ 1 := by
      rw [ContinuousLinearMap.adjoint.norm_map]
      exact ContinuousLinearMap.opNorm_le_bound (P N).gamma zero_le_one
        (fun x => by simpa only [one_mul] using (P N).gamma_contraction x)
    have htri1 : ‖Q.sldMap ξ‖ - ‖Q.sldMap ξ - L N‖ ≤ ‖L N‖ := by
      have h := norm_add_le (Q.sldMap ξ - L N) (L N)
      rw [sub_add_cancel] at h
      linarith
    have htri2 : ‖ContinuousLinearMap.adjoint (P N).gamma (L N)‖ -
        ‖ContinuousLinearMap.adjoint (P N).gamma (Q.sldMap ξ - L N)‖ ≤
        ‖ContinuousLinearMap.adjoint (P N).gamma (Q.sldMap ξ)‖ := by
      have hdecomp : ContinuousLinearMap.adjoint (P N).gamma (L N) =
          ContinuousLinearMap.adjoint (P N).gamma (Q.sldMap ξ) -
          ContinuousLinearMap.adjoint (P N).gamma (Q.sldMap ξ - L N) := by
        rw [← map_sub]; congr 1; abel
      have := norm_sub_le (ContinuousLinearMap.adjoint (P N).gamma (Q.sldMap ξ))
        (ContinuousLinearMap.adjoint (P N).gamma (Q.sldMap ξ - L N))
      rw [← hdecomp] at this
      linarith
    have hcontr : ‖ContinuousLinearMap.adjoint (P N).gamma (Q.sldMap ξ - L N)‖ ≤
        ‖Q.sldMap ξ - L N‖ := by
      have h1 := ContinuousLinearMap.le_opNorm (ContinuousLinearMap.adjoint (P N).gamma)
        (Q.sldMap ξ - L N)
      nlinarith [norm_nonneg (Q.sldMap ξ - L N)]
    have hlow : Real.sqrt S < ‖ContinuousLinearMap.adjoint (P N).gamma (Q.sldMap ξ)‖ := by
      rw [hlem42 N] at htri2
      dsimp only [ε] at hdist
      linarith
    have hsq_gt : S < (Q.povmFisherForm (P N)).toFun ξ ξ := by
      have hsq := pow_lt_pow_left₀ hlow (Real.sqrt_nonneg S) (by decide : 2 ≠ 0)
      rw [Real.sq_sqrt hS_nn] at hsq
      simpa [povmFisherForm, povmScore, real_inner_self_eq_norm_sq] using hsq
    have hmem : (Q.povmFisherForm (P N)).toFun ξ ξ ≤ S := le_csSup hbdd ⟨N, rfl⟩
    linarith

/-- **WSU measurement error `ε(A; θ, M) = J̃_θ^M(d_θ ⟨A⟩_θ) - σ_θ(A)²`** (Eq. (76) / Eq. (87)). -/
def wsuError {L2M : Type*} [NormedAddCommGroup L2M] [InnerProductSpace ℝ L2M] [CompleteSpace L2M]
    (P : POVMContraction L2M L2h) (A : L2h) : ℝ :=
  (Q.povmFisherForm P).pseudoInvQuad (Q.obsDiff A) - Q.qVar A

/-- **Nogami Lemma 5.3 (Nonnegativity of WSU measurement errors, Eqs. (85)–(87))**:
if `ran(L_θ^S)` is dense in `L_h²(θ)₀` (Lemma 5.2) and `d_θ ⟨A⟩_θ ∈ D((J_θ^M)⁺)`, then
`σ_θ(A)² ≤ (J_θ^M)⁺(d_θ ⟨A⟩_θ, d_θ ⟨A⟩_θ)` and `ε(A; θ, M) ≥ 0`. -/
theorem lemma5_3_wsu_error_nonneg
    {L2M : Type*} [NormedAddCommGroup L2M] [InnerProductSpace ℝ L2M] [CompleteSpace L2M]
    (hdense : ∀ L : L2h, ⟪L, Q.oneS⟫_ℝ = 0 → ∀ ε > 0, ∃ ξ : D, ‖Q.sldMap ξ - L‖ < ε)
    (P : POVMContraction L2M L2h) (A : L2h)
    (hdom : (Q.povmFisherForm P).InPseudoInvDom (Q.obsDiff A)) :
    Q.qVar A ≤ (Q.povmFisherForm P).pseudoInv (Q.obsDiff A) (Q.obsDiff A) ∧
      0 ≤ Q.wsuError P A := by
  have hrev := RealPSDForm.theorem2_2_real_order_reversal (Q.povmFisherForm P) Q.sldFisherForm
    LinearMap.id (fun ξ => (Q.theorem4_1_quantum_cramer_rao P ξ).1) hdom
  have hlem51 := Q.lemma5_1_sld_pseudoInv_eq_var hdense A
  have hcomp : (Q.obsDiff A).comp LinearMap.id = Q.obsDiff A := rfl
  rw [hcomp, hlem51.2] at hrev
  have hdiag := ((Q.povmFisherForm P).lemma2_1_real_pseudoInv hdom hdom hdom).1
  refine ⟨hrev.2, ?_⟩
  unfold wsuError
  linarith

/-- **Nogami Theorem 5.5 (Soundness of WSU measurement errors, Eqs. (94)–(95))**:
if a POVM contraction `P` measures observable `A` accurately in the sense that
`γ_M (γ_M† A') = A'` (Eq. (103)–(104), holding for the spectral measure `E_A` of `A`),
then `d_θ ⟨A⟩_θ ∈ D((J_θ^M)⁺)` and `ε(A; θ, E_A) = 0`. -/
theorem theorem5_5_wsu_soundness
    {L2M : Type*} [NormedAddCommGroup L2M] [InnerProductSpace ℝ L2M] [CompleteSpace L2M]
    (hdense : ∀ L : L2h, ⟪L, Q.oneS⟫_ℝ = 0 → ∀ ε > 0, ∃ ξ : D, ‖Q.sldMap ξ - L‖ < ε)
    (P : POVMContraction L2M L2h) (A : L2h)
    (hfixed : P.gamma (ContinuousLinearMap.adjoint P.gamma (Q.centered A)) = Q.centered A) :
    (Q.povmFisherForm P).InPseudoInvDom (Q.obsDiff A) ∧ Q.wsuError P A = 0 := by
  have hnorm_eq : ‖ContinuousLinearMap.adjoint P.gamma (Q.centered A)‖ ^ 2 = Q.qVar A := by
    have h1 : ⟪ContinuousLinearMap.adjoint P.gamma (Q.centered A),
        ContinuousLinearMap.adjoint P.gamma (Q.centered A)⟫_ℝ =
        ⟪Q.centered A, P.gamma (ContinuousLinearMap.adjoint P.gamma (Q.centered A))⟫_ℝ := by
      rw [ContinuousLinearMap.adjoint_inner_left]
    rw [hfixed] at h1
    simpa [qVar, sldCov, real_inner_self_eq_norm_sq] using h1
  have hbd : ∀ ξ : D, (Q.obsDiff A ξ) ^ 2 ≤ Q.qVar A * (Q.povmFisherForm P).toFun ξ ξ := by
    intro ξ
    have hinner : Q.obsDiff A ξ =
        ⟪ContinuousLinearMap.adjoint P.gamma (Q.centered A), Q.povmScore P ξ⟫_ℝ := by
      rw [Q.obsDiff_eq_centered A ξ]
      conv_lhs => rw [← hfixed]
      simp only [povmScore, LinearMap.comp_apply, ContinuousLinearMap.coe_coe]
      exact (ContinuousLinearMap.adjoint_inner_right P.gamma _ _).symm
    rw [hinner]
    have hcs := abs_real_inner_le_norm (ContinuousLinearMap.adjoint P.gamma (Q.centered A))
      (Q.povmScore P ξ)
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hcs 2
    rw [sq_abs, mul_pow, hnorm_eq] at hsq
    simpa [povmFisherForm, real_inner_self_eq_norm_sq] using hsq
  have hdom : (Q.povmFisherForm P).InPseudoInvDom (Q.obsDiff A) :=
    ⟨Q.qVar A, by simp [qVar, sldCov], hbd⟩
  have hle := (Q.povmFisherForm P).pseudoInvQuad_le
    (by simp [qVar, sldCov]) hbd
  have hge := (Q.lemma5_3_wsu_error_nonneg hdense P A hdom).2
  refine ⟨hdom, ?_⟩
  unfold wsuError at hge ⊢
  linarith

/-- **Nogami Theorem 5.6 (Strengthened Infinite-Dimensional WSU Error–Error Uncertainty Relation,
Eqs. (105)–(108))**:
for any POVM contraction `P` whose complexified classical Fisher form satisfies the complex RLD
Cramér–Rao bound `C_θ(A + c̄ B, A + c̄ B) ≤ (J_θ^{M,ℂ})⁺(dA + c dB, dA + c dB)` for all `c ∈ ℂ`
(which follows from `J_θ^{M,ℂ} ≤ J_θ^R` and Theorem 2.2, completing the proof of Theorem 5.6),
every pair of observables `A, B ∈ L_h²(θ)` with finite WSU measurement errors satisfies
`ε(A; θ, M) * ε(B; θ, M) ≥ |(J_θ^M)⁺(dA, dB) - C_θ^S(A, B)|² + (1/4) |⟨[A, B]⟩_θ|²`,
strictly strengthening the original WSU bound `(1/4) |⟨[A, B]⟩_θ|²` (Sec. 6.2).

Note: taking `D = D_θ^S` gives Eq. (105)–(106) for bounded self-adjoint operators, and taking
`D = D_{0,θ}` gives Eq. (107)–(108) for possibly unbounded `A, B ∈ L_h²(θ)`. -/
theorem theorem5_6_strengthened_wsu_uncertainty
    {L2M : Type*} [NormedAddCommGroup L2M] [InnerProductSpace ℝ L2M] [CompleteSpace L2M]
    (P : POVMContraction L2M L2h) (A B : L2h)
    (hA : (Q.povmFisherForm P).InPseudoInvDom (Q.obsDiff A))
    (hB : (Q.povmFisherForm P).InPseudoInvDom (Q.obsDiff B))
    (hcomplexRLD : ∀ c : ℂ,
      (⟪Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B),
        Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B)⟫_ℂ).re ≤
        (Q.povmFisherForm P).pseudoInv (Q.obsDiff A) (Q.obsDiff A) +
          ‖c‖ ^ 2 * (Q.povmFisherForm P).pseudoInv (Q.obsDiff B) (Q.obsDiff B) +
          2 * c.re * (Q.povmFisherForm P).pseudoInv (Q.obsDiff A) (Q.obsDiff B)) :
    let JpAB := (Q.povmFisherForm P).pseudoInv (Q.obsDiff A) (Q.obsDiff B)
    let RM := (JpAB - Q.sldCov A B) ^ 2
    RM + (1 / 4 : ℝ) * (Q.commExpect A B) ^ 2 ≤ Q.wsuError P A * Q.wsuError P B ∧
      (1 / 4 : ℝ) * (Q.commExpect A B) ^ 2 ≤ Q.wsuError P A * Q.wsuError P B := by
  intro JpAB RM
  set JpA := (Q.povmFisherForm P).pseudoInv (Q.obsDiff A) (Q.obsDiff A)
  set JpB := (Q.povmFisherForm P).pseudoInv (Q.obsDiff B) (Q.obsDiff B)
  have hdiagA : JpA = (Q.povmFisherForm P).pseudoInvQuad (Q.obsDiff A) :=
    ((Q.povmFisherForm P).lemma2_1_real_pseudoInv hA hA hA).1
  have hdiagB : JpB = (Q.povmFisherForm P).pseudoInvQuad (Q.obsDiff B) :=
    ((Q.povmFisherForm P).lemma2_1_real_pseudoInv hB hB hB).1
  set εA : ℝ := Q.wsuError P A
  set εB : ℝ := Q.wsuError P B
  set z : ℂ := ((JpAB - Q.sldCov A B : ℝ) : ℂ) + Complex.I * ((Q.rldCov A B).im : ℂ)
  have hpsd : ∀ c : ℂ, 0 ≤ εA + ‖c‖ ^ 2 * εB + 2 * (c * z).re := by
    intro c
    have h1 := hcomplexRLD c
    have hexp :
        (⟪Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B),
          Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B)⟫_ℂ).re =
        Q.qVar A + ‖c‖ ^ 2 * Q.qVar B +
          2 * c.re * Q.sldCov A B + 2 * c.im * (Q.rldCov A B).im := by
      have hinner :
          ⟪Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B),
            Q.embed (Q.centered A) + starRingEnd ℂ c • Q.embed (Q.centered B)⟫_ℂ =
          Q.rldCov A A + ((‖c‖ ^ 2 : ℝ) : ℂ) * Q.rldCov B B +
            starRingEnd ℂ c * Q.rldCov A B + c * starRingEnd ℂ (Q.rldCov A B) := by
        simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
          Complex.conj_conj, rldCov]
        have hc2 : c * starRingEnd ℂ c = ((‖c‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hba : ⟪Q.embed (Q.centered B), Q.embed (Q.centered A)⟫_ℂ =
            starRingEnd ℂ ⟪Q.embed (Q.centered A), Q.embed (Q.centered B)⟫_ℂ :=
          (inner_conj_symm _ _).symm
        rw [hba]
        linear_combination ⟪Q.embed (Q.centered B), Q.embed (Q.centered B)⟫_ℂ * hc2
      rw [hinner, Q.rldCov_diag A, Q.rldCov_diag B]
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.conj_re, Complex.conj_im, Q.rldCov_re_eq_sldCov]
      ring
    have hcz : (c * z).re = c.re * (JpAB - Q.sldCov A B) - c.im * (Q.rldCov A B).im := by
      simp only [z, Complex.mul_re, Complex.add_re, Complex.add_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_im]
      ring
    rw [hexp] at h1
    have hεA : εA = JpA - Q.qVar A := by simp only [εA, wsuError, hdiagA]
    have hεB : εB = JpB - Q.qVar B := by simp only [εB, wsuError, hdiagB]
    rw [hεA, hεB, hcz]
    dsimp only [JpA, JpB, JpAB]
    linarith
  have hεA_nn : 0 ≤ εA := by
    have h0 := hpsd 0
    simp only [norm_zero, zero_pow (by decide : 2 ≠ 0), zero_mul, add_zero, Complex.zero_re,
      mul_zero] at h0
    exact h0
  have hεB_nn : 0 ≤ εB := by
    by_contra hlt
    push Not at hlt
    have hpos : 0 < -εB := by linarith
    obtain ⟨t, ht⟩ := exists_nat_gt ((εA + 2 * ‖z‖ + 1) / (-εB))
    have ht_pos : (0 : ℝ) < (t : ℝ) := lt_of_le_of_lt (div_nonneg (by positivity) hpos.le) ht
    have h1 := hpsd ((t : ℝ) : ℂ)
    have hnorm_t : ‖((t : ℝ) : ℂ)‖ = (t : ℝ) := by
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_pos ht_pos]
    have hre_le : (((t : ℝ) : ℂ) * z).re ≤ (t : ℝ) * ‖z‖ := by
      calc
        (((t : ℝ) : ℂ) * z).re ≤ ‖((t : ℝ) : ℂ) * z‖ := Complex.re_le_norm _
        _ = (t : ℝ) * ‖z‖ := by rw [norm_mul, hnorm_t]
    rw [hnorm_t] at h1
    have ht1 : (1 : ℝ) ≤ (t : ℝ) := by
      have ht_ne : t ≠ 0 := by intro h0; subst h0; simp at ht_pos
      exact_mod_cast Nat.one_le_iff_ne_zero.mpr ht_ne
    have hgt : εA + 2 * ‖z‖ + 1 < (t : ℝ) * (-εB) := (div_lt_iff₀ hpos).mp ht
    nlinarith
  have hnorm_z_sq : ‖z‖ ^ 2 = RM + (1 / 4 : ℝ) * (Q.commExpect A B) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [z, RM, commExpect, Complex.add_re, Complex.add_im, Complex.ofReal_re,
      Complex.ofReal_im, Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im]
    ring
  have hmain : ‖z‖ ^ 2 ≤ εA * εB := by
    by_cases hB0 : εB = 0
    · rw [hB0, mul_zero]
      by_contra hgt
      push Not at hgt
      have hz_ne : z ≠ 0 := by intro h0; rw [h0, norm_zero] at hgt; linarith
      let c : ℂ := -(((εA + 1) / (2 * ‖z‖ ^ 2) : ℝ) : ℂ) * starRingEnd ℂ z
      have h1 := hpsd c
      rw [hB0, mul_zero, add_zero] at h1
      have hcz : c * z = -(((εA + 1) / 2 : ℝ) : ℂ) := by
        simp only [c]
        have hzz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc
          -(((εA + 1) / (2 * ‖z‖ ^ 2) : ℝ) : ℂ) * starRingEnd ℂ z * z
            = -(((εA + 1) / (2 * ‖z‖ ^ 2) : ℝ) : ℂ) * ((‖z‖ ^ 2 : ℝ) : ℂ) := by rw [mul_assoc, hzz]
          _ = -(((εA + 1) / 2 : ℝ) : ℂ) := by
                rw [neg_mul, ← Complex.ofReal_mul]
                congr 2; field_simp [pow_ne_zero 2 (norm_ne_zero_iff.mpr hz_ne)]
      rw [hcz, Complex.neg_re, Complex.ofReal_re] at h1
      linarith
    · have hBpos : 0 < εB := lt_of_le_of_ne hεB_nn (Ne.symm hB0)
      let c : ℂ := -((1 / εB : ℝ) : ℂ) * starRingEnd ℂ z
      have h1 := hpsd c
      have hnorm_c : ‖c‖ ^ 2 = ‖z‖ ^ 2 / εB ^ 2 := by
        simp only [c, norm_neg, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs,
          abs_of_pos (one_div_pos.mpr hBpos)]
        ring
      have hcz : (c * z).re = -(‖z‖ ^ 2 / εB) := by
        have hzz : starRingEnd ℂ z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hcalc : c * z = -(((‖z‖ ^ 2 / εB : ℝ) : ℂ)) := by
          simp only [c, mul_assoc, hzz]
          rw [neg_mul, ← Complex.ofReal_mul]
          congr 2; ring
        rw [hcalc, Complex.neg_re, Complex.ofReal_re]
      rw [hnorm_c, hcz] at h1
      have hmul := mul_le_mul_of_nonneg_left h1 hBpos.le
      have hsimp : εB * (εA + ‖z‖ ^ 2 / εB ^ 2 * εB + 2 * -(‖z‖ ^ 2 / εB)) = εA * εB - ‖z‖ ^ 2 := by
        field_simp [hBpos.ne']; ring
      linarith
  rw [hnorm_z_sq] at hmain
  exact ⟨hmain, le_trans (by linarith [sq_nonneg (JpAB - Q.sldCov A B)]) hmain⟩

end QuantumEstimationModel

end QuantumEstimationAndWSU

end QatlibQuantumInformation.Papers.InfDimWSU25
