module

public import QatlibQuantumInformation.Papers.GaussGeomQD11.CovarianceForm

@[expose] public section

/-!
# Gaussian quantum correlations `Q_G` (Sec. 4)

Formalization of Sec. 4 of Gerardo Adesso, Davide Girolami, *Gaussian geometric discord*,
`arXiv:1110.2532v1` (Int. J. Quantum Inf. 9, 1773 (2011)): the Gaussian quantum correlations
`Q_G(Σ_AB) = inf tr[(Σ_AB − σ₁ ⊕ σ₂)²]` over pairs of seed states (Eqs. (15)–(16)) and its
closed form (Eq. (17)).

## Main results
1. `gqcQ_decomp`, `seed_quadric`, `gqcQ_explicit`: `tr[(Σ − σ₁ ⊕ σ₂)²]` as an explicit
   quadratic form; it does not depend on the angles `θ_j`.
2. `gqcQ_lower`, `gqcQ_self`, `gqcQc_eq`: `Q_G = 2(c² + d²)`, attained at `λ_j = 1`, `m₁ = a`,
   `m₂ = b` (the closest classical state is `α ⊕ β`).
3. `gqcPrinted_invariant_counterexample`, `gqcQc_invariants`: the second line of Eq. (17) as
   printed is wrong; the correct invariant form has `det α · det β` in the numerator.
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.GaussGeomQD11

open scoped BigOperators Matrix

/-- Eq. (16): squared Hilbert–Schmidt distance `tr[(Σ_AB − σ₁ ⊕ σ₂)²]`. -/
def gqcQ (a b c d m₁ lam₁ θ₁ m₂ lam₂ θ₂ : ℝ) : ℝ :=
  ((stdForm a b c d - directSum (seed m₁ lam₁ θ₁) (seed m₂ lam₂ θ₂)) *
    (stdForm a b c d - directSum (seed m₁ lam₁ θ₁) (seed m₂ lam₂ θ₂))).trace

/-- Entrywise expansion of `gqcQ`. -/
theorem gqcQ_decomp (a b c d m₁ lam₁ θ₁ m₂ lam₂ θ₂ : ℝ) :
    gqcQ a b c d m₁ lam₁ θ₁ m₂ lam₂ θ₂ =
      (a - seed m₁ lam₁ θ₁ 0 0) ^ 2 + (a - seed m₁ lam₁ θ₁ 1 1) ^ 2
        + 2 * (seed m₁ lam₁ θ₁ 0 1) ^ 2
        + ((b - seed m₂ lam₂ θ₂ 0 0) ^ 2 + (b - seed m₂ lam₂ θ₂ 1 1) ^ 2
          + 2 * (seed m₂ lam₂ θ₂ 0 1) ^ 2)
        + 2 * (c ^ 2 + d ^ 2) := by
  simp [gqcQ, Matrix.trace, Fin.sum_univ_four, stdForm, directSum, seed]
  ring

/-- One seed block contributes a quadratic form that does not depend on `θ`. -/
theorem seed_quadric (a m lam θ : ℝ) (hlam : lam ≠ 0) :
    (a - seed m lam θ 0 0) ^ 2 + (a - seed m lam θ 1 1) ^ 2 + 2 * (seed m lam θ 0 1) ^ 2 =
      2 * a ^ 2 - 2 * a * m * (lam + 1 / lam) + m ^ 2 * (lam ^ 2 + 1 / lam ^ 2) := by
  simp [seed]
  have hc : Real.cos θ ^ 2 = 1 - Real.sin θ ^ 2 := by linarith [Real.sin_sq_add_cos_sq θ]
  field_simp
  rw [hc]
  ring

/-- Eq. (16) restated: `Q_G` is an explicit quadratic form of `(m_j, lam_j)` with no `θ_j`. -/
theorem gqcQ_explicit (a b c d m₁ lam₁ θ₁ m₂ lam₂ θ₂ : ℝ) (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0) :
    gqcQ a b c d m₁ lam₁ θ₁ m₂ lam₂ θ₂ =
      (2 * a ^ 2 - 2 * a * m₁ * (lam₁ + 1 / lam₁) + m₁ ^ 2 * (lam₁ ^ 2 + 1 / lam₁ ^ 2))
        + (2 * b ^ 2 - 2 * b * m₂ * (lam₂ + 1 / lam₂) + m₂ ^ 2 * (lam₂ ^ 2 + 1 / lam₂ ^ 2))
        + 2 * (c ^ 2 + d ^ 2) := by
  rw [gqcQ_decomp, seed_quadric a m₁ lam₁ θ₁ h₁, seed_quadric b m₂ lam₂ θ₂ h₂]

/-- There is no dependence on the angles `θ_j`. -/
theorem gqcQ_theta (a b c d m₁ lam₁ θ₁ m₂ lam₂ θ₂ : ℝ) (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0) :
    gqcQ a b c d m₁ lam₁ θ₁ m₂ lam₂ θ₂ = gqcQ a b c d m₁ lam₁ 0 m₂ lam₂ 0 := by
  rw [gqcQ_explicit _ _ _ _ _ _ _ _ _ _ h₁ h₂, gqcQ_explicit _ _ _ _ _ _ _ _ _ _ h₁ h₂]

/-- Eq. (17), lower bound: `2(c² + d²) ≤ Q_G` for every choice of seed states. -/
theorem gqcQ_lower (a b c d m₁ lam₁ θ₁ m₂ lam₂ θ₂ : ℝ) :
    2 * (c ^ 2 + d ^ 2) ≤ gqcQ a b c d m₁ lam₁ θ₁ m₂ lam₂ θ₂ := by
  rw [gqcQ_decomp]
  nlinarith [sq_nonneg (a - seed m₁ lam₁ θ₁ 0 0), sq_nonneg (a - seed m₁ lam₁ θ₁ 1 1),
    sq_nonneg (seed m₁ lam₁ θ₁ 0 1), sq_nonneg (b - seed m₂ lam₂ θ₂ 0 0),
    sq_nonneg (b - seed m₂ lam₂ θ₂ 1 1), sq_nonneg (seed m₂ lam₂ θ₂ 0 1)]

/-- Equality at `lam_j = 1`, `m₁ = a`, `m₂ = b`: the closest classical state is `α ⊕ β`. -/
theorem gqcQ_self (a b c d θ₁ θ₂ : ℝ) :
    gqcQ a b c d a 1 θ₁ b 1 θ₂ = 2 * (c ^ 2 + d ^ 2) := by
  rw [gqcQ_explicit _ _ _ _ _ _ _ _ _ _ (by norm_num) (by norm_num)]
  ring

/-- Eq. (17): `Q_G(Σ_AB) = 2(c² + d²)`, the infimum over admissible pairs of seed states. -/
theorem gqcQc_eq (a b c d : ℝ) (ha : 1 ≤ a) (hb : 1 ≤ b) :
    ⨅ p : GpovmParam × GpovmParam,
      gqcQ a b c d p.1.m p.1.lam p.1.θ p.2.m p.2.lam p.2.θ = 2 * (c ^ 2 + d ^ 2) := by
  have hbdd : BddBelow (Set.range fun p : GpovmParam × GpovmParam =>
      gqcQ a b c d p.1.m p.1.lam p.1.θ p.2.m p.2.lam p.2.θ) := by
    refine ⟨2 * (c ^ 2 + d ^ 2), ?_⟩
    rintro x ⟨p, rfl⟩
    exact gqcQ_lower a b c d p.1.m p.1.lam p.1.θ p.2.m p.2.lam p.2.θ
  apply le_antisymm
  · apply ciInf_le_of_le hbdd (⟨⟨a, 1, 0, ha, by norm_num⟩, ⟨b, 1, 0, hb, by norm_num⟩⟩ :
      GpovmParam × GpovmParam)
    rw [gqcQ_self a b c d 0 0]
  · refine (le_ciInf_iff hbdd).2 fun p => ?_
    exact gqcQ_lower a b c d p.1.m p.1.lam p.1.θ p.2.m p.2.lam p.2.θ

/-- Example (18), `Q_G` part: for the family `b = a`, `c = a − 1`, `d = 0` one has `Q_G = 2(a − 1)²`. -/
theorem gqcQc_family18 (a : ℝ) (ha : 1 ≤ a) :
    ⨅ p : GpovmParam × GpovmParam,
      gqcQ a a (a - 1) 0 p.1.m p.1.lam p.1.θ p.2.m p.2.lam p.2.θ = 2 * (a - 1) ^ 2 := by
  rw [gqcQc_eq a a (a - 1) 0 ha ha]
  ring

/-- `√(det α det β) = ab` on the standard form with `a, b ≥ 0`. -/
theorem margDet_sqrt (a b : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt ((margA a).det * (margB b).det) = a * b := by
  rw [margA_det, margB_det, show a ^ 2 * b ^ 2 = (a * b) ^ 2 from by ring,
    Real.sqrt_sq (mul_nonneg ha hb)]

/-- Corrected invariant form of Eq. (17): `Q_G = 2(det α · det β + (det γ)² − det Σ)/(ab)`. -/
theorem gqcQc_invariants (a b c d : ℝ) (hab : a * b ≠ 0) :
    2 * ((margA a).det * (margB b).det + (crossAB c d).det ^ 2 - (stdForm a b c d).det)
        / (a * b) = 2 * (c ^ 2 + d ^ 2) := by
  have ha : a ≠ 0 := fun h => hab (by simp [h])
  have hb : b ≠ 0 := fun h => hab (by simp [h])
  rw [margA_det, margB_det, crossAB_det, stdForm_det]
  field_simp
  ring

/-- The second line of Eq. (17) as printed, `2(det α + (det γ)² − det Σ)/√(det α det β)`, is
wrong. Counterexample: `a = b = 2`, `c = d = 1/2` (a valid standard form, `ab − 1 = 3 ≥ c²`)
gives `−5`, while Eq. (17) gives `Q_G = 2(c² + d²) = 1`. -/
theorem gqcPrinted_invariant_counterexample :
    2 * ((margA 2).det + (crossAB (1 / 2) (1 / 2)).det ^ 2 - (stdForm 2 2 (1 / 2) (1 / 2)).det)
        / Real.sqrt ((margA 2).det * (margB 2).det) = -5
      ∧ 2 * ((1 / 2 : ℝ) ^ 2 + (1 / 2) ^ 2) = 1 := by
  have h : Real.sqrt (16 : ℝ) = 4 := by
    have h := Real.sqrt_sq (show (0 : ℝ) ≤ 4 by norm_num)
    norm_num at h
    exact h
  norm_num [margA_det, margB_det, crossAB_det, stdForm_det, h]
