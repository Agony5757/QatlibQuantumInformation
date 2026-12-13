module

public import QatlibQuantumInformation.Papers.UnsharpJM03.UnsharpJointMeas

/-!
# What is nonclassical about uncertainty relations?

Formalization of the main results of
L. Catani, M. Leifer, J. H. Scala, D. Schmid, and R. W. Spekkens,
*What is nonclassical about uncertainty relations?*,
Phys. Rev. Lett. 129, 240401 (2022), arXiv:2207.11779v2.

## Main results

- `qubit_xyz_eq2`, `qubit_zx_eq1`: the quantum XYZ-uncertainty relation
  `⟨X⟩² + ⟨Y⟩² + ⟨Z⟩² ≤ 1` (Eq. 2) and the ZX form `⟨X⟩² + ⟨Z⟩² ≤ 1` (Eq. 1) for every qubit
  state, with the variance forms `ΔX² + ΔZ² ≥ 1` and `ΔX² + ΔY² + ΔZ² ≥ 2` (Appendix D).
- `depolarized_zx_eq4`: the ZX relation `⟨X⟩² + ⟨Z⟩² ≤ (1 − η)²` of the η-depolarized qubit
  theory (Eq. 4).
- `four_ontic_bound`, `noncontextual_bound_eq12`: in any operational theory, a state whose
  `A₂₁`-orbit is realizable (Eqs. 10–11) that is reproduced by a preparation-noncontextual
  ontological model with finite ontic state space satisfies `|⟨X⟩| + |⟨Z⟩| ≤ 1` (Eq. 12).
  The proof follows Appendix A; the outcome-deterministic reduction of Ref. [41] is carried out
  explicitly by fine-graining the ontic state space.
- `tightQuad` (Eqs. A35–A38): a one-parameter family of quadruples saturating the bound.
- `orbit_eq10`, `orbit_eq11`, `qubit_violation`, `qubit_no_noncontextual_model`: every qubit
  state has a realizable `A₂₁`-orbit, the state with Bloch vector `(1/√2, 0, 1/√2)` attains
  `|⟨X⟩| + |⟨Z⟩| = √2`, and qubit theory admits no such noncontextual model.

## Scope note

The three-measurement bound (Eq. C7), for which the paper gives no analytic proof, the
alternative derivation through the linear program of Ref. [41] (Appendix B), and the ZX
relations of the stabilizer, gbit and simplicial foil theories (Eqs. 3, 5, 6) are not
formalized.
-/

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.NonclassUR22

open Matrix Complex
open scoped BigOperators ComplexOrder
open QatlibQuantumInformation.Papers.UnsharpJM03

/-! ### Qubit expectation values and the ZX / XYZ relations (Eqs. 1–2, Appendix D) -/

/-- Expectation value `⟨A⟩_ρ = Tr(ρA)` of a qubit observable `A` in a state `ρ`. -/
def qubitExp (ρ A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := (ρ * A).trace.re

/-- Variance `ΔA² = ⟨A²⟩ − ⟨A⟩²` of a qubit observable. -/
def qubitVar (ρ A : Matrix (Fin 2) (Fin 2) ℂ) : ℝ := qubitExp ρ (A * A) - qubitExp ρ A ^ 2

/-- Pauli expectation values of a Bloch-represented operator: `⟨σ₁⟩ = v₀`, `⟨σ₂⟩ = v₁`,
`⟨σ₃⟩ = v₂`. -/
theorem qubitExp_pauli (c : ℝ) (v : Fin 3 → ℝ) :
    qubitExp (qubitOp c v) pauliX = v 0 ∧ qubitExp (qubitOp c v) pauliY = v 1 ∧
      qubitExp (qubitOp c v) pauliZ = v 2 := by
  have h := qubitOp_blochVec c v
  exact ⟨by rw [show qubitExp (qubitOp c v) pauliX = blochVec (qubitOp c v) 0 from rfl, h],
    by rw [show qubitExp (qubitOp c v) pauliY = blochVec (qubitOp c v) 1 from rfl, h],
    by rw [show qubitExp (qubitOp c v) pauliZ = blochVec (qubitOp c v) 2 from rfl, h]⟩

/-- Every positive qubit operator is the Bloch combination of its trace and Bloch vector. -/
theorem posSemidef_eq_bloch (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef) :
    ρ = qubitOp (blochScalar ρ) (blochVec ρ) :=
  herm_eq_qubitOp_bloch ρ hρ.isHermitian

theorem trace_one_blochScalar (ρ : Matrix (Fin 2) (Fin 2) ℂ) (htr : ρ.trace = 1) :
    blochScalar ρ = 1 := by
  simp [blochScalar, htr]

theorem posSemidef_blochVec_le (ρ : Matrix (Fin 2) (Fin 2) ℂ) (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : r3Norm (blochVec ρ) ≤ 1 := by
  have h := posSemidef_r3Norm_blochVec_le ρ hρ
  rw [trace_one_blochScalar ρ htr] at h
  exact h

theorem bloch_xyz_le_one {v : Fin 3 → ℝ} (hv : r3Norm v ≤ 1) : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ 1 := by
  have h2 : r3Norm v ^ 2 ≤ 1 := by nlinarith [r3Norm_nonneg v]
  rw [r3Norm_sq] at h2
  simp only [r3NormSq] at h2
  exact h2

/-- **Eq. (2)**: quantum XYZ-uncertainty relation `⟨X⟩² + ⟨Y⟩² + ⟨Z⟩² ≤ 1` for every qubit
state (the Bloch ball). -/
theorem qubit_xyz_eq2 {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    qubitExp ρ pauliX ^ 2 + qubitExp ρ pauliY ^ 2 + qubitExp ρ pauliZ ^ 2 ≤ 1 := by
  rw [posSemidef_eq_bloch ρ hρ, trace_one_blochScalar ρ htr]
  obtain ⟨e1, e2, e3⟩ := qubitExp_pauli (1 : ℝ) (blochVec ρ)
  rw [e1, e2, e3]
  exact bloch_xyz_le_one (posSemidef_blochVec_le ρ hρ htr)

/-- **Eq. (1)**: quantum ZX-uncertainty relation `⟨X⟩² + ⟨Z⟩² ≤ 1` for every qubit state. -/
theorem qubit_zx_eq1 {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1) :
    qubitExp ρ pauliX ^ 2 + qubitExp ρ pauliZ ^ 2 ≤ 1 := by
  have h := qubit_xyz_eq2 hρ htr
  nlinarith [sq_nonneg (qubitExp ρ pauliY)]

theorem pauliX_sq : pauliX * pauliX = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliX, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliY_sq : pauliY * pauliY = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliY, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliZ_sq : pauliZ * pauliZ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliZ, Matrix.mul_apply, Fin.sum_univ_two]

theorem qubitExp_one {ρ : Matrix (Fin 2) (Fin 2) ℂ} (htr : ρ.trace = 1) : qubitExp ρ 1 = 1 := by
  simp [qubitExp, htr]

/-- `ΔX² = 1 − ⟨X⟩²` (Appendix D), using `X² = I`. -/
theorem qubitVar_pauliX {ρ : Matrix (Fin 2) (Fin 2) ℂ} (htr : ρ.trace = 1) :
    qubitVar ρ pauliX = 1 - qubitExp ρ pauliX ^ 2 := by
  unfold qubitVar
  rw [pauliX_sq, qubitExp_one htr]

/-- `ΔZ² = 1 − ⟨Z⟩²` (Appendix D), using `Z² = I`. -/
theorem qubitVar_pauliZ {ρ : Matrix (Fin 2) (Fin 2) ℂ} (htr : ρ.trace = 1) :
    qubitVar ρ pauliZ = 1 - qubitExp ρ pauliZ ^ 2 := by
  unfold qubitVar
  rw [pauliZ_sq, qubitExp_one htr]

/-- `ΔY² = 1 − ⟨Y⟩²` (Appendix D), using `Y² = I`. -/
theorem qubitVar_pauliY {ρ : Matrix (Fin 2) (Fin 2) ℂ} (htr : ρ.trace = 1) :
    qubitVar ρ pauliY = 1 - qubitExp ρ pauliY ^ 2 := by
  unfold qubitVar
  rw [pauliY_sq, qubitExp_one htr]

/-- **Eq. (D4)**: variance form `ΔX² + ΔZ² ≥ 1` of the ZX relation. -/
theorem qubit_var_xz_ge_one {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : 1 ≤ qubitVar ρ pauliX + qubitVar ρ pauliZ := by
  rw [qubitVar_pauliX htr, qubitVar_pauliZ htr]
  have h := qubit_zx_eq1 hρ htr
  linarith

/-- **Eq. (D3)**: variance form `ΔX² + ΔY² + ΔZ² ≥ 2` of the XYZ relation. -/
theorem qubit_var_xyz_ge_two {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef)
    (htr : ρ.trace = 1) : 2 ≤ qubitVar ρ pauliX + qubitVar ρ pauliY + qubitVar ρ pauliZ := by
  rw [qubitVar_pauliX htr, qubitVar_pauliY htr, qubitVar_pauliZ htr]
  have h := qubit_xyz_eq2 hρ htr
  linarith

/-- Linearity of the Bloch parametrization in the operator. -/
theorem qubitOp_add (c c' : ℝ) (v v' : Fin 3 → ℝ) :
    qubitOp c v + qubitOp c' v' = qubitOp (c + c') (v + v') := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitOp, pauliDot, Pi.add_apply] <;> ring

/-- Scaling of the Bloch parametrization. -/
theorem smul_qubitOp (t : ℝ) (c : ℝ) (v : Fin 3 → ℝ) :
    t • qubitOp c v = qubitOp (t * c) (t • v) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitOp, pauliDot, Pi.smul_apply, smul_eq_mul, Complex.ofReal_mul] <;> ring

theorem one_eq_qubitOp : (1 : Matrix (Fin 2) (Fin 2) ℂ) = qubitOp 2 0 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [qubitOp, pauliDot]

/-- The η-depolarizing map `D_η(ρ) = (1 − η)ρ + η I/2` scales the Bloch vector by `1 − η`. -/
theorem depolarize_qubitOp (η : ℝ) (v : Fin 3 → ℝ) :
    (1 - η) • qubitOp 1 v + (η / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) = qubitOp 1 ((1 - η) • v) := by
  rw [one_eq_qubitOp, smul_qubitOp, smul_qubitOp, qubitOp_add]
  have hc : (1 - η) * 1 + (η / 2 : ℝ) * 2 = 1 := by ring
  have hv : (1 - η) • v + (η / 2 : ℝ) • (0 : Fin 3 → ℝ) = (1 - η) • v := by simp
  rw [hc, hv]

/-- **Eq. (4)**: ZX relation `⟨X⟩² + ⟨Z⟩² ≤ (1 − η)²` of the η-depolarized qubit theory. -/
theorem depolarized_zx_eq4 {ρ : Matrix (Fin 2) (Fin 2) ℂ} (hρ : ρ.PosSemidef) (htr : ρ.trace = 1)
    (η : ℝ) :
    qubitExp ((1 - η) • ρ + (η / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliX ^ 2 +
      qubitExp ((1 - η) • ρ + (η / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) pauliZ ^ 2 ≤
        (1 - η) ^ 2 := by
  rw [posSemidef_eq_bloch ρ hρ, trace_one_blochScalar ρ htr, depolarize_qubitOp]
  obtain ⟨e1, e2, e3⟩ := qubitExp_pauli (1 : ℝ) ((1 - η) • blochVec ρ)
  rw [e1, e3]
  simp [Pi.smul_apply, smul_eq_mul]
  have hxz : blochVec ρ 0 ^ 2 + blochVec ρ 2 ^ 2 ≤ 1 := by
    have h := bloch_xyz_le_one (posSemidef_blochVec_le ρ hρ htr)
    nlinarith [sq_nonneg (blochVec ρ 1)]
  nlinarith [sq_nonneg (1 - η)]

/-! ### Ontological models: the noncontextual bound (Eq. 12, Appendix A) -/

section Ontological

variable {Ont : Type} [Fintype Ont]

/-- Expectation of a binary observable with response function `ξ` (probability of the outcome
`+1`) in the ontic distribution `μ`: `⟨·⟩ = ∑_o (2ξ(o) − 1) μ(o)` (Eqs. 7, A1–A2). -/
def onticExp (ξ μ : Ont → ℝ) : ℝ := ∑ o, (2 * ξ o - 1) * μ o

/-- Outcome probability `P(+1 | ·) = ∑_o ξ(o) μ(o)`. -/
def onticProb (ξ μ : Ont → ℝ) : ℝ := ∑ o, ξ o * μ o

/-- `P(+1|·) = (⟨·⟩ + 1)/2` for a normalized ontic distribution (Eq. B2). -/
theorem onticProb_eq (ξ μ : Ont → ℝ) (hμ : ∑ o, μ o = 1) :
    onticProb ξ μ = (onticExp ξ μ + 1) / 2 := by
  have h1 : onticExp ξ μ + ∑ o, μ o = 2 * onticProb ξ μ := by
    unfold onticExp onticProb
    rw [Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun o _ => by ring
  rw [hμ] at h1
  rw [h1]
  ring

/-- Sign pattern of `⟨X⟩` along the `A₂₁`-orbit (Eq. 10): `⟨X⟩₁ = −⟨X⟩₂ = −⟨X⟩₃ = ⟨X⟩₄`. -/
def signX : Fin 4 → ℝ := ![1, -1, -1, 1]

/-- Sign pattern of `⟨Z⟩` along the `A₂₁`-orbit (Eq. 10): `⟨Z⟩₁ = ⟨Z⟩₂ = −⟨Z⟩₃ = −⟨Z⟩₄`. -/
def signZ : Fin 4 → ℝ := ![1, 1, -1, -1]

/-- Response function for the outcome `+1` of `X` on the four-region ontic state space
`(X, Z) ∈ {(−,+), (+,+), (−,−), (+,−)}` (Eq. A9). -/
def respX : Fin 4 → ℝ := ![0, 1, 0, 1]

/-- Response function for the outcome `+1` of `Z` on the four-region ontic state space
(Eq. A10). -/
def respZ : Fin 4 → ℝ := ![1, 1, 0, 0]

/-- **Appendix A (Eqs. A11–A33)**: four distributions `μ₁, …, μ₄` on the four-region ontic
state space that satisfy the equal-predictability condition (A4)–(A5) and the preparation
noncontextuality constraint (A6) obey `|⟨X⟩₁| + |⟨Z⟩₁| ≤ 1`. -/
theorem four_ontic_bound (μ : Fin 4 → Fin 4 → ℝ)
    (hμ0 : ∀ k i, 0 ≤ μ k i) (hμ1 : ∀ k, ∑ i, μ k i = 1)
    (hX : ∀ k, onticExp respX (μ k) = signX k * onticExp respX (μ 0))
    (hZ : ∀ k, onticExp respZ (μ k) = signZ k * onticExp respZ (μ 0))
    (hnc : ∀ i, μ 0 i + μ 2 i = μ 1 i + μ 3 i) :
    |onticExp respX (μ 0)| + |onticExp respZ (μ 0)| ≤ 1 := by
  have key : ∀ k, onticExp respX (μ k) + onticExp respZ (μ k) ≤ 1 := by
    intro k
    have hX1 := hX 1
    have hX2 := hX 2
    have hX3 := hX 3
    have hZ1 := hZ 1
    have hZ2 := hZ 2
    have hZ3 := hZ 3
    have hs0 := hμ1 0
    have hs1 := hμ1 1
    have hs2 := hμ1 2
    have hs3 := hμ1 3
    have hn0 := hnc 0
    have hn1 := hnc 1
    have hn2 := hnc 2
    have hn3 := hnc 3
    have h00 := hμ0 0 0
    have h01 := hμ0 0 1
    have h02 := hμ0 0 2
    have h03 := hμ0 0 3
    have h10 := hμ0 1 0
    have h11 := hμ0 1 1
    have h12 := hμ0 1 2
    have h13 := hμ0 1 3
    have h20 := hμ0 2 0
    have h21 := hμ0 2 1
    have h22 := hμ0 2 2
    have h23 := hμ0 2 3
    have h30 := hμ0 3 0
    have h31 := hμ0 3 1
    have h32 := hμ0 3 2
    have h33 := hμ0 3 3
    fin_cases k <;>
      simp [signX, signZ, respX, respZ, onticExp, Fin.sum_univ_four] at hX1 hX2 hX3 hZ1 hZ2 hZ3 hs0 hs1 hs2 hs3 hn0 hn1 hn2 hn3 ⊢ <;>
      linarith
  rcases le_or_gt 0 (onticExp respX (μ 0)) with hx | hx
  · rcases le_or_gt 0 (onticExp respZ (μ 0)) with hz | hz
    · rw [abs_of_nonneg hx, abs_of_nonneg hz]
      exact key 0
    · rw [abs_of_nonneg hx, abs_of_neg hz]
      have hk := key 3
      have hX3 := hX 3
      have hZ3 := hZ 3
      norm_num [signX, signZ] at hX3 hZ3
      linarith
  · rcases le_or_gt 0 (onticExp respZ (μ 0)) with hz | hz
    · rw [abs_of_neg hx, abs_of_nonneg hz]
      have hk := key 1
      have hX1 := hX 1
      have hZ1 := hZ 1
      norm_num [signX, signZ] at hX1 hZ1
      linarith
    · rw [abs_of_neg hx, abs_of_neg hz]
      have hk := key 2
      have hX2 := hX 2
      have hZ2 := hZ 2
      norm_num [signX, signZ] at hX2 hZ2
      linarith

/-- Fine-graining weights (Ref. [41]): an ontic state `o` with response probabilities
`ξ_X(o) = x`, `ξ_Z(o) = z` is split into the four deterministic outcome assignments with weights
`(1−x)z`, `xz`, `(1−x)(1−z)`, `x(1−z)`. -/
def fineWeight (x z : ℝ) : Fin 4 → ℝ :=
  ![(1 - x) * z, x * z, (1 - x) * (1 - z), x * (1 - z)]

theorem fineWeight_nonneg {x z : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hz0 : 0 ≤ z) (hz1 : z ≤ 1) :
    ∀ i, 0 ≤ fineWeight x z i := by
  intro i
  fin_cases i <;> simp [fineWeight] <;>
    nlinarith [mul_nonneg (sub_nonneg.mpr hx1) hz0, mul_nonneg hx0 hz0,
      mul_nonneg (sub_nonneg.mpr hx1) (sub_nonneg.mpr hz1), mul_nonneg hx0 (sub_nonneg.mpr hz1)]

theorem fineWeight_sum (x z : ℝ) : ∑ i, fineWeight x z i = 1 := by
  simp [fineWeight, Fin.sum_univ_four]
  ring

theorem fineWeight_respX (x z : ℝ) : ∑ i, respX i * fineWeight x z i = x := by
  simp [fineWeight, respX, Fin.sum_univ_four]
  ring

theorem fineWeight_respZ (x z : ℝ) : ∑ i, respZ i * fineWeight x z i = z := by
  simp [fineWeight, respZ, Fin.sum_univ_four]
  ring

/-- The distribution on the four deterministic regions obtained by fine-graining `μ`. -/
def aggregate (ξX ξZ : Ont → ℝ) (μ : Ont → ℝ) : Fin 4 → ℝ :=
  fun i => ∑ o, μ o * fineWeight (ξX o) (ξZ o) i

theorem sum_two_mul_sub_one (r w : Fin 4 → ℝ) :
    ∑ i, (2 * r i - 1) * w i = 2 * (∑ i, r i * w i) - ∑ i, w i := by
  symm
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- The fine-grained model reproduces the expectation values of the original model. -/
theorem aggregate_exp_gen (ξX ξZ : Ont → ℝ) (μ : Ont → ℝ) (r : Fin 4 → ℝ) (ψ : Ont → ℝ)
    (hr : ∀ o, ∑ i, r i * fineWeight (ξX o) (ξZ o) i = ψ o) :
    onticExp r (aggregate ξX ξZ μ) = onticExp ψ μ := by
  unfold onticExp aggregate
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun o _ => ?_
  have step1 : ∀ i : Fin 4, (2 * r i - 1) * (μ o * fineWeight (ξX o) (ξZ o) i) =
      μ o * ((2 * r i - 1) * fineWeight (ξX o) (ξZ o) i) := fun i => by ring
  simp only [step1, ← Finset.mul_sum, sum_two_mul_sub_one, hr, fineWeight_sum]
  ring

theorem aggregate_nonneg (ξX ξZ : Ont → ℝ) (hξX : ∀ o, 0 ≤ ξX o ∧ ξX o ≤ 1)
    (hξZ : ∀ o, 0 ≤ ξZ o ∧ ξZ o ≤ 1) {μ : Ont → ℝ} (hμ : ∀ o, 0 ≤ μ o) :
    ∀ i, 0 ≤ aggregate ξX ξZ μ i := fun i =>
  Finset.sum_nonneg fun o _ =>
    mul_nonneg (hμ o) (fineWeight_nonneg (hξX o).1 (hξX o).2 (hξZ o).1 (hξZ o).2 i)

theorem aggregate_sum (ξX ξZ : Ont → ℝ) (μ : Ont → ℝ) (hμ : ∑ o, μ o = 1) :
    ∑ i, aggregate ξX ξZ μ i = 1 := by
  unfold aggregate
  rw [Finset.sum_comm (f := fun (i : Fin 4) (o : Ont) => μ o * fineWeight (ξX o) (ξZ o) i)]
  have h1 : ∀ o : Ont, ∑ i, μ o * fineWeight (ξX o) (ξZ o) i = μ o := fun o => by
    rw [← Finset.mul_sum, fineWeight_sum, mul_one]
  simp only [h1]
  exact hμ

/-- Fine-graining preserves the preparation-noncontextuality constraint (A6). -/
theorem aggregate_nc (ξX ξZ : Ont → ℝ) (μ : Fin 4 → Ont → ℝ)
    (hnc : ∀ o, μ 0 o + μ 2 o = μ 1 o + μ 3 o) (i : Fin 4) :
    aggregate ξX ξZ (μ 0) i + aggregate ξX ξZ (μ 2) i =
      aggregate ξX ξZ (μ 1) i + aggregate ξX ξZ (μ 3) i := by
  unfold aggregate
  rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun o _ => ?_
  rw [← add_mul, ← add_mul, hnc o]

/-- **Eq. (12)** (main result): in any operational theory, if a state `s₁` has a realizable
`A₂₁`-orbit — equal predictability counterparts (Eq. 10) and the operational equivalence
(Eq. 11) — then a preparation-noncontextual ontological model with finite ontic state space
that reproduces its statistics obeys `|⟨X⟩₁| + |⟨Z⟩₁| ≤ 1`. -/
theorem noncontextual_bound_eq12 (ξX ξZ : Ont → ℝ)
    (hξX : ∀ o, 0 ≤ ξX o ∧ ξX o ≤ 1) (hξZ : ∀ o, 0 ≤ ξZ o ∧ ξZ o ≤ 1)
    (μ : Fin 4 → Ont → ℝ) (hμ0 : ∀ k o, 0 ≤ μ k o) (hμ1 : ∀ k, ∑ o, μ k o = 1)
    (hX : ∀ k, onticExp ξX (μ k) = signX k * onticExp ξX (μ 0))
    (hZ : ∀ k, onticExp ξZ (μ k) = signZ k * onticExp ξZ (μ 0))
    (hnc : ∀ o, μ 0 o + μ 2 o = μ 1 o + μ 3 o) :
    |onticExp ξX (μ 0)| + |onticExp ξZ (μ 0)| ≤ 1 := by
  have haggX : ∀ k, onticExp respX (aggregate ξX ξZ (μ k)) = onticExp ξX (μ k) :=
    fun k => aggregate_exp_gen ξX ξZ (μ k) respX ξX (fun o => fineWeight_respX (ξX o) (ξZ o))
  have haggZ : ∀ k, onticExp respZ (aggregate ξX ξZ (μ k)) = onticExp ξZ (μ k) :=
    fun k => aggregate_exp_gen ξX ξZ (μ k) respZ ξZ (fun o => fineWeight_respZ (ξX o) (ξZ o))
  rw [← haggX 0, ← haggZ 0]
  refine four_ontic_bound (fun k => aggregate ξX ξZ (μ k))
    (fun k i => aggregate_nonneg ξX ξZ hξX hξZ (hμ0 k) i)
    (fun k => aggregate_sum ξX ξZ (μ k) (hμ1 k)) ?_ ?_ (fun i => aggregate_nc ξX ξZ μ hnc i)
  · intro k
    rw [haggX k, haggX 0]
    exact hX k
  · intro k
    rw [haggZ k, haggZ 0]
    exact hZ k

/-- **Eqs. (A35)–(A38)**: a one-parameter family of quadruples of distributions saturating
the bound, indexed by `u = (u₀ − 1/2)/2 ∈ [−1/4, 1/4]`. -/
def tightQuad (u : ℝ) : Fin 4 → Fin 4 → ℝ :=
  ![![1 / 4 + u, 1 / 2, 0, 1 / 4 - u],
    ![1 / 2, 1 / 4 + u, 1 / 4 - u, 0],
    ![1 / 4 - u, 0, 1 / 2, 1 / 4 + u],
    ![0, 1 / 4 - u, 1 / 4 + u, 1 / 2]]

theorem tightQuad_nonneg {u : ℝ} (hu : -1 / 4 ≤ u) (hu' : u ≤ 1 / 4) :
    ∀ k i, 0 ≤ tightQuad u k i := by
  intro k i
  fin_cases k <;> fin_cases i <;>
    simp [tightQuad] <;>
    linarith

theorem tightQuad_sum (u : ℝ) : ∀ k, ∑ i, tightQuad u k i = 1 := by
  intro k
  fin_cases k <;>
    simp [tightQuad, Fin.sum_univ_four] <;>
    ring

theorem tightQuad_hX (u : ℝ) :
    ∀ k, onticExp respX (tightQuad u k) = signX k * onticExp respX (tightQuad u 0) := by
  intro k
  fin_cases k <;>
    simp [signX, respX, onticExp, Fin.sum_univ_four, tightQuad] <;>
    ring

theorem tightQuad_hZ (u : ℝ) :
    ∀ k, onticExp respZ (tightQuad u k) = signZ k * onticExp respZ (tightQuad u 0) := by
  intro k
  fin_cases k <;>
    simp [signZ, respZ, onticExp, Fin.sum_univ_four, tightQuad] <;>
    ring

theorem tightQuad_nc (u : ℝ) :
    ∀ i, tightQuad u 0 i + tightQuad u 2 i = tightQuad u 1 i + tightQuad u 3 i := by
  intro i
  fin_cases i <;>
    simp [tightQuad] <;>
    ring

/-- The family saturates `⟨X⟩₁ + ⟨Z⟩₁ = 1`, so the bound (A33) is tight. -/
theorem tightQuad_saturates (u : ℝ) :
    onticExp respX (tightQuad u 0) + onticExp respZ (tightQuad u 0) = 1 := by
  simp [respX, respZ, onticExp, Fin.sum_univ_four, tightQuad]
  ring

end Ontological

/-! ### The qubit `A₂₁`-orbit and the violation of the noncontextual bound -/

/-- The `A₂₁`-orbit of the qubit state with Bloch vector `r = (x, y, z)` (Fig. 3): the Bloch
vectors `(x, y, z)`, `(−x, y, z)`, `(−x, −y, −z)`, `(x, −y, −z)`. -/
def orbitVec (r : Fin 3 → ℝ) : Fin 4 → Fin 3 → ℝ :=
  ![r, ![-r 0, r 1, r 2], ![-r 0, -r 1, -r 2], ![r 0, -r 1, -r 2]]

/-- The four operational states of the orbit. -/
def orbitState (r : Fin 3 → ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ :=
  fun k => qubitOp 1 (orbitVec r k)

theorem orbitVec_norm (r : Fin 3 → ℝ) (k : Fin 4) : r3Norm (orbitVec r k) = r3Norm r := by
  fin_cases k <;>
    simp [orbitVec, r3Norm, r3NormSq]

theorem orbitState_posSemidef {r : Fin 3 → ℝ} (hr : r3Norm r ≤ 1) (k : Fin 4) :
    (orbitState r k).PosSemidef := by
  rw [orbitState, qubitOp_posSemidef_iff, orbitVec_norm]
  exact hr

theorem orbitState_trace (r : Fin 3 → ℝ) (k : Fin 4) : (orbitState r k).trace = 1 := by
  rw [orbitState, qubitOp_trace]
  exact Complex.ofReal_one

theorem orbit_expX (r : Fin 3 → ℝ) (k : Fin 4) :
    qubitExp (orbitState r k) pauliX = signX k * qubitExp (orbitState r 0) pauliX := by
  have hk := (qubitExp_pauli (1 : ℝ) (orbitVec r k)).1
  have h0 := (qubitExp_pauli (1 : ℝ) (orbitVec r 0)).1
  simp [orbitState]
  rw [hk, h0]
  fin_cases k <;>
    simp [orbitVec, signX]

theorem orbit_expZ (r : Fin 3 → ℝ) (k : Fin 4) :
    qubitExp (orbitState r k) pauliZ = signZ k * qubitExp (orbitState r 0) pauliZ := by
  have hk := (qubitExp_pauli (1 : ℝ) (orbitVec r k)).2.2
  have h0 := (qubitExp_pauli (1 : ℝ) (orbitVec r 0)).2.2
  simp [orbitState]
  rw [hk, h0]
  fin_cases k <;>
    simp [orbitVec, signZ]

/-- Equal mixture of two orbit states. -/
theorem midpoint_orbitState (r : Fin 3 → ℝ) (a b : Fin 4) :
    (1 / 2 : ℝ) • orbitState r a + (1 / 2 : ℝ) • orbitState r b =
      qubitOp 1 ((1 / 2 : ℝ) • (orbitVec r a + orbitVec r b)) := by
  simp only [orbitState]
  rw [smul_qubitOp, smul_qubitOp, qubitOp_add]
  have hc : (1 / 2 : ℝ) * 1 + (1 / 2 : ℝ) * 1 = 1 := by ring
  rw [hc, ← smul_add]

/-- **Eq. (11)**: operational equivalence of the orbit — the equal mixtures of the two pairs on
opposite diagonals coincide (both equal the completely mixed state). -/
theorem orbit_eq11 (r : Fin 3 → ℝ) :
    (1 / 2 : ℝ) • orbitState r 0 + (1 / 2 : ℝ) • orbitState r 2 =
      (1 / 2 : ℝ) • orbitState r 1 + (1 / 2 : ℝ) • orbitState r 3 := by
  have h0 : orbitVec r 0 + orbitVec r 2 = 0 := by
    funext i
    fin_cases i <;>
      simp [orbitVec, Pi.add_apply]
  have h1 : orbitVec r 1 + orbitVec r 3 = 0 := by
    funext i
    fin_cases i <;>
      simp [orbitVec, Pi.add_apply]
  rw [midpoint_orbitState, midpoint_orbitState, h0, h1]

/-- The operational equivalence (Eq. 11) is an equality of statistics for every effect. -/
theorem orbit_statistics_eq11 (r : Fin 3 → ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (((1 / 2 : ℝ) • orbitState r 0 + (1 / 2 : ℝ) • orbitState r 2) * M).trace =
      (((1 / 2 : ℝ) • orbitState r 1 + (1 / 2 : ℝ) • orbitState r 3) * M).trace := by
  rw [orbit_eq11]

/-- The Bloch form of the `X`- and `Z`-expectation values of the first orbit state. -/
theorem orbit_exp_zero (r : Fin 3 → ℝ) :
    qubitExp (orbitState r 0) pauliX = r 0 ∧ qubitExp (orbitState r 0) pauliZ = r 2 := by
  obtain ⟨eX, eY, eZ⟩ := qubitExp_pauli (1 : ℝ) (orbitVec r 0)
  constructor
  · show qubitExp (qubitOp 1 (orbitVec r 0)) pauliX = r 0
    rw [eX]
    simp [orbitVec]
  · show qubitExp (qubitOp 1 (orbitVec r 0)) pauliZ = r 2
    rw [eZ]
    simp [orbitVec]

/-- **Main text**: every qubit state has a realizable `A₂₁`-orbit, so a qubit state violating
Eq. (12) rules out a preparation-noncontextual ontological model with finite ontic state space
for its statistics. -/
theorem qubit_no_noncontextual_model {r : Fin 3 → ℝ} (hviol : 1 < |r 0| + |r 2|) :
    ¬ ∃ (Ont : Type) (_ : Fintype Ont) (ξX ξZ : Ont → ℝ) (μ : Fin 4 → Ont → ℝ),
      (∀ o, 0 ≤ ξX o ∧ ξX o ≤ 1) ∧ (∀ o, 0 ≤ ξZ o ∧ ξZ o ≤ 1) ∧
      (∀ k o, 0 ≤ μ k o) ∧ (∀ k, ∑ o, μ k o = 1) ∧
      (∀ o, μ 0 o + μ 2 o = μ 1 o + μ 3 o) ∧
      (∀ k, onticExp ξX (μ k) = qubitExp (orbitState r k) pauliX) ∧
      (∀ k, onticExp ξZ (μ k) = qubitExp (orbitState r k) pauliZ) := by
  rintro ⟨Ont, hOnt, ξX, ξZ, μ, hξX, hξZ, hμ0, hμ1, hnc, hrepX, hrepZ⟩
  have hbound := noncontextual_bound_eq12 ξX ξZ hξX hξZ μ hμ0 hμ1
    (fun k => by rw [hrepX k, hrepX 0]; exact orbit_expX r k)
    (fun k => by rw [hrepZ k, hrepZ 0]; exact orbit_expZ r k) hnc
  rw [hrepX 0, hrepZ 0] at hbound
  obtain ⟨e0, e2⟩ := orbit_exp_zero r
  rw [e0, e2] at hbound
  exact lt_irrefl 1 (lt_of_lt_of_le hviol hbound)

/-- The maximally violating qubit state has Bloch vector `(1/√2, 0, 1/√2)`. -/
def violationVec : Fin 3 → ℝ := ![1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]

theorem sqrt_inv_two_sq : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
  rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]

theorem sqrt_inv_two_eq : (1 : ℝ) / Real.sqrt 2 = Real.sqrt 2 / 2 := by
  rw [div_eq_div_iff (by norm_num) (by positivity), ← sq, Real.sq_sqrt (by norm_num)]
  ring

theorem one_lt_sqrt_two : 1 < Real.sqrt 2 := by
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

theorem violationVec_norm : r3Norm violationVec ≤ 1 := by
  have h : r3NormSq violationVec = 1 := by
    simp only [r3NormSq]
    have h0 : violationVec 0 = 1 / Real.sqrt 2 := rfl
    have h1 : violationVec 1 = (0 : ℝ) := rfl
    have h2 : violationVec 2 = 1 / Real.sqrt 2 := rfl
    rw [h0, h1, h2, sqrt_inv_two_sq]
    ring
  rw [r3Norm, h, Real.sqrt_one]

theorem violationVec_sum : |violationVec 0| + |violationVec 2| = Real.sqrt 2 := by
  have h0 : violationVec 0 = 1 / Real.sqrt 2 := rfl
  have h2 : violationVec 2 = 1 / Real.sqrt 2 := rfl
  rw [h0, h2, abs_of_nonneg (by positivity), sqrt_inv_two_eq]
  ring

/-- **Main text**: the state with Bloch vector `(1/√2, 0, 1/√2)` attains the maximal quantum
violation `|⟨X⟩| + |⟨Z⟩| = √2 > 1` of Eq. (12). -/
theorem qubit_violation :
    |qubitExp (orbitState violationVec 0) pauliX| +
        |qubitExp (orbitState violationVec 0) pauliZ| =
      Real.sqrt 2 := by
  obtain ⟨e0, e2⟩ := orbit_exp_zero violationVec
  rw [e0, e2]
  exact violationVec_sum

/-- **Main text**: qubit theory has `A₂₁`-symmetry and contains a state violating Eq. (12);
hence no preparation-noncontextual ontological model with a finite ontic state space
reproduces the statistics of the `X` and `Z` measurements on its orbit. -/
theorem qubit_theory_no_noncontextual_model :
    ¬ ∃ (Ont : Type) (_ : Fintype Ont) (ξX ξZ : Ont → ℝ) (μ : Fin 4 → Ont → ℝ),
      (∀ o, 0 ≤ ξX o ∧ ξX o ≤ 1) ∧ (∀ o, 0 ≤ ξZ o ∧ ξZ o ≤ 1) ∧
      (∀ k o, 0 ≤ μ k o) ∧ (∀ k, ∑ o, μ k o = 1) ∧
      (∀ o, μ 0 o + μ 2 o = μ 1 o + μ 3 o) ∧
      (∀ k, onticExp ξX (μ k) = qubitExp (orbitState violationVec k) pauliX) ∧
      (∀ k, onticExp ξZ (μ k) = qubitExp (orbitState violationVec k) pauliZ) :=
  qubit_no_noncontextual_model (by rw [violationVec_sum]; exact one_lt_sqrt_two)

end QatlibQuantumInformation.Papers.NonclassUR22
