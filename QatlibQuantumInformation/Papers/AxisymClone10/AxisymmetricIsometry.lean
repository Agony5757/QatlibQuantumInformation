module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace
public import Mathlib.LinearAlgebra.Matrix.ConjTranspose
public import Mathlib.Tactic.Positivity

@[expose] public section

/-!
# Axisymmetric 1 -> 2 quantum cloning isometry, fidelity, and Legendre-moment optimization

This module formalizes Sections II–IV (Eqs. (4)–(15) and Table I special cases) of
Karol Bartkiewicz and Adam Miranowicz, *Optimal cloning of qubits given by arbitrary
axisymmetric distribution on Bloch sphere* (arXiv:1007.0780v3; Phys. Rev. A 82, 042330, 2010):

* `blochState`: pure qubit input `|ψ(θ, φ)⟩ = cos(θ/2)|0⟩ + e^{iφ} sin(θ/2)|1⟩`.
* `cloningIsometry`: the symmetric phase-independent `1 -> 2` cloning isometry (Eq. (4) with
  `β_± = 0`, Eq. (26)) mapping `ℂ²` into `ℂ² ⊗ ℂ² ⊗ ℂ²`, proved isometric and clone-swap symmetric.
* `cloneReducedState1`, `cloneReducedState2`, `cloneReducedState_eq`: exact partial trace
  derivation of the single-clone reduced state (corrected Eq. (8)) and unit-trace proof,
  together with `erratum_eq8_trace_ne_one` witnessing the source typo in line 314 of Eq. (8).
* `singleCopyFidelity_eq`: exact single-copy fidelity Eq. (9), independent of azimuthal angle `φ`.
* `avgFidelity` and `singleCopyFidelity_eq_legendre`: exact reduction of the average single-copy
  fidelity to the first two Legendre moments `(a₁, a₂)` of an axisymmetric distribution `g(θ)`.
* `gammaParam`, `omegaParam`, `avgFidelity_le_optimal_interior`, `avgFidelity_eq_optimal_interior`,
  `avgFidelity_le_optimal_boundary`: global maximization over `(α_+, α_-) ∈ ℝ²` proving
  Eqs. (11)–(13) for `|Γ| ≤ 1` and the Fiurášek boundary solution `α_+ = 0, α_- = π/2` (or
  vice versa) for `|Γ| ≥ 1`, plus the UC (`5/6`), PCC, and MPCC specializations of Table I.
* `erratum_eq15_vmf_a2_witness`: witnessing the typo `a₂ = 1 - 3 κ a₁` vs `1 - (3/κ) a₁` in
  Eq. (15) for the von Mises–Fisher distribution.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.AxisymClone10

open scoped BigOperators Matrix

/-- Pure qubit state `|ψ(θ, φ)⟩ = cos(θ/2)|0⟩ + e^{iφ} sin(θ/2)|1⟩` in the computational basis
aligned with the symmetry axis (Eq. (2) of arXiv:1007.0780v3). -/
def blochState (θ φ : ℝ) : Fin 2 → ℂ
  | 0 => (Real.cos (θ / 2) : ℂ)
  | 1 => Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)

/-- Three-qubit computational basis index `q₁ × q₂ × q₃` (clones 1, 2 and ancilla 3). -/
abbrev Qubit3 := Fin 2 × Fin 2 × Fin 2

/-- Symmetric phase-independent `1 -> 2` cloning isometry (Eq. (4) with `β_± = 0`, Eq. (26)):
`|0⟩ ↦ cos α_+ |001⟩ + (sin α_+ / √2)(|010⟩ + |100⟩)`,
`|1⟩ ↦ cos α_- |110⟩ + (sin α_- / √2)(|011⟩ + |101⟩)`. -/
def cloningIsometry (αp αm : ℝ) (ψ : Fin 2 → ℂ) : Qubit3 → ℂ
  | (0, 0, 1) => (Real.cos αp : ℂ) * ψ 0
  | (0, 1, 0) => ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ψ 0
  | (1, 0, 0) => ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ψ 0
  | (1, 1, 0) => (Real.cos αm : ℂ) * ψ 1
  | (0, 1, 1) => ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ψ 1
  | (1, 0, 1) => ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ψ 1
  | (0, 0, 0) => 0
  | (1, 1, 1) => 0

private theorem sqrt_two_sq_complex : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
  exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)

private theorem sin_div_sqrt_two_sq (α : ℝ) :
    (Real.sin α / Real.sqrt 2) ^ 2 = Real.sin α ^ 2 / 2 := by
  rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]

/-- `cloningIsometry αp αm` preserves inner products (is an isometry `ℂ² → ℂ⁸`). -/
theorem cloningIsometry_isometry (αp αm : ℝ) (ψ φ : Fin 2 → ℂ) :
    ∑ q : Qubit3, star (cloningIsometry αp αm ψ q) * cloningIsometry αp αm φ q =
      ∑ i : Fin 2, star (ψ i) * φ i := by
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, cloningIsometry, Complex.star_def,
    map_zero, map_mul, zero_mul, add_zero, zero_add, Complex.conj_ofReal]
  have hp : (Real.cos αp : ℂ) * (Real.cos αp : ℂ) +
      ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) +
      ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    have hR : Real.cos αp ^ 2 + (Real.sin αp / Real.sqrt 2) ^ 2 +
        (Real.sin αp / Real.sqrt 2) ^ 2 = 1 := by
      rw [sin_div_sqrt_two_sq]
      linarith [Real.cos_sq_add_sin_sq αp]
    have hC : ((Real.cos αp ^ 2 + (Real.sin αp / Real.sqrt 2) ^ 2 +
        (Real.sin αp / Real.sqrt 2) ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hR
    simpa [pow_two] using hC
  have hm : (Real.cos αm : ℂ) * (Real.cos αm : ℂ) +
      ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) +
      ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) = 1 := by
    have hR : Real.cos αm ^ 2 + (Real.sin αm / Real.sqrt 2) ^ 2 +
        (Real.sin αm / Real.sqrt 2) ^ 2 = 1 := by
      rw [sin_div_sqrt_two_sq]
      linarith [Real.cos_sq_add_sin_sq αm]
    have hC : ((Real.cos αm ^ 2 + (Real.sin αm / Real.sqrt 2) ^ 2 +
        (Real.sin αm / Real.sqrt 2) ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hR
    simpa [pow_two] using hC
  calc
    (Real.cos αp : ℂ) * (starRingEnd ℂ) (ψ 0) * ((Real.cos αp : ℂ) * φ 0) +
        (((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (ψ 0) *
          (((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * φ 0) +
         ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (ψ 1) *
          (((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * φ 1)) +
      (((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (ψ 0) *
          (((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * φ 0) +
        ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * (starRingEnd ℂ) (ψ 1) *
          (((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * φ 1) +
        (Real.cos αm : ℂ) * (starRingEnd ℂ) (ψ 1) * ((Real.cos αm : ℂ) * φ 1))
        = ((Real.cos αp : ℂ) * (Real.cos αp : ℂ) +
            ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) +
            ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (ψ 0) * φ 0) +
          ((Real.cos αm : ℂ) * (Real.cos αm : ℂ) +
            ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) +
            ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ)) *
            ((starRingEnd ℂ) (ψ 1) * φ 1) := by ring
    _ = (starRingEnd ℂ) (ψ 0) * φ 0 + (starRingEnd ℂ) (ψ 1) * φ 1 := by
          rw [hp, hm, one_mul, one_mul]

/-- The cloning isometry is symmetric under swapping clones 1 and 2. -/
theorem cloningIsometry_swap_symm (αp αm : ℝ) (ψ : Fin 2 → ℂ) (a b c : Fin 2) :
    cloningIsometry αp αm ψ (b, a, c) = cloningIsometry αp αm ψ (a, b, c) := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> rfl

/-- Reduced density matrix of clone 1 obtained by tracing out clone 2 and ancilla 3. -/
def cloneReducedState1 (αp αm : ℝ) (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    ∑ b : Fin 2, ∑ c : Fin 2,
      cloningIsometry αp αm ψ (i, b, c) * star (cloningIsometry αp αm ψ (j, b, c))

/-- Reduced density matrix of clone 2 obtained by tracing out clone 1 and ancilla 3. -/
def cloneReducedState2 (αp αm : ℝ) (ψ : Fin 2 → ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j =>
    ∑ a : Fin 2, ∑ c : Fin 2,
      cloningIsometry αp αm ψ (a, i, c) * star (cloningIsometry αp αm ψ (a, j, c))

/-- The two clones have identical reduced density matrices: `ρ₁ = ρ₂`. -/
theorem cloneReducedState2_eq_1 (αp αm : ℝ) (ψ : Fin 2 → ℂ) :
    cloneReducedState2 αp αm ψ = cloneReducedState1 αp αm ψ := by
  ext i j
  simp only [cloneReducedState1, cloneReducedState2, Matrix.of_apply]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ => ?_
  rw [cloningIsometry_swap_symm αp αm ψ b i c, cloningIsometry_swap_symm αp αm ψ b j c]

/-- Corrected closed-form single-clone density matrix Eq. (8) of arXiv:1007.0780v3
(replacing the printed `cos² α_+ cos²(θ/2)` in the `|1⟩⟨1|` entry with `sin² α_+ cos²(θ/2)`). -/
def correctedEq8State (αp αm θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((( (Real.cos αp ^ 2 + 1) * Real.cos (θ / 2) ^ 2 +
          Real.sin αm ^ 2 * Real.sin (θ / 2) ^ 2) / 2 : ℝ) : ℂ),
     (Complex.exp (-Complex.I * (φ : ℂ)) / (2 * (Real.sqrt 2 : ℂ))) *
       (Real.sin θ : ℂ) * (Real.sin (αp + αm) : ℂ);
     (Complex.exp (Complex.I * (φ : ℂ)) / (2 * (Real.sqrt 2 : ℂ))) *
       (Real.sin θ : ℂ) * (Real.sin (αp + αm) : ℂ),
     ((( (Real.cos αm ^ 2 + 1) * Real.sin (θ / 2) ^ 2 +
          Real.sin αp ^ 2 * Real.cos (θ / 2) ^ 2) / 2 : ℝ) : ℂ)]

/-- Exact derivation of the single-clone reduced density matrix Eq. (8) (with the corrected
`sin² α_+ cos²(θ/2)` term in the `|1⟩⟨1|` entry). -/
theorem cloneReducedState1_eq_correctedEq8 (αp αm θ φ : ℝ) :
    cloneReducedState1 αp αm (blochState θ φ) = correctedEq8State αp αm θ φ := by
  have hsqrt_ne : (Real.sqrt 2 : ℝ) ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
  have hexp_mul : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]
    simp
  have hconj_exp : (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hsin_theta : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    exact h
  ext i j
  fin_cases i <;> fin_cases j
  · -- (0, 0) entry
    simp only [cloneReducedState1, correctedEq8State, blochState, cloningIsometry,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Complex.star_def, map_zero, map_mul, mul_zero, zero_add, hconj_exp, Complex.conj_ofReal]
    have hR : Real.cos αp ^ 2 * Real.cos (θ / 2) ^ 2 +
        (Real.sin αp / Real.sqrt 2) ^ 2 * Real.cos (θ / 2) ^ 2 +
        (Real.sin αm / Real.sqrt 2) ^ 2 * Real.sin (θ / 2) ^ 2 =
        ((Real.cos αp ^ 2 + 1) * Real.cos (θ / 2) ^ 2 +
          Real.sin αm ^ 2 * Real.sin (θ / 2) ^ 2) / 2 := by
      rw [sin_div_sqrt_two_sq, sin_div_sqrt_two_sq]
      nlinarith [Real.cos_sq_add_sin_sq αp]
    have hC : ((Real.cos αp ^ 2 * Real.cos (θ / 2) ^ 2 +
        (Real.sin αp / Real.sqrt 2) ^ 2 * Real.cos (θ / 2) ^ 2 +
        (Real.sin αm / Real.sqrt 2) ^ 2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) =
        (((Real.cos αp ^ 2 + 1) * Real.cos (θ / 2) ^ 2 +
          Real.sin αm ^ 2 * Real.sin (θ / 2) ^ 2) / 2 : ℝ) := by exact_mod_cast hR
    calc
      (Real.cos αp : ℂ) * (Real.cos (θ / 2) : ℂ) * ((Real.cos αp : ℂ) * (Real.cos (θ / 2) : ℂ)) +
          (((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * (Real.cos (θ / 2) : ℂ) *
            (((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * (Real.cos (θ / 2) : ℂ)) +
           ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)) *
            (((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ))))
          = (Real.cos αp : ℂ) ^ 2 * (Real.cos (θ / 2) : ℂ) ^ 2 +
              ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) ^ 2 * (Real.cos (θ / 2) : ℂ) ^ 2 +
              ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) ^ 2 * (Real.sin (θ / 2) : ℂ) ^ 2 *
                (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
      _ = ((Real.cos αp ^ 2 * Real.cos (θ / 2) ^ 2 +
            (Real.sin αp / Real.sqrt 2) ^ 2 * Real.cos (θ / 2) ^ 2 +
            (Real.sin αm / Real.sqrt 2) ^ 2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
          rw [hexp_mul, mul_one]; push_cast; ring
      _ = _ := hC
  · -- (0, 1) entry
    change cloneReducedState1 αp αm (blochState θ φ) 0 1 =
      (Complex.exp (-Complex.I * (φ : ℂ)) / (2 * (Real.sqrt 2 : ℂ))) *
        (Real.sin θ : ℂ) * (Real.sin (αp + αm) : ℂ)
    simp only [cloneReducedState1, blochState, cloningIsometry,
      Matrix.of_apply, Fin.sum_univ_two, Complex.star_def,
      map_zero, map_mul, mul_zero, zero_mul, add_zero, zero_add, hconj_exp, Complex.conj_ofReal]
    rw [hsin_theta, Real.sin_add]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_ne
    field_simp [hsq]
    ring
  · -- (1, 0) entry
    change cloneReducedState1 αp αm (blochState θ φ) 1 0 =
      (Complex.exp (Complex.I * (φ : ℂ)) / (2 * (Real.sqrt 2 : ℂ))) *
        (Real.sin θ : ℂ) * (Real.sin (αp + αm) : ℂ)
    simp only [cloneReducedState1, blochState, cloningIsometry,
      Matrix.of_apply, Fin.sum_univ_two, Complex.star_def,
      map_zero, map_mul, mul_zero, zero_mul, add_zero, zero_add, hconj_exp, Complex.conj_ofReal]
    rw [hsin_theta, Real.sin_add]
    simp only [Complex.ofReal_mul, Complex.ofReal_add, Complex.ofReal_div, Complex.ofReal_ofNat]
    have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hsqrt_ne
    field_simp [hsq]
    ring
  · -- (1, 1) entry
    simp only [cloneReducedState1, correctedEq8State, blochState, cloningIsometry,
      Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, Fin.sum_univ_two,
      Complex.star_def, map_zero, map_mul, mul_zero, add_zero, hconj_exp, Complex.conj_ofReal]
    have hR : (Real.sin αp / Real.sqrt 2) ^ 2 * Real.cos (θ / 2) ^ 2 +
        (Real.sin αm / Real.sqrt 2) ^ 2 * Real.sin (θ / 2) ^ 2 +
        Real.cos αm ^ 2 * Real.sin (θ / 2) ^ 2 =
        ((Real.cos αm ^ 2 + 1) * Real.sin (θ / 2) ^ 2 +
          Real.sin αp ^ 2 * Real.cos (θ / 2) ^ 2) / 2 := by
      rw [sin_div_sqrt_two_sq, sin_div_sqrt_two_sq]
      nlinarith [Real.cos_sq_add_sin_sq αm]
    have hC : (((Real.sin αp / Real.sqrt 2) ^ 2 * Real.cos (θ / 2) ^ 2 +
        (Real.sin αm / Real.sqrt 2) ^ 2 * Real.sin (θ / 2) ^ 2 +
        Real.cos αm ^ 2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) =
        (((Real.cos αm ^ 2 + 1) * Real.sin (θ / 2) ^ 2 +
          Real.sin αp ^ 2 * Real.cos (θ / 2) ^ 2) / 2 : ℝ) := by exact_mod_cast hR
    calc
      ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * (Real.cos (θ / 2) : ℂ) *
          (((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) * (Real.cos (θ / 2) : ℂ)) +
        ((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)) *
          (((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ))) +
        (Real.cos αm : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)) *
          ((Real.cos αm : ℂ) * (Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)))
          = ((Real.sin αp / Real.sqrt 2 : ℝ) : ℂ) ^ 2 * (Real.cos (θ / 2) : ℂ) ^ 2 +
              (((Real.sin αm / Real.sqrt 2 : ℝ) : ℂ) ^ 2 * (Real.sin (θ / 2) : ℂ) ^ 2 +
                (Real.cos αm : ℂ) ^ 2 * (Real.sin (θ / 2) : ℂ) ^ 2) *
                (Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ))) := by ring
      _ = (((Real.sin αp / Real.sqrt 2) ^ 2 * Real.cos (θ / 2) ^ 2 +
            (Real.sin αm / Real.sqrt 2) ^ 2 * Real.sin (θ / 2) ^ 2 +
            Real.cos αm ^ 2 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ) := by
          rw [hexp_mul, mul_one]; push_cast; ring
      _ = _ := hC

/-- The corrected single-clone density matrix Eq. (8) always has trace `1`. -/
theorem correctedEq8State_trace (αp αm θ φ : ℝ) :
    (correctedEq8State αp αm θ φ).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, correctedEq8State,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hR : ((Real.cos αp ^ 2 + 1) * Real.cos (θ / 2) ^ 2 + Real.sin αm ^ 2 * Real.sin (θ / 2) ^ 2) / 2 +
      ((Real.cos αm ^ 2 + 1) * Real.sin (θ / 2) ^ 2 + Real.sin αp ^ 2 * Real.cos (θ / 2) ^ 2) / 2 = 1 := by
    have hp := Real.cos_sq_add_sin_sq αp
    have hm := Real.cos_sq_add_sin_sq αm
    have ht := Real.cos_sq_add_sin_sq (θ / 2)
    nlinarith
  exact_mod_cast hR

/-- **Erratum witness (Eq. (8), line 314 of arXiv:1007.0780v3):**
The printed Eq. (8) writes `cos² α_+ cos²(θ/2)` instead of `sin² α_+ cos²(θ/2)` in the
`|1⟩⟨1|` diagonal entry; at `α_+ = α_- = 0, θ = 0` that printed expression yields trace `3/2 ≠ 1`. -/
theorem erratum_eq8_trace_ne_one :
    let αp : ℝ := 0
    let αm : ℝ := 0
    let θ : ℝ := 0
    let printedTrace : ℝ :=
      ((Real.cos αp ^ 2 + 1) * Real.cos (θ / 2) ^ 2 + Real.sin αm ^ 2 * Real.sin (θ / 2) ^ 2) / 2 +
      ((Real.cos αm ^ 2 + 1) * Real.sin (θ / 2) ^ 2 + Real.cos αp ^ 2 * Real.cos (θ / 2) ^ 2) / 2
    printedTrace = 3 / 2 ∧ printedTrace ≠ 1 := by
  norm_num

/-- Closed-form single-copy fidelity formula Eq. (9) of arXiv:1007.0780v3 (independent of `φ`). -/
def singleCopyFidelityFormula (αp αm θ : ℝ) : ℝ :=
  (2 * (3 + Real.cos (2 * αp)) * Real.cos (θ / 2) ^ 4 +
   2 * (3 + Real.cos (2 * αm)) * Real.sin (θ / 2) ^ 4 +
   (Real.sin αp ^ 2 + Real.sin αm ^ 2 + 2 * Real.sqrt 2 * Real.sin (αp + αm)) * Real.sin θ ^ 2) / 8

/-- **Eq. (9) of arXiv:1007.0780v3:** the single-copy fidelity `⟨ψ(θ,φ)| ρ₁ |ψ(θ,φ)⟩` equals
`singleCopyFidelityFormula αp αm θ` (and is independent of the azimuthal angle `φ`). -/
theorem singleCopyFidelity_eq (αp αm θ φ : ℝ) :
    ∑ i : Fin 2, ∑ j : Fin 2,
      star (blochState θ φ i) * cloneReducedState1 αp αm (blochState θ φ) i j * blochState θ φ j =
      (singleCopyFidelityFormula αp αm θ : ℂ) := by
  rw [cloneReducedState1_eq_correctedEq8]
  have hexp1 : Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hexp2 : Complex.exp (Complex.I * (φ : ℂ)) * Complex.exp (-Complex.I * (φ : ℂ)) = 1 := by
    rw [← Complex.exp_add]; simp
  have hconj_exp : (starRingEnd ℂ) (Complex.exp (Complex.I * (φ : ℂ))) = Complex.exp (-Complex.I * (φ : ℂ)) := by
    rw [← Complex.exp_conj]
    simp [map_mul, Complex.conj_I, Complex.conj_ofReal]
  have hsin_theta : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
    have h := Real.sin_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    exact h
  have hR :
      ((Real.cos αp ^ 2 + 1) * Real.cos (θ / 2) ^ 2 + Real.sin αm ^ 2 * Real.sin (θ / 2) ^ 2) / 2 *
          Real.cos (θ / 2) ^ 2 +
      ((Real.cos αm ^ 2 + 1) * Real.sin (θ / 2) ^ 2 + Real.sin αp ^ 2 * Real.cos (θ / 2) ^ 2) / 2 *
          Real.sin (θ / 2) ^ 2 +
      2 * (Real.sin θ * Real.sin (αp + αm) / (2 * Real.sqrt 2) * Real.cos (θ / 2) * Real.sin (θ / 2)) =
      singleCopyFidelityFormula αp αm θ := by
    unfold singleCopyFidelityFormula
    have hcp : Real.cos (2 * αp) = 2 * Real.cos αp ^ 2 - 1 := Real.cos_two_mul αp
    have hcm : Real.cos (2 * αm) = 2 * Real.cos αm ^ 2 - 1 := Real.cos_two_mul αm
    have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
    have hsq2_ne : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr (by norm_num))
    rw [hcp, hcm, hsin_theta]
    field_simp [hsq2_ne]
    ring_nf
    rw [hsq2]
    ring
  simp only [Fin.sum_univ_two, blochState, correctedEq8State, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, map_mul, hconj_exp,
    Complex.conj_ofReal]
  have hC : (((((Real.cos αp ^ 2 + 1) * Real.cos (θ / 2) ^ 2 + Real.sin αm ^ 2 * Real.sin (θ / 2) ^ 2) / 2 *
          Real.cos (θ / 2) ^ 2 +
      ((Real.cos αm ^ 2 + 1) * Real.sin (θ / 2) ^ 2 + Real.sin αp ^ 2 * Real.cos (θ / 2) ^ 2) / 2 *
          Real.sin (θ / 2) ^ 2 +
      2 * (Real.sin θ * Real.sin (αp + αm) / (2 * Real.sqrt 2) * Real.cos (θ / 2) * Real.sin (θ / 2))) : ℝ) : ℂ) =
      (singleCopyFidelityFormula αp αm θ : ℂ) := by exact_mod_cast hR
  rw [← hC]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_ofNat, Complex.ofReal_one]
  have h1 : Complex.exp (-Complex.I * (φ : ℂ)) / (2 * (Real.sqrt 2 : ℂ)) * (Real.sin θ : ℂ) *
      (Real.sin (αp + αm) : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)) =
      (Real.sin θ : ℂ) * (Real.sin (αp + αm) : ℂ) / (2 * (Real.sqrt 2 : ℂ)) * (Real.sin (θ / 2) : ℂ) := by
    calc
      Complex.exp (-Complex.I * (φ : ℂ)) / (2 * (Real.sqrt 2 : ℂ)) * (Real.sin θ : ℂ) *
          (Real.sin (αp + αm) : ℂ) * (Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ))
          = (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((Real.sin θ : ℂ) * (Real.sin (αp + αm) : ℂ) / (2 * (Real.sqrt 2 : ℂ)) * (Real.sin (θ / 2) : ℂ)) := by ring
      _ = _ := by rw [hexp1, one_mul]
  have h2 : Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ) *
      (Complex.exp (Complex.I * (φ : ℂ)) / (2 * (Real.sqrt 2 : ℂ)) * (Real.sin θ : ℂ) *
        (Real.sin (αp + αm) : ℂ)) * (Real.cos (θ / 2) : ℂ) =
      (Real.sin θ : ℂ) * (Real.sin (αp + αm) : ℂ) / (2 * (Real.sqrt 2 : ℂ)) *
        (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) := by
    calc
      Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ) *
          (Complex.exp (Complex.I * (φ : ℂ)) / (2 * (Real.sqrt 2 : ℂ)) * (Real.sin θ : ℂ) *
            (Real.sin (αp + αm) : ℂ)) * (Real.cos (θ / 2) : ℂ)
          = (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) *
            ((Real.sin θ : ℂ) * (Real.sin (αp + αm) : ℂ) / (2 * (Real.sqrt 2 : ℂ)) *
              (Real.cos (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ)) := by ring
      _ = _ := by rw [hexp1, one_mul]
  have h3 : Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ) *
      (((Real.cos αm ^ 2 + 1) * (Real.sin (θ / 2) : ℂ) ^ 2 +
        (Real.sin αp : ℂ) ^ 2 * (Real.cos (θ / 2) : ℂ) ^ 2) / 2) *
      (Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)) =
      ((Real.cos αm ^ 2 + 1) * (Real.sin (θ / 2) : ℂ) ^ 2 +
        (Real.sin αp : ℂ) ^ 2 * (Real.cos (θ / 2) : ℂ) ^ 2) / 2 * (Real.sin (θ / 2) : ℂ) ^ 2 := by
    calc
      Complex.exp (-Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ) *
          (((Real.cos αm ^ 2 + 1) * (Real.sin (θ / 2) : ℂ) ^ 2 +
            (Real.sin αp : ℂ) ^ 2 * (Real.cos (θ / 2) : ℂ) ^ 2) / 2) *
          (Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ))
          = (Complex.exp (-Complex.I * (φ : ℂ)) * Complex.exp (Complex.I * (φ : ℂ))) *
            (((Real.cos αm ^ 2 + 1) * (Real.sin (θ / 2) : ℂ) ^ 2 +
              (Real.sin αp : ℂ) ^ 2 * (Real.cos (θ / 2) : ℂ) ^ 2) / 2 * (Real.sin (θ / 2) : ℂ) ^ 2) := by ring
      _ = _ := by rw [hexp1, one_mul]
  have h1' : (Real.cos (θ / 2) : ℂ) *
      (Complex.exp (-Complex.I * (φ : ℂ)) / (2 * (Real.sqrt 2 : ℂ)) * (Real.sin θ : ℂ) *
        (Real.sin (αp + αm) : ℂ)) * (Complex.exp (Complex.I * (φ : ℂ)) * (Real.sin (θ / 2) : ℂ)) =
      (Real.cos (θ / 2) : ℂ) * ((Real.sin θ : ℂ) * (Real.sin (αp + αm) : ℂ) /
        (2 * (Real.sqrt 2 : ℂ)) * (Real.sin (θ / 2) : ℂ)) := by
    rw [mul_assoc, h1]
  rw [h1', h2, h3]
  ring

/-- Auxiliary Legendre-moment parameter `x_+ = 1 + 2 a₂ + 3 a₁` (Eq. (11) of arXiv:1007.0780v3). -/
def xPlus (a₁ a₂ : ℝ) : ℝ := 1 + 2 * a₂ + 3 * a₁

/-- Auxiliary Legendre-moment parameter `x_- = 1 + 2 a₂ - 3 a₁` (Eq. (11) of arXiv:1007.0780v3). -/
def xMinus (a₁ a₂ : ℝ) : ℝ := 1 + 2 * a₂ - 3 * a₁

/-- Average single-copy fidelity `F(a₁, a₂; α_+, α_-)` as a function of the first two Legendre
moments `a₁ = E[P₁(cos θ)]` and `a₂ = E[P₂(cos θ)]` of an axisymmetric distribution. -/
def avgFidelity (a₁ a₂ αp αm : ℝ) : ℝ :=
  7 / 12 + a₂ / 6 +
  (xPlus a₁ a₂ * Real.cos (2 * αp) + xMinus a₁ a₂ * Real.cos (2 * αm)) / 24 +
  (Real.sqrt 2 / 6) * (1 - a₂) * Real.sin (αp + αm)

/-- Pointwise Legendre expansion identity: for every polar angle `θ`, the single-copy fidelity
Eq. (9) equals `avgFidelity (cos θ) ((3 cos² θ - 1) / 2) αp αm`. Because this expression is
affine in `P₁(cos θ) = cos θ` and `P₂(cos θ) = (3 cos² θ - 1) / 2`, averaging over any
axisymmetric probability distribution `g(θ)` depends only on `(a₁, a₂)`. -/
theorem singleCopyFidelity_eq_avgFidelity_pointwise (αp αm θ : ℝ) :
    singleCopyFidelityFormula αp αm θ =
      avgFidelity (Real.cos θ) ((3 * Real.cos θ ^ 2 - 1) / 2) αp αm := by
  unfold singleCopyFidelityFormula avgFidelity xPlus xMinus
  have hcos_half : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    linarith
  have hsin_half : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
    linarith [hcos_half, Real.cos_sq_add_sin_sq (θ / 2)]
  have hsin_sq : Real.sin θ ^ 2 = 1 - Real.cos θ ^ 2 := by
    linarith [Real.cos_sq_add_sin_sq θ]
  have hsinp : Real.sin αp ^ 2 = (1 - Real.cos (2 * αp)) / 2 := by
    linarith [Real.cos_two_mul' αp, Real.cos_sq_add_sin_sq αp]
  have hsinm : Real.sin αm ^ 2 = (1 - Real.cos (2 * αm)) / 2 := by
    linarith [Real.cos_two_mul' αm, Real.cos_sq_add_sin_sq αm]
  have hcos4 : Real.cos (θ / 2) ^ 4 = ((1 + Real.cos θ) / 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hcos_half]
  have hsin4 : Real.sin (θ / 2) ^ 4 = ((1 - Real.cos θ) / 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsin_half]
  rw [hcos4, hsin4, hsin_sq, hsinp, hsinm]
  ring

/-- Control parameter `Γ = 6 √2 a₁ (a₂ - 1) / (x_+ x_-)` (Eq. (11) of arXiv:1007.0780v3). -/
def gammaParam (a₁ a₂ : ℝ) : ℝ :=
  6 * Real.sqrt 2 * a₁ * (a₂ - 1) / (xPlus a₁ a₂ * xMinus a₁ a₂)

/-- Auxiliary denominator discriminant `3 + 4 a₂² - 3 a₁² - 4 a₂` in Eq. (13). -/
def omegaDisc (a₁ a₂ : ℝ) : ℝ :=
  3 + 4 * a₂ ^ 2 - 3 * a₁ ^ 2 - 4 * a₂

/-- Optimal sum-angle sine `Ω` (Eq. (13) of arXiv:1007.0780v3). -/
def omegaParam (a₁ a₂ : ℝ) : ℝ :=
  2 * Real.sqrt 2 * (1 + 2 * a₂) * (1 - a₂) /
    Real.sqrt (3 * xPlus a₁ a₂ * xMinus a₁ a₂ * omegaDisc a₁ a₂)

/-- Optimal interior cloning angles `2 α_± = arcsin Ω ± arcsin Γ` (Eq. (12) of arXiv:1007.0780v3). -/
def optimalAlphaPlus (a₁ a₂ : ℝ) : ℝ :=
  (Real.arcsin (omegaParam a₁ a₂) + Real.arcsin (gammaParam a₁ a₂)) / 2

/-- Optimal interior cloning angle `α_-` (Eq. (12) of arXiv:1007.0780v3). -/
def optimalAlphaMinus (a₁ a₂ : ℝ) : ℝ :=
  (Real.arcsin (omegaParam a₁ a₂) - Real.arcsin (gammaParam a₁ a₂)) / 2

private theorem avgFidelity_SD_form (a₁ a₂ αp αm : ℝ) :
    24 * (avgFidelity a₁ a₂ αp αm - (7 / 12 + a₂ / 6)) =
      2 * (1 + 2 * a₂) * Real.cos (αp + αm) * Real.cos (αp - αm) +
      (4 * Real.sqrt 2 * (1 - a₂) - 6 * a₁ * Real.sin (αp - αm)) * Real.sin (αp + αm) := by
  unfold avgFidelity xPlus xMinus
  have h1 : Real.cos (2 * αp) =
      Real.cos (αp + αm) * Real.cos (αp - αm) - Real.sin (αp + αm) * Real.sin (αp - αm) := by
    rw [← Real.cos_add]; congr 1; ring
  have h2 : Real.cos (2 * αm) =
      Real.cos (αp + αm) * Real.cos (αp - αm) + Real.sin (αp + αm) * Real.sin (αp - αm) := by
    rw [← Real.cos_sub]; congr 1; ring
  rw [h1, h2]
  ring

private theorem quad_bound_SD (a₁ a₂ u : ℝ) :
    (2 * (1 + 2 * a₂)) ^ 2 * (1 - u ^ 2) + (4 * Real.sqrt 2 * (1 - a₂) - 6 * a₁ * u) ^ 2 =
      -4 * (xPlus a₁ a₂ * xMinus a₁ a₂) * u ^ 2 - 48 * Real.sqrt 2 * a₁ * (1 - a₂) * u +
        (4 * (1 + 2 * a₂) ^ 2 + 32 * (1 - a₂) ^ 2) := by
  unfold xPlus xMinus
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  nlinarith [hsq2]

private theorem quad_complete_square (a₁ a₂ u : ℝ)
    (hx : xPlus a₁ a₂ * xMinus a₁ a₂ ≠ 0) :
    -4 * (xPlus a₁ a₂ * xMinus a₁ a₂) * u ^ 2 - 48 * Real.sqrt 2 * a₁ * (1 - a₂) * u +
      (4 * (1 + 2 * a₂) ^ 2 + 32 * (1 - a₂) ^ 2) =
    12 * (1 + 2 * a₂) ^ 2 * omegaDisc a₁ a₂ / (xPlus a₁ a₂ * xMinus a₁ a₂) -
      4 * (xPlus a₁ a₂ * xMinus a₁ a₂) * (u - gammaParam a₁ a₂) ^ 2 := by
  unfold gammaParam omegaDisc
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hxp : xPlus a₁ a₂ * xMinus a₁ a₂ = (1 + 2 * a₂) ^ 2 - 9 * a₁ ^ 2 := by
    unfold xPlus xMinus; ring
  rw [hxp] at hx ⊢
  field_simp [hx]
  ring_nf
  rw [hsq2]
  ring

/-- **Global optimality in the interior regime `|Γ| ≤ 1` (Eqs. (11)–(13) of arXiv:1007.0780v3):**
Whenever `x_+ x_- > 0`, `1 + 2 a₂ ≥ 0`, `a₂ ≤ 1`, `omegaDisc a₁ a₂ > 0`, and `|Γ| ≤ 1`,
every angle pair `(α_+, α_-)` obeys the exact upper bound
`avgFidelity a₁ a₂ α_+ α_- ≤ 7/12 + a₂/6 + (1 + 2 a₂) √(omegaDisc / (48 x_+ x_-))`,
and this maximum is attained at `(optimalAlphaPlus a₁ a₂, optimalAlphaMinus a₁ a₂)`. -/
theorem avgFidelity_optimal_interior (a₁ a₂ : ℝ)
    (hx_pos : 0 < xPlus a₁ a₂ * xMinus a₁ a₂)
    (h12a : 0 ≤ 1 + 2 * a₂)
    (ha2_le : a₂ ≤ 1)
    (hdisc_pos : 0 < omegaDisc a₁ a₂)
    (hG : |gammaParam a₁ a₂| ≤ 1) :
    let Fstar : ℝ :=
      7 / 12 + a₂ / 6 +
        Real.sqrt (12 * (1 + 2 * a₂) ^ 2 * omegaDisc a₁ a₂ / (xPlus a₁ a₂ * xMinus a₁ a₂)) / 24
    (∀ αp αm : ℝ, avgFidelity a₁ a₂ αp αm ≤ Fstar) ∧
    avgFidelity a₁ a₂ (optimalAlphaPlus a₁ a₂) (optimalAlphaMinus a₁ a₂) = Fstar := by
  set M : ℝ := 12 * (1 + 2 * a₂) ^ 2 * omegaDisc a₁ a₂ / (xPlus a₁ a₂ * xMinus a₁ a₂)
  have hM_nonneg : 0 ≤ M := by
    dsimp [M]; positivity
  have hbound : ∀ αp αm : ℝ, avgFidelity a₁ a₂ αp αm ≤ 7 / 12 + a₂ / 6 + Real.sqrt M / 24 := by
    intro αp αm
    set A : ℝ := 2 * (1 + 2 * a₂) * Real.cos (αp - αm)
    set B : ℝ := 4 * Real.sqrt 2 * (1 - a₂) - 6 * a₁ * Real.sin (αp - αm)
    have hsd := avgFidelity_SD_form a₁ a₂ αp αm
    have hcs : (A * Real.cos (αp + αm) + B * Real.sin (αp + αm)) ^ 2 ≤ A ^ 2 + B ^ 2 := by
      have hnonneg : 0 ≤ (A * Real.sin (αp + αm) - B * Real.cos (αp + αm)) ^ 2 := sq_nonneg _
      have hsc : Real.cos (αp + αm) ^ 2 + Real.sin (αp + αm) ^ 2 = 1 :=
        Real.cos_sq_add_sin_sq (αp + αm)
      nlinarith
    have hAB : A ^ 2 + B ^ 2 ≤ M := by
      have hcos_sq : Real.cos (αp - αm) ^ 2 = 1 - Real.sin (αp - αm) ^ 2 := by
        linarith [Real.cos_sq_add_sin_sq (αp - αm)]
      have hq1 : A ^ 2 + B ^ 2 =
          (2 * (1 + 2 * a₂)) ^ 2 * (1 - Real.sin (αp - αm) ^ 2) +
            (4 * Real.sqrt 2 * (1 - a₂) - 6 * a₁ * Real.sin (αp - αm)) ^ 2 := by
        dsimp [A, B]
        rw [mul_pow, hcos_sq]
      rw [hq1, quad_bound_SD, quad_complete_square a₁ a₂ _ (ne_of_gt hx_pos)]
      have hsq_nonneg : 0 ≤ 4 * (xPlus a₁ a₂ * xMinus a₁ a₂) *
          (Real.sin (αp - αm) - gammaParam a₁ a₂) ^ 2 := by positivity
      dsimp [M]; linarith
    have hval_le : A * Real.cos (αp + αm) + B * Real.sin (αp + αm) ≤ Real.sqrt M := by
      have hsq_le : (A * Real.cos (αp + αm) + B * Real.sin (αp + αm)) ^ 2 ≤ M := hcs.trans hAB
      exact le_trans (le_abs_self _) (by
        rw [← Real.sqrt_sq_eq_abs]
        exact Real.sqrt_le_sqrt hsq_le)
    have hrew : A * Real.cos (αp + αm) + B * Real.sin (αp + αm) =
        24 * (avgFidelity a₁ a₂ αp αm - (7 / 12 + a₂ / 6)) := by
      dsimp [A, B]; linarith [hsd]
    linarith
  refine ⟨hbound, ?_⟩
  -- Verify attainment at `(optimalAlphaPlus a₁ a₂, optimalAlphaMinus a₁ a₂)`.
  have h12a_pos : 0 < 1 + 2 * a₂ := by
    by_contra hle
    push Not at hle
    have h0 : 1 + 2 * a₂ = 0 := le_antisymm hle h12a
    have hx_le : xPlus a₁ a₂ * xMinus a₁ a₂ ≤ 0 := by
      unfold xPlus xMinus
      nlinarith [sq_nonneg a₁]
    linarith
  have hM_pos : 0 < M := by dsimp [M]; positivity
  have hG_bounds : -1 ≤ gammaParam a₁ a₂ ∧ gammaParam a₁ a₂ ≤ 1 := abs_le.mp hG
  have hsum_eq : optimalAlphaPlus a₁ a₂ + optimalAlphaMinus a₁ a₂ = Real.arcsin (omegaParam a₁ a₂) := by
    unfold optimalAlphaPlus optimalAlphaMinus; ring
  have hdiff_eq : optimalAlphaPlus a₁ a₂ - optimalAlphaMinus a₁ a₂ = Real.arcsin (gammaParam a₁ a₂) := by
    unfold optimalAlphaPlus optimalAlphaMinus; ring
  -- Check `0 ≤ omegaParam a₁ a₂ ≤ 1` and `cos(arcsin Ω) = A*/√M`, `sin(arcsin Ω) = B*/√M`.
  have hBstar : 4 * Real.sqrt 2 * (1 - a₂) - 6 * a₁ * gammaParam a₁ a₂ =
      4 * Real.sqrt 2 * (1 - a₂) * (1 + 2 * a₂) ^ 2 / (xPlus a₁ a₂ * xMinus a₁ a₂) := by
    unfold gammaParam
    have hx_ne : xPlus a₁ a₂ * xMinus a₁ a₂ ≠ 0 := ne_of_gt hx_pos
    have hxp : xPlus a₁ a₂ * xMinus a₁ a₂ = (1 + 2 * a₂) ^ 2 - 9 * a₁ ^ 2 := by
      unfold xPlus xMinus; ring
    rw [eq_div_iff hx_ne, sub_mul, mul_div_assoc', div_mul_cancel₀ _ hx_ne, hxp]
    ring
  have hrad_pos : 0 < 3 * xPlus a₁ a₂ * xMinus a₁ a₂ * omegaDisc a₁ a₂ := by
    have h1 : 3 * xPlus a₁ a₂ * xMinus a₁ a₂ * omegaDisc a₁ a₂ =
        3 * (xPlus a₁ a₂ * xMinus a₁ a₂) * omegaDisc a₁ a₂ := by ring
    rw [h1]
    positivity
  have hsqrtM : Real.sqrt M =
      2 * (1 + 2 * a₂) * Real.sqrt (3 * xPlus a₁ a₂ * xMinus a₁ a₂ * omegaDisc a₁ a₂) /
        (xPlus a₁ a₂ * xMinus a₁ a₂) := by
    have hlhs_nonneg : 0 ≤ Real.sqrt M := Real.sqrt_nonneg _
    have hrhs_nonneg : 0 ≤ 2 * (1 + 2 * a₂) *
        Real.sqrt (3 * xPlus a₁ a₂ * xMinus a₁ a₂ * omegaDisc a₁ a₂) /
          (xPlus a₁ a₂ * xMinus a₁ a₂) := by positivity
    have hsq : Real.sqrt M ^ 2 =
        (2 * (1 + 2 * a₂) * Real.sqrt (3 * xPlus a₁ a₂ * xMinus a₁ a₂ * omegaDisc a₁ a₂) /
          (xPlus a₁ a₂ * xMinus a₁ a₂)) ^ 2 := by
      rw [Real.sq_sqrt hM_nonneg, div_pow, mul_pow, Real.sq_sqrt (le_of_lt hrad_pos)]
      dsimp [M]
      have hx_ne : xPlus a₁ a₂ * xMinus a₁ a₂ ≠ 0 := ne_of_gt hx_pos
      field_simp [hx_ne]
      ring
    exact (sq_eq_sq₀ hlhs_nonneg hrhs_nonneg).mp hsq
  have hBstar_eq : 4 * Real.sqrt 2 * (1 - a₂) - 6 * a₁ * gammaParam a₁ a₂ =
      omegaParam a₁ a₂ * Real.sqrt M := by
    rw [hBstar, hsqrtM]
    unfold omegaParam
    have hrad_ne : Real.sqrt (3 * xPlus a₁ a₂ * xMinus a₁ a₂ * omegaDisc a₁ a₂) ≠ 0 :=
      ne_of_gt (Real.sqrt_pos.mpr hrad_pos)
    have hx_ne : xPlus a₁ a₂ * xMinus a₁ a₂ ≠ 0 := ne_of_gt hx_pos
    field_simp [hrad_ne, hx_ne]
    ring
  have hAstar_sq : (2 * (1 + 2 * a₂)) ^ 2 * (1 - gammaParam a₁ a₂ ^ 2) +
      (4 * Real.sqrt 2 * (1 - a₂) - 6 * a₁ * gammaParam a₁ a₂) ^ 2 = M := by
    rw [quad_bound_SD, quad_complete_square a₁ a₂ _ (ne_of_gt hx_pos)]
    dsimp [M]
    ring
  have hOm_nonneg : 0 ≤ omegaParam a₁ a₂ := by
    unfold omegaParam
    have h1ma : 0 ≤ 1 - a₂ := by linarith
    positivity
  have hOm_le_one : omegaParam a₁ a₂ ≤ 1 := by
    have hsq_le : omegaParam a₁ a₂ ^ 2 * M ≤ 1 * M := by
      have hB2 : (omegaParam a₁ a₂ * Real.sqrt M) ^ 2 = omegaParam a₁ a₂ ^ 2 * M := by
        rw [mul_pow, Real.sq_sqrt hM_nonneg]
      have hg2 : gammaParam a₁ a₂ ^ 2 ≤ 1 := by
        have h1 := hG_bounds.1; have h2 := hG_bounds.2; nlinarith
      have hA2_nonneg : 0 ≤ (2 * (1 + 2 * a₂)) ^ 2 * (1 - gammaParam a₁ a₂ ^ 2) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hg2)
      rw [one_mul, ← hB2, ← hBstar_eq]
      linarith [hAstar_sq]
    have hOm2_le : omegaParam a₁ a₂ ^ 2 ≤ 1 := le_of_mul_le_mul_right hsq_le hM_pos
    nlinarith [hOm2_le, hOm_nonneg]
  have hOm_bounds : -1 ≤ omegaParam a₁ a₂ ∧ omegaParam a₁ a₂ ≤ 1 := ⟨by linarith, hOm_le_one⟩
  have hsinD : Real.sin (optimalAlphaPlus a₁ a₂ - optimalAlphaMinus a₁ a₂) = gammaParam a₁ a₂ := by
    rw [hdiff_eq, Real.sin_arcsin hG_bounds.1 hG_bounds.2]
  have hcosD : Real.cos (optimalAlphaPlus a₁ a₂ - optimalAlphaMinus a₁ a₂) =
      Real.sqrt (1 - gammaParam a₁ a₂ ^ 2) := by
    rw [hdiff_eq, Real.cos_arcsin]
  have hsinS : Real.sin (optimalAlphaPlus a₁ a₂ + optimalAlphaMinus a₁ a₂) = omegaParam a₁ a₂ := by
    rw [hsum_eq, Real.sin_arcsin hOm_bounds.1 hOm_bounds.2]
  have hcosS : Real.cos (optimalAlphaPlus a₁ a₂ + optimalAlphaMinus a₁ a₂) =
      Real.sqrt (1 - omegaParam a₁ a₂ ^ 2) := by
    rw [hsum_eq, Real.cos_arcsin]
  have hg1 : 0 ≤ 1 - gammaParam a₁ a₂ ^ 2 := by
    have h1 := hG_bounds.1; have h2 := hG_bounds.2; nlinarith
  have ho1 : 0 ≤ 1 - omegaParam a₁ a₂ ^ 2 := by
    have h1 := hOm_bounds.1; have h2 := hOm_bounds.2; nlinarith
  have hAstar_eq : 2 * (1 + 2 * a₂) * Real.sqrt (1 - gammaParam a₁ a₂ ^ 2) =
      Real.sqrt (1 - omegaParam a₁ a₂ ^ 2) * Real.sqrt M := by
    have hlhs_nn : 0 ≤ 2 * (1 + 2 * a₂) * Real.sqrt (1 - gammaParam a₁ a₂ ^ 2) := by positivity
    have hrhs_nn : 0 ≤ Real.sqrt (1 - omegaParam a₁ a₂ ^ 2) * Real.sqrt M := by positivity
    have hsq : (2 * (1 + 2 * a₂) * Real.sqrt (1 - gammaParam a₁ a₂ ^ 2)) ^ 2 =
        (Real.sqrt (1 - omegaParam a₁ a₂ ^ 2) * Real.sqrt M) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt hg1, mul_pow (Real.sqrt (1 - omegaParam a₁ a₂ ^ 2)),
        Real.sq_sqrt ho1, Real.sq_sqrt hM_nonneg]
      have hB2 : (4 * Real.sqrt 2 * (1 - a₂) - 6 * a₁ * gammaParam a₁ a₂) ^ 2 =
          omegaParam a₁ a₂ ^ 2 * M := by
        rw [hBstar_eq, mul_pow, Real.sq_sqrt hM_nonneg]
      linarith [hAstar_sq]
    exact (sq_eq_sq₀ hlhs_nn hrhs_nn).mp hsq
  have hsd := avgFidelity_SD_form a₁ a₂ (optimalAlphaPlus a₁ a₂) (optimalAlphaMinus a₁ a₂)
  rw [hsinD, hcosD, hsinS, hcosS] at hsd
  have hval : 24 * (avgFidelity a₁ a₂ (optimalAlphaPlus a₁ a₂) (optimalAlphaMinus a₁ a₂) -
      (7 / 12 + a₂ / 6)) = Real.sqrt M := by
    rw [hsd]
    have h1 : 2 * (1 + 2 * a₂) * Real.sqrt (1 - omegaParam a₁ a₂ ^ 2) *
        Real.sqrt (1 - gammaParam a₁ a₂ ^ 2) =
        (1 - omegaParam a₁ a₂ ^ 2) * Real.sqrt M := by
      calc
        2 * (1 + 2 * a₂) * Real.sqrt (1 - omegaParam a₁ a₂ ^ 2) *
            Real.sqrt (1 - gammaParam a₁ a₂ ^ 2)
            = Real.sqrt (1 - omegaParam a₁ a₂ ^ 2) *
                (2 * (1 + 2 * a₂) * Real.sqrt (1 - gammaParam a₁ a₂ ^ 2)) := by ring
        _ = Real.sqrt (1 - omegaParam a₁ a₂ ^ 2) *
              (Real.sqrt (1 - omegaParam a₁ a₂ ^ 2) * Real.sqrt M) := by rw [hAstar_eq]
        _ = Real.sqrt (1 - omegaParam a₁ a₂ ^ 2) ^ 2 * Real.sqrt M := by ring
        _ = (1 - omegaParam a₁ a₂ ^ 2) * Real.sqrt M := by rw [Real.sq_sqrt ho1]
    rw [h1, hBstar_eq]
    ring
  linarith

/-- **Boundary optimality (Fiurášek PCC regime, Sec. III of arXiv:1007.0780v3):**
When `a₁ ≥ 0`, `a₂ ≤ 1`, and either `x_+ x_- ≤ 0` or `x_+ x_- > 0` with `Γ ≤ -1`
(equivalently `x_+ x_- ≤ 6 √2 a₁ (1 - a₂)`), the optimal average single-copy fidelity over
all `(α_+, α_-) ∈ ℝ²` is attained at `(α_+, α_-) = (0, π/2)`, giving
`avgFidelity a₁ a₂ 0 (π / 2) = 7/12 + a₂/6 + a₁/4 + (√2 / 6)(1 - a₂)`. -/
theorem avgFidelity_optimal_pcc_north (a₁ a₂ : ℝ)
    (ha1 : 0 ≤ a₁) (ha2 : a₂ ≤ 1)
    (hreg : xPlus a₁ a₂ * xMinus a₁ a₂ ≤ 6 * Real.sqrt 2 * a₁ * (1 - a₂)) :
    (∀ αp αm : ℝ, avgFidelity a₁ a₂ αp αm ≤ avgFidelity a₁ a₂ 0 (Real.pi / 2)) ∧
    avgFidelity a₁ a₂ 0 (Real.pi / 2) =
      7 / 12 + a₂ / 6 + a₁ / 4 + (Real.sqrt 2 / 6) * (1 - a₂) := by
  have hval_pcc : avgFidelity a₁ a₂ 0 (Real.pi / 2) =
      7 / 12 + a₂ / 6 + a₁ / 4 + (Real.sqrt 2 / 6) * (1 - a₂) := by
    unfold avgFidelity xPlus xMinus
    have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
    rw [mul_zero, Real.cos_zero, h2, Real.cos_pi, zero_add, Real.sin_pi_div_two]
    ring
  refine ⟨fun αp αm => ?_, hval_pcc⟩
  have hsd := avgFidelity_SD_form a₁ a₂ αp αm
  set u : ℝ := Real.sin (αp - αm)
  set A : ℝ := 2 * (1 + 2 * a₂) * Real.cos (αp - αm)
  set B : ℝ := 4 * Real.sqrt 2 * (1 - a₂) - 6 * a₁ * u
  have hu_le : u ≤ 1 := Real.sin_le_one _
  have hu_ge : -1 ≤ u := Real.neg_one_le_sin _
  have htarget_nn : 0 ≤ 6 * a₁ + 4 * Real.sqrt 2 * (1 - a₂) := by
    have h1ma : 0 ≤ 1 - a₂ := by linarith
    positivity
  have hAB_le : A ^ 2 + B ^ 2 ≤ (6 * a₁ + 4 * Real.sqrt 2 * (1 - a₂)) ^ 2 := by
    have hcos_sq : Real.cos (αp - αm) ^ 2 = 1 - u ^ 2 := by
      linarith [Real.cos_sq_add_sin_sq (αp - αm)]
    have hq : A ^ 2 + B ^ 2 =
        (2 * (1 + 2 * a₂)) ^ 2 * (1 - u ^ 2) + (4 * Real.sqrt 2 * (1 - a₂) - 6 * a₁ * u) ^ 2 := by
      dsimp [A, B]; rw [mul_pow, hcos_sq]
    rw [hq, quad_bound_SD]
    have hdiff : (6 * a₁ + 4 * Real.sqrt 2 * (1 - a₂)) ^ 2 -
        (-4 * (xPlus a₁ a₂ * xMinus a₁ a₂) * u ^ 2 - 48 * Real.sqrt 2 * a₁ * (1 - a₂) * u +
          (4 * (1 + 2 * a₂) ^ 2 + 32 * (1 - a₂) ^ 2)) =
        4 * (1 + u) * (12 * Real.sqrt 2 * a₁ * (1 - a₂) -
          xPlus a₁ a₂ * xMinus a₁ a₂ * (1 - u)) := by
      unfold xPlus xMinus
      have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      nlinarith [hsq2]
    have h1pu : 0 ≤ 1 + u := by linarith
    have h1mu : 0 ≤ 1 - u := by linarith
    have h1mu_le2 : 1 - u ≤ 2 := by linarith
    have hfac : 0 ≤ 12 * Real.sqrt 2 * a₁ * (1 - a₂) - xPlus a₁ a₂ * xMinus a₁ a₂ * (1 - u) := by
      have hpos : 0 ≤ 6 * Real.sqrt 2 * a₁ * (1 - a₂) := by
        have h1ma : 0 ≤ 1 - a₂ := by linarith
        positivity
      nlinarith
    nlinarith
  have hcs : (A * Real.cos (αp + αm) + B * Real.sin (αp + αm)) ^ 2 ≤ A ^ 2 + B ^ 2 := by
    have hnonneg : 0 ≤ (A * Real.sin (αp + αm) - B * Real.cos (αp + αm)) ^ 2 := sq_nonneg _
    have hsc : Real.cos (αp + αm) ^ 2 + Real.sin (αp + αm) ^ 2 = 1 :=
      Real.cos_sq_add_sin_sq (αp + αm)
    nlinarith
  have hval_le : A * Real.cos (αp + αm) + B * Real.sin (αp + αm) ≤
      6 * a₁ + 4 * Real.sqrt 2 * (1 - a₂) := by
    have hsq : (A * Real.cos (αp + αm) + B * Real.sin (αp + αm)) ^ 2 ≤
        (6 * a₁ + 4 * Real.sqrt 2 * (1 - a₂)) ^ 2 := hcs.trans hAB_le
    nlinarith [abs_le_of_sq_le_sq hsq htarget_nn]
  have hrew : A * Real.cos (αp + αm) + B * Real.sin (αp + αm) =
      24 * (avgFidelity a₁ a₂ αp αm - (7 / 12 + a₂ / 6)) := by
    dsimp [A, B]; linarith [hsd]
  rw [hval_pcc]
  linarith

/-- **Table I (Universal Cloner, `a₁ = a₂ = 0`):** the optimal average single-copy fidelity
for the uniform distribution on the Bloch sphere is exactly `5/6`, achieved at
`optimalAlphaPlus 0 0 = optimalAlphaMinus 0 0 = arcsin(2√2/3)/2`. -/
theorem universal_cloner_optimal_fidelity :
    (∀ αp αm : ℝ, avgFidelity 0 0 αp αm ≤ 5 / 6) ∧
    avgFidelity 0 0 (optimalAlphaPlus 0 0) (optimalAlphaMinus 0 0) = 5 / 6 := by
  have hx : 0 < xPlus 0 0 * xMinus 0 0 := by unfold xPlus xMinus; norm_num
  have hd : 0 < omegaDisc 0 0 := by unfold omegaDisc; norm_num
  have hG : |gammaParam 0 0| ≤ 1 := by unfold gammaParam; norm_num
  have h := avgFidelity_optimal_interior 0 0 hx (by norm_num) (by norm_num) hd hG
  have hval : 7 / 12 + (0 : ℝ) / 6 +
      Real.sqrt (12 * (1 + 2 * 0) ^ 2 * omegaDisc 0 0 / (xPlus 0 0 * xMinus 0 0)) / 24 = 5 / 6 := by
    unfold omegaDisc xPlus xMinus
    have h36 : Real.sqrt 36 = 6 := by
      rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num [h36]
  rcases h with ⟨h1, h2⟩
  rw [hval] at h1 h2
  exact ⟨h1, h2⟩

/-- **Table I (Equatorial Phase-Covariant Cloner, `θ = π/2`, `a₁ = 0, a₂ = -1/2`):**
the optimal single-copy fidelity is `(2 + √2) / 4 = (1/2) + √2 / 4`, achieved at `α_+ = 0, α_- = π/2`. -/
theorem equatorial_pcc_optimal_fidelity :
    (∀ αp αm : ℝ, avgFidelity 0 (-1 / 2) αp αm ≤ (2 + Real.sqrt 2) / 4) ∧
    avgFidelity 0 (-1 / 2) 0 (Real.pi / 2) = (2 + Real.sqrt 2) / 4 := by
  have hreg : xPlus 0 (-1 / 2) * xMinus 0 (-1 / 2) ≤ 6 * Real.sqrt 2 * 0 * (1 - (-1 / 2)) := by
    unfold xPlus xMinus; norm_num
  have h := avgFidelity_optimal_pcc_north 0 (-1 / 2) le_rfl (by norm_num) hreg
  have hval : 7 / 12 + (-1 / 2 : ℝ) / 6 + 0 / 4 + (Real.sqrt 2 / 6) * (1 - (-1 / 2)) =
      (2 + Real.sqrt 2) / 4 := by ring
  rcases h with ⟨h1, h2⟩
  rw [hval] at h2
  refine ⟨fun αp αm => (h1 αp αm).trans_eq h2, h2⟩

/-- **Table I (General Northern-Hemisphere PCC, `z = cos θ ≥ 0`):**
Evaluating `avgFidelity` at `α_+ = 0, α_- = π/2` recovers Table I's exact PCC fidelity formula
`1/8 * (5 + √2 + 2 cos θ - (√2 - 1) cos(2θ))`. -/
theorem pcc_table1_fidelity_formula (θ : ℝ) :
    singleCopyFidelityFormula 0 (Real.pi / 2) θ =
      (5 + Real.sqrt 2 + 2 * Real.cos θ - (Real.sqrt 2 - 1) * Real.cos (2 * θ)) / 8 := by
  rw [singleCopyFidelity_eq_avgFidelity_pointwise]
  have h := (avgFidelity_optimal_pcc_north (Real.cos θ) ((3 * Real.cos θ ^ 2 - 1) / 2))
  unfold avgFidelity xPlus xMinus
  have h2 : 2 * (Real.pi / 2) = Real.pi := by ring
  rw [mul_zero, Real.cos_zero, h2, Real.cos_pi, zero_add, Real.sin_pi_div_two]
  have hc2 : Real.cos (2 * θ) = 2 * Real.cos θ ^ 2 - 1 := Real.cos_two_mul θ
  rw [hc2]
  ring

/-- **Table I (Mirror Phase-Covariant Cloner, `α_+ = α_- = α`, `Λ = cos α`, `Λ̄ = sin α`):**
Evaluating `singleCopyFidelityFormula α α θ` recovers Table I's exact MPCC fidelity formula
`(1 + Λ²) / 2 - (1 / 2) sin² θ * (Λ² - Λ Λ̄ √2)`. -/
theorem mpcc_table1_fidelity_formula (α θ : ℝ) :
    singleCopyFidelityFormula α α θ =
      (1 + Real.cos α ^ 2) / 2 -
        (1 / 2) * Real.sin θ ^ 2 * (Real.cos α ^ 2 - Real.cos α * Real.sin α * Real.sqrt 2) := by
  unfold singleCopyFidelityFormula
  have hcos_half : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    have h := Real.cos_two_mul (θ / 2)
    have h2 : 2 * (θ / 2) = θ := by ring
    rw [h2] at h
    linarith
  have hsin_half : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
    linarith [hcos_half, Real.cos_sq_add_sin_sq (θ / 2)]
  have hcos4 : Real.cos (θ / 2) ^ 4 = ((1 + Real.cos θ) / 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hcos_half]
  have hsin4 : Real.sin (θ / 2) ^ 4 = ((1 - Real.cos θ) / 2) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsin_half]
  have h2α : α + α = 2 * α := by ring
  rw [hcos4, hsin4, h2α, Real.cos_two_mul α, Real.sin_two_mul α]
  have hs1 := Real.cos_sq_add_sin_sq α
  have hs2 := Real.cos_sq_add_sin_sq θ
  nlinarith

/-- **Erratum witness (Eq. (15), line 433 of arXiv:1007.0780v3):**
For the von Mises–Fisher distribution `g(θ) = κ exp(κ cos θ) / (4π sinh κ)`, the true
first and second Legendre moments satisfy `a₁ = -1/κ + coth κ` and `a₂ = 1 - (3/κ) a₁ ∈ [-1/2, 1]`.
The printed Eq. (15) writes `a₂ = 1 - 3 κ a₁` instead; at `κ = 2`, the printed formula evaluates
to strictly less than `-1`, violating `|P₂(cos θ)| ≤ 1` (indeed `P₂(z) ≥ -1/2`). -/
theorem erratum_eq15_vmf_a2_witness :
    let κ : ℝ := 2
    let a₁ : ℝ := -1 / κ + (Real.exp κ + Real.exp (-κ)) / (Real.exp κ - Real.exp (-κ))
    let printedA₂ : ℝ := 1 - 3 * κ * a₁
    let trueA₂ : ℝ := 1 - (3 / κ) * a₁
    printedA₂ < -1 ∧ -1 / 2 ≤ trueA₂ ∧ trueA₂ ≤ 1 := by
  dsimp only
  have hexp2_gt : (7 : ℝ) < Real.exp 2 := by
    have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 2) 6
    simp [Finset.sum_range_succ, Nat.factorial] at hsum
    linarith
  have hexp_neg2 : Real.exp (-2 : ℝ) = (Real.exp 2)⁻¹ := Real.exp_neg 2
  have hexp_pos : (0 : ℝ) < Real.exp 2 := Real.exp_pos 2
  have hden_pos : (0 : ℝ) < Real.exp 2 - Real.exp (-2 : ℝ) := by
    rw [hexp_neg2]
    have hinv : (Real.exp 2)⁻¹ < 1 := by
      rw [inv_lt_one_iff₀]; right; linarith
    linarith
  have hcoth_gt : (1 : ℝ) < (Real.exp 2 + Real.exp (-2 : ℝ)) / (Real.exp 2 - Real.exp (-2 : ℝ)) := by
    rw [one_lt_div hden_pos]
    have hpos : (0 : ℝ) < Real.exp (-2 : ℝ) := Real.exp_pos _
    linarith
  have hcoth_lt : (Real.exp 2 + Real.exp (-2 : ℝ)) / (Real.exp 2 - Real.exp (-2 : ℝ)) < 3 / 2 := by
    rw [div_lt_iff₀ hden_pos, hexp_neg2]
    have hinv_lt : (Real.exp 2)⁻¹ < 1 / 7 := by
      rw [inv_lt_comm₀ hexp_pos (by norm_num)]; linarith
    linarith
  have ha1_gt : (1 / 2 : ℝ) < -1 / 2 + (Real.exp 2 + Real.exp (-2 : ℝ)) / (Real.exp 2 - Real.exp (-2 : ℝ)) := by
    linarith
  have ha1_lt : -1 / 2 + (Real.exp 2 + Real.exp (-2 : ℝ)) / (Real.exp 2 - Real.exp (-2 : ℝ)) < 1 := by
    linarith
  refine ⟨?_, ?_, ?_⟩ <;> linarith

end QatlibQuantumInformation.Papers.AxisymClone10
