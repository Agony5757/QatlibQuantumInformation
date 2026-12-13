module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Trace
public import QatlibQuantumInformation.Concepts.POVM.JointMeasurability

/-!
# Uncertainty Reconciles Complementarity with Joint Measurability

Formalizes P. Busch and C. R. Shilladay,
*Uncertainty reconciles complementarity with joint measurability*,
Phys. Rev. A 68, 034102 (2003), arXiv:quant-ph/0207081v2.

## Main Results

- `qubitOp_posSemidef_iff`: Exact characterization of PSD qubit operators
  `F = (1/2)(c I + v · σ)` as `‖v‖ ≤ c` (with `0 ≤ c`).
- `probeIsometry_isometry` & `schemeEffect_eq_pullback_eq4`: Exact derivation of the four-effect
  joint POVM `F_{±±}` (Eqs. (2)–(4)) from the object-probe entangled state `|Ψ_f⟩` and
  bipartite projective measurement `P_o^± ⊗ P_p^±`.
- `marginal1_eq5`, `marginal2_eq5`, `marginal3_eq5`: The three marginal unsharp POVMs
  `F^(1)`, `F^(2)`, `F^(3)` (Eq. (5)).
- `marginal1_prob_eq6` & `marginal3_prob_eq7`: Exact reconstruction of sharp probabilities
  from unsharp marginal statistics (Eqs. (6)–(7)).
- `contrast_identity_eq9` & `sharp_marginal_trivializes_complementary_eq8`: Exact contrast
  pay-off identity `C₃² = (1 - C₁²)(1 - C₂²)` (Eq. (9)) and complementarity extremal
  trivialization (Eq. (8)).
- `marginal1_variance_decomp_eq10`: Intrinsic unsharpness variance decomposition
  `Var_ρ(F^(1)) = Var_ρ(σ₃) + (1 - A²)(1 - Var_ρ(σ₃))` (Eq. (10)) and its minimum `1 - A²`.
- `contrast_unsharpness_payoff_eq11_13`: State-independent contrast and unsharpness pay-off
  inequalities `C₃² ≤ 1 - C₁²`, `C₃² ≤ 1 - C₂²`, `U₁ + U₃ ≥ 1`, `U₂ + U₃ ≥ 1` (Eqs. (11)–(13)).
- `unbiased_qubit_jointlyMeasurable_iff` & `orthogonal_qubit_jointlyMeasurable_iff_eq14`:
  Busch's necessary and sufficient coexistence criterion `‖a + b‖/2 + ‖a - b‖/2 ≤ 1` for
  arbitrary unbiased qubit POVMs, reducing to `‖a‖² + ‖b‖² ≤ 1` (Eq. (14)) for orthogonal
  complementary observables.
-/

@[expose] public section

namespace QatlibQuantumInformation.Papers.UnsharpJM03

open Matrix Complex
open scoped ComplexOrder

/-- Pauli `σ₁` matrix on `Fin 2`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, 1; 1, 0]

/-- Pauli `σ₂` matrix on `Fin 2`. -/
def pauliY : Matrix (Fin 2) (Fin 2) ℂ :=
  !![0, -Complex.I; Complex.I, 0]

/-- Pauli `σ₃` matrix on `Fin 2`. -/
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ :=
  !![1, 0; 0, -1]

/-- Euclidean dot product in `ℝ³`. -/
def r3Dot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean norm in `ℝ³`. -/
def r3NormSq (v : Fin 3 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- Euclidean norm in `ℝ³`. -/
noncomputable def r3Norm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (r3NormSq v)

theorem r3NormSq_nonneg (v : Fin 3 → ℝ) : 0 ≤ r3NormSq v := by
  unfold r3NormSq; positivity

theorem r3Norm_nonneg (v : Fin 3 → ℝ) : 0 ≤ r3Norm v :=
  Real.sqrt_nonneg _

theorem r3Norm_sq (v : Fin 3 → ℝ) : r3Norm v ^ 2 = r3NormSq v :=
  Real.sq_sqrt (r3NormSq_nonneg v)

/-- Spin operator `v · σ = v₀ σ₁ + v₁ σ₂ + v₂ σ₃`. -/
def pauliDot (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  (v 0 : ℂ) • pauliX + (v 1 : ℂ) • pauliY + (v 2 : ℂ) • pauliZ

/-- General qubit operator `(1/2)(c I + v · σ)`. -/
noncomputable def qubitOp (c : ℝ) (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) + pauliDot v)

theorem pauliDot_herm (v : Fin 3 → ℝ) : (pauliDot v)ᴴ = pauliDot v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauliDot, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply]

theorem qubitOp_herm (c : ℝ) (v : Fin 3 → ℝ) : (qubitOp c v)ᴴ = qubitOp c v := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [qubitOp, pauliDot, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply] <;> ring

theorem qubitOp_trace (c : ℝ) (v : Fin 3 → ℝ) : (qubitOp c v).trace = (c : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, qubitOp, pauliDot,
    pauliX, pauliY, pauliZ, Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply,
    Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  push_cast
  ring

/-- Every `2 × 2` Hermitian matrix has a unique Bloch decomposition `qubitOp c v`. -/
def blochScalar (M : Matrix (Fin 2) (Fin 2) ℂ) : ℝ :=
  M.trace.re

def blochVec (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 3 → ℝ
  | 0 => (M * pauliX).trace.re
  | 1 => (M * pauliY).trace.re
  | 2 => (M * pauliZ).trace.re

theorem qubitOp_blochScalar (c : ℝ) (v : Fin 3 → ℝ) : blochScalar (qubitOp c v) = c := by
  simp [blochScalar, qubitOp_trace]

theorem qubitOp_blochVec (c : ℝ) (v : Fin 3 → ℝ) : blochVec (qubitOp c v) = v := by
  ext k
  fin_cases k <;>
    simp [blochVec, Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring

theorem herm_eq_qubitOp_bloch (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : Mᴴ = M) :
    M = qubitOp (blochScalar M) (blochVec M) := by
  have h00_im : (M 0 0).im = 0 := by
    have h := congrFun (congrFun hM 0) 0
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp at him; linarith
  have h11_im : (M 1 1).im = 0 := by
    have h := congrFun (congrFun hM 1) 1
    simp only [Matrix.conjTranspose_apply, Complex.star_def] at h
    have him := congrArg Complex.im h
    simp at him; linarith
  have h10 : M 1 0 = star (M 0 1) := by
    have h := congrFun (congrFun hM 1) 0
    simpa [Matrix.conjTranspose_apply] using h.symm
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [qubitOp, pauliDot, pauliX, pauliY, pauliZ, blochScalar, blochVec,
      Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two];
     apply Complex.ext <;> simp [h10, h00_im, h11_im] <;> ring)

/-- Exact PSD characterization for `qubitOp c v`: `qubitOp c v ≥ 0 ↔ r3Norm v ≤ c`. -/
theorem qubitOp_posSemidef_iff (c : ℝ) (v : Fin 3 → ℝ) :
    (qubitOp c v).PosSemidef ↔ r3Norm v ≤ c := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  have hherm : (qubitOp c v).IsHermitian := qubitOp_herm c v
  have hre : ∀ w : Fin 2 → ℂ,
      (star w ⬝ᵥ (qubitOp c v).mulVec w).re =
        (1 / 2) * ((c + v 2) * ‖w 0‖ ^ 2 + (c - v 2) * ‖w 1‖ ^ 2 +
          2 * (v 0 * ((w 0).re * (w 1).re + (w 0).im * (w 1).im) +
               v 1 * ((w 0).re * (w 1).im - (w 0).im * (w 1).re))) := by
    intro w
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, qubitOp, pauliDot,
      pauliX, pauliY, pauliZ, ← Complex.normSq_eq_norm_sq,
      Complex.normSq_apply]
    ring
  have him : ∀ w : Fin 2 → ℂ, (star w ⬝ᵥ (qubitOp c v).mulVec w).im = 0 := by
    intro w
    simp [dotProduct, Matrix.mulVec, Fin.sum_univ_two, qubitOp, pauliDot,
      pauliX, pauliY, pauliZ]
    ring
  constructor
  · rintro ⟨_, hnn⟩
    have hge : ∀ w : Fin 2 → ℂ, 0 ≤ (star w ⬝ᵥ (qubitOp c v).mulVec w).re := fun w => by
      have hw := hnn w
      rw [RCLike.nonneg_iff] at hw
      exact hw.1
    have h0 : 0 ≤ c + v 2 := by
      have := hge ![1, 0]
      rw [hre] at this
      simp at this; linarith
    have h1 : 0 ≤ c - v 2 := by
      have := hge ![0, 1]
      rw [hre] at this
      simp at this; linarith
    have hc : 0 ≤ c := by linarith
    have hsq : r3NormSq v ≤ c ^ 2 := by
      by_cases hcz : c + v 2 = 0
      · have hv2 : v 2 = -c := by linarith
        have hv0 : v 0 = 0 := by
          by_contra hne
          let t : ℝ := -((c - v 2 + 1) / (2 * v 0))
          have hw := hge ![(t : ℂ), (1 : ℂ)]
          rw [hre] at hw
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, norm_one, one_pow,
            Complex.ofReal_re, Complex.ofReal_im, Complex.one_re, Complex.one_im,
            mul_zero, add_zero, sub_zero, mul_one, hcz, zero_mul, zero_add] at hw
          have hmul : v 0 * t = -(c - v 2 + 1) / 2 := by
            dsimp [t]; field_simp [hne]
          nlinarith
        have hv1 : v 1 = 0 := by
          by_contra hne
          let t : ℝ := -((c - v 2 + 1) / (2 * v 1))
          have hw := hge ![(t : ℂ), Complex.I]
          rw [hre] at hw
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Complex.norm_real, Real.norm_eq_abs, sq_abs, Complex.norm_I, one_pow,
            Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
            mul_zero, add_zero, sub_zero, mul_one, hcz, zero_mul, zero_add] at hw
          have hmul : v 1 * t = -(c - v 2 + 1) / 2 := by
            dsimp [t]; field_simp [hne]
          nlinarith
        unfold r3NormSq
        rw [hv0, hv1, hv2]; ring_nf; exact le_rfl
      · have hpos : 0 < c + v 2 := lt_of_le_of_ne h0 (Ne.symm hcz)
        let w : Fin 2 → ℂ := ![((-(v 0) : ℂ) + Complex.I * (v 1 : ℂ)), ((c + v 2 : ℝ) : ℂ)]
        have hw := hge w
        rw [hre] at hw
        have hw0 : ‖w 0‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
          simp only [w, Matrix.cons_val_zero, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.add_re, Complex.neg_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
            Complex.I_im, Complex.ofReal_im, Complex.add_im, Complex.neg_im, Complex.mul_im]
          ring
        have hw1 : ‖w 1‖ ^ 2 = (c + v 2) ^ 2 := by
          change ‖((c + v 2 : ℝ) : ℂ)‖ ^ 2 = (c + v 2) ^ 2
          rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
        have hcross : v 0 * ((w 0).re * (w 1).re + (w 0).im * (w 1).im) +
            v 1 * ((w 0).re * (w 1).im - (w 0).im * (w 1).re) =
            -(v 0 ^ 2 + v 1 ^ 2) * (c + v 2) := by
          simp [w]; ring
        rw [hw0, hw1, hcross] at hw
        have hfac : (1 / 2 : ℝ) * ((c + v 2) * (v 0 ^ 2 + v 1 ^ 2) +
            (c - v 2) * (c + v 2) ^ 2 + 2 * (-(v 0 ^ 2 + v 1 ^ 2) * (c + v 2))) =
            (1 / 2) * (c + v 2) * (c ^ 2 - r3NormSq v) := by
          unfold r3NormSq; ring
        rw [hfac] at hw
        nlinarith
    have hnorm : r3Norm v = Real.sqrt (r3NormSq v) := rfl
    rw [hnorm]
    exact Real.sqrt_le_iff.mpr ⟨hc, hsq⟩
  · intro hle
    refine ⟨hherm, fun w => ?_⟩
    rw [RCLike.nonneg_iff]
    refine ⟨?_, by simpa using him w⟩
    change 0 ≤ (star w ⬝ᵥ (qubitOp c v).mulVec w).re
    rw [hre]
    have hc : 0 ≤ c := le_trans (r3Norm_nonneg v) hle
    have hsq : r3NormSq v ≤ c ^ 2 := by
      have hmul := mul_self_le_mul_self (r3Norm_nonneg v) hle
      rw [← sq, ← sq, r3Norm_sq] at hmul
      exact hmul
    have hcz : 0 ≤ c + v 2 := by
      have : v 2 ^ 2 ≤ c ^ 2 := le_trans (by unfold r3NormSq; nlinarith) hsq
      nlinarith
    have hcm : 0 ≤ c - v 2 := by
      have : v 2 ^ 2 ≤ c ^ 2 := le_trans (by unfold r3NormSq; nlinarith) hsq
      nlinarith
    set a : ℝ := (w 0).re * (w 1).re + (w 0).im * (w 1).im
    set b : ℝ := (w 0).re * (w 1).im - (w 0).im * (w 1).re
    have hab : a ^ 2 + b ^ 2 = ‖w 0‖ ^ 2 * ‖w 1‖ ^ 2 := by
      simp only [a, b, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    have hcs : (v 0 * a + v 1 * b) ^ 2 ≤ (v 0 ^ 2 + v 1 ^ 2) * (a ^ 2 + b ^ 2) := by
      nlinarith [sq_nonneg (v 0 * b - v 1 * a)]
    have hbound : (v 0 * a + v 1 * b) ^ 2 ≤ ((c + v 2) * ‖w 0‖ ^ 2) * ((c - v 2) * ‖w 1‖ ^ 2) := by
      have h1 : v 0 ^ 2 + v 1 ^ 2 ≤ (c + v 2) * (c - v 2) := by
        unfold r3NormSq at hsq; nlinarith
      calc (v 0 * a + v 1 * b) ^ 2
          ≤ (v 0 ^ 2 + v 1 ^ 2) * (a ^ 2 + b ^ 2) := hcs
        _ = (v 0 ^ 2 + v 1 ^ 2) * (‖w 0‖ ^ 2 * ‖w 1‖ ^ 2) := by rw [hab]
        _ ≤ ((c + v 2) * (c - v 2)) * (‖w 0‖ ^ 2 * ‖w 1‖ ^ 2) :=
            mul_le_mul_of_nonneg_right h1 (by positivity)
        _ = ((c + v 2) * ‖w 0‖ ^ 2) * ((c - v 2) * ‖w 1‖ ^ 2) := by ring
    have hsum_nn : 0 ≤ (c + v 2) * ‖w 0‖ ^ 2 + (c - v 2) * ‖w 1‖ ^ 2 := by positivity
    have ham : 4 * (v 0 * a + v 1 * b) ^ 2 ≤
        ((c + v 2) * ‖w 0‖ ^ 2 + (c - v 2) * ‖w 1‖ ^ 2) ^ 2 := by
      nlinarith [sq_nonneg ((c + v 2) * ‖w 0‖ ^ 2 - (c - v 2) * ‖w 1‖ ^ 2)]
    nlinarith

/-- Any PSD `2 × 2` matrix satisfies `r3Norm (blochVec M) ≤ blochScalar M`. -/
theorem posSemidef_r3Norm_blochVec_le (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.PosSemidef) :
    r3Norm (blochVec M) ≤ blochScalar M := by
  have heq := herm_eq_qubitOp_bloch M hM.isHermitian
  rw [heq] at hM
  exact (qubitOp_posSemidef_iff _ _).mp hM

/-- The trace inner product of a qubit state `ρ = qubitOp 1 r` with `qubitOp c v` is
`(1/2)(c + r · v)`. -/
theorem trace_mul_qubitOp (r v : Fin 3 → ℝ) (c : ℝ) :
    (qubitOp 1 r * qubitOp c v).trace = (((c + r3Dot r v) / 2 : ℝ) : ℂ) := by
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    qubitOp, pauliDot, pauliX, pauliY, pauliZ, r3Dot,
    Matrix.smul_apply, Matrix.add_apply, Matrix.one_apply, Matrix.of_apply,
    Matrix.cons_val', Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul]
  apply Complex.ext <;> simp <;> ring

/-!
## Section 1: Busch–Shilladay Entangled Object–Probe Joint Measurement Scheme (Eqs. (1)–(9))
-/

/-- The parameters `(θ_o, φ_o, θ_p, φ_p, φ)` of the Busch–Shilladay scheme. -/
structure SchemeParams where
  θo : ℝ
  φo : ℝ
  θp : ℝ
  φp : ℝ
  φ : ℝ

namespace SchemeParams

/-- Unit Bloch vector `o = (sin θ_o cos φ_o, sin θ_o sin φ_o, cos θ_o)`. -/
noncomputable def vecO (s : SchemeParams) : Fin 3 → ℝ
  | 0 => Real.sin s.θo * Real.cos s.φo
  | 1 => Real.sin s.θo * Real.sin s.φo
  | 2 => Real.cos s.θo

/-- Unit Bloch vector `p = (sin θ_p cos φ_p, sin θ_p sin φ_p, cos θ_p)`. -/
noncomputable def vecP (s : SchemeParams) : Fin 3 → ℝ
  | 0 => Real.sin s.θp * Real.cos s.φp
  | 1 => Real.sin s.θp * Real.sin s.φp
  | 2 => Real.cos s.θp

theorem vecO_normSq (s : SchemeParams) : r3NormSq s.vecO = 1 := by
  unfold r3NormSq vecO
  have h1 := Real.sin_sq_add_cos_sq s.φo
  have h2 := Real.sin_sq_add_cos_sq s.θo
  nlinarith

theorem vecP_normSq (s : SchemeParams) : r3NormSq s.vecP = 1 := by
  unfold r3NormSq vecP
  have h1 := Real.sin_sq_add_cos_sq s.φp
  have h2 := Real.sin_sq_add_cos_sq s.θp
  nlinarith

/-- Sharp spectral projections `P_o^± = (I ± o · σ)/2` and `P_p^± = (I ± p · σ)/2`. -/
noncomputable def projO (s : SchemeParams) (sgn : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qubitOp 1 (fun i => sgn * s.vecO i)

noncomputable def projP (s : SchemeParams) (sgn : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  qubitOp 1 (fun i => sgn * s.vecP i)

/-- The parameter `A = -sin θ_o cos(φ_o + φ)` (p. 2). -/
noncomputable def A (s : SchemeParams) : ℝ :=
  -Real.sin s.θo * Real.cos (s.φo + s.φ)

/-- The parameter `B = cos θ_p` (p. 2). -/
noncomputable def B (s : SchemeParams) : ℝ :=
  Real.cos s.θp

/-- Auxiliary quantities `W, X, Y, Z` (p. 2). -/
noncomputable def W (s : SchemeParams) : ℝ := Real.cos (s.φ - s.φp)
noncomputable def X (s : SchemeParams) : ℝ := Real.sin (s.φ - s.φp)
noncomputable def Y (s : SchemeParams) : ℝ := Real.cos s.θo * Real.sin s.θp
noncomputable def Z (s : SchemeParams) : ℝ := Real.sin s.θo * Real.sin (s.φo + s.φ) * Real.sin s.θp

/-- Components `N₁ = WY + XZ`, `N₂ = -XY + WZ` (p. 2). -/
noncomputable def N1 (s : SchemeParams) : ℝ := s.W * s.Y + s.X * s.Z
noncomputable def N2 (s : SchemeParams) : ℝ := -s.X * s.Y + s.W * s.Z

/-- The equatorial vector `N = (N₁, N₂, 0)`. -/
noncomputable def vecN (s : SchemeParams) : Fin 3 → ℝ
  | 0 => s.N1
  | 1 => s.N2
  | 2 => 0

/-- Phase factor `e^{i φ} = cos φ + i sin φ`. -/
noncomputable def phase (φ : ℝ) : ℂ :=
  (Real.cos φ : ℂ) + Complex.I * (Real.sin φ : ℂ)

theorem phase_eq_exp (φ : ℝ) : phase φ = Complex.exp (Complex.I * (φ : ℂ)) := by
  unfold phase
  rw [mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I]
  simp [Complex.ofReal_cos, Complex.ofReal_sin, mul_comm]

/-- The isometry `V_φ : ℂ² → ℂ² ⊗ ℂ²` mapping `|ψ_i⟩ = α|+⟩ + β|-⟩` to `|Ψ_f⟩` of Eq. (2):
`V_φ |+⟩ = (1/√2)(|+⟩ - e^{-iφ}|-⟩)|+⟩`, `V_φ |-⟩ = (1/√2)(e^{iφ}|+⟩ + |-⟩)|-⟩`. -/
noncomputable def probeIsometry (φ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2) ℂ :=
  Matrix.of fun (o, p) inp =>
    let invRt2 : ℂ := ((1 / Real.sqrt 2 : ℝ) : ℂ)
    match inp, o, p with
    | 0, 0, 0 => invRt2
    | 0, 1, 0 => -invRt2 * phase (-φ)
    | 1, 0, 1 => invRt2 * phase φ
    | 1, 1, 1 => invRt2
    | _, _, _ => 0

theorem probeIsometry_isometry (φ : ℝ) :
    (probeIsometry φ)ᴴ * probeIsometry φ = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsin : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq φ]
  ext i j
  fin_cases i <;> fin_cases j
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, probeIsometry, phase,
      Fintype.sum_prod_type, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    apply Complex.ext
    · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring_nf; simp only [hsin, hsq]; ring
    · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, probeIsometry, phase,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, probeIsometry, phase,
      Fintype.sum_prod_type, Fin.sum_univ_two]
  · simp [Matrix.mul_apply, Matrix.conjTranspose_apply, probeIsometry, phase,
      Fintype.sum_prod_type, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    apply Complex.ext
    · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring_nf; simp only [hsin, hsq]; ring
    · simp [-Complex.ofReal_cos, -Complex.ofReal_sin]; ring

/-- Kronecker product of two `2 × 2` matrices on `Fin 2 × Fin 2`. -/
def kron2 (M N : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun (o₁, p₁) (o₂, p₂) => M o₁ o₂ * N p₁ p₂

/-- The four explicit effects `F_{++}, F_{+-}, F_{-+}, F_{--}` of Eq. (4) indexed by
signs `so, sp ∈ {1, -1}`. -/
noncomputable def schemeEffect (s : SchemeParams) (so sp : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ((1 / 2 : ℝ) : ℂ) • qubitOp (1 + so * sp * s.A * s.B)
    (fun k => match k with
      | 0 => so * sp * s.N1
      | 1 => so * sp * s.N2
      | 2 => so * s.A + sp * s.B)

/-- **Eqs. (2)–(4)** — Exact derivation of all four effects `F_{±±}` from the entangled
object–probe final state `|Ψ_f⟩ = V_φ |ψ_i⟩` and bipartite projective measurement
`P_o^{so} ⊗ P_p^{sp}` (`so, sp ∈ {+1, -1}`):
`V_φᴴ (P_o^{so} ⊗ P_p^{sp}) V_φ = F_{so, sp}`. -/
theorem schemeEffect_eq_pullback_eq4 (s : SchemeParams) (so sp : ℝ) :
    (probeIsometry s.φ)ᴴ * kron2 (s.projO so) (s.projP sp) * probeIsometry s.φ =
      s.schemeEffect so sp := by
  have hsq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsin : Real.sin s.φ ^ 2 = 1 - Real.cos s.φ ^ 2 := by
    linarith [Real.sin_sq_add_cos_sq s.φ]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, probeIsometry, phase, kron2,
      projO, projP, schemeEffect, qubitOp, pauliDot, pauliX, pauliY, pauliZ,
      vecO, vecP, A, B, N1, N2, W, X, Y, Z,
      Fintype.sum_prod_type, Fin.sum_univ_two,
      Real.cos_add, Real.sin_add, Real.cos_sub, Real.sin_sub,
      -Complex.ofReal_cos, -Complex.ofReal_sin];
     apply Complex.ext <;> simp [-Complex.ofReal_cos, -Complex.ofReal_sin] <;>
       (try ring_nf) <;> (try simp only [hsin, hsq]) <;> ring)

/-- Every effect `F_{±±}` in Eq. (4) is positive semidefinite (directly via pullback of
the PSD tensor projection `P_o^{so} ⊗ P_p^{sp}`). -/
theorem schemeEffect_posSemidef (s : SchemeParams) (so sp : ℝ)
    (hso : so ^ 2 = 1) (hsp : sp ^ 2 = 1) :
    (s.schemeEffect so sp).PosSemidef := by
  rw [← s.schemeEffect_eq_pullback_eq4 so sp]
  have hproj_sq : ∀ v : Fin 3 → ℝ, r3NormSq v = 1 →
      (qubitOp 1 v)ᴴ * qubitOp 1 v = qubitOp 1 v := by
    intro v hv
    unfold r3NormSq at hv
    ext i j
    fin_cases i <;> fin_cases j <;>
      (simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
        qubitOp, pauliDot, pauliX, pauliY, pauliZ];
       apply Complex.ext <;> (simp; nlinarith [hv]))
  have hO2 : (s.projO so)ᴴ * s.projO so = s.projO so := by
    apply hproj_sq
    unfold r3NormSq
    have := s.vecO_normSq; unfold r3NormSq at this
    calc (so * s.vecO 0) ^ 2 + (so * s.vecO 1) ^ 2 + (so * s.vecO 2) ^ 2
        = so ^ 2 * (s.vecO 0 ^ 2 + s.vecO 1 ^ 2 + s.vecO 2 ^ 2) := by ring
      _ = 1 := by rw [hso, this, one_mul]
  have hP2 : (s.projP sp)ᴴ * s.projP sp = s.projP sp := by
    apply hproj_sq
    unfold r3NormSq
    have := s.vecP_normSq; unfold r3NormSq at this
    calc (sp * s.vecP 0) ^ 2 + (sp * s.vecP 1) ^ 2 + (sp * s.vecP 2) ^ 2
        = sp ^ 2 * (s.vecP 0 ^ 2 + s.vecP 1 ^ 2 + s.vecP 2 ^ 2) := by ring
      _ = 1 := by rw [hsp, this, one_mul]
  have hk : (kron2 (s.projO so) (s.projP sp)).PosSemidef := by
    have hfact : kron2 (s.projO so) (s.projP sp) =
        (kron2 (s.projO so) (s.projP sp))ᴴ * kron2 (s.projO so) (s.projP sp) := by
      ext ⟨o₁, p₁⟩ ⟨o₂, p₂⟩
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, kron2, Matrix.of_apply,
        Fintype.sum_prod_type, star_mul']
      conv_lhs => rw [← hO2, ← hP2]
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    rw [hfact]
    exact Matrix.posSemidef_conjTranspose_mul_self (kron2 (s.projO so) (s.projP sp))
  exact hk.conjTranspose_mul_mul_same (probeIsometry s.φ)

/-- The four effects `F_{++}, F_{+-}, F_{-+}, F_{--}` sum to the identity `I` (Eq. (4)). -/
theorem schemeEffect_sum_one (s : SchemeParams) :
    s.schemeEffect 1 1 + s.schemeEffect 1 (-1) +
      s.schemeEffect (-1) 1 + s.schemeEffect (-1) (-1) = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schemeEffect, qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring

/-- **Eq. (5), first marginal**: `F^(1)_± = F_{±+} + F_{±-} = (1/2)(I ± A σ₃)`. -/
theorem marginal1_eq5 (s : SchemeParams) (so : ℝ) :
    s.schemeEffect so 1 + s.schemeEffect so (-1) =
      qubitOp 1 ![0, 0, so * s.A] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schemeEffect, qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring

/-- **Eq. (5), second marginal**: `F^(2)_± = F_{+±} + F_{-±} = (1/2)(I ± B σ₃)`. -/
theorem marginal2_eq5 (s : SchemeParams) (sp : ℝ) :
    s.schemeEffect 1 sp + s.schemeEffect (-1) sp =
      qubitOp 1 ![0, 0, sp * s.B] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [schemeEffect, qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring

/-- **Eq. (5), third marginal**:
`F^(3)_+ = F_{++} + F_{--} = (1/2)((1 + AB)I + N₁ σ₁ + N₂ σ₂)` and
`F^(3)_- = F_{+-} + F_{-+} = (1/2)((1 - AB)I - N₁ σ₁ - N₂ σ₂)`. -/
theorem marginal3_eq5 (s : SchemeParams) :
    s.schemeEffect 1 1 + s.schemeEffect (-1) (-1) =
      qubitOp (1 + s.A * s.B) ![s.N1, s.N2, 0] ∧
    s.schemeEffect 1 (-1) + s.schemeEffect (-1) 1 =
      qubitOp (1 - s.A * s.B) ![-s.N1, -s.N2, 0] := by
  constructor <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [schemeEffect, qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring

/-- **Eq. (6)**: Marginal probability reconstruction for `F^(1)_+` on any qubit state
`ρ = qubitOp 1 r`:
`Tr(ρ F^(1)_+) = A · Tr(ρ P^+_{σ₃}) + (1 - A) / 2`. -/
theorem marginal1_prob_eq6 (s : SchemeParams) (r : Fin 3 → ℝ) :
    (qubitOp 1 r * (s.schemeEffect 1 1 + s.schemeEffect 1 (-1))).trace.re =
      s.A * (qubitOp 1 r * qubitOp 1 ![0, 0, 1]).trace.re + (1 - s.A) / 2 := by
  rw [s.marginal1_eq5 1, trace_mul_qubitOp, trace_mul_qubitOp]
  simp [r3Dot]
  ring

/-- **Eq. (7)**: Marginal probability reconstruction for `F^(3)_+` on any qubit state
`ρ = qubitOp 1 r` (when `‖N‖ > 0` with unit vector `n = N / ‖N‖`):
`Tr(ρ F^(3)_+) = (1 + AB - ‖N‖) / 2 + ‖N‖ · Tr(ρ P^+_n)`. -/
theorem marginal3_prob_eq7 (s : SchemeParams) (r : Fin 3 → ℝ) (hN : 0 < r3Norm s.vecN) :
    (qubitOp 1 r * (s.schemeEffect 1 1 + s.schemeEffect (-1) (-1))).trace.re =
      (1 + s.A * s.B - r3Norm s.vecN) / 2 +
        r3Norm s.vecN * (qubitOp 1 r * qubitOp 1 (fun i => s.vecN i / r3Norm s.vecN)).trace.re := by
  rw [(s.marginal3_eq5).1, trace_mul_qubitOp, trace_mul_qubitOp]
  simp only [Complex.ofReal_re, r3Dot, vecN, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val]
  have hne : r3Norm s.vecN ≠ 0 := hN.ne'
  field_simp [hne]
  ring

/-- **Eq. (9) (Exact Contrast Pay-Off Identity)**:
`N₁² + N₂² = (1 - A²)(1 - B²)`, i.e., `C₃² = (1 - C₁²)(1 - C₂²)` where
`C₁ = |A|`, `C₂ = |B|`, `C₃ = √(N₁² + N₂²)`. -/
theorem contrast_identity_eq9 (s : SchemeParams) :
    s.N1 ^ 2 + s.N2 ^ 2 = (1 - s.A ^ 2) * (1 - s.B ^ 2) ∧
    r3Norm s.vecN ^ 2 = (1 - |s.A| ^ 2) * (1 - |s.B| ^ 2) := by
  have hmain : s.N1 ^ 2 + s.N2 ^ 2 = (1 - s.A ^ 2) * (1 - s.B ^ 2) := by
    unfold N1 N2 W X Y Z A B
    have h1 := Real.sin_sq_add_cos_sq (s.φ - s.φp)
    have h2 := Real.sin_sq_add_cos_sq s.θp
    have h3 := Real.sin_sq_add_cos_sq s.θo
    have h4 := Real.sin_sq_add_cos_sq (s.φo + s.φ)
    calc (Real.cos (s.φ - s.φp) * (Real.cos s.θo * Real.sin s.θp) +
            Real.sin (s.φ - s.φp) * (Real.sin s.θo * Real.sin (s.φo + s.φ) * Real.sin s.θp)) ^ 2 +
          (-(Real.sin (s.φ - s.φp)) * (Real.cos s.θo * Real.sin s.θp) +
            Real.cos (s.φ - s.φp) * (Real.sin s.θo * Real.sin (s.φo + s.φ) * Real.sin s.θp)) ^ 2
        = (Real.cos (s.φ - s.φp) ^ 2 + Real.sin (s.φ - s.φp) ^ 2) *
          Real.sin s.θp ^ 2 * (Real.cos s.θo ^ 2 + Real.sin s.θo ^ 2 * Real.sin (s.φo + s.φ) ^ 2) := by ring
      _ = 1 * (1 - Real.cos s.θp ^ 2) *
          (1 - Real.sin s.θo ^ 2 * Real.cos (s.φo + s.φ) ^ 2) := by
          have ha : Real.cos (s.φ - s.φp) ^ 2 + Real.sin (s.φ - s.φp) ^ 2 = 1 := by linarith
          have hb : Real.sin s.θp ^ 2 = 1 - Real.cos s.θp ^ 2 := by linarith
          have hc : Real.cos s.θo ^ 2 + Real.sin s.θo ^ 2 * Real.sin (s.φo + s.φ) ^ 2 =
              1 - Real.sin s.θo ^ 2 * Real.cos (s.φo + s.φ) ^ 2 := by nlinarith
          rw [ha, hb, hc]
      _ = (1 - (-Real.sin s.θo * Real.cos (s.φo + s.φ)) ^ 2) * (1 - Real.cos s.θp ^ 2) := by ring
  refine ⟨hmain, ?_⟩
  rw [r3Norm_sq, sq_abs, sq_abs]
  unfold r3NormSq vecN
  simpa using hmain

/-- **Eq. (8) (Bohr Complementarity Extremal Trivialization)**:
1. If the third marginal `F^(3)` is sharp (`N₁² + N₂² = 1`), then `A = 0` and `B = 0`, so both
   `F^(1)` and `F^(2)` become trivial (`I/2`).
2. Conversely, if `F^(1)` is sharp (`|A| = 1`) or `F^(2)` is sharp (`|B| = 1`), then
   `N₁ = 0` and `N₂ = 0`, so `F^(3)` becomes trivial (proportional to `I`). -/
theorem sharp_marginal_trivializes_complementary_eq8 (s : SchemeParams) :
    (s.N1 ^ 2 + s.N2 ^ 2 = 1 → s.A = 0 ∧ s.B = 0) ∧
    ((|s.A| = 1 ∨ |s.B| = 1) → s.N1 = 0 ∧ s.N2 = 0) := by
  have hid := (s.contrast_identity_eq9).1
  have hA2 : s.A ^ 2 ≤ 1 := by
    unfold A
    have h1 : Real.sin s.θo ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq s.θo]
    have h2 : Real.cos (s.φo + s.φ) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (s.φo + s.φ)]
    nlinarith [sq_nonneg (Real.sin s.θo), sq_nonneg (Real.cos (s.φo + s.φ))]
  have hB2 : s.B ^ 2 ≤ 1 := by
    unfold B; nlinarith [Real.sin_sq_add_cos_sq s.θp]
  constructor
  · intro hsharp
    have hprod : (1 - s.A ^ 2) * (1 - s.B ^ 2) = 1 := by linarith
    have hA0 : s.A ^ 2 = 0 := by nlinarith [sq_nonneg s.A, sq_nonneg s.B]
    have hB0 : s.B ^ 2 = 0 := by nlinarith [sq_nonneg s.A, sq_nonneg s.B]
    exact ⟨sq_eq_zero_iff.mp hA0, sq_eq_zero_iff.mp hB0⟩
  · intro hsharp
    have hzero : s.N1 ^ 2 + s.N2 ^ 2 = 0 := by
      rcases hsharp with hA | hB
      · have : s.A ^ 2 = 1 := by rw [← sq_abs, hA]; norm_num
        rw [hid, this]; ring
      · have : s.B ^ 2 = 1 := by rw [← sq_abs, hB]; norm_num
        rw [hid, this]; ring
    exact ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg s.N1, sq_nonneg s.N2]),
      sq_eq_zero_iff.mp (by nlinarith [sq_nonneg s.N1, sq_nonneg s.N2])⟩

/-- **Eq. (10) (Intrinsic Unsharpness Variance Decomposition)**:
For any qubit state `ρ = qubitOp 1 r` (`‖r‖ ≤ 1`), the `±1`-valued outcome variance of the
unsharp marginal `F^(1)_± = (1/2)(I ± A σ₃)` is
`Var_ρ(F^(1)) = 1 - A² r₃² = Var_ρ(σ₃) + (1 - A²)(1 - Var_ρ(σ₃))`,
which satisfies `Var_ρ(F^(1)) ≥ 1 - A²` for every state and attains its minimum `1 - A²`
on the eigenstates `r = (0, 0, ±1)` of `σ₃`. -/
theorem marginal1_variance_decomp_eq10 (s : SchemeParams) (r : Fin 3 → ℝ) (hr : r3Norm r ≤ 1) :
    let meanF1 := (qubitOp 1 r * (s.schemeEffect 1 1 + s.schemeEffect 1 (-1))).trace.re -
      (qubitOp 1 r * (s.schemeEffect (-1) 1 + s.schemeEffect (-1) (-1))).trace.re
    let varF1 := 1 - meanF1 ^ 2
    let varS3 := 1 - r 2 ^ 2
    meanF1 = s.A * r 2 ∧
    varF1 = varS3 + (1 - s.A ^ 2) * (1 - varS3) ∧
    1 - s.A ^ 2 ≤ varF1 := by
  have hmean :
      (qubitOp 1 r * (s.schemeEffect 1 1 + s.schemeEffect 1 (-1))).trace.re -
      (qubitOp 1 r * (s.schemeEffect (-1) 1 + s.schemeEffect (-1) (-1))).trace.re =
        s.A * r 2 := by
    rw [s.marginal1_eq5 1, s.marginal1_eq5 (-1), trace_mul_qubitOp, trace_mul_qubitOp]
    simp [r3Dot]
    ring
  have hr2 : r 2 ^ 2 ≤ 1 := by
    have hsq : r3NormSq r ≤ 1 := by
      have hmul := mul_self_le_mul_self (r3Norm_nonneg r) hr
      rw [← sq, r3Norm_sq] at hmul
      simpa using hmul
    unfold r3NormSq at hsq; nlinarith [sq_nonneg (r 0), sq_nonneg (r 1)]
  refine ⟨hmean, ?_, ?_⟩
  · rw [hmean]; ring
  · rw [hmean]; nlinarith [sq_nonneg s.A]

/-- **Eqs. (11)–(13) (Contrast and Unsharpness Pay-Off Inequalities)**:
With contrasts `C₁ = |A|`, `C₂ = |B|`, `C₃ = ‖N‖` and unsharpnesses `U_i = 1 - C_i²`:
- `N₁² + N₂² + A² ≤ 1` and `N₁² + N₂² + B² ≤ 1` (Eq. (11));
- `C₃² ≤ 1 - C₁²` and `C₃² ≤ 1 - C₂²` (Eq. (12));
- `U₁ + U₃ ≥ 1` and `U₂ + U₃ ≥ 1` (Eq. (13));
- Equality `N₁² + N₂² + A² = 1` holds whenever `B = 0` (and `N₁² + N₂² + B² = 1` whenever `A = 0`). -/
theorem contrast_unsharpness_payoff_eq11_13 (s : SchemeParams) :
    let C1 := |s.A|
    let C2 := |s.B|
    let C3 := r3Norm s.vecN
    let U1 := 1 - C1 ^ 2
    let U2 := 1 - C2 ^ 2
    let U3 := 1 - C3 ^ 2
    (s.N1 ^ 2 + s.N2 ^ 2 + s.A ^ 2 ≤ 1) ∧
    (s.N1 ^ 2 + s.N2 ^ 2 + s.B ^ 2 ≤ 1) ∧
    (C3 ^ 2 ≤ 1 - C1 ^ 2) ∧
    (C3 ^ 2 ≤ 1 - C2 ^ 2) ∧
    (1 ≤ U1 + U3) ∧
    (1 ≤ U2 + U3) ∧
    (s.B = 0 → s.N1 ^ 2 + s.N2 ^ 2 + s.A ^ 2 = 1) ∧
    (s.A = 0 → s.N1 ^ 2 + s.N2 ^ 2 + s.B ^ 2 = 1) := by
  have hid := (s.contrast_identity_eq9).1
  have hA2 : s.A ^ 2 ≤ 1 := by
    unfold A
    have h1 : Real.sin s.θo ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq s.θo]
    have h2 : Real.cos (s.φo + s.φ) ^ 2 ≤ 1 := by nlinarith [Real.sin_sq_add_cos_sq (s.φo + s.φ)]
    nlinarith [sq_nonneg (Real.sin s.θo), sq_nonneg (Real.cos (s.φo + s.φ))]
  have hB2 : s.B ^ 2 ≤ 1 := by
    unfold B; nlinarith [Real.sin_sq_add_cos_sq s.θp]
  have hNsq : r3Norm s.vecN ^ 2 = s.N1 ^ 2 + s.N2 ^ 2 := by
    rw [r3Norm_sq]; unfold r3NormSq vecN; ring
  have h1 : s.N1 ^ 2 + s.N2 ^ 2 + s.A ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg s.B]
  have h2 : s.N1 ^ 2 + s.N2 ^ 2 + s.B ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg s.A]
  refine ⟨h1, h2, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hNsq, sq_abs]; linarith
  · rw [hNsq, sq_abs]; linarith
  · rw [hNsq, sq_abs]; linarith
  · rw [hNsq, sq_abs]; linarith
  · intro hB; rw [hid, hB]; ring
  · intro hA; rw [hid, hA]; ring

end SchemeParams

/-!
## Section 2: Busch's Necessary and Sufficient Coexistence Criterion (Eq. (14))
-/

/-- Two two-valued unbiased qubit POVMs `E_± = (1/2)(I ± a · σ)` and `F_± = (1/2)(I ± b · σ)`
are jointly measurable if there exist four PSD qubit effects `G_{00}, G_{01}, G_{10}, G_{11}`
summing to `I` whose row and column marginals equal `E_±` and `F_±`. -/
def UnbiasedQubitJM (a b : Fin 3 → ℝ) : Prop :=
  ∃ G : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ,
    (∀ i j, (G i j).PosSemidef) ∧
    (G 0 0 + G 0 1 = qubitOp 1 a) ∧
    (G 1 0 + G 1 1 = qubitOp 1 (fun k => -a k)) ∧
    (G 0 0 + G 1 0 = qubitOp 1 b) ∧
    (G 0 1 + G 1 1 = qubitOp 1 (fun k => -b k))

theorem r3Norm_triangle (u v : Fin 3 → ℝ) :
    r3Norm (fun k => u k + v k) ≤ r3Norm u + r3Norm v := by
  have hu := r3Norm_nonneg u
  have hv := r3Norm_nonneg v
  have hcs : r3Dot u v ≤ r3Norm u * r3Norm v := by
    have hsq : r3Dot u v ^ 2 ≤ (r3Norm u * r3Norm v) ^ 2 := by
      rw [mul_pow, r3Norm_sq, r3Norm_sq]
      unfold r3Dot r3NormSq
      nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
                 sq_nonneg (u 0 * v 2 - u 2 * v 0),
                 sq_nonneg (u 1 * v 2 - u 2 * v 1)]
    exact le_of_sq_le_sq hsq (mul_nonneg hu hv)
  have hsq : r3Norm (fun k => u k + v k) ^ 2 ≤ (r3Norm u + r3Norm v) ^ 2 := by
    rw [r3Norm_sq]
    have heq : r3NormSq (fun k => u k + v k) = r3NormSq u + r3NormSq v + 2 * r3Dot u v := by
      unfold r3NormSq r3Dot; ring
    rw [heq]
    nlinarith [r3Norm_sq u, r3Norm_sq v]
  nlinarith [r3Norm_nonneg (fun k => u k + v k)]

theorem r3Norm_neg (u : Fin 3 → ℝ) : r3Norm (fun k => -u k) = r3Norm u := by
  unfold r3Norm r3NormSq; congr 1; ring

theorem r3Norm_smul_nonneg (t : ℝ) (ht : 0 ≤ t) (u : Fin 3 → ℝ) :
    r3Norm (fun k => t * u k) = t * r3Norm u := by
  unfold r3Norm r3NormSq
  have : (t * u 0) ^ 2 + (t * u 1) ^ 2 + (t * u 2) ^ 2 =
      t ^ 2 * (u 0 ^ 2 + u 1 ^ 2 + u 2 ^ 2) := by ring
  rw [this, Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht]

/-- **Busch (1986) / Busch–Shilladay (2003, p. 4) Coexistence Criterion**:
Two unbiased qubit POVMs `F^(1)_± = (I ± a · σ)/2` and `F^(3)_± = (I ± b · σ)/2` are jointly
measurable if and only if
`‖a + b‖ / 2 + ‖a - b‖ / 2 ≤ 1`. -/
theorem unbiased_qubit_jointlyMeasurable_iff (a b : Fin 3 → ℝ) :
    UnbiasedQubitJM a b ↔
      r3Norm (fun k => a k + b k) / 2 + r3Norm (fun k => a k - b k) / 2 ≤ 1 := by
  constructor
  · rintro ⟨G, hpsd, hrow0, hrow1, hcol0, hcol1⟩
    have h00 := posSemidef_r3Norm_blochVec_le (G 0 0) (hpsd 0 0)
    have h01 := posSemidef_r3Norm_blochVec_le (G 0 1) (hpsd 0 1)
    have h10 := posSemidef_r3Norm_blochVec_le (G 1 0) (hpsd 1 0)
    have h11 := posSemidef_r3Norm_blochVec_le (G 1 1) (hpsd 1 1)
    have hbloch_add : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ,
        blochVec (M + N) = fun k => blochVec M k + blochVec N k := by
      intro M N; ext k
      fin_cases k <;> simp [blochVec, Matrix.add_mul, Matrix.trace_add]
    have hscal_add : ∀ M N : Matrix (Fin 2) (Fin 2) ℂ,
        blochScalar (M + N) = blochScalar M + blochScalar N := by
      intro M N; simp [blochScalar, Matrix.trace_add]
    have hr0 : ∀ k, blochVec (G 0 0) k + blochVec (G 0 1) k = a k := fun k => by
      have h := congrFun (congrArg blochVec hrow0) k
      rw [hbloch_add, qubitOp_blochVec] at h; exact h
    have hr1 : ∀ k, blochVec (G 1 0) k + blochVec (G 1 1) k = -a k := fun k => by
      have h := congrFun (congrArg blochVec hrow1) k
      rw [hbloch_add, qubitOp_blochVec] at h; exact h
    have hc0 : ∀ k, blochVec (G 0 0) k + blochVec (G 1 0) k = b k := fun k => by
      have h := congrFun (congrArg blochVec hcol0) k
      rw [hbloch_add, qubitOp_blochVec] at h; exact h
    have hc1 : ∀ k, blochVec (G 0 1) k + blochVec (G 1 1) k = -b k := fun k => by
      have h := congrFun (congrArg blochVec hcol1) k
      rw [hbloch_add, qubitOp_blochVec] at h; exact h
    have hdiff_plus : (fun k => a k + b k) =
        fun k => blochVec (G 0 0) k + (-blochVec (G 1 1) k) := by
      ext k; linarith [hr0 k, hc1 k]
    have hdiff_minus : (fun k => a k - b k) =
        fun k => blochVec (G 0 1) k + (-blochVec (G 1 0) k) := by
      ext k; linarith [hr0 k, hc0 k]
    have hb1 : r3Norm (fun k => a k + b k) ≤ blochScalar (G 0 0) + blochScalar (G 1 1) := by
      rw [hdiff_plus]
      calc r3Norm (fun k => blochVec (G 0 0) k + (-blochVec (G 1 1) k))
          ≤ r3Norm (blochVec (G 0 0)) + r3Norm (fun k => -blochVec (G 1 1) k) :=
            r3Norm_triangle _ _
        _ = r3Norm (blochVec (G 0 0)) + r3Norm (blochVec (G 1 1)) := by rw [r3Norm_neg]
        _ ≤ blochScalar (G 0 0) + blochScalar (G 1 1) := add_le_add h00 h11
    have hb2 : r3Norm (fun k => a k - b k) ≤ blochScalar (G 0 1) + blochScalar (G 1 0) := by
      rw [hdiff_minus]
      calc r3Norm (fun k => blochVec (G 0 1) k + (-blochVec (G 1 0) k))
          ≤ r3Norm (blochVec (G 0 1)) + r3Norm (fun k => -blochVec (G 1 0) k) :=
            r3Norm_triangle _ _
        _ = r3Norm (blochVec (G 0 1)) + r3Norm (blochVec (G 1 0)) := by rw [r3Norm_neg]
        _ ≤ blochScalar (G 0 1) + blochScalar (G 1 0) := add_le_add h01 h10
    have htr0 : blochScalar (G 0 0) + blochScalar (G 0 1) = 1 := by
      have h := congrArg blochScalar hrow0
      rw [hscal_add, qubitOp_blochScalar] at h; exact h
    have htr1 : blochScalar (G 1 0) + blochScalar (G 1 1) = 1 := by
      have h := congrArg blochScalar hrow1
      rw [hscal_add, qubitOp_blochScalar] at h; exact h
    linarith
  · intro hcond
    set np : ℝ := r3Norm (fun k => a k + b k)
    set nm : ℝ := r3Norm (fun k => a k - b k)
    let γ : ℝ := (np - nm) / 2
    let G : Fin 2 → Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
      | 0, 0 => qubitOp ((1 + γ) / 2) (fun k => (a k + b k) / 2)
      | 1, 1 => qubitOp ((1 + γ) / 2) (fun k => -(a k + b k) / 2)
      | 0, 1 => qubitOp ((1 - γ) / 2) (fun k => (a k - b k) / 2)
      | 1, 0 => qubitOp ((1 - γ) / 2) (fun k => -(a k - b k) / 2)
    refine ⟨G, ?_, ?_, ?_, ?_, ?_⟩
    · intro i j
      fin_cases i <;> fin_cases j <;>
        simp only [G, qubitOp_posSemidef_iff, Fin.isValue, Fin.zero_eta, Fin.mk_one]
      · have heq : (fun k => (a k + b k) / 2) = fun k => (1 / 2 : ℝ) * (a k + b k) := by
          ext k; ring
        rw [heq, r3Norm_smul_nonneg (1 / 2) (by norm_num)]
        dsimp only [γ, np, nm] at *; linarith
      · have heq : (fun k => (a k - b k) / 2) = fun k => (1 / 2 : ℝ) * (a k - b k) := by
          ext k; ring
        rw [heq, r3Norm_smul_nonneg (1 / 2) (by norm_num)]
        dsimp only [γ, np, nm] at *; linarith
      · have heq : (fun k => -(a k - b k) / 2) = fun k => -((1 / 2 : ℝ) * (a k - b k)) := by
          ext k; ring
        rw [heq, r3Norm_neg, r3Norm_smul_nonneg (1 / 2) (by norm_num)]
        dsimp only [γ, np, nm] at *; linarith
      · have heq : (fun k => -(a k + b k) / 2) = fun k => -((1 / 2 : ℝ) * (a k + b k)) := by
          ext k; ring
        rw [heq, r3Norm_neg, r3Norm_smul_nonneg (1 / 2) (by norm_num)]
        dsimp only [γ, np, nm] at *; linarith
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring

/-- **Eq. (14) (Coexistence Criterion for Complementary / Orthogonal Qubit Observables)**:
When `a ⊥ b` (`a · b = 0`), the unbiased qubit POVMs `(I ± a · σ)/2` and `(I ± b · σ)/2` are
jointly measurable if and only if `‖a‖² + ‖b‖² ≤ 1`. -/
theorem orthogonal_qubit_jointlyMeasurable_iff_eq14 (a b : Fin 3 → ℝ)
    (horth : r3Dot a b = 0) :
    UnbiasedQubitJM a b ↔ r3NormSq a + r3NormSq b ≤ 1 := by
  rw [unbiased_qubit_jointlyMeasurable_iff]
  have hp : r3NormSq (fun k => a k + b k) = r3NormSq a + r3NormSq b := by
    unfold r3NormSq r3Dot at *; linarith
  have hm : r3NormSq (fun k => a k - b k) = r3NormSq a + r3NormSq b := by
    unfold r3NormSq r3Dot at *; linarith
  have hnp : r3Norm (fun k => a k + b k) = Real.sqrt (r3NormSq a + r3NormSq b) := by
    unfold r3Norm; rw [hp]
  have hnm : r3Norm (fun k => a k - b k) = Real.sqrt (r3NormSq a + r3NormSq b) := by
    unfold r3Norm; rw [hm]
  rw [hnp, hnm]
  have hhalf : Real.sqrt (r3NormSq a + r3NormSq b) / 2 +
      Real.sqrt (r3NormSq a + r3NormSq b) / 2 = Real.sqrt (r3NormSq a + r3NormSq b) := by ring
  rw [hhalf, Real.sqrt_le_one]

/-- Connection to the shared `Concepts.POVM` finite-sum POVM interface: whenever
`‖a + b‖/2 + ‖a - b‖/2 ≤ 1`, there exists a four-outcome qubit POVM whose row and column
marginals recover `E_±` and `F_±`. -/
theorem unbiased_qubit_concepts_jointlyMeasurable (a b : Fin 3 → ℝ)
    (hcond : r3Norm (fun k => a k + b k) / 2 + r3Norm (fun k => a k - b k) / 2 ≤ 1) :
    ∃ (G : Fin 2 × Fin 2 → Matrix (Fin 2) (Fin 2) ℂ),
      (∀ ij, (G ij).PosSemidef) ∧
      (∑ ij, G ij = 1) ∧
      (∀ i, ∑ j, G (i, j) = if i = 0 then qubitOp 1 a else qubitOp 1 (fun k => -a k)) ∧
      (∀ j, ∑ i, G (i, j) = if j = 0 then qubitOp 1 b else qubitOp 1 (fun k => -b k)) := by
  obtain ⟨G, hpsd, hr0, hr1, hc0, hc1⟩ := (unbiased_qubit_jointlyMeasurable_iff a b).mpr hcond
  refine ⟨fun ij => G ij.1 ij.2, fun ij => hpsd ij.1 ij.2, ?_, ?_, ?_⟩
  · rw [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two, hr0, hr1]
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [qubitOp, pauliDot, pauliX, pauliY, pauliZ] <;> ring
  · intro i; fin_cases i <;> simp [Fin.sum_univ_two, hr0, hr1]
  · intro j; fin_cases j <;> simp [Fin.sum_univ_two, hc0, hc1]

end QatlibQuantumInformation.Papers.UnsharpJM03
