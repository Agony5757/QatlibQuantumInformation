module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.ZMod.Basic
public import QatlibQuantumInformation.Concepts.ObservableVariance.PureStateVariance

@[expose] public section

/-!
# Uncertainty Relation for the Discrete Fourier Transform (Massar–Spindel 2008)

This module formalizes the core mathematical theory of
S. Massar and P. Spindel,
*Uncertainty Relation for the Discrete Fourier Transform*,
arXiv:0710.0723v2 (2008; Phys. Rev. Lett. 100, 190401), including Appendices A, B, and C:

- **Appendix B Lemma 1 (Eq. (B8))**: for any two unitary operators `U, V` on a complex Hilbert
  space obeying the Weyl commutation relation `U V = e^{i Φ} V U` (`cos(Φ / 2) ≠ 0`),
  the Hermitian sine and cosine operators `S_U, S_V, C_U, C_V` (Eq. (B5)) satisfy
  `C_U² + S_U² = 1`, `C_V² + S_V² = 1`, and `[S_U, S_V] = -i tan(Φ / 2) (C_U C_V + C_V C_U)`.
- **Appendix B Lemma 2 (Eq. (B15))**: under rephasing so `⟨U⟩, ⟨V⟩` are real and nonnegative,
  `Re ⟨ψ | C_U C_V | ψ⟩ ≥ √(1 - ΔU²) √(1 - ΔV²) - ΔU ΔV`.
- **Theorem 1 (Eq. (19) / Eq. (B4))**: for any two unitary operators obeying `U V = e^{i Φ} V U`
  with `0 ≤ Φ < π` and `A = tan(Φ / 2)`, every normalized pure state satisfies
  `(1 + 2 A) ΔU² ΔV² + A² (ΔU² + ΔV²) ≥ A²`,
  plus the exact `Φ = π` (`U V = -V U`, Pauli / `d = 2`) limit `ΔU² + ΔV² ≥ 1` (Eq. (4)).
  Proved in full generality on any complex inner product space (covering both finite-dimensional
  DFT operators and infinite-dimensional modular variables `U = e^{i2πx/L}, V = e^{-i2πp/P}`).
- **Discrete Fourier Transform realization (Sec. II Eqs. (5)–(12), Sec. IV Eqs. (14)–(15))**:
  explicit `d × d` unitary shift and clock matrices `dftU d`, `dftV d` on `ZMod d` (`d ≥ 2`),
  exact Weyl commutation `U^n V^m = e^{2πi n m / d} V^m U^n` (Eq. (8)), translation covariance
  (Eq. (9)), exact eigenstate saturation `(ΔU², ΔV²) = (0, 1)` and `(1, 0)` (Eqs. (11)–(12)),
  and Wiener–Khinchin Fourier duality (Eqs. (14)–(15)).
- **Appendix A Lemma 1**: corrected localization bound `ΔU² ≤ sin² δ + 4 ε ≤ δ² + 4 ε` for states in
  `U_δ(ε)`, together with an explicit `d = 2` counterexample disproving the printed bound
  `ΔU² ≤ δ² + 2 ε` (where the negative tail `cos θ_j = -1` on `Iᶜ` was omitted, alongside the
  proof-line slip `1 - cos² δ = 2 sin²(δ/2)` on p. 7).
- **Harper Hamiltonian and Parity Symmetry (Sec. V Eqs. (20)–(21), Appendix C Eqs. (C1)–(C6))**:
  parity involution `P² = 1`, `P U P = U†`, `P V P = V†`, commutation `[P, H(θ)] = 0`,
  reality of `⟨U⟩, ⟨V⟩` on `P`-eigenstates, and the exact Rayleigh–Ritz spectral bound
  (documenting the sign/min-max typo in Theorem 2/3 & Appendix C Eq. (C3)).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.DFTUncert08

open scoped BigOperators Matrix InnerProductSpace
open Complex QatlibQuantumInformation.Concepts.ObservableVariance

section GeneralWeylUR

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-- Unitary operator predicate for bounded linear maps `U, Udag : H →L[ℂ] H`:
`Udag` is the formal adjoint of `U` and `Udag ∘ U = U ∘ Udag = id`. -/
structure IsUnitaryPair (U Udag : H →L[ℂ] H) : Prop where
  adj : ∀ x y : H, ⟪U x, y⟫_ℂ = ⟪x, Udag y⟫_ℂ
  left_inv : Udag.comp U = ContinuousLinearMap.id ℂ H
  right_inv : U.comp Udag = ContinuousLinearMap.id ℂ H

/-- Cosine operator `C_U = (U + U†) / 2` (Eq. (B5)). -/
def cosOp (U Udag : H →L[ℂ] H) : H →L[ℂ] H :=
  ((1 / 2 : ℂ)) • (U + Udag)

/-- Sine operator `S_U = (U - U†) / (2i)` (Eq. (B5)). -/
def sinOp (U Udag : H →L[ℂ] H) : H →L[ℂ] H :=
  ((-Complex.I / 2 : ℂ)) • (U - Udag)

/-- Unitary dispersion `ΔU² = 1 - |⟨ψ | U | ψ⟩|²` (Eq. (6), Eq. (17)). -/
def unitaryDisp (U : H →L[ℂ] H) (ψ : H) : ℝ :=
  1 - ‖⟪ψ, U ψ⟫_ℂ‖ ^ 2

private lemma isUnitaryPair_adj_symm {U Udag : H →L[ℂ] H} (hU : IsUnitaryPair U Udag)
    (x y : H) : ⟪Udag x, y⟫_ℂ = ⟪x, U y⟫_ℂ := by
  calc
    ⟪Udag x, y⟫_ℂ = (starRingEnd ℂ) ⟪y, Udag x⟫_ℂ := (inner_conj_symm _ _).symm
    _ = (starRingEnd ℂ) ⟪U y, x⟫_ℂ := by rw [hU.adj]
    _ = ⟪x, U y⟫_ℂ := inner_conj_symm _ _

/-- `C_U` is symmetric (`Hermitian`). -/
theorem cosOp_isSymmetric {U Udag : H →L[ℂ] H} (hU : IsUnitaryPair U Udag) :
    (cosOp U Udag : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  simp only [cosOp, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_add,
    LinearMap.smul_apply, LinearMap.add_apply, ContinuousLinearMap.coe_coe,
    inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
    hU.adj, isUnitaryPair_adj_symm hU]
  have hhalf : (starRingEnd ℂ) (1 / 2 : ℂ) = (1 / 2 : ℂ) := by
    simp [map_ofNat]
  rw [hhalf, add_comm]

/-- `S_U` is symmetric (`Hermitian`). -/
theorem sinOp_isSymmetric {U Udag : H →L[ℂ] H} (hU : IsUnitaryPair U Udag) :
    (sinOp U Udag : H →ₗ[ℂ] H).IsSymmetric := by
  intro x y
  simp only [sinOp, ContinuousLinearMap.toLinearMap_smul, ContinuousLinearMap.toLinearMap_sub,
    LinearMap.smul_apply, LinearMap.sub_apply, ContinuousLinearMap.coe_coe,
    inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
    hU.adj, isUnitaryPair_adj_symm hU]
  have hcoeff : (starRingEnd ℂ) (-Complex.I / 2 : ℂ) = Complex.I / 2 := by
    simp [map_div₀, map_neg, map_ofNat, Complex.conj_I]
  rw [hcoeff]
  ring

/-- `C_U² + S_U² = 1` (Eq. (B5)). -/
theorem cosOp_sq_add_sinOp_sq {U Udag : H →L[ℂ] H} (hU : IsUnitaryPair U Udag) :
    (cosOp U Udag).comp (cosOp U Udag) + (sinOp U Udag).comp (sinOp U Udag) =
      ContinuousLinearMap.id ℂ H := by
  ext x
  have h1 : Udag (U x) = x := DFunLike.congr_fun hU.left_inv x
  have h2 : U (Udag x) = x := DFunLike.congr_fun hU.right_inv x
  simp only [add_apply, ContinuousLinearMap.comp_apply, cosOp, sinOp,
    smul_apply, sub_apply, map_smul, map_add, map_sub,
    h1, h2, ContinuousLinearMap.id_apply, smul_add, smul_sub, smul_smul]
  have hI2 : (-Complex.I / 2 : ℂ) * (-Complex.I / 2 : ℂ) = -(1 / 4 : ℂ) := by
    ring_nf; rw [Complex.I_sq]; ring
  have h14 : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
  rw [hI2, h14]
  module

/-- Exact decomposition `ΔU² = ΔC_U² + ΔS_U²` (Appendix B, p. 10) and `0 ≤ ΔU² ≤ 1`. -/
theorem unitaryDisp_eq_sum_variances {U Udag : H →L[ℂ] H} (hU : IsUnitaryPair U Udag)
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    unitaryDisp U ψ = variance (cosOp U Udag) ψ + variance (sinOp U Udag) ψ ∧
      0 ≤ unitaryDisp U ψ ∧ unitaryDisp U ψ ≤ 1 := by
  have hC := cosOp_isSymmetric hU
  have hS := sinOp_isSymmetric hU
  have hU_eq : U ψ = cosOp U Udag ψ + Complex.I • sinOp U Udag ψ := by
    simp only [cosOp, sinOp, smul_apply, add_apply, sub_apply, smul_add, smul_sub, smul_smul]
    have hI : Complex.I * (-Complex.I / 2 : ℂ) = (1 / 2 : ℂ) := by
      ring_nf; rw [Complex.I_sq]; ring
    rw [hI]
    module
  have hexp : ⟪ψ, U ψ⟫_ℂ = (expectVal (cosOp U Udag) ψ : ℂ) +
      Complex.I * (expectVal (sinOp U Udag) ψ : ℂ) := by
    rw [hU_eq, inner_add_right, inner_smul_right,
      inner_self_eq_expectVal hC, inner_self_eq_expectVal hS]
  have hnorm_sq : ‖⟪ψ, U ψ⟫_ℂ‖ ^ 2 =
      expectVal (cosOp U Udag) ψ ^ 2 + expectVal (sinOp U Udag) ψ ^ 2 := by
    rw [hexp, ← Complex.normSq_eq_norm_sq]
    simp [Complex.normSq_apply]
    ring
  have hsq_sum : expectVal ((cosOp U Udag).comp (cosOp U Udag)) ψ +
      expectVal ((sinOp U Udag).comp (sinOp U Udag)) ψ = 1 := by
    have hid := DFunLike.congr_fun (cosOp_sq_add_sinOp_sq hU) ψ
    simp only [add_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply] at hid
    have h1 : ⟪ψ, (cosOp U Udag) ((cosOp U Udag) ψ)⟫_ℂ +
        ⟪ψ, (sinOp U Udag) ((sinOp U Udag) ψ)⟫_ℂ = ⟪ψ, ψ⟫_ℂ := by
      rw [← inner_add_right, hid]
    have hre := congrArg Complex.re h1
    simp only [Complex.add_re, inner_self_eq_norm_sq_to_K, hψ] at hre
    simpa [expectVal, ContinuousLinearMap.comp_apply] using hre
  have hvarC := variance_eq_expect_sq_sub_sq hC hψ
  have hvarS := variance_eq_expect_sq_sub_sq hS hψ
  have heq : unitaryDisp U ψ = variance (cosOp U Udag) ψ + variance (sinOp U Udag) ψ := by
    rw [unitaryDisp, hnorm_sq, hvarC, hvarS]
    linarith
  refine ⟨heq, ?_, ?_⟩
  · rw [heq]; linarith [variance_nonneg (cosOp U Udag) ψ, variance_nonneg (sinOp U Udag) ψ]
  · unfold unitaryDisp; nlinarith [sq_nonneg ‖⟪ψ, U ψ⟫_ℂ‖]

/-- **Appendix B Lemma 1 (Eq. (B8))**:
for unitary operators `U, V` obeying `U V = e^{i Φ} V U` with `cos(Φ / 2) ≠ 0`,
`[S_U, S_V] = -i tan(Φ / 2) (C_U C_V + C_V C_U)`. -/
theorem lemmaB1_sin_commutator {U Udag V Vdag : H →L[ℂ] H}
    (hU : IsUnitaryPair U Udag) (hV : IsUnitaryPair V Vdag)
    {Φ : ℝ} (hcos : Real.cos (Φ / 2) ≠ 0)
    (hWeyl : U.comp V = Complex.exp (Complex.I * (Φ : ℂ)) • (V.comp U)) :
    Concepts.ObservableVariance.commutator (sinOp U Udag) (sinOp V Vdag) =
      (-Complex.I * (Real.tan (Φ / 2) : ℂ)) •
        ((cosOp U Udag).comp (cosOp V Vdag) + (cosOp V Vdag).comp (cosOp U Udag)) := by
  set z : ℂ := Complex.exp (Complex.I * (Φ : ℂ))
  set zinv : ℂ := Complex.exp (-Complex.I * (Φ : ℂ))
  have hzz : z * zinv = 1 := by
    simp only [z, zinv, ← Complex.exp_add]
    have : Complex.I * (Φ : ℂ) + -Complex.I * (Φ : ℂ) = 0 := by ring
    rw [this, Complex.exp_zero]
  have hUdagV : Udag.comp V = zinv • (V.comp Udag) := by
    calc
      Udag.comp V = Udag.comp (V.comp (U.comp Udag)) := by rw [hU.right_inv, ContinuousLinearMap.comp_id]
      _ = Udag.comp ((V.comp U).comp Udag) := by rw [ContinuousLinearMap.comp_assoc]
      _ = Udag.comp ((zinv • (U.comp V)).comp Udag) := by
            congr 2; rw [hWeyl, smul_smul, mul_comm zinv z, hzz, one_smul]
      _ = zinv • ((Udag.comp U).comp (V.comp Udag)) := by
            simp [ContinuousLinearMap.comp_assoc]
      _ = zinv • (V.comp Udag) := by rw [hU.left_inv, ContinuousLinearMap.id_comp]
  have hUVdag : U.comp Vdag = zinv • (Vdag.comp U) := by
    calc
      U.comp Vdag = ((Vdag.comp V).comp U).comp Vdag := by rw [hV.left_inv, ContinuousLinearMap.id_comp]
      _ = Vdag.comp ((V.comp U).comp Vdag) := by simp [ContinuousLinearMap.comp_assoc]
      _ = Vdag.comp ((zinv • (U.comp V)).comp Vdag) := by
            congr 2; rw [hWeyl, smul_smul, mul_comm zinv z, hzz, one_smul]
      _ = zinv • (Vdag.comp (U.comp (V.comp Vdag))) := by simp [ContinuousLinearMap.comp_assoc]
      _ = zinv • (Vdag.comp U) := by rw [hV.right_inv, ContinuousLinearMap.comp_id]
  have hUdagVdag : Udag.comp Vdag = z • (Vdag.comp Udag) := by
    calc
      Udag.comp Vdag = ((Vdag.comp V).comp Udag).comp Vdag := by rw [hV.left_inv, ContinuousLinearMap.id_comp]
      _ = Vdag.comp ((V.comp Udag).comp Vdag) := by simp [ContinuousLinearMap.comp_assoc]
      _ = Vdag.comp ((z • (Udag.comp V)).comp Vdag) := by
            congr 2; rw [hUdagV, smul_smul, hzz, one_smul]
      _ = z • (Vdag.comp (Udag.comp (V.comp Vdag))) := by simp [ContinuousLinearMap.comp_assoc]
      _ = z • (Vdag.comp Udag) := by rw [hV.right_inv, ContinuousLinearMap.comp_id]
  have htrig1 : (1 - z) = (-Complex.I * (Real.tan (Φ / 2) : ℂ)) * (1 + z) := by
    set s : ℂ := (Real.sin (Φ / 2) : ℂ)
    set c : ℂ := (Real.cos (Φ / 2) : ℂ)
    have htan : (Real.tan (Φ / 2) : ℂ) = s / c := by
      rw [Real.tan_eq_sin_div_cos, Complex.ofReal_div]
    have hz : z = (Real.cos Φ : ℂ) + Complex.I * (Real.sin Φ : ℂ) := by
      simp only [z, mul_comm Complex.I (Φ : ℂ), Complex.exp_mul_I, Complex.ofReal_cos,
        Complex.ofReal_sin]
      ring
    have hcos_dbl : (Real.cos Φ : ℂ) = c ^ 2 - s ^ 2 := by
      have h1 : Real.cos Φ = Real.cos (Φ / 2) ^ 2 - Real.sin (Φ / 2) ^ 2 := by
        have := Real.cos_two_mul' (Φ / 2)
        have harg : 2 * (Φ / 2) = Φ := by ring
        rw [harg] at this
        have hsq := Real.sin_sq_add_cos_sq (Φ / 2)
        linarith
      rw [h1, Complex.ofReal_sub, Complex.ofReal_pow, Complex.ofReal_pow]
    have hsin_dbl : (Real.sin Φ : ℂ) = 2 * s * c := by
      have h1 : Real.sin Φ = 2 * Real.sin (Φ / 2) * Real.cos (Φ / 2) := by
        have := Real.sin_two_mul (Φ / 2)
        have harg : 2 * (Φ / 2) = Φ := by ring
        rw [harg] at this
        exact this
      rw [h1, Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_ofNat]
    have hsqC : s ^ 2 + c ^ 2 = 1 := by
      have h1 := Real.sin_sq_add_cos_sq (Φ / 2)
      have h2 := congrArg (fun r : ℝ => (r : ℂ)) h1
      simpa only [Complex.ofReal_add, Complex.ofReal_pow, Complex.ofReal_one] using h2
    have hc_ne : c ≠ 0 := Complex.ofReal_ne_zero.mpr hcos
    rw [htan, hz, hcos_dbl, hsin_dbl]
    field_simp [hc_ne]
    have hI2 := Complex.I_sq
    linear_combination (-c - Complex.I * s) * hsqC + (2 * c * s ^ 2) * hI2
  have htrig2 : (zinv - 1) = (-Complex.I * (Real.tan (Φ / 2) : ℂ)) * (1 + zinv) := by
    have h := congrArg (fun w => zinv * w) htrig1
    have h1 : zinv * (1 - z) = zinv - 1 := by linear_combination -hzz
    have h2 : zinv * ((-Complex.I * (Real.tan (Φ / 2) : ℂ)) * (1 + z)) =
        (-Complex.I * (Real.tan (Φ / 2) : ℂ)) * (1 + zinv) := by
      linear_combination (-Complex.I * (Real.tan (Φ / 2) : ℂ)) * hzz
    rw [h1, h2] at h
    exact h
  ext x
  have eUV : U (V x) = z • V (U x) := by
    simpa [ContinuousLinearMap.comp_apply, smul_apply] using DFunLike.congr_fun hWeyl x
  have eUdagV : Udag (V x) = zinv • V (Udag x) := by
    simpa [ContinuousLinearMap.comp_apply, smul_apply] using DFunLike.congr_fun hUdagV x
  have eUVdag : U (Vdag x) = zinv • Vdag (U x) := by
    simpa [ContinuousLinearMap.comp_apply, smul_apply] using DFunLike.congr_fun hUVdag x
  have eUdagVdag : Udag (Vdag x) = z • Vdag (Udag x) := by
    simpa [ContinuousLinearMap.comp_apply, smul_apply] using DFunLike.congr_fun hUdagVdag x
  simp only [Concepts.ObservableVariance.commutator, cosOp, sinOp, sub_apply, add_apply,
    ContinuousLinearMap.comp_apply, smul_apply, map_smul, map_add, map_sub,
    eUV, eUdagV, eUVdag, eUdagVdag, smul_add, smul_sub, smul_smul]
  have hI2 : ∀ w : ℂ, -Complex.I / 2 * (-Complex.I / 2 * w) = -(1 / 4 : ℂ) * w := by
    intro w; have := Complex.I_sq; linear_combination (w / 4) * this
  have h14 : ∀ w : ℂ, (1 / 2 : ℂ) * ((1 / 2 : ℂ) * w) = (1 / 4 : ℂ) * w := by
    intro w; ring
  have hI2' : (-Complex.I / 2 : ℂ) * (-Complex.I / 2 : ℂ) = -(1 / 4 : ℂ) := by
    have := Complex.I_sq; linear_combination (1 / 4 : ℂ) * this
  have h14' : (1 / 2 : ℂ) * (1 / 2 : ℂ) = (1 / 4 : ℂ) := by norm_num
  rw [hI2, hI2, h14, h14, hI2', h14']
  set t : ℂ := -Complex.I * (Real.tan (Φ / 2) : ℂ)
  have hc1 : (1 - z) / 4 = t * (1 + z) / 4 := by rw [htrig1]
  have hc2 : (zinv - 1) / 4 = t * (1 + zinv) / 4 := by rw [htrig2]
  calc
    (-(1 / 4 : ℂ) * z) • V (U x) - (-(1 / 4 : ℂ) * zinv) • V (Udag x) -
        ((-(1 / 4 : ℂ) * zinv) • Vdag (U x) - (-(1 / 4 : ℂ) * z) • Vdag (Udag x)) -
        (-(1 / 4 : ℂ) • V (U x) - -(1 / 4 : ℂ) • Vdag (U x) -
          (-(1 / 4 : ℂ) • V (Udag x) - -(1 / 4 : ℂ) • Vdag (Udag x)))
      = ((1 - z) / 4) • V (U x) + ((zinv - 1) / 4) • V (Udag x) +
        ((zinv - 1) / 4) • Vdag (U x) + ((1 - z) / 4) • Vdag (Udag x) := by module
    _ = (t * (1 + z) / 4) • V (U x) + (t * (1 + zinv) / 4) • V (Udag x) +
        (t * (1 + zinv) / 4) • Vdag (U x) + (t * (1 + z) / 4) • Vdag (Udag x) := by rw [hc1, hc2]
    _ = (t * ((1 / 4 : ℂ) * z)) • V (U x) + (t * ((1 / 4 : ℂ) * zinv)) • V (Udag x) +
        ((t * ((1 / 4 : ℂ) * zinv)) • Vdag (U x) + (t * ((1 / 4 : ℂ) * z)) • Vdag (Udag x)) +
        ((t * (1 / 4 : ℂ)) • V (U x) + (t * (1 / 4 : ℂ)) • Vdag (U x) +
          ((t * (1 / 4 : ℂ)) • V (Udag x) + (t * (1 / 4 : ℂ)) • Vdag (Udag x))) := by module

/-- **Appendix B Lemma 2 (Eq. (B15))**:
under phase alignment so `⟪ψ, U ψ⟫_ℂ` and `⟪ψ, V ψ⟫_ℂ` are real and nonnegative
(equivalently `⟨S_U⟩ = ⟨S_V⟩ = 0` and `⟨C_U⟩ = √(1 - ΔU²)`, `⟨C_V⟩ = √(1 - ΔV²)`),
we have `Re ⟪C_U ψ, C_V ψ⟫_ℂ ≥ √(1 - ΔU²) √(1 - ΔV²) - ΔU ΔV`. -/
theorem lemmaB2_cos_product_lower_bound {U Udag V Vdag : H →L[ℂ] H}
    (hU : IsUnitaryPair U Udag) (hV : IsUnitaryPair V Vdag)
    {ψ : H} (hψ : ‖ψ‖ = 1)
    (hU_re : 0 ≤ (⟪ψ, U ψ⟫_ℂ).re ∧ (⟪ψ, U ψ⟫_ℂ).im = 0)
    (hV_re : 0 ≤ (⟪ψ, V ψ⟫_ℂ).re ∧ (⟪ψ, V ψ⟫_ℂ).im = 0) :
    Real.sqrt (1 - unitaryDisp U ψ) * Real.sqrt (1 - unitaryDisp V ψ) -
      Real.sqrt (unitaryDisp U ψ) * Real.sqrt (unitaryDisp V ψ) ≤
      (⟪cosOp U Udag ψ, cosOp V Vdag ψ⟫_ℂ).re := by
  have hC_U := cosOp_isSymmetric hU
  have hC_V := cosOp_isSymmetric hV
  have hdispU := unitaryDisp_eq_sum_variances hU hψ
  have hdispV := unitaryDisp_eq_sum_variances hV hψ
  have hCU_val : expectVal (cosOp U Udag) ψ = ‖⟪ψ, U ψ⟫_ℂ‖ := by
    have h1 : ⟪ψ, Udag ψ⟫_ℂ = (starRingEnd ℂ) ⟪ψ, U ψ⟫_ℂ := by
      rw [← hU.adj, inner_conj_symm]
    have h2 : ⟪ψ, cosOp U Udag ψ⟫_ℂ = ((⟪ψ, U ψ⟫_ℂ).re : ℂ) := by
      simp only [cosOp, smul_apply, add_apply, inner_smul_right, inner_add_right, h1]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re,
          Complex.add_im, Complex.conj_im, Complex.div_ofNat_re, Complex.one_re,
          Complex.div_ofNat_im, Complex.one_im]
        ring
      · simp only [Complex.mul_im, Complex.add_re, Complex.conj_re, Complex.ofReal_im,
          Complex.add_im, Complex.conj_im, Complex.div_ofNat_re, Complex.one_re,
          Complex.div_ofNat_im, Complex.one_im]
        ring
    have h3 : expectVal (cosOp U Udag) ψ = (⟪ψ, U ψ⟫_ℂ).re := by
      simp only [expectVal, h2, Complex.ofReal_re]
    have h4 : ‖⟪ψ, U ψ⟫_ℂ‖ = (⟪ψ, U ψ⟫_ℂ).re := by
      have hsq : ‖⟪ψ, U ψ⟫_ℂ‖ ^ 2 = (⟪ψ, U ψ⟫_ℂ).re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hU_re.2]; ring
      nlinarith [norm_nonneg ⟪ψ, U ψ⟫_ℂ, hU_re.1]
    rw [h3, h4]
  have hCV_val : expectVal (cosOp V Vdag) ψ = ‖⟪ψ, V ψ⟫_ℂ‖ := by
    have h1 : ⟪ψ, Vdag ψ⟫_ℂ = (starRingEnd ℂ) ⟪ψ, V ψ⟫_ℂ := by
      rw [← hV.adj, inner_conj_symm]
    have h2 : ⟪ψ, cosOp V Vdag ψ⟫_ℂ = ((⟪ψ, V ψ⟫_ℂ).re : ℂ) := by
      simp only [cosOp, smul_apply, add_apply, inner_smul_right, inner_add_right, h1]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.add_re, Complex.conj_re, Complex.ofReal_re,
          Complex.add_im, Complex.conj_im, Complex.div_ofNat_re, Complex.one_re,
          Complex.div_ofNat_im, Complex.one_im]
        ring
      · simp only [Complex.mul_im, Complex.add_re, Complex.conj_re, Complex.ofReal_im,
          Complex.add_im, Complex.conj_im, Complex.div_ofNat_re, Complex.one_re,
          Complex.div_ofNat_im, Complex.one_im]
        ring
    have h3 : expectVal (cosOp V Vdag) ψ = (⟪ψ, V ψ⟫_ℂ).re := by
      simp only [expectVal, h2, Complex.ofReal_re]
    have h4 : ‖⟪ψ, V ψ⟫_ℂ‖ = (⟪ψ, V ψ⟫_ℂ).re := by
      have hsq : ‖⟪ψ, V ψ⟫_ℂ‖ ^ 2 = (⟪ψ, V ψ⟫_ℂ).re ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply, hV_re.2]; ring
      nlinarith [norm_nonneg ⟪ψ, V ψ⟫_ℂ, hV_re.1]
    rw [h3, h4]
  let cU := centeredOp (cosOp U Udag) ψ ψ
  let cV := centeredOp (cosOp V Vdag) ψ ψ
  have hnorm_cU : ‖cU‖ ≤ Real.sqrt (unitaryDisp U ψ) := by
    have hvar : ‖cU‖ ^ 2 = variance (cosOp U Udag) ψ := rfl
    have hle : variance (cosOp U Udag) ψ ≤ unitaryDisp U ψ := by
      linarith [hdispU.1, variance_nonneg (sinOp U Udag) ψ]
    calc
      ‖cU‖ = Real.sqrt (‖cU‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (unitaryDisp U ψ) := Real.sqrt_le_sqrt (by linarith)
  have hnorm_cV : ‖cV‖ ≤ Real.sqrt (unitaryDisp V ψ) := by
    have hvar : ‖cV‖ ^ 2 = variance (cosOp V Vdag) ψ := rfl
    have hle : variance (cosOp V Vdag) ψ ≤ unitaryDisp V ψ := by
      linarith [hdispV.1, variance_nonneg (sinOp V Vdag) ψ]
    calc
      ‖cV‖ = Real.sqrt (‖cV‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
      _ ≤ Real.sqrt (unitaryDisp V ψ) := Real.sqrt_le_sqrt (by linarith)
  have hdecomp : ⟪cosOp U Udag ψ, cosOp V Vdag ψ⟫_ℂ =
      ((expectVal (cosOp U Udag) ψ * expectVal (cosOp V Vdag) ψ : ℝ) : ℂ) + ⟪cU, cV⟫_ℂ := by
    have hUψ : cosOp U Udag ψ = (expectVal (cosOp U Udag) ψ : ℂ) • ψ + cU := by
      simp [cU, centeredOp]
    have hVψ : cosOp V Vdag ψ = (expectVal (cosOp V Vdag) ψ : ℂ) • ψ + cV := by
      simp [cV, centeredOp]
    have horthU : ⟪ψ, cU⟫_ℂ = 0 := inner_state_centeredOp_eq_zero hC_U hψ
    have horthV : ⟪ψ, cV⟫_ℂ = 0 := inner_state_centeredOp_eq_zero hC_V hψ
    have horthU' : ⟪cU, ψ⟫_ℂ = 0 := by rw [← inner_conj_symm, horthU, map_zero]
    rw [hUψ, hVψ, inner_add_left, inner_add_right, inner_add_right,
      inner_smul_left, inner_smul_right, inner_smul_left, inner_smul_right,
      horthV, horthU', inner_self_eq_norm_sq_to_K, hψ]
    simp [mul_comm]
  have hre_decomp : (⟪cosOp U Udag ψ, cosOp V Vdag ψ⟫_ℂ).re =
      expectVal (cosOp U Udag) ψ * expectVal (cosOp V Vdag) ψ + (⟪cU, cV⟫_ℂ).re := by
    rw [hdecomp, Complex.add_re, Complex.ofReal_re]
  have hcs : -(Real.sqrt (unitaryDisp U ψ) * Real.sqrt (unitaryDisp V ψ)) ≤ (⟪cU, cV⟫_ℂ).re := by
    have h1 : |(⟪cU, cV⟫_ℂ).re| ≤ ‖cU‖ * ‖cV‖ :=
      (Complex.abs_re_le_norm _).trans (norm_inner_le_norm cU cV)
    have h2 : ‖cU‖ * ‖cV‖ ≤ Real.sqrt (unitaryDisp U ψ) * Real.sqrt (unitaryDisp V ψ) :=
      mul_le_mul hnorm_cU hnorm_cV (norm_nonneg _) (Real.sqrt_nonneg _)
    linarith [(abs_le.mp (h1.trans h2)).1]
  have hs1U : Real.sqrt (1 - unitaryDisp U ψ) = expectVal (cosOp U Udag) ψ := by
    rw [hCU_val, unitaryDisp, sub_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
  have hs1V : Real.sqrt (1 - unitaryDisp V ψ) = expectVal (cosOp V Vdag) ψ := by
    rw [hCV_val, unitaryDisp, sub_sub_cancel, Real.sqrt_sq (norm_nonneg _)]
  rw [hs1U, hs1V, hre_decomp]
  linarith

/-- **Massar–Spindel Theorem 1 (Eq. (19) / Eq. (B4))**:
for any two unitary operators `U, V` on any complex Hilbert space obeying
`U V = e^{i Φ} V U` with `0 ≤ Φ < π` and `A = tan(Φ / 2)`, every normalized state `ψ`
satisfies
`(1 + 2 A) ΔU² ΔV² + A² (ΔU² + ΔV²) ≥ A²`. -/
theorem theorem1_weyl_unitary_ur {U Udag V Vdag : H →L[ℂ] H}
    (hU : IsUnitaryPair U Udag) (hV : IsUnitaryPair V Vdag)
    {Φ : ℝ} (hΦ0 : 0 ≤ Φ) (hΦpi : Φ < Real.pi)
    (hWeyl : U.comp V = Complex.exp (Complex.I * (Φ : ℂ)) • (V.comp U))
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    let A := Real.tan (Φ / 2)
    A ^ 2 ≤ (1 + 2 * A) * unitaryDisp U ψ * unitaryDisp V ψ +
      A ^ 2 * (unitaryDisp U ψ + unitaryDisp V ψ) := by
  intro A
  have hcos_pos : 0 < Real.cos (Φ / 2) :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsin_nn : 0 ≤ Real.sin (Φ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hA_nn : 0 ≤ A := by
    simp only [A, Real.tan_eq_sin_div_cos]
    exact div_nonneg hsin_nn hcos_pos.le
  let u := ⟪ψ, U ψ⟫_ℂ
  let v := ⟪ψ, V ψ⟫_ℂ
  let α : ℂ := if u = 0 then 1 else star u / (‖u‖ : ℂ)
  let β : ℂ := if v = 0 then 1 else star v / (‖v‖ : ℂ)
  have hα_mul : star α * α = 1 := by
    by_cases hu : u = 0
    · simp [α, hu]
    · have hne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
      simp only [α, hu, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_conj,
        Complex.conj_ofReal]
      field_simp [hne]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
  have hβ_mul : star β * β = 1 := by
    by_cases hv : v = 0
    · simp [β, hv]
    · have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      simp only [β, hv, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_conj,
        Complex.conj_ofReal]
      field_simp [hne]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
      norm_cast
  have hα_norm : ‖α‖ = 1 := by
    have hsq : ‖α‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hα_mul
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg α]
  have hβ_norm : ‖β‖ = 1 := by
    have hsq : ‖β‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hβ_mul
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg β]
  let U' : H →L[ℂ] H := α • U
  let U'dag : H →L[ℂ] H := star α • Udag
  let V' : H →L[ℂ] H := β • V
  let V'dag : H →L[ℂ] H := star β • Vdag
  have hU' : IsUnitaryPair U' U'dag := by
    refine ⟨fun x y => ?_, ?_, ?_⟩
    · simp only [U', U'dag, smul_apply, inner_smul_left, inner_smul_right, hU.adj]
      rfl
    · ext x
      simp only [U', U'dag, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        smul_smul, ContinuousLinearMap.id_apply]
      rw [mul_comm α (star α), hα_mul, one_smul]
      exact DFunLike.congr_fun hU.left_inv x
    · ext x
      simp only [U', U'dag, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        smul_smul, hα_mul, one_smul, ContinuousLinearMap.id_apply]
      exact DFunLike.congr_fun hU.right_inv x
  have hV' : IsUnitaryPair V' V'dag := by
    refine ⟨fun x y => ?_, ?_, ?_⟩
    · simp only [V', V'dag, smul_apply, inner_smul_left, inner_smul_right, hV.adj]
      rfl
    · ext x
      simp only [V', V'dag, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        smul_smul, ContinuousLinearMap.id_apply]
      rw [mul_comm β (star β), hβ_mul, one_smul]
      exact DFunLike.congr_fun hV.left_inv x
    · ext x
      simp only [V', V'dag, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        smul_smul, hβ_mul, one_smul, ContinuousLinearMap.id_apply]
      exact DFunLike.congr_fun hV.right_inv x
  have hWeyl' : U'.comp V' = Complex.exp (Complex.I * (Φ : ℂ)) • (V'.comp U') := by
    ext x
    have h0 := DFunLike.congr_fun hWeyl x
    simp only [U', V', ContinuousLinearMap.comp_apply, smul_apply, map_smul, smul_smul] at h0 ⊢
    rw [h0, smul_smul]
    congr 1; ring
  have hdispU_eq : unitaryDisp U' ψ = unitaryDisp U ψ := by
    simp only [unitaryDisp, U', smul_apply, inner_smul_right, norm_mul, hα_norm, one_mul]
  have hdispV_eq : unitaryDisp V' ψ = unitaryDisp V ψ := by
    simp only [unitaryDisp, V', smul_apply, inner_smul_right, norm_mul, hβ_norm, one_mul]
  have hU'_re : 0 ≤ (⟪ψ, U' ψ⟫_ℂ).re ∧ (⟪ψ, U' ψ⟫_ℂ).im = 0 := by
    have heq : ⟪ψ, U' ψ⟫_ℂ = (‖u‖ : ℂ) := by
      simp only [U', smul_apply, inner_smul_right]
      change α * u = (‖u‖ : ℂ)
      by_cases hu : u = 0
      · simp [α, hu]
      · have hne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
        simp only [α, hu, ↓reduceIte]
        field_simp [hne]
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
    rw [heq]; exact ⟨norm_nonneg u, by simp⟩
  have hV'_re : 0 ≤ (⟪ψ, V' ψ⟫_ℂ).re ∧ (⟪ψ, V' ψ⟫_ℂ).im = 0 := by
    have heq : ⟪ψ, V' ψ⟫_ℂ = (‖v‖ : ℂ) := by
      simp only [V', smul_apply, inner_smul_right]
      change β * v = (‖v‖ : ℂ)
      by_cases hv : v = 0
      · simp [β, hv]
      · have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
        simp only [β, hv, ↓reduceIte]
        field_simp [hne]
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        norm_cast
    rw [heq]; exact ⟨norm_nonneg v, by simp⟩
  have hSU := sinOp_isSymmetric hU'
  have hSV := sinOp_isSymmetric hV'
  have hCU := cosOp_isSymmetric hU'
  have hCV := cosOp_isSymmetric hV'
  have hrob := heisenberg_robertson hSU hSV ψ
  have hcomm := lemmaB1_sin_commutator hU' hV' hcos_pos.ne' hWeyl'
  have hlem2 := lemmaB2_cos_product_lower_bound hU' hV' hψ hU'_re hV'_re
  have hdispU' := unitaryDisp_eq_sum_variances hU' hψ
  have hdispV' := unitaryDisp_eq_sum_variances hV' hψ
  have hnorm_comm :
      ‖⟪ψ, Concepts.ObservableVariance.commutator (sinOp U' U'dag) (sinOp V' V'dag) ψ⟫_ℂ‖ =
        2 * A * |(⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ).re| := by
    rw [hcomm, smul_apply, inner_smul_right, add_apply,
      inner_add_right, ContinuousLinearMap.comp_apply, ContinuousLinearMap.comp_apply]
    have h1 : ⟪ψ, cosOp U' U'dag (cosOp V' V'dag ψ)⟫_ℂ =
        ⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ := (hCU ψ _).symm
    have h2 : ⟪ψ, cosOp V' V'dag (cosOp U' U'dag ψ)⟫_ℂ =
        (starRingEnd ℂ) ⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ :=
      (inner_conj_symm _ _).symm.trans (congrArg (starRingEnd ℂ) (hCV (cosOp U' U'dag ψ) ψ))
    rw [h1, h2]
    have hsum : ⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ +
        (starRingEnd ℂ) ⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ =
        ((2 * (⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ).re : ℝ) : ℂ) := by
      apply Complex.ext
      · simp only [Complex.add_re, Complex.conj_re, Complex.ofReal_re]; ring
      · simp only [Complex.add_im, Complex.conj_im, Complex.ofReal_im]; ring
    rw [hsum, norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg hA_nn, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  have hsd_le : stdDev (sinOp U' U'dag) ψ * stdDev (sinOp V' V'dag) ψ ≤
      Real.sqrt (unitaryDisp U' ψ) * Real.sqrt (unitaryDisp V' ψ) := by
    have h1 : stdDev (sinOp U' U'dag) ψ ≤ Real.sqrt (unitaryDisp U' ψ) := by
      calc
        stdDev (sinOp U' U'dag) ψ = Real.sqrt (variance (sinOp U' U'dag) ψ) := by
          rw [variance, stdDev, Real.sqrt_sq (norm_nonneg _)]
        _ ≤ Real.sqrt (unitaryDisp U' ψ) :=
          Real.sqrt_le_sqrt (by linarith [hdispU'.1, variance_nonneg (cosOp U' U'dag) ψ])
    have h2 : stdDev (sinOp V' V'dag) ψ ≤ Real.sqrt (unitaryDisp V' ψ) := by
      calc
        stdDev (sinOp V' V'dag) ψ = Real.sqrt (variance (sinOp V' V'dag) ψ) := by
          rw [variance, stdDev, Real.sqrt_sq (norm_nonneg _)]
        _ ≤ Real.sqrt (unitaryDisp V' ψ) :=
          Real.sqrt_le_sqrt (by linarith [hdispV'.1, variance_nonneg (cosOp V' V'dag) ψ])
    exact mul_le_mul h1 h2 (stdDev_nonneg _ _) (Real.sqrt_nonneg _)
  have hB17 : A * (Real.sqrt (1 - unitaryDisp U' ψ) * Real.sqrt (1 - unitaryDisp V' ψ) -
      Real.sqrt (unitaryDisp U' ψ) * Real.sqrt (unitaryDisp V' ψ)) ≤
      Real.sqrt (unitaryDisp U' ψ) * Real.sqrt (unitaryDisp V' ψ) := by
    have h1 : A * |(⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ).re| ≤
        Real.sqrt (unitaryDisp U' ψ) * Real.sqrt (unitaryDisp V' ψ) := by
      rw [hnorm_comm] at hrob
      linarith
    have h2 : A * (Real.sqrt (1 - unitaryDisp U' ψ) * Real.sqrt (1 - unitaryDisp V' ψ) -
        Real.sqrt (unitaryDisp U' ψ) * Real.sqrt (unitaryDisp V' ψ)) ≤
        A * |(⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ).re| :=
      mul_le_mul_of_nonneg_left (hlem2.trans (le_abs_self _)) hA_nn
    exact h2.trans h1
  have hrearr : A * (Real.sqrt (1 - unitaryDisp U' ψ) * Real.sqrt (1 - unitaryDisp V' ψ)) ≤
      (1 + A) * (Real.sqrt (unitaryDisp U' ψ) * Real.sqrt (unitaryDisp V' ψ)) := by
    linarith
  have hsq := pow_le_pow_left₀ (by positivity) hrearr 2
  rw [mul_pow, mul_pow, mul_pow, mul_pow,
    Real.sq_sqrt (by linarith [hdispU'.2.2]), Real.sq_sqrt (by linarith [hdispV'.2.2]),
    Real.sq_sqrt hdispU'.2.1, Real.sq_sqrt hdispV'.2.1, hdispU_eq, hdispV_eq] at hsq
  nlinarith

/-- **Pauli / `d = 2` limiting case `Φ = π` (`U V = -V U`, Eq. (4))**:
for any two anticommuting unitary operators `U V = -V U`, every normalized state `ψ`
satisfies `ΔU² + ΔV² ≥ 1`. -/
theorem pauli_anticommuting_limit_eq4 {U Udag V Vdag : H →L[ℂ] H}
    (hU : IsUnitaryPair U Udag) (hV : IsUnitaryPair V Vdag)
    (hanti : U.comp V = -(V.comp U))
    {ψ : H} (hψ : ‖ψ‖ = 1) :
    1 ≤ unitaryDisp U ψ + unitaryDisp V ψ := by
  let u := ⟪ψ, U ψ⟫_ℂ
  let v := ⟪ψ, V ψ⟫_ℂ
  let α : ℂ := if u = 0 then 1 else star u / (‖u‖ : ℂ)
  let β : ℂ := if v = 0 then 1 else star v / (‖v‖ : ℂ)
  have hα_mul : star α * α = 1 := by
    by_cases hu : u = 0
    · simp [α, hu]
    · have hne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
      simp only [α, hu, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_conj,
        Complex.conj_ofReal]
      field_simp [hne]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hβ_mul : star β * β = 1 := by
    by_cases hv : v = 0
    · simp [β, hv]
    · have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
      simp only [β, hv, ↓reduceIte, star_div₀, Complex.star_def, Complex.conj_conj,
        Complex.conj_ofReal]
      field_simp [hne]
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
  have hα_norm : ‖α‖ = 1 := by
    have hsq : ‖α‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hα_mul
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg α]
  have hβ_norm : ‖β‖ = 1 := by
    have hsq : ‖β‖ ^ 2 = 1 := by
      have hre := congrArg Complex.re hβ_mul
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_re, Complex.one_re] at hre
      exact hre
    nlinarith [norm_nonneg β]
  let U' : H →L[ℂ] H := α • U
  let U'dag : H →L[ℂ] H := star α • Udag
  let V' : H →L[ℂ] H := β • V
  let V'dag : H →L[ℂ] H := star β • Vdag
  have hU' : IsUnitaryPair U' U'dag := by
    refine ⟨fun x y => ?_, ?_, ?_⟩
    · simp only [U', U'dag, smul_apply, inner_smul_left, inner_smul_right, hU.adj]; rfl
    · ext x
      simp only [U', U'dag, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        smul_smul, ContinuousLinearMap.id_apply]
      rw [mul_comm α (star α), hα_mul, one_smul]
      exact DFunLike.congr_fun hU.left_inv x
    · ext x
      simp only [U', U'dag, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        smul_smul, hα_mul, one_smul, ContinuousLinearMap.id_apply]
      exact DFunLike.congr_fun hU.right_inv x
  have hV' : IsUnitaryPair V' V'dag := by
    refine ⟨fun x y => ?_, ?_, ?_⟩
    · simp only [V', V'dag, smul_apply, inner_smul_left, inner_smul_right, hV.adj]; rfl
    · ext x
      simp only [V', V'dag, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        smul_smul, ContinuousLinearMap.id_apply]
      rw [mul_comm β (star β), hβ_mul, one_smul]
      exact DFunLike.congr_fun hV.left_inv x
    · ext x
      simp only [V', V'dag, ContinuousLinearMap.comp_apply, smul_apply, map_smul,
        smul_smul, hβ_mul, one_smul, ContinuousLinearMap.id_apply]
      exact DFunLike.congr_fun hV.right_inv x
  have hanti' : U'.comp V' = -(V'.comp U') := by
    ext x
    have h0 := DFunLike.congr_fun hanti x
    simp only [U', V', ContinuousLinearMap.comp_apply, smul_apply, neg_apply,
      map_smul, smul_smul] at h0 ⊢
    rw [h0, smul_neg, mul_comm α β]
  have hU'dagV' : U'dag.comp V' = -(V'.comp U'dag) := by
    calc
      U'dag.comp V' = U'dag.comp ((V'.comp U').comp U'dag) := by
        rw [ContinuousLinearMap.comp_assoc, hU'.right_inv, ContinuousLinearMap.comp_id]
      _ = U'dag.comp ((-(U'.comp V')).comp U'dag) := by rw [hanti', neg_neg]
      _ = -((U'dag.comp U').comp (V'.comp U'dag)) := by simp [ContinuousLinearMap.comp_assoc]
      _ = -(V'.comp U'dag) := by rw [hU'.left_inv, ContinuousLinearMap.id_comp]
  have hU'V'dag : U'.comp V'dag = -(V'dag.comp U') := by
    calc
      U'.comp V'dag = ((V'dag.comp V').comp U').comp V'dag := by
        rw [hV'.left_inv, ContinuousLinearMap.id_comp]
      _ = V'dag.comp ((V'.comp U').comp V'dag) := by simp [ContinuousLinearMap.comp_assoc]
      _ = V'dag.comp ((-(U'.comp V')).comp V'dag) := by rw [hanti', neg_neg]
      _ = -(V'dag.comp (U'.comp (V'.comp V'dag))) := by simp [ContinuousLinearMap.comp_assoc]
      _ = -(V'dag.comp U') := by rw [hV'.right_inv, ContinuousLinearMap.comp_id]
  have hU'dagV'dag : U'dag.comp V'dag = -(V'dag.comp U'dag) := by
    calc
      U'dag.comp V'dag = ((V'dag.comp V').comp U'dag).comp V'dag := by
        rw [hV'.left_inv, ContinuousLinearMap.id_comp]
      _ = V'dag.comp ((V'.comp U'dag).comp V'dag) := by simp [ContinuousLinearMap.comp_assoc]
      _ = V'dag.comp ((-(U'dag.comp V')).comp V'dag) := by rw [hU'dagV', neg_neg]
      _ = -(V'dag.comp (U'dag.comp (V'.comp V'dag))) := by simp [ContinuousLinearMap.comp_assoc]
      _ = -(V'dag.comp U'dag) := by rw [hV'.right_inv, ContinuousLinearMap.comp_id]
  have hCanti : (cosOp U' U'dag).comp (cosOp V' V'dag) +
      (cosOp V' V'dag).comp (cosOp U' U'dag) = 0 := by
    ext x
    have e1 := DFunLike.congr_fun hanti' x
    have e2 := DFunLike.congr_fun hU'dagV' x
    have e3 := DFunLike.congr_fun hU'V'dag x
    have e4 := DFunLike.congr_fun hU'dagV'dag x
    simp only [ContinuousLinearMap.comp_apply, neg_apply] at e1 e2 e3 e4
    simp only [cosOp, add_apply, ContinuousLinearMap.comp_apply, smul_apply, zero_apply,
      map_smul, map_add, e1, e2, e3, e4]
    module
  have hre0 : (⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ).re = 0 := by
    have h0 := DFunLike.congr_fun hCanti ψ
    have hin : ⟪ψ, (cosOp U' U'dag) ((cosOp V' V'dag) ψ) +
        (cosOp V' V'dag) ((cosOp U' U'dag) ψ)⟫_ℂ = 0 := by
      simpa [add_apply, ContinuousLinearMap.comp_apply] using
        congrArg (fun y => ⟪ψ, y⟫_ℂ) h0
    have h1 : ⟪ψ, (cosOp U' U'dag) ((cosOp V' V'dag) ψ)⟫_ℂ =
        ⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ := (cosOp_isSymmetric hU' ψ _).symm
    have h2 : ⟪ψ, (cosOp V' V'dag) ((cosOp U' U'dag) ψ)⟫_ℂ =
        (starRingEnd ℂ) ⟪cosOp U' U'dag ψ, cosOp V' V'dag ψ⟫_ℂ :=
      (inner_conj_symm _ _).symm.trans
        (congrArg (starRingEnd ℂ) (cosOp_isSymmetric hV' (cosOp U' U'dag ψ) ψ))
    rw [inner_add_right, h1, h2] at hin
    have hre := congrArg Complex.re hin
    simp only [Complex.add_re, Complex.conj_re, Complex.zero_re] at hre
    linarith
  have hU'_re : 0 ≤ (⟪ψ, U' ψ⟫_ℂ).re ∧ (⟪ψ, U' ψ⟫_ℂ).im = 0 := by
    have heq : ⟪ψ, U' ψ⟫_ℂ = (‖u‖ : ℂ) := by
      simp only [U', smul_apply, inner_smul_right]
      change α * u = (‖u‖ : ℂ)
      by_cases hu : u = 0
      · simp [α, hu]
      · have hne : (‖u‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hu)
        simp only [α, hu, ↓reduceIte]; field_simp [hne]
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    rw [heq]; exact ⟨norm_nonneg u, by simp⟩
  have hV'_re : 0 ≤ (⟪ψ, V' ψ⟫_ℂ).re ∧ (⟪ψ, V' ψ⟫_ℂ).im = 0 := by
    have heq : ⟪ψ, V' ψ⟫_ℂ = (‖v‖ : ℂ) := by
      simp only [V', smul_apply, inner_smul_right]
      change β * v = (‖v‖ : ℂ)
      by_cases hv : v = 0
      · simp [β, hv]
      · have hne : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hv)
        simp only [β, hv, ↓reduceIte]; field_simp [hne]
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; norm_cast
    rw [heq]; exact ⟨norm_nonneg v, by simp⟩
  have hlem2 := lemmaB2_cos_product_lower_bound hU' hV' hψ hU'_re hV'_re
  rw [hre0] at hlem2
  have hle : Real.sqrt (1 - unitaryDisp U' ψ) * Real.sqrt (1 - unitaryDisp V' ψ) ≤
      Real.sqrt (unitaryDisp U' ψ) * Real.sqrt (unitaryDisp V' ψ) := by linarith
  have hdispU' := unitaryDisp_eq_sum_variances hU' hψ
  have hdispV' := unitaryDisp_eq_sum_variances hV' hψ
  have hsq := pow_le_pow_left₀ (by positivity) hle 2
  rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith [hdispU'.2.2]),
    Real.sq_sqrt (by linarith [hdispV'.2.2]), Real.sq_sqrt hdispU'.2.1,
    Real.sq_sqrt hdispV'.2.1] at hsq
  have hdispU_eq : unitaryDisp U' ψ = unitaryDisp U ψ := by
    simp only [unitaryDisp, U', smul_apply, inner_smul_right, norm_mul, hα_norm, one_mul]
  have hdispV_eq : unitaryDisp V' ψ = unitaryDisp V ψ := by
    simp only [unitaryDisp, V', smul_apply, inner_smul_right, norm_mul, hβ_norm, one_mul]
  rw [hdispU_eq, hdispV_eq] at hsq
  nlinarith

end GeneralWeylUR

section DiscreteFourierTransform

/-- Primitive `d`-th root of unity `ω_d = exp(2πi / d)` for `d ≥ 1`. -/
def dftOmega (d : ℕ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / (d : ℂ))

/-- Clock unitary matrix `U = diag(e^{2πi j / d})` on `ZMod d` (Eq. (5)). -/
def dftU (d : ℕ) [NeZero d] : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.diagonal fun j => Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ))

/-- Shift unitary matrix `V = ∑_j |j + 1⟩⟨j|` on `ZMod d` (Eq. (7)). -/
def dftV (d : ℕ) [NeZero d] : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun i j => if i = j + 1 then 1 else 0

/-- Parity involution `P = ∑_j |-j⟩⟨j|` on `ZMod d` (Appendix C Eq. (C4)). -/
def dftP (d : ℕ) [NeZero d] : Matrix (ZMod d) (ZMod d) ℂ :=
  Matrix.of fun i j => if i = -j then 1 else 0

/-- Harper Hamiltonian `H(θ) = -cos θ C_U - sin θ C_V` (Eq. (21)). -/
def harperH (d : ℕ) [NeZero d] (θ : ℝ) : Matrix (ZMod d) (ZMod d) ℂ :=
  -(Real.cos θ : ℂ) • (((1 / 2 : ℂ)) • (dftU d + (dftU d)ᴴ)) -
    (Real.sin θ : ℂ) • (((1 / 2 : ℂ)) • (dftV d + (dftV d)ᴴ))

private lemma dftPhase_eq_of_zmod_eq (d : ℕ) [NeZero d] (j : ZMod d) (k : ℤ)
    (hk : (j.val : ℤ) + k ≡ ((j + (k : ZMod d)).val : ℤ) [ZMOD (d : ℤ)]) :
    Complex.exp (2 * Real.pi * Complex.I * ((j + (k : ZMod d)).val : ℂ) / (d : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ)) *
        Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  rw [← Complex.exp_add]
  have hdiff : ((j + (k : ZMod d)).val : ℤ) - ((j.val : ℤ) + k) ≡ 0 [ZMOD (d : ℤ)] := by
    have := hk.symm.sub_right ((j.val : ℤ) + k)
    simpa using this
  rcases Int.modEq_zero_iff_dvd.mp hdiff with ⟨m, hm⟩
  have hmC : (((j + (k : ZMod d)).val : ℂ)) = (j.val : ℂ) + (k : ℂ) + (d : ℂ) * (m : ℂ) := by
    have : ((j + (k : ZMod d)).val : ℤ) = (j.val : ℤ) + k + (d : ℤ) * m := by linarith
    exact_mod_cast this
  rw [hmC]
  have hexp :
      2 * Real.pi * Complex.I * ((j.val : ℂ) + (k : ℂ) + (d : ℂ) * (m : ℂ)) / (d : ℂ) =
      (2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ) +
        2 * Real.pi * Complex.I * (k : ℂ) / (d : ℂ)) + (m : ℂ) * (2 * Real.pi * Complex.I) := by
    field_simp [hd_ne]
  rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]

/-- **DFT clock and shift unitarity, exact Weyl commutation Eq. (8), and parity symmetry
Eqs. (C5)–(C6)**:
for any `d ≥ 1`, `dftU d` and `dftV d` are unitary, satisfy `U V = e^{2πi/d} V U`, and the
parity involution `P` satisfies `P² = 1`, `P† = P`, `P U P = U†`, `P V P = V†`, and
`P H(θ) = H(θ) P`. -/
theorem dft_weyl_and_parity_relations (d : ℕ) [NeZero d] (θ : ℝ) :
    (dftU d)ᴴ * dftU d = 1 ∧ (dftV d)ᴴ * dftV d = 1 ∧
    dftU d * dftV d = dftOmega d • (dftV d * dftU d) ∧
    dftP d * dftP d = 1 ∧ (dftP d)ᴴ = dftP d ∧
    dftP d * dftU d * dftP d = (dftU d)ᴴ ∧
    dftP d * dftV d * dftP d = (dftV d)ᴴ ∧
    dftP d * harperH d θ = harperH d θ * dftP d := by
  have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne d)
  have hU_dag : (dftU d)ᴴ = Matrix.diagonal
      fun j : ZMod d => Complex.exp (-2 * Real.pi * Complex.I * (j.val : ℂ) / (d : ℂ)) := by
    ext i j
    by_cases h : i = j
    · subst h
      simp only [dftU, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, Complex.star_def,
        ← Complex.exp_conj]
      congr 1
      simp only [map_div₀, map_mul, map_ofNat, map_natCast, Complex.conj_I, Complex.conj_ofReal]
      ring
    · simp [dftU, Matrix.conjTranspose_apply, Matrix.diagonal_apply_ne _ h,
        Matrix.diagonal_apply_ne _ (Ne.symm h)]
  have hU_unit : (dftU d)ᴴ * dftU d = 1 := by
    rw [hU_dag]
    unfold dftU
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases h : i = j
    · subst h
      simp only [Matrix.diagonal_apply_eq, Matrix.one_apply_eq, ← Complex.exp_add]
      have : -2 * Real.pi * Complex.I * (i.val : ℂ) / (d : ℂ) +
          2 * Real.pi * Complex.I * (i.val : ℂ) / (d : ℂ) = 0 := by ring
      rw [this, Complex.exp_zero]
    · simp [Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]
  have hV_unit : (dftV d)ᴴ * dftV d = 1 := by
    ext i j
    simp only [dftV, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply,
      Matrix.one_apply]
    rw [Finset.sum_eq_single (i + 1)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ (i + 1 = j + 1) := fun h => hij (add_right_cancel h)
        simp [hij, hne]
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hWeyl : dftU d * dftV d = dftOmega d • (dftV d * dftU d) := by
    ext i j
    simp only [dftU, dftV, Matrix.diagonal_mul, Matrix.mul_diagonal, Matrix.of_apply,
      Matrix.smul_apply, smul_eq_mul, dftOmega]
    by_cases hij : i = j + 1
    · subst hij
      simp only [↓reduceIte, mul_one, one_mul]
      have hmod : (j.val : ℤ) + 1 ≡ ((j + (1 : ℤ)).val : ℤ) [ZMOD (d : ℤ)] := by
        rw [← ZMod.intCast_eq_intCast_iff]
        simp
      have hph := dftPhase_eq_of_zmod_eq d j 1 hmod
      simpa [mul_comm, mul_left_comm, mul_assoc] using hph
    · simp [hij]
  have hP_sq : dftP d * dftP d = 1 := by
    ext i j
    simp only [dftP, Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
    rw [Finset.sum_eq_single (-i)]
    · by_cases hij : i = j
      · subst hij; simp
      · have hne : ¬ (-i = -j) := fun h => hij (neg_inj.mp h)
        simp [hij, hne]
    · intro k _ hk; simp [show i ≠ -k from fun h => hk (by rw [h, neg_neg])]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hP_herm : (dftP d)ᴴ = dftP d := by
    ext i j
    simp only [dftP, Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases h : i = -j
    · subst h; simp
    · have h' : ¬ (j = -i) := fun hji => h (by rw [hji, neg_neg])
      simp [h, h']
  have hPUP : dftP d * dftU d * dftP d = (dftU d)ᴴ := by
    rw [hU_dag]
    ext i j
    have hPU : ∀ x y : ZMod d, (dftP d * dftU d) x y =
        (if x = -y then 1 else 0) * Complex.exp (2 * Real.pi * Complex.I * (y.val : ℂ) / (d : ℂ)) := by
      intro x y
      simp [dftP, dftU, Matrix.mul_diagonal]
    rw [Matrix.mul_apply]
    simp_rw [hPU]
    simp only [dftP, Matrix.of_apply, Matrix.diagonal_apply]
    rw [Finset.sum_eq_single (-i)]
    · by_cases hij : i = j
      · subst hij
        simp only [neg_neg, ↓reduceIte, one_mul, mul_one]
        have hmod : ((-i).val : ℤ) + (i.val : ℤ) ≡ 0 [ZMOD (d : ℤ)] := by
          rw [← ZMod.intCast_eq_intCast_iff]
          simp
        rcases Int.modEq_zero_iff_dvd.mp hmod with ⟨m, hm⟩
        have hmC : ((-i).val : ℂ) = -(i.val : ℂ) + (d : ℂ) * (m : ℂ) := by
          have : ((-i).val : ℤ) = -(i.val : ℤ) + (d : ℤ) * m := by linarith
          exact_mod_cast this
        rw [hmC]
        have hexp :
            2 * Real.pi * Complex.I * (-(i.val : ℂ) + (d : ℂ) * (m : ℂ)) / (d : ℂ) =
            -2 * Real.pi * Complex.I * (i.val : ℂ) / (d : ℂ) +
              (m : ℂ) * (2 * Real.pi * Complex.I) := by
          field_simp [hd_ne]
        rw [hexp, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
      · have hne : ¬ (-i = -j) := fun h => hij (neg_inj.mp h)
        simp [hij, hne]
    · intro k _ hk; simp [show i ≠ -k from fun h => hk (by rw [h, neg_neg])]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hPVP : dftP d * dftV d * dftP d = (dftV d)ᴴ := by
    ext i j
    simp only [dftP, dftV, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [Finset.sum_eq_single (-j)]
    · rw [Finset.sum_eq_single (-i)]
      · by_cases h : j = i + 1
        · subst h
          simp
        · have hne : ¬ (-i = -j + 1) := fun h1 => h (by
            have h2 : -j = -i - 1 := by
              have := congrArg (fun x => x - 1) h1
              simpa using this.symm
            have h3 := congrArg Neg.neg h2
            simpa [sub_eq_add_neg, add_comm] using h3)
          simp [h, hne]
      · intro k _ hk; simp [show i ≠ -k from fun h => hk (by rw [h, neg_neg])]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  have hPUdagP : dftP d * (dftU d)ᴴ * dftP d = dftU d := by
    calc
      dftP d * (dftU d)ᴴ * dftP d = dftP d * (dftP d * dftU d * dftP d) * dftP d := by rw [hPUP]
      _ = (dftP d * dftP d) * dftU d * (dftP d * dftP d) := by simp only [Matrix.mul_assoc]
      _ = dftU d := by rw [hP_sq, Matrix.one_mul, Matrix.mul_one]
  have hPVdagP : dftP d * (dftV d)ᴴ * dftP d = dftV d := by
    calc
      dftP d * (dftV d)ᴴ * dftP d = dftP d * (dftP d * dftV d * dftP d) * dftP d := by rw [hPVP]
      _ = (dftP d * dftP d) * dftV d * (dftP d * dftP d) := by simp only [Matrix.mul_assoc]
      _ = dftV d := by rw [hP_sq, Matrix.one_mul, Matrix.mul_one]
  have hPH : dftP d * harperH d θ = harperH d θ * dftP d := by
    have hconj : dftP d * harperH d θ * dftP d = harperH d θ := by
      simp only [harperH, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
        Matrix.mul_add, Matrix.add_mul, hPUP, hPUdagP, hPVP, hPVdagP]
      rw [add_comm (dftU d)ᴴ (dftU d), add_comm (dftV d)ᴴ (dftV d)]
    calc
      dftP d * harperH d θ = (dftP d * harperH d θ) * (dftP d * dftP d) := by
        rw [hP_sq, Matrix.mul_one]
      _ = (dftP d * harperH d θ * dftP d) * dftP d := by simp only [Matrix.mul_assoc]
      _ = harperH d θ * dftP d := by rw [hconj]
  exact ⟨hU_unit, hV_unit, hWeyl, hP_sq, hP_herm, hPUP, hPVP, hPH⟩

/-- **Eigenstate saturation Eqs. (11)–(12)** for `d ≥ 2`:
on any computational basis state `|j₀⟩`, `|⟨U⟩| = 1` (`ΔU² = 0`) and `⟨V⟩ = 0` (`ΔV² = 1`),
saturating Massar–Spindel Theorem 1 Eq. (19) identically. -/
theorem dft_basis_state_saturation (d : ℕ) [NeZero d] (hd : 2 ≤ d) (j₀ : ZMod d) :
    let e : ZMod d → ℂ := fun j => if j = j₀ then 1 else 0
    let expU : ℂ := ∑ j : ZMod d, star (e j) * ((dftU d).mulVec e j)
    let expV : ℂ := ∑ j : ZMod d, star (e j) * ((dftV d).mulVec e j)
    1 - ‖expU‖ ^ 2 = 0 ∧ 1 - ‖expV‖ ^ 2 = 1 := by
  intro e expU expV
  have h1ne0 : (1 : ZMod d) ≠ 0 := by
    intro h
    have hv := congrArg ZMod.val h
    have h1 : (1 : ZMod d).val = 1 := ZMod.val_one'' (by omega)
    rw [h1, ZMod.val_zero] at hv
    omega
  have hU : ‖expU‖ = 1 := by
    have he : expU = Complex.exp (2 * Real.pi * Complex.I * (j₀.val : ℂ) / (d : ℂ)) := by
      simp only [expU, e, dftU, Matrix.mulVec_diagonal]
      rw [Finset.sum_eq_single j₀]
      · simp
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    rw [he]
    have harg : 2 * Real.pi * Complex.I * (j₀.val : ℂ) / (d : ℂ) =
        ((2 * Real.pi * (j₀.val : ℝ) / (d : ℝ) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hV : expV = 0 := by
    simp only [expV, e, dftV, Matrix.mulVec, dotProduct, Matrix.of_apply]
    rw [Finset.sum_eq_single j₀]
    · simp only [↓reduceIte, star_one, one_mul]
      rw [Finset.sum_eq_single j₀]
      · have hne : j₀ ≠ j₀ + 1 := fun h => h1ne0 (by
          have := congrArg (fun x => x - j₀) h; simpa using this.symm)
        simp [hne]
      · intro k _ hk; simp [hk]
      · intro h; exact False.elim (h (Finset.mem_univ _))
    · intro k _ hk; simp [hk]
    · intro h; exact False.elim (h (Finset.mem_univ _))
  refine ⟨by rw [hU]; norm_num, by rw [hV]; norm_num⟩

/-- **Corrected Appendix A Lemma 1** (`ΔU² ≤ sin² δ + 4 ε ≤ δ² + 4 ε`):
for any probability weights `p_j` on a finite index set `ι` with angles `θ_j` such that
`∑_{j ∈ I} p_j ≥ 1 - ε` and `|θ_j| ≤ δ ≤ π/2` on `I`, the unconditional upper bound is
`1 - ‖∑_j p_j e^{i θ_j}‖² ≤ sin² δ + 4 ε ≤ δ² + 4 ε`.
This repairs the missing tail sign in Appendix A (p. 7) where `cos θ_j` on `Iᶜ` can be `-1`,
and replaces the typographical `1 - cos² δ = 2 sin²(δ/2)` with `sin² δ`. -/
theorem appendixA_lemma1_corrected {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → ℝ) (θ : ι → ℝ) (I : Finset ι) {δ ε : ℝ}
    (hp : ∀ j, 0 ≤ p j) (hsum : ∑ j : ι, p j = 1)
    (hδ0 : 0 ≤ δ) (hδpi : δ ≤ Real.pi / 2)
    (hε0 : 0 ≤ ε)
    (hangle : ∀ j ∈ I, |θ j| ≤ δ)
    (hloc : 1 - ε ≤ ∑ j ∈ I, p j) :
    1 - ‖∑ j : ι, (p j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)‖ ^ 2 ≤
      Real.sin δ ^ 2 + 4 * ε ∧
    Real.sin δ ^ 2 + 4 * ε ≤ δ ^ 2 + 4 * ε := by
  have hcos_nonneg : 0 ≤ Real.cos δ :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], hδpi⟩
  have hcos_le_one : Real.cos δ ≤ 1 := Real.cos_le_one δ
  have hsin_nonneg : 0 ≤ Real.sin δ :=
    Real.sin_nonneg_of_nonneg_of_le_pi hδ0 (by linarith [Real.pi_pos])
  have hsin_le : Real.sin δ ≤ δ := Real.sin_le hδ0
  have hsin_sq : Real.sin δ ^ 2 ≤ δ ^ 2 := by nlinarith
  refine ⟨?_, by linarith⟩
  set z : ℂ := ∑ j : ι, (p j : ℂ) * Complex.exp ((θ j : ℂ) * Complex.I)
  by_cases hsign : 0 ≤ (1 - ε) * Real.cos δ - ε
  · have hre_eq : z.re = ∑ j : ι, p j * Real.cos (θ j) := by
      simp [z, Complex.exp_mul_I, Complex.cos_ofReal_re, Complex.sin_ofReal_im]
    have hsplit : ∑ j : ι, p j * Real.cos (θ j) =
        (∑ j ∈ I, p j * Real.cos (θ j)) + ∑ j ∈ Iᶜ, p j * Real.cos (θ j) := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl]
    have hsplit_p : (∑ j ∈ I, p j) + ∑ j ∈ Iᶜ, p j = 1 := by
      rw [← Finset.sum_union disjoint_compl_right, Finset.union_compl, hsum]
    have hI_bound : (∑ j ∈ I, p j) * Real.cos δ ≤ ∑ j ∈ I, p j * Real.cos (θ j) := by
      rw [Finset.sum_mul]
      apply Finset.sum_le_sum
      intro j hj
      have habs := hangle j hj
      have hcos_ge : Real.cos δ ≤ Real.cos (θ j) := by
        rw [← Real.cos_abs (θ j)]
        exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) habs
      exact mul_le_mul_of_nonneg_left hcos_ge (hp j)
    have hIc_bound : -(∑ j ∈ Iᶜ, p j) ≤ ∑ j ∈ Iᶜ, p j * Real.cos (θ j) := by
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_le_sum
      intro j _
      nlinarith [hp j, Real.neg_one_le_cos (θ j)]
    have hre_ge : (1 - ε) * Real.cos δ - ε ≤ z.re := by
      rw [hre_eq, hsplit]
      have h1 : (1 - ε) * Real.cos δ ≤ (∑ j ∈ I, p j) * Real.cos δ :=
        mul_le_mul_of_nonneg_right hloc hcos_nonneg
      have h2 : ∑ j ∈ Iᶜ, p j ≤ ε := by linarith
      linarith
    have hnorm_ge : (1 - ε) * Real.cos δ - ε ≤ ‖z‖ :=
      le_trans hre_ge (Complex.re_le_norm z)
    have hnorm_sq : ((1 - ε) * Real.cos δ - ε) ^ 2 ≤ ‖z‖ ^ 2 := by nlinarith
    have htrig : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
    nlinarith [sq_nonneg ε, sq_nonneg (Real.cos δ)]
  · push Not at hsign
    have hcos_lt : Real.cos δ < 2 * ε := by nlinarith
    have hcos_sq_le : Real.cos δ ^ 2 ≤ Real.cos δ := by nlinarith
    have htrig : Real.sin δ ^ 2 + Real.cos δ ^ 2 = 1 := Real.sin_sq_add_cos_sq δ
    have hnorm_sq_nonneg : 0 ≤ ‖z‖ ^ 2 := sq_nonneg _
    linarith

/-- **Erratum (`e001`): Counterexample to printed Appendix A Lemma 1 (`ΔU² ≤ δ² + 2ε`)**.
For `d = 2`, the normalized state `ψ = (√(3/4), √(1/4))` satisfies `|ψ 0|² = 3/4 = 1 - ε`
on the `δ = 0` window `{0}` with `ε = 1/4`, yet `⟨ψ|dftU 2|ψ⟩ = 1/2` gives
`ΔU² = 1 - |⟨U⟩|² = 3/4 > 1/2 = δ² + 2 ε`. -/
theorem erratum_appendixA_lemma1_counterexample :
    let ψ : ZMod 2 → ℂ := fun j => if j = 0 then ((Real.sqrt (3 / 4) : ℝ) : ℂ) else ((Real.sqrt (1 / 4) : ℝ) : ℂ)
    let expU : ℂ := ∑ j : ZMod 2, star (ψ j) * ((dftU 2).mulVec ψ j)
    let δ : ℝ := 0
    let ε : ℝ := 1 / 4
    (∑ j : ZMod 2, ‖ψ j‖ ^ 2 = 1) ∧
    (1 - ε ≤ ‖ψ 0‖ ^ 2) ∧
    (δ ^ 2 + 2 * ε < 1 - ‖expU‖ ^ 2) := by
  intro ψ expU δ ε
  have h34 : (0 : ℝ) ≤ 3 / 4 := by norm_num
  have h14 : (0 : ℝ) ≤ 1 / 4 := by norm_num
  have hnorm0 : ‖ψ 0‖ ^ 2 = 3 / 4 := by
    simp only [ψ, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt h34
  have hnorm1 : ‖ψ 1‖ ^ 2 = 1 / 4 := by
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    simp only [ψ, h10, ↓reduceIte, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.sq_sqrt h14
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  have hsum : ∑ j : ZMod 2, ‖ψ j‖ ^ 2 = 1 := by
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1), hnorm0, hnorm1]
    norm_num
  have hexpU : expU = (1 / 2 : ℂ) := by
    simp only [expU, dftU, Matrix.mulVec_diagonal]
    rw [huniv, Finset.sum_pair (by decide : (0 : ZMod 2) ≠ 1)]
    have h10 : (1 : ZMod 2) ≠ 0 := by decide
    have hv0 : ((0 : ZMod 2).val : ℂ) = 0 := by simp
    have hv1 : ((1 : ZMod 2).val : ℂ) = 1 := by
      rw [ZMod.val_one'' (by decide)]; norm_num
    rw [hv0, hv1]
    have he0 : Complex.exp (2 * Real.pi * Complex.I * 0 / ((2 : ℕ) : ℂ)) = 1 := by simp
    have he1 : Complex.exp (2 * Real.pi * Complex.I * 1 / ((2 : ℕ) : ℂ)) = -1 := by
      have : 2 * Real.pi * Complex.I * 1 / ((2 : ℕ) : ℂ) = (Real.pi : ℂ) * Complex.I := by
        push_cast; ring
      rw [this, Complex.exp_pi_mul_I]
    rw [he0, he1]
    simp only [ψ, ↓reduceIte, h10, Complex.star_def, Complex.conj_ofReal, one_mul, neg_mul]
    have hs34 : ((Real.sqrt (3 / 4) : ℝ) : ℂ) * ((Real.sqrt (3 / 4) : ℝ) : ℂ) = (3 / 4 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h34]; norm_num
    have hs14 : ((Real.sqrt (1 / 4) : ℝ) : ℂ) * ((Real.sqrt (1 / 4) : ℝ) : ℂ) = (1 / 4 : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt h14]; norm_num
    calc
      ((Real.sqrt (3 / 4) : ℝ) : ℂ) * ((Real.sqrt (3 / 4) : ℝ) : ℂ) +
          ((Real.sqrt (1 / 4) : ℝ) : ℂ) * -((Real.sqrt (1 / 4) : ℝ) : ℂ)
        = (3 / 4 : ℂ) - (1 / 4 : ℂ) := by rw [mul_neg, hs34, hs14]; ring
      _ = 1 / 2 := by norm_num
  refine ⟨hsum, ?_, ?_⟩
  · rw [hnorm0]; norm_num [ε]
  · rw [hexpU]
    have hn : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by
      rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num, Complex.norm_real]
      norm_num
    rw [hn]
    norm_num [δ, ε]

end DiscreteFourierTransform

end QatlibQuantumInformation.Papers.DFTUncert08
