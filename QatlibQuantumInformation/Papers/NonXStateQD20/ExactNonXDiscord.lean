module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import QatlibQuantumInformation.Papers.DiscordUpper12.QuantumDiscord
public import QatlibQuantumInformation.Papers.XStateDiscord11.RealXStateTheorem

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Quantum discord of certain non-X two-qubit states (Section 2)

Formalization of Section 2 (Eqs. (2.1)–(2.25), Lemma 2.2, Theorems 2.1, 2.3, and 2.4) of:
Jianming Zhou, Xiaoli Hu, and Naihuan Jing,
*Quantum Discord of Certain Two-Qubit States*,
Int. J. Theor. Phys. **59**, 1037–1048 (2020), `arXiv:2004.11668v1`.

Main results proved unconditionally on Qatlib's `MState`, `Sᵥₙ`, `DiscordUpper12.D_bit`,
`DiscordUpper12.J_bit`, and `DiscordUpper12.I_bit`:
1. **General Bloch-diagonal non-X two-qubit state** Eq. (2.1), exact marginal states Eq. (2.2)
   and marginal entropies Eq. (2.3), mutual information Eq. (2.5), projective measurement
   conditional states Eqs. (2.6)–(2.11), and classical correlation formula
   `povmHolevo / ln 2 = -H_{ε=0}(|r|) + G(z)` (Eq. (2.12) final line), plus general-POVM
   post-measurement Bloch reduction for arbitrary local PSD effects on qubit `B`.
2. **Confirmed typographical erratum `e005` (Sec. 2, Eq. (2.12), p. 4)**:
   Eq. (2.12) prints `S(ρ^a) - sup {∑ p_k S(ρ_k)}` instead of `S(ρ^a) - inf {∑ p_k S(ρ_k)}`
   (confirmed on the maximally correlated state `c = (0, 0, 1), r = s = 0`).
3. **Lemma 2.2 & Theorem 2.1 (Eqs. (2.13)–(2.21))**:
   Exact extrema `min/max |r + c z|² = (|r| ∓ |c|)²` on `|z| = 1`, exact joint spectrum Eq. (2.17),
   and exact **general-POVM** (and projective) quantum discord `D_bit ρ` for `s = 0, c₁ = c₂ = c₃ = c`
   (Eq. (2.13)), including special cases `c = |r| ≠ 0` (Eq. (2.14)) and Werner state `|r| = 0`
   (Eq. (2.15)).
4. **Exact discord for `r = 0, c₁ = c₂ = c₃ = c` (Eq. (2.22))**:
   Exact **general-POVM** (and projective) quantum discord
   `D_bit ρ = (1/2) H_{-c}(√(4 c² + |s|²)) - (1/2) H_{-c}(|s|)`.
5. **Theorem 2.3 (Eq. (2.23)) & Confirmed Counterexample `e001`**:
   - Part (a) (`s = 0, c₁ = c₂ = 0`): exact general-POVM and projective `D_bit ρ = 0`.
   - Part (b) (`r = 0, c₁ = c₂ = 0`): printed Eq. (2.23) `Q(ρ) = H_{ε=0}(|s|/√(s₁²+s₂²+(c₃+s₃)²))`
     is formally refuted (`e001`): for product state `r = 0, s = (0, 0, 1/2), c = 0`, true
     `D_bit ρ = 0` while Eq. (2.23) gives `H_{ε=0}(1) = 1 ≠ 0` (and likewise fails on correlated
     classical-classical states `r = 0, s = (0, 0, 1/2), c = (0, 0, 1/4)`).
6. **Theorem 2.4 (Eq. (2.24))**:
   Exact **general-POVM** (and projective) quantum discord for `s = 0, c₃ = 0, c₁ = c₂ = c`,
   expressed both in the singularity-free form `β_± = √((√(r₁² + r₂²) ± c)² + r₃²)` and in the
   paper's coordinate form when `r₁² + r₂² > 0`.
-/

namespace QatlibQuantumInformation.Papers.NonXStateQD20

open Matrix Complex ComplexOrder
open QatlibQuantumInformation.Papers.DiscordRobust09
open QatlibQuantumInformation.Papers.DiscordUpper12
open QatlibQuantumInformation.Papers.XStateDiscord11

lemma classicalCorr_le_of_forall_povmHolevo_le {dA dB : Type}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Nonempty dB]
    (ρ : MState (dA × dB)) {c : ℝ}
    (h : ∀ (n : ℕ+) (Λ : POVM (Fin n) dB), povmHolevo ρ Λ ≤ c) :
    classicalCorr ρ ≤ c := by
  unfold classicalCorr
  refine ciSup_le fun m => ?_
  have : Nonempty (POVM (Fin m) dB) :=
    ⟨⟨fun x => if x = ⟨0, m.pos⟩ then 1 else 0,
      fun x => by split_ifs <;> simp,
      by rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]⟩⟩
  refine ciSup_le fun Λ => ?_
  rw [qMutualInfo_qcState_eq_povmHolevo]
  exact h m Λ

lemma classicalCorr_ge_povmHolevo {dA dB X : Type}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    [Fintype X] [DecidableEq X] [Nonempty X]
    (ρ : MState (dA × dB)) (Λ : POVM X dB) :
    povmHolevo ρ Λ ≤ classicalCorr ρ := by
  rw [← qMutualInfo_qcState_eq_povmHolevo]
  exact qMutualInfo_qcState_le_classicalCorr ρ Λ

/-! ### Section 1: General Non-X State Eq. (2.1), `HEps`, Spectrum-from-Charpoly, and POVM Reduction -/

/-- Squared Euclidean norm of a 3D real Bloch vector `v : Fin 3 → ℝ`. -/
def vecNormSq (v : Fin 3 → ℝ) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- Euclidean norm `|v| = √(v₀² + v₁² + v₂²)` of a 3D real Bloch vector. -/
noncomputable def vecNorm (v : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (vecNormSq v)

/-- Dot product `u · v` of two 3D real Bloch vectors. -/
def vecDot (u v : Fin 3 → ℝ) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- The entropic function `H_ε(x) = (1/2)(1 + ε + x) log₂(1 + ε + x) + (1/2)(1 + ε - x) log₂(1 + ε - x)`
of Eq. (2.4) (with the standard convention `0 log₂ 0 = 0`, matching `Real.log 0 = 0`). -/
noncomputable def HEps (ε x : ℝ) : ℝ :=
  -((Real.negMulLog (1 + ε + x) + Real.negMulLog (1 + ε - x)) / (2 * Real.log 2))

lemma HEps_eq_logb (ε x : ℝ) :
    HEps ε x =
      (1 / 2) * (1 + ε + x) * Real.logb 2 (1 + ε + x) +
      (1 / 2) * (1 + ε - x) * Real.logb 2 (1 + ε - x) := by
  unfold HEps Real.negMulLog Real.logb
  ring

lemma HEps_neg (ε x : ℝ) : HEps ε (-x) = HEps ε x := by
  unfold HEps
  have h1 : 1 + ε + -x = 1 + ε - x := by ring
  have h2 : 1 + ε - -x = 1 + ε + x := by ring
  rw [h1, h2, add_comm]

lemma HEps_abs (ε x : ℝ) : HEps ε |x| = HEps ε x := by
  rcases le_total 0 x with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, HEps_neg]

lemma HEps_zero_zero : HEps 0 0 = 0 := by
  unfold HEps
  simp [Real.negMulLog]

lemma HEps_zero_one : HEps 0 1 = 1 := by
  unfold HEps Real.negMulLog
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  norm_num [hlog2]

lemma HEps_symm_sum (u c : ℝ) :
    HEps u c + HEps (-u) c = HEps c u + HEps (-c) u := by
  unfold HEps
  have h1 : 1 + u + c = 1 + c + u := by ring
  have h2 : 1 + u - c = 1 + -c + u := by ring
  have h3 : 1 + -u + c = 1 + c - u := by ring
  have h4 : 1 + -u - c = 1 + -c - u := by ring
  rw [h1, h2, h3, h4]
  ring

/-- Helper: `binEntNat((1 + x)/2) / ln 2 = 1 - HEps 0 x` for `x ∈ [-1, 1]`. -/
lemma binEntNat_div_log2_eq_one_sub_HEps (x : ℝ) (hx1 : -1 ≤ x) (hx2 : x ≤ 1) :
    binEntNat ((1 + x) / 2) / Real.log 2 = 1 - HEps 0 x := by
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hsub : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
  unfold binEntNat HEps
  rw [hsub]
  have hmul : ∀ a : ℝ, 0 ≤ a →
      Real.negMulLog (a / 2) = (1 / 2) * Real.negMulLog a + (a / 2) * Real.log 2 := by
    intro a ha
    by_cases ha0 : a = 0
    · simp [ha0, Real.negMulLog]
    · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      unfold Real.negMulLog
      rw [Real.log_div hap.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      ring
  have hp : 0 ≤ 1 + x := by linarith
  have hm : 0 ≤ 1 - x := by linarith
  rw [hmul (1 + x) hp, hmul (1 - x) hm]
  simp only [add_zero]
  field_simp [hlog2]
  ring

/-- Exact `4×4` matrix of the two-qubit non-X state Eq. (2.1):
`ρ = (1/4)(I ⊗ I + (r·σ) ⊗ I + I ⊗ (s·σ) + ∑_{i=1}^3 c_i σ_i ⊗ σ_i)`. -/
noncomputable def nonXMat (r s c : Fin 3 → ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  Matrix.of fun a b =>
    match a, b with
    | (0, 0), (0, 0) => (((1 + r 2 + s 2 + c 2) / 4 : ℝ) : ℂ)
    | (0, 0), (0, 1) => ⟨s 0 / 4, -s 1 / 4⟩
    | (0, 0), (1, 0) => ⟨r 0 / 4, -r 1 / 4⟩
    | (0, 0), (1, 1) => (((c 0 - c 1) / 4 : ℝ) : ℂ)
    | (0, 1), (0, 0) => ⟨s 0 / 4, s 1 / 4⟩
    | (0, 1), (0, 1) => (((1 + r 2 - s 2 - c 2) / 4 : ℝ) : ℂ)
    | (0, 1), (1, 0) => (((c 0 + c 1) / 4 : ℝ) : ℂ)
    | (0, 1), (1, 1) => ⟨r 0 / 4, -r 1 / 4⟩
    | (1, 0), (0, 0) => ⟨r 0 / 4, r 1 / 4⟩
    | (1, 0), (0, 1) => (((c 0 + c 1) / 4 : ℝ) : ℂ)
    | (1, 0), (1, 0) => (((1 - r 2 + s 2 - c 2) / 4 : ℝ) : ℂ)
    | (1, 0), (1, 1) => ⟨s 0 / 4, -s 1 / 4⟩
    | (1, 1), (0, 0) => (((c 0 - c 1) / 4 : ℝ) : ℂ)
    | (1, 1), (0, 1) => ⟨r 0 / 4, r 1 / 4⟩
    | (1, 1), (1, 0) => ⟨s 0 / 4, s 1 / 4⟩
    | (1, 1), (1, 1) => (((1 - r 2 - s 2 + c 2) / 4 : ℝ) : ℂ)

lemma nonXMat_isHermitian (r s c : Fin 3 → ℝ) : (nonXMat r s c).IsHermitian := by
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    (simp [nonXMat, Complex.ext_iff]; try ring)

lemma nonXMat_trace (r s c : Fin 3 → ℝ) : (nonXMat r s c).trace = 1 := by
  simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two, nonXMat,
    Matrix.of_apply]
  apply Complex.ext
  · simp; ring
  · simp

/-- The two-qubit non-X state Eq. (2.1) as a Qatlib `MState (Fin 2 × Fin 2)`. -/
noncomputable def nonXState (r s c : Fin 3 → ℝ) (hpsd : (nonXMat r s c).PosSemidef) :
    MState (Fin 2 × Fin 2) where
  M := ⟨nonXMat r s c, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact nonXMat_isHermitian r s c⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact hpsd
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (nonXMat r s c).trace.re = 1
    rw [nonXMat_trace]
    simp

/-- Qubit Bloch matrix `(1/2)(I + v · σ)` for `v : Fin 3 → ℝ`. -/
noncomputable def blochQubitMat (v : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(((1 + v 2) / 2 : ℝ) : ℂ), ⟨v 0 / 2, -v 1 / 2⟩],
    ![⟨v 0 / 2, v 1 / 2⟩, (((1 - v 2) / 2 : ℝ) : ℂ)]]

lemma blochQubitMat_det (v : Fin 3 → ℝ) :
    (blochQubitMat v).det.re = (1 - vecNormSq v) / 4 := by
  rw [blochQubitMat, Matrix.det_fin_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, vecNormSq]
  ring

lemma blochQubit_S_bit (σ : MState (Fin 2)) (v : Fin 3 → ℝ)
    (hm : σ.m = blochQubitMat v) (hv : vecNormSq v ≤ 1) :
    S_bit σ = 1 - HEps 0 (vecNorm v) := by
  have hdet : σ.m.det.re = (1 - (vecNorm v) ^ 2) / 4 := by
    rw [hm, blochQubitMat_det, vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)]
  have hS := Sᵥₙ_fin2_eq_binEntNat_of_det σ hdet
  have hvn0 : 0 ≤ vecNorm v := Real.sqrt_nonneg _
  have hvn1 : vecNorm v ≤ 1 := by
    unfold vecNorm
    rw [Real.sqrt_le_one]
    exact hv
  unfold S_bit
  rw [hS, binEntNat_div_log2_eq_one_sub_HEps (vecNorm v) (by linarith) hvn1]

/-- **Eqs. (2.2)–(2.3) & (2.5)**: Exact marginal states `ρ^a = (1/2)(I + r·σ)`,
`ρ^b = (1/2)(I + s·σ)`, marginal entropies `S(ρ^a) = 1 - H_{ε=0}(|r|)`,
`S(ρ^b) = 1 - H_{ε=0}(|s|)`, Bloch bounds `|r|² ≤ 1, |s|² ≤ 1`, and mutual information
`I(ρ) = 2 - H_{ε=0}(|r|) - H_{ε=0}(|s|) - S(ρ)`. -/
theorem nonXState_marginals_and_mutualInfo (r s c : Fin 3 → ℝ)
    (hpsd : (nonXMat r s c).PosSemidef) :
    let ρ := nonXState r s c hpsd
    ρ.traceRight.m = blochQubitMat r ∧
    ρ.traceLeft.m = blochQubitMat s ∧
    vecNormSq r ≤ 1 ∧ vecNormSq s ≤ 1 ∧
    S_bit ρ.traceRight = 1 - HEps 0 (vecNorm r) ∧
    S_bit ρ.traceLeft = 1 - HEps 0 (vecNorm s) ∧
    I_bit ρ = 2 - HEps 0 (vecNorm r) - HEps 0 (vecNorm s) - S_bit ρ := by
  intro ρ
  have hmR : ρ.traceRight.m = blochQubitMat r := by
    ext i j
    change ∑ b : Fin 2, nonXMat r s c (i, b) (j, b) = blochQubitMat r i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.sum_univ_two, nonXMat, Matrix.of_apply, blochQubitMat]
       apply Complex.ext <;> simp <;> ring)
  have hmL : ρ.traceLeft.m = blochQubitMat s := by
    ext i j
    change ∑ a : Fin 2, nonXMat r s c (a, i) (a, j) = blochQubitMat s i j
    fin_cases i <;> fin_cases j <;>
      (simp only [Fin.sum_univ_two, nonXMat, Matrix.of_apply, blochQubitMat]
       apply Complex.ext <;> simp <;> ring)
  have hr : vecNormSq r ≤ 1 := by
    have hdet_nn : 0 ≤ ρ.traceRight.m.det.re := by
      have h0 : 0 ≤ ρ.traceRight.m.det := ρ.traceRight.psd.det_nonneg
      exact (Complex.nonneg_iff.mp h0).1
    rw [hmR, blochQubitMat_det] at hdet_nn
    linarith
  have hs : vecNormSq s ≤ 1 := by
    have hdet_nn : 0 ≤ ρ.traceLeft.m.det.re := by
      have h0 : 0 ≤ ρ.traceLeft.m.det := ρ.traceLeft.psd.det_nonneg
      exact (Complex.nonneg_iff.mp h0).1
    rw [hmL, blochQubitMat_det] at hdet_nn
    linarith
  have hSR := blochQubit_S_bit ρ.traceRight r hmR hr
  have hSL := blochQubit_S_bit ρ.traceLeft s hmL hs
  have hI : I_bit ρ = 2 - HEps 0 (vecNorm r) - HEps 0 (vecNorm s) - S_bit ρ := by
    have hI_raw : I_bit ρ = S_bit ρ.traceRight + S_bit ρ.traceLeft - S_bit ρ := by
      unfold I_bit S_bit qMutualInfo
      ring
    rw [hI_raw, hSR, hSL]
    ring
  exact ⟨hmR, hmL, hr, hs, hSR, hSL, hI⟩

/-- Universal spectrum and von Neumann entropy lemma from a factored `4×4` characteristic
polynomial on `Fin 2 × Fin 2`:
if `ρ.m.charpoly = ∏_{k=1}^4 (X - C λ_k)`, then every `λ_k ≥ 0` and
`Sᵥₙ ρ = ∑_{k=1}^4 negMulLog λ_k`. -/
theorem Sᵥₙ_fin2x2_eq_of_charpoly (ρ : MState (Fin 2 × Fin 2)) (l₁ l₂ l₃ l₄ : ℝ)
    (hchar : ρ.m.charpoly =
      (Polynomial.X - Polynomial.C (l₁ : ℂ)) * (Polynomial.X - Polynomial.C (l₂ : ℂ)) *
      (Polynomial.X - Polynomial.C (l₃ : ℂ)) * (Polynomial.X - Polynomial.C (l₄ : ℂ))) :
    0 ≤ l₁ ∧ 0 ≤ l₂ ∧ 0 ≤ l₃ ∧ 0 ≤ l₄ ∧
    Sᵥₙ ρ = Real.negMulLog l₁ + Real.negMulLog l₂ + Real.negMulLog l₃ + Real.negMulLog l₄ := by
  have hspec : ρ.m.charpoly =
      ∏ i : Fin 2 × Fin 2, (Polynomial.X - Polynomial.C (ρ.M.H.eigenvalues i : ℂ)) := by
    let U : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := (ρ.M.H.eigenvectorUnitary : _)
    have hU : Uᴴ * U = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff').mp ρ.M.H.eigenvectorUnitary.property
    have hU' : U * Uᴴ = 1 := by
      simpa [U, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff).mp ρ.M.H.eigenvectorUnitary.property
    have hdiag : Uᴴ * ρ.m * U = Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) := by
      have hst := ρ.M.H.spectral_theorem
      have hst' : ρ.m = U * Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) * Uᴴ := by
        simpa [U, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def,
          RCLike.ofReal_eq_complex_ofReal] using hst
      calc Uᴴ * ρ.m * U
          = Uᴴ * (U * Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) * Uᴴ) * U := by
            rw [hst']
        _ = (Uᴴ * U) * Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) * (Uᴴ * U) := by
            simp only [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun i => (ρ.M.H.eigenvalues i : ℂ)) := by
            rw [hU, Matrix.one_mul, Matrix.mul_one]
    have hsim : ρ.m.charpoly = (Uᴴ * ρ.m * U).charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU', Matrix.one_mul]
    rw [hsim, hdiag, Matrix.charpoly_diagonal]
  have heq_poly :
      (∏ i : Fin 2 × Fin 2, (Polynomial.X - Polynomial.C (ρ.M.H.eigenvalues i : ℂ))) =
      (Polynomial.X - Polynomial.C (l₁ : ℂ)) * (Polynomial.X - Polynomial.C (l₂ : ℂ)) *
      (Polynomial.X - Polynomial.C (l₃ : ℂ)) * (Polynomial.X - Polynomial.C (l₄ : ℂ)) :=
    hspec.symm.trans hchar
  have hne : ∀ c : ℂ, (Polynomial.X - Polynomial.C c : Polynomial ℂ) ≠ 0 := fun c =>
    Polynomial.X_sub_C_ne_zero c
  have hroots_lhs :
      (∏ i : Fin 2 × Fin 2, (Polynomial.X - Polynomial.C (ρ.M.H.eigenvalues i : ℂ))).roots =
      (Finset.univ : Finset (Fin 2 × Fin 2)).val.map (fun i => (ρ.M.H.eigenvalues i : ℂ)) := by
    rw [Polynomial.roots_prod _ _ (Finset.prod_ne_zero_iff.mpr fun i _ => hne _)]
    simp only [Polynomial.roots_X_sub_C, Multiset.bind_singleton]
  have hroots_rhs :
      ((Polynomial.X - Polynomial.C (l₁ : ℂ)) * (Polynomial.X - Polynomial.C (l₂ : ℂ)) *
       (Polynomial.X - Polynomial.C (l₃ : ℂ)) * (Polynomial.X - Polynomial.C (l₄ : ℂ))).roots =
      {(l₁ : ℂ), (l₂ : ℂ), (l₃ : ℂ), (l₄ : ℂ)} := by
    have hne12 : (Polynomial.X - Polynomial.C (l₁ : ℂ)) * (Polynomial.X - Polynomial.C (l₂ : ℂ)) ≠ 0 :=
      mul_ne_zero (hne _) (hne _)
    have hne123 : (Polynomial.X - Polynomial.C (l₁ : ℂ)) * (Polynomial.X - Polynomial.C (l₂ : ℂ)) *
        (Polynomial.X - Polynomial.C (l₃ : ℂ)) ≠ 0 := mul_ne_zero hne12 (hne _)
    rw [Polynomial.roots_mul (mul_ne_zero hne123 (hne _)),
      Polynomial.roots_mul hne123,
      Polynomial.roots_mul hne12]
    simp only [Polynomial.roots_X_sub_C]
    ext z; simp
  have hms : (Finset.univ : Finset (Fin 2 × Fin 2)).val.map (fun i => (ρ.M.H.eigenvalues i : ℂ)) =
      {(l₁ : ℂ), (l₂ : ℂ), (l₃ : ℂ), (l₄ : ℂ)} := by
    rw [← hroots_lhs, heq_poly, hroots_rhs]
  have hmem_nn : ∀ a : ℝ, (a : ℂ) ∈ ({(l₁ : ℂ), (l₂ : ℂ), (l₃ : ℂ), (l₄ : ℂ)} : Multiset ℂ) →
      0 ≤ a := by
    intro a ha
    rw [← hms, Multiset.mem_map] at ha
    obtain ⟨i, _, hi⟩ := ha
    have ha_eq : ρ.M.H.eigenvalues i = a := Complex.ofReal_injective hi
    rw [← ha_eq]
    exact ρ.psd.eigenvalues_nonneg i
  have h1 : 0 ≤ l₁ := hmem_nn l₁ (by simp)
  have h2 : 0 ≤ l₂ := hmem_nn l₂ (by simp)
  have h3 : 0 ≤ l₃ := hmem_nn l₃ (by simp)
  have h4 : 0 ≤ l₄ := hmem_nn l₄ (by simp)
  have hS : Sᵥₙ ρ = Real.negMulLog l₁ + Real.negMulLog l₂ + Real.negMulLog l₃ +
      Real.negMulLog l₄ := by
    have hmap := congrArg (fun m : Multiset ℂ => (m.map (fun z => Real.negMulLog z.re)).sum) hms
    simp only [Multiset.map_map, Function.comp_def, Complex.ofReal_re,
      Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton] at hmap
    have hlhs : Sᵥₙ ρ = ((Finset.univ : Finset (Fin 2 × Fin 2)).val.map
        (fun i => Real.negMulLog (ρ.M.H.eigenvalues i))).sum := by
      change Hₛ (ρ.spectrum) = _
      unfold Hₛ H₁
      have hsp : ∀ i, (ρ.spectrum i : ℝ) = ρ.M.H.eigenvalues i := fun _ => rfl
      simp only [hsp, Finset.sum_eq_multiset_sum]
    rw [hlhs, hmap]
    ring
  exact ⟨h1, h2, h3, h4, hS⟩

lemma finProdFinEquiv_symm_vals :
    finProdFinEquiv.symm (0 : Fin 4) = ((0 : Fin 2), (0 : Fin 2)) ∧
    finProdFinEquiv.symm (1 : Fin 4) = ((0 : Fin 2), (1 : Fin 2)) ∧
    finProdFinEquiv.symm (2 : Fin 4) = ((1 : Fin 2), (0 : Fin 2)) ∧
    finProdFinEquiv.symm (3 : Fin 4) = ((1 : Fin 2), (1 : Fin 2)) := by
  decide

/-- Explicit `4×4` characteristic polynomial expansion on `Fin 2 × Fin 2` for `nonXMat r s c`
via reindexing along `finProdFinEquiv : Fin 2 × Fin 2 ≃ Fin 4`. -/
private lemma nonXMat_charpoly_eq_det (r s c : Fin 3 → ℝ) :
    (nonXMat r s c).charpoly =
      (Matrix.reindex finProdFinEquiv finProdFinEquiv (nonXMat r s c)).charpoly :=
  (Matrix.charpoly_reindex finProdFinEquiv (nonXMat r s c)).symm

/-- Reindexed `4×4` determinant expansion for `charpoly` on `Fin 4`. -/
lemma charpoly_fin4_expand (A : Matrix (Fin 4) (Fin 4) ℂ) :
    A.charpoly =
      (Polynomial.X - Polynomial.C (A 0 0)) * (
        (Polynomial.X - Polynomial.C (A 1 1)) *
          ((Polynomial.X - Polynomial.C (A 2 2)) * (Polynomial.X - Polynomial.C (A 3 3)) -
            (-Polynomial.C (A 2 3)) * (-Polynomial.C (A 3 2))) -
        (-Polynomial.C (A 1 2)) *
          ((-Polynomial.C (A 2 1)) * (Polynomial.X - Polynomial.C (A 3 3)) -
            (-Polynomial.C (A 2 3)) * (-Polynomial.C (A 3 1))) +
        (-Polynomial.C (A 1 3)) *
          ((-Polynomial.C (A 2 1)) * (-Polynomial.C (A 3 2)) -
            (Polynomial.X - Polynomial.C (A 2 2)) * (-Polynomial.C (A 3 1)))) -
      (-Polynomial.C (A 0 1)) * (
        (-Polynomial.C (A 1 0)) *
          ((Polynomial.X - Polynomial.C (A 2 2)) * (Polynomial.X - Polynomial.C (A 3 3)) -
            (-Polynomial.C (A 2 3)) * (-Polynomial.C (A 3 2))) -
        (-Polynomial.C (A 1 2)) *
          ((-Polynomial.C (A 2 0)) * (Polynomial.X - Polynomial.C (A 3 3)) -
            (-Polynomial.C (A 2 3)) * (-Polynomial.C (A 3 0))) +
        (-Polynomial.C (A 1 3)) *
          ((-Polynomial.C (A 2 0)) * (-Polynomial.C (A 3 2)) -
            (Polynomial.X - Polynomial.C (A 2 2)) * (-Polynomial.C (A 3 0)))) +
      (-Polynomial.C (A 0 2)) * (
        (-Polynomial.C (A 1 0)) *
          ((-Polynomial.C (A 2 1)) * (Polynomial.X - Polynomial.C (A 3 3)) -
            (-Polynomial.C (A 2 3)) * (-Polynomial.C (A 3 1))) -
        (Polynomial.X - Polynomial.C (A 1 1)) *
          ((-Polynomial.C (A 2 0)) * (Polynomial.X - Polynomial.C (A 3 3)) -
            (-Polynomial.C (A 2 3)) * (-Polynomial.C (A 3 0))) +
        (-Polynomial.C (A 1 3)) *
          ((-Polynomial.C (A 2 0)) * (-Polynomial.C (A 3 1)) -
            (-Polynomial.C (A 2 1)) * (-Polynomial.C (A 3 0)))) -
      (-Polynomial.C (A 0 3)) * (
        (-Polynomial.C (A 1 0)) *
          ((-Polynomial.C (A 2 1)) * (-Polynomial.C (A 3 2)) -
            (Polynomial.X - Polynomial.C (A 2 2)) * (-Polynomial.C (A 3 1))) -
        (Polynomial.X - Polynomial.C (A 1 1)) *
          ((-Polynomial.C (A 2 0)) * (-Polynomial.C (A 3 2)) -
            (Polynomial.X - Polynomial.C (A 2 2)) * (-Polynomial.C (A 3 0))) +
        (-Polynomial.C (A 1 2)) *
          ((-Polynomial.C (A 2 0)) * (-Polynomial.C (A 3 1)) -
            (-Polynomial.C (A 2 1)) * (-Polynomial.C (A 3 0)))) := by
  unfold Matrix.charpoly
  rw [Matrix.det_succ_row_zero]
  simp only [Fin.sum_univ_four, Matrix.det_fin_three, Matrix.submatrix_apply,
    Matrix.charmatrix_apply, Matrix.diagonal_apply, Fin.succ_zero_eq_one, Fin.succ_one_eq_two]
  norm_num [Fin.succAbove]
  ring

/-- Rank-1 projective measurement `{B_0, B_1}` on qubit `B` parameterized by unit Bloch vector
`z = (z₀, z₁, z₂)` (`|z|² = 1`), equivalent to `B_k = V |k⟩⟨k| V†` in Eq. (2.6). -/
noncomputable def blochProjPOVM (z : Fin 3 → ℝ) (hz : vecNormSq z = 1) : POVM (Fin 2) (Fin 2) where
  mats k :=
    let sgn : ℝ := if k = 0 then 1 else -1
    let v : Fin 3 → ℝ := fun i => sgn * z i
    ⟨blochQubitMat v, by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
      ext i j
      fin_cases i <;> fin_cases j <;> (simp [blochQubitMat, Complex.ext_iff]; try ring)⟩
  nonneg k := by
    rw [HermitianMat.zero_le_iff]
    let sgn : ℝ := if k = 0 then 1 else -1
    have hsgn : sgn ^ 2 = 1 := by fin_cases k <;> norm_num [sgn]
    let v : Fin 3 → ℝ := fun i => sgn * z i
    have hv : vecNormSq v = 1 := by
      unfold vecNormSq
      dsimp only [v]
      have h : (sgn * z 0) ^ 2 + (sgn * z 1) ^ 2 + (sgn * z 2) ^ 2 =
          sgn ^ 2 * (z 0 ^ 2 + z 1 ^ 2 + z 2 ^ 2) := by ring
      rw [h, hsgn, one_mul]
      exact hz
    have hH : (blochQubitMat v).IsHermitian := by
      ext i j; fin_cases i <;> fin_cases j <;> (simp [blochQubitMat, Complex.ext_iff]; try ring)
    change (blochQubitMat v).PosSemidef
    rw [hH.posSemidef_iff_eigenvalues_nonneg]
    have htr : (blochQubitMat v).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, blochQubitMat,
        Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Complex.ext
      · simp; ring
      · simp
    have hdet : (blochQubitMat v).det = 0 := by
      rw [blochQubitMat, Matrix.det_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      apply Complex.ext
      · simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_re]
        unfold vecNormSq at hv; linarith
      · simp only [Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
          Complex.zero_im]
        ring
    have hsum : hH.eigenvalues 0 + hH.eigenvalues 1 = 1 := by
      have h1 := hH.sum_eigenvalues_eq_trace
      rw [Fin.sum_univ_two, htr] at h1
      have h1' : ((hH.eigenvalues 0 + hH.eigenvalues 1 : ℝ) : ℂ) = 1 := by
        simpa [Complex.ofReal_add] using h1
      exact_mod_cast h1'
    have hprod : hH.eigenvalues 0 * hH.eigenvalues 1 = 0 := by
      have h2 := hH.det_eq_prod_eigenvalues
      rw [Fin.prod_univ_two, hdet] at h2
      have h2' : ((hH.eigenvalues 0 * hH.eigenvalues 1 : ℝ) : ℂ) = 0 := by
        simpa [Complex.ofReal_mul] using h2.symm
      exact_mod_cast h2'
    intro i
    fin_cases i
    · change 0 ≤ hH.eigenvalues 0
      rcases mul_eq_zero.mp hprod with h0 | h1 <;> linarith
    · change 0 ≤ hH.eigenvalues 1
      rcases mul_eq_zero.mp hprod with h0 | h1 <;> linarith
  normalized := by
    apply Subtype.ext
    ext i j
    rw [AddSubmonoidClass.coe_finsetSum, Fin.sum_univ_two, Matrix.add_apply]
    fin_cases i <;> fin_cases j <;>
      (simp [blochQubitMat]; try (apply Complex.ext <;> simp <;> ring))

lemma blochProjPOVM_mats_zero (z : Fin 3 → ℝ) (hz : vecNormSq z = 1) :
    ((blochProjPOVM z hz).mats 0).mat = ((1 : ℝ) : ℂ) • blochQubitMat z := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [HermitianMat.mat, blochProjPOVM, blochQubitMat])

lemma blochProjPOVM_mats_one (z : Fin 3 → ℝ) (hz : vecNormSq z = 1) :
    ((blochProjPOVM z hz).mats 1).mat = ((1 : ℝ) : ℂ) • blochQubitMat (fun i => -z i) := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [HermitianMat.mat, blochProjPOVM, blochQubitMat]

/-- The measurement functional `G(z)` of Eq. (2.11) for general `(r, s, c)` and unit vector `z`:
`G(z) = -H_{ε=0}(s·z) + (1/2) H_{ε=s·z}(|r + C z|) + (1/2) H_{ε=-s·z}(|r - C z|)`
where `(C z)_i = c_i z_i`. -/
noncomputable def GFunc (r s c z : Fin 3 → ℝ) : ℝ :=
  -HEps 0 (vecDot s z) +
    (1 / 2) * HEps (vecDot s z) (vecNorm (fun i => r i + c i * z i)) +
    (1 / 2) * HEps (-vecDot s z) (vecNorm (fun i => r i - c i * z i))

/-- General Bloch decomposition of any `2×2` PSD matrix `E` on qubit `B`:
`E = (α / 2)(I + w · σ)` with `α = Tr(E) ≥ 0` and `|w|² ≤ 1` (for `α > 0`). -/
lemma qubit_psd_bloch_decomp (E : HermitianMat (Fin 2) ℂ) (hE : 0 ≤ E) :
    ∃ (α : ℝ) (w : Fin 3 → ℝ),
      0 ≤ α ∧ vecNormSq w ≤ 1 ∧
      E.mat = (α : ℂ) • blochQubitMat w := by
  have hpsd : E.mat.PosSemidef := HermitianMat.zero_le_iff.mp hE
  have hH : E.mat.IsHermitian := E.H
  have ha_im : (E.mat 0 0).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 0) 0)
  have hd_im : (E.mat 1 1).im = 0 :=
    Complex.conj_eq_iff_im.mp (by simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hH 1) 1)
  have h10 : E.mat 1 0 = starRingEnd ℂ (E.mat 0 1) := by
    have := congrFun (congrFun hH 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have ha_nn : 0 ≤ (E.mat 0 0).re := by
    have h0 := hpsd.diag_nonneg (i := 0)
    exact (Complex.nonneg_iff.mp h0).1
  have hd_nn : 0 ≤ (E.mat 1 1).re := by
    have h1 := hpsd.diag_nonneg (i := 1)
    exact (Complex.nonneg_iff.mp h1).1
  let α : ℝ := (E.mat 0 0).re + (E.mat 1 1).re
  have hα : 0 ≤ α := add_nonneg ha_nn hd_nn
  by_cases hα0 : α = 0
  · have ha0 : (E.mat 0 0).re = 0 := by linarith
    have hd0 : (E.mat 1 1).re = 0 := by linarith
    have hdet_nn : 0 ≤ E.mat.det.re := (Complex.nonneg_iff.mp hpsd.det_nonneg).1
    rw [Matrix.det_fin_two, h10] at hdet_nn
    simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ha0, hd0, ha_im, hd_im] at hdet_nn
    have hb_re : (E.mat 0 1).re = 0 := by
      nlinarith [sq_nonneg (E.mat 0 1).re, sq_nonneg (E.mat 0 1).im]
    have hb_im : (E.mat 0 1).im = 0 := by
      nlinarith [sq_nonneg (E.mat 0 1).re, sq_nonneg (E.mat 0 1).im]
    refine ⟨0, 0, le_refl 0, by unfold vecNormSq; norm_num, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, zero_smul, Matrix.zero_apply, Complex.ofReal_zero]
      exact Complex.ext ha0 ha_im
    · simp only [Fin.zero_eta, Fin.mk_one, zero_smul, Matrix.zero_apply, Complex.ofReal_zero]
      exact Complex.ext hb_re hb_im
    · simp only [Fin.zero_eta, Fin.mk_one, zero_smul, Matrix.zero_apply, Complex.ofReal_zero]
      exact Complex.ext (by rw [h10, Complex.conj_re]; exact hb_re)
        (by rw [h10, Complex.conj_im, hb_im]; simp)
    · simp only [Fin.mk_one, zero_smul, Matrix.zero_apply, Complex.ofReal_zero]
      exact Complex.ext hd0 hd_im
  · have hα_pos : 0 < α := lt_of_le_of_ne hα (Ne.symm hα0)
    let w : Fin 3 → ℝ := fun k => match k with
      | 0 => 2 * (E.mat 0 1).re / α
      | 1 => -2 * (E.mat 0 1).im / α
      | 2 => ((E.mat 0 0).re - (E.mat 1 1).re) / α
    have hdet_nn : 0 ≤ E.mat.det.re := (Complex.nonneg_iff.mp hpsd.det_nonneg).1
    rw [Matrix.det_fin_two, h10] at hdet_nn
    simp only [Complex.sub_re, Complex.mul_re, Complex.conj_re, Complex.conj_im,
      ha_im, hd_im] at hdet_nn
    have hw : vecNormSq w ≤ 1 := by
      unfold vecNormSq
      dsimp only [w]
      have hα2 : 0 < α ^ 2 := sq_pos_of_pos hα_pos
      rw [show (2 * (E.mat 0 1).re / α) ^ 2 + (-2 * (E.mat 0 1).im / α) ^ 2 +
            (((E.mat 0 0).re - (E.mat 1 1).re) / α) ^ 2 =
            (4 * (E.mat 0 1).re ^ 2 + 4 * (E.mat 0 1).im ^ 2 +
              ((E.mat 0 0).re - (E.mat 1 1).re) ^ 2) / α ^ 2 by ring]
      rw [div_le_one hα2]
      dsimp only [α]
      nlinarith
    have hα_ne : (E.mat 0 0).re + (E.mat 1 1).re ≠ 0 := hα_pos.ne'
    refine ⟨α, w, hα, hw, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j
    · simp only [Fin.zero_eta, Matrix.smul_apply, smul_eq_mul, blochQubitMat,
        Matrix.cons_val_zero, w]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        dsimp only [α]; field_simp [hα_ne]; ring
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, ha_im]
        ring
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, blochQubitMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, w]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        field_simp [hα_pos.ne']
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
        field_simp [hα_pos.ne']
    · simp only [Fin.zero_eta, Fin.mk_one, Matrix.smul_apply, smul_eq_mul, blochQubitMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, w]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
          h10, Complex.conj_re]
        field_simp [hα_pos.ne']
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
          h10, Complex.conj_im]
        field_simp [hα_pos.ne']
    · simp only [Fin.mk_one, Matrix.smul_apply, smul_eq_mul, blochQubitMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, w]
      apply Complex.ext
      · simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
        dsimp only [α]; field_simp [hα_ne]; ring
      · simp only [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, hd_im]
        ring

/-- Shared normalization identities for any Bloch-decomposed qubit POVM `Λ`:
`∑ x, α_x / 2 = 1` and `∀ i : Fin 3, ∑ x, (α_x / 2) * w_x i = 0`. -/
lemma povm_bloch_sum_eq {X : Type} [Fintype X] (Λ : POVM X (Fin 2))
    (α : X → ℝ) (w : X → Fin 3 → ℝ)
    (hE : ∀ x, (Λ.mats x).mat = (α x : ℂ) • blochQubitMat (w x)) :
    (∑ x : X, α x / 2 = 1) ∧ (∀ i : Fin 3, ∑ x : X, (α x / 2) * w x i = 0) := by
  have hnorm : ∑ x : X, (Λ.mats x).mat = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    have h1 := congrArg (fun H : HermitianMat (Fin 2) ℂ => (H : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ)).1) Λ.normalized
    change Subtype.val (∑ x : X, (Λ.mats x : selfAdjoint (Matrix (Fin 2) (Fin 2) ℂ))) = 1 at h1
    rw [AddSubmonoidClass.coe_finsetSum] at h1
    exact h1
  have hsum_α : ∑ x : X, α x / 2 = 1 := by
    have htr := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M.trace.re) hnorm
    rw [Matrix.trace_sum, Complex.re_sum] at htr
    have htr1 : (1 : Matrix (Fin 2) (Fin 2) ℂ).trace.re = 2 := by
      simp [Matrix.trace]
    rw [htr1] at htr
    have htr_x : ∀ x : X, ((Λ.mats x).mat).trace.re = α x := by
      intro x
      rw [hE x]
      simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two, Matrix.smul_apply, smul_eq_mul,
        blochQubitMat, Matrix.cons_val_zero, Matrix.cons_val_one,
        Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      ring
    simp only [htr_x] at htr
    rw [← Finset.sum_div]
    linarith
  have hsum_w : ∀ i : Fin 3, ∑ x : X, (α x / 2) * w x i = 0 := by
    have hent : ∀ a b : Fin 2, ∑ x : X, (Λ.mats x).mat a b = (1 : Matrix (Fin 2) (Fin 2) ℂ) a b := by
      intro a b
      have := congrFun (congrFun hnorm a) b
      simpa only [Matrix.sum_apply] using this
    have h00 := congrArg Complex.re (hent 0 0)
    have h11 := congrArg Complex.re (hent 1 1)
    have h01r := congrArg Complex.re (hent 0 1)
    have h01i := congrArg Complex.im (hent 0 1)
    simp only [hE, Complex.re_sum, Complex.im_sum, Matrix.smul_apply, smul_eq_mul,
      blochQubitMat, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.one_apply, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, add_zero, Complex.one_re, Complex.zero_re, Complex.zero_im,
      ↓reduceIte, Fin.reduceEq] at h00 h11 h01r h01i
    intro i
    fin_cases i
    · change ∑ x : X, (α x / 2) * w x 0 = 0
      simpa only [show ∀ x, α x * (w x 0 / 2) = (α x / 2) * w x 0 by intro x; ring] using h01r
    · change ∑ x : X, (α x / 2) * w x 1 = 0
      have h2 : -(∑ x : X, (α x / 2) * w x 1) = 0 := by
        rw [← Finset.sum_neg_distrib]
        simpa only [show ∀ x, α x * (-w x 1 / 2) = -((α x / 2) * w x 1) by intro x; ring] using h01i
      linarith
    · change ∑ x : X, (α x / 2) * w x 2 = 0
      have hsub : ∑ x : X, (α x * ((1 + w x 2) / 2) - α x * ((1 - w x 2) / 2)) = 0 := by
        rw [Finset.sum_sub_distrib, h00, h11, sub_self]
      have h3 : 2 * ∑ x : X, (α x / 2) * w x 2 = 0 := by
        rw [Finset.mul_sum]
        simpa only [show ∀ x, α x * ((1 + w x 2) / 2) - α x * ((1 - w x 2) / 2) =
          2 * ((α x / 2) * w x 2) by intro x; ring] using hsub
      linarith
  exact ⟨hsum_α, hsum_w⟩

/-- Exact unnormalized post-measurement matrix `Tr_B((I ⊗ E) ρ)` and outcome probability
for any Bloch-decomposed effect `E = α · blochQubitMat w` acting on `nonXState r s c`. -/
lemma nonXState_unnormPostMat_of_bloch (r s c : Fin 3 → ℝ) (hpsd : (nonXMat r s c).PosSemidef)
    (E : HermitianMat (Fin 2) ℂ) (α : ℝ) (w : Fin 3 → ℝ)
    (hE : E.mat = (α : ℂ) • blochQubitMat w) :
    let ρ := nonXState r s c hpsd
    let p : ℝ := α * (1 + vecDot s w) / 2
    let v : Fin 3 → ℝ := fun i => r i + c i * w i
    unnormPostMat ρ E =
      ![![(((α / 2) * (1 + vecDot s w + v 2) / 2 : ℝ) : ℂ),
          ⟨(α / 2) * v 0 / 2, -(α / 2) * v 1 / 2⟩],
        ![⟨(α / 2) * v 0 / 2, (α / 2) * v 1 / 2⟩,
          (((α / 2) * (1 + vecDot s w - v 2) / 2 : ℝ) : ℂ)]] ∧
    (unnormPostMat ρ E).trace = (p : ℂ) := by
  intro ρ p v
  have hmat : unnormPostMat ρ E =
      ![![(((α / 2) * (1 + vecDot s w + v 2) / 2 : ℝ) : ℂ),
          ⟨(α / 2) * v 0 / 2, -(α / 2) * v 1 / 2⟩],
        ![⟨(α / 2) * v 0 / 2, (α / 2) * v 1 / 2⟩,
          (((α / 2) * (1 + vecDot s w - v 2) / 2 : ℝ) : ℂ)]] := by
    ext a₁ a₂
    rw [unnormPostMat_apply]
    change ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, nonXMat r s c (a₁, b₁) (a₂, b₂) * E.mat b₂ b₁ = _
    rw [hE]
    fin_cases a₁ <;> fin_cases a₂ <;>
      (simp only [Fin.sum_univ_two, nonXMat, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
        blochQubitMat, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        vecDot, v]
       apply Complex.ext <;> simp <;> ring)
  refine ⟨hmat, ?_⟩
  rw [hmat]
  simp only [Matrix.trace, Matrix.diag, Fin.sum_univ_two,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  apply Complex.ext
  · simp [p]; ring
  · simp

/-- Exact per-effect conditional entropy term `p · S_bit(ρ_E)` for any local PSD effect
`E = α · blochQubitMat w` (`α ≥ 0, |w|² ≤ 1`) on qubit `B`:
`p · S_bit(ρ_E) = (α / 2) * (1 + s·w + (1 + s·w) log₂(1 + s·w) - H_{s·w}(|r + C w|))`. -/
lemma nonXState_effect_condEnt_exact {X : Type} [Fintype X] [DecidableEq X]
    (r s c : Fin 3 → ℝ) (hpsd : (nonXMat r s c).PosSemidef)
    (Λ : POVM X (Fin 2)) (x : X) (α : ℝ) (w : Fin 3 → ℝ)
    (hα : 0 ≤ α) (hE : (Λ.mats x).mat = (α : ℂ) • blochQubitMat w) :
    let ρ := nonXState r s c hpsd
    let u := vecDot s w
    let v : Fin 3 → ℝ := fun i => r i + c i * w i
    (povmOutcomeProb ρ Λ x : ℝ) = α * (1 + u) / 2 ∧
    (0 < α → 0 ≤ 1 + u ∧ vecNorm v ≤ 1 + u) ∧
    ((povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x)) / Real.log 2 =
      (α / 2) * ((1 + u) + (1 + u) * Real.logb 2 (1 + u) - HEps u (vecNorm v)) := by
  intro ρ u v
  obtain ⟨hmat, htr⟩ := nonXState_unnormPostMat_of_bloch r s c hpsd (Λ.mats x) α w hE
  have hp_eq : (povmOutcomeProb ρ Λ x : ℝ) = α * (1 + u) / 2 := by
    have htrC : (unnormPostMat ρ (Λ.mats x)).trace = ((povmOutcomeProb ρ Λ x : ℝ) : ℂ) := by
      unfold unnormPostMat
      rw [Matrix.traceRight_trace, Matrix.trace_mul_one_kron_right, Matrix.trace_mul_comm]
      exact (HermitianMat.inner_eq_trace_rc (𝕜 := ℂ) (Λ.mats x) ρ.traceLeft.M).symm
    exact Complex.ofReal_injective (htrC.symm.trans htr)
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hpsd_unnorm : (unnormPostMat ρ (Λ.mats x)).PosSemidef := by
    have hsub : unnormPostMat ρ (Λ.mats x) =
        (qcState ρ Λ).m.submatrix (fun a => (a, x)) (fun a => (a, x)) := by
      ext a₁ a₂
      simp [Matrix.submatrix_apply, qcState_m_apply]
    rw [hsub]
    exact (qcState ρ Λ).psd.submatrix (fun a => (a, x))
  have hbounds : 0 < α → 0 ≤ 1 + u ∧ vecNorm v ≤ 1 + u := by
    intro hαp
    have htr_nn : 0 ≤ (unnormPostMat ρ (Λ.mats x)).trace.re := by
      have := hpsd_unnorm.trace_nonneg
      exact (Complex.nonneg_iff.mp this).1
    rw [htr, Complex.ofReal_re] at htr_nn
    have h1u : 0 ≤ 1 + u := by nlinarith
    have hdet_nn : 0 ≤ (unnormPostMat ρ (Λ.mats x)).det.re :=
      (Complex.nonneg_iff.mp hpsd_unnorm.det_nonneg).1
    rw [hmat, Matrix.det_fin_two] at hdet_nn
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im] at hdet_nn
    have hsq : vecNormSq v ≤ (1 + u) ^ 2 := by
      unfold vecNormSq
      have hα2 : 0 < (α / 4) ^ 2 := by positivity
      have hrew : (α / 2) * (1 + vecDot s w + (r 2 + c 2 * w 2)) / 2 *
            ((α / 2) * (1 + vecDot s w - (r 2 + c 2 * w 2)) / 2) - 0 * 0 -
          ((α / 2) * (r 0 + c 0 * w 0) / 2 * ((α / 2) * (r 0 + c 0 * w 0) / 2) -
            -(α / 2) * (r 1 + c 1 * w 1) / 2 * ((α / 2) * (r 1 + c 1 * w 1) / 2)) =
          (α / 4) ^ 2 * ((1 + u) ^ 2 - (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2)) := by
        dsimp only [u, v]; ring
      rw [hrew] at hdet_nn
      nlinarith
    exact ⟨h1u, by unfold vecNorm; exact Real.sqrt_le_iff.mpr ⟨h1u, hsq⟩⟩
  refine ⟨hp_eq, hbounds, ?_⟩
  by_cases hp0 : α * (1 + u) / 2 = 0
  · rw [hp_eq, hp0, zero_mul, zero_div]
    rcases mul_eq_zero.mp (by linarith : α * (1 + u) = 0) with hα0 | h1u0
    · simp [hα0]
    · rcases eq_or_lt_of_le hα with hα0 | hαp
      · simp [← hα0]
      · have hvn : vecNorm v = 0 := le_antisymm (by linarith [(hbounds hαp).2]) (Real.sqrt_nonneg _)
        rw [h1u0, hvn]
        unfold HEps Real.negMulLog Real.logb
        have h1 : 1 + u + 0 = 0 := by linarith
        have h2 : 1 + u - 0 = 0 := by linarith
        rw [h1, h2]
        simp
  · have hαp : 0 < α := by
      rcases eq_or_lt_of_le hα with h0 | hp
      · exfalso; apply hp0; simp [← h0]
      · exact hp
    obtain ⟨h1u_nn, hvn_le⟩ := hbounds hαp
    have h1u_pos : 0 < 1 + u := by
      rcases eq_or_lt_of_le h1u_nn with h0 | hp
      · exfalso; apply hp0; simp [← h0]
      · exact hp
    have hp_pos : 0 < (povmOutcomeProb ρ Λ x : ℝ) := by rw [hp_eq]; positivity
    have hpost_det : (postState ρ Λ x).m.det.re = (1 - (vecNorm v / (1 + u)) ^ 2) / 4 := by
      have hm_post : (postState ρ Λ x).m =
          (((povmOutcomeProb ρ Λ x : ℝ)⁻¹ : ℝ) : ℂ) • unnormPostMat ρ (Λ.mats x) := by
        ext i j
        simp only [MState.m, postState, hp_pos.ne', ↓reduceDIte, HermitianMat.mat,
          Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
      rw [hm_post, hmat, Matrix.det_smul, Fintype.card_fin, Matrix.det_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, ← Complex.ofReal_pow,
        Complex.mul_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im,
        zero_mul, sub_zero]
      rw [hp_eq, vecNorm, div_pow, Real.sq_sqrt (by unfold vecNormSq; positivity)]
      unfold vecNormSq
      have h1u_ne : 1 + vecDot s w ≠ 0 := h1u_pos.ne'
      dsimp only [u, v]
      field_simp [hαp.ne', h1u_ne]
      ring
    have hS_post := Sᵥₙ_fin2_eq_binEntNat_of_det (postState ρ Λ x) hpost_det
    have hv_div_le : vecNorm v / (1 + u) ≤ 1 := (div_le_one h1u_pos).mpr hvn_le
    have hv_div_nn : 0 ≤ vecNorm v / (1 + u) := div_nonneg (Real.sqrt_nonneg _) h1u_pos.le
    have hS_bit := binEntNat_div_log2_eq_one_sub_HEps (vecNorm v / (1 + u))
      (by linarith) hv_div_le
    rw [mul_div_assoc, hS_post, hS_bit, hp_eq]
    have hscale : ∀ r : ℝ, 0 ≤ r → r ≤ 1 + u →
        (1 + u) * HEps 0 (r / (1 + u)) = HEps u r - (1 + u) * Real.logb 2 (1 + u) := by
      intro r hr0 hr1
      unfold HEps Real.negMulLog Real.logb
      have harg1 : 1 + 0 + r / (1 + u) = (1 + u + r) / (1 + u) := by
        field_simp [h1u_pos.ne']; ring
      have harg2 : 1 + 0 - r / (1 + u) = (1 + u - r) / (1 + u) := by
        field_simp [h1u_pos.ne']; ring
      rw [harg1, harg2]
      have hterm : ∀ a : ℝ, 0 ≤ a →
          (a / (1 + u)) * Real.log (a / (1 + u)) =
            (a * Real.log a - a * Real.log (1 + u)) / (1 + u) := by
        intro a ha
        by_cases ha0 : a = 0
        · simp [ha0]
        · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
          rw [Real.log_div hap.ne' h1u_pos.ne']
          ring
      have h1_eq : -((1 + u + r) / (1 + u)) * Real.log ((1 + u + r) / (1 + u)) =
          -((1 + u + r) / (1 + u) * Real.log ((1 + u + r) / (1 + u))) := by ring
      have h2_eq : -((1 + u - r) / (1 + u)) * Real.log ((1 + u - r) / (1 + u)) =
          -((1 + u - r) / (1 + u) * Real.log ((1 + u - r) / (1 + u))) := by ring
      rw [h1_eq, h2_eq, hterm (1 + u + r) (by linarith), hterm (1 + u - r) (by linarith)]
      field_simp [h1u_pos.ne', hlog2]
      ring
    have hsc := hscale (vecNorm v) (Real.sqrt_nonneg _) hvn_le
    have hlin : α * (1 + u) / 2 * (1 - HEps 0 (vecNorm v / (1 + u))) =
        (α / 2) * ((1 + u) - (1 + u) * HEps 0 (vecNorm v / (1 + u))) := by ring
    rw [hlin, hsc]
    ring

/-- **Eqs. (2.6)–(2.12) (final line)**: For any unit Bloch vector `z` (`|z|² = 1`), the
projective measurement `blochProjPOVM z hz` on qubit `B` achieves exact Holevo information
`povmHolevo ρ (blochProjPOVM z hz) / ln 2 = -H_{ε=0}(|r|) + G(z)`. -/
theorem nonXState_projMeas_exact (r s c z : Fin 3 → ℝ)
    (hpsd : (nonXMat r s c).PosSemidef) (hz : vecNormSq z = 1) :
    let ρ := nonXState r s c hpsd
    povmHolevo ρ (blochProjPOVM z hz) / Real.log 2 = -HEps 0 (vecNorm r) + GFunc r s c z := by
  intro ρ
  obtain ⟨_, _, _, _, hSR, _, _⟩ := nonXState_marginals_and_mutualInfo r s c hpsd
  have h0 := nonXState_effect_condEnt_exact r s c hpsd (blochProjPOVM z hz) 0 1 z (by norm_num)
    (blochProjPOVM_mats_zero z hz)
  have h1 := nonXState_effect_condEnt_exact r s c hpsd (blochProjPOVM z hz) 1 1 (fun i => -z i)
    (by norm_num) (blochProjPOVM_mats_one z hz)
  have hdot_neg : vecDot s (fun i => -z i) = -vecDot s z := by unfold vecDot; ring
  have hv_neg : (fun i => r i + c i * -z i) = (fun i => r i - c i * z i) := by ext i; ring
  have h0_eq := h0.2.2
  have h1_eq := h1.2.2
  rw [hdot_neg, hv_neg] at h1_eq
  unfold povmHolevo
  rw [sub_div, Fin.sum_univ_two, add_div]
  change S_bit ρ.traceRight - _ = _
  rw [hSR, h0_eq, h1_eq]
  unfold GFunc
  have hH0_sz : HEps 0 (vecDot s z) =
      (1 / 2) * (1 + vecDot s z) * Real.logb 2 (1 + vecDot s z) +
      (1 / 2) * (1 - vecDot s z) * Real.logb 2 (1 - vecDot s z) := by
    rw [HEps_eq_logb]; ring
  rw [hH0_sz]
  ring

/-- **Confirmed typographical erratum `e005` (Sec. 2, Eq. (2.12), p. 4)**:
Eq. (2.12) writes `C(ρ) = S(ρ^a) - sup {∑ p_k S(ρ_k)}` instead of `S(ρ^a) - inf {∑ p_k S(ρ_k)}`.
On the maximally correlated classical state `r = s = 0, c = (0, 0, 1)` (`ρ = (|00⟩⟨00| + |11⟩⟨11|)/2`),
the `z`-basis measurement has `∑ p_k S(ρ_k) = 0` (`inf = 0`, giving true `C(ρ) = 1`), while the
`x`-basis measurement has `∑ p_k S(ρ_k) = 1` (`sup = 1`, giving `S(ρ^a) - sup = 0 ≠ 1`). -/
theorem erratum_eq212_sup_typo :
    let r : Fin 3 → ℝ := 0
    let s : Fin 3 → ℝ := 0
    let c : Fin 3 → ℝ := ![0, 0, 1]
    ∃ hpsd : (nonXMat r s c).PosSemidef,
      let ρ := nonXState r s c hpsd
      let ez : Fin 3 → ℝ := ![0, 0, 1]
      let ex : Fin 3 → ℝ := ![1, 0, 0]
      (∑ k : Fin 2, (povmOutcomeProb ρ (blochProjPOVM ez (by dsimp only [ez]; unfold vecNormSq; norm_num)) k : ℝ) *
        Sᵥₙ (postState ρ (blochProjPOVM ez (by dsimp only [ez]; unfold vecNormSq; norm_num)) k)) / Real.log 2 = 0 ∧
      (∑ k : Fin 2, (povmOutcomeProb ρ (blochProjPOVM ex (by dsimp only [ex]; unfold vecNormSq; norm_num)) k : ℝ) *
        Sᵥₙ (postState ρ (blochProjPOVM ex (by dsimp only [ex]; unfold vecNormSq; norm_num)) k)) / Real.log 2 = 1 ∧
      S_bit ρ.traceRight - 0 = 1 ∧ S_bit ρ.traceRight - 1 = 0 := by
  intro r s c
  have hpsd : (nonXMat r s c).PosSemidef := by
    have hdiag : nonXMat r s c = Matrix.diagonal (fun ab : Fin 2 × Fin 2 =>
        if ab = (0, 0) ∨ ab = (1, 1) then ((1 / 2 : ℝ) : ℂ) else 0) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        (simp only [nonXMat, Matrix.of_apply, Matrix.diagonal_apply, r, s, c, Pi.zero_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two];
         apply Complex.ext
         · simp; try norm_num
         · simp)
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    rintro ⟨a, b⟩
    fin_cases a <;> fin_cases b <;> simp
  refine ⟨hpsd, ?_⟩
  intro ρ ez ex
  obtain ⟨_, _, _, _, hSR, _, _⟩ := nonXState_marginals_and_mutualInfo r s c hpsd
  have hr0 : vecNorm r = 0 := by unfold vecNorm vecNormSq; simp [r]
  rw [hr0, HEps_zero_zero, sub_zero] at hSR
  have hprojZ := nonXState_projMeas_exact r s c ez hpsd (by dsimp only [ez]; unfold vecNormSq; norm_num)
  have hprojX := nonXState_projMeas_exact r s c ex hpsd (by dsimp only [ex]; unfold vecNormSq; norm_num)
  have hGZ : GFunc r s c ez = 1 := by
    unfold GFunc
    have hsz : vecDot s ez = 0 := by unfold vecDot; simp [s]
    have hvp : vecNorm (fun i => r i + c i * ez i) = 1 := by
      unfold vecNorm vecNormSq; simp [r, c, ez]
    have hvm : vecNorm (fun i => r i - c i * ez i) = 1 := by
      unfold vecNorm vecNormSq; simp [r, c, ez]
    rw [hsz, hvp, hvm, neg_zero, HEps_zero_zero, HEps_zero_one]
    ring
  have hGX : GFunc r s c ex = 0 := by
    unfold GFunc
    have hsz : vecDot s ex = 0 := by unfold vecDot; simp [s]
    have hvp : vecNorm (fun i => r i + c i * ex i) = 0 := by
      unfold vecNorm vecNormSq; simp [r, c, ex]
    have hvm : vecNorm (fun i => r i - c i * ex i) = 0 := by
      unfold vecNorm vecNormSq; simp [r, c, ex]
    rw [hsz, hvp, hvm, neg_zero, HEps_zero_zero]
    ring
  dsimp only at hprojZ hprojX
  rw [hr0, HEps_zero_zero, hGZ] at hprojZ
  rw [hr0, HEps_zero_zero, hGX] at hprojX
  unfold povmHolevo at hprojZ hprojX
  rw [sub_div] at hprojZ hprojX
  change S_bit ρ.traceRight - _ = _ at hprojZ hprojX
  rw [hSR] at hprojZ hprojX ⊢
  refine ⟨by linarith, by linarith, by norm_num, by norm_num⟩

/-! ### Section 2: Convexity of `H_0(√t)`, Lemma 2.2, and Theorem 2.1 (Eqs. (2.13)–(2.21)) -/

private lemma hasDerivAt_negMulLog {a : ℝ} (ha : a ≠ 0) :
    HasDerivAt Real.negMulLog (-(Real.log a + 1)) a := by
  have h := ((hasDerivAt_id' a).fun_neg).fun_mul (Real.hasDerivAt_log ha)
  convert h using 1
  · ext x; simp [Real.negMulLog]
  · field_simp [ha]; ring

private lemma hasDerivAt_sqrt_pos {t : ℝ} (ht : 0 < t) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt t)) t := by
  have hr := Real.hasDerivAt_rpow_const (x := t) (p := (1 / 2 : ℝ)) (Or.inl ht.ne')
  have hfun : (fun x : ℝ => x ^ (1 / 2 : ℝ)) = Real.sqrt := by
    ext x; exact (Real.sqrt_eq_rpow x).symm
  rw [hfun] at hr
  convert hr using 1
  have hpow : t ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt t)⁻¹ := by
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg ht.le, ← Real.sqrt_eq_rpow]
  rw [hpow]
  field_simp [(Real.sqrt_pos.mpr ht).ne']

/-- Elementary inequality `log((1 + u)/(1 - u)) < 2 u / (1 - u²)` for `u ∈ (0, 1)`. -/
private lemma log_div_lt_two_mul_div (u : ℝ) (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) < 2 * u / (1 - u ^ 2) := by
  let f : ℝ → ℝ := fun x => 2 * x / (1 - x ^ 2) - Real.log ((1 + x) / (1 - x))
  have hf0 : f 0 = 0 := by simp [f]
  have hf_deriv : ∀ x ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (4 * x ^ 2 / (1 - x ^ 2) ^ 2) x := by
    intro x hx
    have h1x : 0 < 1 - x := by linarith [hx.2]
    have h1px : 0 < 1 + x := by linarith [hx.1]
    have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have hd1 : HasDerivAt (fun t => 2 * t / (1 - t ^ 2))
        ((2 * (1 - x ^ 2) - 2 * x * (-2 * x)) / (1 - x ^ 2) ^ 2) x := by
      have ha : HasDerivAt (fun t => (2 : ℝ) * t) 2 x := by
        simpa using (hasDerivAt_id' x).const_mul (2 : ℝ)
      have hb : HasDerivAt (fun t => 1 - t ^ 2) (-2 * x) x := by
        have := (hasDerivAt_const x (1 : ℝ)).fun_sub ((hasDerivAt_id' x).pow 2)
        convert this using 1; ring
      exact ha.fun_div hb hden.ne'
    have hd2 : HasDerivAt (fun t => Real.log ((1 + t) / (1 - t)))
        (2 / (1 - x ^ 2)) x := by
      have hq : HasDerivAt (fun t => (1 + t) / (1 - t))
          (((0 + 1) * (1 - x) - (1 + x) * (0 - 1)) / (1 - x) ^ 2) x :=
        ((hasDerivAt_const x (1 : ℝ)).fun_add (hasDerivAt_id' x)).fun_div
          ((hasDerivAt_const x (1 : ℝ)).fun_sub (hasDerivAt_id' x)) h1x.ne'
      have hlog := hq.log (div_pos h1px h1x).ne'
      convert hlog using 1
      field_simp [h1x.ne', h1px.ne', hden.ne']
      ring
    convert hd1.fun_sub hd2 using 1
    field_simp [hden.ne']
    ring
  have hmono : StrictMonoOn f (Set.Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1)
    · intro x hx
      exact (hf_deriv x hx).continuousAt.continuousWithinAt
    · intro x hx
      rw [interior_Ico] at hx
      rw [(hf_deriv x ⟨hx.1.le, hx.2⟩).deriv]
      have hx0 : 0 < x := hx.1
      have hden : 0 < 1 - x ^ 2 := by nlinarith [hx.1, hx.2]
      positivity
  have hlt := hmono (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1) ⟨hu0.le, hu1⟩ hu0
  rw [hf0] at hlt
  dsimp only [f] at hlt
  linarith

/-- Core analytical lemma (underlying Lemma 2.2, Theorem 2.1, and Theorem 2.4):
`t ↦ H_{ε=0}(√t)` is continuous, strictly increasing, and convex on `[0, 1]`. -/
theorem HEps0_sqrt_strictMono_and_convex :
    StrictMonoOn (fun t => HEps 0 (Real.sqrt t)) (Set.Icc 0 1) ∧
    ConvexOn ℝ (Set.Icc 0 1) (fun t => HEps 0 (Real.sqrt t)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hcont : ContinuousOn (fun t => HEps 0 (Real.sqrt t)) (Set.Icc 0 1) := by
    unfold HEps
    have h1 : Continuous (fun t : ℝ => Real.negMulLog (1 + 0 + Real.sqrt t)) :=
      Real.continuous_negMulLog.comp (continuous_const.add Real.continuous_sqrt)
    have h2 : Continuous (fun t : ℝ => Real.negMulLog (1 + 0 - Real.sqrt t)) :=
      Real.continuous_negMulLog.comp (continuous_const.sub Real.continuous_sqrt)
    exact ((h1.add h2).div_const (2 * Real.log 2)).neg.continuousOn
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (fun x => HEps 0 (Real.sqrt x))
        (Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)) / (4 * Real.log 2 * Real.sqrt t)) t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t < 1 := ht.2
    set u := Real.sqrt t
    have hu0 : 0 < u := Real.sqrt_pos.mpr ht0
    have hu1 : u < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith
    have h1pu : 0 < 1 + u := by linarith
    have h1mu : 0 < 1 - u := by linarith
    have hsq : HasDerivAt Real.sqrt (1 / (2 * u)) t := hasDerivAt_sqrt_pos ht0
    have hneg1 : HasDerivAt (fun x => Real.negMulLog (1 + 0 + Real.sqrt x))
        (-(Real.log (1 + u) + 1) * (1 / (2 * u))) t := by
      have ha : HasDerivAt (fun x => 1 + 0 + Real.sqrt x) (1 / (2 * u)) t := by
        simpa using (hasDerivAt_const t (1 + 0 : ℝ)).fun_add hsq
      have hnl : HasDerivAt Real.negMulLog (-(Real.log (1 + u) + 1)) (1 + 0 + u) := by
        simpa [add_zero] using hasDerivAt_negMulLog (a := 1 + 0 + u) (by linarith)
      exact hnl.comp t ha
    have hneg2 : HasDerivAt (fun x => Real.negMulLog (1 + 0 - Real.sqrt x))
        (-(Real.log (1 - u) + 1) * (-(1 / (2 * u)))) t := by
      have ha : HasDerivAt (fun x => 1 + 0 - Real.sqrt x) (-(1 / (2 * u))) t := by
        simpa using (hasDerivAt_const t (1 + 0 : ℝ)).fun_sub hsq
      have hnl : HasDerivAt Real.negMulLog (-(Real.log (1 - u) + 1)) (1 + 0 - u) := by
        simpa [add_zero] using hasDerivAt_negMulLog (a := 1 + 0 - u) (by linarith)
      exact hnl.comp t ha
    have hfull : HasDerivAt (fun x => -((Real.negMulLog (1 + 0 + Real.sqrt x) +
        Real.negMulLog (1 + 0 - Real.sqrt x)) / (2 * Real.log 2)))
        (-((-(Real.log (1 + u) + 1) * (1 / (2 * u)) +
            -(Real.log (1 - u) + 1) * -(1 / (2 * u))) / (2 * Real.log 2))) t :=
      ((hneg1.fun_add hneg2).div_const (2 * Real.log 2)).neg
    have hfull' : HasDerivAt (fun x => HEps 0 (Real.sqrt x))
        (-((-(Real.log (1 + u) + 1) * (1 / (2 * u)) +
            -(Real.log (1 - u) + 1) * -(1 / (2 * u))) / (2 * Real.log 2))) t := hfull
    convert hfull' using 1
    rw [Real.log_div h1pu.ne' h1mu.ne']
    field_simp [hlog2.ne', hu0.ne']
    ring
  have hmono : StrictMonoOn (fun t => HEps 0 (Real.sqrt t)) (Set.Icc 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont
    intro t ht
    rw [interior_Icc] at ht
    rw [(hderiv t ht).deriv]
    have hu0 : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht.1
    have hu1 : Real.sqrt t < 1 := by rw [Real.sqrt_lt' (by norm_num)]; linarith [ht.2]
    have hrat : 1 < (1 + Real.sqrt t) / (1 - Real.sqrt t) := by
      rw [one_lt_div (by linarith)]; linarith
    have hlp : 0 < Real.log ((1 + Real.sqrt t) / (1 - Real.sqrt t)) := Real.log_pos hrat
    positivity
  -- Convexity: the derivative `g(u) = log((1+u)/(1-u)) / u` is strictly increasing on `(0, 1)`.
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (fun t => HEps 0 (Real.sqrt t)) := by
    apply MonotoneOn.convexOn_of_deriv (convex_Icc 0 1) hcont
    · intro t ht
      rw [interior_Icc] at ht
      exact (hderiv t ht).differentiableAt.differentiableWithinAt
    · intro a ha b hb hab
      rw [interior_Icc] at ha hb
      rw [(hderiv a ha).deriv, (hderiv b hb).deriv]
      have hgu_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
          HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)) / x)
            ((2 / (1 - u ^ 2) * u - Real.log ((1 + u) / (1 - u)) * 1) / u ^ 2) u := by
        intro u hu
        have h1mu : 0 < 1 - u := by linarith [hu.2]
        have h1pu : 0 < 1 + u := by linarith [hu.1]
        have hden : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
        have hlogd : HasDerivAt (fun x => Real.log ((1 + x) / (1 - x)))
            (2 / (1 - u ^ 2)) u := by
          have hq : HasDerivAt (fun x => (1 + x) / (1 - x))
              (((0 + 1) * (1 - u) - (1 + u) * (0 - 1)) / (1 - u) ^ 2) u :=
            ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_div
              ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u)) h1mu.ne'
          have hl := hq.log (div_pos h1pu h1mu).ne'
          convert hl using 1
          field_simp [h1mu.ne', h1pu.ne', hden.ne']
          ring
        exact hlogd.fun_div (hasDerivAt_id' u) hu.1.ne'
      have hgu_mono : StrictMonoOn (fun u => Real.log ((1 + u) / (1 - u)) / u) (Set.Ioo 0 1) := by
        apply strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
        · intro u hu
          exact (hgu_deriv u hu).continuousAt.continuousWithinAt
        · intro u hu
          rw [interior_Ioo] at hu
          rw [(hgu_deriv u hu).deriv]
          have hlt := log_div_lt_two_mul_div u hu.1 hu.2
          have hnum : 0 < 2 / (1 - u ^ 2) * u - Real.log ((1 + u) / (1 - u)) * 1 := by
            have : 2 / (1 - u ^ 2) * u = 2 * u / (1 - u ^ 2) := by ring
            linarith
          exact div_pos hnum (sq_pos_of_pos hu.1)
      have ha_rt : Real.sqrt a ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.sqrt_pos.mpr ha.1, by rw [Real.sqrt_lt' (by norm_num)]; linarith [ha.2]⟩
      have hb_rt : Real.sqrt b ∈ Set.Ioo (0 : ℝ) 1 :=
        ⟨Real.sqrt_pos.mpr hb.1, by rw [Real.sqrt_lt' (by norm_num)]; linarith [hb.2]⟩
      have hlt_rt : Real.sqrt a ≤ Real.sqrt b := Real.sqrt_le_sqrt hab
      have hstep := hgu_mono.monotoneOn ha_rt hb_rt hlt_rt
      have hrew : ∀ u : ℝ, Real.log ((1 + u) / (1 - u)) / (4 * Real.log 2 * u) =
          (Real.log ((1 + u) / (1 - u)) / u) / (4 * Real.log 2) := fun u => by ring
      rw [hrew, hrew]
      exact div_le_div_of_nonneg_right hstep (by positivity)
  exact ⟨hmono, hconv⟩

/-- Endpoint domination for any convex function `φ` on `[a, b]` evaluated at a zero-mean
convex combination of points `t_k ∈ [a, b]` (`a ≤ 0 ≤ b`, `b = -a`):
`∑ p_k φ(t_k) ≤ (1/2) (φ(b) + φ(-b))`. -/
private lemma convex_zero_mean_le_endpoints {X : Type} [Fintype X]
    {φ : ℝ → ℝ} {L : ℝ} (hL : 0 ≤ L) (hconv : ConvexOn ℝ (Set.Icc (-L) L) φ)
    {p t : X → ℝ} (hp : ∀ x, 0 ≤ p x) (hsum_p : ∑ x, p x = 1)
    (ht : ∀ x, |t x| ≤ L) (hmean : ∑ x, p x * t x = 0) :
    ∑ x, p x * φ (t x) ≤ (1 / 2) * (φ L + φ (-L)) := by
  by_cases hL0 : L = 0
  · subst hL0
    have ht0 : ∀ x, t x = 0 := fun x => abs_nonpos_iff.mp (ht x)
    simp only [ht0, neg_zero, ← Finset.sum_mul, hsum_p, one_mul]
    ring_nf; exact le_refl _
  · have hLp : 0 < L := lt_of_le_of_ne hL (Ne.symm hL0)
    have hpt : ∀ x, φ (t x) ≤
        ((L + t x) / (2 * L)) * φ L + ((L - t x) / (2 * L)) * φ (-L) := by
      intro x
      have htx := abs_le.mp (ht x)
      have ha : 0 ≤ (L + t x) / (2 * L) := div_nonneg (by linarith) (by positivity)
      have hb : 0 ≤ (L - t x) / (2 * L) := div_nonneg (by linarith) (by positivity)
      have hab : (L + t x) / (2 * L) + (L - t x) / (2 * L) = 1 := by
        field_simp [hLp.ne']; ring
      have hcomb : ((L + t x) / (2 * L)) * L + ((L - t x) / (2 * L)) * (-L) = t x := by
        field_simp [hLp.ne']; ring
      have h := hconv.2 ⟨by linarith, le_refl L⟩ ⟨le_refl (-L), by linarith⟩ ha hb hab
      simp only [smul_eq_mul] at h
      rw [hcomb] at h
      exact h
    calc ∑ x, p x * φ (t x)
        ≤ ∑ x, p x * (((L + t x) / (2 * L)) * φ L + ((L - t x) / (2 * L)) * φ (-L)) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (hp x)
      _ = ((∑ x, p x) * L + ∑ x, p x * t x) / (2 * L) * φ L +
          ((∑ x, p x) * L - ∑ x, p x * t x) / (2 * L) * φ (-L) := by
          simp only [mul_add, Finset.sum_add_distrib]
          have h1 : ∑ x, p x * ((L + t x) / (2 * L) * φ L) =
              ((∑ x, p x) * L + ∑ x, p x * t x) / (2 * L) * φ L := by
            have : ∀ x, p x * ((L + t x) / (2 * L) * φ L) =
                (p x * L + p x * t x) * (φ L / (2 * L)) := fun x => by ring
            simp only [this, ← Finset.sum_mul, Finset.sum_add_distrib]
            ring
          have h2 : ∑ x, p x * ((L - t x) / (2 * L) * φ (-L)) =
              ((∑ x, p x) * L - ∑ x, p x * t x) / (2 * L) * φ (-L) := by
            have : ∀ x, p x * ((L - t x) / (2 * L) * φ (-L)) =
                (p x * L - p x * t x) * (φ (-L) / (2 * L)) := fun x => by ring
            simp only [this, ← Finset.sum_mul, Finset.sum_sub_distrib]
            ring
          rw [h1, h2]
      _ = (1 / 2) * (φ L + φ (-L)) := by
          rw [hsum_p, hmean]
          field_simp [hLp.ne']
          ring

/-- **Lemma 2.2 (p. 5)**: For any `r ∈ ℝ³`, `c ∈ ℝ`, and every unit vector `z ∈ S²`
(`|z|² = 1`),
`(|r| - |c|)² ≤ |r + c z|² ≤ (|r| + |c|)²`,
and both bounds are attained on the unit sphere `S²`. -/
theorem lemma2_2_extrema (r : Fin 3 → ℝ) (c : ℝ) :
    (∀ z : Fin 3 → ℝ, vecNormSq z = 1 →
      (vecNorm r - |c|) ^ 2 ≤ vecNormSq (fun i => r i + c * z i) ∧
      vecNormSq (fun i => r i + c * z i) ≤ (vecNorm r + |c|) ^ 2) ∧
    (∃ z : Fin 3 → ℝ, vecNormSq z = 1 ∧
      vecNormSq (fun i => r i + c * z i) = (vecNorm r + |c|) ^ 2) ∧
    (∃ z : Fin 3 → ℝ, vecNormSq z = 1 ∧
      vecNormSq (fun i => r i + c * z i) = (vecNorm r - |c|) ^ 2) := by
  have hcs : ∀ z : Fin 3 → ℝ, vecNormSq z = 1 → |vecDot r z| ≤ vecNorm r := by
    intro z hz
    rw [← Real.sqrt_sq_eq_abs]
    unfold vecNorm
    apply Real.sqrt_le_sqrt
    unfold vecDot vecNormSq at hz ⊢
    nlinarith [sq_nonneg (r 0 * z 1 - r 1 * z 0), sq_nonneg (r 0 * z 2 - r 2 * z 0),
      sq_nonneg (r 1 * z 2 - r 2 * z 1)]
  have hexpand : ∀ z : Fin 3 → ℝ, vecNormSq z = 1 →
      vecNormSq (fun i => r i + c * z i) = vecNorm r ^ 2 + c ^ 2 + 2 * c * vecDot r z := by
    intro z hz
    rw [vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)]
    unfold vecNormSq at hz ⊢
    unfold vecDot
    nlinarith
  have hbounds : ∀ z : Fin 3 → ℝ, vecNormSq z = 1 →
      (vecNorm r - |c|) ^ 2 ≤ vecNormSq (fun i => r i + c * z i) ∧
      vecNormSq (fun i => r i + c * z i) ≤ (vecNorm r + |c|) ^ 2 := by
    intro z hz
    rw [hexpand z hz]
    have hdot := abs_le.mp (hcs z hz)
    have hprod : |c * vecDot r z| ≤ |c| * vecNorm r := by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (hcs z hz) (abs_nonneg c)
    have hprod2 := abs_le.mp hprod
    have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c
    constructor <;> nlinarith
  -- Construct achieving unit vector `u` parallel to `r` (or `e₀` if `r = 0`).
  have hexists_dir : ∃ u : Fin 3 → ℝ, vecNormSq u = 1 ∧ vecDot r u = vecNorm r := by
    by_cases hr0 : vecNorm r = 0
    · refine ⟨![1, 0, 0], by unfold vecNormSq; norm_num, ?_⟩
      have hsq0 : vecNormSq r = 0 := by
        have := congrArg (· ^ 2) hr0
        rw [vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)] at this
        simpa using this
      unfold vecNormSq at hsq0
      have hr0_0 : r 0 = 0 := by nlinarith
      unfold vecDot; simp [hr0_0, hr0]
    · have hrp : 0 < vecNorm r := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hr0)
      refine ⟨fun i => r i / vecNorm r, ?_, ?_⟩
      · unfold vecNormSq
        have h1 : (r 0 / vecNorm r) ^ 2 + (r 1 / vecNorm r) ^ 2 + (r 2 / vecNorm r) ^ 2 =
            vecNormSq r / vecNorm r ^ 2 := by unfold vecNormSq; ring
        rw [h1, vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)]
        exact div_self (by
          intro h; apply hr0; unfold vecNorm; rw [h, Real.sqrt_zero])
      · unfold vecDot
        have h1 : r 0 * (r 0 / vecNorm r) + r 1 * (r 1 / vecNorm r) + r 2 * (r 2 / vecNorm r) =
            vecNormSq r / vecNorm r := by unfold vecNormSq; ring
        rw [h1]
        have hsq : vecNormSq r = vecNorm r ^ 2 :=
          (Real.sq_sqrt (by unfold vecNormSq; positivity)).symm
        rw [hsq]; field_simp [hrp.ne']
  obtain ⟨u, hu_norm, hu_dot⟩ := hexists_dir
  have hneg_norm : vecNormSq (fun i => -u i) = 1 := by
    unfold vecNormSq at hu_norm ⊢; linarith
  have hneg_dot : vecDot r (fun i => -u i) = -vecNorm r := by
    unfold vecDot at hu_dot ⊢; linarith
  refine ⟨hbounds, ?_, ?_⟩
  · rcases le_total 0 c with hc | hc
    · refine ⟨u, hu_norm, ?_⟩
      rw [hexpand u hu_norm, hu_dot, abs_of_nonneg hc]; ring
    · refine ⟨fun i => -u i, hneg_norm, ?_⟩
      rw [hexpand _ hneg_norm, hneg_dot, abs_of_nonpos hc]; ring
  · rcases le_total 0 c with hc | hc
    · refine ⟨fun i => -u i, hneg_norm, ?_⟩
      rw [hexpand _ hneg_norm, hneg_dot, abs_of_nonneg hc]; ring
    · refine ⟨u, hu_norm, ?_⟩
      rw [hexpand u hu_norm, hu_dot, abs_of_nonpos hc]; ring

/-- Exact characteristic polynomial of `nonXMat r 0 (fun _ => c)` (Theorem 2.1, Eq. (2.17)). -/
private lemma theorem2_1_charpoly (r : Fin 3 → ℝ) (c : ℝ) :
    (nonXMat r 0 (fun _ => c)).charpoly =
      (Polynomial.X - Polynomial.C (((1 + c + vecNorm r) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 + c - vecNorm r) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - c + Real.sqrt (4 * c ^ 2 + vecNormSq r)) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - c - Real.sqrt (4 * c ^ 2 + vecNormSq r)) / 4 : ℝ) : ℂ)) := by
  rw [nonXMat_charpoly_eq_det, charpoly_fin4_expand]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv_symm_vals.1,
    finProdFinEquiv_symm_vals.2.1, finProdFinEquiv_symm_vals.2.2.1, finProdFinEquiv_symm_vals.2.2.2,
    nonXMat, Matrix.of_apply, Pi.zero_apply]
  have hdiv4 : ∀ x : ℝ, ((x / 4 : ℝ) : ℂ) = (x : ℂ) * (4⁻¹ : ℂ) := fun x => by
    push_cast; ring
  have hmk0' : ({ re := (0 : ℝ) / 4, im := (0 : ℝ) / 4 } : ℂ) = 0 := by apply Complex.ext <;> simp
  simp only [hdiv4, hmk0', sub_self, Complex.ofReal_zero, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one, map_mul, map_add, map_sub, map_one, map_zero,
    neg_zero, zero_mul, mul_zero, add_zero, sub_zero]
  set q : Polynomial ℂ := Polynomial.C (4⁻¹ : ℂ)
  set w : Polynomial ℂ := Polynomial.C ({ re := r 0 / 4, im := -r 1 / 4 } : ℂ)
  set wbar : Polynomial ℂ := Polynomial.C ({ re := r 0 / 4, im := r 1 / 4 } : ℂ)
  have hww : w * wbar = (Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2) * q ^ 2 := by
    dsimp only [w, wbar, q]
    rw [← map_mul, ← map_pow, ← map_pow, ← map_add, ← map_pow, ← map_mul]
    congr 1
    apply Complex.ext <;> (simp [sq]; ring)
  have hU2 : Polynomial.C ((vecNorm r : ℂ)) ^ 2 =
      Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2 + Polynomial.C (r 2 : ℂ) ^ 2 := by
    have hsq : ((vecNorm r : ℂ)) ^ 2 = (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2 := by
      exact_mod_cast (show vecNorm r ^ 2 = r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 by
        rw [vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)]; rfl)
    rw [← map_pow, hsq]
    simp only [map_add, map_pow]
  have hV2 : Polynomial.C ((Real.sqrt (4 * c ^ 2 + vecNormSq r) : ℂ)) ^ 2 =
      4 * Polynomial.C (c : ℂ) ^ 2 + Polynomial.C (r 0 : ℂ) ^ 2 +
      Polynomial.C (r 1 : ℂ) ^ 2 + Polynomial.C (r 2 : ℂ) ^ 2 := by
    have hsq : ((Real.sqrt (4 * c ^ 2 + vecNormSq r) : ℂ)) ^ 2 =
        4 * (c : ℂ) ^ 2 + (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 + (r 2 : ℂ) ^ 2 := by
      exact_mod_cast (show Real.sqrt (4 * c ^ 2 + vecNormSq r) ^ 2 =
          4 * c ^ 2 + r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 by
        rw [Real.sq_sqrt (by unfold vecNormSq; positivity)]; unfold vecNormSq; ring)
    rw [← map_pow, hsq]
    simp only [map_add, map_mul, map_pow, map_ofNat]
  have hrhs1 :
      (Polynomial.X - (1 + Polynomial.C (c : ℂ) + Polynomial.C (vecNorm r : ℂ)) * q) *
      (Polynomial.X - (1 + Polynomial.C (c : ℂ) - Polynomial.C (vecNorm r : ℂ)) * q) =
      (Polynomial.X - (1 + Polynomial.C (c : ℂ)) * q) ^ 2 -
      Polynomial.C (vecNorm r : ℂ) ^ 2 * q ^ 2 := by ring
  have hrhs2 :
      (Polynomial.X - (1 - Polynomial.C (c : ℂ) + Polynomial.C (Real.sqrt (4 * c ^ 2 + vecNormSq r) : ℂ)) * q) *
      (Polynomial.X - (1 - Polynomial.C (c : ℂ) - Polynomial.C (Real.sqrt (4 * c ^ 2 + vecNormSq r) : ℂ)) * q) =
      (Polynomial.X - (1 - Polynomial.C (c : ℂ)) * q) ^ 2 -
      Polynomial.C (Real.sqrt (4 * c ^ 2 + vecNormSq r) : ℂ) ^ 2 * q ^ 2 := by ring
  rw [mul_assoc, hrhs2, ← mul_assoc, hrhs1, hU2, hV2]
  linear_combination
    (-(Polynomial.X - (1 + Polynomial.C (r 2 : ℂ) - Polynomial.C (c : ℂ)) * q) *
        (Polynomial.X - (1 - Polynomial.C (r 2 : ℂ) + Polynomial.C (c : ℂ)) * q) -
      (Polynomial.X - (1 + Polynomial.C (r 2 : ℂ) + Polynomial.C (c : ℂ)) * q) *
        (Polynomial.X - (1 - Polynomial.C (r 2 : ℂ) - Polynomial.C (c : ℂ)) * q) +
      w * wbar + (Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2) * q ^ 2) * hww

/-- **Theorem 2.1 (Eqs. (2.13)–(2.15), pp. 4–6)**:
For `s = 0` and `c₁ = c₂ = c₃ = c`, the exact **general-POVM** (and projective) quantum discord is:
1. Eq. (2.13): `D_bit ρ = (1/2) H_c(|r|) + (1/2) H_{-c}(√(4 c² + |r|²)) - (1/2)(H_0(|r| + |c|) + H_0(||r| - |c||))`.
2. Eq. (2.14): when `c = |r| > 0`,
   `D_bit ρ = (1/4)(1 - c + √5 c) log₂(1 - c + √5 c) + (1/4)(1 - c - √5 c) log₂(1 - c - √5 c) - (1/4)(1 - 2 c) log₂(1 - 2 c)`.
3. Eq. (2.15): when `|r| = 0` (Werner state),
   `D_bit ρ = (1/4)[(1 - 3 c) log₂(1 - 3 c) - 2(1 - c) log₂(1 - c) + (1 + c) log₂(1 + c)]`. -/
theorem theorem2_1_exact_discord (r : Fin 3 → ℝ) (c : ℝ)
    (hpsd : (nonXMat r 0 (fun _ => c)).PosSemidef) :
    let ρ := nonXState r 0 (fun _ => c) hpsd
    D_bit ρ =
      (1 / 2) * HEps c (vecNorm r) +
      (1 / 2) * HEps (-c) (Real.sqrt (4 * c ^ 2 + vecNormSq r)) -
      (1 / 2) * (HEps 0 (vecNorm r + |c|) + HEps 0 |(vecNorm r - |c|)|) := by
  intro ρ
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  obtain ⟨_, _, hr_sq, _, hSR, _, hI⟩ := nonXState_marginals_and_mutualInfo r 0 (fun _ => c) hpsd
  have hspec := Sᵥₙ_fin2x2_eq_of_charpoly ρ _ _ _ _ (theorem2_1_charpoly r c)
  obtain ⟨hl1, hl2, hl3, hl4, hS⟩ := hspec
  -- From `hλ2` and `hλ4`, deduce `|r| + |c| ≤ 1`!
  have hrc_le : vecNorm r + |c| ≤ 1 := by
    have hrn : 0 ≤ vecNorm r := Real.sqrt_nonneg _
    have h4c : 4 * c ^ 2 + vecNormSq r ≤ (1 - c) ^ 2 := by
      have h1 : Real.sqrt (4 * c ^ 2 + vecNormSq r) ≤ 1 - c := by linarith
      have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rw [Real.mul_self_sqrt (by unfold vecNormSq; positivity), ← sq] at h2
      exact h2
    have hsq_r : vecNorm r ^ 2 = vecNormSq r := Real.sq_sqrt (by unfold vecNormSq; positivity)
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith [sq_nonneg (vecNorm r + c - 1), hsq_r]
    · rw [abs_of_nonpos hc]
      linarith
  -- Compute `2 - S_bit ρ` in terms of `HEps`!
  have h2_sub_S : 2 - S_bit ρ =
      (1 / 2) * HEps c (vecNorm r) +
      (1 / 2) * HEps (-c) (Real.sqrt (4 * c ^ 2 + vecNormSq r)) := by
    have hscale4 : ∀ a : ℝ, 0 ≤ a →
        Real.negMulLog (a / 4) = (1 / 4) * Real.negMulLog a + (a / 2) * Real.log 2 := by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0, Real.negMulLog]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        unfold Real.negMulLog
        rw [Real.log_div hap.ne' (by norm_num : (4 : ℝ) ≠ 0),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
    unfold S_bit HEps
    rw [hS, hscale4 _ (by linarith), hscale4 _ (by linarith),
      hscale4 _ (by linarith), hscale4 _ (by linarith)]
    have h1 : 1 + -c + Real.sqrt (4 * c ^ 2 + vecNormSq r) =
        1 - c + Real.sqrt (4 * c ^ 2 + vecNormSq r) := by ring
    have h2 : 1 + -c - Real.sqrt (4 * c ^ 2 + vecNormSq r) =
        1 - c - Real.sqrt (4 * c ^ 2 + vecNormSq r) := by ring
    rw [h1, h2]
    field_simp [hlog2]
    ring
  -- Compute exact classical correlation `J_bit ρ = -HEps 0 |r| + (1/2)(HEps 0 (|r|+|c|) + HEps 0 ||r|-|c||)`.
  have hJ_eq : J_bit ρ = -HEps 0 (vecNorm r) +
      (1 / 2) * (HEps 0 (vecNorm r + |c|) + HEps 0 |(vecNorm r - |c|)|) := by
    apply le_antisymm
    · -- Upper bound over ALL finite-outcome POVMs on qubit `B`!
      unfold J_bit
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      apply classicalCorr_le_of_forall_povmHolevo_le
      intro n Λ
      rw [← div_le_iff₀ (Real.log_pos (by norm_num))]
      -- Decompose each POVM effect `Λ.mats x = α_x · blochQubitMat w_x`.
      have hdecomp : ∀ x : Fin n, ∃ α : ℝ, ∃ w : Fin 3 → ℝ,
          0 ≤ α ∧ vecNormSq w ≤ 1 ∧ (Λ.mats x).mat = (α : ℂ) • blochQubitMat w :=
        fun x => qubit_psd_bloch_decomp (Λ.mats x) (Λ.nonneg x)
      choose α w hα hw hE using hdecomp
      obtain ⟨hsum_α, hsum_w⟩ := povm_bloch_sum_eq Λ α w hE
      -- Compute `povmHolevo ρ Λ / ln 2 = -HEps 0 |r| + ∑ (α_x/2) HEps 0 |r + c w_x|`.
      have hterm_eq : ∀ x : Fin n,
          ((povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x)) / Real.log 2 =
            (α x / 2) * (1 - HEps 0 (vecNorm (fun i => r i + c * w x i))) := by
        intro x
        have h := (nonXState_effect_condEnt_exact r 0 (fun _ => c) hpsd Λ x (α x) (w x)
          (hα x) (hE x)).2.2
        have hu0 : vecDot 0 (w x) = 0 := by unfold vecDot; simp
        rw [hu0] at h
        simpa [Real.logb] using h
      have hhol : povmHolevo ρ Λ / Real.log 2 =
          -HEps 0 (vecNorm r) +
            ∑ x : Fin n, (α x / 2) * HEps 0 (vecNorm (fun i => r i + c * w x i)) := by
        unfold povmHolevo
        rw [sub_div, Finset.sum_div]
        change S_bit ρ.traceRight - _ = _
        rw [hSR]
        simp only [hterm_eq, mul_sub, mul_one, Finset.sum_sub_distrib, hsum_α]
        ring
      rw [hhol]
      -- Bound each `|r + c w_x|² ≤ |r|² + c² + 2 c (r · w_x)` and apply convexity of `t ↦ HEps 0 √t`!
      obtain ⟨hmono_H, hconv_H⟩ := HEps0_sqrt_strictMono_and_convex
      let t : Fin n → ℝ := fun x => vecDot r (w x)
      have ht_le : ∀ x : Fin n, |t x| ≤ vecNorm r := by
        intro x
        rw [← Real.sqrt_sq_eq_abs]
        unfold vecNorm
        apply Real.sqrt_le_sqrt
        have hwx := hw x
        unfold vecNormSq at hwx
        unfold t vecDot vecNormSq
        nlinarith [sq_nonneg (r 0 * w x 1 - r 1 * w x 0), sq_nonneg (r 0 * w x 2 - r 2 * w x 0),
          sq_nonneg (r 1 * w x 2 - r 2 * w x 1)]
      have hmean_t : ∑ x : Fin n, (α x / 2) * t x = 0 := by
        have hrew : ∀ x, (α x / 2) * t x =
            r 0 * ((α x / 2) * w x 0) + r 1 * ((α x / 2) * w x 1) + r 2 * ((α x / 2) * w x 2) := by
          intro x; unfold t vecDot; ring
        simp only [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_w]
        ring
      have hsq_le : ∀ x : Fin n,
          vecNormSq (fun i => r i + c * w x i) ≤ vecNormSq r + c ^ 2 + 2 * c * t x := by
        intro x
        have hwx := hw x
        unfold vecNormSq at hwx
        unfold vecNormSq t vecDot
        nlinarith [sq_nonneg c]
      have hr2 : vecNormSq r = vecNorm r ^ 2 := (Real.sq_sqrt (by unfold vecNormSq; positivity)).symm
      have harg_le1 : ∀ s ∈ Set.Icc (-vecNorm r) (vecNorm r),
          vecNormSq r + c ^ 2 + 2 * c * s ∈ Set.Icc (0 : ℝ) 1 := by
        intro s hs
        rw [hr2]
        have hcs : |c * s| ≤ |c| * vecNorm r := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg c)
        have hcs2 := abs_le.mp hcs
        have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c
        have hrn : 0 ≤ vecNorm r := Real.sqrt_nonneg _
        constructor
        · nlinarith [sq_nonneg (vecNorm r - |c|)]
        · nlinarith [hrc_le, hrn, abs_nonneg c, hc2, hcs2.2]
      let φ : ℝ → ℝ := fun s => HEps 0 (Real.sqrt (vecNormSq r + c ^ 2 + 2 * c * s))
      have hconv_φ : ConvexOn ℝ (Set.Icc (-vecNorm r) (vecNorm r)) φ := by
        refine ⟨convex_Icc _ _, ?_⟩
        intro s₁ hs₁ s₂ hs₂ a b ha hb hab
        have haff : vecNormSq r + c ^ 2 + 2 * c * (a * s₁ + b * s₂) =
            a * (vecNormSq r + c ^ 2 + 2 * c * s₁) + b * (vecNormSq r + c ^ 2 + 2 * c * s₂) := by
          have : (a + b) * (vecNormSq r + c ^ 2) = vecNormSq r + c ^ 2 := by rw [hab, one_mul]
          linarith
        dsimp only [φ]
        simp only [smul_eq_mul] at *
        rw [haff]
        exact hconv_H.2 (harg_le1 s₁ hs₁) (harg_le1 s₂ hs₂) ha hb hab
      have hstep1 : ∑ x : Fin n, (α x / 2) * HEps 0 (vecNorm (fun i => r i + c * w x i)) ≤
          ∑ x : Fin n, (α x / 2) * φ (t x) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (by linarith [hα x])
        have hmem1 : vecNormSq (fun i => r i + c * w x i) ∈ Set.Icc (0 : ℝ) 1 := by
          have hmem2 := harg_le1 (t x) (abs_le.mp (ht_le x))
          exact ⟨by unfold vecNormSq; positivity, (hsq_le x).trans hmem2.2⟩
        exact hmono_H.monotoneOn hmem1 (harg_le1 (t x) (abs_le.mp (ht_le x))) (hsq_le x)
      have hstep2 := convex_zero_mean_le_endpoints (show 0 ≤ vecNorm r from Real.sqrt_nonneg _) hconv_φ
        (fun x => by linarith [hα x]) hsum_α ht_le hmean_t
      have hφ_sum : φ (vecNorm r) + φ (-vecNorm r) =
          HEps 0 (vecNorm r + |c|) + HEps 0 |(vecNorm r - |c|)| := by
        dsimp only [φ]
        rw [hr2]
        have hrn : 0 ≤ vecNorm r := Real.sqrt_nonneg _
        rcases le_total 0 c with hc | hc
        · rw [abs_of_nonneg hc]
          have h1 : vecNorm r ^ 2 + c ^ 2 + 2 * c * vecNorm r = (vecNorm r + c) ^ 2 := by ring
          have h2 : vecNorm r ^ 2 + c ^ 2 + 2 * c * -vecNorm r = (vecNorm r - c) ^ 2 := by ring
          rw [h1, h2, Real.sqrt_sq (by linarith), Real.sqrt_sq_eq_abs]
        · rw [abs_of_nonpos hc]
          have h1 : vecNorm r ^ 2 + c ^ 2 + 2 * c * vecNorm r = (vecNorm r - -c) ^ 2 := by ring
          have h2 : vecNorm r ^ 2 + c ^ 2 + 2 * c * -vecNorm r = (vecNorm r + -c) ^ 2 := by ring
          rw [h1, h2, Real.sqrt_sq_eq_abs, Real.sqrt_sq (by linarith), add_comm]
      linarith [hstep1, hstep2, hφ_sum]
    · -- Lower bound achieved by the optimal projective measurement `z` from Lemma 2.2!
      obtain ⟨_, ⟨z, hz, hz_max⟩, _⟩ := lemma2_2_extrema r c
      have hge := classicalCorr_ge_povmHolevo ρ (blochProjPOVM z hz)
      have hproj := nonXState_projMeas_exact r 0 (fun _ => c) z hpsd hz
      have hsz : vecDot 0 z = 0 := by unfold vecDot; simp
      have hvp : vecNorm (fun i => r i + c * z i) = vecNorm r + |c| := by
        change Real.sqrt (vecNormSq (fun i => r i + c * z i)) = vecNorm r + |c|
        rw [hz_max, Real.sqrt_sq (by linarith only [show 0 ≤ vecNorm r from Real.sqrt_nonneg _, abs_nonneg c])]
      have hvm : vecNorm (fun i => r i - c * z i) = |(vecNorm r - |c|)| := by
        have hpar : vecNormSq (fun i => r i + c * z i) + vecNormSq (fun i => r i - c * z i) =
            2 * (vecNorm r ^ 2 + c ^ 2) := by
          rw [vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)]
          unfold vecNormSq at hz ⊢
          nlinarith only [hz]
        have hsq_m : vecNormSq (fun i => r i - c * z i) = (vecNorm r - |c|) ^ 2 := by
          rw [hz_max] at hpar
          have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c
          nlinarith only [hpar, hc2]
        change Real.sqrt (vecNormSq (fun i => r i - c * z i)) = |(vecNorm r - |c|)|
        rw [hsq_m, Real.sqrt_sq_eq_abs]
      have hGz : GFunc r 0 (fun _ => c) z =
          (1 / 2) * (HEps 0 (vecNorm r + |c|) + HEps 0 |(vecNorm r - |c|)|) := by
        unfold GFunc
        rw [hsz, neg_zero, HEps_zero_zero, hvp, hvm]
        ring
      rw [hGz] at hproj
      unfold J_bit
      rw [← hproj]
      exact div_le_div_of_nonneg_right hge (Real.log_pos (by norm_num)).le
  -- Combine `D_bit ρ = I_bit ρ - J_bit ρ`!
  have hD : D_bit ρ = I_bit ρ - J_bit ρ := by unfold D_bit I_bit J_bit quantumDiscord; ring
  have hs0 : vecNorm (0 : Fin 3 → ℝ) = 0 := by unfold vecNorm vecNormSq; simp
  rw [hD, hI, hs0, HEps_zero_zero, hJ_eq]
  linarith [h2_sub_S]

/-- **Eqs. (2.14)–(2.15) (p. 5)**: Specializations of Theorem 2.1 to `c = |r| > 0` (Eq. (2.14))
and the Werner state `|r| = |s| = 0` (Eq. (2.15)). -/
theorem theorem2_1_special_cases :
    (∀ (r : Fin 3 → ℝ) (c : ℝ), 0 ≤ c → vecNorm r = c →
      ∀ (hpsd : (nonXMat r 0 (fun _ => c)).PosSemidef),
      D_bit (nonXState r 0 (fun _ => c) hpsd) =
        (1 / 4) * (1 - c + Real.sqrt 5 * c) * Real.logb 2 (1 - c + Real.sqrt 5 * c) +
        (1 / 4) * (1 - c - Real.sqrt 5 * c) * Real.logb 2 (1 - c - Real.sqrt 5 * c) -
        (1 / 4) * (1 - 2 * c) * Real.logb 2 (1 - 2 * c)) ∧
    (∀ (c : ℝ) (hpsd : (nonXMat 0 0 (fun _ => c)).PosSemidef),
      D_bit (nonXState 0 0 (fun _ => c) hpsd) =
        (1 / 4) * ((1 - 3 * c) * Real.logb 2 (1 - 3 * c) -
          2 * (1 - c) * Real.logb 2 (1 - c) +
          (1 + c) * Real.logb 2 (1 + c))) := by
  constructor
  · intro r c hc hr hpsd
    rw [theorem2_1_exact_discord r c hpsd]
    have hsq : vecNormSq r = c ^ 2 := by
      rw [← hr, vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)]
    have hrt5 : Real.sqrt (4 * c ^ 2 + vecNormSq r) = Real.sqrt 5 * c := by
      rw [hsq, show 4 * c ^ 2 + c ^ 2 = 5 * c ^ 2 by ring, Real.sqrt_mul (by norm_num),
        Real.sqrt_sq hc]
    rw [hr, abs_of_nonneg hc, sub_self, abs_zero, HEps_zero_zero, hrt5]
    rw [HEps_eq_logb, HEps_eq_logb, HEps_eq_logb]
    have h1 : 1 + c + c = 1 + 2 * c := by ring
    have h2 : 1 + c - c = 1 := by ring
    have h3 : 1 + 0 + (c + c) = 1 + 2 * c := by ring
    have h4 : 1 + 0 - (c + c) = 1 - 2 * c := by ring
    have h5 : 1 + -c + Real.sqrt 5 * c = 1 - c + Real.sqrt 5 * c := by ring
    have h6 : 1 + -c - Real.sqrt 5 * c = 1 - c - Real.sqrt 5 * c := by ring
    rw [h1, h2, h3, h4, h5, h6, Real.logb_one]
    ring
  · intro c hpsd
    rw [theorem2_1_exact_discord 0 c hpsd]
    have hr0 : vecNorm (0 : Fin 3 → ℝ) = 0 := by unfold vecNorm vecNormSq; simp
    have hrsq0 : vecNormSq (0 : Fin 3 → ℝ) = 0 := by unfold vecNormSq; simp
    have hrt : Real.sqrt (4 * c ^ 2 + 0) = 2 * |c| := by
      rw [add_zero, show 4 * c ^ 2 = (2 * |c|) ^ 2 by rw [mul_pow, sq_abs]; ring,
        Real.sqrt_sq (by positivity)]
    rw [hr0, hrsq0, hrt, zero_add, zero_sub, abs_neg, abs_abs,
      show 2 * |c| = |2 * c| by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)],
      HEps_abs, HEps_abs]
    rw [HEps_eq_logb, HEps_eq_logb, HEps_eq_logb]
    have h1 : 1 + c + 0 = 1 + c := by ring
    have h2 : 1 + c - 0 = 1 + c := by ring
    have h3 : 1 + -c + 2 * c = 1 + c := by ring
    have h4 : 1 + -c - 2 * c = 1 - 3 * c := by ring
    have h5 : 1 + 0 + c = 1 + c := by ring
    have h6 : 1 + 0 - c = 1 - c := by ring
    rw [h1, h2, h3, h4, h5, h6]
    ring

/-! ### Section 3: Exact Discord for `r = 0, c₁ = c₂ = c₃ = c` (Eq. (2.22)) -/

/-- Exact characteristic polynomial of `nonXMat 0 s (fun _ => c)` (Eq. (2.22)). -/
private lemma eq222_charpoly (s : Fin 3 → ℝ) (c : ℝ) :
    (nonXMat 0 s (fun _ => c)).charpoly =
      (Polynomial.X - Polynomial.C (((1 + c + vecNorm s) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 + c - vecNorm s) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - c + Real.sqrt (4 * c ^ 2 + vecNormSq s)) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - c - Real.sqrt (4 * c ^ 2 + vecNormSq s)) / 4 : ℝ) : ℂ)) := by
  rw [nonXMat_charpoly_eq_det, charpoly_fin4_expand]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv_symm_vals.1,
    finProdFinEquiv_symm_vals.2.1, finProdFinEquiv_symm_vals.2.2.1, finProdFinEquiv_symm_vals.2.2.2,
    nonXMat, Matrix.of_apply, Pi.zero_apply]
  have hdiv4 : ∀ x : ℝ, ((x / 4 : ℝ) : ℂ) = (x : ℂ) * (4⁻¹ : ℂ) := fun x => by
    push_cast; ring
  have hmk0' : ({ re := (0 : ℝ) / 4, im := (0 : ℝ) / 4 } : ℂ) = 0 := by apply Complex.ext <;> simp
  simp only [hdiv4, hmk0', sub_self, Complex.ofReal_zero, Complex.ofReal_add,
    Complex.ofReal_sub, Complex.ofReal_one, map_mul, map_add, map_sub, map_one, map_zero,
    neg_zero, zero_mul, mul_zero, add_zero, sub_zero]
  set q : Polynomial ℂ := Polynomial.C (4⁻¹ : ℂ)
  set w : Polynomial ℂ := Polynomial.C ({ re := s 0 / 4, im := -s 1 / 4 } : ℂ)
  set wbar : Polynomial ℂ := Polynomial.C ({ re := s 0 / 4, im := s 1 / 4 } : ℂ)
  have hww : w * wbar = (Polynomial.C (s 0 : ℂ) ^ 2 + Polynomial.C (s 1 : ℂ) ^ 2) * q ^ 2 := by
    dsimp only [w, wbar, q]
    rw [← map_mul, ← map_pow, ← map_pow, ← map_add, ← map_pow, ← map_mul]
    congr 1
    apply Complex.ext <;> (simp [sq]; ring)
  have hU2 : Polynomial.C ((vecNorm s : ℂ)) ^ 2 =
      Polynomial.C (s 0 : ℂ) ^ 2 + Polynomial.C (s 1 : ℂ) ^ 2 + Polynomial.C (s 2 : ℂ) ^ 2 := by
    have hsq : ((vecNorm s : ℂ)) ^ 2 = (s 0 : ℂ) ^ 2 + (s 1 : ℂ) ^ 2 + (s 2 : ℂ) ^ 2 := by
      exact_mod_cast (show vecNorm s ^ 2 = s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 by
        rw [vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)]; rfl)
    rw [← map_pow, hsq]
    simp only [map_add, map_pow]
  have hV2 : Polynomial.C ((Real.sqrt (4 * c ^ 2 + vecNormSq s) : ℂ)) ^ 2 =
      4 * Polynomial.C (c : ℂ) ^ 2 + Polynomial.C (s 0 : ℂ) ^ 2 +
      Polynomial.C (s 1 : ℂ) ^ 2 + Polynomial.C (s 2 : ℂ) ^ 2 := by
    have hsq : ((Real.sqrt (4 * c ^ 2 + vecNormSq s) : ℂ)) ^ 2 =
        4 * (c : ℂ) ^ 2 + (s 0 : ℂ) ^ 2 + (s 1 : ℂ) ^ 2 + (s 2 : ℂ) ^ 2 := by
      exact_mod_cast (show Real.sqrt (4 * c ^ 2 + vecNormSq s) ^ 2 =
          4 * c ^ 2 + s 0 ^ 2 + s 1 ^ 2 + s 2 ^ 2 by
        rw [Real.sq_sqrt (by unfold vecNormSq; positivity)]; unfold vecNormSq; ring)
    rw [← map_pow, hsq]
    simp only [map_add, map_mul, map_pow, map_ofNat]
  have hrhs1 :
      (Polynomial.X - (1 + Polynomial.C (c : ℂ) + Polynomial.C (vecNorm s : ℂ)) * q) *
      (Polynomial.X - (1 + Polynomial.C (c : ℂ) - Polynomial.C (vecNorm s : ℂ)) * q) =
      (Polynomial.X - (1 + Polynomial.C (c : ℂ)) * q) ^ 2 -
      Polynomial.C (vecNorm s : ℂ) ^ 2 * q ^ 2 := by ring
  have hrhs2 :
      (Polynomial.X - (1 - Polynomial.C (c : ℂ) + Polynomial.C (Real.sqrt (4 * c ^ 2 + vecNormSq s) : ℂ)) * q) *
      (Polynomial.X - (1 - Polynomial.C (c : ℂ) - Polynomial.C (Real.sqrt (4 * c ^ 2 + vecNormSq s) : ℂ)) * q) =
      (Polynomial.X - (1 - Polynomial.C (c : ℂ)) * q) ^ 2 -
      Polynomial.C (Real.sqrt (4 * c ^ 2 + vecNormSq s) : ℂ) ^ 2 * q ^ 2 := by ring
  rw [mul_assoc, hrhs2, ← mul_assoc, hrhs1, hU2, hV2]
  linear_combination
    (-(Polynomial.X - (1 + Polynomial.C (s 2 : ℂ) - Polynomial.C (c : ℂ)) * q) *
        (Polynomial.X - (1 - Polynomial.C (s 2 : ℂ) + Polynomial.C (c : ℂ)) * q) -
      (Polynomial.X - (1 + Polynomial.C (s 2 : ℂ) + Polynomial.C (c : ℂ)) * q) *
        (Polynomial.X - (1 - Polynomial.C (s 2 : ℂ) - Polynomial.C (c : ℂ)) * q) +
      w * wbar + (Polynomial.C (s 0 : ℂ) ^ 2 + Polynomial.C (s 1 : ℂ) ^ 2) * q ^ 2) * hww

/-- Core convexity lemma for Eq. (2.22): for fixed `c ∈ ℝ` and `0 ≤ L` with `L + |c| ≤ 1`,
`u ↦ HEps u |c| - (1 + u) * log₂(1 + u)` is convex on `[-L, L]` (its second derivative is
`c² / (ln 2 * (1 + u) * ((1 + u)² - c²)) ≥ 0`). -/
private lemma eq222_convex_profile (c L : ℝ) (_hL : 0 ≤ L) (hLc : L + |c| ≤ 1) :
    ConvexOn ℝ (Set.Icc (-L) L) (fun u => HEps u |c| - (1 + u) * Real.logb 2 (1 + u)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let f : ℝ → ℝ := fun u => HEps u |c| - (1 + u) * Real.logb 2 (1 + u)
  have hf_rew : ∀ u, f u =
      (1 / (2 * Real.log 2)) *
        (2 * Real.negMulLog (1 + u) - Real.negMulLog (1 + u + |c|) - Real.negMulLog (1 + u - |c|)) := by
    intro u
    dsimp only [f]
    unfold HEps Real.negMulLog Real.logb
    ring
  have hcont : ContinuousOn f (Set.Icc (-L) L) := by
    have : Continuous f := by
      simp only [funext hf_rew]
      exact continuous_const.mul
        (((continuous_const.mul (Real.continuous_negMulLog.comp (continuous_const.add continuous_id))).sub
          (Real.continuous_negMulLog.comp ((continuous_const.add continuous_id).add continuous_const))).sub
          (Real.continuous_negMulLog.comp ((continuous_const.add continuous_id).sub continuous_const)))
    exact this.continuousOn
  -- First and second derivatives on `(-L, L)`.
  have hderiv : ∀ u ∈ Set.Ioo (-L) L,
      HasDerivAt f
        ((Real.log (1 + u + |c|) + Real.log (1 + u - |c|) - 2 * Real.log (1 + u)) /
          (2 * Real.log 2)) u := by
    intro u hu
    have h1u : 0 < 1 + u := by linarith [hu.1, abs_nonneg c]
    have h1p : 0 < 1 + u + |c| := by linarith [hu.1, abs_nonneg c]
    have h1m : 0 < 1 + u - |c| := by linarith [hu.1]
    have hd_nml : ∀ k : ℝ, 0 < 1 + u + k →
        HasDerivAt (fun x => Real.negMulLog (1 + x + k)) (-(Real.log (1 + u + k) + 1)) u := by
      intro k hk
      have ha : HasDerivAt (fun x => 1 + x + k) 1 u := by
        have h := ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_add (hasDerivAt_const u k)
        convert h using 1; ring
      have hnl : HasDerivAt Real.negMulLog (-(Real.log (1 + u + k) + 1)) (1 + u + k) :=
        hasDerivAt_negMulLog hk.ne'
      have hc := hnl.comp u ha
      rw [mul_one] at hc
      exact hc
    have h0 := hd_nml 0 (by linarith)
    have hp := hd_nml |c| h1p
    have hm := hd_nml (-|c|) (by linarith)
    have hfull : HasDerivAt f
        ((1 / (2 * Real.log 2)) *
          (2 * (-(Real.log (1 + u + 0) + 1)) - (-(Real.log (1 + u + |c|) + 1)) -
            (-(Real.log (1 + u + -|c|) + 1)))) u := by
      have hf' : HasDerivAt (fun x => (1 / (2 * Real.log 2)) *
          (2 * Real.negMulLog (1 + x + 0) - Real.negMulLog (1 + x + |c|) -
            Real.negMulLog (1 + x + -|c|)))
          ((1 / (2 * Real.log 2)) *
            (2 * (-(Real.log (1 + u + 0) + 1)) - (-(Real.log (1 + u + |c|) + 1)) -
              (-(Real.log (1 + u + -|c|) + 1)))) u :=
        (((h0.const_mul 2).fun_sub hp).fun_sub hm).const_mul (1 / (2 * Real.log 2))
      have heq : (fun x => (1 / (2 * Real.log 2)) *
          (2 * Real.negMulLog (1 + x + 0) - Real.negMulLog (1 + x + |c|) -
            Real.negMulLog (1 + x + -|c|))) = f := by
        ext x; rw [hf_rew x]; simp [sub_eq_add_neg]
      rwa [heq] at hf'
    convert hfull using 1
    simp only [add_zero, sub_eq_add_neg]
    ring
  apply MonotoneOn.convexOn_of_deriv (convex_Icc (-L) L) hcont
  · intro u hu
    rw [interior_Icc] at hu
    exact (hderiv u hu).differentiableAt.differentiableWithinAt
  · intro a ha b hb hab
    rw [interior_Icc] at ha hb
    rw [(hderiv a ha).deriv, (hderiv b hb).deriv]
    have hg_deriv : ∀ u ∈ Set.Ioo (-L) L,
        HasDerivAt (fun x => Real.log (1 + x + |c|) + Real.log (1 + x - |c|) - 2 * Real.log (1 + x))
          (1 / (1 + u + |c|) + 1 / (1 + u - |c|) - 2 * (1 / (1 + u))) u := by
      intro u hu
      have h1u : 0 < 1 + u := by linarith [hu.1, abs_nonneg c]
      have h1p : 0 < 1 + u + |c| := by linarith [hu.1, abs_nonneg c]
      have h1m : 0 < 1 + u - |c| := by linarith [hu.1]
      have h1 : HasDerivAt (fun x => Real.log (1 + x + |c|)) (1 / (1 + u + |c|)) u := by
        have ha : HasDerivAt (fun x => 1 + x + |c|) 1 u := by
          have := ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_add (hasDerivAt_const u |c|)
          convert this using 1; ring
        simpa using ha.log h1p.ne'
      have h2 : HasDerivAt (fun x => Real.log (1 + x - |c|)) (1 / (1 + u - |c|)) u := by
        have ha : HasDerivAt (fun x => 1 + x - |c|) 1 u := by
          have := ((hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)).fun_sub (hasDerivAt_const u |c|)
          convert this using 1; ring
        simpa using ha.log h1m.ne'
      have h3 : HasDerivAt (fun x => 2 * Real.log (1 + x)) (2 * (1 / (1 + u))) u := by
        have ha : HasDerivAt (fun x => 1 + x) 1 u := by
          have := (hasDerivAt_const u (1 : ℝ)).fun_add (hasDerivAt_id' u)
          convert this using 1; ring
        simpa using (ha.log h1u.ne').const_mul 2
      exact (h1.fun_add h2).fun_sub h3
    have hg_mono : MonotoneOn
        (fun u => Real.log (1 + u + |c|) + Real.log (1 + u - |c|) - 2 * Real.log (1 + u))
        (Set.Ioo (-L) L) := by
      apply monotoneOn_of_deriv_nonneg (convex_Ioo (-L) L)
      · intro u hu
        exact (hg_deriv u hu).continuousAt.continuousWithinAt
      · intro u hu
        rw [interior_Ioo] at hu
        exact (hg_deriv u hu).differentiableAt.differentiableWithinAt
      · intro u hu
        rw [interior_Ioo] at hu
        have h1u : 0 < 1 + u := by linarith [hu.1, abs_nonneg c]
        have h1p : 0 < 1 + u + |c| := by linarith [hu.1, abs_nonneg c]
        have h1m : 0 < 1 + u - |c| := by linarith [hu.1]
        rw [(hg_deriv u hu).deriv]
        have hrew : 1 / (1 + u + |c|) + 1 / (1 + u - |c|) - 2 * (1 / (1 + u)) =
            2 * |c| ^ 2 / ((1 + u) * (1 + u + |c|) * (1 + u - |c|)) := by
          field_simp [h1u.ne', h1p.ne', h1m.ne']
          ring
        rw [hrew]
        positivity
    exact div_le_div_of_nonneg_right (hg_mono ha hb hab) (by positivity)

/-- **Eq. (2.22) (p. 6)**: For `r = 0` and `c₁ = c₂ = c₃ = c`, the exact **general-POVM**
(and projective) quantum discord is:
`D_bit ρ = (1/2) H_{-c}(√(4 c² + |s|²)) - (1/2) H_{-c}(|s|)`. -/
theorem eq222_exact_discord (s : Fin 3 → ℝ) (c : ℝ)
    (hpsd : (nonXMat 0 s (fun _ => c)).PosSemidef) :
    let ρ := nonXState 0 s (fun _ => c) hpsd
    D_bit ρ =
      (1 / 2) * HEps (-c) (Real.sqrt (4 * c ^ 2 + vecNormSq s)) -
      (1 / 2) * HEps (-c) (vecNorm s) := by
  intro ρ
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  obtain ⟨_, _, _, hs_sq, hSR, _, hI⟩ := nonXState_marginals_and_mutualInfo 0 s (fun _ => c) hpsd
  have hr0 : vecNorm (0 : Fin 3 → ℝ) = 0 := by unfold vecNorm vecNormSq; simp
  rw [hr0, HEps_zero_zero, sub_zero] at hSR
  have hspec := Sᵥₙ_fin2x2_eq_of_charpoly ρ _ _ _ _ (eq222_charpoly s c)
  obtain ⟨hl1, hl2, hl3, hl4, hS⟩ := hspec
  have hsc_le : vecNorm s + |c| ≤ 1 := by
    have hsn : 0 ≤ vecNorm s := Real.sqrt_nonneg _
    have h4c : 4 * c ^ 2 + vecNormSq s ≤ (1 - c) ^ 2 := by
      have h1 : Real.sqrt (4 * c ^ 2 + vecNormSq s) ≤ 1 - c := by linarith
      have h2 := mul_self_le_mul_self (Real.sqrt_nonneg _) h1
      rw [Real.mul_self_sqrt (by unfold vecNormSq; positivity), ← sq] at h2
      exact h2
    have hsq_s : vecNorm s ^ 2 = vecNormSq s := Real.sq_sqrt (by unfold vecNormSq; positivity)
    rcases le_total 0 c with hc | hc
    · rw [abs_of_nonneg hc]
      nlinarith [sq_nonneg (vecNorm s + c - 1), hsq_s]
    · rw [abs_of_nonpos hc]
      linarith
  have h2_sub_S : 2 - S_bit ρ =
      (1 / 2) * HEps c (vecNorm s) +
      (1 / 2) * HEps (-c) (Real.sqrt (4 * c ^ 2 + vecNormSq s)) := by
    have hscale4 : ∀ a : ℝ, 0 ≤ a →
        Real.negMulLog (a / 4) = (1 / 4) * Real.negMulLog a + (a / 2) * Real.log 2 := by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0, Real.negMulLog]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        unfold Real.negMulLog
        rw [Real.log_div hap.ne' (by norm_num : (4 : ℝ) ≠ 0),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
    unfold S_bit HEps
    rw [hS, hscale4 _ (by linarith), hscale4 _ (by linarith),
      hscale4 _ (by linarith), hscale4 _ (by linarith)]
    have h1 : 1 + -c + Real.sqrt (4 * c ^ 2 + vecNormSq s) =
        1 - c + Real.sqrt (4 * c ^ 2 + vecNormSq s) := by ring
    have h2 : 1 + -c - Real.sqrt (4 * c ^ 2 + vecNormSq s) =
        1 - c - Real.sqrt (4 * c ^ 2 + vecNormSq s) := by ring
    rw [h1, h2]
    field_simp [hlog2]
    ring
  -- Compute exact classical correlation `J_bit ρ = -HEps 0 |s| + (1/2)(HEps c |s| + HEps (-c) |s|)`.
  have hJ_eq : J_bit ρ = -HEps 0 (vecNorm s) +
      (1 / 2) * (HEps c (vecNorm s) + HEps (-c) (vecNorm s)) := by
    apply le_antisymm
    · unfold J_bit
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      apply classicalCorr_le_of_forall_povmHolevo_le
      intro n Λ
      rw [← div_le_iff₀ (Real.log_pos (by norm_num))]
      have hdecomp : ∀ x : Fin n, ∃ α : ℝ, ∃ w : Fin 3 → ℝ,
          0 ≤ α ∧ vecNormSq w ≤ 1 ∧ (Λ.mats x).mat = (α : ℂ) • blochQubitMat w :=
        fun x => qubit_psd_bloch_decomp (Λ.mats x) (Λ.nonneg x)
      choose α w hα hw hE using hdecomp
      obtain ⟨hsum_α, hsum_w⟩ := povm_bloch_sum_eq Λ α w hE
      let u : Fin n → ℝ := fun x => vecDot s (w x)
      have hu_le : ∀ x : Fin n, |u x| ≤ vecNorm s := by
        intro x
        rw [← Real.sqrt_sq_eq_abs]
        unfold vecNorm
        apply Real.sqrt_le_sqrt
        have hwx := hw x
        unfold vecNormSq at hwx
        unfold u vecDot vecNormSq
        nlinarith [sq_nonneg (s 0 * w x 1 - s 1 * w x 0), sq_nonneg (s 0 * w x 2 - s 2 * w x 0),
          sq_nonneg (s 1 * w x 2 - s 2 * w x 1)]
      have hmean_u : ∑ x : Fin n, (α x / 2) * u x = 0 := by
        have hrew : ∀ x, (α x / 2) * u x =
            s 0 * ((α x / 2) * w x 0) + s 1 * ((α x / 2) * w x 1) + s 2 * ((α x / 2) * w x 2) := by
          intro x; unfold u vecDot; ring
        simp only [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_w]
        ring
      -- For each effect `x`: `|c w_x| ≤ |c|`, and `x ↦ HEps (u_x) x` is increasing on `[0, 1 + u_x]`.
      have hHEps_mono : ∀ ε a b : ℝ, 0 ≤ a → a ≤ b → b ≤ 1 + ε → HEps ε a ≤ HEps ε b := by
        intro ε a b ha hab hb
        by_cases h1e : 1 + ε = 0
        · have ha0 : a = 0 := by linarith
          have hb0 : b = 0 := by linarith
          rw [ha0, hb0]
        · have h1ep : 0 < 1 + ε := lt_of_le_of_ne (by linarith) (Ne.symm h1e)
          have hscale : ∀ y : ℝ, 0 ≤ y → y ≤ 1 + ε →
              HEps ε y = (1 + ε) * HEps 0 (y / (1 + ε)) + (1 + ε) * Real.logb 2 (1 + ε) := by
            intro y hy0 hy1
            unfold HEps Real.negMulLog Real.logb
            have h1 : 1 + 0 + y / (1 + ε) = (1 + ε + y) / (1 + ε) := by field_simp [h1ep.ne']; ring
            have h2 : 1 + 0 - y / (1 + ε) = (1 + ε - y) / (1 + ε) := by field_simp [h1ep.ne']; ring
            rw [h1, h2]
            have ht : ∀ z : ℝ, 0 ≤ z →
                -(z / (1 + ε)) * Real.log (z / (1 + ε)) =
                  -(z * Real.log z - z * Real.log (1 + ε)) / (1 + ε) := by
              intro z hz
              by_cases hz0 : z = 0
              · simp [hz0]
              · rw [Real.log_div (lt_of_le_of_ne hz (Ne.symm hz0)).ne' h1ep.ne']; ring
            rw [ht (1 + ε + y) (by linarith), ht (1 + ε - y) (by linarith)]
            field_simp [h1ep.ne', hlog2]; ring
          rw [hscale a ha (hab.trans hb), hscale b (ha.trans hab) hb]
          have hmono := HEps0_sqrt_strictMono_and_convex.1.monotoneOn
          have hsq_a : a / (1 + ε) = Real.sqrt ((a / (1 + ε)) ^ 2) :=
            (Real.sqrt_sq (div_nonneg ha h1ep.le)).symm
          have hsq_b : b / (1 + ε) = Real.sqrt ((b / (1 + ε)) ^ 2) :=
            (Real.sqrt_sq (div_nonneg (ha.trans hab) h1ep.le)).symm
          rw [hsq_a, hsq_b]
          have hle_sq : (a / (1 + ε)) ^ 2 ≤ (b / (1 + ε)) ^ 2 :=
            sq_le_sq' (by nlinarith [div_nonneg ha h1ep.le, div_nonneg (ha.trans hab) h1ep.le])
              (div_le_div_of_nonneg_right hab h1ep.le)
          have hb_le1 : (b / (1 + ε)) ^ 2 ≤ 1 := by
            have : b / (1 + ε) ≤ 1 := (div_le_one h1ep).mpr hb
            nlinarith [div_nonneg (ha.trans hab) h1ep.le]
          have hH_le := hmono ⟨sq_nonneg _, hle_sq.trans hb_le1⟩ ⟨sq_nonneg _, hb_le1⟩ hle_sq
          nlinarith
      have hhol : povmHolevo ρ Λ / Real.log 2 =
          ∑ x : Fin n, (α x / 2) *
            (HEps (u x) (vecNorm (fun i => 0 + c * w x i)) - (1 + u x) * Real.logb 2 (1 + u x)) := by
        unfold povmHolevo
        rw [sub_div, Finset.sum_div]
        change S_bit ρ.traceRight - _ = _
        rw [hSR]
        have hterm : ∀ x : Fin n,
            ((povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x)) / Real.log 2 =
              (α x / 2) * (1 + u x) -
              (α x / 2) * (HEps (u x) (vecNorm (fun i => 0 + c * w x i)) -
                (1 + u x) * Real.logb 2 (1 + u x)) := by
          intro x
          have h := (nonXState_effect_condEnt_exact 0 s (fun _ => c) hpsd Λ x (α x) (w x)
            (hα x) (hE x)).2.2
          simp only [Pi.zero_apply] at h
          dsimp only [u]
          linarith only [h]
        simp only [hterm, Finset.sum_sub_distrib]
        have hsum_1u : ∑ x : Fin n, (α x / 2) * (1 + u x) = 1 := by
          simp only [mul_add, mul_one, Finset.sum_add_distrib, hsum_α, hmean_u, add_zero]
        rw [hsum_1u]
        ring
      rw [hhol]
      have hstep1 : ∑ x : Fin n, (α x / 2) *
            (HEps (u x) (vecNorm (fun i => 0 + c * w x i)) - (1 + u x) * Real.logb 2 (1 + u x)) ≤
          ∑ x : Fin n, (α x / 2) * (HEps (u x) |c| - (1 + u x) * Real.logb 2 (1 + u x)) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (by linarith only [hα x])
        have hcw_le : vecNorm (fun i => 0 + c * w x i) ≤ |c| := by
          unfold vecNorm vecNormSq
          have h1 : (0 + c * w x 0) ^ 2 + (0 + c * w x 1) ^ 2 + (0 + c * w x 2) ^ 2 =
              c ^ 2 * vecNormSq (w x) := by unfold vecNormSq; ring
          rw [h1]
          have hle : c ^ 2 * vecNormSq (w x) ≤ |c| ^ 2 := by
            rw [sq_abs]; nlinarith only [hw x, sq_nonneg c]
          exact Real.sqrt_le_iff.mpr ⟨abs_nonneg c, hle⟩
        have hc_le_1u : |c| ≤ 1 + u x := by linarith only [(abs_le.mp (hu_le x)).1, hsc_le]
        have hmono_x := hHEps_mono (u x) (vecNorm (fun i => 0 + c * w x i)) |c|
          (Real.sqrt_nonneg _) hcw_le hc_le_1u
        linarith only [hmono_x]
      have hconv := eq222_convex_profile c (vecNorm s) (show 0 ≤ vecNorm s from Real.sqrt_nonneg _) hsc_le
      have hstep2 := convex_zero_mean_le_endpoints (show 0 ≤ vecNorm s from Real.sqrt_nonneg _) hconv
        (fun x => by linarith [hα x]) hsum_α hu_le hmean_u
      have hend : (1 / 2) *
          ((HEps (vecNorm s) |c| - (1 + vecNorm s) * Real.logb 2 (1 + vecNorm s)) +
           (HEps (-vecNorm s) |c| - (1 + -vecNorm s) * Real.logb 2 (1 + -vecNorm s))) =
          -HEps 0 (vecNorm s) + (1 / 2) * (HEps c (vecNorm s) + HEps (-c) (vecNorm s)) := by
        have hsym := HEps_symm_sum (vecNorm s) c
        have hH0 : HEps 0 (vecNorm s) =
            (1 / 2) * (1 + vecNorm s) * Real.logb 2 (1 + vecNorm s) +
            (1 / 2) * (1 - vecNorm s) * Real.logb 2 (1 - vecNorm s) := by
          rw [HEps_eq_logb]; ring
        have h1m : 1 + -vecNorm s = 1 - vecNorm s := by ring
        rw [HEps_abs, HEps_abs, h1m, hH0]
        linarith only [hsym]
      linarith only [hstep1, hstep2, hend]
    · -- Lower bound achieved by projective measurement along `z = s / |s|`.
      have hexists_dir : ∃ z : Fin 3 → ℝ, vecNormSq z = 1 ∧ vecDot s z = vecNorm s := by
        by_cases hs0 : vecNorm s = 0
        · refine ⟨![1, 0, 0], by unfold vecNormSq; norm_num, ?_⟩
          have hsq0 : vecNormSq s = 0 := by
            have := congrArg (· ^ 2) hs0
            rw [vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)] at this
            simpa using this
          unfold vecNormSq at hsq0
          have hs0_0 : s 0 = 0 := by nlinarith only [hsq0, sq_nonneg (s 0), sq_nonneg (s 1), sq_nonneg (s 2)]
          unfold vecDot; simp [hs0_0, hs0]
        · have hsp : 0 < vecNorm s := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hs0)
          refine ⟨fun i => s i / vecNorm s, ?_, ?_⟩
          · unfold vecNormSq
            have h1 : (s 0 / vecNorm s) ^ 2 + (s 1 / vecNorm s) ^ 2 + (s 2 / vecNorm s) ^ 2 =
                vecNormSq s / vecNorm s ^ 2 := by unfold vecNormSq; ring
            rw [h1, vecNorm, Real.sq_sqrt (by unfold vecNormSq; positivity)]
            exact div_self (by intro h; apply hs0; unfold vecNorm; rw [h, Real.sqrt_zero])
          · unfold vecDot
            have h1 : s 0 * (s 0 / vecNorm s) + s 1 * (s 1 / vecNorm s) + s 2 * (s 2 / vecNorm s) =
                vecNormSq s / vecNorm s := by unfold vecNormSq; ring
            rw [h1]
            have hsq : vecNormSq s = vecNorm s ^ 2 :=
              (Real.sq_sqrt (by unfold vecNormSq; positivity)).symm
            rw [hsq]; field_simp [hsp.ne']
      obtain ⟨z, hz, hsz⟩ := hexists_dir
      have hge := classicalCorr_ge_povmHolevo ρ (blochProjPOVM z hz)
      have hproj := nonXState_projMeas_exact 0 s (fun _ => c) z hpsd hz
      have hvp : vecNorm (fun i => (0 : Fin 3 → ℝ) i + c * z i) = |c| := by
        unfold vecNorm vecNormSq
        simp only [Pi.zero_apply]
        have h1 : (0 + c * z 0) ^ 2 + (0 + c * z 1) ^ 2 + (0 + c * z 2) ^ 2 =
            c ^ 2 * vecNormSq z := by unfold vecNormSq; ring
        rw [h1, hz, mul_one, Real.sqrt_sq_eq_abs]
      have hvm : vecNorm (fun i => (0 : Fin 3 → ℝ) i - c * z i) = |c| := by
        unfold vecNorm vecNormSq
        simp only [Pi.zero_apply]
        have h1 : (0 - c * z 0) ^ 2 + (0 - c * z 1) ^ 2 + (0 - c * z 2) ^ 2 =
            c ^ 2 * vecNormSq z := by unfold vecNormSq; ring
        rw [h1, hz, mul_one, Real.sqrt_sq_eq_abs]
      have hGz : GFunc 0 s (fun _ => c) z =
          -HEps 0 (vecNorm s) + (1 / 2) * (HEps c (vecNorm s) + HEps (-c) (vecNorm s)) := by
        unfold GFunc
        rw [hsz, hvp, hvm, HEps_abs, HEps_abs]
        have hsym := HEps_symm_sum (vecNorm s) c
        linarith
      rw [hr0, HEps_zero_zero, hGz] at hproj
      unfold J_bit
      have : -HEps 0 (vecNorm s) + (1 / 2) * (HEps c (vecNorm s) + HEps (-c) (vecNorm s)) =
          povmHolevo ρ (blochProjPOVM z hz) / Real.log 2 := by linarith
      rw [this]
      exact div_le_div_of_nonneg_right hge (Real.log_pos (by norm_num)).le
  have hD : D_bit ρ = I_bit ρ - J_bit ρ := by unfold D_bit I_bit J_bit quantumDiscord; ring
  rw [hD, hI, hr0, HEps_zero_zero, hJ_eq]
  linarith [h2_sub_S]

/-! ### Section 4: Theorem 2.3 (Eq. (2.23)) & Confirmed Counterexample `e001` -/

/-- Exact characteristic polynomial of `nonXMat r 0 ![0, 0, c₃]` (Theorem 2.3(a)). -/
private lemma theorem2_3_partA_charpoly (r : Fin 3 → ℝ) (c₃ : ℝ) :
    let rp := Real.sqrt (r 0 ^ 2 + r 1 ^ 2 + (r 2 + c₃) ^ 2)
    let rm := Real.sqrt (r 0 ^ 2 + r 1 ^ 2 + (r 2 - c₃) ^ 2)
    (nonXMat r 0 ![0, 0, c₃]).charpoly =
      (Polynomial.X - Polynomial.C (((1 + rp) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - rp) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 + rm) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - rm) / 4 : ℝ) : ℂ)) := by
  intro rp rm
  rw [nonXMat_charpoly_eq_det, charpoly_fin4_expand]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv_symm_vals.1,
    finProdFinEquiv_symm_vals.2.1, finProdFinEquiv_symm_vals.2.2.1, finProdFinEquiv_symm_vals.2.2.2,
    nonXMat, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hdiv4 : ∀ x : ℝ, ((x / 4 : ℝ) : ℂ) = (x : ℂ) * (4⁻¹ : ℂ) := fun x => by
    push_cast; ring
  have hmk0' : ({ re := (0 : ℝ) / 4, im := (0 : ℝ) / 4 } : ℂ) = 0 := by apply Complex.ext <;> simp
  simp only [hdiv4, hmk0', sub_self, add_zero, sub_zero, Complex.ofReal_zero,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, map_mul, map_add, map_sub,
    map_one, map_zero, neg_zero, zero_mul, mul_zero]
  set q : Polynomial ℂ := Polynomial.C (4⁻¹ : ℂ)
  set w : Polynomial ℂ := Polynomial.C ({ re := r 0 / 4, im := -r 1 / 4 } : ℂ)
  set wbar : Polynomial ℂ := Polynomial.C ({ re := r 0 / 4, im := r 1 / 4 } : ℂ)
  have hww : w * wbar = (Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2) * q ^ 2 := by
    dsimp only [w, wbar, q]
    rw [← map_mul, ← map_pow, ← map_pow, ← map_add, ← map_pow, ← map_mul]
    congr 1
    apply Complex.ext <;> (simp [sq]; ring)
  have hUp2 : Polynomial.C ((rp : ℂ)) ^ 2 =
      Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2 +
      (Polynomial.C (r 2 : ℂ) + Polynomial.C (c₃ : ℂ)) ^ 2 := by
    have hsq : ((rp : ℂ)) ^ 2 = (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 + ((r 2 : ℂ) + (c₃ : ℂ)) ^ 2 := by
      exact_mod_cast (show rp ^ 2 = r 0 ^ 2 + r 1 ^ 2 + (r 2 + c₃) ^ 2 by
        dsimp only [rp]; exact Real.sq_sqrt (by positivity))
    rw [← map_pow, hsq]
    simp only [map_add, map_pow]
  have hUm2 : Polynomial.C ((rm : ℂ)) ^ 2 =
      Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2 +
      (Polynomial.C (r 2 : ℂ) - Polynomial.C (c₃ : ℂ)) ^ 2 := by
    have hsq : ((rm : ℂ)) ^ 2 = (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 + ((r 2 : ℂ) - (c₃ : ℂ)) ^ 2 := by
      exact_mod_cast (show rm ^ 2 = r 0 ^ 2 + r 1 ^ 2 + (r 2 - c₃) ^ 2 by
        dsimp only [rm]; exact Real.sq_sqrt (by positivity))
    rw [← map_pow, hsq]
    simp only [map_add, map_sub, map_pow]
  have hrhs1 :
      (Polynomial.X - (1 + Polynomial.C (rp : ℂ)) * q) *
      (Polynomial.X - (1 - Polynomial.C (rp : ℂ)) * q) =
      (Polynomial.X - q) ^ 2 - Polynomial.C (rp : ℂ) ^ 2 * q ^ 2 := by ring
  have hrhs2 :
      (Polynomial.X - (1 + Polynomial.C (rm : ℂ)) * q) *
      (Polynomial.X - (1 - Polynomial.C (rm : ℂ)) * q) =
      (Polynomial.X - q) ^ 2 - Polynomial.C (rm : ℂ) ^ 2 * q ^ 2 := by ring
  rw [mul_assoc, hrhs2, ← mul_assoc, hrhs1, hUp2, hUm2]
  linear_combination
    (-(Polynomial.X - (1 + Polynomial.C (r 2 : ℂ) - Polynomial.C (c₃ : ℂ)) * q) *
        (Polynomial.X - (1 - Polynomial.C (r 2 : ℂ) + Polynomial.C (c₃ : ℂ)) * q) -
      (Polynomial.X - (1 + Polynomial.C (r 2 : ℂ) + Polynomial.C (c₃ : ℂ)) * q) *
        (Polynomial.X - (1 - Polynomial.C (r 2 : ℂ) - Polynomial.C (c₃ : ℂ)) * q) +
      w * wbar + (Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2) * q ^ 2) * hww

/-- **Theorem 2.3 part (a) (p. 6)**: When `s = 0` and `c₁ = c₂ = 0`, the state is quantum-classical
on qubit `B`, so both the projective and **general-POVM** quantum discord vanish identically:
`D_bit ρ = 0` (and `max G(z) = (1/2)(H_0(√(r₁² + r₂² + (r₃ + c₃)²)) + H_0(√(r₁² + r₂² + (r₃ - c₃)²)))`). -/
theorem theorem2_3_partA_exact (r : Fin 3 → ℝ) (c₃ : ℝ)
    (hpsd : (nonXMat r 0 ![0, 0, c₃]).PosSemidef) :
    let ρ := nonXState r 0 ![0, 0, c₃] hpsd
    let rp := Real.sqrt (r 0 ^ 2 + r 1 ^ 2 + (r 2 + c₃) ^ 2)
    let rm := Real.sqrt (r 0 ^ 2 + r 1 ^ 2 + (r 2 - c₃) ^ 2)
    J_bit ρ = -HEps 0 (vecNorm r) + (1 / 2) * (HEps 0 rp + HEps 0 rm) ∧
    D_bit ρ = 0 := by
  intro ρ rp rm
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  obtain ⟨_, _, _, _, hSR, _, hI⟩ := nonXState_marginals_and_mutualInfo r 0 ![0, 0, c₃] hpsd
  have hspec := Sᵥₙ_fin2x2_eq_of_charpoly ρ _ _ _ _ (theorem2_3_partA_charpoly r c₃)
  obtain ⟨hl1, hl2, hl3, hl4, hS⟩ := hspec
  have h2_sub_S : 2 - S_bit ρ = (1 / 2) * (HEps 0 rp + HEps 0 rm) := by
    have hscale4 : ∀ a : ℝ, 0 ≤ a →
        Real.negMulLog (a / 4) = (1 / 4) * Real.negMulLog a + (a / 2) * Real.log 2 := by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0, Real.negMulLog]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        unfold Real.negMulLog
        rw [Real.log_div hap.ne' (by norm_num : (4 : ℝ) ≠ 0),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
    unfold S_bit HEps
    dsimp only [rp, rm]
    rw [hS, hscale4 _ (by linarith only [hl1]), hscale4 _ (by linarith only [hl2]),
      hscale4 _ (by linarith only [hl3]), hscale4 _ (by linarith only [hl4])]
    simp only [add_zero]
    field_simp [hlog2]
    ring
  have hs0 : vecNorm (0 : Fin 3 → ℝ) = 0 := by unfold vecNorm vecNormSq; simp
  have hI_val : I_bit ρ = -HEps 0 (vecNorm r) + (1 / 2) * (HEps 0 rp + HEps 0 rm) := by
    rw [hI, hs0, HEps_zero_zero]; linarith [h2_sub_S]
  -- Lower bound: projective measurement along `z = (0, 0, 1)` achieves `I_bit ρ`!
  have hJ_ge : I_bit ρ ≤ J_bit ρ := by
    let ez : Fin 3 → ℝ := ![0, 0, 1]
    have hez : vecNormSq ez = 1 := by unfold vecNormSq; norm_num [ez]
    have hge := classicalCorr_ge_povmHolevo ρ (blochProjPOVM ez hez)
    have hproj := nonXState_projMeas_exact r 0 ![0, 0, c₃] ez hpsd hez
    have hGz : GFunc r 0 ![0, 0, c₃] ez = (1 / 2) * (HEps 0 rp + HEps 0 rm) := by
      unfold GFunc
      have hsz : vecDot 0 ez = 0 := by unfold vecDot; simp
      have hvp : vecNorm (fun i => r i + (![0, 0, c₃] : Fin 3 → ℝ) i * ez i) = rp := by
        unfold vecNorm vecNormSq; dsimp only [rp, ez]; simp
      have hvm : vecNorm (fun i => r i - (![0, 0, c₃] : Fin 3 → ℝ) i * ez i) = rm := by
        unfold vecNorm vecNormSq; dsimp only [rm, ez]; simp
      rw [hsz, neg_zero, HEps_zero_zero, hvp, hvm]
      ring
    rw [hGz] at hproj
    unfold J_bit
    rw [hI_val, ← hproj]
    exact div_le_div_of_nonneg_right hge (Real.log_pos (by norm_num)).le
  -- Upper bound: `D_bit ρ ≥ 0` universally (`J_bit ρ ≤ I_bit ρ`) from data processing!
  have hD_nn : 0 ≤ D_bit ρ := by
    unfold D_bit
    exact div_nonneg (quantumDiscord_nonneg ρ).2.2.2 (Real.log_pos (by norm_num)).le
  have hD_eq : D_bit ρ = I_bit ρ - J_bit ρ := by unfold D_bit I_bit J_bit quantumDiscord; ring
  refine ⟨by linarith, by linarith⟩

/-- Printed Eq. (2.23) of Theorem 2.3 part (b) (`r = 0, c₁ = c₂ = 0`, p. 6):
`H_{ε=0}(|s| / √(s₁² + s₂² + (c₃ + s₃)²))`. -/
noncomputable def printedEq223 (s : Fin 3 → ℝ) (c₃ : ℝ) : ℝ :=
  HEps 0 (vecNorm s / Real.sqrt (s 0 ^ 2 + s 1 ^ 2 + (c₃ + s 2) ^ 2))

/-- **Confirmed Counterexample `e001` (Sec. 2, Theorem 2.3 part (b), Eq. (2.23), p. 6)**:
When `r = 0` and `c₁ = c₂ = 0`, Eq. (2.23) claims `Q(ρ) = H_{ε=0}(|s| / √(s₁² + s₂² + (c₃ + s₃)²))`.
This is false even on diagonal states where true quantum discord vanishes identically:
1. On the valid **product state** `r = 0, s = (0, 0, 1/2), c = 0`, `D_bit ρ = 0`, whereas printed
   Eq. (2.23) evaluates to `H_{ε=0}(1) = 1 ≠ 0`.
2. On the valid **correlated classical-classical state** `r = 0, s = (0, 0, 1/2), c = (0, 0, 1/4)`,
   `D_bit ρ = 0`, whereas printed Eq. (2.23) evaluates to `H_{ε=0}(2/3) > 0`. -/
theorem erratum_theorem2_3_partB_refuted :
    (∃ hpsd : (nonXMat 0 ![0, 0, 1 / 2] ![0, 0, 0]).PosSemidef,
      D_bit (nonXState 0 ![0, 0, 1 / 2] ![0, 0, 0] hpsd) = 0 ∧
      printedEq223 ![0, 0, 1 / 2] 0 = 1 ∧
      D_bit (nonXState 0 ![0, 0, 1 / 2] ![0, 0, 0] hpsd) ≠ printedEq223 ![0, 0, 1 / 2] 0) ∧
    (∃ hpsd : (nonXMat 0 ![0, 0, 1 / 2] ![0, 0, 1 / 4]).PosSemidef,
      D_bit (nonXState 0 ![0, 0, 1 / 2] ![0, 0, 1 / 4] hpsd) = 0 ∧
      0 < printedEq223 ![0, 0, 1 / 2] (1 / 4) ∧
      D_bit (nonXState 0 ![0, 0, 1 / 2] ![0, 0, 1 / 4] hpsd) ≠
        printedEq223 ![0, 0, 1 / 2] (1 / 4)) := by
  -- Helper: any diagonal state `r = 0, s = (0, 0, s₃), c = (0, 0, c₃)` has `D_bit ρ = 0`!
  have hdiag_D0 : ∀ (s₃ c₃ : ℝ) (hpsd : (nonXMat 0 ![0, 0, s₃] ![0, 0, c₃]).PosSemidef),
      D_bit (nonXState 0 ![0, 0, s₃] ![0, 0, c₃] hpsd) = 0 := by
    intro s₃ c₃ hpsd
    let ρ := nonXState 0 ![0, 0, s₃] ![0, 0, c₃] hpsd
    let ez : Fin 3 → ℝ := ![0, 0, 1]
    have hez : vecNormSq ez = 1 := by unfold vecNormSq; norm_num [ez]
    -- `ρ` is diagonal with entries `(1+s₃+c₃)/4, (1-s₃-c₃)/4, (1+s₃-c₃)/4, (1-s₃+c₃)/4`.
    have hdiag_m : ρ.m = Matrix.diagonal (fun ab : Fin 2 × Fin 2 =>
        match ab with
        | (0, 0) => (((1 + s₃ + c₃) / 4 : ℝ) : ℂ)
        | (0, 1) => (((1 - s₃ - c₃) / 4 : ℝ) : ℂ)
        | (1, 0) => (((1 + s₃ - c₃) / 4 : ℝ) : ℂ)
        | (1, 1) => (((1 - s₃ + c₃) / 4 : ℝ) : ℂ)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      change nonXMat 0 ![0, 0, s₃] ![0, 0, c₃] (a₁, b₁) (a₂, b₂) = _
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        (simp [nonXMat]; try (apply Complex.ext <;> simp))
    have hchar : ρ.m.charpoly =
        (Polynomial.X - Polynomial.C (((1 + s₃ + c₃) / 4 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C (((1 - s₃ - c₃) / 4 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C (((1 + s₃ - c₃) / 4 : ℝ) : ℂ)) *
        (Polynomial.X - Polynomial.C (((1 - s₃ + c₃) / 4 : ℝ) : ℂ)) := by
      rw [hdiag_m, Matrix.charpoly_diagonal, Fintype.prod_prod_type, Fin.prod_univ_two,
        Fin.prod_univ_two, Fin.prod_univ_two]
      ring
    obtain ⟨h1, h2, h3, h4, hS⟩ := Sᵥₙ_fin2x2_eq_of_charpoly ρ _ _ _ _ hchar
    obtain ⟨_, _, _, _, _, _, hI⟩ := nonXState_marginals_and_mutualInfo 0 ![0, 0, s₃] ![0, 0, c₃] hpsd
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hscale4 : ∀ a : ℝ, 0 ≤ a →
        Real.negMulLog (a / 4) = (1 / 4) * Real.negMulLog a + (a / 2) * Real.log 2 := by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0, Real.negMulLog]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        unfold Real.negMulLog
        rw [Real.log_div hap.ne' (by norm_num : (4 : ℝ) ≠ 0),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
    have h2S : 2 - S_bit ρ = (1 / 2) * HEps s₃ c₃ + (1 / 2) * HEps (-s₃) c₃ := by
      unfold S_bit HEps
      rw [hS, hscale4 _ (by linarith), hscale4 _ (by linarith),
        hscale4 _ (by linarith), hscale4 _ (by linarith)]
      have ha : 1 + -s₃ + c₃ = 1 - s₃ + c₃ := by ring
      have hb : 1 + -s₃ - c₃ = 1 - s₃ - c₃ := by ring
      rw [ha, hb]
      field_simp [hlog2]; ring
    have hproj := nonXState_projMeas_exact 0 ![0, 0, s₃] ![0, 0, c₃] ez hpsd hez
    have hGz : GFunc 0 ![0, 0, s₃] ![0, 0, c₃] ez =
        -HEps 0 s₃ + (1 / 2) * HEps s₃ c₃ + (1 / 2) * HEps (-s₃) c₃ := by
      unfold GFunc
      have hsz : vecDot ![0, 0, s₃] ez = s₃ := by unfold vecDot; simp [ez]
      have hvp : vecNorm (fun i => (0 : Fin 3 → ℝ) i + (![0, 0, c₃] : Fin 3 → ℝ) i * ez i) = |c₃| := by
        unfold vecNorm vecNormSq; simp [ez, Real.sqrt_sq_eq_abs]
      have hvm : vecNorm (fun i => (0 : Fin 3 → ℝ) i - (![0, 0, c₃] : Fin 3 → ℝ) i * ez i) = |c₃| := by
        unfold vecNorm vecNormSq; simp [ez, Real.sqrt_sq_eq_abs]
      rw [hsz, hvp, hvm, HEps_abs, HEps_abs]
    have hr0 : vecNorm (0 : Fin 3 → ℝ) = 0 := by unfold vecNorm vecNormSq; simp
    have hsn : vecNorm ![0, 0, s₃] = |s₃| := by
      unfold vecNorm vecNormSq; simp [Real.sqrt_sq_eq_abs]
    rw [hr0, HEps_zero_zero, hGz] at hproj
    have hI_eq : I_bit ρ = povmHolevo ρ (blochProjPOVM ez hez) / Real.log 2 := by
      rw [hI, hr0, hsn, HEps_zero_zero, HEps_abs, hproj]
      linarith [h2S]
    have hJ_ge : I_bit ρ ≤ J_bit ρ := by
      rw [hI_eq]
      exact div_le_div_of_nonneg_right (classicalCorr_ge_povmHolevo ρ (blochProjPOVM ez hez))
        (Real.log_pos (by norm_num)).le
    have hD_nn : 0 ≤ D_bit ρ :=
      div_nonneg (quantumDiscord_nonneg ρ).2.2.2 (Real.log_pos (by norm_num)).le
    have hD_eq : D_bit ρ = I_bit ρ - J_bit ρ := by unfold D_bit I_bit J_bit quantumDiscord; ring
    linarith
  constructor
  · have hpsd : (nonXMat 0 ![0, 0, 1 / 2] ![0, 0, 0]).PosSemidef := by
      have hdiag : nonXMat 0 ![0, 0, 1 / 2] ![0, 0, 0] = Matrix.diagonal (fun ab : Fin 2 × Fin 2 =>
          match ab with
          | (0, 0) => (((3 / 8 : ℝ)) : ℂ) | (0, 1) => (((1 / 8 : ℝ)) : ℂ)
          | (1, 0) => (((3 / 8 : ℝ)) : ℂ) | (1, 1) => (((1 / 8 : ℝ)) : ℂ)) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
          (apply Complex.ext
           · simp [nonXMat]; try norm_num
           · simp [nonXMat])
      rw [hdiag, Matrix.posSemidef_diagonal_iff]
      rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> (simp [Complex.nonneg_iff]; try norm_num)
    have hD := hdiag_D0 (1 / 2) 0 hpsd
    have hpr : printedEq223 ![0, 0, 1 / 2] 0 = 1 := by
      unfold printedEq223 vecNorm vecNormSq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      norm_num [HEps_zero_one]
    exact ⟨hpsd, hD, hpr, by rw [hD, hpr]; norm_num⟩
  · have hpsd : (nonXMat 0 ![0, 0, 1 / 2] ![0, 0, 1 / 4]).PosSemidef := by
      have hdiag : nonXMat 0 ![0, 0, 1 / 2] ![0, 0, 1 / 4] = Matrix.diagonal (fun ab : Fin 2 × Fin 2 =>
          match ab with
          | (0, 0) => (((7 / 16 : ℝ)) : ℂ) | (0, 1) => (((1 / 16 : ℝ)) : ℂ)
          | (1, 0) => (((5 / 16 : ℝ)) : ℂ) | (1, 1) => (((3 / 16 : ℝ)) : ℂ)) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
          (apply Complex.ext
           · simp [nonXMat]; try norm_num
           · simp [nonXMat])
      rw [hdiag, Matrix.posSemidef_diagonal_iff]
      rintro ⟨a, b⟩; fin_cases a <;> fin_cases b <;> (simp [Complex.nonneg_iff]; try norm_num)
    have hD := hdiag_D0 (1 / 2) (1 / 4) hpsd
    have hpr_pos : 0 < printedEq223 ![0, 0, 1 / 2] (1 / 4) := by
      unfold printedEq223 vecNorm vecNormSq
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]
      have hval : Real.sqrt (0 ^ 2 + 0 ^ 2 + (1 / 2 : ℝ) ^ 2) /
          Real.sqrt (0 ^ 2 + 0 ^ 2 + (1 / 4 + 1 / 2 : ℝ) ^ 2) = Real.sqrt (4 / 9) := by
        rw [show (0 : ℝ) ^ 2 + 0 ^ 2 + (1 / 2 : ℝ) ^ 2 = (1 / 2) ^ 2 by norm_num,
          show (0 : ℝ) ^ 2 + 0 ^ 2 + (1 / 4 + 1 / 2 : ℝ) ^ 2 = (3 / 4) ^ 2 by norm_num,
          show (4 / 9 : ℝ) = (2 / 3) ^ 2 by norm_num,
          Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num), Real.sqrt_sq (by norm_num)]
        norm_num
      rw [hval]
      have hlt : HEps 0 (Real.sqrt 0) < HEps 0 (Real.sqrt (4 / 9)) :=
        HEps0_sqrt_strictMono_and_convex.1
          (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
          (show (4 / 9 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
      rwa [Real.sqrt_zero, HEps_zero_zero] at hlt
    exact ⟨hpsd, hD, hpr_pos, by rw [hD]; linarith⟩

/-! ### Section 5: Theorem 2.4 (`s = 0, c₃ = 0, c₁ = c₂ = c`, Eq. (2.24)) -/

/-- Exact characteristic polynomial of `nonXMat r 0 ![c, c, 0]` (Theorem 2.4, Eq. (2.24)). -/
private lemma theorem2_4_charpoly (r : Fin 3 → ℝ) (c : ℝ) :
    let rp2 := r 0 ^ 2 + r 1 ^ 2
    let Δ := Real.sqrt (c ^ 4 + c ^ 2 * rp2)
    let αp := Real.sqrt (2 * c ^ 2 + rp2 + r 2 ^ 2 + 2 * Δ)
    let αm := Real.sqrt (2 * c ^ 2 + rp2 + r 2 ^ 2 - 2 * Δ)
    (nonXMat r 0 ![c, c, 0]).charpoly =
      (Polynomial.X - Polynomial.C (((1 + αp) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - αp) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 + αm) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - αm) / 4 : ℝ) : ℂ)) := by
  intro rp2 Δ αp αm
  rw [nonXMat_charpoly_eq_det, charpoly_fin4_expand]
  have hΔ_le : 2 * Δ ≤ 2 * c ^ 2 + rp2 + r 2 ^ 2 := by
    have h1 : (2 * Δ) ^ 2 ≤ (2 * c ^ 2 + rp2 + r 2 ^ 2) ^ 2 := by
      have hsqΔ : Δ ^ 2 = c ^ 4 + c ^ 2 * rp2 := Real.sq_sqrt (by dsimp only [rp2]; positivity)
      have h4 : (2 * Δ) ^ 2 = 4 * (c ^ 4 + c ^ 2 * rp2) := by linear_combination 4 * hsqΔ
      rw [h4]
      dsimp only [rp2]
      nlinarith [sq_nonneg rp2, sq_nonneg (r 2 ^ 2), sq_nonneg (2 * c ^ 2)]
    exact le_of_sq_le_sq h1 (by dsimp only [rp2]; positivity)
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv_symm_vals.1,
    finProdFinEquiv_symm_vals.2.1, finProdFinEquiv_symm_vals.2.2.1, finProdFinEquiv_symm_vals.2.2.2,
    nonXMat, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
  have hdiv4 : ∀ x : ℝ, ((x / 4 : ℝ) : ℂ) = (x : ℂ) * (4⁻¹ : ℂ) := fun x => by
    push_cast; ring
  have hmk0' : ({ re := (0 : ℝ) / 4, im := (0 : ℝ) / 4 } : ℂ) = 0 := by apply Complex.ext <;> simp
  simp only [hdiv4, hmk0', sub_self, add_zero, sub_zero, Complex.ofReal_zero,
    Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_one, map_mul, map_add, map_sub,
    map_one, map_zero, neg_zero, zero_mul, mul_zero]
  set q : Polynomial ℂ := Polynomial.C (4⁻¹ : ℂ)
  set w : Polynomial ℂ := Polynomial.C ({ re := r 0 / 4, im := -r 1 / 4 } : ℂ)
  set wbar : Polynomial ℂ := Polynomial.C ({ re := r 0 / 4, im := r 1 / 4 } : ℂ)
  have hww : w * wbar = (Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2) * q ^ 2 := by
    dsimp only [w, wbar, q]
    rw [← map_mul, ← map_pow, ← map_pow, ← map_add, ← map_pow, ← map_mul]
    congr 1
    apply Complex.ext <;> (simp [sq]; ring)
  have hαp2 : Polynomial.C ((αp : ℂ)) ^ 2 =
      2 * Polynomial.C (c : ℂ) ^ 2 + Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2 +
      Polynomial.C (r 2 : ℂ) ^ 2 + 2 * Polynomial.C (Δ : ℂ) := by
    have hsq : ((αp : ℂ)) ^ 2 = 2 * (c : ℂ) ^ 2 + (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 +
        (r 2 : ℂ) ^ 2 + 2 * (Δ : ℂ) := by
      exact_mod_cast (show αp ^ 2 = 2 * c ^ 2 + r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 + 2 * Δ by
        dsimp only [αp, rp2]; rw [Real.sq_sqrt (by positivity)]; ring)
    rw [← map_pow, hsq]
    simp only [map_add, map_mul, map_pow, map_ofNat]
  have hαm2 : Polynomial.C ((αm : ℂ)) ^ 2 =
      2 * Polynomial.C (c : ℂ) ^ 2 + Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2 +
      Polynomial.C (r 2 : ℂ) ^ 2 - 2 * Polynomial.C (Δ : ℂ) := by
    have hsq : ((αm : ℂ)) ^ 2 = 2 * (c : ℂ) ^ 2 + (r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2 +
        (r 2 : ℂ) ^ 2 - 2 * (Δ : ℂ) := by
      exact_mod_cast (show αm ^ 2 = 2 * c ^ 2 + r 0 ^ 2 + r 1 ^ 2 + r 2 ^ 2 - 2 * Δ by
        dsimp only [αm, rp2]; rw [Real.sq_sqrt (by linarith)]; ring)
    rw [← map_pow, hsq]
    simp only [map_add, map_sub, map_mul, map_pow, map_ofNat]
  have hΔ2 : Polynomial.C ((Δ : ℂ)) ^ 2 =
      Polynomial.C (c : ℂ) ^ 4 + Polynomial.C (c : ℂ) ^ 2 *
      (Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2) := by
    have hsq : ((Δ : ℂ)) ^ 2 = (c : ℂ) ^ 4 + (c : ℂ) ^ 2 * ((r 0 : ℂ) ^ 2 + (r 1 : ℂ) ^ 2) := by
      exact_mod_cast (show Δ ^ 2 = c ^ 4 + c ^ 2 * (r 0 ^ 2 + r 1 ^ 2) by
        dsimp only [Δ, rp2]; exact Real.sq_sqrt (by positivity))
    rw [← map_pow, hsq]
    simp only [map_add, map_mul, map_pow]
  have hrhs1 :
      (Polynomial.X - (1 + Polynomial.C (αp : ℂ)) * q) *
      (Polynomial.X - (1 - Polynomial.C (αp : ℂ)) * q) =
      (Polynomial.X - q) ^ 2 - Polynomial.C (αp : ℂ) ^ 2 * q ^ 2 := by ring
  have hrhs2 :
      (Polynomial.X - (1 + Polynomial.C (αm : ℂ)) * q) *
      (Polynomial.X - (1 - Polynomial.C (αm : ℂ)) * q) =
      (Polynomial.X - q) ^ 2 - Polynomial.C (αm : ℂ) ^ 2 * q ^ 2 := by ring
  rw [mul_assoc, hrhs2, ← mul_assoc, hrhs1, hαp2, hαm2]
  have hrhs3 :
      ((Polynomial.X - q) ^ 2 -
        (2 * Polynomial.C (c : ℂ) ^ 2 + Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2 +
          Polynomial.C (r 2 : ℂ) ^ 2 + 2 * Polynomial.C (Δ : ℂ)) * q ^ 2) *
      ((Polynomial.X - q) ^ 2 -
        (2 * Polynomial.C (c : ℂ) ^ 2 + Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2 +
          Polynomial.C (r 2 : ℂ) ^ 2 - 2 * Polynomial.C (Δ : ℂ)) * q ^ 2) =
      ((Polynomial.X - q) ^ 2 -
        (2 * Polynomial.C (c : ℂ) ^ 2 + Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2 +
          Polynomial.C (r 2 : ℂ) ^ 2) * q ^ 2) ^ 2 -
      4 * Polynomial.C (Δ : ℂ) ^ 2 * q ^ 4 := by ring
  rw [hrhs3, hΔ2]
  linear_combination
    (-2 * (Polynomial.X - (1 + Polynomial.C (r 2 : ℂ)) * q) *
        (Polynomial.X - (1 - Polynomial.C (r 2 : ℂ)) * q) +
      w * wbar + (Polynomial.C (r 0 : ℂ) ^ 2 + Polynomial.C (r 1 : ℂ) ^ 2) * q ^ 2) * hww

/-- **Theorem 2.4 (Eq. (2.24), p. 6)**:
For `s = 0, c₃ = 0, c₁ = c₂ = c`, the exact **general-POVM** (and projective) quantum discord is:
`D_bit ρ = (1/2) [H_0(α_+) + H_0(α_-) - H_0(β_+) - H_0(β_-)]`,
where `α_± = √(2 c² + r₁² + r₂² + r₃² ± 2 √(c⁴ + c²(r₁² + r₂²)))` and
`β_± = √((√(r₁² + r₂²) ± c)² + r₃²)` (which equals the paper's coordinate expression
`√((r₁ ± r₁ c / √(r₁² + r₂²))² + (r₂ ± r₂ c / √(r₁² + r₂²))² + r₃²)` whenever `r₁² + r₂² > 0`). -/
theorem theorem2_4_exact_discord (r : Fin 3 → ℝ) (c : ℝ)
    (hpsd : (nonXMat r 0 ![c, c, 0]).PosSemidef) :
    let ρ := nonXState r 0 ![c, c, 0] hpsd
    let rp2 := r 0 ^ 2 + r 1 ^ 2
    let rp := Real.sqrt rp2
    let αp := Real.sqrt (2 * c ^ 2 + rp2 + r 2 ^ 2 + 2 * Real.sqrt (c ^ 4 + c ^ 2 * rp2))
    let αm := Real.sqrt (2 * c ^ 2 + rp2 + r 2 ^ 2 - 2 * Real.sqrt (c ^ 4 + c ^ 2 * rp2))
    let βp := Real.sqrt ((rp + c) ^ 2 + r 2 ^ 2)
    let βm := Real.sqrt ((rp - c) ^ 2 + r 2 ^ 2)
    J_bit ρ = -HEps 0 (vecNorm r) + (1 / 2) * (HEps 0 βp + HEps 0 βm) ∧
    D_bit ρ = (1 / 2) * (HEps 0 αp + HEps 0 αm - HEps 0 βp - HEps 0 βm) ∧
    (0 < rp2 →
      βp = Real.sqrt ((r 0 + r 0 * c / rp) ^ 2 + (r 1 + r 1 * c / rp) ^ 2 + r 2 ^ 2) ∧
      βm = Real.sqrt ((r 0 - r 0 * c / rp) ^ 2 + (r 1 - r 1 * c / rp) ^ 2 + r 2 ^ 2)) := by
  intro ρ rp2 rp αp αm βp βm
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  obtain ⟨_, _, _, _, hSR, _, hI⟩ := nonXState_marginals_and_mutualInfo r 0 ![c, c, 0] hpsd
  have hspec := Sᵥₙ_fin2x2_eq_of_charpoly ρ _ _ _ _ (theorem2_4_charpoly r c)
  obtain ⟨hl1, hl2, hl3, hl4, hS⟩ := hspec
  -- From `hλ2 : 0 ≤ (1 - αp) / 4`, deduce `αp ≤ 1`, hence `(rp + |c|)² + r₂² ≤ αp² ≤ 1`!
  have hαp_le1 : αp ≤ 1 := by linarith
  have hβ_le1 : (rp + |c|) ^ 2 + r 2 ^ 2 ≤ 1 := by
    have hαp_sq : αp ^ 2 ≤ 1 := by nlinarith [Real.sqrt_nonneg (2 * c ^ 2 + rp2 + r 2 ^ 2 + 2 * Real.sqrt (c ^ 4 + c ^ 2 * rp2))]
    have hαp_eq : αp ^ 2 = 2 * c ^ 2 + rp2 + r 2 ^ 2 + 2 * Real.sqrt (c ^ 4 + c ^ 2 * rp2) :=
      Real.sq_sqrt (by dsimp only [rp2]; positivity)
    have hrt_ge : |c| * rp ≤ Real.sqrt (c ^ 4 + c ^ 2 * rp2) := by
      rw [Real.le_sqrt (by positivity) (by dsimp only [rp2]; positivity)]
      have hrp_sq : rp ^ 2 = rp2 := Real.sq_sqrt (by dsimp only [rp2]; positivity)
      rw [mul_pow, sq_abs, hrp_sq]
      nlinarith [sq_nonneg (c ^ 2)]
    have hrp_sq : rp ^ 2 = rp2 := Real.sq_sqrt (by dsimp only [rp2]; positivity)
    have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c
    nlinarith
  have h2_sub_S : 2 - S_bit ρ = (1 / 2) * (HEps 0 αp + HEps 0 αm) := by
    have hscale4 : ∀ a : ℝ, 0 ≤ a →
        Real.negMulLog (a / 4) = (1 / 4) * Real.negMulLog a + (a / 2) * Real.log 2 := by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0, Real.negMulLog]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        unfold Real.negMulLog
        rw [Real.log_div hap.ne' (by norm_num : (4 : ℝ) ≠ 0),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
    unfold S_bit HEps
    dsimp only [αp, αm, rp2]
    rw [hS, hscale4 _ (by linarith only [hl1]), hscale4 _ (by linarith only [hl2]),
      hscale4 _ (by linarith only [hl3]), hscale4 _ (by linarith only [hl4])]
    simp only [add_zero]
    field_simp [hlog2]
    ring
  -- Compute exact `J_bit ρ = -HEps 0 |r| + (1/2)(HEps 0 βp + HEps 0 βm)` over ALL finite-outcome POVMs!
  have hJ_eq : J_bit ρ = -HEps 0 (vecNorm r) + (1 / 2) * (HEps 0 βp + HEps 0 βm) := by
    apply le_antisymm
    · unfold J_bit
      rw [div_le_iff₀ (Real.log_pos (by norm_num))]
      apply classicalCorr_le_of_forall_povmHolevo_le
      intro n Λ
      rw [← div_le_iff₀ (Real.log_pos (by norm_num))]
      have hdecomp : ∀ x : Fin n, ∃ α : ℝ, ∃ w : Fin 3 → ℝ,
          0 ≤ α ∧ vecNormSq w ≤ 1 ∧ (Λ.mats x).mat = (α : ℂ) • blochQubitMat w :=
        fun x => qubit_psd_bloch_decomp (Λ.mats x) (Λ.nonneg x)
      choose α w hα hw hE using hdecomp
      obtain ⟨hsum_α, hsum_w⟩ := povm_bloch_sum_eq Λ α w hE
      have hterm_eq : ∀ x : Fin n,
          ((povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x)) / Real.log 2 =
            (α x / 2) * (1 - HEps 0 (vecNorm (fun i => r i + (![c, c, 0] : Fin 3 → ℝ) i * w x i))) := by
        intro x
        have h := (nonXState_effect_condEnt_exact r 0 ![c, c, 0] hpsd Λ x (α x) (w x)
          (hα x) (hE x)).2.2
        have hu0 : vecDot 0 (w x) = 0 := by unfold vecDot; simp
        rw [hu0] at h
        simpa [Real.logb] using h
      have hhol : povmHolevo ρ Λ / Real.log 2 =
          -HEps 0 (vecNorm r) +
            ∑ x : Fin n, (α x / 2) *
              HEps 0 (vecNorm (fun i => r i + (![c, c, 0] : Fin 3 → ℝ) i * w x i)) := by
        unfold povmHolevo
        rw [sub_div, Finset.sum_div]
        change S_bit ρ.traceRight - _ = _
        rw [hSR]
        simp only [hterm_eq, mul_sub, mul_one, Finset.sum_sub_distrib, hsum_α]
        ring
      rw [hhol]
      obtain ⟨hmono_H, hconv_H⟩ := HEps0_sqrt_strictMono_and_convex
      let t : Fin n → ℝ := fun x => r 0 * w x 0 + r 1 * w x 1
      have ht_le : ∀ x : Fin n, |t x| ≤ rp := by
        intro x
        rw [← Real.sqrt_sq_eq_abs]
        dsimp only [rp, rp2]
        apply Real.sqrt_le_sqrt
        have hwx := hw x
        unfold vecNormSq at hwx
        dsimp only [t]
        nlinarith [sq_nonneg (r 0 * w x 1 - r 1 * w x 0), sq_nonneg (w x 2)]
      have hmean_t : ∑ x : Fin n, (α x / 2) * t x = 0 := by
        have hrew : ∀ x, (α x / 2) * t x =
            r 0 * ((α x / 2) * w x 0) + r 1 * ((α x / 2) * w x 1) := by
          intro x; dsimp only [t]; ring
        simp only [hrew, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_w]
        ring
      have hsq_le : ∀ x : Fin n,
          vecNormSq (fun i => r i + (![c, c, 0] : Fin 3 → ℝ) i * w x i) ≤
            rp2 + r 2 ^ 2 + c ^ 2 + 2 * c * t x := by
        intro x
        have hwx := hw x
        unfold vecNormSq at hwx ⊢
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
        dsimp only [rp2, t]
        nlinarith only [hwx, sq_nonneg c, sq_nonneg (w x 2)]
      have hrp_sq : rp ^ 2 = rp2 := Real.sq_sqrt (by dsimp only [rp2]; positivity)
      have harg_le1 : ∀ s ∈ Set.Icc (-rp) rp,
          rp2 + r 2 ^ 2 + c ^ 2 + 2 * c * s ∈ Set.Icc (0 : ℝ) 1 := by
        intro s hs
        have hcs : |c * s| ≤ |c| * rp := by
          rw [abs_mul]
          exact mul_le_mul_of_nonneg_left (abs_le.mpr hs) (abs_nonneg c)
        have hcs2 := abs_le.mp hcs
        have hc2 : |c| ^ 2 = c ^ 2 := sq_abs c
        constructor
        · nlinarith only [sq_nonneg (rp - |c|), sq_nonneg (r 2), hrp_sq, hc2, hcs2.1]
        · nlinarith only [hβ_le1, hrp_sq, hc2, hcs2.2]
      let φ : ℝ → ℝ := fun s => HEps 0 (Real.sqrt (rp2 + r 2 ^ 2 + c ^ 2 + 2 * c * s))
      have hconv_φ : ConvexOn ℝ (Set.Icc (-rp) rp) φ := by
        refine ⟨convex_Icc _ _, ?_⟩
        intro s₁ hs₁ s₂ hs₂ a b ha hb hab
        have haff : rp2 + r 2 ^ 2 + c ^ 2 + 2 * c * (a * s₁ + b * s₂) =
            a * (rp2 + r 2 ^ 2 + c ^ 2 + 2 * c * s₁) +
            b * (rp2 + r 2 ^ 2 + c ^ 2 + 2 * c * s₂) := by
          have : (a + b) * (rp2 + r 2 ^ 2 + c ^ 2) = rp2 + r 2 ^ 2 + c ^ 2 := by rw [hab, one_mul]
          linarith
        dsimp only [φ]
        simp only [smul_eq_mul] at *
        rw [haff]
        exact hconv_H.2 (harg_le1 s₁ hs₁) (harg_le1 s₂ hs₂) ha hb hab
      have hstep1 : ∑ x : Fin n, (α x / 2) *
            HEps 0 (vecNorm (fun i => r i + (![c, c, 0] : Fin 3 → ℝ) i * w x i)) ≤
          ∑ x : Fin n, (α x / 2) * φ (t x) := by
        apply Finset.sum_le_sum
        intro x _
        apply mul_le_mul_of_nonneg_left _ (by linarith [hα x])
        have hmem2 := harg_le1 (t x) (abs_le.mp (ht_le x))
        have hmem1 : vecNormSq (fun i => r i + (![c, c, 0] : Fin 3 → ℝ) i * w x i) ∈ Set.Icc (0 : ℝ) 1 :=
          ⟨by unfold vecNormSq; positivity, (hsq_le x).trans hmem2.2⟩
        exact hmono_H.monotoneOn hmem1 hmem2 (hsq_le x)
      have hstep2 := convex_zero_mean_le_endpoints (show 0 ≤ rp from Real.sqrt_nonneg _) hconv_φ
        (fun x => by linarith [hα x]) hsum_α ht_le hmean_t
      have hφ_sum : φ rp + φ (-rp) = HEps 0 βp + HEps 0 βm := by
        dsimp only [φ, βp, βm]
        have h1 : rp2 + r 2 ^ 2 + c ^ 2 + 2 * c * rp = (rp + c) ^ 2 + r 2 ^ 2 := by
          rw [← hrp_sq]; ring
        have h2 : rp2 + r 2 ^ 2 + c ^ 2 + 2 * c * -rp = (rp - c) ^ 2 + r 2 ^ 2 := by
          rw [← hrp_sq]; ring
        rw [h1, h2]
      linarith [hstep1, hstep2, hφ_sum]
    · -- Lower bound achieved by equatorial projective measurement `z = (r₀/rp, r₁/rp, 0)` (or `(1,0,0)` if `rp = 0`).
      have hexists_z : ∃ z : Fin 3 → ℝ, vecNormSq z = 1 ∧ z 2 = 0 ∧ r 0 * z 0 + r 1 * z 1 = rp := by
        by_cases hrp0 : rp = 0
        · refine ⟨![1, 0, 0], by unfold vecNormSq; norm_num, by simp, ?_⟩
          have hrp2_0 : rp2 = 0 := by
            have := congrArg (· ^ 2) hrp0
            dsimp only [rp] at this
            rw [Real.sq_sqrt (by dsimp only [rp2]; positivity)] at this
            simpa using this
          dsimp only [rp2] at hrp2_0
          have hr0 : r 0 = 0 := by nlinarith
          simp [hr0, hrp0]
        · have hrp_pos : 0 < rp := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hrp0)
          have hrp_sq : rp ^ 2 = rp2 := Real.sq_sqrt (by dsimp only [rp2]; positivity)
          refine ⟨![r 0 / rp, r 1 / rp, 0], ?_, by simp, ?_⟩
          · unfold vecNormSq
            simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
              Matrix.head_cons, Matrix.tail_cons]
            have h1 : (r 0 / rp) ^ 2 + (r 1 / rp) ^ 2 + 0 ^ 2 = rp2 / rp ^ 2 := by
              dsimp only [rp2]; ring
            rw [h1, ← hrp_sq, div_self (sq_pos_of_pos hrp_pos).ne']
          · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
            have h1 : r 0 * (r 0 / rp) + r 1 * (r 1 / rp) = rp2 / rp := by dsimp only [rp2]; ring
            rw [h1, ← hrp_sq]; field_simp [hrp_pos.ne']
      obtain ⟨z, hz, hz2, hdot⟩ := hexists_z
      have hge := classicalCorr_ge_povmHolevo ρ (blochProjPOVM z hz)
      have hproj := nonXState_projMeas_exact r 0 ![c, c, 0] z hpsd hz
      have hrp_sq : rp ^ 2 = rp2 := Real.sq_sqrt (by dsimp only [rp2]; positivity)
      have hvp : vecNorm (fun i => r i + (![c, c, 0] : Fin 3 → ℝ) i * z i) = βp := by
        unfold vecNorm vecNormSq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, add_zero]
        dsimp only [βp]
        congr 1
        unfold vecNormSq at hz
        rw [hz2] at hz
        have h1 : (r 0 + c * z 0) ^ 2 + (r 1 + c * z 1) ^ 2 + r 2 ^ 2 =
            rp2 + c ^ 2 * (z 0 ^ 2 + z 1 ^ 2) + 2 * c * (r 0 * z 0 + r 1 * z 1) + r 2 ^ 2 := by
          dsimp only [rp2]; ring
        rw [h1, hdot, ← hrp_sq]
        nlinarith only [hz]
      have hvm : vecNorm (fun i => r i - (![c, c, 0] : Fin 3 → ℝ) i * z i) = βm := by
        unfold vecNorm vecNormSq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons, zero_mul, sub_zero]
        dsimp only [βm]
        congr 1
        unfold vecNormSq at hz
        rw [hz2] at hz
        have h1 : (r 0 - c * z 0) ^ 2 + (r 1 - c * z 1) ^ 2 + r 2 ^ 2 =
            rp2 + c ^ 2 * (z 0 ^ 2 + z 1 ^ 2) - 2 * c * (r 0 * z 0 + r 1 * z 1) + r 2 ^ 2 := by
          dsimp only [rp2]; ring
        rw [h1, hdot, ← hrp_sq]
        nlinarith only [hz]
      have hGz : GFunc r 0 ![c, c, 0] z = (1 / 2) * (HEps 0 βp + HEps 0 βm) := by
        unfold GFunc
        have hsz : vecDot 0 z = 0 := by unfold vecDot; simp
        rw [hsz, neg_zero, HEps_zero_zero, hvp, hvm]
        ring
      rw [hGz] at hproj
      unfold J_bit
      rw [← hproj]
      exact div_le_div_of_nonneg_right hge (Real.log_pos (by norm_num)).le
  have hD : D_bit ρ = (1 / 2) * (HEps 0 αp + HEps 0 αm - HEps 0 βp - HEps 0 βm) := by
    have hD_eq : D_bit ρ = I_bit ρ - J_bit ρ := by unfold D_bit I_bit J_bit quantumDiscord; ring
    have hs0 : vecNorm (0 : Fin 3 → ℝ) = 0 := by unfold vecNorm vecNormSq; simp
    rw [hD_eq, hI, hs0, HEps_zero_zero, hJ_eq]
    linarith [h2_sub_S]
  refine ⟨hJ_eq, hD, ?_⟩
  intro hrp2_pos
  have hrp_pos : 0 < rp := Real.sqrt_pos.mpr hrp2_pos
  have hrp_sq : rp ^ 2 = rp2 := Real.sq_sqrt hrp2_pos.le
  constructor
  · dsimp only [βp]
    congr 1
    have : (r 0 + r 0 * c / rp) ^ 2 + (r 1 + r 1 * c / rp) ^ 2 =
        rp2 * (1 + c / rp) ^ 2 := by dsimp only [rp2]; ring
    rw [this, ← hrp_sq]
    field_simp [hrp_pos.ne']
  · dsimp only [βm]
    congr 1
    have : (r 0 - r 0 * c / rp) ^ 2 + (r 1 - r 1 * c / rp) ^ 2 =
        rp2 * (1 - c / rp) ^ 2 := by dsimp only [rp2]; ring
    rw [this, ← hrp_sq]
    field_simp [hrp_pos.ne']

end QatlibQuantumInformation.Papers.NonXStateQD20
