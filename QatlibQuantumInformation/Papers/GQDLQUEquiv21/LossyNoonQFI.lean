module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Data.Nat.Choose.Sum
public import Qatlib.Concepts.Information.Entropy.Entanglement.Separability.EntanglementGeneralLoccDefs
public import QatlibQuantumInformation.Papers.GQDLQUEquiv21.EquivalenceAndPureNonEquiv

@[expose] public section

/-!
# Lossy N00N states, QFI–GQD/LQU correspondence, negativity, and confirmed errata (`e002`–`e004`)

Formalization of Section IV (Eqs. (14)–(23), Figs. 3–4) of:
Oscar Cordero, Arturo Villegas, Juan-Rafael Alvarez, Roberto de J. León-Montiel,
M. H. M. Passos, and Juan P. Torres,
*Equivalence regimes for geometric quantum discord and local quantum uncertainty*,
Phys. Rev. A **104**, 042401 (2021), `arXiv:2107.14265v2`.

## Main results
1. **Closed-form `3 × 3` correlation matrix `W_{AB}` for arbitrary `2 × D` states (Eq. (21))**:
   - `lquMatrixW`: `(W_{AB})_{ij} = Re Tr(√ρ (σ_i ⊗ I) √ρ (σ_j ⊗ I))`.
   - `twoByD_pauli_skewInfo_eq`: `I(ρ, (n⃗ · σ⃗) ⊗ I) = 1 - n⃗ᵀ W_{AB} n⃗` for every unit vector `n⃗ ∈ S²`.
   - `twoByD_lqu_of_diag_W`: when `W_{AB} = diag(w₀, w₁, w₂)`,
     `LQU(ρ, (1, -1)) = 2 D_G(ρ) = 1 - max(w₀, w₁, w₂)`.
2. **Tripartite lossy N00N state Eq. (15) & exact reduced `MState` Eq. (16)**:
   - `noonTripartiteKet` (Eq. (15)), `partialTraceC_noonTripartite_eq` (tracing out `C` gives
     `lossyNoonMat`, Eq. (16)), and `lossyNoonState : MState (Fin 2 × Fin (N + 1))`.
3. **Exact spectral decomposition (Eqs. (17)–(18)) & Quantum Fisher Information (Eqs. (19)–(20))**:
   - `eigVec1`, `eigVec2`: the eigenvectors of Eqs. (17)–(18) with eigenvalues `(1 + |t|^{2N})/2` and `0`.
   - `lossyNoonSqrtMat`/`lossyNoonSqrtMat_sq`: exact PSD square root, whose `(1, n)` diagonal entries
     `noonBinomWeight N t r n = (1/2) C(N, n) |t|^{2n} |r|^{2(N-n)}` (`n < N`) complete the spectrum,
     all `φ`-independent.
   - `lossyNoon_qfi_eq`: spectral QFI `F_Q = λ₁ F₁ = N² · 2|t|^{2N} / (1 + |t|^{2N})`
     for ALL `N ≥ 1`, reducing to `F_Q^{lossless} = N²` at `|t| = 1`.
4. **Exact square root, closed-form `W_{AB}` for ALL `N ≥ 1`, sharp dichotomy `N ≥ 2` vs `N = 1`**:
   - `lossyNoonState_sqrt_eq`: exact PSD square root `ρ_{AB}^{1/2}`.
   - `lossyNoon_lquMatrixW_eq`: `W_{AB} = diag(|r|^N / √(1 + |t|^{2N}), |r|^N / √(1 + |t|^{2N}), (1 - |t|^{2N}) / (1 + |t|^{2N}))`.
   - `lossyNoon_ge_two_lqu_gqd_qfi` (repaired relation, ALL `N ≥ 2`): `W_{xx} = W_{yy} ≤ W_{zz}`, hence
     `λ_max(W_{AB}) = (1 - |t|^{2N}) / (1 + |t|^{2N})`, `LQU_GTA = 2 D_G = 2|t|^{2N} / (1 + |t|^{2N})`,
     and `F_Q^{loss} = LQU_GTA · F_Q^{lossless} = 2 D_G · F_Q^{lossless}`.
   - `lossyNoon_one_lqu_gqd` (supplemental result `s001`, `N = 1`): `W_{xx} = W_{yy} = √((1 - |t|²)/(1 + |t|²)) ≥ W_{zz}`
     (strict for all `0 < |t| < 1`), hence `LQU_GTA = 2 D_G = 1 - √((1 - |t|²)/(1 + |t|²))`.
5. **Confirmed errata `e002`, `e003` and `e004`**:
   - `erratum_eq22_eq23_normalization_factor_two` (`e002`): Sec. IV.B silently equates `D_G = min Q`
     with `LQU_GTA = 1 - λ_max = 2 D_G`, dropping the factor of `2` (at `|t| = 1`, `D_G = 1/2 ≠ 1`).
   - `erratum_eq22_eq23_N1_counterexample` (`e003`): for `N = 1` and `|t|² = 3/5, |r|² = 2/5` (and all
     `0 < |t| < 1`), `λ_max(W_{AB}) = 1/2 > 1/4 = (1 - |t|²)/(1 + |t|²)`, refuting Eq. (22) and
     Eq. (23) even under the LQU normalization (`LQU_GTA = 1/2 ≠ 3/4 = F_Q^{loss} / F_Q^{lossless}`).
   - `erratum_eq16_zero_transmission_separable` (`e004`): at total loss `t = 0`, Eq. (16) is the product
     state `((1/2) I₂) ⊗ |0⟩⟨0|`, refuting "always entangled" (p. 6) at this endpoint.
6. **Exact negativity on Qatlib's canonical `negativity` (p. 6, Fig. 4(b))**:
   - `lossyNoon_negativity_eq`: `negativity ρ_{AB} = (√(|r|^{4N} + 4|t|^{2N}) - |r|^{2N}) / 4`,
     strictly positive iff `|t| > 0` (entangled for all `0 < |t| ≤ 1`, product state at `|t| = 0`).
-/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

noncomputable section

namespace QatlibQuantumInformation.Papers.GQDLQUEquiv21

open scoped BigOperators ComplexOrder Matrix Kronecker
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Concepts.Entanglement.Separability

/-! ### Section IV.B General Formula: `3 × 3` Matrix `W_{AB}` for Arbitrary `2 × D` States (Eq. (21)) -/

section PauliWMatrix

/-- Standard `2 × 2` Pauli matrices `σ_0 = σ_x`, `σ_1 = σ_y`, `σ_2 = σ_z`. -/
def pauliMat : Fin 3 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => !![0, 1; 1, 0]
  | 1 => !![0, -Complex.I; Complex.I, 0]
  | 2 => !![1, 0; 0, -1]

theorem pauliMat_isHermitian (i : Fin 3) : (pauliMat i).IsHermitian := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [pauliMat]

theorem pauliMat_sq (i : Fin 3) : pauliMat i * pauliMat i = 1 := by
  fin_cases i <;> ext a b <;> fin_cases a <;> fin_cases b <;>
    simp [pauliMat, Matrix.mul_apply, Fin.sum_univ_two]

theorem pauliMat_anticomm {i j : Fin 3} (hij : i ≠ j) :
    pauliMat i * pauliMat j + pauliMat j * pauliMat i = 0 := by
  fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | (
    ext a b; fin_cases a <;> fin_cases b <;>
      simp [pauliMat])

/-- Directional Pauli operator `n⃗ · σ⃗ = n₀ σ_x + n₁ σ_y + n₂ σ_z`. -/
def pauliDir (n : Fin 3 → ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ i : Fin 3, (n i : ℂ) • pauliMat i

theorem pauliDir_isHermitian (n : Fin 3 → ℝ) : (pauliDir n).IsHermitian := by
  ext a b
  simp only [pauliDir, Matrix.conjTranspose_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, star_sum, star_mul, Complex.star_def, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hH := congrFun (congrFun (pauliMat_isHermitian i).eq a) b
  simp only [Matrix.conjTranspose_apply] at hH
  rw [mul_comm, ← Complex.star_def, hH]

theorem pauliDir_sq_of_unit {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    pauliDir n * pauliDir n = 1 := by
  have hC : ((n 0 : ℂ) ^ 2 + (n 1 : ℂ) ^ 2 + (n 2 : ℂ) ^ 2) = 1 := by exact_mod_cast hn
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [pauliDir, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three, pauliMat]
  · linear_combination hC - (n 1 : ℂ) ^ 2 * Complex.I_sq
  · ring
  · ring
  · linear_combination hC - (n 1 : ℂ) ^ 2 * Complex.I_sq

/-- Girolami–Tufarelli–Adesso `3 × 3` symmetric matrix `(W_{AB})_{ij} = Re Tr(√ρ (σ_i ⊗ I) √ρ (σ_j ⊗ I))`
(Eq. (21)). -/
def lquMatrixW {dB : Type*} [Fintype dB] [DecidableEq dB]
    (ρ : MState (Fin 2 × dB)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j =>
    ((ρ.M.sqrt.mat * (pauliMat i ⊗ₖ (1 : Matrix dB dB ℂ)) * ρ.M.sqrt.mat *
      (pauliMat j ⊗ₖ (1 : Matrix dB dB ℂ))).trace).re

theorem lquMatrixW_isSymm {dB : Type*} [Fintype dB] [DecidableEq dB]
    (ρ : MState (Fin 2 × dB)) : (lquMatrixW ρ).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, lquMatrixW, Matrix.of_apply]
  congr 1
  calc (ρ.M.sqrt.mat * (pauliMat j ⊗ₖ 1) * ρ.M.sqrt.mat * (pauliMat i ⊗ₖ 1)).trace
      = ((ρ.M.sqrt.mat * (pauliMat j ⊗ₖ 1)) * (ρ.M.sqrt.mat * (pauliMat i ⊗ₖ 1))).trace := by
        simp only [Matrix.mul_assoc]
    _ = ((ρ.M.sqrt.mat * (pauliMat i ⊗ₖ 1)) * (ρ.M.sqrt.mat * (pauliMat j ⊗ₖ 1))).trace :=
        Matrix.trace_mul_comm _ _
    _ = (ρ.M.sqrt.mat * (pauliMat i ⊗ₖ 1) * ρ.M.sqrt.mat * (pauliMat j ⊗ₖ 1)).trace := by
        simp only [Matrix.mul_assoc]

/-- For EVERY `2 × D` state `ρ` and EVERY unit vector `n⃗ ∈ S²`,
`I(ρ, (n⃗ · σ⃗) ⊗ I) = 1 - ∑_{i,j} n_i (W_{AB})_{ij} n_j`. -/
theorem twoByD_pauli_skewInfo_eq {dB : Type*} [Fintype dB] [DecidableEq dB]
    (ρ : MState (Fin 2 × dB)) {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    skewInfo ρ (pauliDir n ⊗ₖ (1 : Matrix dB dB ℂ)) =
      1 - ∑ i : Fin 3, ∑ j : Fin 3, n i * lquMatrixW ρ i j * n j := by
  have hsq : (pauliDir n ⊗ₖ (1 : Matrix dB dB ℂ)) * (pauliDir n ⊗ₖ (1 : Matrix dB dB ℂ)) = 1 := by
    rw [← Matrix.mul_kronecker_mul, pauliDir_sq_of_unit hn, Matrix.one_mul, Matrix.one_kronecker_one]
  rw [skewInfo_eq_trace_sub ρ (pauliDir n ⊗ₖ (1 : Matrix dB dB ℂ)), hsq, Matrix.mul_one]
  have htr1 : ((ρ.m).trace).re = 1 := by
    have := ρ.tr
    rwa [HermitianMat.trace_eq_re_trace] at this
  rw [htr1]
  congr 1
  have hlin : pauliDir n ⊗ₖ (1 : Matrix dB dB ℂ) =
      ∑ i : Fin 3, (n i : ℂ) • (pauliMat i ⊗ₖ (1 : Matrix dB dB ℂ)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp [pauliDir, Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, mul_assoc]
  rw [hlin]
  have hexp :
      ρ.M.sqrt.mat * (∑ i : Fin 3, (n i : ℂ) • (pauliMat i ⊗ₖ (1 : Matrix dB dB ℂ))) *
        ρ.M.sqrt.mat * (∑ j : Fin 3, (n j : ℂ) • (pauliMat j ⊗ₖ (1 : Matrix dB dB ℂ))) =
      ∑ i : Fin 3, ∑ j : Fin 3, (((n i * n j : ℝ) : ℂ)) •
        (ρ.M.sqrt.mat * (pauliMat i ⊗ₖ (1 : Matrix dB dB ℂ)) *
          ρ.M.sqrt.mat * (pauliMat j ⊗ₖ (1 : Matrix dB dB ℂ))) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_mul, Matrix.mul_smul, Matrix.smul_mul, smul_smul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    rw [Complex.ofReal_mul, mul_comm (n j : ℂ) (n i : ℂ)]
  rw [hexp, Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.trace_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.trace_smul, smul_eq_mul]
  simp only [lquMatrixW, Matrix.of_apply, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero]
  ring

/-- Every `u : LocalONB (Fin 2)` defines a unit Bloch vector `n⃗ ∈ S²` such that
`|u₀⟩⟨u₀| - |u₁⟩⟨u₁| = n⃗ · σ⃗`. -/
theorem localONB_fin2_eq_pauliDir (u : LocalONB (Fin 2)) :
    ∃ n : Fin 3 → ℝ, n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 ∧
      onbProjector u 0 - onbProjector u 1 = pauliDir n := by
  -- From u.complete: |u₀(0)|² + |u₁(0)|² = 1, |u₀(1)|² + |u₁(1)|² = 1, u₀(0)u₀(1)* + u₁(0)u₁(1)* = 0
  -- And from u.orthonormal: |u₀(0)|² + |u₀(1)|² = 1
  -- Hence onbProjector u 0 - onbProjector u 1 = 2 |u₀⟩⟨u₀| - I!
  have h2p : onbProjector u 0 - onbProjector u 1 = (2 : ℂ) • onbProjector u 0 - 1 := by
    have hsum := onbProjector_sum u
    rw [Fin.sum_univ_two] at hsum
    have h1 : onbProjector u 1 = 1 - onbProjector u 0 := eq_sub_of_add_eq' hsum
    rw [h1]
    ext a b
    simp [two_smul]
    ring
  set a : ℂ := u.vec 0 0
  set b : ℂ := u.vec 0 1
  have hab : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h0 := u.orthonormal 0 0
    rw [Fin.sum_univ_two] at h0
    simp only [↓reduceIte] at h0
    have hre := congrArg Complex.re h0
    have h1 : (star a * a).re = ‖a‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    have h2 : (star b * b).re = ‖b‖ ^ 2 := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
    rw [Complex.add_re, Complex.one_re] at hre
    change (star a * a).re + (star b * b).re = 1 at hre
    linarith
  let n : Fin 3 → ℝ := ![2 * (a * star b).re, -2 * (a * star b).im, ‖a‖ ^ 2 - ‖b‖ ^ 2]
  refine ⟨n, ?_, ?_⟩
  · -- n₀² + n₁² + n₂² = 4 |a b*|² + (|a|² - |b|²)² = (|a|² + |b|²)² = 1
    simp only [n, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    have hnorm : (a * star b).re ^ 2 + (a * star b).im ^ 2 = ‖a‖ ^ 2 * ‖b‖ ^ 2 := by
      have hsq : ‖a * star b‖ ^ 2 = (a * star b).re ^ 2 + (a * star b).im ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
      rw [← hsq, norm_mul, norm_star, mul_pow]
    nlinarith
  · rw [h2p]
    have hf0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hf1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only <;>
      simp only [hf0, hf1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, onbProjector,
        Matrix.of_apply, Matrix.one_apply, pauliDir, Matrix.sum_apply, Fin.sum_univ_three, pauliMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons, n, Fin.isValue, ↓reduceIte]
    · -- (0,0): 2 a a* - 1 = |a|² - |b|²
      have ha : a * star a = ((‖a‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change 2 * (a * star a) - 1 = _
      rw [ha]
      have hC : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hab
      push_cast at hC ⊢; linear_combination hC
    · -- (0,1): 2 a b* = 2 Re(a b*) + 2 i Im(a b*)
      change 2 * (a * star b) - 0 = _
      apply Complex.ext <;> simp [Complex.I_re, Complex.I_im]
    · -- (1,0): 2 b a* = 2 Re(a b*) - 2 i Im(a b*)
      change 2 * (b * star a) - 0 = _
      have hconj : b * star a = star (a * star b) := by simp [mul_comm]
      rw [hconj]
      apply Complex.ext
      · simp [Complex.I_re, Complex.I_im]
      · simp [Complex.I_re, Complex.I_im]; ring
    · -- (1,1): 2 b b* - 1 = -(|a|² - |b|²)
      have hb : b * star b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      change 2 * (b * star b) - 1 = _
      rw [hb]
      have hC : ((‖a‖ ^ 2 + ‖b‖ ^ 2 : ℝ) : ℂ) = 1 := by exact_mod_cast hab
      push_cast at hC ⊢; linear_combination hC

/-- Every unit Bloch vector `n⃗ ∈ S²` arises from an explicit `LocalONB (Fin 2)` whose Pauli
observable `localObs u ![1, -1]` equals `(n⃗ · σ⃗) ⊗ I`. -/
theorem pauliDir_eq_localONB_fin2 {n : Fin 3 → ℝ} (hn : n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1) :
    ∃ u : LocalONB (Fin 2),
      onbProjector u 0 - onbProjector u 1 = pauliDir n := by
  by_cases hpole : n 2 = -1
  · -- South pole: n = (0, 0, -1), use u₀ = |1⟩, u₁ = |0⟩
    have hn0 : n 0 = 0 := by nlinarith
    have hn1 : n 1 = 0 := by nlinarith
    let u : LocalONB (Fin 2) := (LocalONB.std (Fin 2)).permute (Equiv.swap 0 1)
    refine ⟨u, ?_⟩
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [u, LocalONB.permute, LocalONB.std, onbProjector, pauliDir, pauliMat, Fin.sum_univ_three,
        hpole, hn0, hn1]
  · -- General Bloch vector with 1 + n₂ > 0:
    -- |u₀⟩ = (√((1+n₂)/2), (n₀ + i n₁) / √(2(1+n₂))),
    -- |u₁⟩ = (-(n₀ - i n₁) / √(2(1+n₂)), √((1+n₂)/2))
    have hge : -1 ≤ n 2 := by nlinarith [sq_nonneg (n 0), sq_nonneg (n 1), sq_nonneg (n 2 + 1)]
    have hpos : 0 < 1 + n 2 := lt_of_le_of_ne (by linarith) (fun h => hpole (by linarith))
    have h2pos : 0 < 2 * (1 + n 2) := by linarith
    set s : ℝ := Real.sqrt (2 * (1 + n 2))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr h2pos
    have hs_ne : s ≠ 0 := hs_pos.ne'
    have hs_sq : s ^ 2 = 2 * (1 + n 2) := Real.sq_sqrt h2pos.le
    set a : ℂ := (((1 + n 2) / s : ℝ) : ℂ)
    set b : ℂ := ((n 0 / s : ℝ) : ℂ) + ((n 1 / s : ℝ) : ℂ) * Complex.I
    have hab_norm : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
      have ha2 : ‖a‖ ^ 2 = (1 + n 2) ^ 2 / s ^ 2 := by
        rw [show a = (((1 + n 2) / s : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, div_pow]
      have hb2 : ‖b‖ ^ 2 = (n 0 ^ 2 + n 1 ^ 2) / s ^ 2 := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
        simp only [b, Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im]
        ring
      rw [ha2, hb2, hs_sq]
      have hsum : n 0 ^ 2 + n 1 ^ 2 = 1 - n 2 ^ 2 := by linarith
      rw [hsum]
      field_simp [hpos.ne']
      ring
    have ha_star_a : star a * a = (((1 + n 2) / 2 : ℝ) : ℂ) := by
      have : (1 + n 2) / s * ((1 + n 2) / s) = (1 + n 2) / 2 := by
        rw [div_mul_div_comm, ← sq, ← sq, hs_sq]; field_simp [hpos.ne']
      simp only [a, Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, this]
    have hb_star_b : star b * b = (((1 - n 2) / 2 : ℝ) : ℂ) := by
      have h1 : star b * b = ((‖b‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have h2 : ‖b‖ ^ 2 = (1 - n 2) / 2 := by
        have ha2 : ‖a‖ ^ 2 = (1 + n 2) / 2 := by
          have : ‖a‖ ^ 2 = (1 + n 2) ^ 2 / s ^ 2 := by
            rw [show a = (((1 + n 2) / s : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
              sq_abs, div_pow]
          rw [this, hs_sq]; field_simp [hpos.ne']
        linarith
      rw [h1, h2]
    have hab_prod : a * star b = ((n 0 / 2 : ℝ) : ℂ) - ((n 1 / 2 : ℝ) : ℂ) * Complex.I := by
      have hmul : (1 + n 2) / s * (n 0 / s) = n 0 / 2 := by
        rw [div_mul_div_comm, ← sq, hs_sq]; field_simp [hpos.ne']
      have hmul1 : (1 + n 2) / s * (n 1 / s) = n 1 / 2 := by
        rw [div_mul_div_comm, ← sq, hs_sq]; field_simp [hpos.ne']
      apply Complex.ext
      · simp [a, b, hmul]
      · simp [a, b, hmul1]
    have hf0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hf1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    let u : LocalONB (Fin 2) := {
      vec := fun j k =>
        if j = 0 then (if k = 0 then a else b)
        else (if k = 0 then -star b else a)
      orthonormal := fun j k => by
        fin_cases j <;> fin_cases k <;>
          dsimp only <;>
          simp only [hf0, hf1, Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte, Fin.isValue]
        · rw [ha_star_a, hb_star_b]; push_cast; ring
        · have : star a = a := by simp [a]
          simp [this]; ring
        · have : star a = a := by simp [a]
          simp [this]; ring
        · rw [star_neg, star_star, neg_mul, mul_neg, neg_neg, mul_comm b (star b), hb_star_b,
            ha_star_a]
          push_cast; ring
      complete := fun i j => by
        fin_cases i <;> fin_cases j <;>
          dsimp only <;>
          simp only [hf0, hf1, Fin.sum_univ_two, one_ne_zero, zero_ne_one, ↓reduceIte, Fin.isValue]
        · rw [mul_comm a (star a), ha_star_a, neg_mul, star_neg, mul_neg, neg_neg, star_star,
            hb_star_b]
          push_cast; ring
        · have : star a = a := by simp [a]
          simp [this]; ring
        · have : star a = a := by simp [a]
          simp [this]; ring
        · rw [mul_comm b (star b), hb_star_b, mul_comm a (star a), ha_star_a]
          push_cast; ring
    }
    refine ⟨u, ?_⟩
    have h2p : onbProjector u 0 - onbProjector u 1 = (2 : ℂ) • onbProjector u 0 - 1 := by
      have hsum := onbProjector_sum u
      rw [Fin.sum_univ_two] at hsum
      have h1 : onbProjector u 1 = 1 - onbProjector u 0 := eq_sub_of_add_eq' hsum
      rw [h1]; ext i j; simp [two_smul]; ring
    rw [h2p]
    ext i j
    fin_cases i <;> fin_cases j <;>
      dsimp only <;>
      simp only [hf0, hf1, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, onbProjector,
        Matrix.of_apply, Matrix.one_apply, pauliDir, Matrix.sum_apply, Fin.sum_univ_three, pauliMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, u, one_ne_zero, zero_ne_one, Fin.isValue,
        ↓reduceIte]
    · rw [mul_comm a (star a), ha_star_a]; push_cast; ring
    · rw [hab_prod]; push_cast; ring
    · have hba : b * star a = star (a * star b) := by simp [mul_comm]
      rw [hba, hab_prod]; simp; ring
    · rw [mul_comm b (star b), hb_star_b]; push_cast; ring

/-- When `W_{AB} = diag(w₀, w₁, w₂)` is diagonal, the Girolami–Tufarelli–Adesso LQU and Chang–Luo
geometric quantum discord satisfy `LQU(ρ, (1, -1)) = 2 D_G(ρ) = 1 - max(w₀, w₁, w₂)`. -/
theorem twoByD_lqu_of_diag_W {dB : Type*} [Fintype dB] [DecidableEq dB]
    (ρ : MState (Fin 2 × dB)) (w0 w1 w2 : ℝ)
    (hW : lquMatrixW ρ = Matrix.diagonal ![w0, w1, w2]) :
    localQuantumUncertainty ρ ![1, -1] = 1 - max w0 (max w1 w2) ∧
    geometricDiscord ρ = (1 - max w0 (max w1 w2)) / 2 := by
  have hlqu_eq : localQuantumUncertainty ρ ![1, -1] = 1 - max w0 (max w1 w2) := by
    unfold localQuantumUncertainty
    apply le_antisymm
    · -- Achievable at e₀, e₁, e₂
      have hach : ∀ (n : Fin 3 → ℝ), n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2 = 1 →
          sInf (Set.range fun u => quantumUncertaintyU ρ u ![1, -1]) ≤
            1 - (n 0 ^ 2 * w0 + n 1 ^ 2 * w1 + n 2 ^ 2 * w2) := by
        intro n hn
        obtain ⟨u, hu⟩ := pauliDir_eq_localONB_fin2 hn
        have hobs : localObs (dB := dB) u ![1, -1] = pauliDir n ⊗ₖ (1 : Matrix dB dB ℂ) := by
          unfold localObs
          rw [Fin.sum_univ_two]
          simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
            Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg, hu]
        have hU : quantumUncertaintyU ρ u ![1, -1] =
            1 - (n 0 ^ 2 * w0 + n 1 ^ 2 * w1 + n 2 ^ 2 * w2) := by
          unfold quantumUncertaintyU
          rw [hobs, twoByD_pauli_skewInfo_eq ρ hn, hW]
          simp [Fin.sum_univ_three, Matrix.diagonal]
          ring
        rw [← hU]
        exact csInf_le ⟨0, by rintro _ ⟨u', rfl⟩; exact quantumUncertaintyU_nonneg ρ u' _⟩ ⟨u, rfl⟩
      have h0 := hach ![1, 0, 0] (by norm_num)
      have h1 := hach ![0, 1, 0] (by norm_num)
      have h2 := hach ![0, 0, 1] (by norm_num)
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
        Matrix.tail_cons] at h0 h1 h2
      have h0' : sInf (Set.range fun u => quantumUncertaintyU ρ u ![1, -1]) ≤ 1 - w0 := by linarith
      have h1' : sInf (Set.range fun u => quantumUncertaintyU ρ u ![1, -1]) ≤ 1 - w1 := by linarith
      have h2' : sInf (Set.range fun u => quantumUncertaintyU ρ u ![1, -1]) ≤ 1 - w2 := by linarith
      rcases le_total w1 w2 with h12 | h21
      · rw [max_eq_right h12]
        rcases le_total w0 w2 with h02 | h20
        · rw [max_eq_right h02]; exact h2'
        · rw [max_eq_left h20]; exact h0'
      · rw [max_eq_left h21]
        rcases le_total w0 w1 with h01 | h10
        · rw [max_eq_right h01]; exact h1'
        · rw [max_eq_left h10]; exact h0'
    · -- Lower bound for every u : LocalONB (Fin 2)
      apply le_csInf (Set.range_nonempty _)
      rintro _ ⟨u, rfl⟩
      obtain ⟨n, hn, hu⟩ := localONB_fin2_eq_pauliDir u
      have hobs : localObs (dB := dB) u ![1, -1] = pauliDir n ⊗ₖ (1 : Matrix dB dB ℂ) := by
        unfold localObs
        rw [Fin.sum_univ_two]
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one,
          Complex.ofReal_one, one_smul, Complex.ofReal_neg, neg_smul, ← sub_eq_add_neg, hu]
      dsimp only
      unfold quantumUncertaintyU
      rw [hobs, twoByD_pauli_skewInfo_eq ρ hn, hW]
      have hquad : ∑ i : Fin 3, ∑ j : Fin 3, n i * Matrix.diagonal ![w0, w1, w2] i j * n j =
          n 0 ^ 2 * w0 + n 1 ^ 2 * w1 + n 2 ^ 2 * w2 := by
        simp [Fin.sum_univ_three, Matrix.diagonal]; ring
      rw [hquad]
      set M : ℝ := max w0 (max w1 w2)
      have hw0 : w0 ≤ M := le_max_left _ _
      have hw1 : w1 ≤ M := le_trans (le_max_left _ _) (le_max_right _ _)
      have hw2 : w2 ≤ M := le_trans (le_max_right _ _) (le_max_right _ _)
      have hbound : n 0 ^ 2 * w0 + n 1 ^ 2 * w1 + n 2 ^ 2 * w2 ≤ M := by
        calc n 0 ^ 2 * w0 + n 1 ^ 2 * w1 + n 2 ^ 2 * w2
            ≤ n 0 ^ 2 * M + n 1 ^ 2 * M + n 2 ^ 2 * M := by gcongr
          _ = (n 0 ^ 2 + n 1 ^ 2 + n 2 ^ 2) * M := by ring
          _ = M := by rw [hn, one_mul]
      linarith
  have hgd : geometricDiscord ρ = (1 - max w0 (max w1 w2)) / 2 := by
    have h2 := twoByD_lqu_pauli_eq_two_gqd ρ
    linarith
  exact ⟨hlqu_eq, hgd⟩

end PauliWMatrix

/-! ### Section IV: Lossy N00N State, Exact QFI, `W_{AB}`, Dichotomy, Errata `e002`–`e004`, and Negativity -/

section LossyNoon

/-- Lossy N00N weight `c_n = (1/2) C(N, n) |t|^{2n} |r|^{2(N-n)}` for `n ∈ Fin (N + 1)`. -/
def noonBinomWeight (N : ℕ) (t r : ℂ) (n : ℕ) : ℝ :=
  (1 / 2 : ℝ) * (N.choose n : ℝ) * ‖t‖ ^ (2 * n) * ‖r‖ ^ (2 * (N - n))

theorem noonBinomWeight_nonneg (N : ℕ) (t r : ℂ) (n : ℕ) :
    0 ≤ noonBinomWeight N t r n := by
  unfold noonBinomWeight; positivity

theorem noonBinomWeight_sum_lt (N : ℕ) (t r : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) :
    ∑ n : Fin (N + 1), (if n.val < N then noonBinomWeight N t r n.val else 0) =
      (1 - ‖t‖ ^ (2 * N)) / 2 := by
  have hfull : ∑ n ∈ Finset.range (N + 1), noonBinomWeight N t r n = 1 / 2 := by
    have hbin : ∑ n ∈ Finset.range (N + 1), (N.choose n : ℝ) * (‖t‖ ^ 2) ^ n * (‖r‖ ^ 2) ^ (N - n) =
        (‖t‖ ^ 2 + ‖r‖ ^ 2) ^ N := by
      simpa [mul_assoc, mul_comm, mul_left_comm] using (add_pow (‖t‖ ^ 2) (‖r‖ ^ 2) N).symm
    have hterm : ∀ n, noonBinomWeight N t r n =
        (1 / 2 : ℝ) * (N.choose n : ℝ) * (‖t‖ ^ 2) ^ n * (‖r‖ ^ 2) ^ (N - n) := by
      intro n; simp only [noonBinomWeight, ← pow_mul]
    simp_rw [hterm]
    calc ∑ n ∈ Finset.range (N + 1), (1 / 2 : ℝ) * (N.choose n : ℝ) * (‖t‖ ^ 2) ^ n * (‖r‖ ^ 2) ^ (N - n)
        = (1 / 2 : ℝ) * ∑ n ∈ Finset.range (N + 1), (N.choose n : ℝ) * (‖t‖ ^ 2) ^ n * (‖r‖ ^ 2) ^ (N - n) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ => by ring
      _ = (1 / 2 : ℝ) * (‖t‖ ^ 2 + ‖r‖ ^ 2) ^ N := by rw [hbin]
      _ = 1 / 2 := by rw [htr, one_pow, mul_one]
  rw [Fin.sum_univ_eq_sum_range (fun n => if n < N then noonBinomWeight N t r n else 0) (N + 1)]
  rw [Finset.sum_range_succ]
  simp only [lt_irrefl N, ↓reduceIte, add_zero]
  have hlt : ∑ x ∈ Finset.range N, (if x < N then noonBinomWeight N t r x else 0) =
      ∑ x ∈ Finset.range N, noonBinomWeight N t r x :=
    Finset.sum_congr rfl fun x hx => by have h := Finset.mem_range.mp hx; simp [h]
  rw [hlt]
  rw [Finset.sum_range_succ] at hfull
  have hlast : noonBinomWeight N t r N = ‖t‖ ^ (2 * N) / 2 := by
    simp [noonBinomWeight]; ring
  linarith

/-- Tripartite lossy N00N ket `|Ψ⟩_{ABC}` after the fictitious beam splitter on subsystem `B`
(Eq. (15)), with subsystem `A` indexed by `0 ↦ |N⟩_A, 1 ↦ |0⟩_A`, `B, C` by `Fin (N + 1)`. -/
def noonTripartiteKet (N : ℕ) (t r : ℂ) (φ : ℝ) :
    (Fin 2 × Fin (N + 1)) × Fin (N + 1) → ℂ := fun ⟨⟨a, b⟩, c⟩ =>
  if a = 0 ∧ b.val = 0 ∧ c.val = 0 then ((1 / Real.sqrt 2 : ℝ) : ℂ)
  else if a = 1 ∧ b.val + c.val = N then
    ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (N.choose b.val) : ℝ) : ℂ) *
      t ^ b.val * r ^ (N - b.val) * Complex.exp (Complex.I * (b.val : ℂ) * (φ : ℂ))
  else 0

/-- Exact reduced density matrix `ρ_{AB} = Tr_C |Ψ⟩⟨Ψ|_{ABC}` of Eq. (16) on `Fin 2 × Fin (N + 1)`
(`0 ↦ |N⟩_A, 1 ↦ |0⟩_A`). -/
def lossyNoonMat (N : ℕ) (t r : ℂ) (φ : ℝ) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ :=
  Matrix.of fun p q =>
    if p = (0, 0) ∧ q = (0, 0) then (1 / 2 : ℂ)
    else if p = (0, 0) ∧ q = (1, Fin.last N) then
      (1 / 2 : ℂ) * star (t ^ N) * Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ)))
    else if p = (1, Fin.last N) ∧ q = (0, 0) then
      (1 / 2 : ℂ) * t ^ N * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))
    else if p = (1, Fin.last N) ∧ q = (1, Fin.last N) then
      (1 / 2 : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ)
    else if p = q ∧ p.1 = 1 ∧ p.2.val < N then
      ((noonBinomWeight N t r p.2.val : ℝ) : ℂ)
    else 0

/-- Eq. (15) → Eq. (16): Exact partial trace over environment `C` of the tripartite beam-splitter
state `|Ψ⟩_{ABC}` yields `lossyNoonMat N t r φ`. -/
theorem partialTraceC_noonTripartite_eq (N : ℕ) (_hN : 1 ≤ N) (t r : ℂ) (φ : ℝ) :
    Matrix.of (fun p q : Fin 2 × Fin (N + 1) =>
      ∑ c : Fin (N + 1), noonTripartiteKet N t r φ (p, c) * star (noonTripartiteKet N t r φ (q, c))) =
    lossyNoonMat N t r φ := by
  have hinv2 : ((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    push_cast; rfl
  have hexp_star : ∀ k : ℕ,
      star (Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) =
      Complex.exp (-(Complex.I * (k : ℂ) * (φ : ℂ))) := by
    intro k
    rw [Complex.star_def, ← Complex.exp_conj]
    congr 1; simp [Complex.conj_I]
  have hstar_r : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun _ => by simp
  have hexp_norm : ∀ k : ℕ,
      Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ)) * star (Complex.exp (Complex.I * (k : ℂ) * (φ : ℂ))) = 1 := by
    intro k; rw [hexp_star, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hpow_norm : ∀ (z : ℂ) (k : ℕ), z ^ k * star (z ^ k) = ((‖z‖ ^ (2 * k) : ℝ) : ℂ) := by
    intro z k
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm]
  have hf0 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.of_apply, lossyNoonMat]
  fin_cases a₁ <;> fin_cases a₂ <;> dsimp only <;> simp only [hf0, hf1]
  · -- a₁ = 0, a₂ = 0
    by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0
    · subst hb1; subst hb2
      have hsum : ∑ c : Fin (N + 1),
          noonTripartiteKet N t r φ ((0, 0), c) * star (noonTripartiteKet N t r φ ((0, 0), c)) =
          noonTripartiteKet N t r φ ((0, 0), 0) * star (noonTripartiteKet N t r φ ((0, 0), 0)) := by
        rw [Finset.sum_eq_single (0 : Fin (N + 1))]
        · intro c _ hc
          have hc0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
          simp [noonTripartiteKet, hc0]
        · simp
      rw [hsum]; simp only [noonTripartiteKet, Fin.val_zero, and_self, ↓reduceIte, hstar_r, hinv2]
    · have h0 : ∀ c : Fin (N + 1), noonTripartiteKet N t r φ ((0, b₂), c) = 0 := by
        intro c; have : b₂.val ≠ 0 := fun h => hb2 (Fin.ext h); simp [noonTripartiteKet, this]
      simp [h0, hb2]
    · have h0 : ∀ c : Fin (N + 1), noonTripartiteKet N t r φ ((0, b₁), c) = 0 := by
        intro c; have : b₁.val ≠ 0 := fun h => hb1 (Fin.ext h); simp [noonTripartiteKet, this]
      simp [h0, hb1]
    · have h0 : ∀ c : Fin (N + 1), noonTripartiteKet N t r φ ((0, b₁), c) = 0 := by
        intro c; have : b₁.val ≠ 0 := fun h => hb1 (Fin.ext h); simp [noonTripartiteKet, this]
      simp [h0, hb1]
  · -- a₁ = 0, a₂ = 1
    by_cases hb1 : b₁ = 0
    · subst hb1
      have hsum : ∑ c : Fin (N + 1),
          noonTripartiteKet N t r φ ((0, 0), c) * star (noonTripartiteKet N t r φ ((1, b₂), c)) =
          noonTripartiteKet N t r φ ((0, 0), 0) * star (noonTripartiteKet N t r φ ((1, b₂), 0)) := by
        rw [Finset.sum_eq_single (0 : Fin (N + 1))]
        · intro c _ hc
          have hc0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
          simp [noonTripartiteKet, hc0]
        · simp
      rw [hsum]
      by_cases hb2 : b₂ = Fin.last N
      · subst hb2
        simp only [noonTripartiteKet, Fin.val_zero, Fin.val_last, add_zero, Nat.choose_self,
          Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one, Nat.sub_self, pow_zero,
          and_self, ↓reduceIte, Fin.isValue, Prod.mk.injEq,
          and_false, false_and, one_ne_zero]
        simp only [star_mul, hstar_r, hexp_star]
        calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * (Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) *
              (star (t ^ N) * ((1 / Real.sqrt 2 : ℝ) : ℂ)))
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              star (t ^ N) * Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) := by ring
          _ = (1 / 2 : ℂ) * star (t ^ N) * Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) := by
              rw [hinv2]
      · have hne : b₂.val ≠ N := fun h => hb2 (Fin.ext h)
        simp [noonTripartiteKet, hne, hb2]
    · have h0 : ∀ c : Fin (N + 1), noonTripartiteKet N t r φ ((0, b₁), c) = 0 := by
        intro c; have : b₁.val ≠ 0 := fun h => hb1 (Fin.ext h); simp [noonTripartiteKet, this]
      simp [h0, hb1]
  · -- a₁ = 1, a₂ = 0
    by_cases hb2 : b₂ = 0
    · subst hb2
      have hsum : ∑ c : Fin (N + 1),
          noonTripartiteKet N t r φ ((1, b₁), c) * star (noonTripartiteKet N t r φ ((0, 0), c)) =
          noonTripartiteKet N t r φ ((1, b₁), 0) * star (noonTripartiteKet N t r φ ((0, 0), 0)) := by
        rw [Finset.sum_eq_single (0 : Fin (N + 1))]
        · intro c _ hc
          have hc0 : c.val ≠ 0 := fun h => hc (Fin.ext h)
          simp [noonTripartiteKet, hc0]
        · simp
      rw [hsum]
      by_cases hb1 : b₁ = Fin.last N
      · subst hb1
        simp only [noonTripartiteKet, Fin.val_zero, Fin.val_last, add_zero, Nat.choose_self,
          Nat.cast_one, Real.sqrt_one, Complex.ofReal_one, mul_one, Nat.sub_self, pow_zero,
          and_self, ↓reduceIte, Fin.isValue, Prod.mk.injEq,
          false_and, one_ne_zero]
        simp only [Complex.star_def, Complex.conj_ofReal]
        calc ((1 / Real.sqrt 2 : ℝ) : ℂ) * t ^ N * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) *
              ((1 / Real.sqrt 2 : ℝ) : ℂ)
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              t ^ N * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) := by ring
          _ = (1 / 2 : ℂ) * t ^ N * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) := by rw [hinv2]
      · have hne : b₁.val ≠ N := fun h => hb1 (Fin.ext h)
        simp [noonTripartiteKet, hne, hb1]
    · have h0 : ∀ c : Fin (N + 1), noonTripartiteKet N t r φ ((0, b₂), c) = 0 := by
        intro c; have : b₂.val ≠ 0 := fun h => hb2 (Fin.ext h); simp [noonTripartiteKet, this]
      simp [h0, hb2]
  · -- a₁ = 1, a₂ = 1
    by_cases hbb : b₁ = b₂
    · subst hbb
      let c0 : Fin (N + 1) := ⟨N - b₁.val, by omega⟩
      have hsum : ∑ c : Fin (N + 1),
          noonTripartiteKet N t r φ ((1, b₁), c) * star (noonTripartiteKet N t r φ ((1, b₁), c)) =
          noonTripartiteKet N t r φ ((1, b₁), c0) * star (noonTripartiteKet N t r φ ((1, b₁), c0)) := by
        rw [Finset.sum_eq_single c0]
        · intro c _ hc
          have hne : b₁.val + c.val ≠ N := by
            intro heq; apply hc; ext; simp [c0]; omega
          simp [noonTripartiteKet, hne]
        · simp
      rw [hsum]
      have hadd : b₁.val + c0.val = N := by simp [c0]; omega
      have hval : noonTripartiteKet N t r φ ((1, b₁), c0) * star (noonTripartiteKet N t r φ ((1, b₁), c0)) =
          ((noonBinomWeight N t r b₁.val : ℝ) : ℂ) := by
        simp only [noonTripartiteKet, hadd, and_self, ↓reduceIte, Fin.isValue, one_ne_zero, false_and]
        have hsqrt_ch : ((Real.sqrt (N.choose b₁.val) : ℝ) : ℂ) * ((Real.sqrt (N.choose b₁.val) : ℝ) : ℂ) =
            ((N.choose b₁.val : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
        simp only [star_mul, hstar_r]
        calc (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((Real.sqrt (N.choose b₁.val) : ℝ) : ℂ) *
              t ^ b₁.val * r ^ (N - b₁.val) * Complex.exp (Complex.I * (b₁.val : ℂ) * (φ : ℂ))) *
             (star (Complex.exp (Complex.I * (b₁.val : ℂ) * (φ : ℂ))) *
              (star (r ^ (N - b₁.val)) * (star (t ^ b₁.val) *
              (((Real.sqrt (N.choose b₁.val) : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)))))
            = (((1 / Real.sqrt 2 : ℝ) : ℂ) * ((1 / Real.sqrt 2 : ℝ) : ℂ)) *
              (((Real.sqrt (N.choose b₁.val) : ℝ) : ℂ) * ((Real.sqrt (N.choose b₁.val) : ℝ) : ℂ)) *
              (t ^ b₁.val * star (t ^ b₁.val)) * (r ^ (N - b₁.val) * star (r ^ (N - b₁.val))) *
              (Complex.exp (Complex.I * (b₁.val : ℂ) * (φ : ℂ)) *
                star (Complex.exp (Complex.I * (b₁.val : ℂ) * (φ : ℂ)))) := by ring
          _ = (1 / 2 : ℂ) * ((N.choose b₁.val : ℝ) : ℂ) * ((‖t‖ ^ (2 * b₁.val) : ℝ) : ℂ) *
              ((‖r‖ ^ (2 * (N - b₁.val)) : ℝ) : ℂ) * 1 := by
              rw [hinv2, hsqrt_ch, hpow_norm, hpow_norm, hexp_norm]
          _ = ((noonBinomWeight N t r b₁.val : ℝ) : ℂ) := by
              simp [noonBinomWeight]
      rw [hval]
      by_cases hlast : b₁ = Fin.last N
      · subst hlast
        simp [noonBinomWeight]
      · have hlt : b₁.val < N := by
          have := b₁.isLt
          have : b₁.val ≠ N := fun h => hlast (Fin.ext h)
          omega
        simp [hlast, hlt]
    · have h0 : ∀ c : Fin (N + 1),
          noonTripartiteKet N t r φ ((1, b₁), c) * star (noonTripartiteKet N t r φ ((1, b₂), c)) = 0 := by
        intro c
        by_cases h1 : b₁.val + c.val = N
        · have h2 : b₂.val + c.val ≠ N := fun h => hbb (Fin.ext (by omega))
          simp [noonTripartiteKet, h2]
        · simp [noonTripartiteKet, h1]
      rw [Finset.sum_eq_zero fun c _ => h0 c]
      by_cases hb1 : b₁ = Fin.last N
      · subst hb1; simp [hbb, Ne.symm hbb]
      · simp [hbb, hb1]

/-- Normalized eigenvector `|λ₁(φ)⟩` of Eq. (17) with eigenvalue `λ₁ = (1 + |t|^{2N}) / 2`. -/
def eigVec1 (N : ℕ) (t : ℂ) (φ : ℝ) : Fin 2 × Fin (N + 1) → ℂ := fun p =>
  let normInv : ℂ := ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ)
  if p = (0, 0) then normInv
  else if p = (1, Fin.last N) then normInv * t ^ N * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))
  else 0

/-- Normalized zero-eigenvalue eigenvector `|λ₂(φ)⟩` of Eq. (18) with eigenvalue `λ₂ = 0`. -/
def eigVec2 (N : ℕ) (t : ℂ) (φ : ℝ) : Fin 2 × Fin (N + 1) → ℂ := fun p =>
  let normInv : ℂ := ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ)
  if p = (0, 0) then -normInv * star (t ^ N)
  else if p = (1, Fin.last N) then normInv * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))
  else 0

/-- Explicit positive semidefinite square root `ρ_{AB}^{1/2}` of the lossy N00N state Eq. (16). -/
def lossyNoonSqrtMat (N : ℕ) (t r : ℂ) (φ : ℝ) :
    Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ :=
  let lam1 : ℝ := (1 + ‖t‖ ^ (2 * N)) / 2
  Matrix.of fun p q =>
    ((Real.sqrt lam1 : ℝ) : ℂ) * eigVec1 N t φ p * star (eigVec1 N t φ q) +
    if p = q ∧ p.1 = 1 ∧ p.2.val < N then
      ((Real.sqrt (noonBinomWeight N t r p.2.val) : ℝ) : ℂ)
    else 0

private lemma lossyNoonSqrtMat_isHermitian (N : ℕ) (t r : ℂ) (φ : ℝ) :
    (lossyNoonSqrtMat N t r φ).IsHermitian := by
  have hstar_r : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun _ => by simp
  ext p q
  simp only [Matrix.conjTranspose_apply, lossyNoonSqrtMat, Matrix.of_apply, star_add, star_mul,
    star_star, hstar_r]
  have hif : star (if q = p ∧ q.1 = 1 ∧ q.2.val < N then
      ((Real.sqrt (noonBinomWeight N t r q.2.val) : ℝ) : ℂ) else 0) =
      if p = q ∧ p.1 = 1 ∧ p.2.val < N then
      ((Real.sqrt (noonBinomWeight N t r p.2.val) : ℝ) : ℂ) else 0 := by
    by_cases h1 : q = p ∧ q.1 = 1 ∧ q.2.val < N
    · rcases h1 with ⟨rfl, h11, h12⟩; simp [h11, h12]
    · have h2 : ¬(p = q ∧ p.1 = 1 ∧ p.2.val < N) :=
        fun ⟨hpq, hp1, hp2⟩ => h1 ⟨hpq.symm, hpq ▸ hp1, hpq ▸ hp2⟩
      simp [h1, h2]
  rw [hif]; ring

private lemma lossyNoonSqrtMat_posSemidef (N : ℕ) (t r : ℂ) (φ : ℝ) :
    (lossyNoonSqrtMat N t r φ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨lossyNoonSqrtMat_isHermitian N t r φ, fun v => ?_⟩
  set lam1 : ℝ := (1 + ‖t‖ ^ (2 * N)) / 2
  set c : ℂ := ∑ p : Fin 2 × Fin (N + 1), star (v p) * eigVec1 N t φ p
  have hq : star v ⬝ᵥ lossyNoonSqrtMat N t r φ *ᵥ v =
      ((Real.sqrt lam1 * ‖c‖ ^ 2 +
        ∑ p : Fin 2 × Fin (N + 1),
          if p.1 = 1 ∧ p.2.val < N then Real.sqrt (noonBinomWeight N t r p.2.val) * ‖v p‖ ^ 2 else 0 : ℝ) : ℂ) := by
    simp only [dotProduct, Matrix.mulVec, lossyNoonSqrtMat, Matrix.of_apply, Pi.star_apply,
      add_mul, mul_add, Finset.sum_add_distrib, Complex.ofReal_add, Complex.ofReal_sum]
    congr 1
    · rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, ← Complex.star_def]
      simp only [c, star_sum, star_mul, star_star]
      conv_rhs => arg 2; rw [Finset.sum_mul]
      conv_rhs => rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ => ?_
      conv_lhs => rw [Finset.mul_sum]
      conv_rhs => rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    · refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.mul_sum]
      have hsingle : ∑ q : Fin 2 × Fin (N + 1),
          star (v p) * ((if p = q ∧ p.1 = 1 ∧ p.2.val < N then
            ((Real.sqrt (noonBinomWeight N t r p.2.val) : ℝ) : ℂ) else 0) * v q) =
          if p.1 = 1 ∧ p.2.val < N then
            ((Real.sqrt (noonBinomWeight N t r p.2.val) * ‖v p‖ ^ 2 : ℝ) : ℂ) else 0 := by
        rw [Finset.sum_eq_single p]
        · by_cases hp : p.1 = 1 ∧ p.2.val < N
          · simp only [hp, and_self, ↓reduceIte]
            rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj,
              ← Complex.star_def]; ring
          · simp [hp]
        · intro q _ hqp
          have : ¬(p = q ∧ p.1 = 1 ∧ p.2.val < N) := fun h => hqp h.1.symm
          simp [this]
        · simp
      rw [hsingle]
      split_ifs <;> simp
  rw [hq, Complex.nonneg_iff]
  simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
  have h1 : 0 ≤ Real.sqrt lam1 * ‖c‖ ^ 2 := by positivity
  have h2 : 0 ≤ ∑ p : Fin 2 × Fin (N + 1),
      if p.1 = 1 ∧ p.2.val < N then Real.sqrt (noonBinomWeight N t r p.2.val) * ‖v p‖ ^ 2 else 0 :=
    Finset.sum_nonneg fun p _ => by split_ifs <;> positivity
  linarith

/-- Exact spectral decomposition `ρ_{AB} = λ₁ |λ₁⟩⟨λ₁| + ∑_{n<N} c_n |0,n⟩⟨0,n|` (Eqs. (16)–(18))
and `lossyNoonSqrtMat² = lossyNoonMat`. -/
theorem lossyNoonSqrtMat_sq (N : ℕ) (_hN : 1 ≤ N) (t r : ℂ) (φ : ℝ) :
    lossyNoonSqrtMat N t r φ * lossyNoonSqrtMat N t r φ = lossyNoonMat N t r φ := by
  set lam1 : ℝ := (1 + ‖t‖ ^ (2 * N)) / 2
  have h1pos : 0 < 1 + ‖t‖ ^ (2 * N) := by positivity
  have hlam1_nn : 0 ≤ lam1 := by positivity
  have hnorm1 : ∑ x : Fin 2 × Fin (N + 1), star (eigVec1 N t φ x) * eigVec1 N t φ x = 1 := by
    have hne : ((0 : Fin 2), (0 : Fin (N + 1))) ≠ (1, Fin.last N) := by simp
    have hsum : ∑ x : Fin 2 × Fin (N + 1), star (eigVec1 N t φ x) * eigVec1 N t φ x =
        star (eigVec1 N t φ (0, 0)) * eigVec1 N t φ (0, 0) +
        star (eigVec1 N t φ (1, Fin.last N)) * eigVec1 N t φ (1, Fin.last N) := by
      rw [← Finset.sum_subset (s₁ := {(0, 0), (1, Fin.last N)}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [eigVec1, hx.1, hx.2]
    rw [hsum]
    have hsq : ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
        ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) =
        ((1 / (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt h1pos.le]
    have hpow : star (t ^ N) * t ^ N = ((‖t‖ ^ (2 * N) : ℝ) : ℂ) := by
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow,
        ← pow_mul, mul_comm]
    have hexp : star (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) *
        Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, ← Complex.exp_add]
      have : starRingEnd ℂ (Complex.I * (N : ℂ) * (φ : ℂ)) + Complex.I * (N : ℂ) * (φ : ℂ) = 0 := by
        simp [Complex.conj_I]
      rw [this, Complex.exp_zero]
    have hstar_r : star ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) =
        ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) := by simp
    simp only [eigVec1, ↓reduceIte, hne.symm, star_mul, hstar_r]
    calc ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) +
         (star (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) *
           (star (t ^ N) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ))) *
         (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * t ^ N *
           Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)))
        = (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ)) *
          (1 + (star (t ^ N) * t ^ N) * (star (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) *
            Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)))) := by ring
      _ = ((1 / (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * (1 + ((‖t‖ ^ (2 * N) : ℝ) : ℂ) * 1) := by
          rw [hsq, hpow, hexp]
      _ = 1 := by
          have hneC : (1 + (‖t‖ ^ (2 * N) : ℂ)) ≠ 0 := by
            have : (1 + ‖t‖ ^ (2 * N) : ℝ) ≠ 0 := h1pos.ne'
            exact_mod_cast this
          push_cast; field_simp [hneC]
  have horth : ∀ x : Fin 2 × Fin (N + 1), x.1 = 1 ∧ x.2.val < N → eigVec1 N t φ x = 0 := by
    intro x ⟨hx1, hx2⟩
    have h1 : x ≠ (0, 0) := fun h => by rw [h] at hx1; norm_num at hx1
    have h2 : x ≠ (1, Fin.last N) := fun h => by rw [h] at hx2; simp at hx2
    simp [eigVec1, h1, h2]
  -- Compute matrix product entrywise
  ext p q
  simp only [Matrix.mul_apply, lossyNoonSqrtMat, Matrix.of_apply]
  have hterm' : ∀ x : Fin 2 × Fin (N + 1),
      (((Real.sqrt lam1 : ℝ) : ℂ) * eigVec1 N t φ p * star (eigVec1 N t φ x) +
        if p = x ∧ p.1 = 1 ∧ p.2.val < N then ((Real.sqrt (noonBinomWeight N t r p.2.val) : ℝ) : ℂ) else 0) *
      (((Real.sqrt lam1 : ℝ) : ℂ) * eigVec1 N t φ x * star (eigVec1 N t φ q) +
        if x = q ∧ x.1 = 1 ∧ x.2.val < N then ((Real.sqrt (noonBinomWeight N t r x.2.val) : ℝ) : ℂ) else 0) =
      ((lam1 : ℝ) : ℂ) * eigVec1 N t φ p * star (eigVec1 N t φ q) * (star (eigVec1 N t φ x) * eigVec1 N t φ x) +
      if x = p ∧ p = q ∧ p.1 = 1 ∧ p.2.val < N then
        ((noonBinomWeight N t r p.2.val : ℝ) : ℂ) else 0 := by
    intro x
    have hlam_sq : ((Real.sqrt lam1 : ℝ) : ℂ) * ((Real.sqrt lam1 : ℝ) : ℂ) = ((lam1 : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt hlam1_nn]
    by_cases hx : x.1 = 1 ∧ x.2.val < N
    · have he0 : eigVec1 N t φ x = 0 := horth x hx
      by_cases hpx : p = x
      · subst hpx
        by_cases hxq : p = q
        · subst hxq
          simp only [he0, star_zero, mul_zero, zero_add, hx, and_self, ↓reduceIte]
          rw [← Complex.ofReal_mul, Real.mul_self_sqrt (noonBinomWeight_nonneg N t r p.2.val)]
        · simp [he0, hx, hxq]
      · simp [he0, hpx, Ne.symm hpx]
    · have h1 : ¬(p = x ∧ p.1 = 1 ∧ p.2.val < N) := fun h => hx (h.1 ▸ h.2)
      have h2 : ¬(x = q ∧ x.1 = 1 ∧ x.2.val < N) := fun h => hx h.2
      have h3 : ¬(x = p ∧ p = q ∧ p.1 = 1 ∧ p.2.val < N) := fun h => hx (h.1 ▸ h.2.2)
      simp only [h1, h2, h3, ↓reduceIte, add_zero]
      calc ((Real.sqrt lam1 : ℝ) : ℂ) * eigVec1 N t φ p * star (eigVec1 N t φ x) *
            (((Real.sqrt lam1 : ℝ) : ℂ) * eigVec1 N t φ x * star (eigVec1 N t φ q))
          = (((Real.sqrt lam1 : ℝ) : ℂ) * ((Real.sqrt lam1 : ℝ) : ℂ)) *
            eigVec1 N t φ p * star (eigVec1 N t φ q) * (star (eigVec1 N t φ x) * eigVec1 N t φ x) := by ring
        _ = ((lam1 : ℝ) : ℂ) * eigVec1 N t φ p * star (eigVec1 N t φ q) *
            (star (eigVec1 N t φ x) * eigVec1 N t φ x) := by rw [hlam_sq]
  rw [Finset.sum_congr rfl fun x _ => hterm' x]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, hnorm1, mul_one]
  have hdiag : ∑ x : Fin 2 × Fin (N + 1),
      (if x = p ∧ p = q ∧ p.1 = 1 ∧ p.2.val < N then ((noonBinomWeight N t r p.2.val : ℝ) : ℂ) else 0) =
      if p = q ∧ p.1 = 1 ∧ p.2.val < N then ((noonBinomWeight N t r p.2.val : ℝ) : ℂ) else 0 := by
    rw [Finset.sum_eq_single p]
    · simp
    · intro x _ hxp; simp [hxp]
    · simp
  rw [hdiag]
  -- Now match lam1 * eigVec1 p * star (eigVec1 q) + diag with lossyNoonMat p q
  have hcoef : ((lam1 : ℝ) : ℂ) * (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
      ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ)) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul, one_div_mul_one_div, Real.mul_self_sqrt h1pos.le]
    have hR : lam1 * (1 / (1 + ‖t‖ ^ (2 * N))) = 1 / 2 := by
      simp only [lam1]; field_simp [h1pos.ne']
    rw [hR]; push_cast; rfl
  have hexp_star : star (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) =
      Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  have hexp_norm : Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) *
      star (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) = 1 := by
    rw [hexp_star, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hpow_norm : t ^ N * star (t ^ N) = ((‖t‖ ^ (2 * N) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm]
  have hstar_r : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun _ => by simp
  simp only [lossyNoonMat, Matrix.of_apply]
  by_cases hp0 : p = (0, 0) <;> by_cases hq0 : q = (0, 0)
  · subst hp0; subst hq0
    simp only [eigVec1, ↓reduceIte, and_self, hstar_r]
    have : ((lam1 : ℝ) : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
        ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) = (1 / 2 : ℂ) := by
      rw [mul_assoc, hcoef]
    simpa using this
  · subst hp0
    by_cases hqN : q = (1, Fin.last N)
    · subst hqN
      simp only [eigVec1, ↓reduceIte, hq0, and_self, and_false, Prod.mk.injEq,
        zero_ne_one, false_and, add_zero, star_mul, hstar_r, hexp_star]
      calc ((lam1 : ℝ) : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
            (Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) *
              (star (t ^ N) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ)))
          = (((lam1 : ℝ) : ℂ) * (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
              ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ))) *
            star (t ^ N) * Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) := by ring
        _ = (1 / 2 : ℂ) * star (t ^ N) * Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) := by
            rw [hcoef]
    · simp [eigVec1, hq0, hqN]
  · subst hq0
    by_cases hpN : p = (1, Fin.last N)
    · subst hpN
      simp only [eigVec1, ↓reduceIte, hp0, and_self, true_and, false_and, add_zero,
        hstar_r]
      calc ((lam1 : ℝ) : ℂ) * (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * t ^ N *
            Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) *
            ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ)
          = (((lam1 : ℝ) : ℂ) * (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
              ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ))) *
            t ^ N * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) := by ring
        _ = (1 / 2 : ℂ) * t ^ N * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) := by rw [hcoef]
    · simp [eigVec1, hp0, hpN]
  · by_cases hpN : p = (1, Fin.last N) <;> by_cases hqN : q = (1, Fin.last N)
    · subst hpN; subst hqN
      simp only [eigVec1, ↓reduceIte, hp0, and_self, false_and, Fin.val_last, lt_irrefl, and_false,
        add_zero, star_mul, hstar_r]
      calc ((lam1 : ℝ) : ℂ) * (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * t ^ N *
            Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) *
            (star (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) *
              (star (t ^ N) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ)))
          = (((lam1 : ℝ) : ℂ) * (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
              ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ))) *
            (t ^ N * star (t ^ N)) *
            (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) *
              star (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)))) := by ring
        _ = (1 / 2 : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ) * 1 := by rw [hcoef, hpow_norm, hexp_norm]
        _ = (1 / 2 : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ) := mul_one _
    · simp [eigVec1, hq0, hpN, hqN]
    · simp [eigVec1, hp0, hpN, hqN]
    · simp [eigVec1, hp0, hq0, hpN, hqN]

/-- The lossy N00N state Eq. (16) packaged as an authentic Qatlib `MState (Fin 2 × Fin (N + 1))`. -/
def lossyNoonState (N : ℕ) (hN : 1 ≤ N) (t r : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (φ : ℝ) :
    MState (Fin 2 × Fin (N + 1)) where
  M := ⟨lossyNoonMat N t r φ, by
    show (lossyNoonMat N t r φ).IsHermitian
    rw [← lossyNoonSqrtMat_sq N hN t r φ, Matrix.IsHermitian, Matrix.conjTranspose_mul,
      (lossyNoonSqrtMat_isHermitian N t r φ).eq]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    change (lossyNoonMat N t r φ).PosSemidef
    rw [← lossyNoonSqrtMat_sq N hN t r φ]
    simpa [(lossyNoonSqrtMat_isHermitian N t r φ).eq] using
      Matrix.posSemidef_conjTranspose_mul_self (lossyNoonSqrtMat N t r φ)
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    have htrC : (lossyNoonMat N t r φ).trace = 1 := by
      simp only [Matrix.trace, Matrix.diag, Fintype.sum_prod_type, Fin.sum_univ_two]
      have h0 : ∑ b : Fin (N + 1), lossyNoonMat N t r φ (0, b) (0, b) = (1 / 2 : ℂ) := by
        rw [Finset.sum_eq_single (0 : Fin (N + 1))]
        · simp [lossyNoonMat]
        · intro b _ hb; simp [lossyNoonMat, hb]
        · simp
      have h1 : ∑ b : Fin (N + 1), lossyNoonMat N t r φ (1, b) (1, b) = (1 / 2 : ℂ) := by
        have hterm : ∀ b : Fin (N + 1),
            lossyNoonMat N t r φ (1, b) (1, b) =
            (if b = Fin.last N then (1 / 2 : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ) else 0) +
            ((if b.val < N then noonBinomWeight N t r b.val else 0 : ℝ) : ℂ) := by
          intro b
          by_cases hlast : b = Fin.last N
          · subst hlast; simp [lossyNoonMat]
          · have hlt : b.val < N := by have := b.isLt; have : b.val ≠ N := fun h => hlast (Fin.ext h); omega
            simp [lossyNoonMat, hlast, hlt]
        rw [Finset.sum_congr rfl fun b _ => hterm b]
        simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
          ← Complex.ofReal_sum, noonBinomWeight_sum_lt N t r htr]
        push_cast; ring
      rw [h0, h1]; norm_num
    change ((lossyNoonMat N t r φ).trace).re = 1
    rw [htrC, Complex.one_re]

/-- Exact PSD square root of `lossyNoonState`: `ρ_{AB}^{1/2} = lossyNoonSqrtMat N t r φ`. -/
theorem lossyNoonState_sqrt_eq (N : ℕ) (hN : 1 ≤ N) (t r : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (φ : ℝ) :
    (lossyNoonState N hN t r htr φ).M.sqrt.mat = lossyNoonSqrtMat N t r φ := by
  let R : HermitianMat (Fin 2 × Fin (N + 1)) ℂ :=
    ⟨lossyNoonSqrtMat N t r φ, lossyNoonSqrtMat_isHermitian N t r φ⟩
  have hR : 0 ≤ R := by
    rw [HermitianMat.zero_le_iff]; exact lossyNoonSqrtMat_posSemidef N t r φ
  have hsq : R.mat * R.mat = (lossyNoonState N hN t r htr φ).M.mat :=
    lossyNoonSqrtMat_sq N hN t r φ
  have h := hermitianMat_sqrt_eq_of_sq hR hsq
  exact congrArg HermitianMat.mat h

/-! ### Section IV.A: Exact Spectral QFI of the Lossy N00N State (Eqs. (17)–(20)) -/

/-- Exact `φ`-derivative of the eigenvector `|λ₁(φ)⟩` (Eq. (17)) and exact spectral QFI
(Eqs. (19)–(20)):
- `|λ₁(φ)⟩` and `|λ₂(φ)⟩` are orthonormal eigenvectors of `ρ_{AB}` with eigenvalues
  `λ₁ = (1 + |t|^{2N}) / 2` and `λ₂ = 0`;
- `∂_φ |λ₁(φ)⟩` is orthogonal to every remaining eigenstate `|0, n⟩` (`n < N`), so all spectral
  cross terms vanish and `F_Q = λ₁ F₁` (Eq. (19));
- `F_1 = 4 (⟨∂_φ λ₁ | ∂_φ λ₁⟩ - |⟨λ₁ | ∂_φ λ₁⟩|²) = 4 N² |t|^{2N} / (1 + |t|^{2N})²`;
- `F_Q^{loss} = N² · (2 |t|^{2N}) / (1 + |t|^{2N})` (Eq. (20)), reducing to `F_Q^{lossless} = N²` at `|t| = 1`. -/
theorem lossyNoon_qfi_eq (N : ℕ) (hN : 1 ≤ N) (t r : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (φ : ℝ) :
    let lam1 : ℝ := (1 + ‖t‖ ^ (2 * N)) / 2
    let dEig1 : Fin 2 × Fin (N + 1) → ℂ := fun p => deriv (fun θ : ℝ => eigVec1 N t θ p) φ
    let F1 : ℝ := 4 * ((∑ p, star (dEig1 p) * dEig1 p).re - ‖∑ p, star (eigVec1 N t φ p) * dEig1 p‖ ^ 2)
    -- 1. Spectral eigenvalue equations for |λ₁⟩ and |λ₂⟩
    (lossyNoonState N hN t r htr φ).m *ᵥ eigVec1 N t φ = (lam1 : ℂ) • eigVec1 N t φ ∧
    (lossyNoonState N hN t r htr φ).m *ᵥ eigVec2 N t φ = 0 ∧
    -- 2. Orthogonality of ∂_φ |λ₁⟩ to all |0, n⟩ (n < N), so F_Q = λ₁ F₁ (no cross terms!)
    (∀ n : Fin (N + 1), n.val < N → dEig1 (1, n) = 0) ∧
    -- 3. Exact Eq. (19) and Eq. (20)
    F1 = 4 * (N : ℝ) ^ 2 * ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N)) ^ 2 ∧
    lam1 * F1 = (N : ℝ) ^ 2 * (2 * ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N))) := by
  set lam1 : ℝ := (1 + ‖t‖ ^ (2 * N)) / 2
  have h1pos : 0 < 1 + ‖t‖ ^ (2 * N) := by positivity
  have hne : ((0 : Fin 2), (0 : Fin (N + 1))) ≠ (1, Fin.last N) := by simp
  have hexp_star : star (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) =
      Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) := by
    rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
  have hexp_norm : Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) *
      star (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) = 1 := by
    rw [hexp_star, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hpow_norm : t ^ N * star (t ^ N) = ((‖t‖ ^ (2 * N) : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, norm_pow, ← pow_mul, mul_comm]
  -- Explicit derivative of eigVec1 N t · p at φ
  have hd_eq : ∀ p : Fin 2 × Fin (N + 1),
      deriv (fun θ : ℝ => eigVec1 N t θ p) φ =
      if p = (1, Fin.last N) then
        ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * t ^ N *
          (Complex.I * (N : ℂ) * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)))
      else 0 := by
    intro p
    by_cases hp0 : p = (0, 0)
    · subst hp0
      have hconst : (fun θ : ℝ => eigVec1 N t θ (0, 0)) = fun _ => ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) := by
        ext θ; simp [eigVec1]
      rw [hconst, deriv_const]; simp
    · by_cases hpN : p = (1, Fin.last N)
      · subst hpN
        have hfun : (fun θ : ℝ => eigVec1 N t θ (1, Fin.last N)) =
            fun θ : ℝ => (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * t ^ N) *
              Complex.exp ((Complex.I * (N : ℂ)) * (θ : ℂ)) := by
          ext θ; simp [eigVec1, hne.symm, mul_assoc]
        rw [hfun]
        simp only [↓reduceIte]
        have hd1 : HasDerivAt (fun θ : ℝ => (Complex.I * (N : ℂ)) * (θ : ℂ)) (Complex.I * (N : ℂ)) φ := by
          have := (Complex.ofRealCLM.hasDerivAt (x := φ)).const_mul (Complex.I * (N : ℂ))
          simpa using this
        have hd2 : HasDerivAt (fun θ : ℝ => Complex.exp ((Complex.I * (N : ℂ)) * (θ : ℂ)))
            (Complex.exp ((Complex.I * (N : ℂ)) * (φ : ℂ)) * (Complex.I * (N : ℂ))) φ :=
          hd1.cexp
        have hd3 := hd2.const_mul (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * t ^ N)
        rw [hd3.deriv]
        ring
      · have hconst : (fun θ : ℝ => eigVec1 N t θ p) = fun _ => 0 := by
          ext θ; simp [eigVec1, hp0, hpN]
        rw [hconst, deriv_const]
        simp [hpN]
  -- 1a. Eigenvalue equation for |λ₁⟩
  have heig1 : (lossyNoonState N hN t r htr φ).m *ᵥ eigVec1 N t φ = (lam1 : ℂ) • eigVec1 N t φ := by
    ext p
    have hsum : ∑ q : Fin 2 × Fin (N + 1), lossyNoonMat N t r φ p q * eigVec1 N t φ q =
        lossyNoonMat N t r φ p (0, 0) * eigVec1 N t φ (0, 0) +
        lossyNoonMat N t r φ p (1, Fin.last N) * eigVec1 N t φ (1, Fin.last N) := by
      rw [← Finset.sum_subset (s₁ := {(0, 0), (1, Fin.last N)}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
      · intro q _ hq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        simp [eigVec1, hq.1, hq.2]
    change ∑ q : Fin 2 × Fin (N + 1), lossyNoonMat N t r φ p q * eigVec1 N t φ q =
      (lam1 : ℂ) * eigVec1 N t φ p
    rw [hsum]
    by_cases hp0 : p = (0, 0)
    · subst hp0
      simp only [lossyNoonMat, Matrix.of_apply, eigVec1, ↓reduceIte, hne.symm, and_self,
        and_false, lam1]
      have hprod : star (t ^ N) * Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) *
          (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * t ^ N *
            Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) =
          ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ) := by
        calc _ = ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * (t ^ N * star (t ^ N)) *
              (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) *
                Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ)))) := by ring
          _ = _ := by rw [hpow_norm, ← hexp_star, hexp_norm, mul_one]
      calc (1 / 2 : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) +
            (1 / 2 : ℂ) * star (t ^ N) * Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) *
              (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * t ^ N *
                Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)))
          = (1 / 2 : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) +
            (1 / 2 : ℂ) * (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ)) := by
            rw [mul_assoc (1 / 2 : ℂ), mul_assoc (1 / 2 : ℂ), hprod]
        _ = (((1 + ‖t‖ ^ (2 * N)) / 2 : ℝ) : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) := by
            push_cast; ring
    · by_cases hpN : p = (1, Fin.last N)
      · subst hpN
        simp only [lossyNoonMat, Matrix.of_apply, eigVec1, ↓reduceIte, hne, hne.symm, and_self,
          false_and, and_false, lam1]
        push_cast; ring
      · simp [lossyNoonMat, eigVec1, hp0, hpN]
  -- 1b. Eigenvalue equation for |λ₂⟩
  have heig2 : (lossyNoonState N hN t r htr φ).m *ᵥ eigVec2 N t φ = 0 := by
    ext p
    have hsum : ∑ q : Fin 2 × Fin (N + 1), lossyNoonMat N t r φ p q * eigVec2 N t φ q =
        lossyNoonMat N t r φ p (0, 0) * eigVec2 N t φ (0, 0) +
        lossyNoonMat N t r φ p (1, Fin.last N) * eigVec2 N t φ (1, Fin.last N) := by
      rw [← Finset.sum_subset (s₁ := {(0, 0), (1, Fin.last N)}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
      · intro q _ hq
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        simp [eigVec2, hq.1, hq.2]
    change ∑ q : Fin 2 × Fin (N + 1), lossyNoonMat N t r φ p q * eigVec2 N t φ q = 0
    rw [hsum]
    by_cases hp0 : p = (0, 0)
    · subst hp0
      simp only [lossyNoonMat, Matrix.of_apply, eigVec2, ↓reduceIte, hne.symm, and_self,
        and_false]
      have hexp1 : Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) *
          Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) = 1 := by
        rw [← Complex.exp_add, neg_add_cancel, Complex.exp_zero]
      calc (1 / 2 : ℂ) * (-((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * star (t ^ N)) +
            (1 / 2 : ℂ) * star (t ^ N) * Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) *
              (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
                Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)))
          = -(1 / 2 : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * star (t ^ N) +
            (1 / 2 : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * star (t ^ N) *
              (Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) *
                Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) := by ring
        _ = 0 := by rw [hexp1, mul_one]; ring
    · by_cases hpN : p = (1, Fin.last N)
      · subst hpN
        simp only [lossyNoonMat, Matrix.of_apply, eigVec2, ↓reduceIte, hne, hne.symm, and_self,
          false_and, and_false]
        calc (1 / 2 : ℂ) * t ^ N * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) *
              (-((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) * star (t ^ N)) +
              (1 / 2 : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ) *
                (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
                  Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)))
            = -(1 / 2 : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
              (t ^ N * star (t ^ N)) * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) +
              (1 / 2 : ℂ) * ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) : ℝ) : ℂ) *
              ((‖t‖ ^ (2 * N) : ℝ) : ℂ) * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ)) := by ring
          _ = 0 := by rw [hpow_norm]; ring
      · simp [lossyNoonMat, hp0, hpN]
  -- 2. Orthogonality to |0, n⟩ (n < N)
  have horth_d : ∀ n : Fin (N + 1), n.val < N → deriv (fun θ : ℝ => eigVec1 N t θ (1, n)) φ = 0 := by
    intro n hn
    rw [hd_eq]
    have hneN : ((1 : Fin 2), n) ≠ (1, Fin.last N) := by
      intro h; have := congrArg (fun p : Fin 2 × Fin (N + 1) => p.2.val) h
      simp at this; omega
    simp [hneN]
  -- 3. Evaluate F₁ and λ₁ F₁
  have hnorm_d : (∑ p : Fin 2 × Fin (N + 1),
      star (deriv (fun θ : ℝ => eigVec1 N t θ p) φ) * deriv (fun θ : ℝ => eigVec1 N t θ p) φ).re =
      (N : ℝ) ^ 2 * ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N)) := by
    rw [Finset.sum_eq_single (1, Fin.last N)]
    · rw [hd_eq]
      simp only [↓reduceIte]
      rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
      simp only [norm_mul, norm_pow, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast]
      have hexp_n : ‖Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have : (Complex.I * (N : ℂ) * (φ : ℂ)).re = 0 := by
          simp [Complex.I_re, Complex.I_im]
        rw [this, Real.exp_zero]
      rw [hexp_n, mul_one, mul_pow, mul_pow, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (1 + ‖t‖ ^ (2 * N))),
        div_pow, one_pow, Real.sq_sqrt h1pos.le, ← pow_mul, mul_comm N 2]
      ring
    · intro p _ hp; rw [hd_eq]; simp [hp]
    · simp
  have hoverlap : ‖∑ p : Fin 2 × Fin (N + 1),
      star (eigVec1 N t φ p) * deriv (fun θ : ℝ => eigVec1 N t θ p) φ‖ ^ 2 =
      ((N : ℝ) * ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N))) ^ 2 := by
    rw [Finset.sum_eq_single (1, Fin.last N)]
    · rw [hd_eq]
      simp only [eigVec1, hne.symm, ↓reduceIte, norm_mul, norm_star, norm_pow,
        Complex.norm_I, one_mul, Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs]
      have hexp_n : ‖Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))‖ = 1 := by
        rw [Complex.norm_exp]
        have : (Complex.I * (N : ℂ) * (φ : ℂ)).re = 0 := by
          simp [Complex.I_re, Complex.I_im]
        rw [this, Real.exp_zero]
      rw [hexp_n, mul_one, mul_one,
        abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)))]
      have hsq : (1 / Real.sqrt (1 + ‖t‖ ^ (2 * N))) * (1 / Real.sqrt (1 + ‖t‖ ^ (2 * N))) =
          1 / (1 + ‖t‖ ^ (2 * N)) := by
        rw [one_div_mul_one_div, Real.mul_self_sqrt h1pos.le]
      have hpow2 : ‖t‖ ^ N * ‖t‖ ^ N = ‖t‖ ^ (2 * N) := by rw [← pow_add, two_mul]
      calc (1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) * ‖t‖ ^ N *
            (1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) * ‖t‖ ^ N * (N : ℝ))) ^ 2
          = (((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N))) * (1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)))) *
              (‖t‖ ^ N * ‖t‖ ^ N) * (N : ℝ)) ^ 2 := by ring
        _ = (1 / (1 + ‖t‖ ^ (2 * N)) * ‖t‖ ^ (2 * N) * (N : ℝ)) ^ 2 := by rw [hsq, hpow2]
        _ = ((N : ℝ) * ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N))) ^ 2 := by ring
    · intro p _ hp; rw [hd_eq]; simp [hp]
    · simp
  have hF1 : 4 * ((∑ p, star (deriv (fun θ : ℝ => eigVec1 N t θ p) φ) *
        deriv (fun θ : ℝ => eigVec1 N t θ p) φ).re -
        ‖∑ p, star (eigVec1 N t φ p) * deriv (fun θ : ℝ => eigVec1 N t θ p) φ‖ ^ 2) =
      4 * (N : ℝ) ^ 2 * ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N)) ^ 2 := by
    rw [hnorm_d, hoverlap]
    field_simp [h1pos.ne']
    ring
  have hFQ : lam1 * (4 * ((∑ p, star (deriv (fun θ : ℝ => eigVec1 N t θ p) φ) *
        deriv (fun θ : ℝ => eigVec1 N t θ p) φ).re -
        ‖∑ p, star (eigVec1 N t φ p) * deriv (fun θ : ℝ => eigVec1 N t θ p) φ‖ ^ 2)) =
      (N : ℝ) ^ 2 * (2 * ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N))) := by
    rw [hF1]
    simp only [lam1]
    field_simp [h1pos.ne']
    ring
  exact ⟨heig1, heig2, horth_d, hF1, hFQ⟩

/-! ### Section IV.B: Exact Closed-Form `W_{AB}` for ALL `N ≥ 1`, Sharp Dichotomy (`s002`), and Errata (`e002`, `e003`) -/

/-- Exact closed form of the `3 × 3` matrix `W_{AB}` (Eq. (21)) for the lossy N00N state Eq. (16)
for EVERY `N ≥ 1` and EVERY `t, r` with `|t|² + |r|² = 1`:
`W_{AB} = diag(|r|^N / √(1 + |t|^{2N}), |r|^N / √(1 + |t|^{2N}), (1 - |t|^{2N}) / (1 + |t|^{2N}))`. -/
theorem lossyNoon_lquMatrixW_eq (N : ℕ) (hN : 1 ≤ N) (t r : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (φ : ℝ) :
    lquMatrixW (lossyNoonState N hN t r htr φ) =
      Matrix.diagonal ![‖r‖ ^ N / Real.sqrt (1 + ‖t‖ ^ (2 * N)),
        ‖r‖ ^ N / Real.sqrt (1 + ‖t‖ ^ (2 * N)),
        (1 - ‖t‖ ^ (2 * N)) / (1 + ‖t‖ ^ (2 * N))] := by
  set ρ := lossyNoonState N hN t r htr φ
  have hsqrt : ρ.M.sqrt.mat = lossyNoonSqrtMat N t r φ := lossyNoonState_sqrt_eq N hN t r htr φ
  set R := lossyNoonSqrtMat N t r φ
  have h1pos : 0 < 1 + ‖t‖ ^ (2 * N) := by positivity
  -- Key entries of R = lossyNoonSqrtMat N t r φ:
  -- Only nonzero entries of R are:
  -- (0,0)-(0,0): 1 / √(2(1+|t|^{2N}))
  -- (0,0)-(1,N) and (1,N)-(0,0): off-diagonal coherence
  -- (1,N)-(1,N): |t|^{2N} / √(2(1+|t|^{2N}))
  -- (1,n)-(1,n) for n < N: √(noonBinomWeight N t r n), in particular n=0 gives |r|^N / √2
  have h0_lt : (0 : Fin (N + 1)).val < N := by simp; omega
  have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have hR_00 : R (0, 0) (0, 0) = ((1 / Real.sqrt (2 * (1 + ‖t‖ ^ (2 * N))) : ℝ) : ℂ) := by
    simp only [R, lossyNoonSqrtMat, Matrix.of_apply, eigVec1, ↓reduceIte,
      zero_ne_one, false_and, and_false, add_zero, Complex.star_def,
      Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, ← Complex.ofReal_mul]
    congr 1
    rw [mul_assoc, one_div_mul_one_div, Real.mul_self_sqrt h1pos.le]
    have hsq2 : Real.sqrt (2 * (1 + ‖t‖ ^ (2 * N))) = Real.sqrt 2 * Real.sqrt (1 + ‖t‖ ^ (2 * N)) :=
      Real.sqrt_mul (by norm_num) _
    have hsqd : Real.sqrt ((1 + ‖t‖ ^ (2 * N)) / 2) = Real.sqrt (1 + ‖t‖ ^ (2 * N)) / Real.sqrt 2 :=
      Real.sqrt_div h1pos.le 2
    rw [hsq2, hsqd]
    have hs1 : Real.sqrt (1 + ‖t‖ ^ (2 * N)) ≠ 0 := (Real.sqrt_pos.mpr h1pos).ne'
    have hs2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp [hs1, hs2]
    rw [Real.sq_sqrt h1pos.le]
  have hR_10 : R (1, 0) (1, 0) = ((‖r‖ ^ N / Real.sqrt 2 : ℝ) : ℂ) := by
    have h10_00 : ((1 : Fin 2), (0 : Fin (N + 1))) ≠ (0, 0) := by simp
    have h10_1N : ((1 : Fin 2), (0 : Fin (N + 1))) ≠ (1, Fin.last N) := by
      simp [h0_ne_last]
    have hN0 : 0 < N := by omega
    simp only [R, lossyNoonSqrtMat, Matrix.of_apply, eigVec1, h10_00, h10_1N, ↓reduceIte,
      mul_zero, zero_mul, zero_add, hN0, and_self, noonBinomWeight, Fin.val_zero,
      Nat.choose_zero_right, Nat.cast_one, mul_one, pow_zero, Nat.sub_zero]
    congr 1
    rw [one_div_mul_eq_div, Real.sqrt_div (by positivity), mul_comm 2 N, pow_mul,
      Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ‖r‖ ^ N)]
  have hR_a0_zero : ∀ (b : Fin (N + 1)) (q : Fin 2 × Fin (N + 1)), b ≠ 0 → R (0, b) q = 0 := by
    intro b q hb
    have h1 : ((0 : Fin 2), b) ≠ (0, 0) := by simp [hb]
    have h2 : ((0 : Fin 2), b) ≠ (1, Fin.last N) := by simp
    simp [R, lossyNoonSqrtMat, eigVec1, h1, h2]
  have hR_q_a0_zero : ∀ (p : Fin 2 × Fin (N + 1)) (b : Fin (N + 1)), b ≠ 0 → R p (0, b) = 0 := by
    intro p b hb
    have hH := congrFun (congrFun (lossyNoonSqrtMat_isHermitian N t r φ).eq (0, b)) p
    simp only [Matrix.conjTranspose_apply] at hH
    have h0 := hR_a0_zero b p hb
    have : star (R p (0, b)) = 0 := by simpa [R, h0] using hH
    exact star_eq_zero.mp this
  have hR_10_off : ∀ q : Fin 2 × Fin (N + 1), q ≠ (1, 0) → R (1, 0) q = 0 := by
    intro q hq
    have h10_00 : ((1 : Fin 2), (0 : Fin (N + 1))) ≠ (0, 0) := by simp
    have h10_1N : ((1 : Fin 2), (0 : Fin (N + 1))) ≠ (1, Fin.last N) := by simp [h0_ne_last]
    simp [R, lossyNoonSqrtMat, eigVec1, h10_00, h10_1N, hq.symm]
  have hR_q_10_off : ∀ p : Fin 2 × Fin (N + 1), p ≠ (1, 0) → R p (1, 0) = 0 := by
    intro p hp
    have hH := congrFun (congrFun (lossyNoonSqrtMat_isHermitian N t r φ).eq (1, 0)) p
    simp only [Matrix.conjTranspose_apply] at hH
    have : star (R p (1, 0)) = 0 := by simpa [R, hR_10_off p hp] using hH
    exact star_eq_zero.mp this
  -- Helper: Tr(R (A ⊗ I) R (B ⊗ I)) expanded over (a₁,b₁,a₂,b₂,c₁,c₂)
  have htr_form : ∀ (A B : Matrix (Fin 2) (Fin 2) ℂ),
      (R * (A ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ)) * R *
        (B ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ))).trace =
      ∑ a₁ : Fin 2, ∑ a₂ : Fin 2, ∑ a₃ : Fin 2, ∑ a₄ : Fin 2,
        A a₂ a₃ * B a₄ a₁ * ∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (a₁, b₁) (a₂, b₂) * R (a₃, b₂) (a₄, b₁) := by
    intro A B
    have hstep : ∀ (X : Matrix (Fin 2) (Fin 2) ℂ) (p q : Fin 2 × Fin (N + 1)),
        (R * (X ⊗ₖ (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ))) p q =
        ∑ a : Fin 2, R p (a, q.2) * X a q.1 := by
      intro X p q
      simp only [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
        Matrix.one_apply]
      refine Finset.sum_congr rfl fun a _ => ?_
      simp only [mul_ite, mul_one, mul_zero]
      rw [Finset.sum_ite_eq' Finset.univ q.2]; simp
    rw [Matrix.mul_assoc (R * (A ⊗ₖ 1)) R (B ⊗ₖ 1)]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, hstep]
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    -- reorder sums from (a₁, b₁, a₃, b₂, a₂, a₄) to (a₁, a₂, a₃, a₄, b₁, b₂)
    refine Finset.sum_congr rfl fun a₁ _ => ?_
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₃; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₃; arg 2; ext b₂; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₃; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₃; arg 2; ext a₂; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₃; arg 2; ext a₂; arg 2; ext b₂; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext a₃; arg 2; ext a₂; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a₂ _ => Finset.sum_congr rfl fun a₃ _ =>
      Finset.sum_congr rfl fun a₄ _ => Finset.sum_congr rfl fun b₁ _ =>
      Finset.sum_congr rfl fun b₂ _ => by ring
  -- Evaluate the 16 block sums S(a₁, a₂, a₃, a₄) = ∑_{b₁,b₂} R(a₁,b₁)(a₂,b₂) R(a₃,b₂)(a₄,b₁)!
  -- Notice:
  -- S(0, 0, 1, 1) = R(0,0)(0,0) * R(1,0)(1,0) = |r|^N / (2 √(1+|t|^{2N}))
  -- S(1, 1, 0, 0) = R(1,0)(1,0) * R(0,0)(0,0) = |r|^N / (2 √(1+|t|^{2N}))
  -- S(0, 1, 0, 1) = 0, S(1, 0, 1, 0) = 0 (since b₁ = 0 ≠ N = b₂!)
  -- S(0, 0, 0, 1) = S(0, 0, 1, 0) = S(0, 1, 0, 0) = S(1, 0, 0, 0) = 0
  -- S(1, 1, 0, 1) = S(1, 1, 1, 0) = S(0, 1, 1, 1) = S(1, 0, 1, 1) = 0
  -- S(0, 1, 1, 0) = S(1, 0, 0, 1) = |R(0,0)(1,N)|² = |t|^{2N} / (2(1+|t|^{2N}))
  -- S(0, 0, 0, 0) + S(1, 1, 1, 1) - S(0, 1, 1, 0) - S(1, 0, 0, 1) = (1 - |t|^{2N}) / (1 + |t|^{2N})
  have hR_off_only : ∀ b₁ b₂ : Fin (N + 1), R (0, b₁) (1, b₂) ≠ 0 → b₁ = 0 ∧ b₂ = Fin.last N := by
    intro b₁ b₂ hne
    by_contra h
    apply hne
    by_cases hb1 : b₁ = 0
    · subst hb1
      have hb2 : b₂ ≠ Fin.last N := fun h2 => h ⟨rfl, h2⟩
      have hq0 : ((1 : Fin 2), b₂) ≠ (0, 0) := by simp
      have hqN : ((1 : Fin 2), b₂) ≠ (1, Fin.last N) := by simp [hb2]
      simp [R, lossyNoonSqrtMat, eigVec1, hq0, hqN]
    · exact hR_a0_zero b₁ (1, b₂) hb1
  have hR_off_only' : ∀ b₁ b₂ : Fin (N + 1), R (1, b₁) (0, b₂) ≠ 0 → b₁ = Fin.last N ∧ b₂ = 0 := by
    intro b₁ b₂ hne
    have hH := congrFun (congrFun (lossyNoonSqrtMat_isHermitian N t r φ).eq (0, b₂)) (1, b₁)
    simp only [Matrix.conjTranspose_apply] at hH
    have hne' : R (0, b₂) (1, b₁) ≠ 0 := by
      intro h0; apply hne
      have : star (R (1, b₁) (0, b₂)) = 0 := by simpa [R, h0] using hH
      exact star_eq_zero.mp this
    exact (hR_off_only b₂ b₁ hne').symm
  have hR_diag0_only : ∀ b₁ b₂ : Fin (N + 1), R (0, b₁) (0, b₂) ≠ 0 → b₁ = 0 ∧ b₂ = 0 := by
    intro b₁ b₂ hne
    by_cases hb1 : b₁ = 0
    · by_cases hb2 : b₂ = 0
      · exact ⟨hb1, hb2⟩
      · exact absurd (hR_q_a0_zero (0, b₁) b₂ hb2) hne
    · exact absurd (hR_a0_zero b₁ (0, b₂) hb1) hne
  have hR_diag1_only : ∀ b₁ b₂ : Fin (N + 1), R (1, b₁) (1, b₂) ≠ 0 → b₁ = b₂ := by
    intro b₁ b₂ hne
    by_contra hbb
    apply hne
    have h1 : ((1 : Fin 2), b₁) ≠ (0, 0) := by simp
    have h2 : ((1 : Fin 2), b₂) ≠ (0, 0) := by simp
    by_cases hb1 : b₁ = Fin.last N
    · subst hb1
      have hb2 : b₂ ≠ Fin.last N := Ne.symm hbb
      simp [R, lossyNoonSqrtMat, eigVec1, h1, h2, hb2, hbb]
    · simp [R, lossyNoonSqrtMat, eigVec1, h1, hb1, hbb]
  -- Cross-parity sums vanish:
  have hS_0011 : ∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (0, b₁) (0, b₂) * R (1, b₂) (1, b₁) =
      ((‖r‖ ^ N / (2 * Real.sqrt (1 + ‖t‖ ^ (2 * N))) : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single (0 : Fin (N + 1))]
    · rw [Finset.sum_eq_single (0 : Fin (N + 1))]
      · rw [hR_00, hR_10, ← Complex.ofReal_mul]
        congr 1
        rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
        calc 1 / (Real.sqrt 2 * Real.sqrt (1 + ‖t‖ ^ (2 * N))) * (‖r‖ ^ N / Real.sqrt 2)
            = ‖r‖ ^ N / ((Real.sqrt 2 * Real.sqrt 2) * Real.sqrt (1 + ‖t‖ ^ (2 * N))) := by ring
          _ = ‖r‖ ^ N / (2 * Real.sqrt (1 + ‖t‖ ^ (2 * N))) := by
              rw [Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      · intro b₂ _ hb2; rw [hR_q_a0_zero (0, 0) b₂ hb2, zero_mul]
      · simp
    · intro b₁ _ hb1; exact Finset.sum_eq_zero fun b₂ _ => by rw [hR_a0_zero b₁ (0, b₂) hb1, zero_mul]
    · simp
  have hS_1100 : ∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (1, b₁) (1, b₂) * R (0, b₂) (0, b₁) =
      ((‖r‖ ^ N / (2 * Real.sqrt (1 + ‖t‖ ^ (2 * N))) : ℝ) : ℂ) := by
    rw [← hS_0011, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => mul_comm _ _
  have hS_0101 : ∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (0, b₁) (1, b₂) * R (0, b₂) (1, b₁) = 0 := by
    refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    by_cases h : R (0, b₁) (1, b₂) = 0
    · simp [h]
    · rcases hR_off_only b₁ b₂ h with ⟨rfl, rfl⟩
      rw [hR_a0_zero (Fin.last N) (1, 0) h0_ne_last.symm, mul_zero]
  have hS_1010 : ∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (1, b₁) (0, b₂) * R (1, b₂) (0, b₁) = 0 := by
    refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    by_cases h : R (1, b₁) (0, b₂) = 0
    · simp [h]
    · rcases hR_off_only' b₁ b₂ h with ⟨rfl, rfl⟩
      rw [hR_q_a0_zero (1, 0) (Fin.last N) h0_ne_last.symm, mul_zero]
  -- Odd-parity sums vanish (e.g. 00-01, 00-10, 11-01, 11-10, etc.)
  have hpair_parity : ∀ (a₁ a₂ : Fin 2) (b₁ b₂ : Fin (N + 1)), R (a₁, b₁) (a₂, b₂) ≠ 0 →
      (a₁ = a₂ → b₁ = b₂) ∧ (a₁ ≠ a₂ → b₁ ≠ b₂) := by
    intro a₁ a₂ b₁ b₂ hRne
    have hf0_2 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hf1_2 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    fin_cases a₁ <;> fin_cases a₂ <;> dsimp only at hRne ⊢ <;> simp only [hf0_2, hf1_2] at hRne ⊢
    · exact ⟨fun _ => by rcases hR_diag0_only b₁ b₂ hRne with ⟨rfl, rfl⟩; rfl, fun h => absurd rfl h⟩
    · exact ⟨fun h => by norm_num at h, fun _ => by rcases hR_off_only b₁ b₂ hRne with ⟨rfl, rfl⟩; exact h0_ne_last⟩
    · exact ⟨fun h => by norm_num at h, fun _ => by rcases hR_off_only' b₁ b₂ hRne with ⟨rfl, rfl⟩; exact h0_ne_last.symm⟩
    · exact ⟨fun _ => hR_diag1_only b₁ b₂ hRne, fun h => absurd rfl h⟩
  have hS_odd : ∀ a₁ a₂ a₃ a₄ : Fin 2,
      (a₁.val + a₂.val + a₃.val + a₄.val) % 2 = 1 →
      ∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (a₁, b₁) (a₂, b₂) * R (a₃, b₂) (a₄, b₁) = 0 := by
    intro a₁ a₂ a₃ a₄ hodd
    refine Finset.sum_eq_zero fun b₁ _ => Finset.sum_eq_zero fun b₂ _ => ?_
    by_contra hne
    have hp1 := hpair_parity a₁ a₂ b₁ b₂ (left_ne_zero_of_mul hne)
    have hp2 := hpair_parity a₃ a₄ b₂ b₁ (right_ne_zero_of_mul hne)
    by_cases h12 : a₁ = a₂
    · have h34 : a₃ ≠ a₄ := by intro heq; subst h12; subst heq; omega
      exact hp2.2 h34 (hp1.1 h12).symm
    · have h34 : a₃ = a₄ := by
        have h12v : a₁.val ≠ a₂.val := fun h => h12 (Fin.ext h)
        have ha1 := a₁.isLt; have ha2 := a₂.isLt; have ha3 := a₃.isLt; have ha4 := a₄.isLt
        exact Fin.ext (by omega)
      exact hp1.2 h12 (hp2.1 h34).symm
  -- W_zz = Tr(R (σ_z ⊗ I) R (σ_z ⊗ I)) = 1 - 4 * |R(0,0)(1,N)|² = (1 - |t|^{2N}) / (1 + |t|^{2N})!
  -- Because R² = ρ has trace 1, Tr(R (σ_z ⊗ I) R (σ_z ⊗ I)) = Tr(ρ) - 4 * ∑ |R_{0,1}|²!
  have hS_0110 : ∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (0, b₁) (1, b₂) * R (1, b₂) (0, b₁) =
      ((‖t‖ ^ (2 * N) / (2 * (1 + ‖t‖ ^ (2 * N))) : ℝ) : ℂ) := by
    rw [Finset.sum_eq_single (0 : Fin (N + 1))]
    · rw [Finset.sum_eq_single (Fin.last N)]
      · have hH := congrFun (congrFun (lossyNoonSqrtMat_isHermitian N t r φ).eq (0, 0)) (1, Fin.last N)
        simp only [Matrix.conjTranspose_apply] at hH
        have hR10 : R (1, Fin.last N) (0, 0) = star (R (0, 0) (1, Fin.last N)) := by
          have hs := congrArg star hH
          simpa [R, Complex.star_def] using hs
        rw [hR10, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        congr 1
        have hne01 : ((1 : Fin 2), Fin.last N) ≠ (0, 0) := by simp
        simp only [R, lossyNoonSqrtMat, Matrix.of_apply, eigVec1, ↓reduceIte, hne01, hne01.symm,
          false_and, add_zero, norm_mul, norm_star, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        have hexp_n : ‖Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))‖ = 1 := by
          rw [Complex.norm_exp]
          have : (Complex.I * (N : ℂ) * (φ : ℂ)).re = 0 := by simp [Complex.I_re, Complex.I_im]
          rw [this, Real.exp_zero]
        rw [hexp_n, mul_one,
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ Real.sqrt ((1 + ‖t‖ ^ (2 * N)) / 2)),
          abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)))]
        have hsq1 : (1 / Real.sqrt (1 + ‖t‖ ^ (2 * N))) ^ 2 = 1 / (1 + ‖t‖ ^ (2 * N)) := by
          rw [div_pow, one_pow, Real.sq_sqrt h1pos.le]
        have hsq2 : Real.sqrt ((1 + ‖t‖ ^ (2 * N)) / 2) ^ 2 = (1 + ‖t‖ ^ (2 * N)) / 2 :=
          Real.sq_sqrt (by positivity)
        have hpow2 : (‖t‖ ^ N) ^ 2 = ‖t‖ ^ (2 * N) := by rw [← pow_mul, mul_comm]
        calc (Real.sqrt ((1 + ‖t‖ ^ (2 * N)) / 2) * (1 / Real.sqrt (1 + ‖t‖ ^ (2 * N))) *
              (1 / Real.sqrt (1 + ‖t‖ ^ (2 * N)) * ‖t‖ ^ N)) ^ 2
            = Real.sqrt ((1 + ‖t‖ ^ (2 * N)) / 2) ^ 2 *
              ((1 / Real.sqrt (1 + ‖t‖ ^ (2 * N))) ^ 2) ^ 2 * (‖t‖ ^ N) ^ 2 := by ring
          _ = ((1 + ‖t‖ ^ (2 * N)) / 2) * (1 / (1 + ‖t‖ ^ (2 * N))) ^ 2 * ‖t‖ ^ (2 * N) := by
              rw [hsq2, hsq1, hpow2]
          _ = ‖t‖ ^ (2 * N) / (2 * (1 + ‖t‖ ^ (2 * N))) := by field_simp [h1pos.ne']
      · intro b₂ _ hb2
        by_contra h0; exact hb2 (hR_off_only 0 b₂ (left_ne_zero_of_mul h0)).2
      · simp
    · intro b₁ _ hb1
      exact Finset.sum_eq_zero fun b₂ _ => by rw [hR_a0_zero b₁ (1, b₂) hb1, zero_mul]
    · simp
  have hS_1001 : ∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (1, b₁) (0, b₂) * R (0, b₂) (1, b₁) =
      ((‖t‖ ^ (2 * N) / (2 * (1 + ‖t‖ ^ (2 * N))) : ℝ) : ℂ) := by
    rw [← hS_0110, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => mul_comm _ _
  have htr_R2 :
      (∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (0, b₁) (0, b₂) * R (0, b₂) (0, b₁)) +
      (∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (0, b₁) (1, b₂) * R (1, b₂) (0, b₁)) +
      (∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (1, b₁) (0, b₂) * R (0, b₂) (1, b₁)) +
      (∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (1, b₁) (1, b₂) * R (1, b₂) (1, b₁)) = 1 := by
    have h1 : (R * R).trace = 1 := by
      have hsq : R * R = ρ.m := lossyNoonSqrtMat_sq N hN t r φ
      rw [hsq]
      change ρ.M.mat.trace = 1
      rw [← HermitianMat.trace_eq_trace, ρ.tr]
      simp
    rw [← h1]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
    simp_rw [Finset.sum_add_distrib]
    ring
  -- Now verify every entry (i, j) of lquMatrixW ρ!
  have hf0 : (⟨0, by decide⟩ : Fin 3) = 0 := rfl
  have hf1 : (⟨1, by decide⟩ : Fin 3) = 1 := rfl
  have hf2 : (⟨2, by decide⟩ : Fin 3) = 2 := rfl
  ext i j
  simp only [lquMatrixW, Matrix.of_apply, hsqrt, htr_form]
  fin_cases i <;> fin_cases j <;> dsimp only <;> simp only [hf0, hf1, hf2]
  · -- (0, 0): σ_x, σ_x
    simp only [Fin.sum_univ_two, pauliMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, mul_zero, one_mul,
      zero_add, add_zero, hS_0101, hS_1010, hS_0011, hS_1100, Matrix.diagonal]
    simp only [Complex.add_re, Complex.ofReal_re, ↓reduceIte]
    ring
  · -- (0, 1): σ_x, σ_y -> i * (S_0101 - S_1010 + S_0011 - S_1100) = 0!
    simp [Fin.sum_univ_two, pauliMat, hS_0101, hS_1010, hS_0011, hS_1100, Matrix.diagonal]
  · -- (0, 2): σ_x, σ_z -> odd parity!
    simp only [Fin.sum_univ_two, pauliMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul,
      neg_mul, zero_add, add_zero, Matrix.diagonal]
    rw [hS_odd 0 1 0 0 (by decide), hS_odd 0 0 1 0 (by decide),
      hS_odd 1 1 0 1 (by decide), hS_odd 1 0 1 1 (by decide)]
    simp
  · -- (1, 0): σ_y, σ_x
    simp [Fin.sum_univ_two, pauliMat, hS_0101, hS_1010, hS_0011, hS_1100, Matrix.diagonal]
  · -- (1, 1): σ_y, σ_y
    simp only [Fin.sum_univ_two, pauliMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, mul_zero, neg_mul, mul_neg, neg_neg, neg_zero,
      zero_add, add_zero, Complex.I_mul_I, hS_0101, hS_1010, hS_0011, hS_1100, Matrix.diagonal,
      ↓reduceIte, Complex.add_re]
    simp only [one_mul, Complex.ofReal_re]
    ring
  · -- (1, 2): σ_y, σ_z -> odd parity!
    simp only [Fin.sum_univ_two, pauliMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul,
      neg_mul, zero_add, add_zero, Matrix.diagonal]
    rw [hS_odd 0 1 0 0 (by decide), hS_odd 0 0 1 0 (by decide),
      hS_odd 1 1 0 1 (by decide), hS_odd 1 0 1 1 (by decide)]
    simp
  · -- (2, 0): σ_z, σ_x -> odd parity!
    simp only [Fin.sum_univ_two, pauliMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul,
      neg_mul, neg_zero, zero_add, add_zero, Matrix.diagonal]
    rw [hS_odd 0 0 0 1 (by decide), hS_odd 0 1 1 1 (by decide),
      hS_odd 1 0 0 0 (by decide), hS_odd 1 1 1 0 (by decide)]
    simp
  · -- (2, 1): σ_z, σ_y -> odd parity!
    simp only [Fin.sum_univ_two, pauliMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, zero_mul, one_mul,
      neg_mul, neg_zero, zero_add, add_zero, Matrix.diagonal]
    rw [hS_odd 0 0 0 1 (by decide), hS_odd 0 1 1 1 (by decide),
      hS_odd 1 0 0 0 (by decide), hS_odd 1 1 1 0 (by decide)]
    simp
  · -- (2, 2): σ_z, σ_z
    simp only [Fin.sum_univ_two, pauliMat, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, zero_mul,
      one_mul, neg_mul, neg_neg, neg_zero, zero_add, add_zero, Matrix.diagonal, ↓reduceIte]
    have hdiff :
        (∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (0, b₁) (0, b₂) * R (0, b₂) (0, b₁)) +
        -(∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (0, b₁) (1, b₂) * R (1, b₂) (0, b₁)) +
        (-(∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (1, b₁) (0, b₂) * R (0, b₂) (1, b₁)) +
         ∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (1, b₁) (1, b₂) * R (1, b₂) (1, b₁)) =
        1 - 2 * (∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (0, b₁) (1, b₂) * R (1, b₂) (0, b₁)) -
            2 * (∑ b₁ : Fin (N + 1), ∑ b₂ : Fin (N + 1), R (1, b₁) (0, b₂) * R (0, b₂) (1, b₁)) := by
      linear_combination htr_R2
    rw [hdiff, hS_0110, hS_1001]
    simp only [Complex.sub_re, Complex.one_re, Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    field_simp [h1pos.ne']
    ring

/-- **Repaired relation (`N ≥ 2` regime)**:
For EVERY `N ≥ 2` and EVERY `|t|² + |r|² = 1`, `W_{xx} = W_{yy} ≤ W_{zz}`, so
- `λ_max(W_{AB}) = (1 - |t|^{2N}) / (1 + |t|^{2N})`,
- `LQU(ρ_{AB}, (1, -1)) = 2 D_G(ρ_{AB}) = 2 |t|^{2N} / (1 + |t|^{2N})`,
- `F_Q^{loss} = LQU(ρ_{AB}, (1, -1)) · F_Q^{lossless} = 2 D_G(ρ_{AB}) · F_Q^{lossless}`. -/
theorem lossyNoon_ge_two_lqu_gqd_qfi (N : ℕ) (hN2 : 2 ≤ N) (t r : ℂ)
    (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (φ : ℝ) :
    let ρ := lossyNoonState N (by omega) t r htr φ
    let FQ_loss := (N : ℝ) ^ 2 * (2 * ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N)))
    let FQ_lossless := (N : ℝ) ^ 2
    ‖r‖ ^ N / Real.sqrt (1 + ‖t‖ ^ (2 * N)) ≤ (1 - ‖t‖ ^ (2 * N)) / (1 + ‖t‖ ^ (2 * N)) ∧
    localQuantumUncertainty ρ ![1, -1] = 2 * ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N)) ∧
    geometricDiscord ρ = ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N)) ∧
    FQ_loss = localQuantumUncertainty ρ ![1, -1] * FQ_lossless ∧
    FQ_loss = 2 * geometricDiscord ρ * FQ_lossless := by
  set u : ℝ := ‖t‖ ^ 2
  have hu0 : 0 ≤ u := sq_nonneg _
  have hu1 : u ≤ 1 := by nlinarith [sq_nonneg ‖r‖]
  have hr2 : ‖r‖ ^ 2 = 1 - u := by linarith
  have h1pos : 0 < 1 + u ^ N := by positivity
  have huN_le1 : u ^ N ≤ 1 := pow_le_one₀ hu0 hu1
  have hpow_t : ‖t‖ ^ (2 * N) = u ^ N := by simp [u, pow_mul]
  have hpow_r : (‖r‖ ^ N) ^ 2 = (1 - u) ^ N := by
    rw [← pow_mul, mul_comm, pow_mul, hr2]
  -- Core algebraic inequality for N ≥ 2: (1 - u)^N (1 + u^N) ≤ (1 - u^N)^2
  have hineq_sq : (1 - u) ^ N * (1 + u ^ N) ≤ (1 - u ^ N) ^ 2 := by
    have hgeom : 1 - u ^ N = (1 - u) * ∑ k ∈ Finset.range N, u ^ k := by
      have h := geom_sum_mul u N
      linarith
    have hsum_ge : 1 + u ≤ ∑ k ∈ Finset.range N, u ^ k := by
      have hsub : {0, 1} ⊆ Finset.range N := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rw [Finset.mem_range]; rcases hk with rfl | rfl <;> omega
      calc 1 + u = u ^ 0 + u ^ 1 := by simp
        _ = ∑ k ∈ ({0, 1} : Finset ℕ), u ^ k := by rw [Finset.sum_pair (by decide)]
        _ ≤ ∑ k ∈ Finset.range N, u ^ k := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
    have h1u_pow : (1 - u) ^ N ≤ (1 - u) ^ 2 := by
      have h1u0 : 0 ≤ 1 - u := by linarith
      have h1u1 : 1 - u ≤ 1 := by linarith
      have : (1 - u) ^ N = (1 - u) ^ 2 * (1 - u) ^ (N - 2) := by
        rw [← pow_add]; congr 1; omega
      rw [this]
      nlinarith [pow_le_one₀ h1u0 h1u1 (n := N - 2)]
    have huN_le_u2 : u ^ N ≤ u ^ 2 := by
      have : u ^ N = u ^ 2 * u ^ (N - 2) := by rw [← pow_add]; congr 1; omega
      rw [this]
      nlinarith [pow_le_one₀ hu0 hu1 (n := N - 2)]
    have hsq_ge : 1 + u ^ N ≤ (∑ k ∈ Finset.range N, u ^ k) ^ 2 := by
      have h1 : (1 + u) ^ 2 ≤ (∑ k ∈ Finset.range N, u ^ k) ^ 2 := by nlinarith
      nlinarith
    rw [hgeom, mul_pow]
    calc (1 - u) ^ N * (1 + u ^ N)
        ≤ (1 - u) ^ 2 * (1 + u ^ N) := by gcongr
      _ ≤ (1 - u) ^ 2 * (∑ k ∈ Finset.range N, u ^ k) ^ 2 := by gcongr
  have hle : ‖r‖ ^ N / Real.sqrt (1 + ‖t‖ ^ (2 * N)) ≤ (1 - ‖t‖ ^ (2 * N)) / (1 + ‖t‖ ^ (2 * N)) := by
    rw [hpow_t]
    have hlhs0 : 0 ≤ ‖r‖ ^ N / Real.sqrt (1 + u ^ N) := by positivity
    have hrhs0 : 0 ≤ (1 - u ^ N) / (1 + u ^ N) := div_nonneg (by linarith) h1pos.le
    rw [← Real.sqrt_sq hlhs0, ← Real.sqrt_sq hrhs0]
    apply Real.sqrt_le_sqrt
    rw [div_pow, div_pow, Real.sq_sqrt h1pos.le, hpow_r]
    rw [div_le_div_iff₀ h1pos (sq_pos_of_pos h1pos)]
    have : (1 - u) ^ N * (1 + u ^ N) ^ 2 = ((1 - u) ^ N * (1 + u ^ N)) * (1 + u ^ N) := by ring
    rw [this]
    exact mul_le_mul_of_nonneg_right hineq_sq h1pos.le
  have hW := lossyNoon_lquMatrixW_eq N (by omega) t r htr φ
  obtain ⟨hlqu, hgd⟩ := twoByD_lqu_of_diag_W (lossyNoonState N (by omega) t r htr φ) _ _ _ hW
  have hmax : max (‖r‖ ^ N / Real.sqrt (1 + ‖t‖ ^ (2 * N)))
      (max (‖r‖ ^ N / Real.sqrt (1 + ‖t‖ ^ (2 * N))) ((1 - ‖t‖ ^ (2 * N)) / (1 + ‖t‖ ^ (2 * N)))) =
      (1 - ‖t‖ ^ (2 * N)) / (1 + ‖t‖ ^ (2 * N)) := by
    rw [max_eq_right hle, max_eq_right hle]
  rw [hmax] at hlqu hgd
  have h1tpos : 0 < 1 + ‖t‖ ^ (2 * N) := by positivity
  have hlqu' : localQuantumUncertainty (lossyNoonState N (by omega) t r htr φ) ![1, -1] =
      2 * ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N)) := by
    rw [hlqu]; field_simp [h1tpos.ne']; ring
  have hgd' : geometricDiscord (lossyNoonState N (by omega) t r htr φ) =
      ‖t‖ ^ (2 * N) / (1 + ‖t‖ ^ (2 * N)) := by
    rw [hgd]; field_simp [h1tpos.ne']; ring
  refine ⟨hle, hlqu', hgd', ?_, ?_⟩
  · rw [hlqu']; ring
  · rw [hgd']; ring

/-- **Supplemental result `s001`: corrected `N = 1` regime**:
For `N = 1` (single-photon dual-rail N00N state) and EVERY `|t|² + |r|² = 1`,
`W_{xx} = W_{yy} = √((1 - |t|²) / (1 + |t|²)) ≥ (1 - |t|²) / (1 + |t|²) = W_{zz}`, so
`LQU(ρ_{AB}, (1, -1)) = 2 D_G(ρ_{AB}) = 1 - √((1 - |t|²) / (1 + |t|²))`. -/
theorem lossyNoon_one_lqu_gqd (t r : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (φ : ℝ) :
    let ρ := lossyNoonState 1 le_rfl t r htr φ
    (1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2) ≤ Real.sqrt ((1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2)) ∧
    localQuantumUncertainty ρ ![1, -1] = 1 - Real.sqrt ((1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2)) ∧
    geometricDiscord ρ = (1 - Real.sqrt ((1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2))) / 2 := by
  have h1pos : 0 < 1 + ‖t‖ ^ 2 := by positivity
  have hr2 : ‖r‖ ^ 2 = 1 - ‖t‖ ^ 2 := by linarith
  have hq0 : 0 ≤ (1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2) := div_nonneg (by nlinarith [sq_nonneg ‖r‖]) h1pos.le
  have hq1 : (1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2) ≤ 1 := by
    rw [div_le_one h1pos]; linarith [sq_nonneg ‖t‖]
  have hle : (1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2) ≤ Real.sqrt ((1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2)) := by
    conv_lhs => rw [← Real.sqrt_sq hq0]
    apply Real.sqrt_le_sqrt
    nlinarith
  have hrew : ‖r‖ / Real.sqrt (1 + ‖t‖ ^ 2) = Real.sqrt ((1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2)) := by
    rw [Real.sqrt_div (by linarith [sq_nonneg ‖r‖]), ← hr2, Real.sqrt_sq (norm_nonneg r)]
  have hW := lossyNoon_lquMatrixW_eq 1 le_rfl t r htr φ
  simp only [pow_one, mul_one] at hW
  obtain ⟨hlqu, hgd⟩ := twoByD_lqu_of_diag_W (lossyNoonState 1 le_rfl t r htr φ) _ _ _ hW
  rw [hrew, max_eq_left hle, max_self] at hlqu hgd
  exact ⟨hle, hlqu, hgd⟩

/-- **Confirmed Erratum `e002` (Sec. IV.B, Eqs. (21)–(23))**:
Sec. I–III define geometric quantum discord as `D_G = min Q` (giving `D_G = 1/2` for any maximally
entangled `2 × D` pure state, Fig. 1(a)), whereas Sec. IV.B sets `D_G := 1 - λ_max(W_{AB}) = 2 D_G`
(dropping the factor of `2` from Eq. (9) at `λ = (1, -1)`). On the lossless N00N state (`|t| = 1`,
any `N ≥ 1`), true `D_G = min Q = 1/2 ≠ 1 = Eq. (22)`, and `F_Q^{loss} = 2 D_G F_Q^{lossless} ≠ D_G F_Q^{lossless}`. -/
theorem erratum_eq22_eq23_normalization_factor_two (N : ℕ) (hN : 1 ≤ N) (φ : ℝ) :
    let htr : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by norm_num
    let ρ := lossyNoonState N hN 1 0 htr φ
    let printedEq22 : ℝ := 2 * ‖(1 : ℂ)‖ ^ (2 * N) / (1 + ‖(1 : ℂ)‖ ^ (2 * N))
    let FQ_loss := (N : ℝ) ^ 2 * (2 * ‖(1 : ℂ)‖ ^ (2 * N) / (1 + ‖(1 : ℂ)‖ ^ (2 * N)))
    let FQ_lossless := (N : ℝ) ^ 2
    geometricDiscord ρ = 1 / 2 ∧
    localQuantumUncertainty ρ ![1, -1] = 1 ∧
    printedEq22 = 1 ∧
    geometricDiscord ρ ≠ printedEq22 ∧
    FQ_loss ≠ geometricDiscord ρ * FQ_lossless := by
  have htr : ‖(1 : ℂ)‖ ^ 2 + ‖(0 : ℂ)‖ ^ 2 = 1 := by norm_num
  have hW := lossyNoon_lquMatrixW_eq N hN 1 0 htr φ
  obtain ⟨hlqu, hgd⟩ := twoByD_lqu_of_diag_W (lossyNoonState N hN 1 0 htr φ) _ _ _ hW
  have h0N : (0 : ℝ) ^ N = 0 := zero_pow (by omega)
  simp only [norm_one, norm_zero, one_pow, h0N, zero_div, sub_self, max_self, sub_zero] at hlqu hgd
  have hNpos : (0 : ℝ) < (N : ℝ) ^ 2 := by positivity
  refine ⟨hgd, hlqu, by norm_num, ?_, ?_⟩
  · rw [hgd]; norm_num
  · rw [hgd]; norm_num; linarith

/-- **Confirmed Erratum `e003` (Sec. IV.B, `λ_max = (1 - |t|^{2N})/(1 + |t|^{2N})`, Eqs. (22)–(23))**:
The paper states `N` is any nonzero photon number (`N ≥ 1`) and asserts without restricting `N ≥ 2`
that `λ_max(W_{AB}) = (1 - |t|^{2N}) / (1 + |t|^{2N})`, `D_G = 2|t|^{2N} / (1 + |t|^{2N})`, and
`F_Q^{loss} = D_G · F_Q^{lossless}`. For `N = 1` and `t = √(3/5), r = √(2/5)` (and in fact for
EVERY `0 < |t| < 1`), the true largest eigenvalue of `W_{AB}` is `W_{xx} = W_{yy} = 1/2 > 1/4 = W_{zz}`,
so true `LQU_GTA = 1/2 ≠ 3/4 = printed Eq. (22)`, true `D_G = 1/4`, and
`F_Q^{loss} = 3/4 ≠ 1/2 = LQU_GTA · F_Q^{lossless}` — refuting Eqs. (22)–(23) even under the LQU normalization! -/
theorem erratum_eq22_eq23_N1_counterexample (φ : ℝ) :
    let t : ℂ := ((Real.sqrt (3 / 5 : ℝ) : ℝ) : ℂ)
    let r : ℂ := ((Real.sqrt (2 / 5 : ℝ) : ℝ) : ℂ)
    let htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1 := by
      have ht : ‖t‖ ^ 2 = 3 / 5 := by
        rw [show t = ((Real.sqrt (3 / 5 : ℝ) : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, Real.sq_sqrt (by norm_num)]
      have hr : ‖r‖ ^ 2 = 2 / 5 := by
        rw [show r = ((Real.sqrt (2 / 5 : ℝ) : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
          sq_abs, Real.sq_sqrt (by norm_num)]
      linarith
    let ρ := lossyNoonState 1 le_rfl t r htr φ
    let printedLam : ℝ := (1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2)
    let printedEq22 : ℝ := 2 * ‖t‖ ^ 2 / (1 + ‖t‖ ^ 2)
    let FQ_loss : ℝ := (1 : ℝ) ^ 2 * (2 * ‖t‖ ^ 2 / (1 + ‖t‖ ^ 2))
    let FQ_lossless : ℝ := (1 : ℝ) ^ 2
    lquMatrixW ρ = Matrix.diagonal ![1 / 2, 1 / 2, 1 / 4] ∧
    printedLam = 1 / 4 ∧
    (1 / 2 : ℝ) > printedLam ∧
    localQuantumUncertainty ρ ![1, -1] = 1 / 2 ∧
    geometricDiscord ρ = 1 / 4 ∧
    printedEq22 = 3 / 4 ∧
    FQ_loss = 3 / 4 ∧
    localQuantumUncertainty ρ ![1, -1] ≠ printedEq22 ∧
    FQ_loss ≠ localQuantumUncertainty ρ ![1, -1] * FQ_lossless := by
  let t : ℂ := ((Real.sqrt (3 / 5 : ℝ) : ℝ) : ℂ)
  let r : ℂ := ((Real.sqrt (2 / 5 : ℝ) : ℝ) : ℂ)
  have ht2 : ‖t‖ ^ 2 = 3 / 5 := by
    rw [show t = ((Real.sqrt (3 / 5 : ℝ) : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (by norm_num)]
  have hr2 : ‖r‖ ^ 2 = 2 / 5 := by
    rw [show r = ((Real.sqrt (2 / 5 : ℝ) : ℝ) : ℂ) from rfl, Complex.norm_real, Real.norm_eq_abs,
      sq_abs, Real.sq_sqrt (by norm_num)]
  have htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1 := by rw [ht2, hr2]; norm_num
  have hrat : (1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2) = 1 / 4 := by rw [ht2]; norm_num
  have hsqrt : Real.sqrt ((1 - ‖t‖ ^ 2) / (1 + ‖t‖ ^ 2)) = 1 / 2 := by
    rw [hrat]
    have : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hW := lossyNoon_lquMatrixW_eq 1 le_rfl t r htr φ
  have hW_entry : ‖r‖ ^ 1 / Real.sqrt (1 + ‖t‖ ^ (2 * 1)) = 1 / 2 := by
    have hr1 : ‖r‖ = Real.sqrt (2 / 5) := by
      simp [r, abs_of_nonneg (Real.sqrt_nonneg _)]
    rw [pow_one, mul_one, hr1, ht2]
    rw [← Real.sqrt_div (by norm_num : (0 : ℝ) ≤ 2 / 5)]
    have : (2 / 5 : ℝ) / (1 + 3 / 5) = (1 / 2) ^ 2 := by norm_num
    rw [this, Real.sqrt_sq (by norm_num)]
  have hW_z : (1 - ‖t‖ ^ (2 * 1)) / (1 + ‖t‖ ^ (2 * 1)) = 1 / 4 := by
    rw [mul_one, hrat]
  rw [hW_entry, hW_z] at hW
  obtain ⟨_, hlqu, hgd⟩ := lossyNoon_one_lqu_gqd t r htr φ
  rw [hsqrt] at hlqu hgd
  refine ⟨hW, hrat, by rw [hrat]; norm_num, by linarith, by linarith, ?_, ?_, ?_, ?_⟩
  · rw [ht2]; norm_num
  · rw [ht2]; norm_num
  · rw [ht2]; linarith
  · rw [ht2]; linarith

/-! ### Exact Negativity of the Lossy N00N State on Qatlib's Canonical `negativity` (Sec. IV.B, Fig. 4(b)) -/

/-- Exact negativity of the lossy N00N state Eq. (16) directly on Qatlib's canonical
`Qatlib.Concepts.Entanglement.Separability.negativity`:
`N(ρ_{AB}) = (√(|r|^{4N} + 4 |t|^{2N}) - |r|^{2N}) / 4`.
Hence `N(ρ_{AB}) > 0` iff `|t| > 0` (entangled for all `0 < |t| ≤ 1`, separable product state at `|t| = 0`). -/
theorem lossyNoon_negativity_eq (N : ℕ) (hN : 1 ≤ N) (t r : ℂ) (htr : ‖t‖ ^ 2 + ‖r‖ ^ 2 = 1) (φ : ℝ) :
    let ρ := lossyNoonState N hN t r htr φ
    negativity ρ.m ρ.Hermitian =
      (Real.sqrt (‖r‖ ^ (4 * N) + 4 * ‖t‖ ^ (2 * N)) - ‖r‖ ^ (2 * N)) / 4 ∧
    (0 < negativity ρ.m ρ.Hermitian ↔ 0 < ‖t‖) := by
  set ρ := lossyNoonState N hN t r htr φ
  let hPT := partialTranspose_hermitian ρ.Hermitian
  -- Qatlib's `PartialTranspose` transposes subsystem B: `PT (a₁, b₁) (a₂, b₂) = ρ (a₁, b₂) (a₂, b₁)`.
  -- The off-diagonal entries of `ρ.m` between `(0, 0)` and `(1, last N)` move to the 2×2 block
  -- `{(0, last N), (1, 0)}`, whose diagonal entries are `0` and `(1/2) |r|^{2N}`; every other entry
  -- of the partial transpose stays on the diagonal and is nonnegative.
  set a : ℝ := (1 / 2 : ℝ) * ‖r‖ ^ (2 * N)
  set z : ℂ := (1 / 2 : ℂ) * t ^ N * Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))
  have ha0 : 0 ≤ a := by positivity
  have hz2 : ‖z‖ ^ 2 = (1 / 4 : ℝ) * ‖t‖ ^ (2 * N) := by
    have hexp_n : ‖Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))‖ = 1 := by
      rw [Complex.norm_exp]
      have : (Complex.I * (N : ℂ) * (φ : ℂ)).re = 0 := by simp [Complex.I_re, Complex.I_im]
      rw [this, Real.exp_zero]
    simp only [z, norm_mul, norm_pow, hexp_n, mul_one]
    have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
    rw [h12, mul_pow, ← pow_mul, mul_comm N 2]; ring
  set s : ℝ := Real.sqrt (a ^ 2 + 4 * ‖z‖ ^ 2)
  have hs_arg : a ^ 2 + 4 * ‖z‖ ^ 2 = (1 / 4 : ℝ) * (‖r‖ ^ (4 * N) + 4 * ‖t‖ ^ (2 * N)) := by
    rw [hz2]; simp only [a]
    have hr4 : (‖r‖ ^ (2 * N)) ^ 2 = ‖r‖ ^ (4 * N) := by rw [← pow_mul]; congr 1; omega
    calc ((1 / 2 : ℝ) * ‖r‖ ^ (2 * N)) ^ 2 + 4 * ((1 / 4 : ℝ) * ‖t‖ ^ (2 * N))
        = (1 / 4 : ℝ) * ((‖r‖ ^ (2 * N)) ^ 2 + 4 * ‖t‖ ^ (2 * N)) := by ring
      _ = (1 / 4 : ℝ) * (‖r‖ ^ (4 * N) + 4 * ‖t‖ ^ (2 * N)) := by rw [hr4]
  have hs_pos : 0 < s := by
    apply Real.sqrt_pos.mpr
    rw [hs_arg]
    have hpos : 0 < ‖r‖ ^ (4 * N) + 4 * ‖t‖ ^ (2 * N) := by
      by_cases ht0 : ‖t‖ = 0
      · have hr1 : ‖r‖ = 1 := by nlinarith [norm_nonneg r]
        rw [ht0, hr1, one_pow, zero_pow (by omega)]; norm_num
      · have : 0 < ‖t‖ ^ (2 * N) := pow_pos (lt_of_le_of_ne (norm_nonneg t) (Ne.symm ht0)) _
        linarith [pow_nonneg (norm_nonneg r) (4 * N)]
    linarith
  have hs_sq : s ^ 2 = a ^ 2 + 4 * ‖z‖ ^ 2 := Real.sq_sqrt (by positivity)
  have h0_ne_last : (0 : Fin (N + 1)) ≠ Fin.last N := by
    intro h; have := congrArg Fin.val h; simp at this; omega
  have h0_lt : (0 : Fin (N + 1)).val < N := by simp; omega
  have hp_ne : ((0 : Fin 2), Fin.last N) ≠ (1, 0) := by simp
  have hstar_z : star z = (1 / 2 : ℂ) * star (t ^ N) * Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) := by
    simp only [z, star_mul]
    have hexp_s : star (Complex.exp (Complex.I * (N : ℂ) * (φ : ℂ))) =
        Complex.exp (-(Complex.I * (N : ℂ) * (φ : ℂ))) := by
      rw [Complex.star_def, ← Complex.exp_conj]; congr 1; simp [Complex.conj_I]
    have h12 : star (1 / 2 : ℂ) = 1 / 2 := by simp
    rw [hexp_s, h12]; ring
  have hz_mul_star : z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  -- Explicit entrywise formula for PartialTranspose ρ.m
  have hPT_apply : ∀ p q : Fin 2 × Fin (N + 1),
      PartialTranspose ρ.m p q =
      if p = (0, Fin.last N) ∧ q = (1, 0) then star z
      else if p = (1, 0) ∧ q = (0, Fin.last N) then z
      else if p = (1, 0) ∧ q = (1, 0) then ((a : ℝ) : ℂ)
      else if p = q ∧ p = (0, 0) then (1 / 2 : ℂ)
      else if p = q ∧ p = (1, Fin.last N) then (1 / 2 : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ)
      else if p = q ∧ p.1 = 1 ∧ 0 < p.2.val ∧ p.2.val < N then
        ((noonBinomWeight N t r p.2.val : ℝ) : ℂ)
      else 0 := by
    have hf0_2 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hf1_2 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    intro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change PartialTranspose (lossyNoonMat N t r φ) (a₁, b₁) (a₂, b₂) = _
    simp only [PartialTranspose, lossyNoonMat, Matrix.of_apply]
    fin_cases a₁ <;> fin_cases a₂ <;> dsimp only <;> simp only [hf0_2, hf1_2]
    · -- (0, b₁), (0, b₂)
      by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0
      · subst hb1; subst hb2; simp [h0_ne_last]
      · simp [hb1, hb2, Ne.symm hb2]
      · simp [hb1, hb2]
      · simp [hb1, hb2]
    · -- (0, b₁), (1, b₂) -> ρ.m (0, b₂) (1, b₁)
      by_cases hb1 : b₁ = Fin.last N <;> by_cases hb2 : b₂ = 0
      · subst hb1; subst hb2; simp [hstar_z]
      · simp [hb1, hb2]
      · simp [hb1, hb2]
      · simp [hb1, hb2]
    · -- (1, b₁), (0, b₂) -> ρ.m (1, b₂) (0, b₁)
      by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = Fin.last N
      · subst hb1; subst hb2; simp [z]
      · simp [hb1, hb2]
      · simp [hb1, hb2]
      · simp [hb1, hb2]
    · -- (1, b₁), (1, b₂) -> ρ.m (1, b₂) (1, b₁)
      have hN0 : N ≠ 0 := by omega
      by_cases hbb : b₁ = b₂
      · subst hbb
        by_cases hb0 : b₁ = 0
        · subst hb0
          simp [a, noonBinomWeight, h0_ne_last, hN0]
        · by_cases hbN : b₁ = Fin.last N
          · subst hbN; simp [h0_ne_last.symm]
          · have hpos : 0 < b₁.val := Nat.pos_of_ne_zero (fun h => hb0 (Fin.ext h))
            have hlt : b₁.val < N := by have := b₁.isLt; have : b₁.val ≠ N := fun h => hbN (Fin.ext h); omega
            simp [hb0, hbN, hpos, hlt]
      · by_cases hb1N : b₁ = Fin.last N
        · subst hb1N; simp [hbb, Ne.symm hbb, hN0]
        · by_cases hb10 : b₁ = 0
          · subst hb10; simp [hbb, Ne.symm hbb, hN0]
          · simp [hbb, Ne.symm hbb, hb1N, hb10]
  -- Explicit PSD matrix |PT| matching √(PT²)!
  let absMat : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ :=
    Matrix.of fun p q =>
      if p = (0, Fin.last N) ∧ q = (0, Fin.last N) then (((2 * ‖z‖ ^ 2 / s : ℝ) : ℂ))
      else if p = (0, Fin.last N) ∧ q = (1, 0) then (((a / s : ℝ) : ℂ)) * star z
      else if p = (1, 0) ∧ q = (0, Fin.last N) then (((a / s : ℝ) : ℂ)) * z
      else if p = (1, 0) ∧ q = (1, 0) then ((((a ^ 2 + 2 * ‖z‖ ^ 2) / s : ℝ) : ℂ))
      else if p = q ∧ p = (0, 0) then (1 / 2 : ℂ)
      else if p = q ∧ p = (1, Fin.last N) then (1 / 2 : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ)
      else if p = q ∧ p.1 = 1 ∧ 0 < p.2.val ∧ p.2.val < N then
        ((noonBinomWeight N t r p.2.val : ℝ) : ℂ)
      else 0
  have habs_herm : absMat.IsHermitian := by
    ext p q
    simp only [Matrix.conjTranspose_apply, absMat, Matrix.of_apply]
    by_cases hp1 : p = (0, Fin.last N) <;> by_cases hq1 : q = (0, Fin.last N)
    · subst hp1; subst hq1; simp
    · subst hp1
      by_cases hq2 : q = (1, 0)
      · subst hq2; simp [hp_ne, hp_ne.symm, mul_comm]
      · simp [hq1, hq2, hp_ne, Ne.symm hq1]
    · subst hq1
      by_cases hp2 : p = (1, 0)
      · subst hp2; simp [hp_ne, hp_ne.symm, mul_comm]
      · simp [hp1, hp2, hp_ne, Ne.symm hp1]
    · by_cases hp2 : p = (1, 0) <;> by_cases hq2 : q = (1, 0)
      · subst hp2; subst hq2; simp [hp_ne.symm]
      · simp [hq1, hp2, hq2, Ne.symm hq2]
      · simp [hp1, hp2, hq2, Ne.symm hp2]
      · by_cases hpq : p = q
        · subst hpq
          simp only [hp1, hp2, and_self, ↓reduceIte, true_and]
          split_ifs <;> simp
        · simp [hp1, hq1, hp2, hq2, hpq, Ne.symm hpq]
  have habs_psd : absMat.PosSemidef := by
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨habs_herm, fun v => ?_⟩
    -- On the 2×2 block `{(0, last N), (1, 0)}` the quadratic form, divided by `s` and written with
    -- `u' = z • u0`, is `2‖u'‖² + a (u'* w0 + w0* u') + (a² + 2‖z‖²)‖w0‖²`
    --   `= 2‖u' + (a / 2) • w0‖² + (a² / 2 + 2‖z‖²)‖w0‖² ≥ 0`;
    -- every remaining entry contributes a nonnegative diagonal term.
    set u0 : ℂ := v (0, Fin.last N)
    set w0 : ℂ := v (1, 0)
    have hq : star v ⬝ᵥ absMat *ᵥ v =
        (((2 * ‖z * u0 + ((a / 2 : ℝ) : ℂ) * w0‖ ^ 2 + (a ^ 2 / 2 + 2 * ‖z‖ ^ 2) * ‖w0‖ ^ 2) / s +
          (1 / 2 : ℝ) * ‖v (0, 0)‖ ^ 2 +
          (1 / 2 : ℝ) * ‖t‖ ^ (2 * N) * ‖v (1, Fin.last N)‖ ^ 2 +
          ∑ p : Fin 2 × Fin (N + 1),
            if p.1 = 1 ∧ 0 < p.2.val ∧ p.2.val < N then
              noonBinomWeight N t r p.2.val * ‖v p‖ ^ 2 else 0 : ℝ) : ℂ) := by
      -- Split sum over p into the 2×2 block {(0, last N), (1, 0)} and the remaining diagonal entries
      have hterm : ∀ p : Fin 2 × Fin (N + 1),
          star (v p) * (absMat *ᵥ v) p =
          if p = (0, Fin.last N) then
            star u0 * ((((2 * ‖z‖ ^ 2 / s : ℝ) : ℂ)) * u0 + (((a / s : ℝ) : ℂ)) * star z * w0)
          else if p = (1, 0) then
            star w0 * ((((a / s : ℝ) : ℂ)) * z * u0 + ((((a ^ 2 + 2 * ‖z‖ ^ 2) / s : ℝ) : ℂ)) * w0)
          else if p = (0, 0) then ((1 / 2 * ‖v (0, 0)‖ ^ 2 : ℝ) : ℂ)
          else if p = (1, Fin.last N) then ((1 / 2 * ‖t‖ ^ (2 * N) * ‖v (1, Fin.last N)‖ ^ 2 : ℝ) : ℂ)
          else if p.1 = 1 ∧ 0 < p.2.val ∧ p.2.val < N then
            ((noonBinomWeight N t r p.2.val * ‖v p‖ ^ 2 : ℝ) : ℂ)
          else 0 := by
        intro p
        simp only [Matrix.mulVec, dotProduct]
        by_cases hp1 : p = (0, Fin.last N)
        · subst hp1
          simp only [↓reduceIte]
          congr 1
          rw [← Finset.sum_subset (s₁ := {(0, Fin.last N), (1, 0)}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hp_ne]
            simp [absMat, hp_ne.symm, u0, w0]
          · intro q _ hq
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
            simp [absMat, hq.1, hq.2, Ne.symm hq.1]
        · by_cases hp2 : p = (1, 0)
          · subst hp2
            simp only [hp1, ↓reduceIte]
            congr 1
            rw [← Finset.sum_subset (s₁ := {(0, Fin.last N), (1, 0)}) (Finset.subset_univ _)]
            · rw [Finset.sum_pair hp_ne]
              simp [absMat, hp_ne, hp_ne.symm, u0, w0]
            · intro q _ hq
              simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
              simp [absMat, hq.1, hq.2, Ne.symm hq.2]
          · simp only [hp1, hp2, ↓reduceIte]
            have hrow : ∑ q : Fin 2 × Fin (N + 1), absMat p q * v q = absMat p p * v p := by
              rw [Finset.sum_eq_single p]
              · intro q _ hqp; simp [absMat, hp1, hp2, hqp.symm]
              · simp
            rw [hrow]
            have hv2 : star (v p) * v p = ((‖v p‖ ^ 2 : ℝ) : ℂ) := by
              rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
            by_cases hp0 : p = (0, 0)
            · subst hp0
              simp only [absMat, Matrix.of_apply, hp1, hp2, ↓reduceIte, and_self]
              calc star (v (0, 0)) * ((1 / 2 : ℂ) * v (0, 0))
                  = (1 / 2 : ℂ) * (star (v (0, 0)) * v (0, 0)) := by ring
                _ = _ := by rw [hv2]; push_cast; ring
            · by_cases hpN : p = (1, Fin.last N)
              · subst hpN
                simp only [absMat, Matrix.of_apply, hp1, hp2, hp0, ↓reduceIte, and_self]
                calc star (v (1, Fin.last N)) * ((1 / 2 : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ) * v (1, Fin.last N))
                    = (1 / 2 : ℂ) * ((‖t‖ ^ (2 * N) : ℝ) : ℂ) * (star (v (1, Fin.last N)) * v (1, Fin.last N)) := by ring
                  _ = _ := by rw [hv2]; push_cast; ring
              · simp only [absMat, Matrix.of_apply, hp1, hp2, hp0, hpN, ↓reduceIte, false_and, true_and]
                split_ifs with hmid
                · calc star (v p) * (((noonBinomWeight N t r p.2.val : ℝ) : ℂ) * v p)
                      = ((noonBinomWeight N t r p.2.val : ℝ) : ℂ) * (star (v p) * v p) := by ring
                    _ = _ := by rw [hv2]; push_cast; rfl
                · simp
      change ∑ p : Fin 2 × Fin (N + 1), star (v p) * (absMat *ᵥ v) p = _
      simp_rw [hterm]
      -- Extract the 4 special indices from the sum
      have hdisj : ∀ p : Fin 2 × Fin (N + 1),
          (if p = (0, Fin.last N) then
            star u0 * ((((2 * ‖z‖ ^ 2 / s : ℝ) : ℂ)) * u0 + (((a / s : ℝ) : ℂ)) * star z * w0)
          else if p = (1, 0) then
            star w0 * ((((a / s : ℝ) : ℂ)) * z * u0 + ((((a ^ 2 + 2 * ‖z‖ ^ 2) / s : ℝ) : ℂ)) * w0)
          else if p = (0, 0) then ((1 / 2 * ‖v (0, 0)‖ ^ 2 : ℝ) : ℂ)
          else if p = (1, Fin.last N) then ((1 / 2 * ‖t‖ ^ (2 * N) * ‖v (1, Fin.last N)‖ ^ 2 : ℝ) : ℂ)
          else if p.1 = 1 ∧ 0 < p.2.val ∧ p.2.val < N then
            ((noonBinomWeight N t r p.2.val * ‖v p‖ ^ 2 : ℝ) : ℂ)
          else 0) =
          (if p = (0, Fin.last N) then
            star u0 * ((((2 * ‖z‖ ^ 2 / s : ℝ) : ℂ)) * u0 + (((a / s : ℝ) : ℂ)) * star z * w0) else 0) +
          (if p = (1, 0) then
            star w0 * ((((a / s : ℝ) : ℂ)) * z * u0 + ((((a ^ 2 + 2 * ‖z‖ ^ 2) / s : ℝ) : ℂ)) * w0) else 0) +
          (if p = (0, 0) then ((1 / 2 * ‖v (0, 0)‖ ^ 2 : ℝ) : ℂ) else 0) +
          (if p = (1, Fin.last N) then ((1 / 2 * ‖t‖ ^ (2 * N) * ‖v (1, Fin.last N)‖ ^ 2 : ℝ) : ℂ) else 0) +
          (if p.1 = 1 ∧ 0 < p.2.val ∧ p.2.val < N then
            ((noonBinomWeight N t r p.2.val * ‖v p‖ ^ 2 : ℝ) : ℂ) else 0) := by
        intro p
        by_cases h1 : p = (0, Fin.last N)
        · subst h1; simp [hp_ne, h0_ne_last.symm]
        · by_cases h2 : p = (1, 0)
          · subst h2; simp [hp_ne.symm, h0_ne_last]
          · by_cases h3 : p = (0, 0)
            · subst h3; simp [h1, h2]
            · by_cases h4 : p = (1, Fin.last N)
              · subst h4; simp [h1, h2, h3]
              · simp [h1, h2, h3, h4]
      rw [Finset.sum_congr rfl fun p _ => hdisj p]
      simp only [Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      have hsum_mid :
          ∑ p : Fin 2 × Fin (N + 1),
            (if p.1 = 1 ∧ 0 < p.2.val ∧ p.2.val < N then
              ((noonBinomWeight N t r p.2.val * ‖v p‖ ^ 2 : ℝ) : ℂ) else 0) =
          ((∑ p : Fin 2 × Fin (N + 1),
            if p.1 = 1 ∧ 0 < p.2.val ∧ p.2.val < N then
              noonBinomWeight N t r p.2.val * ‖v p‖ ^ 2 else 0 : ℝ) : ℂ) := by
        rw [Complex.ofReal_sum]; refine Finset.sum_congr rfl fun p _ => by split_ifs <;> simp
      rw [hsum_mid]
      -- Now match the 2×2 block algebra!
      have h2x2 :
          star u0 * ((((2 * ‖z‖ ^ 2 / s : ℝ) : ℂ)) * u0 + (((a / s : ℝ) : ℂ)) * star z * w0) +
          star w0 * ((((a / s : ℝ) : ℂ)) * z * u0 + ((((a ^ 2 + 2 * ‖z‖ ^ 2) / s : ℝ) : ℂ)) * w0) =
          (((2 * ‖z * u0 + ((a / 2 : ℝ) : ℂ) * w0‖ ^ 2 + (a ^ 2 / 2 + 2 * ‖z‖ ^ 2) * ‖w0‖ ^ 2) / s : ℝ) : ℂ) := by
        have hu_sq : star u0 * u0 = ((‖u0‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hw_sq : star w0 * w0 = ((‖w0‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hlin_sq : ((‖z * u0 + ((a / 2 : ℝ) : ℂ) * w0‖ ^ 2 : ℝ) : ℂ) =
            (z * u0 + ((a / 2 : ℝ) : ℂ) * w0) * star (z * u0 + ((a / 2 : ℝ) : ℂ) * w0) := by
          rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hnum :
            ((2 * ‖z * u0 + ((a / 2 : ℝ) : ℂ) * w0‖ ^ 2 + (a ^ 2 / 2 + 2 * ‖z‖ ^ 2) * ‖w0‖ ^ 2 : ℝ) : ℂ) =
            ((2 * ‖z‖ ^ 2 : ℝ) : ℂ) * (star u0 * u0) + (a : ℂ) * star u0 * star z * w0 +
            (a : ℂ) * star w0 * z * u0 + ((a ^ 2 + 2 * ‖z‖ ^ 2 : ℝ) : ℂ) * (star w0 * w0) := by
          rw [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat, hlin_sq,
            Complex.ofReal_mul, ← hw_sq]
          have hstar_r : ∀ x : ℝ, star (x : ℂ) = (x : ℂ) := fun _ => by simp
          simp only [star_add, star_mul, hstar_r]
          have hzu : z * u0 * (star u0 * star z) = (‖z‖ : ℂ) ^ 2 * (star u0 * u0) := by
            calc z * u0 * (star u0 * star z) = (z * star z) * (star u0 * u0) := by ring
              _ = ((‖z‖ ^ 2 : ℝ) : ℂ) * (star u0 * u0) := by rw [hz_mul_star]
              _ = (‖z‖ : ℂ) ^ 2 * (star u0 * u0) := by push_cast; rfl
          push_cast
          linear_combination 2 * hzu
        conv_rhs => rw [Complex.ofReal_div, hnum]
        push_cast
        have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
        field_simp [hsC]
        ring
      rw [h2x2]
      push_cast; ring
    rw [hq, Complex.nonneg_iff]
    simp only [Complex.ofReal_re, Complex.ofReal_im, and_true]
    have h1 : 0 ≤ (2 * ‖z * u0 + ((a / 2 : ℝ) : ℂ) * w0‖ ^ 2 + (a ^ 2 / 2 + 2 * ‖z‖ ^ 2) * ‖w0‖ ^ 2) / s := by
      positivity
    have h2 : 0 ≤ (1 / 2 : ℝ) * ‖v (0, 0)‖ ^ 2 := by positivity
    have h3 : 0 ≤ (1 / 2 : ℝ) * ‖t‖ ^ (2 * N) * ‖v (1, Fin.last N)‖ ^ 2 := by positivity
    have h4 : 0 ≤ ∑ p : Fin 2 × Fin (N + 1),
        if p.1 = 1 ∧ 0 < p.2.val ∧ p.2.val < N then noonBinomWeight N t r p.2.val * ‖v p‖ ^ 2 else 0 :=
      Finset.sum_nonneg fun p _ => by split_ifs; exact mul_nonneg (noonBinomWeight_nonneg _ _ _ _) (sq_nonneg _); exact le_rfl
    linarith
  -- Verify absMat² = (PartialTranspose ρ.m)²!
  have habs_sq : absMat * absMat = PartialTranspose ρ.m * PartialTranspose ρ.m := by
    have hsC : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs_pos.ne'
    have hs2C : (s : ℂ) ^ 2 = (a : ℂ) ^ 2 + 4 * (‖z‖ : ℂ) ^ 2 := by
      have h : ((s ^ 2 : ℝ) : ℂ) = ((a ^ 2 + 4 * ‖z‖ ^ 2 : ℝ) : ℂ) := congrArg _ hs_sq
      simpa using h
    have hzz_c : z * star z = (‖z‖ : ℂ) ^ 2 := by simpa using hz_mul_star
    have hzz : star z * z = (‖z‖ : ℂ) ^ 2 := by rw [mul_comm, hzz_c]
    ext p q
    simp only [Matrix.mul_apply]
    by_cases hp1 : p = (0, Fin.last N)
    · subst hp1
      have hL : ∑ x : Fin 2 × Fin (N + 1), absMat (0, Fin.last N) x * absMat x q =
          absMat (0, Fin.last N) (0, Fin.last N) * absMat (0, Fin.last N) q +
          absMat (0, Fin.last N) (1, 0) * absMat (1, 0) q := by
        rw [← Finset.sum_subset (s₁ := {(0, Fin.last N), (1, 0)}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hp_ne]
        · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [absMat, hx.1, hx.2, Ne.symm hx.1]
      have hR : ∑ x : Fin 2 × Fin (N + 1), PartialTranspose ρ.m (0, Fin.last N) x * PartialTranspose ρ.m x q =
          PartialTranspose ρ.m (0, Fin.last N) (1, 0) * PartialTranspose ρ.m (1, 0) q := by
        rw [Finset.sum_eq_single (1, 0)]
        · intro x _ hx; rw [hPT_apply]; simp [hx, h0_ne_last.symm]
        · simp
      rw [hL, hR]
      by_cases hq1 : q = (0, Fin.last N)
      · subst hq1
        simp only [absMat, Matrix.of_apply, hPT_apply, ↓reduceIte, hp_ne, hp_ne.symm, and_self,
          false_and, and_false]
        push_cast
        calc (2 * (‖z‖ : ℂ) ^ 2 / (s : ℂ)) * (2 * (‖z‖ : ℂ) ^ 2 / (s : ℂ)) +
              (a : ℂ) / (s : ℂ) * star z * ((a : ℂ) / (s : ℂ) * z)
            = ((‖z‖ : ℂ) ^ 2 * ((a : ℂ) ^ 2 + 4 * (‖z‖ : ℂ) ^ 2)) / (s : ℂ) ^ 2 := by
              field_simp [hsC]; linear_combination ((a : ℂ) ^ 2) * hzz
          _ = (‖z‖ : ℂ) ^ 2 := by rw [← hs2C]; field_simp [hsC]
          _ = star z * z := hzz.symm
      · by_cases hq2 : q = (1, 0)
        · subst hq2
          simp only [absMat, Matrix.of_apply, hPT_apply, ↓reduceIte, hp_ne.symm, and_self,
            false_and, and_false]
          push_cast
          calc (2 * (‖z‖ : ℂ) ^ 2 / (s : ℂ)) * ((a : ℂ) / (s : ℂ) * star z) +
                (a : ℂ) / (s : ℂ) * star z * (((a : ℂ) ^ 2 + 2 * (‖z‖ : ℂ) ^ 2) / (s : ℂ))
              = (a : ℂ) * star z * ((a : ℂ) ^ 2 + 4 * (‖z‖ : ℂ) ^ 2) / (s : ℂ) ^ 2 := by
                field_simp [hsC]; ring
            _ = star z * (a : ℂ) := by rw [← hs2C]; field_simp [hsC]
        · simp [absMat, hPT_apply, hq1, hq2, Ne.symm hq1, Ne.symm hq2, h0_ne_last.symm]
    · by_cases hp2 : p = (1, 0)
      · subst hp2
        have hL : ∑ x : Fin 2 × Fin (N + 1), absMat (1, 0) x * absMat x q =
            absMat (1, 0) (0, Fin.last N) * absMat (0, Fin.last N) q +
            absMat (1, 0) (1, 0) * absMat (1, 0) q := by
          rw [← Finset.sum_subset (s₁ := {(0, Fin.last N), (1, 0)}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hp_ne]
          · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            simp [absMat, hx.1, hx.2, Ne.symm hx.2]
        have hR : ∑ x : Fin 2 × Fin (N + 1), PartialTranspose ρ.m (1, 0) x * PartialTranspose ρ.m x q =
            PartialTranspose ρ.m (1, 0) (0, Fin.last N) * PartialTranspose ρ.m (0, Fin.last N) q +
            PartialTranspose ρ.m (1, 0) (1, 0) * PartialTranspose ρ.m (1, 0) q := by
          rw [← Finset.sum_subset (s₁ := {(0, Fin.last N), (1, 0)}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hp_ne]
          · intro x _ hx; simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
            rw [hPT_apply]; simp [hx.1, hx.2, Ne.symm hx.2]
        rw [hL, hR]
        by_cases hq1 : q = (0, Fin.last N)
        · subst hq1
          have hPT_0N : PartialTranspose ρ.m (0, Fin.last N) (0, Fin.last N) = 0 := by
            rw [hPT_apply]; simp [hp_ne, h0_ne_last.symm]
          rw [hPT_0N, mul_zero, zero_add]
          simp only [absMat, Matrix.of_apply, hPT_apply, ↓reduceIte, hp_ne, hp_ne.symm, and_self,
            false_and, and_false]
          push_cast
          calc (a : ℂ) / (s : ℂ) * z * (2 * (‖z‖ : ℂ) ^ 2 / (s : ℂ)) +
                ((a : ℂ) ^ 2 + 2 * (‖z‖ : ℂ) ^ 2) / (s : ℂ) * ((a : ℂ) / (s : ℂ) * z)
              = (a : ℂ) * z * ((a : ℂ) ^ 2 + 4 * (‖z‖ : ℂ) ^ 2) / (s : ℂ) ^ 2 := by
                field_simp [hsC]; ring
            _ = (a : ℂ) * z := by rw [← hs2C]; field_simp [hsC]
        · by_cases hq2 : q = (1, 0)
          · subst hq2
            simp only [absMat, Matrix.of_apply, hPT_apply, ↓reduceIte, hp_ne, hp_ne.symm, and_self,
              false_and, and_false]
            push_cast
            calc (a : ℂ) / (s : ℂ) * z * ((a : ℂ) / (s : ℂ) * star z) +
                  ((a : ℂ) ^ 2 + 2 * (‖z‖ : ℂ) ^ 2) / (s : ℂ) *
                    (((a : ℂ) ^ 2 + 2 * (‖z‖ : ℂ) ^ 2) / (s : ℂ))
                = (((a : ℂ) ^ 2 + (‖z‖ : ℂ) ^ 2) * ((a : ℂ) ^ 2 + 4 * (‖z‖ : ℂ) ^ 2)) / (s : ℂ) ^ 2 := by
                  field_simp [hsC]; linear_combination ((a : ℂ) ^ 2) * hzz_c
              _ = (a : ℂ) ^ 2 + (‖z‖ : ℂ) ^ 2 := by rw [← hs2C]; field_simp [hsC]
              _ = z * star z + (a : ℂ) * (a : ℂ) := by rw [hzz_c]; ring
          · simp [absMat, hPT_apply, hq1, hq2, Ne.symm hq1, Ne.symm hq2, h0_ne_last.symm]
      · -- Remaining diagonal rows: absMat and PT agree identically!
        have hL : ∑ x : Fin 2 × Fin (N + 1), absMat p x * absMat x q = absMat p p * absMat p q := by
          rw [Finset.sum_eq_single p]
          · intro x _ hxp; simp [absMat, hp1, hp2, hxp.symm]
          · simp
        have hR : ∑ x : Fin 2 × Fin (N + 1), PartialTranspose ρ.m p x * PartialTranspose ρ.m x q =
            PartialTranspose ρ.m p p * PartialTranspose ρ.m p q := by
          rw [Finset.sum_eq_single p]
          · intro x _ hxp; rw [hPT_apply]; simp [hp1, hp2, hxp.symm]
          · simp
        rw [hL, hR]
        have heq1 : absMat p p = PartialTranspose ρ.m p p := by
          rw [hPT_apply]; simp [absMat, hp1, hp2]
        have heq2 : absMat p q = PartialTranspose ρ.m p q := by
          rw [hPT_apply]; simp [absMat, hp1, hp2]
        rw [heq1, heq2]
  -- Now relate negativity ρ.m to (Tr(absMat) - Tr(PT)) / 2 via unique PSD square root!
  let PTh : HermitianMat (Fin 2 × Fin (N + 1)) ℂ := ⟨PartialTranspose ρ.m, hPT⟩
  let PT2 : HermitianMat (Fin 2 × Fin (N + 1)) ℂ :=
    ⟨PartialTranspose ρ.m * PartialTranspose ρ.m, by
      show (PartialTranspose ρ.m * PartialTranspose ρ.m).IsHermitian
      rw [Matrix.IsHermitian, Matrix.conjTranspose_mul, hPT.eq]⟩
  let absH : HermitianMat (Fin 2 × Fin (N + 1)) ℂ := ⟨absMat, habs_herm⟩
  have hsqrt_abs : PT2.sqrt = absH :=
    hermitianMat_sqrt_eq_of_sq (HermitianMat.zero_le_iff.mpr habs_psd) habs_sq
  -- On the other hand, PT2 = PTh.cfc (fun x => x * x), so PT2.sqrt = PTh.cfc abs!
  have hPT2_cfc : PT2 = PTh.cfc (fun x => x * x) := by
    apply HermitianMat.ext
    rw [HermitianMat.mat_cfc_mul_apply, HermitianMat.cfc_id']
    rfl
  have hsqrt_cfc : PT2.sqrt = PTh.cfc abs := by
    rw [hPT2_cfc, HermitianMat.sqrt, ← HermitianMat.cfc_comp_apply]
    congr 1; ext x; exact Real.sqrt_mul_self_eq_abs x
  have habs_eq_cfc : absH = PTh.cfc abs := hsqrt_abs.symm.trans hsqrt_cfc
  -- Take traces! Tr(PTh.cfc abs) = ∑ |λ_j|, Tr(PTh) = ∑ λ_j, so ∑ max(-λ_j, 0) = (Tr(absH) - Tr(PTh)) / 2!
  have htr_abs : (absMat.trace).re = ∑ j, |hPT.eigenvalues j| := by
    have htrC : absMat.trace = (PTh.cfc abs).mat.trace := congrArg (fun M : HermitianMat _ _ => M.mat.trace) habs_eq_cfc
    rw [htrC, HermitianMat.mat_cfc]
    change ((cfc abs (PartialTranspose ρ.m)).trace).re = _
    rw [hPT.cfc_eq, Matrix.IsHermitian.cfc]
    have hU2 := Matrix.mem_unitaryGroup_iff'.mp hPT.eigenvectorUnitary.2
    have htr_diag : ((hPT.eigenvectorUnitary : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ (abs ∘ hPT.eigenvalues)) *
        star (hPT.eigenvectorUnitary : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ)).trace =
        (Matrix.diagonal (RCLike.ofReal ∘ (abs ∘ hPT.eigenvalues))).trace := by
      calc _ = (star (hPT.eigenvectorUnitary : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ) *
              ((hPT.eigenvectorUnitary : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ) *
                Matrix.diagonal (RCLike.ofReal ∘ (abs ∘ hPT.eigenvalues)))).trace :=
            Matrix.trace_mul_comm _ _
        _ = ((star (hPT.eigenvectorUnitary : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ) *
              (hPT.eigenvectorUnitary : Matrix (Fin 2 × Fin (N + 1)) (Fin 2 × Fin (N + 1)) ℂ)) *
              Matrix.diagonal (RCLike.ofReal ∘ (abs ∘ hPT.eigenvalues))).trace := by
            simp only [Matrix.mul_assoc]
        _ = _ := by rw [hU2, Matrix.one_mul]
    rw [Unitary.conjStarAlgAut_apply, htr_diag, Matrix.trace_diagonal]
    simp [Complex.re_sum]
  have htr_PT : ((PartialTranspose ρ.m).trace).re = ∑ j, hPT.eigenvalues j := by
    have h1 := hPT.trace_eq_sum_eigenvalues
    rw [h1]; simp [Complex.re_sum]
  have hneg_eq : negativity ρ.m ρ.Hermitian = ((absMat.trace).re - ((PartialTranspose ρ.m).trace).re) / 2 := by
    unfold negativity partialTransposeEigenvalues
    rw [htr_abs, htr_PT, ← Finset.sum_sub_distrib, Finset.sum_div]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases le_or_gt (hPT.eigenvalues j) 0 with hle | hgt
    · rw [abs_of_nonpos hle, max_eq_left (by linarith)]; ring
    · rw [abs_of_pos hgt, max_eq_right (by linarith)]; ring
  -- Now evaluate Tr(absMat) - Tr(PartialTranspose ρ.m) = s - a!
  have htr_diff : (absMat.trace).re - ((PartialTranspose ρ.m).trace).re = s - a := by
    have hC : absMat.trace - (PartialTranspose ρ.m).trace = ((s - a : ℝ) : ℂ) := by
      rw [← Matrix.trace_sub]
      simp only [Matrix.trace, Matrix.diag, Matrix.sub_apply]
      have hsub : ∀ p : Fin 2 × Fin (N + 1),
          absMat p p - PartialTranspose ρ.m p p =
          if p = (0, Fin.last N) then (((2 * ‖z‖ ^ 2 / s : ℝ) : ℂ))
          else if p = (1, 0) then ((((a ^ 2 + 2 * ‖z‖ ^ 2) / s - a : ℝ) : ℂ))
          else 0 := by
        intro p
        have hN0 : N ≠ 0 := by omega
        rw [hPT_apply]
        by_cases hp1 : p = (0, Fin.last N)
        · subst hp1; simp [absMat, hp_ne, hN0]
        · by_cases hp2 : p = (1, 0)
          · subst hp2; simp [absMat, hp_ne.symm]
          · simp [absMat, hp1, hp2]
      simp_rw [hsub]
      rw [← Finset.sum_subset (s₁ := {(0, Fin.last N), (1, 0)}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hp_ne]
        simp only [↓reduceIte, hp_ne.symm]
        rw [← Complex.ofReal_add]
        congr 1
        have : 2 * ‖z‖ ^ 2 / s + ((a ^ 2 + 2 * ‖z‖ ^ 2) / s - a) = (a ^ 2 + 4 * ‖z‖ ^ 2) / s - a := by ring
        rw [this, ← hs_sq]; field_simp [hs_pos.ne']
      · intro p _ hp
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        simp [hp.1, hp.2]
    have := congrArg Complex.re hC
    simpa [Complex.sub_re] using this
  have hneg_final : negativity ρ.m ρ.Hermitian =
      (Real.sqrt (‖r‖ ^ (4 * N) + 4 * ‖t‖ ^ (2 * N)) - ‖r‖ ^ (2 * N)) / 4 := by
    rw [hneg_eq, htr_diff]
    have hs_eq : s = Real.sqrt (‖r‖ ^ (4 * N) + 4 * ‖t‖ ^ (2 * N)) / 2 := by
      simp only [s, hs_arg]
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 1 / 4)]
      have h14 : Real.sqrt (1 / 4 : ℝ) = 1 / 2 := by
        have : (1 / 4 : ℝ) = (1 / 2) ^ 2 := by norm_num
        rw [this, Real.sqrt_sq (by norm_num)]
      rw [h14]; ring
    rw [hs_eq]; simp only [a]; ring
  refine ⟨hneg_final, ?_⟩
  rw [hneg_final]
  constructor
  · intro hpos
    by_contra ht0
    have ht_eq : ‖t‖ = 0 := le_antisymm (not_lt.mp ht0) (norm_nonneg t)
    have hpow0 : ‖t‖ ^ (2 * N) = 0 := by rw [ht_eq, zero_pow (by omega)]
    have hsq : Real.sqrt (‖r‖ ^ (4 * N) + 4 * ‖t‖ ^ (2 * N)) = ‖r‖ ^ (2 * N) := by
      rw [hpow0, mul_zero, add_zero]
      have : ‖r‖ ^ (4 * N) = (‖r‖ ^ (2 * N)) ^ 2 := by rw [← pow_mul]; congr 1; omega
      rw [this, Real.sqrt_sq (by positivity)]
    linarith
  · intro htpos
    have hpow_pos : 0 < 4 * ‖t‖ ^ (2 * N) := by positivity
    have hlt : ‖r‖ ^ (2 * N) < Real.sqrt (‖r‖ ^ (4 * N) + 4 * ‖t‖ ^ (2 * N)) := by
      rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ ‖r‖ ^ (2 * N))]
      apply Real.sqrt_lt_sqrt (sq_nonneg _)
      have : (‖r‖ ^ (2 * N)) ^ 2 = ‖r‖ ^ (4 * N) := by rw [← pow_mul]; congr 1; omega
      linarith
    linarith

/-- **Confirmed Boundary Erratum `e004` (Sec. IV.B, p. 6)**:
Page 6 states "The quantum state given by Eq. (16) is always entangled." At total loss (`t = 0`,
`r = 1`), Eq. (16) collapses to the classical product state `((1/2) I₂) ⊗ |0⟩⟨0|`, whose
negativity, geometric quantum discord, and local quantum uncertainty all vanish identically.
Entanglement holds iff `|t| > 0` (non-total transmission). -/
theorem erratum_eq16_zero_transmission_separable (N : ℕ) (hN : 1 ≤ N) (φ : ℝ) :
    let htr : ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
    let ρ := lossyNoonState N hN 0 1 htr φ
    ρ.m = ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        Matrix.of (fun b₁ b₂ : Fin (N + 1) => if b₁ = 0 ∧ b₂ = 0 then (1 : ℂ) else 0) ∧
    negativity ρ.m ρ.Hermitian = 0 ∧
    geometricDiscord ρ = 0 ∧
    localQuantumUncertainty ρ ![1, -1] = 0 := by
  have htr : ‖(0 : ℂ)‖ ^ 2 + ‖(1 : ℂ)‖ ^ 2 = 1 := by norm_num
  have hN0 : N ≠ 0 := by omega
  have h0N : (0 : ℂ) ^ N = 0 := zero_pow hN0
  have h0_2N : (0 : ℝ) ^ (2 * N) = 0 := zero_pow (by omega)
  have hprod : (lossyNoonState N hN 0 1 htr φ).m =
      ((1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) ⊗ₖ
        Matrix.of (fun b₁ b₂ : Fin (N + 1) => if b₁ = 0 ∧ b₂ = 0 then (1 : ℂ) else 0) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change lossyNoonMat N 0 1 φ (a₁, b₁) (a₂, b₂) = _
    have hf0_2 : (⟨0, by decide⟩ : Fin 2) = 0 := rfl
    have hf1_2 : (⟨1, by decide⟩ : Fin 2) = 1 := rfl
    simp only [lossyNoonMat, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul, Matrix.of_apply, h0N, norm_zero, h0_2N]
    fin_cases a₁ <;> fin_cases a₂ <;> dsimp only <;> simp only [hf0_2, hf1_2]
    · by_cases hb1 : b₁ = 0 <;> by_cases hb2 : b₂ = 0
      · subst hb1; subst hb2; simp
      · simp [hb1, hb2]
      · simp [hb1, hb2]
      · simp [hb1, hb2]
    · simp
    · simp
    · by_cases hbb : b₁ = b₂
      · subst hbb
        by_cases hb0 : b₁ = 0
        · subst hb0; simp [hN0, noonBinomWeight]
        · by_cases hbN : b₁ = Fin.last N
          · subst hbN; simp [hb0]
          · have hb_pos : 2 * b₁.val ≠ 0 := by
              have : b₁.val ≠ 0 := fun h => hb0 (Fin.ext h)
              omega
            simp [hb0, hbN, noonBinomWeight, zero_pow hb_pos]
      · by_cases hb1N : b₁ = Fin.last N
        · subst hb1N; simp [hbb, Ne.symm hbb, hN0]
        · by_cases hb10 : b₁ = 0
          · subst hb10; simp [hbb, Ne.symm hbb, hN0]
          · simp [hbb, hb1N, hb10]
  have hneg : negativity (lossyNoonState N hN 0 1 htr φ).m (lossyNoonState N hN 0 1 htr φ).Hermitian = 0 := by
    rw [(lossyNoon_negativity_eq N hN 0 1 htr φ).1]
    simp [h0_2N]
  have hW := lossyNoon_lquMatrixW_eq N hN 0 1 htr φ
  obtain ⟨hlqu, hgd⟩ := twoByD_lqu_of_diag_W (lossyNoonState N hN 0 1 htr φ) _ _ _ hW
  simp only [norm_zero, norm_one, one_pow, h0_2N, add_zero, Real.sqrt_one, div_one, sub_zero,
    max_self, sub_self, zero_div] at hlqu hgd
  exact ⟨hprod, hneg, hgd, hlqu⟩

end LossyNoon

end QatlibQuantumInformation.Papers.GQDLQUEquiv21
