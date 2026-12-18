module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Qatlib.Concepts.Information.Entropy.Entanglement.Separability.EntanglementGeneralLoccDefs
public import Qatlib.Foundations.Information.Entropy.PPTMatrix.OperatorCones.Defs
public import QuantumInfo.ForMathlib.MatrixNorm.TraceNorm
public import QatlibQuantumInformation.Papers.NWernerQD22.WernerDiscord

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Partial transpose, separability, and logarithmic negativity of the `n`-qubit Werner state

Formalization of Section 4 (Eqs. (43)–(61)) and Appendix B (Eqs. (B.1)–(B.4)) of:
M. S. Ramkarthik, Devvrat Tiwari, and Pranay Barkataki,
*Quantum Discord and Logarithmic Negativity in the Generalized `n`-qubit Werner State*,
Int. J. Theor. Phys. **59**, 4040–4055 (2020), `arXiv:2210.00096v1`.

Main results proved unconditionally on `nWernerState`, `PartialTranspose`, `Matrix.traceNorm`,
`Qatlib.Concepts.Entanglement.Separability.negativity`, and
`Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable`:
1. **Exact partial-transpose diagonalization and spectrum (Eqs. (43)–(47), (49)–(51))**:
   Unitary diagonalization of `ρ_{W_AB}^{Γ_B}` by `twoPointUnitary (aZero n, 1) (aOne n, 0) hadamard2`,
   yielding exact eigenvalues `(1 - p)/2^n - p/2` (mult `1`), `(1 - p)/2^n + p/2` (mult `3`),
   and `(1 - p)/2^n` (mult `2^n - 4`).
2. **Confirmed Erratum `e001` (Sec. 4, Eq. (48), p. 9) & Independent Repair `s001`**:
   - Eq. (48) erroneously pairs the off-diagonal block entries `c_{N/2, N/2+1} c_{N/2+1, N/2}` with
     the corner diagonal entries `c₁₁, c_{NN}` instead of `c_{N/2, N/2}, c_{N/2+1, N/2+1}`.
     We prove that for every `n ≥ 2` and `0 < p ≤ 1`, the true negative eigenvalue
     `λ'₁ = (1 - p)/2^n - p/2` is NOT a root of Eq. (48), every real root of Eq. (48) is
     nonnegative, and Eq. (48) disagrees with `(PartialTranspose ρ.m).charpoly`.
   - Separate repair `s001`: exact factorized characteristic polynomial of `PartialTranspose ρ.m`
     yielding Eqs. (49)–(51).
3. **Exact PPT threshold and full separability equivalence (Eqs. (52)–(53))**:
   - `(PartialTranspose ρ.m).PosSemidef ↔ p ≤ 1 / (1 + 2^(n-1))`.
   - Full `IsSeparable ρ.m ↔ p ≤ 1 / (1 + 2^(n-1))` across the `1 : (n - 1)` cut (necessity via
     Peres PPT criterion; sufficiency via an explicit 7-term PSD tensor-product decomposition).
4. **Trace norm, negativity, logarithmic negativity, monotonicity, and thermodynamic limit
   (Eqs. (54)–(61))**:
   - Exact `traceNorm (PartialTranspose ρ.m)` (Eq. (57)), `negativity`, and `logNegativity`
     (Eq. (58)).
   - Exact non-uniform threshold shift `1/(1 + 2^(k-1)) - 1/(1 + 2^k) = 2^(k-1)/((1+2^(k-1))(1+2^k))`
     and monotonicity of `N_L(n, p)` in `n`.
   - Thermodynamic limit `lim_{n → ∞} N_L(n, p) = log₂(1 + p)` (Eq. (59)) and derivative limit
     `lim_{n → ∞} ∂N_L/∂p = 1 / ((ln 2)(1 + p))` (Eqs. (60)–(61)).
5. **Appendix B strict concavity (Eqs. (B.1)–(B.4))**:
   - Exact second derivative `∂²N_L/∂p² = -(1 / ln 2) / (p + (2^(n-1)-1)/(2^(n-1)+1))² < 0` on
     `(1/(1+2^(n-1)), 1]`, proving `StrictConcaveOn` on `[1/(1+2^(n-1)), 1]`.
   - Sharpness: `N_L` is NOT concave on the full interval `[0, 1]` due to the upward kink at
     `p₀ = 1/(1+2^(n-1))`.
-/

namespace QatlibQuantumInformation.Papers.NWernerQD22

noncomputable section

open BigOperators ComplexOrder Matrix Filter Topology Polynomial
open scoped RealInnerProductSpace InnerProductSpace Kronecker
open Qatlib.Concepts.FiniteLocc.LOCCProgram
open Qatlib.Concepts.Entanglement.Separability
open Qatlib.Foundations.PPTMatrix.OperatorCones

/-! ## Section 1: Exact diagonalization of `ρ_{W_AB}^{Γ_B}` (Eqs. (43)–(47), (49)–(51)) -/

/-- Exact eigenvalues of `PartialTranspose (nWernerState n hn p hp0 hp1).m` indexed by
`Fin (2 ^ (n - 1)) × Fin 2` (Eqs. (49)–(51)). -/
def nWernerPTEig (n : ℕ) (p : ℝ) (x : Fin (2 ^ (n - 1)) × Fin 2) : ℝ :=
  if x = (aOne n, (0 : Fin 2)) then
    (1 - p) / (2 : ℝ) ^ n - p / 2
  else if x = (aZero n, (0 : Fin 2)) ∨ x = (aOne n, (1 : Fin 2)) ∨ x = (aZero n, (1 : Fin 2)) then
    (1 - p) / (2 : ℝ) ^ n + p / 2
  else
    (1 - p) / (2 : ℝ) ^ n

/-- The explicit Hadamard-lift unitary diagonalizing `PartialTranspose (nWernerState n ...).m`. -/
def nWernerPTUnitary (n : ℕ) (hn : 2 ≤ n) :
    Matrix.unitaryGroup (Fin (2 ^ (n - 1)) × Fin 2) ℂ :=
  twoPointUnitary (aZero n, (1 : Fin 2)) (aOne n, (0 : Fin 2))
    (fun h => aZero_ne_aOne hn (congrArg Prod.fst h)) hadamard2

/-- The partial transpose `ρ_{W_AB}^{Γ_B}` is unitarily diagonalized by `nWernerPTUnitary n hn`
with exact eigenvalues `nWernerPTEig n p` (Eqs. (43)–(47), (49)–(51)). -/
theorem nWerner_pt_uConj_hadamard (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (nWernerPTUnitary n hn).val * PartialTranspose (nWernerState n hn p hp0 hp1).m *
      (nWernerPTUnitary n hn).valᴴ =
      Matrix.diagonal (fun x => (nWernerPTEig n p x : ℂ)) := by
  have hne : (aZero n, (1 : Fin 2)) ≠ (aOne n, (0 : Fin 2)) :=
    fun h => aZero_ne_aOne hn (congrArg Prod.fst h)
  let U := nWernerPTUnitary n hn
  change U.val * PartialTranspose (nWernerState n hn p hp0 hp1).m * U.valᴴ = _
  have ha_ne := aZero_ne_aOne hn
  have hpt : PartialTranspose (nWernerState n hn p hp0 hp1).m =
      Matrix.of fun x y =>
        if x = (aZero n, (1 : Fin 2)) then
          if y = (aZero n, (1 : Fin 2)) then (((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ)
          else if y = (aOne n, (0 : Fin 2)) then (((p / 2 : ℝ) : ℂ))
          else 0
        else if x = (aOne n, (0 : Fin 2)) then
          if y = (aZero n, (1 : Fin 2)) then (((p / 2 : ℝ) : ℂ))
          else if y = (aOne n, (0 : Fin 2)) then (((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ)
          else 0
        else if x = y then
          if x = (aZero n, (0 : Fin 2)) ∨ x = (aOne n, (1 : Fin 2)) then
            ((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ))
          else
            (((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ)
        else 0 := by
    ext x y
    change (nWernerState n hn p hp0 hp1).m (x.1, y.2) (y.1, x.2) = _
    rw [nWernerState_m_eq_block n hn p hp0 hp1]
    rcases x with ⟨xa, xb⟩
    rcases y with ⟨ya, yb⟩
    fin_cases xb <;> fin_cases yb
    · -- xb = 0, yb = 0
      by_cases hxa0 : xa = aZero n
      · subst hxa0
        by_cases hya0 : ya = aZero n
        · subst hya0; simp [twoPointBlockMat, ha_ne]
        · simp [twoPointBlockMat, ha_ne, hya0, Ne.symm hya0]
      · by_cases hxa1 : xa = aOne n
        · subst hxa1
          by_cases hya1 : ya = aOne n
          · subst hya1; simp [twoPointBlockMat, ha_ne.symm]
          · simp [twoPointBlockMat, ha_ne.symm, hya1, Ne.symm hya1]
        · by_cases hxy : xa = ya
          · subst hxy; simp [twoPointBlockMat, hxa0, hxa1]
          · simp [twoPointBlockMat, hxa0, hxa1, hxy]
    · -- xb = 0, yb = 1
      by_cases hxa1 : xa = aOne n
      · subst hxa1
        by_cases hya0 : ya = aZero n
        · subst hya0; simp [twoPointBlockMat, ha_ne.symm]
        · simp [twoPointBlockMat, ha_ne.symm, hya0]
      · simp [twoPointBlockMat, hxa1]
    · -- xb = 1, yb = 0
      by_cases hxa0 : xa = aZero n
      · subst hxa0
        by_cases hya1 : ya = aOne n
        · subst hya1; simp [twoPointBlockMat, ha_ne.symm]
        · simp [twoPointBlockMat, hya1]
      · simp [twoPointBlockMat, hxa0]
    · -- xb = 1, yb = 1
      by_cases hxa0 : xa = aZero n
      · subst hxa0
        by_cases hya0 : ya = aZero n
        · subst hya0; simp [twoPointBlockMat, ha_ne]
        · simp [twoPointBlockMat, ha_ne, hya0, Ne.symm hya0]
      · by_cases hxa1 : xa = aOne n
        · subst hxa1
          by_cases hya1 : ya = aOne n
          · subst hya1; simp [twoPointBlockMat, ha_ne.symm]
          · simp [twoPointBlockMat, ha_ne.symm, hya1, Ne.symm hya1]
        · by_cases hxy : xa = ya
          · subst hxy; simp [twoPointBlockMat, hxa0, hxa1]
          · simp [twoPointBlockMat, hxa0, hxa1, hxy]
  -- Split `PartialTranspose ρ.m = twoPointBlockMat x₀ x₁ c B + diag_shift` where `diag_shift`
  -- is supported only on `{(aZero n, 0), (aOne n, 1)}` (which `U` fixes pointwise!).
  let x₀ : Fin (2 ^ (n - 1)) × Fin 2 := (aZero n, (1 : Fin 2))
  let x₁ : Fin (2 ^ (n - 1)) × Fin 2 := (aOne n, (0 : Fin 2))
  let c : ℂ := (((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ)
  let B : Matrix (Fin 2) (Fin 2) ℂ := !![c, (((p / 2 : ℝ) : ℂ)); (((p / 2 : ℝ) : ℂ)), c]
  let Dshift : Matrix (Fin (2 ^ (n - 1)) × Fin 2) (Fin (2 ^ (n - 1)) × Fin 2) ℂ :=
    Matrix.diagonal fun x =>
      if x = (aZero n, (0 : Fin 2)) ∨ x = (aOne n, (1 : Fin 2)) then (((p / 2 : ℝ) : ℂ)) else 0
  have hsplit : PartialTranspose (nWernerState n hn p hp0 hp1).m =
      twoPointBlockMat x₀ x₁ c B + Dshift := by
    rw [hpt]
    ext x y
    rw [Matrix.add_apply]
    by_cases hx0 : x = x₀
    · subst hx0
      by_cases hy0 : y = x₀
      · subst hy0; simp [twoPointBlockMat, Dshift, x₀, c, B, ha_ne]
      · by_cases hy1 : y = x₁
        · subst hy1; simp [twoPointBlockMat, Dshift, x₀, x₁, hne, hne.symm, B]
        · simp [twoPointBlockMat, Dshift, x₀, x₁, hy0, hy1, Ne.symm hy0]
    · by_cases hx1 : x = x₁
      · subst hx1
        by_cases hy0 : y = x₀
        · subst hy0; simp [twoPointBlockMat, Dshift, x₀, x₁, hne.symm, B]
        · by_cases hy1 : y = x₁
          · subst hy1; simp [twoPointBlockMat, Dshift, x₀, x₁, hne.symm, c, B, ha_ne.symm]
          · simp [twoPointBlockMat, Dshift, x₀, x₁, hy0, hy1, Ne.symm hy1, hne.symm]
      · by_cases hxy : x = y
        · subst hxy
          by_cases hcor : x = (aZero n, (0 : Fin 2)) ∨ x = (aOne n, (1 : Fin 2))
          · simp only [Matrix.of_apply, hx0, hx1, ↓reduceIte, hcor, twoPointBlockMat, Dshift,
              Matrix.diagonal_apply, c, x₀, x₁]
            push_cast; ring
          · simp [twoPointBlockMat, Dshift, hx0, hx1, hcor, c, x₀, x₁]
        · simp [twoPointBlockMat, Dshift, hx0, hx1, hxy, x₀, x₁]
  have hU_Dshift : U.val * Dshift * U.valᴴ = Dshift := by
    have hUD : U.val * Dshift = Dshift := by
      ext x y
      rw [Matrix.mul_apply]
      by_cases hy : y = (aZero n, (0 : Fin 2)) ∨ y = (aOne n, (1 : Fin 2))
      · have hy0 : y ≠ x₀ := by rcases hy with rfl | rfl <;> simp [x₀, ha_ne.symm]
        have hy1 : y ≠ x₁ := by rcases hy with rfl | rfl <;> simp [x₁, ha_ne]
        rw [Finset.sum_eq_single y]
        · by_cases hxy : x = y
          · subst hxy
            change twoPointUnitaryMat x₀ x₁ hadamard2.val x x * Dshift x x = Dshift x x
            simp [twoPointUnitaryMat, hy0, hy1]
          · change twoPointUnitaryMat x₀ x₁ hadamard2.val x y * Dshift y y = Dshift x y
            have hx_val : twoPointUnitaryMat x₀ x₁ hadamard2.val x y = 0 := by
              by_cases hx0 : x = x₀ <;> by_cases hx1 : x = x₁ <;>
                simp [twoPointUnitaryMat, hx0, hx1, hy0, hy1, hxy]
            simp [hx_val, Dshift, hxy]
        · intro k _ hk; simp [Dshift, hk]
        · simp
      · have hzero : Dshift x y = 0 := by by_cases hxy : x = y <;> simp [Dshift, hy, hxy]
        rw [hzero]
        refine Finset.sum_eq_zero fun k _ => ?_
        by_cases hky : k = y
        · subst hky; simp [Dshift, hy]
        · simp [Dshift, hky]
    rw [hUD]
    ext x y
    rw [Matrix.mul_apply]
    by_cases hx : x = (aZero n, (0 : Fin 2)) ∨ x = (aOne n, (1 : Fin 2))
    · have hx0 : x ≠ x₀ := by rcases hx with rfl | rfl <;> simp [x₀, ha_ne.symm]
      have hx1 : x ≠ x₁ := by rcases hx with rfl | rfl <;> simp [x₁, ha_ne]
      rw [Finset.sum_eq_single x]
      · have hne' : x₀ ≠ x₁ := hne
        by_cases hxy : x = y
        · subst y
          change Dshift x x * (twoPointUnitaryMat x₀ x₁ hadamard2.val)ᴴ x x = Dshift x x
          rw [twoPointUnitaryMat_conjTranspose hne']
          simp [twoPointUnitaryMat, hx0, hx1]
        · change Dshift x x * (twoPointUnitaryMat x₀ x₁ hadamard2.val)ᴴ x y = Dshift x y
          rw [twoPointUnitaryMat_conjTranspose hne']
          have hval : twoPointUnitaryMat x₀ x₁ hadamard2.valᴴ x y = 0 := by
            simp [twoPointUnitaryMat, hx0, hx1, hxy]
          simp [hval, Dshift, hxy]
      · intro k _ hk; simp [Dshift, Ne.symm hk]
      · simp
    · have hzero : Dshift x y = 0 := by
        by_cases hxy : x = y
        · subst y; simp [Dshift, hx]
        · simp [Dshift, hxy]
      rw [hzero]
      refine Finset.sum_eq_zero fun k _ => ?_
      by_cases hxk : x = k
      · subst k; simp [Dshift, hx]
      · simp [Dshift, hxk]
  rw [hsplit, Matrix.mul_add, Matrix.add_mul, hU_Dshift]
  have hblock : U.val * twoPointBlockMat x₀ x₁ c B * U.valᴴ =
      twoPointBlockMat x₀ x₁ c (Matrix.diagonal ![c + (((p / 2 : ℝ) : ℂ)), c - (((p / 2 : ℝ) : ℂ))]) := by
    dsimp only [U, nWernerPTUnitary, B]
    rw [twoPointUnitary_conj_block hne hadamard2 c, hadamard2_conj_sym2]
  rw [hblock]
  ext x y
  rw [Matrix.add_apply]
  by_cases hx0 : x = x₀
  · subst hx0
    by_cases hy0 : y = x₀
    · subst hy0
      simp only [twoPointBlockMat, Dshift, Matrix.of_apply, ↓reduceIte, Matrix.diagonal_apply,
        Matrix.cons_val_zero, x₀, nWernerPTEig, c, or_true]
      have hnot : ¬((aZero n, (1 : Fin 2)) = (aZero n, (0 : Fin 2)) ∨
          (aZero n, (1 : Fin 2)) = (aOne n, (1 : Fin 2))) := by simp [ha_ne]
      simp only [hnot, ↓reduceIte, add_zero, hne]
      push_cast; ring
    · by_cases hy1 : y = x₁
      · subst hy1; simp [twoPointBlockMat, Dshift, x₀, x₁, hne, hne.symm]
      · simp [twoPointBlockMat, Dshift, x₀, hy0, Ne.symm hy0]
  · by_cases hx1 : x = x₁
    · subst hx1
      by_cases hy0 : y = x₀
      · subst hy0; simp [twoPointBlockMat, Dshift, x₀, x₁, hne.symm]
      · by_cases hy1 : y = x₁
        · subst hy1
          simp only [twoPointBlockMat, Dshift, Matrix.of_apply, ↓reduceIte, x₀, x₁, hne.symm,
            Matrix.diagonal_apply, Matrix.cons_val_one, nWernerPTEig, c]
          have hnot : ¬((aOne n, (0 : Fin 2)) = (aZero n, (0 : Fin 2)) ∨
              (aOne n, (0 : Fin 2)) = (aOne n, (1 : Fin 2))) := by simp [ha_ne.symm]
          simp only [hnot, ↓reduceIte, add_zero]
          push_cast; ring
        · simp [twoPointBlockMat, Dshift, x₀, x₁, hy0, hy1, Ne.symm hy1, hne.symm]
    · by_cases hxy : x = y
      · subst hxy
        by_cases hcor : x = (aZero n, (0 : Fin 2)) ∨ x = (aOne n, (1 : Fin 2))
        · simp only [twoPointBlockMat, Dshift, Matrix.of_apply, hx0, hx1, ↓reduceIte,
            Matrix.diagonal_apply, hcor, nWernerPTEig, c]
          have hne_x1 : x ≠ (aOne n, (0 : Fin 2)) := hx1
          have hor3 : x = (aZero n, (0 : Fin 2)) ∨ x = (aOne n, (1 : Fin 2)) ∨
              x = (aZero n, (1 : Fin 2)) := by rcases hcor with h | h <;> simp [h]
          simp only [hne_x1, hor3, ↓reduceIte]
          push_cast; ring
        · simp only [twoPointBlockMat, Dshift, Matrix.of_apply, hx0, hx1, ↓reduceIte,
            Matrix.diagonal_apply, hcor, add_zero, nWernerPTEig, c]
          have hne_x1 : x ≠ (aOne n, (0 : Fin 2)) := hx1
          have hnot3 : ¬(x = (aZero n, (0 : Fin 2)) ∨ x = (aOne n, (1 : Fin 2)) ∨
              x = (aZero n, (1 : Fin 2))) := by
            push Not
            have h12 : x ≠ (aZero n, (0 : Fin 2)) ∧ x ≠ (aOne n, (1 : Fin 2)) := by
              simpa [not_or] using hcor
            exact ⟨h12.1, h12.2, hx0⟩
          simp [hne_x1, hnot3]
      · simp [twoPointBlockMat, Dshift, hx0, hx1, hxy]

/-! ## Section 2: Confirmed Erratum `e001` (Eq. (48), p. 9) & Independent Repair `s001` -/

/-- The characteristic polynomial printed in Eq. (48) of Ramkarthik–Tiwari–Barkataki (p. 9):
`(c₂₂ - λ')^(2^n - 2) * (λ'² - (c₁₁ + c_{NN}) λ' + c₁₁ c_{NN} - (p/2)²)`, where
`c₁₁ = c_{NN} = (1 - p)/2^n + p/2` and `c₂₂ = (1 - p)/2^n`. -/
def paperEq48Poly (n : ℕ) (p : ℝ) : Polynomial ℝ :=
  let c11 := (1 - p) / (2 : ℝ) ^ n + p / 2
  let c22 := (1 - p) / (2 : ℝ) ^ n
  (Polynomial.C c22 - Polynomial.X) ^ (2 ^ n - 2) *
    (Polynomial.X ^ 2 - Polynomial.C (2 * c11) * Polynomial.X +
      Polynomial.C (c11 ^ 2 - (p / 2) ^ 2))

/-- **Confirmed Erratum `e001` (Sec. 4, Eq. (48), p. 9)**:
For EVERY `n ≥ 2` and `0 < p ≤ 1`:
1. The true negative eigenvalue `λ'₁ = (1 - p)/2^n - p/2` (Eq. (49)) is NOT a root of Eq. (48);
2. Every real root `r` of Eq. (48) satisfies `0 ≤ r` (so Eq. (48) has NO negative root for any
   `p ∈ [0, 1]`, contradicting the derivation of Eqs. (49)–(53) from Eq. (48));
3. Eq. (48) does not equal the true characteristic polynomial `(PartialTranspose ρ.m).charpoly`. -/
theorem erratum_eq48_refuted (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 < p) (hp1 : p ≤ 1) :
    let lam1 : ℝ := (1 - p) / (2 : ℝ) ^ n - p / 2
    (paperEq48Poly n p).eval lam1 ≠ 0 ∧
    (∀ r : ℝ, (paperEq48Poly n p).eval r = 0 → 0 ≤ r) ∧
    (paperEq48Poly n p).map (algebraMap ℝ ℂ) ≠
      (PartialTranspose (nWernerState n hn p hp0.le hp1).m).charpoly := by
  intro lam1
  set c22 : ℝ := (1 - p) / (2 : ℝ) ^ n
  set c11 : ℝ := c22 + p / 2
  have hc22_nn : 0 ≤ c22 := div_nonneg (sub_nonneg.mpr hp1) (by positivity)
  have heval : ∀ r : ℝ, (paperEq48Poly n p).eval r =
      (c22 - r) ^ (2 ^ n - 2) * ((r - c22) * (r - (c22 + p))) := by
    intro r
    simp only [paperEq48Poly, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
      Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    dsimp only [c11, c22]
    ring
  have h1 : (paperEq48Poly n p).eval lam1 ≠ 0 := by
    rw [heval]
    have ha : c22 - lam1 = p / 2 := by dsimp only [lam1, c22]; ring
    have hb : lam1 - c22 = -(p / 2) := by dsimp only [lam1, c22]; ring
    have hc : lam1 - (c22 + p) = -(3 * p / 2) := by dsimp only [lam1, c22]; ring
    rw [ha, hb, hc]
    have hp_ne : p ≠ 0 := ne_of_gt hp0
    have hpow : (p / 2) ^ (2 ^ n - 2) ≠ 0 := pow_ne_zero _ (by positivity)
    have hquad : (-(p / 2)) * (-(3 * p / 2)) ≠ 0 := mul_ne_zero (by linarith) (by linarith)
    exact mul_ne_zero hpow hquad
  have h2 : ∀ r : ℝ, (paperEq48Poly n p).eval r = 0 → 0 ≤ r := by
    intro r hr
    rw [heval] at hr
    rcases mul_eq_zero.mp hr with hpow | hquad
    · have hrc : c22 - r = 0 := eq_zero_of_pow_eq_zero hpow
      linarith
    · rcases mul_eq_zero.mp hquad with hr1 | hr2
      · linarith
      · linarith
  have h3 : (paperEq48Poly n p).map (algebraMap ℝ ℂ) ≠
      (PartialTranspose (nWernerState n hn p hp0.le hp1).m).charpoly := by
    intro heq
    -- Evaluate both sides at `lam1 : ℂ`: the true charpoly vanishes at `lam1` while Eq. (48) does not!
    let U := nWernerPTUnitary n hn
    have hU : U.valᴴ * U.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
    have hcp : (PartialTranspose (nWernerState n hn p hp0.le hp1).m).charpoly =
        ∏ x : Fin (2 ^ (n - 1)) × Fin 2, (Polynomial.X - Polynomial.C (nWernerPTEig n p x : ℂ)) := by
      have hsim : (PartialTranspose (nWernerState n hn p hp0.le hp1).m).charpoly =
          (U.val * PartialTranspose (nWernerState n hn p hp0.le hp1).m * U.valᴴ).charpoly := by
        rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
      rw [hsim, nWerner_pt_uConj_hadamard n hn p hp0.le hp1, Matrix.charpoly_diagonal]
    have htrue_zero :
        ((PartialTranspose (nWernerState n hn p hp0.le hp1).m).charpoly).eval (lam1 : ℂ) = 0 := by
      rw [hcp, Polynomial.eval_prod]
      refine Finset.prod_eq_zero (Finset.mem_univ (aOne n, (0 : Fin 2))) ?_
      simp [nWernerPTEig, lam1]
    have hmap_eval : ((paperEq48Poly n p).map (algebraMap ℝ ℂ)).eval (lam1 : ℂ) =
        (((paperEq48Poly n p).eval lam1 : ℝ) : ℂ) := by
      simp only [paperEq48Poly, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sub,
        Polynomial.map_add, Polynomial.map_C, Polynomial.map_X, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_C,
        Polynomial.eval_X, Complex.coe_algebraMap]
      push_cast; rfl
    rw [← heq, hmap_eval] at htrue_zero
    exact h1 (Complex.ofReal_eq_zero.mp htrue_zero)
  exact ⟨h1, h2, h3⟩

/-- **Independent Repair `s001` (corrected characteristic polynomial for Sec. 4 Eq. (48))**:
The true factorized characteristic polynomial of `ρ_{W_AB}^{Γ_B}` pairs the off-diagonal block
entries `±p/2` with `c_{N/2, N/2} = c_{N/2+1, N/2+1} = (1 - p)/2^n` (NOT `c₁₁, c_{NN}`),
yielding `(X - c₁₁)² (X - c₂₂)^(2^n - 4) (X² - 2 c₂₂ X + c₂₂² - (p/2)²)` whose roots are
precisely Eqs. (49)–(51). -/
theorem repair_s001_true_charpoly (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let c11 : ℂ := ((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ))
    let c22 : ℂ := (((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ)
    let lam1 : ℂ := ((((1 - p) / (2 : ℝ) ^ n - p / 2 : ℝ) : ℂ))
    (PartialTranspose (nWernerState n hn p hp0 hp1).m).charpoly =
      (Polynomial.X - Polynomial.C c11) ^ 2 *
      (Polynomial.X - Polynomial.C c22) ^ (2 ^ n - 4) *
      (Polynomial.X ^ 2 - Polynomial.C (2 * c22) * Polynomial.X +
        Polynomial.C (c22 ^ 2 - (((p / 2 : ℝ) : ℂ)) ^ 2)) ∧
    (PartialTranspose (nWernerState n hn p hp0 hp1).m).charpoly =
      (Polynomial.X - Polynomial.C lam1) *
      (Polynomial.X - Polynomial.C c11) ^ 3 *
      (Polynomial.X - Polynomial.C c22) ^ (2 ^ n - 4) := by
  intro c11 c22 lam1
  have ha_ne := aZero_ne_aOne hn
  have hne : (aZero n, (1 : Fin 2)) ≠ (aOne n, (0 : Fin 2)) :=
    fun h => ha_ne (congrArg Prod.fst h)
  let U := nWernerPTUnitary n hn
  have hU : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hcp : (PartialTranspose (nWernerState n hn p hp0 hp1).m).charpoly =
      ∏ x : Fin (2 ^ (n - 1)) × Fin 2, (Polynomial.X - Polynomial.C (nWernerPTEig n p x : ℂ)) := by
    have hsim : (PartialTranspose (nWernerState n hn p hp0 hp1).m).charpoly =
        (U.val * PartialTranspose (nWernerState n hn p hp0 hp1).m * U.valᴴ).charpoly := by
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hU, Matrix.one_mul]
    rw [hsim, nWerner_pt_uConj_hadamard n hn p hp0 hp1, Matrix.charpoly_diagonal]
  -- Split the product over the 4 distinct corner/block indices and the remaining `2^n - 4` indices.
  let p1 : Fin (2 ^ (n - 1)) × Fin 2 := (aOne n, (0 : Fin 2))
  let p2 : Fin (2 ^ (n - 1)) × Fin 2 := (aZero n, (0 : Fin 2))
  let p3 : Fin (2 ^ (n - 1)) × Fin 2 := (aOne n, (1 : Fin 2))
  let p4 : Fin (2 ^ (n - 1)) × Fin 2 := (aZero n, (1 : Fin 2))
  let S : Finset (Fin (2 ^ (n - 1)) × Fin 2) := {p1, p2, p3, p4}
  have hp12 : p1 ≠ p2 := fun h => ha_ne.symm (congrArg Prod.fst h)
  have hp13 : p1 ≠ p3 := by simp [p1, p3]
  have hp14 : p1 ≠ p4 := hne.symm
  have hp23 : p2 ≠ p3 := fun h => ha_ne (congrArg Prod.fst h)
  have hp24 : p2 ≠ p4 := by simp [p2, p4]
  have hp34 : p3 ≠ p4 := fun h => ha_ne.symm (congrArg Prod.fst h)
  have hcardS : S.card = 4 := by
    simp [S, hp12, hp13, hp14, hp23, hp24, hp34]
  have hcardU : (Finset.univ : Finset (Fin (2 ^ (n - 1)) × Fin 2)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact two_pow_pred_mul_two hn
  have hfact : (PartialTranspose (nWernerState n hn p hp0 hp1).m).charpoly =
      (Polynomial.X - Polynomial.C lam1) *
      (Polynomial.X - Polynomial.C c11) ^ 3 *
      (Polynomial.X - Polynomial.C c22) ^ (2 ^ n - 4) := by
    rw [hcp, ← Finset.prod_sdiff (Finset.subset_univ S)]
    have hprodS : ∏ x ∈ S, (Polynomial.X - Polynomial.C (nWernerPTEig n p x : ℂ)) =
        (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C c11) ^ 3 := by
      have hmem1 : p1 ∉ ({p2, p3, p4} : Finset _) := by simp [hp12, hp13, hp14]
      have hmem2 : p2 ∉ ({p3, p4} : Finset _) := by simp [hp23, hp24]
      have hmem3 : p3 ∉ ({p4} : Finset _) := by simp [hp34]
      rw [show S = insert p1 (insert p2 (insert p3 {p4})) from rfl,
        Finset.prod_insert hmem1, Finset.prod_insert hmem2, Finset.prod_insert hmem3,
        Finset.prod_singleton]
      have hv1 : (nWernerPTEig n p p1 : ℂ) = lam1 := by simp [nWernerPTEig, p1, lam1]
      have hv2 : (nWernerPTEig n p p2 : ℂ) = c11 := by simp [nWernerPTEig, p2, ha_ne, c11]
      have hv3 : (nWernerPTEig n p p3 : ℂ) = c11 := by simp [nWernerPTEig, p3, c11]
      have hv4 : (nWernerPTEig n p p4 : ℂ) = c11 := by simp [nWernerPTEig, p4, ha_ne, c11]
      rw [hv1, hv2, hv3, hv4]
      ring
    have hprodR : ∏ x ∈ Finset.univ \ S, (Polynomial.X - Polynomial.C (nWernerPTEig n p x : ℂ)) =
        (Polynomial.X - Polynomial.C c22) ^ (2 ^ n - 4) := by
      have hcongr : ∏ x ∈ Finset.univ \ S, (Polynomial.X - Polynomial.C (nWernerPTEig n p x : ℂ)) =
          ∏ _x ∈ Finset.univ \ S, (Polynomial.X - Polynomial.C c22) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        have hnotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotS
        simp [nWernerPTEig, hnotS.1, hnotS.2.1, hnotS.2.2.1, hnotS.2.2.2, p1, p2, p3, p4, c22]
      rw [hcongr, Finset.prod_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), hcardU, hcardS]
    rw [hprodS, hprodR]
    ring
  refine ⟨?_, hfact⟩
  rw [hfact]
  have hquad : (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C c11) =
      Polynomial.X ^ 2 - Polynomial.C (2 * c22) * Polynomial.X +
        Polynomial.C (c22 ^ 2 - (((p / 2 : ℝ) : ℂ)) ^ 2) := by
    have hsum : lam1 + c11 = 2 * c22 := by dsimp only [lam1, c11, c22]; push_cast; ring
    have hmul : lam1 * c11 = c22 ^ 2 - (((p / 2 : ℝ) : ℂ)) ^ 2 := by
      dsimp only [lam1, c11, c22]; push_cast; ring
    calc
      (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C c11)
        = Polynomial.X ^ 2 - Polynomial.C (lam1 + c11) * Polynomial.X +
            Polynomial.C (lam1 * c11) := by
          simp only [map_add, map_mul]; ring
      _ = Polynomial.X ^ 2 - Polynomial.C (2 * c22) * Polynomial.X +
            Polynomial.C (c22 ^ 2 - (((p / 2 : ℝ) : ℂ)) ^ 2) := by rw [hsum, hmul]
  calc
    (Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C c11) ^ 3 *
        (Polynomial.X - Polynomial.C c22) ^ (2 ^ n - 4)
      = (Polynomial.X - Polynomial.C c11) ^ 2 * (Polynomial.X - Polynomial.C c22) ^ (2 ^ n - 4) *
          ((Polynomial.X - Polynomial.C lam1) * (Polynomial.X - Polynomial.C c11)) := by ring
    _ = _ := by rw [hquad]

/-! ## Section 3: PPT threshold and full `IsSeparable` equivalence (Eqs. (52)–(53)) -/

/-- Exact negativity criterion Eq. (52)–(53):
`(1 - p) / 2^n - p / 2 < 0 ↔ 1 / (1 + 2^(n-1)) < p`. -/
theorem nWerner_pt_neg_eig_iff (n : ℕ) (hn : 2 ≤ n) (p : ℝ) :
    (1 - p) / (2 : ℝ) ^ n - p / 2 < 0 ↔ 1 / (1 + (2 : ℝ) ^ (n - 1)) < p := by
  have hL : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have h1L : (0 : ℝ) < 1 + (2 : ℝ) ^ (n - 1) := by positivity
  have h2n : (2 : ℝ) ^ n = (2 : ℝ) ^ (n - 1) * 2 := (two_pow_pred_mul_two_real hn).symm
  rw [div_lt_iff₀ h1L, h2n]
  have hmul : (1 - p) / ((2 : ℝ) ^ (n - 1) * 2) - p / 2 =
      (1 - p * (1 + (2 : ℝ) ^ (n - 1))) / ((2 : ℝ) ^ (n - 1) * 2) := by
    field_simp; ring
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) * 2 := by positivity
  rw [hmul, div_lt_iff₀ hpos, zero_mul]
  constructor
  · intro h; linarith
  · intro h; linarith

/-- PPT characterization of the `n`-qubit Werner state (Eqs. (52)–(53)):
`PartialTranspose ρ.m` is positive semidefinite iff `p ≤ 1 / (1 + 2^(n-1))`. -/
theorem nWerner_pt_posSemidef_iff (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (PartialTranspose (nWernerState n hn p hp0 hp1).m).PosSemidef ↔
      p ≤ 1 / (1 + (2 : ℝ) ^ (n - 1)) := by
  let U := nWernerPTUnitary n hn
  have hU1 : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
  have hpsd_iff : (PartialTranspose (nWernerState n hn p hp0 hp1).m).PosSemidef ↔
      (Matrix.diagonal (fun x => (nWernerPTEig n p x : ℂ))).PosSemidef := by
    constructor
    · intro h
      rw [← nWerner_pt_uConj_hadamard n hn p hp0 hp1]
      exact h.mul_mul_conjTranspose_same U.val
    · intro h
      have hback : PartialTranspose (nWernerState n hn p hp0 hp1).m =
          U.valᴴ * (U.val * PartialTranspose (nWernerState n hn p hp0 hp1).m * U.valᴴ) * U.val := by
        calc
          PartialTranspose (nWernerState n hn p hp0 hp1).m
            = (U.valᴴ * U.val) * PartialTranspose (nWernerState n hn p hp0 hp1).m * (U.valᴴ * U.val) := by
                rw [hU1, Matrix.one_mul, Matrix.mul_one]
          _ = _ := by simp only [Matrix.mul_assoc]
      rw [hback, nWerner_pt_uConj_hadamard n hn p hp0 hp1]
      simpa [Matrix.conjTranspose_conjTranspose] using h.mul_mul_conjTranspose_same U.valᴴ
  rw [hpsd_iff, Matrix.posSemidef_diagonal_iff]
  have hnonneg_iff : (∀ x, (0 : ℂ) ≤ (nWernerPTEig n p x : ℂ)) ↔
      0 ≤ (1 - p) / (2 : ℝ) ^ n - p / 2 := by
    constructor
    · intro h
      have h0 := h (aOne n, (0 : Fin 2))
      simp only [nWernerPTEig, ↓reduceIte] at h0
      exact (RCLike.ofReal_nonneg (K := ℂ)).mp h0
    · intro h x
      rw [← Complex.ofReal_zero]
      have hreal : 0 ≤ nWernerPTEig n p x := by
        unfold nWernerPTEig
        have hbase : 0 ≤ (1 - p) / (2 : ℝ) ^ n := div_nonneg (sub_nonneg.mpr hp1) (by positivity)
        split_ifs
        · exact h
        · linarith
        · exact hbase
      simpa [Complex.le_def] using hreal
  rw [hnonneg_iff, ← not_lt, ← not_lt]
  exact not_congr (nWerner_pt_neg_eig_iff n hn p)

/-- **Full separability equivalence across the `1 : (n - 1)` bipartition (strengthening Eqs. (52)–(53))**:
`nWernerState n hn p hp0 hp1` is separable (`Qatlib.Foundations.PPTMatrix.OperatorCones.IsSeparable`)
if and only if `p ≤ 1 / (1 + 2^(n - 1))`.
- Necessity (`⇒`): Peres PPT criterion (`IsSeparable X → (PartialTranspose X).PosSemidef`).
- Sufficiency (`⇐`): explicit 7-term PSD tensor-product decomposition. -/
theorem nWerner_separable_iff (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    IsSeparable (nWernerState n hn p hp0 hp1).m ↔ p ≤ 1 / (1 + (2 : ℝ) ^ (n - 1)) := by
  constructor
  · -- Peres PPT necessity
    rintro ⟨N, A, B, hA, hB, hsum⟩
    rw [← nWerner_pt_posSemidef_iff n hn p hp0 hp1]
    have hpt_sum : PartialTranspose (nWernerState n hn p hp0 hp1).m =
        ∑ k : Fin N, A k ⊗ₖ (B k)ᵀ := by
      rw [hsum]
      ext x y
      simp only [PartialTranspose, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
        Matrix.transpose_apply]
    rw [hpt_sum]
    have hsum_psd : ∀ (s : Finset (Fin N)),
        (∑ k ∈ s, A k ⊗ₖ (B k)ᵀ).PosSemidef := by
      intro s
      refine Finset.induction_on s ?_ ?_
      · simp [Matrix.PosSemidef.zero]
      · intro k s' hk ih
        rw [Finset.sum_insert hk]
        exact ((hA k).kronecker (hB k).transpose).add ih
    exact hsum_psd Finset.univ
  · -- Sufficiency via explicit 7-term PSD tensor-product decomposition
    intro hp_le
    have hc_nn : 0 ≤ (1 - p) / (2 : ℝ) ^ n - p / 2 := by
      rw [← not_lt]
      exact fun hlt => not_lt_of_ge hp_le ((nWerner_pt_neg_eig_iff n hn p).mp hlt)
    have hd_nn : 0 ≤ (1 - p) / (2 : ℝ) ^ n := div_nonneg (sub_nonneg.mpr hp1) (by positivity)
    have ha_ne := aZero_ne_aOne hn
    -- Helper vectors on `A = Fin (2^(n-1))` and `B = Fin 2`
    let vA : Fin 6 → Fin (2 ^ (n - 1)) → ℂ := fun k a =>
      match k with
      | ⟨0, _⟩ => if a = aZero n then 1 else if a = aOne n then 1 else 0
      | ⟨1, _⟩ => if a = aZero n then 1 else if a = aOne n then -1 else 0
      | ⟨2, _⟩ => if a = aZero n then 1 else if a = aOne n then Complex.I else 0
      | ⟨3, _⟩ => if a = aZero n then 1 else if a = aOne n then -Complex.I else 0
      | ⟨4, _⟩ => if a = aZero n then 1 else 0
      | ⟨5, _⟩ => if a = aOne n then 1 else 0
    let vB : Fin 6 → Fin 2 → ℂ := fun k b =>
      match k with
      | ⟨0, _⟩ => if b = 0 then 1 else 1
      | ⟨1, _⟩ => if b = 0 then 1 else -1
      | ⟨2, _⟩ => if b = 0 then 1 else -Complex.I
      | ⟨3, _⟩ => if b = 0 then 1 else Complex.I
      | ⟨4, _⟩ => if b = 0 then 1 else 0
      | ⟨5, _⟩ => if b = 1 then 1 else 0
    let w : Fin 6 → ℝ := fun k =>
      match k with
      | ⟨0, _⟩ => p / 8
      | ⟨1, _⟩ => p / 8
      | ⟨2, _⟩ => p / 8
      | ⟨3, _⟩ => p / 8
      | ⟨4, _⟩ => p / 2
      | ⟨5, _⟩ => p / 2
    let diagA : Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℂ :=
      Matrix.diagonal fun a =>
        if a = aZero n ∨ a = aOne n then
          ((((1 - p) / (2 : ℝ) ^ n - p / 2 : ℝ) : ℂ))
        else
          (((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ)
    let A : Fin 7 → Matrix (Fin (2 ^ (n - 1))) (Fin (2 ^ (n - 1))) ℂ := fun k =>
      if h : k.val < 6 then
        (w ⟨k.val, h⟩ : ℝ) • Matrix.vecMulVec (vA ⟨k.val, h⟩) (star (vA ⟨k.val, h⟩))
      else diagA
    let B : Fin 7 → Matrix (Fin 2) (Fin 2) ℂ := fun k =>
      if h : k.val < 6 then
        Matrix.vecMulVec (vB ⟨k.val, h⟩) (star (vB ⟨k.val, h⟩))
      else (1 : Matrix (Fin 2) (Fin 2) ℂ)
    refine ⟨7, A, B, ?_, ?_, ?_⟩
    · intro k
      dsimp only [A]
      split_ifs with hk
      · have hw_nn : 0 ≤ w ⟨k.val, hk⟩ := by
          rcases k with ⟨kv, _⟩
          interval_cases kv <;> dsimp only [w] <;> linarith
        exact (Matrix.posSemidef_vecMulVec_self_star _).smul hw_nn
      · rw [Matrix.posSemidef_diagonal_iff]
        intro a
        have hreal : 0 ≤ (if a = aZero n ∨ a = aOne n then (1 - p) / (2 : ℝ) ^ n - p / 2
            else (1 - p) / (2 : ℝ) ^ n) := by split_ifs <;> assumption
        have hcoe : (if a = aZero n ∨ a = aOne n then (((1 - p) / (2 : ℝ) ^ n - p / 2 : ℝ) : ℂ)
            else (((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ)) =
            (((if a = aZero n ∨ a = aOne n then (1 - p) / (2 : ℝ) ^ n - p / 2
              else (1 - p) / (2 : ℝ) ^ n) : ℝ) : ℂ) := by split_ifs <;> rfl
        rw [hcoe]
        simpa [Complex.le_def] using hreal
    · intro k
      dsimp only [B]
      split_ifs with hk
      · exact Matrix.posSemidef_vecMulVec_self_star _
      · exact Matrix.PosSemidef.one
    · rw [nWernerState_m_eq_block n hn p hp0 hp1]
      ext ⟨xa, xb⟩ ⟨ya, yb⟩
      rw [Matrix.sum_apply, Fin.sum_univ_seven]
      simp only [A, B, Matrix.kroneckerMap_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
        Pi.star_apply, Complex.real_smul, diagA, Matrix.diagonal_apply, Matrix.one_apply,
        Fin.val_zero, Fin.val_one, Fin.val_two, show (3 : Fin 7).val = 3 from rfl,
        show (4 : Fin 7).val = 4 from rfl, show (5 : Fin 7).val = 5 from rfl,
        show (6 : Fin 7).val = 6 from rfl, Nat.reduceLT, lt_irrefl, ↓reduceDIte, w, vA, vB]
      by_cases hxa0 : xa = aZero n
      · subst hxa0
        by_cases hya0 : ya = aZero n
        · subst hya0
          fin_cases xb <;> fin_cases yb <;> (simp [twoPointBlockMat, ha_ne]; try ring_nf)
        · by_cases hya1 : ya = aOne n
          · subst hya1
            fin_cases xb <;> fin_cases yb <;>
              (simp [twoPointBlockMat, ha_ne, ha_ne.symm]; (try ring_nf); (try simp only [Complex.I_sq]); (try ring))
          · fin_cases xb <;> fin_cases yb <;>
              simp [twoPointBlockMat, hya0, hya1, Ne.symm hya0]
      · by_cases hxa1 : xa = aOne n
        · subst hxa1
          by_cases hya0 : ya = aZero n
          · subst hya0
            fin_cases xb <;> fin_cases yb <;>
              (simp [twoPointBlockMat, ha_ne, ha_ne.symm]; (try ring_nf); (try simp only [Complex.I_sq]); (try ring))
          · by_cases hya1 : ya = aOne n
            · subst hya1
              fin_cases xb <;> fin_cases yb <;> (simp [twoPointBlockMat, ha_ne.symm]; try ring_nf)
            · fin_cases xb <;> fin_cases yb <;>
                simp [twoPointBlockMat, hya0, hya1, Ne.symm hya1]
        · by_cases hxy : xa = ya
          · subst hxy
            fin_cases xb <;> fin_cases yb <;>
              simp [twoPointBlockMat, hxa0, hxa1]
          · fin_cases xb <;> fin_cases yb <;>
              simp [twoPointBlockMat, hxa0, hxa1, hxy]

/-! ## Section 4: Exact trace norm, negativity, logarithmic negativity, and limits (Eqs. (54)–(61)) -/

/-- Exact closed-form logarithmic negativity `N_L(n, p)` in bits (Eqs. (56)–(58)). -/
def nWernerLogNegFormula (n : ℕ) (p : ℝ) : ℝ :=
  if p ≤ 1 / (1 + (2 : ℝ) ^ (n - 1)) then 0
  else Real.logb 2 ((((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1))

/-- Logarithmic negativity `N_L(ρ) := log₂ ‖ρ^{Γ_B}‖₁` of a bipartite state `ρ` (Eq. (56)). -/
def logNegativity {D E : ℕ} (ρ : MState (Fin D × Fin E)) : ℝ :=
  Real.logb 2 (PartialTranspose ρ.m).traceNorm

/-- Helper: trace norm of a real diagonal matrix is the sum of absolute values of its diagonal
entries. -/
private lemma traceNorm_diagonal_real {ι : Type*} [Fintype ι] [DecidableEq ι] (d : ι → ℝ) :
    (Matrix.diagonal (fun i => (d i : ℂ))).traceNorm = ∑ i, |d i| := by
  unfold Matrix.traceNorm
  have hmul : (Matrix.diagonal (fun i => (d i : ℂ)))ᴴ * Matrix.diagonal (fun i => (d i : ℂ)) =
      Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ)) := by
    rw [Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    ext i j
    simp [Matrix.diagonal_apply, sq]
  rw [hmul]
  have hpsd : (Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ))).PosSemidef := by
    rw [Matrix.posSemidef_diagonal_iff]
    intro i; exact (RCLike.ofReal_nonneg (K := ℂ)).mpr (sq_nonneg (d i))
  open MatrixOrder in
  have hsqrt : CFC.sqrt (Matrix.diagonal (fun i => ((d i ^ 2 : ℝ) : ℂ))) =
      Matrix.diagonal (fun i => (((|d i| : ℝ) : ℂ))) := by
    have hnn_diag : (0 : Matrix ι ι ℂ) ≤ Matrix.diagonal (fun i => (((|d i| : ℝ) : ℂ))) := by
      rw [Matrix.nonneg_iff_posSemidef, Matrix.posSemidef_diagonal_iff]
      intro i; simp [Complex.le_def]
    apply (CFC.sqrt_eq_iff _ _ hpsd.nonneg hnn_diag).mpr
    rw [Matrix.diagonal_mul_diagonal]
    ext i j
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply, ↓reduceIte]
      norm_cast
      rw [← sq, sq_abs]
    · simp [hij]
  rw [hsqrt, Matrix.trace_diagonal]
  simp

/-- **Exact trace norm Eq. (57) and logarithmic negativity Eq. (58)** of the generalized `n`-qubit
Werner state, together with the identity `‖ρ^{Γ_B}‖₁ = 1 + 2 · negativity(ρ)`. -/
theorem nWerner_traceNorm_and_logNegativity (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let ρ := nWernerState n hn p hp0 hp1
    (PartialTranspose ρ.m).traceNorm =
      (if p ≤ 1 / (1 + (2 : ℝ) ^ (n - 1)) then 1
       else (((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1)) ∧
    logNegativity ρ = nWernerLogNegFormula n p ∧
    (PartialTranspose ρ.m).traceNorm = 1 + 2 * negativity ρ.m ρ.M.2 := by
  intro ρ
  have ha_ne := aZero_ne_aOne hn
  have hne : (aZero n, (1 : Fin 2)) ≠ (aOne n, (0 : Fin 2)) :=
    fun h => ha_ne (congrArg Prod.fst h)
  have htn_diag : (PartialTranspose ρ.m).traceNorm =
      ∑ x : Fin (2 ^ (n - 1)) × Fin 2, |nWernerPTEig n p x| := by
    have hu_iso : @Matrix.Isometry (Fin (2 ^ (n - 1)) × Fin 2) (Fin (2 ^ (n - 1)) × Fin 2) ℂ
        _ (fun a b => Classical.propDecidable (a = b)) _ _ (nWernerPTUnitary n hn).val := by
      have hU : (nWernerPTUnitary n hn).valᴴ * (nWernerPTUnitary n hn).val = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (nWernerPTUnitary n hn).property
      ext i j
      have hij := congrArg (fun M : Matrix _ _ ℂ => M i j) hU
      by_cases hij_eq : i = j
      · subst j
        simpa [Matrix.Isometry, Matrix.one_apply] using hij
      · simpa [Matrix.Isometry, Matrix.one_apply, hij_eq] using hij
    have hconj : ((nWernerPTUnitary n hn).val * PartialTranspose ρ.m * (nWernerPTUnitary n hn).valᴴ).traceNorm =
        (PartialTranspose ρ.m).traceNorm := by
      rw [Matrix.traceNorm_isometry_right hu_iso, Matrix.traceNorm_isometry_left hu_iso]
    have hdiag := nWerner_pt_uConj_hadamard n hn p hp0 hp1
    rw [← hconj, hdiag, traceNorm_diagonal_real]
  -- Evaluate the sum of `nWernerPTEig n p x` (= 1) and the sum of `|nWernerPTEig n p x|`.
  let p1 : Fin (2 ^ (n - 1)) × Fin 2 := (aOne n, (0 : Fin 2))
  let p2 : Fin (2 ^ (n - 1)) × Fin 2 := (aZero n, (0 : Fin 2))
  let p3 : Fin (2 ^ (n - 1)) × Fin 2 := (aOne n, (1 : Fin 2))
  let p4 : Fin (2 ^ (n - 1)) × Fin 2 := (aZero n, (1 : Fin 2))
  let S : Finset (Fin (2 ^ (n - 1)) × Fin 2) := {p1, p2, p3, p4}
  have hp12 : p1 ≠ p2 := fun h => ha_ne.symm (congrArg Prod.fst h)
  have hp13 : p1 ≠ p3 := by simp [p1, p3]
  have hp14 : p1 ≠ p4 := hne.symm
  have hp23 : p2 ≠ p3 := fun h => ha_ne (congrArg Prod.fst h)
  have hp24 : p2 ≠ p4 := by simp [p2, p4]
  have hp34 : p3 ≠ p4 := fun h => ha_ne.symm (congrArg Prod.fst h)
  have hcardS : S.card = 4 := by simp [S, hp12, hp13, hp14, hp23, hp24, hp34]
  have hcardU : (Finset.univ : Finset (Fin (2 ^ (n - 1)) × Fin 2)).card = 2 ^ n := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact two_pow_pred_mul_two hn
  have h2n_ge4 : 4 ≤ 2 ^ n := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ n := Nat.pow_le_pow_right (by norm_num) hn
  have hsum_abs : ∑ x : Fin (2 ^ (n - 1)) × Fin 2, |nWernerPTEig n p x| =
      |(1 - p) / (2 : ℝ) ^ n - p / 2| + 3 * ((1 - p) / (2 : ℝ) ^ n + p / 2) +
        ((2 : ℝ) ^ n - 4) * ((1 - p) / (2 : ℝ) ^ n) := by
    have hbase_nn : 0 ≤ (1 - p) / (2 : ℝ) ^ n := div_nonneg (sub_nonneg.mpr hp1) (by positivity)
    have hplus_nn : 0 ≤ (1 - p) / (2 : ℝ) ^ n + p / 2 := by linarith
    rw [← Finset.sum_sdiff (Finset.subset_univ S)]
    have hS : ∑ x ∈ S, |nWernerPTEig n p x| =
        |(1 - p) / (2 : ℝ) ^ n - p / 2| + 3 * ((1 - p) / (2 : ℝ) ^ n + p / 2) := by
      have hmem1 : p1 ∉ ({p2, p3, p4} : Finset _) := by simp [hp12, hp13, hp14]
      have hmem2 : p2 ∉ ({p3, p4} : Finset _) := by simp [hp23, hp24]
      have hmem3 : p3 ∉ ({p4} : Finset _) := by simp [hp34]
      rw [show S = insert p1 (insert p2 (insert p3 {p4})) from rfl,
        Finset.sum_insert hmem1, Finset.sum_insert hmem2, Finset.sum_insert hmem3,
        Finset.sum_singleton]
      have hv1 : nWernerPTEig n p p1 = (1 - p) / (2 : ℝ) ^ n - p / 2 := by simp [nWernerPTEig, p1]
      have hv2 : nWernerPTEig n p p2 = (1 - p) / (2 : ℝ) ^ n + p / 2 := by
        simp [nWernerPTEig, p2, ha_ne]
      have hv3 : nWernerPTEig n p p3 = (1 - p) / (2 : ℝ) ^ n + p / 2 := by
        simp [nWernerPTEig, p3]
      have hv4 : nWernerPTEig n p p4 = (1 - p) / (2 : ℝ) ^ n + p / 2 := by
        simp [nWernerPTEig, p4, ha_ne]
      rw [hv1, hv2, hv3, hv4, abs_of_nonneg hplus_nn]
      ring
    have hR : ∑ x ∈ Finset.univ \ S, |nWernerPTEig n p x| =
        ((2 : ℝ) ^ n - 4) * ((1 - p) / (2 : ℝ) ^ n) := by
      have hcongr : ∑ x ∈ Finset.univ \ S, |nWernerPTEig n p x| =
          ∑ _x ∈ Finset.univ \ S, ((1 - p) / (2 : ℝ) ^ n) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hnotS : x ∉ S := (Finset.mem_sdiff.mp hx).2
        simp only [S, Finset.mem_insert, Finset.mem_singleton, not_or] at hnotS
        have hv : nWernerPTEig n p x = (1 - p) / (2 : ℝ) ^ n := by
          simp [nWernerPTEig, hnotS.1, hnotS.2.1, hnotS.2.2.1, hnotS.2.2.2, p1, p2, p3, p4]
        rw [hv, abs_of_nonneg hbase_nn]
      rw [hcongr, Finset.sum_const, Finset.card_sdiff_of_subset (Finset.subset_univ S), hcardU, hcardS,
        nsmul_eq_mul, Nat.cast_sub h2n_ge4]
      push_cast; rfl
    rw [hS, hR]; ring
  have h2pow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := two_pow_pred_mul_two_real hn
  have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have htn_eq : (PartialTranspose ρ.m).traceNorm =
      if p ≤ 1 / (1 + (2 : ℝ) ^ (n - 1)) then 1
      else (((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1) := by
    rw [htn_diag, hsum_abs]
    split_ifs with hle
    · have hnn : 0 ≤ (1 - p) / (2 : ℝ) ^ n - p / 2 := by
        rw [← not_lt]
        exact fun hlt => not_lt_of_ge hle ((nWerner_pt_neg_eig_iff n hn p).mp hlt)
      rw [abs_of_nonneg hnn]
      field_simp
      ring
    · have hlt : (1 - p) / (2 : ℝ) ^ n - p / 2 < 0 :=
        (nWerner_pt_neg_eig_iff n hn p).mpr (lt_of_not_ge hle)
      rw [abs_of_neg hlt, ← h2pow]
      field_simp [hL_pos.ne']
      ring
  have hNL_eq : logNegativity ρ = nWernerLogNegFormula n p := by
    unfold logNegativity nWernerLogNegFormula
    rw [htn_eq]
    split_ifs <;> simp [Real.logb_one]
  -- Link to `Qatlib.Concepts.Entanglement.Separability.negativity`:
  -- `∑ |λ_j| = ∑ λ_j + 2 * ∑ max (-λ_j) 0 = 1 + 2 * negativity ρ.m ρ.M.2`.
  have hneg_link : (PartialTranspose ρ.m).traceNorm = 1 + 2 * negativity ρ.m ρ.M.2 := by
    have hH : (PartialTranspose ρ.m).IsHermitian := partialTranspose_hermitian ρ.M.2
    have htr1 : ∑ j : Fin (2 ^ (n - 1)) × Fin 2, hH.eigenvalues j = 1 := by
      have htr_ev := hH.trace_eq_sum_eigenvalues
      have hpt_tr : (PartialTranspose ρ.m).trace = ρ.m.trace := by
        simp [Matrix.trace, Matrix.diag, PartialTranspose]
      have hrho_tr : ρ.m.trace.re = 1 :=
        (HermitianMat.trace_eq_re_trace ρ.M).symm.trans ρ.tr
      have hre := congrArg Complex.re htr_ev
      rw [hpt_tr, hrho_tr] at hre
      simpa using hre.symm
    have hspec_tn : (PartialTranspose ρ.m).traceNorm = ∑ j, |hH.eigenvalues j| := by
      have hspec : PartialTranspose ρ.m =
          hH.eigenvectorUnitary.val *
            Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
            hH.eigenvectorUnitary.valᴴ := by
        simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Function.comp_def] using
          hH.spectral_theorem
      have hu_iso : @Matrix.Isometry (Fin (2 ^ (n - 1)) × Fin 2) (Fin (2 ^ (n - 1)) × Fin 2) ℂ
          _ (fun a b => Classical.propDecidable (a = b)) _ _ hH.eigenvectorUnitary.val := by
        have hU : hH.eigenvectorUnitary.valᴴ * hH.eigenvectorUnitary.val = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff'.mp hH.eigenvectorUnitary.property
        ext i j
        have hij := congrArg (fun M : Matrix _ _ ℂ => M i j) hU
        by_cases hij_eq : i = j
        · subst j; simpa [Matrix.Isometry, Matrix.one_apply] using hij
        · simpa [Matrix.Isometry, Matrix.one_apply, hij_eq] using hij
      calc
        (PartialTranspose ρ.m).traceNorm
          = (hH.eigenvectorUnitary.val * Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ)) *
              hH.eigenvectorUnitary.valᴴ).traceNorm := congrArg Matrix.traceNorm hspec
        _ = (Matrix.diagonal (fun i => (hH.eigenvalues i : ℂ))).traceNorm := by
              rw [Matrix.traceNorm_isometry_right hu_iso, Matrix.traceNorm_isometry_left hu_iso]
        _ = ∑ j, |hH.eigenvalues j| := traceNorm_diagonal_real hH.eigenvalues
    have hsplit : ∀ r : ℝ, |r| = r + 2 * max (-r) 0 := by
      intro r
      rcases le_total 0 r with hr | hr
      · rw [abs_of_nonneg hr, max_eq_right (by linarith)]; ring
      · rw [abs_of_nonpos hr, max_eq_left (by linarith)]; ring
    have heq_neg : negativity ρ.m ρ.M.2 = ∑ j, max (-(hH.eigenvalues j)) 0 := rfl
    rw [heq_neg, hspec_tn]
    simp_rw [hsplit]
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, htr1]
  exact ⟨htn_eq, hNL_eq, hneg_link⟩

/-- Non-uniform threshold shift (p. 11) and monotonicity of `N_L(n, p)` with respect to `n`:
for every `k ≥ 2`, the entanglement onset threshold shifts by
`1/(1 + 2^(k-1)) - 1/(1 + 2^k) = 2^(k-1) / ((1 + 2^(k-1)) (1 + 2^k)) > 0`,
and `N_L(n, p) ≤ N_L(n + 1, p)` for all `p ∈ [0, 1]` (strictly increasing whenever
`p > 1/(1 + 2^n)` and `p < 1`). -/
theorem nWerner_logNegativity_mono_n (n : ℕ) (hn : 2 ≤ n) :
    1 / (1 + (2 : ℝ) ^ (n - 1)) - 1 / (1 + (2 : ℝ) ^ n) =
      (2 : ℝ) ^ (n - 1) / ((1 + (2 : ℝ) ^ (n - 1)) * (1 + (2 : ℝ) ^ n)) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, nWernerLogNegFormula n p ≤ nWernerLogNegFormula (n + 1) p) ∧
    (∀ p ∈ Set.Ioo (1 / (1 + (2 : ℝ) ^ n)) 1,
      nWernerLogNegFormula n p < nWernerLogNegFormula (n + 1) p) := by
  have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2pow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := two_pow_pred_mul_two_real hn
  have hshift : 1 / (1 + (2 : ℝ) ^ (n - 1)) - 1 / (1 + (2 : ℝ) ^ n) =
      (2 : ℝ) ^ (n - 1) / ((1 + (2 : ℝ) ^ (n - 1)) * (1 + (2 : ℝ) ^ n)) := by
    have h1 : (0 : ℝ) < 1 + (2 : ℝ) ^ (n - 1) := by positivity
    have h2 : (0 : ℝ) < 1 + (2 : ℝ) ^ n := by positivity
    rw [← h2pow]
    field_simp [h1.ne', h2.ne']
    ring
  have hthresh_lt : 1 / (1 + (2 : ℝ) ^ n) < 1 / (1 + (2 : ℝ) ^ (n - 1)) := by
    have hpos : 0 < (2 : ℝ) ^ (n - 1) / ((1 + (2 : ℝ) ^ (n - 1)) * (1 + (2 : ℝ) ^ n)) := by
      positivity
    linarith
  have harg_gt : ∀ p : ℝ, p < 1 →
      (((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1) <
      (((2 : ℝ) ^ n + 1) * p + ((2 : ℝ) ^ n - 1)) / (2 : ℝ) ^ n := by
    intro p hp1
    rw [← h2pow]
    have hdiff :
        (((2 : ℝ) ^ (n - 1) * 2 + 1) * p + ((2 : ℝ) ^ (n - 1) * 2 - 1)) / ((2 : ℝ) ^ (n - 1) * 2) -
        (((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1) =
        (1 - p) / ((2 : ℝ) ^ (n - 1) * 2) := by
      field_simp [hL_pos.ne']
      ring
    have hpos : 0 < (1 - p) / ((2 : ℝ) ^ (n - 1) * 2) := div_pos (sub_pos.mpr hp1) (by positivity)
    linarith
  have harg_gt_one : ∀ (m : ℕ) (p : ℝ), 1 / (1 + (2 : ℝ) ^ m) < p →
      1 < (((2 : ℝ) ^ m + 1) * p + ((2 : ℝ) ^ m - 1)) / (2 : ℝ) ^ m := by
    intro m p hp
    have hm_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
    have h1m : (0 : ℝ) < 1 + (2 : ℝ) ^ m := by positivity
    rw [div_lt_iff₀ h1m] at hp
    rw [lt_div_iff₀ hm_pos]
    linarith
  have hstrict : ∀ p ∈ Set.Ioo (1 / (1 + (2 : ℝ) ^ n)) 1,
      nWernerLogNegFormula n p < nWernerLogNegFormula (n + 1) p := by
    intro p hp
    unfold nWernerLogNegFormula
    have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
    rw [hsub]
    have hnot : ¬(p ≤ 1 / (1 + (2 : ℝ) ^ n)) := not_le.mpr hp.1
    simp only [hnot, ↓reduceIte]
    have hgt1_n1 := harg_gt_one n p hp.1
    split_ifs with hle_n
    · exact Real.logb_pos (by norm_num) hgt1_n1
    · have hgt1_n := harg_gt_one (n - 1) p (lt_of_not_ge hle_n)
      exact Real.logb_lt_logb (by norm_num) (by linarith) (harg_gt p hp.2)
  have hmono : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      nWernerLogNegFormula n p ≤ nWernerLogNegFormula (n + 1) p := by
    intro p hp
    rcases le_or_gt p (1 / (1 + (2 : ℝ) ^ n)) with hle | hgt
    · unfold nWernerLogNegFormula
      have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
      have hle' : p ≤ 1 / (1 + (2 : ℝ) ^ (n - 1)) := le_trans hle hthresh_lt.le
      simp only [hsub, hle, hle', ↓reduceIte, le_rfl]
    · rcases eq_or_lt_of_le hp.2 with rfl | hlt1
      · unfold nWernerLogNegFormula
        have hsub : n + 1 - 1 = n := Nat.add_sub_cancel n 1
        rw [hsub]
        have hn1 : ¬((1 : ℝ) ≤ 1 / (1 + (2 : ℝ) ^ (n - 1))) := by
          rw [not_le, div_lt_one (by positivity)]; linarith [hL_pos]
        have hn2 : ¬((1 : ℝ) ≤ 1 / (1 + (2 : ℝ) ^ n)) := by
          rw [not_le, div_lt_one (by positivity)]; linarith [h2n_pos]
        simp only [hn1, hn2, ↓reduceIte]
        have h1 : (((2 : ℝ) ^ (n - 1) + 1) * 1 + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1) = 2 := by
          field_simp [hL_pos.ne']; ring
        have h2 : (((2 : ℝ) ^ n + 1) * 1 + ((2 : ℝ) ^ n - 1)) / (2 : ℝ) ^ n = 2 := by
          field_simp [h2n_pos.ne']; ring
        rw [h1, h2]
      · exact (hstrict p ⟨hgt, hlt1⟩).le
  exact ⟨hshift, hmono, hstrict⟩

/-- **Thermodynamic limit of logarithmic negativity (Eq. (59), Sec. 4)**:
for every `p ∈ [0, 1]`, `lim_{n → ∞} N_L(n, p) = log₂(1 + p)`. -/
theorem tendsto_nWernerLogNeg_atTop (p : ℝ) (hp0 : 0 ≤ p) :
    Tendsto (fun n : ℕ => nWernerLogNegFormula n p) atTop (nhds (Real.logb 2 (1 + p))) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n _
    unfold nWernerLogNegFormula
    have h0 : (0 : ℝ) ≤ 1 / (1 + (2 : ℝ) ^ (n - 1)) := by positivity
    simp only [h0, ↓reduceIte, add_zero, Real.logb_one]
  · -- For `p > 0`, eventually `1 / (1 + 2^(n-1)) < p`, and the argument converges to `1 + p`.
    have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ (n - 1)) atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
        have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
          (by positivity) (by norm_num)
        exact h.congr fun n => by rw [inv_pow, one_div]
      exact h1.comp (tendsto_sub_atTop_nat 1)
    have hthresh_zero : Tendsto (fun n : ℕ => 1 / (1 + (2 : ℝ) ^ (n - 1))) atTop (nhds 0) := by
      refine squeeze_zero (fun n => by positivity) (fun n => ?_) hinv_zero
      have hpos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
      exact one_div_le_one_div_of_le hpos (by linarith)
    have hev_gt : ∀ᶠ n : ℕ in atTop, 1 / (1 + (2 : ℝ) ^ (n - 1)) < p :=
      hthresh_zero.eventually (gt_mem_nhds hp_pos)
    have harg_lim : Tendsto
        (fun n : ℕ => (((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1))
        atTop (nhds (1 + p)) := by
      have h := tendsto_const_nhds (x := 1 + p) |>.add
        (tendsto_const_nhds (x := p - 1) |>.mul hinv_zero)
      have hlim : Tendsto (fun n : ℕ => (1 + p) + (p - 1) * (1 / (2 : ℝ) ^ (n - 1)))
          atTop (nhds (1 + p)) := by simpa using h
      refine hlim.congr fun n => ?_
      have hL : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
      field_simp [hL.ne']
      ring
    have hlog_lim : Tendsto
        (fun n : ℕ => Real.logb 2
          ((((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1)))
        atTop (nhds (Real.logb 2 (1 + p))) := by
      have hcont : ContinuousAt (Real.logb 2) (1 + p) := by
        unfold Real.logb
        exact (Real.continuousAt_log (by linarith)).div_const (Real.log 2)
      exact hcont.tendsto.comp harg_lim
    refine hlog_lim.congr' ?_
    filter_upwards [hev_gt] with n hn_gt
    unfold nWernerLogNegFormula
    simp only [not_le.mpr hn_gt, ↓reduceIte]

/-! ## Section 5: First derivative (Eqs. (60)–(61)) and Appendix B Strict Concavity (Eqs. (B.1)–(B.4)) -/

/-- The entangled-branch analytic formula `log₂(((2^(n-1) + 1) p + (2^(n-1) - 1)) / 2^(n-1))`
(Eq. (B.1)). -/
def nWernerLogNegBranch (n : ℕ) (p : ℝ) : ℝ :=
  Real.logb 2 ((((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1))

/-- Exact first derivative `∂N_L / ∂p` on `(1/(1+2^(n-1)), 1]` (Eq. (60) / Eq. (B.2)). -/
def nWernerLogNegDeriv (n : ℕ) (p : ℝ) : ℝ :=
  1 / (Real.log 2 * (p + ((2 : ℝ) ^ (n - 1) - 1) / ((2 : ℝ) ^ (n - 1) + 1)))

/-- Exact second derivative `∂²N_L / ∂p²` on `(1/(1+2^(n-1)), 1]` (Eq. (B.3)). -/
def nWernerLogNegSecondDeriv (n : ℕ) (p : ℝ) : ℝ :=
  -(1 / (Real.log 2 * (p + ((2 : ℝ) ^ (n - 1) - 1) / ((2 : ℝ) ^ (n - 1) + 1)) ^ 2))

/-- First derivative Eq. (60) and thermodynamic slope limit Eq. (61):
on `(1/(1+2^(n-1)), ∞)`, `HasDerivAt (nWernerLogNegBranch n) (nWernerLogNegDeriv n p) p`,
and for every `p ≥ 0`, `lim_{n → ∞} nWernerLogNegDeriv n p = 1 / (ln 2 * (1 + p))`. -/
theorem nWernerLogNeg_deriv_and_limit (n : ℕ) (p : ℝ)
    (hp : 1 / (1 + (2 : ℝ) ^ (n - 1)) < p) :
    HasDerivAt (nWernerLogNegBranch n) (nWernerLogNegDeriv n p) p := by
  have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hL1_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) + 1 := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlin_pos : 0 < (((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1) := by
    have hgt : 1 < (((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1) := by
      have h1L : (0 : ℝ) < 1 + (2 : ℝ) ^ (n - 1) := by positivity
      rw [div_lt_iff₀ h1L] at hp
      rw [lt_div_iff₀ hL_pos]
      linarith
    linarith
  have harg : HasDerivAt
      (fun t => (((2 : ℝ) ^ (n - 1) + 1) * t + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1))
      (((2 : ℝ) ^ (n - 1) + 1) / (2 : ℝ) ^ (n - 1)) p := by
    have h1 := ((hasDerivAt_id' p).const_mul ((2 : ℝ) ^ (n - 1) + 1)).add_const ((2 : ℝ) ^ (n - 1) - 1)
    simpa using h1.div_const ((2 : ℝ) ^ (n - 1))
  have hlog := (harg.log hlin_pos.ne').div_const (Real.log 2)
  have hfun : (fun t => Real.log ((((2 : ℝ) ^ (n - 1) + 1) * t + ((2 : ℝ) ^ (n - 1) - 1)) /
      (2 : ℝ) ^ (n - 1)) / Real.log 2) = nWernerLogNegBranch n := by
    ext t; rfl
  rw [hfun] at hlog
  convert hlog using 1
  unfold nWernerLogNegDeriv
  have hdenom_pos : 0 < p + ((2 : ℝ) ^ (n - 1) - 1) / ((2 : ℝ) ^ (n - 1) + 1) := by
    have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast Nat.one_le_pow (n - 1) 2 (by norm_num)
    have hp_pos : 0 < p := lt_trans (by positivity) hp
    have hfrac_nn : 0 ≤ ((2 : ℝ) ^ (n - 1) - 1) / ((2 : ℝ) ^ (n - 1) + 1) :=
      div_nonneg (by linarith) hL1_pos.le
    linarith
  field_simp [hL_pos.ne', hL1_pos.ne', hlog2_pos.ne', hdenom_pos.ne']

/-- **Thermodynamic limit of `∂N_L/∂p` (Eq. (61), Sec. 4)**:
for every `p ≥ 0`, `lim_{n → ∞} (∂N_L / ∂p)(p) = 1 / (ln 2 · (1 + p))`. -/
theorem tendsto_nWernerLogNegDeriv_atTop (p : ℝ) (hp0 : 0 ≤ p) :
    Tendsto (fun n : ℕ => nWernerLogNegDeriv n p) atTop
      (nhds (1 / (Real.log 2 * (1 + p)))) := by
  have hinv_zero : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ (n - 1)) atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
      have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹)
        (by positivity) (by norm_num)
      exact h.congr fun n => by rw [inv_pow, one_div]
    exact h1.comp (tendsto_sub_atTop_nat 1)
  have hfrac : Tendsto (fun n : ℕ => ((2 : ℝ) ^ (n - 1) - 1) / ((2 : ℝ) ^ (n - 1) + 1))
      atTop (nhds 1) := by
    have hnum : Tendsto (fun n : ℕ => 1 - (1 : ℝ) / (2 : ℝ) ^ (n - 1)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hinv_zero
    have hden : Tendsto (fun n : ℕ => 1 + (1 : ℝ) / (2 : ℝ) ^ (n - 1)) atTop (nhds 1) := by
      simpa using (tendsto_const_nhds (x := (1 : ℝ))).add hinv_zero
    have hdiv : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / (2 : ℝ) ^ (n - 1)) /
        (1 + (1 : ℝ) / (2 : ℝ) ^ (n - 1))) atTop (nhds 1) := by
      have h : Tendsto (fun n : ℕ => (1 - (1 : ℝ) / (2 : ℝ) ^ (n - 1)) /
          (1 + (1 : ℝ) / (2 : ℝ) ^ (n - 1))) atTop (nhds (1 / 1)) :=
        hnum.div hden (by norm_num)
      simpa using h
    refine hdiv.congr fun n => ?_
    have hL : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    field_simp [hL.ne']
  have hden_lim : Tendsto
      (fun n : ℕ => Real.log 2 * (p + ((2 : ℝ) ^ (n - 1) - 1) / ((2 : ℝ) ^ (n - 1) + 1)))
      atTop (nhds (Real.log 2 * (1 + p))) := by
    have hsum : Tendsto (fun n : ℕ => p + ((2 : ℝ) ^ (n - 1) - 1) / ((2 : ℝ) ^ (n - 1) + 1))
        atTop (nhds (1 + p)) := by
      simpa [add_comm] using (tendsto_const_nhds (x := p)).add hfrac
    exact (tendsto_const_nhds (x := Real.log 2)).mul hsum
  have hne : Real.log 2 * (1 + p) ≠ 0 := by
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    positivity
  have hres := (tendsto_const_nhds (x := (1 : ℝ))).div hden_lim hne
  exact hres

/-- **Appendix B (Eqs. (B.3)–(B.4))**: exact second derivative
`∂²N_L / ∂p² = -(1 / (ln 2 · (p + (2^(n-1)-1)/(2^(n-1)+1))²)) < 0` on `(1/(1+2^(n-1)), 1]`. -/
theorem nWernerLogNeg_hasDerivAt_second (n : ℕ) (p : ℝ)
    (hp : 1 / (1 + (2 : ℝ) ^ (n - 1)) < p) :
    HasDerivAt (nWernerLogNegDeriv n) (nWernerLogNegSecondDeriv n p) p ∧
    nWernerLogNegSecondDeriv n p < 0 := by
  have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast Nat.one_le_pow (n - 1) 2 (by norm_num)
  have hL1_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) + 1 := by positivity
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hc_nn : 0 ≤ ((2 : ℝ) ^ (n - 1) - 1) / ((2 : ℝ) ^ (n - 1) + 1) :=
    div_nonneg (by linarith) hL1_pos.le
  have hp_pos : 0 < p := lt_trans (by positivity) hp
  set c : ℝ := ((2 : ℝ) ^ (n - 1) - 1) / ((2 : ℝ) ^ (n - 1) + 1)
  have hpc_pos : 0 < p + c := by linarith
  have hden : HasDerivAt (fun t => Real.log 2 * (t + c)) (Real.log 2) p := by
    have h1 := (hasDerivAt_id' p).add_const c
    simpa using h1.const_mul (Real.log 2)
  have hinv := hden.fun_inv (mul_ne_zero hlog2_pos.ne' hpc_pos.ne')
  have hfun : (fun t => (Real.log 2 * (t + c))⁻¹) = nWernerLogNegDeriv n := by
    ext t; unfold nWernerLogNegDeriv; rw [one_div]
  rw [hfun] at hinv
  refine ⟨?_, ?_⟩
  · convert hinv using 1
    unfold nWernerLogNegSecondDeriv
    have hc_eq : p + ((2 : ℝ) ^ (n - 1) - 1) / ((2 : ℝ) ^ (n - 1) + 1) = p + c := rfl
    rw [hc_eq]
    field_simp [hlog2_pos.ne', hpc_pos.ne']
  · unfold nWernerLogNegSecondDeriv
    have hpos : 0 < 1 / (Real.log 2 * (p + c) ^ 2) := by positivity
    linarith

/-- **Appendix B Main Theorem**: `N_L(n, p)` is strictly concave (hence concave) on the entangled
interval `[1 / (1 + 2^(n-1)), 1]`, and is NOT concave on the full interval `[0, 1]` due to the
kink at the entanglement threshold `p₀ = 1 / (1 + 2^(n-1))`. -/
theorem nWernerLogNeg_strictConcaveOn (n : ℕ) (hn : 2 ≤ n) :
    let p0 : ℝ := 1 / (1 + (2 : ℝ) ^ (n - 1))
    StrictConcaveOn ℝ (Set.Icc p0 1) (nWernerLogNegFormula n) ∧
    ConcaveOn ℝ (Set.Icc p0 1) (nWernerLogNegFormula n) ∧
    ¬ ConcaveOn ℝ (Set.Icc 0 1) (nWernerLogNegFormula n) := by
  intro p0
  have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hL_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast two_le_two_pow_pred hn
  have hp0_pos : 0 < p0 := by dsimp only [p0]; positivity
  have hp0_lt1 : p0 < 1 := by
    dsimp only [p0]; rw [div_lt_one (by positivity)]; linarith
  -- On `[p0, 1]`, `nWernerLogNegFormula n` coincides identically with `nWernerLogNegBranch n`.
  have heq_on : Set.EqOn (nWernerLogNegFormula n) (nWernerLogNegBranch n) (Set.Icc p0 1) := by
    intro p hp
    unfold nWernerLogNegFormula nWernerLogNegBranch
    rcases eq_or_lt_of_le hp.1 with rfl | hgt
    · have hle : p0 ≤ 1 / (1 + (2 : ℝ) ^ (n - 1)) := le_rfl
      simp only [hle, ↓reduceIte]
      have harg1 : (((2 : ℝ) ^ (n - 1) + 1) * p0 + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1) = 1 := by
        dsimp only [p0]
        have h1L : (0 : ℝ) < 1 + (2 : ℝ) ^ (n - 1) := by positivity
        field_simp [hL_pos.ne', h1L.ne']
        ring
      rw [harg1, Real.logb_one]
    · have hnot : ¬(p ≤ 1 / (1 + (2 : ℝ) ^ (n - 1))) := not_le.mpr hgt
      simp only [hnot, ↓reduceIte]
  have hcont_branch : ContinuousOn (nWernerLogNegBranch n) (Set.Icc p0 1) := by
    intro p hp
    unfold nWernerLogNegBranch Real.logb
    have harg_pos : 0 < (((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1) := by
      have h1 : 1 ≤ (((2 : ℝ) ^ (n - 1) + 1) * p + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1) := by
        have h1L : (0 : ℝ) < 1 + (2 : ℝ) ^ (n - 1) := by positivity
        have hmul : 1 ≤ p * (1 + (2 : ℝ) ^ (n - 1)) := (div_le_iff₀ h1L).mp hp.1
        rw [le_div_iff₀ hL_pos]
        linarith
      linarith
    have harg_cont : ContinuousAt
        (fun t => (((2 : ℝ) ^ (n - 1) + 1) * t + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1)) p := by
      fun_prop
    have hlog_comp : ContinuousAt
        (fun t => Real.log ((((2 : ℝ) ^ (n - 1) + 1) * t + ((2 : ℝ) ^ (n - 1) - 1)) /
          (2 : ℝ) ^ (n - 1))) p :=
      ContinuousAt.comp (g := Real.log) (Real.continuousAt_log harg_pos.ne') harg_cont
    exact (hlog_comp.div_const (Real.log 2)).continuousWithinAt
  have hsc_branch : StrictConcaveOn ℝ (Set.Icc p0 1) (nWernerLogNegBranch n) := by
    apply strictConcaveOn_of_deriv2_neg (convex_Icc p0 1) hcont_branch
    intro p hp
    rw [interior_Icc] at hp
    have hderiv_eq : deriv (nWernerLogNegBranch n) =ᶠ[𝓝 p] nWernerLogNegDeriv n := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hp] with q hq
      exact (nWernerLogNeg_deriv_and_limit n q hq.1).deriv
    have hd2 := nWernerLogNeg_hasDerivAt_second n p hp.1
    have hderiv2 : deriv^[2] (nWernerLogNegBranch n) p = nWernerLogNegSecondDeriv n p := by
      change deriv (deriv (nWernerLogNegBranch n)) p = _
      rw [hderiv_eq.deriv_eq, hd2.1.deriv]
    rw [hderiv2]
    exact hd2.2
  have hsc : StrictConcaveOn ℝ (Set.Icc p0 1) (nWernerLogNegFormula n) := by
    refine ⟨convex_Icc p0 1, ?_⟩
    intro x hx y hy hxy a b ha hb hab
    rw [heq_on hx, heq_on hy, heq_on (convex_Icc p0 1 hx hy ha.le hb.le hab)]
    exact hsc_branch.2 hx hy hxy ha hb hab
  have hnot_global : ¬ ConcaveOn ℝ (Set.Icc 0 1) (nWernerLogNegFormula n) := by
    intro hconc
    have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
    have h1_mem : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, le_rfl⟩
    have hineq := hconc.2 h0_mem h1_mem (sub_nonneg.mpr hp0_lt1.le) hp0_pos.le (by ring)
    have harg : (1 - p0) • (0 : ℝ) + p0 • (1 : ℝ) = p0 := by simp
    have hf0 : nWernerLogNegFormula n 0 = 0 := by
      have hle : (0 : ℝ) ≤ 1 / (1 + (2 : ℝ) ^ (n - 1)) := hp0_pos.le
      unfold nWernerLogNegFormula; simp only [hle, ↓reduceIte]
    have hfp0 : nWernerLogNegFormula n p0 = 0 := by
      have hle : p0 ≤ 1 / (1 + (2 : ℝ) ^ (n - 1)) := le_rfl
      unfold nWernerLogNegFormula; simp only [hle, ↓reduceIte]
    have hf1 : nWernerLogNegFormula n 1 = 1 := by
      have hnot : ¬((1 : ℝ) ≤ 1 / (1 + (2 : ℝ) ^ (n - 1))) := not_le.mpr hp0_lt1
      unfold nWernerLogNegFormula
      simp only [hnot, ↓reduceIte]
      have harg2 : (((2 : ℝ) ^ (n - 1) + 1) * 1 + ((2 : ℝ) ^ (n - 1) - 1)) / (2 : ℝ) ^ (n - 1) = 2 := by
        field_simp [hL_pos.ne']; ring
      rw [harg2, Real.logb_self_eq_one (by norm_num)]
    rw [harg, hf0, hf1, hfp0] at hineq
    simp only [smul_eq_mul, mul_zero, zero_add, mul_one] at hineq
    linarith
  exact ⟨hsc, hsc.concaveOn, hnot_global⟩

end

end QatlibQuantumInformation.Papers.NWernerQD22
