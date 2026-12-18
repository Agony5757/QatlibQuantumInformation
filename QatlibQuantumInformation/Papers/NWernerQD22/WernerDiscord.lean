module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QatlibQuantumInformation.Papers.DiscordUpper12.QuantumDiscord

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Quantum discord of the generalized `n`-qubit Werner state

Formalization of Sections 1–3 (Eqs. (1)–(42)) and Appendix A (Eqs. (A.1)–(A.32)) of:
M. S. Ramkarthik, Devvrat Tiwari, and Pranay Barkataki,
*Quantum Discord and Logarithmic Negativity in the Generalized `n`-qubit Werner State*,
Int. J. Theor. Phys. **59**, 4040–4055 (2020), `arXiv:2210.00096v1`.

Main results proved unconditionally on `MState`, `Sᵥₙ`, and `DiscordUpper12.D_bit`:
1. **Generalized `n`-qubit GHZ–Werner state** Eq. (6) across the bipartite split `A` (`n - 1`
   qubits, dimension `2^(n-1)`) vs `B` (1 qubit, dimension `2`), exact reduced state `ρ_B = I₂ / 2`
   and `S_bit(B) = 1` (Eqs. (7)–(9)), and exact joint spectrum and joint entropy `S(A, B)`
   (Eqs. (10)–(18)).
2. **Exact projective and general-POVM quantum discord** Eqs. (19)–(35):
   - Under every rank-1 projective measurement `{Π₁(θ, φ), Π₂(θ, φ)}` on `B` (Eq. (5)), both
     outcome probabilities equal `1 / 2` and both post-measurement states have spectrum
     `{(1 + (2^(n-1) - 1) p) / 2^(n-1)}` (multiplicity `1`) and `{(1 - p) / 2^(n-1)}`
     (multiplicity `2^(n-1) - 1`), completely independent of `(θ, φ)` (Eqs. (20)–(34)).
   - Extending Eq. (35) beyond projective measurements, we prove by concavity of `negMulLog`
     that every finite-outcome POVM on `B` yields conditional entropy at least this projective
     value; hence the full POVM quantum discord `D_bit (nWernerState n hn p hp0 hp1)` equals the
     closed-form Eq. (35) and its simplified form Eq. (A.16).
   - Specializing to `n = 2` recovers the standard two-qubit Werner-state discord.
3. **Thermodynamic limit (Lemma 1, Eqs. (36)–(42))**:
   - For every `p ∈ [0, 1]`, `lim_{n → ∞} D_n(p) = p` (Eq. (41), unit-slope saturation).
   - For every `p ∈ (0, 1)`, `lim_{n → ∞} (∂D_n/∂p)(p) = 1` (Eq. (42) on `(0, 1)`).
   - At the endpoint `p = 0`, `(∂D_n/∂p)(0) = 0` for every `n ≥ 2` (so the limit-derivative
     identity Eq. (42) requires `p ∈ (0, 1)` and fails at `p = 0`).
4. **Exact second derivative and strict convexity (Appendix A, Eqs. (A.1)–(A.32))**:
   - Exact first derivative Eq. (A.18) and exact second derivative
     `∂²D_n/∂p² = 2^(n-1) / (ln 2 · (1 - p)(1 + (2^n - 1)p)(1 + (2^(n-1) - 1)p)) > 0` on `(0, 1)`
     (Eqs. (A.24)–(A.32)).
   - Strict convexity `StrictConvexOn ℝ (Set.Icc 0 1) (nWernerDiscordFormula n)` and chord upper
     bound `D_n(p) ≤ p` (strict on `(0, 1)`).
-/

namespace QatlibQuantumInformation.Papers.NWernerQD22

noncomputable section

open BigOperators ComplexOrder Matrix Filter Topology
open scoped RealInnerProductSpace InnerProductSpace Kronecker
open QatlibQuantumInformation.Papers.DiscordUpper12

/-! ## Section 1: Reusable two-point unitary lifting and Hadamard diagonalization -/

/-- Lift a `2 × 2` unitary `V` to a unitary on `ι` acting on `{x₀, x₁}` and as the identity
on `ι \ {x₀, x₁}`. -/
def twoPointUnitaryMat {ι : Type*} [DecidableEq ι] (x₀ x₁ : ι)
    (V : Matrix (Fin 2) (Fin 2) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    if i = x₀ then
      if j = x₀ then V 0 0 else if j = x₁ then V 0 1 else 0
    else if i = x₁ then
      if j = x₀ then V 1 0 else if j = x₁ then V 1 1 else 0
    else if i = j then 1 else 0

lemma twoPointUnitaryMat_conjTranspose {ι : Type*} [DecidableEq ι] {x₀ x₁ : ι} (hne : x₀ ≠ x₁)
    (V : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoPointUnitaryMat x₀ x₁ V)ᴴ = twoPointUnitaryMat x₀ x₁ Vᴴ := by
  ext i j
  simp only [Matrix.conjTranspose_apply, twoPointUnitaryMat, Matrix.of_apply]
  by_cases hi0 : i = x₀
  · subst i
    by_cases hj0 : j = x₀
    · subst j; simp
    · by_cases hj1 : j = x₁
      · subst j; simp [hne.symm]
      · simp [hj0, hj1]
  · by_cases hi1 : i = x₁
    · subst i
      by_cases hj0 : j = x₀
      · subst j; simp [hne.symm]
      · by_cases hj1 : j = x₁
        · subst j; simp [hne.symm]
        · simp [hj0, hj1, hne.symm]
    · by_cases hj0 : j = x₀
      · subst j; simp [hi0, hi1]
      · by_cases hj1 : j = x₁
        · subst j; simp [hi0, hi1]
        · by_cases hij : i = j
          · subst i; simp [hi0, hi1]
          · simp [hi0, hi1, hj0, hj1, hij, Ne.symm hij]

lemma twoPointUnitaryMat_mul {ι : Type*} [Fintype ι] [DecidableEq ι] {x₀ x₁ : ι} (hne : x₀ ≠ x₁)
    (V W : Matrix (Fin 2) (Fin 2) ℂ) :
    twoPointUnitaryMat x₀ x₁ V * twoPointUnitaryMat x₀ x₁ W =
      twoPointUnitaryMat x₀ x₁ (V * W) := by
  ext i j
  rw [Matrix.mul_apply]
  by_cases hi0 : i = x₀
  · subst i
    have hsum : ∑ k : ι, twoPointUnitaryMat x₀ x₁ V x₀ k * twoPointUnitaryMat x₀ x₁ W k j =
        twoPointUnitaryMat x₀ x₁ V x₀ x₀ * twoPointUnitaryMat x₀ x₁ W x₀ j +
        twoPointUnitaryMat x₀ x₁ V x₀ x₁ * twoPointUnitaryMat x₀ x₁ W x₁ j := by
      rw [← Finset.sum_subset (s₁ := {x₀, x₁}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [twoPointUnitaryMat, hk.1, hk.2]
    rw [hsum]
    by_cases hj0 : j = x₀
    · subst j; simp [twoPointUnitaryMat, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
    · by_cases hj1 : j = x₁
      · subst j; simp [twoPointUnitaryMat, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · simp [twoPointUnitaryMat, hj0, hj1]
  · by_cases hi1 : i = x₁
    · subst i
      have hsum : ∑ k : ι, twoPointUnitaryMat x₀ x₁ V x₁ k * twoPointUnitaryMat x₀ x₁ W k j =
          twoPointUnitaryMat x₀ x₁ V x₁ x₀ * twoPointUnitaryMat x₀ x₁ W x₀ j +
          twoPointUnitaryMat x₀ x₁ V x₁ x₁ * twoPointUnitaryMat x₀ x₁ W x₁ j := by
        rw [← Finset.sum_subset (s₁ := {x₀, x₁}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [twoPointUnitaryMat, hk.1, hk.2, hne.symm]
      rw [hsum]
      by_cases hj0 : j = x₀
      · subst j; simp [twoPointUnitaryMat, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
      · by_cases hj1 : j = x₁
        · subst j; simp [twoPointUnitaryMat, hne.symm, Matrix.mul_apply, Fin.sum_univ_two]
        · simp [twoPointUnitaryMat, hne.symm, hj0, hj1]
    · rw [Finset.sum_eq_single i]
      · by_cases hij : i = j
        · subst i; simp [twoPointUnitaryMat, hi0, hi1]
        · simp [twoPointUnitaryMat, hi0, hi1, hij]
      · intro k _ hk
        simp [twoPointUnitaryMat, hi0, hi1, Ne.symm hk]
      · simp

lemma twoPointUnitaryMat_one {ι : Type*} [DecidableEq ι] {x₀ x₁ : ι} (hne : x₀ ≠ x₁) :
    twoPointUnitaryMat x₀ x₁ (1 : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
  ext i j
  by_cases hi0 : i = x₀
  · subst i
    by_cases hj0 : j = x₀
    · subst j; simp [twoPointUnitaryMat]
    · by_cases hj1 : j = x₁
      · subst j; simp [twoPointUnitaryMat, hne, hne.symm]
      · simp [twoPointUnitaryMat, hj0, Ne.symm hj0]
  · by_cases hi1 : i = x₁
    · subst i
      by_cases hj0 : j = x₀
      · subst j; simp [twoPointUnitaryMat, hne.symm]
      · by_cases hj1 : j = x₁
        · subst j; simp [twoPointUnitaryMat, hne.symm]
        · simp [twoPointUnitaryMat, hj0, hj1, Ne.symm hj1, hne.symm]
    · by_cases hij : i = j
      · subst i; simp [twoPointUnitaryMat, hi0, hi1]
      · simp [twoPointUnitaryMat, hi0, hi1, hij]

/-- Unitary group element obtained by lifting `V ∈ U(2)` to `{x₀, x₁}`. -/
def twoPointUnitary {ι : Type*} [Fintype ι] [DecidableEq ι] (x₀ x₁ : ι) (hne : x₀ ≠ x₁)
    (V : Matrix.unitaryGroup (Fin 2) ℂ) : Matrix.unitaryGroup ι ℂ :=
  ⟨twoPointUnitaryMat x₀ x₁ V.val, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose,
      twoPointUnitaryMat_conjTranspose hne, twoPointUnitaryMat_mul hne]
    have hV : V.val * V.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.property
    rw [hV, twoPointUnitaryMat_one hne]⟩

/-- A matrix on `ι` that equals `B` on the `2 × 2` subspace `{x₀, x₁}` and `c` on the diagonal
outside `{x₀, x₁}` (zero elsewhere). -/
def twoPointBlockMat {ι : Type*} [DecidableEq ι] (x₀ x₁ : ι) (c : ℂ)
    (B : Matrix (Fin 2) (Fin 2) ℂ) : Matrix ι ι ℂ :=
  Matrix.of fun i j =>
    if i = x₀ then
      if j = x₀ then B 0 0 else if j = x₁ then B 0 1 else 0
    else if i = x₁ then
      if j = x₀ then B 1 0 else if j = x₁ then B 1 1 else 0
    else if i = j then c else 0

lemma twoPointUnitary_conj_block {ι : Type*} [Fintype ι] [DecidableEq ι]
    {x₀ x₁ : ι} (hne : x₀ ≠ x₁) (V : Matrix.unitaryGroup (Fin 2) ℂ)
    (c : ℂ) (B : Matrix (Fin 2) (Fin 2) ℂ) :
    (twoPointUnitary x₀ x₁ hne V).val * twoPointBlockMat x₀ x₁ c B *
      (twoPointUnitary x₀ x₁ hne V).valᴴ =
      twoPointBlockMat x₀ x₁ c (V.val * B * V.valᴴ) := by
  have hmul : ∀ (W : Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ),
      twoPointUnitaryMat x₀ x₁ W * twoPointBlockMat x₀ x₁ c M =
        twoPointBlockMat x₀ x₁ c (W * M) := by
    intro W M
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi0 : i = x₀
    · subst i
      have hsum : ∑ k : ι, twoPointUnitaryMat x₀ x₁ W x₀ k * twoPointBlockMat x₀ x₁ c M k j =
          twoPointUnitaryMat x₀ x₁ W x₀ x₀ * twoPointBlockMat x₀ x₁ c M x₀ j +
          twoPointUnitaryMat x₀ x₁ W x₀ x₁ * twoPointBlockMat x₀ x₁ c M x₁ j := by
        rw [← Finset.sum_subset (s₁ := {x₀, x₁}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [twoPointUnitaryMat, hk.1, hk.2]
      rw [hsum]
      by_cases hj0 : j = x₀
      · subst j; simp [twoPointUnitaryMat, twoPointBlockMat, hne.symm, Matrix.mul_apply,
          Fin.sum_univ_two]
      · by_cases hj1 : j = x₁
        · subst j; simp [twoPointUnitaryMat, twoPointBlockMat, hne.symm, Matrix.mul_apply,
            Fin.sum_univ_two]
        · simp [twoPointUnitaryMat, twoPointBlockMat, hj0, hj1]
    · by_cases hi1 : i = x₁
      · subst i
        have hsum : ∑ k : ι, twoPointUnitaryMat x₀ x₁ W x₁ k * twoPointBlockMat x₀ x₁ c M k j =
            twoPointUnitaryMat x₀ x₁ W x₁ x₀ * twoPointBlockMat x₀ x₁ c M x₀ j +
            twoPointUnitaryMat x₀ x₁ W x₁ x₁ * twoPointBlockMat x₀ x₁ c M x₁ j := by
          rw [← Finset.sum_subset (s₁ := {x₀, x₁}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [twoPointUnitaryMat, hk.1, hk.2, hne.symm]
        rw [hsum]
        by_cases hj0 : j = x₀
        · subst j; simp [twoPointUnitaryMat, twoPointBlockMat, hne.symm, Matrix.mul_apply,
            Fin.sum_univ_two]
        · by_cases hj1 : j = x₁
          · subst j; simp [twoPointUnitaryMat, twoPointBlockMat, hne.symm, Matrix.mul_apply,
              Fin.sum_univ_two]
          · simp [twoPointUnitaryMat, twoPointBlockMat, hne.symm, hj0, hj1]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst i; simp [twoPointUnitaryMat, twoPointBlockMat, hi0, hi1]
          · simp [twoPointUnitaryMat, twoPointBlockMat, hi0, hi1, hij]
        · intro k _ hk
          simp [twoPointUnitaryMat, hi0, hi1, Ne.symm hk]
        · simp
  have hmulR : ∀ (M W : Matrix (Fin 2) (Fin 2) ℂ),
      twoPointBlockMat x₀ x₁ c M * twoPointUnitaryMat x₀ x₁ W =
        twoPointBlockMat x₀ x₁ c (M * W) := by
    intro M W
    ext i j
    rw [Matrix.mul_apply]
    by_cases hi0 : i = x₀
    · subst i
      have hsum : ∑ k : ι, twoPointBlockMat x₀ x₁ c M x₀ k * twoPointUnitaryMat x₀ x₁ W k j =
          twoPointBlockMat x₀ x₁ c M x₀ x₀ * twoPointUnitaryMat x₀ x₁ W x₀ j +
          twoPointBlockMat x₀ x₁ c M x₀ x₁ * twoPointUnitaryMat x₀ x₁ W x₁ j := by
        rw [← Finset.sum_subset (s₁ := {x₀, x₁}) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [twoPointBlockMat, hk.1, hk.2]
      rw [hsum]
      by_cases hj0 : j = x₀
      · subst j; simp [twoPointUnitaryMat, twoPointBlockMat, hne.symm, Matrix.mul_apply,
          Fin.sum_univ_two]
      · by_cases hj1 : j = x₁
        · subst j; simp [twoPointUnitaryMat, twoPointBlockMat, hne.symm, Matrix.mul_apply,
            Fin.sum_univ_two]
        · simp [twoPointUnitaryMat, twoPointBlockMat, hj0, hj1]
    · by_cases hi1 : i = x₁
      · subst i
        have hsum : ∑ k : ι, twoPointBlockMat x₀ x₁ c M x₁ k * twoPointUnitaryMat x₀ x₁ W k j =
            twoPointBlockMat x₀ x₁ c M x₁ x₀ * twoPointUnitaryMat x₀ x₁ W x₀ j +
            twoPointBlockMat x₀ x₁ c M x₁ x₁ * twoPointUnitaryMat x₀ x₁ W x₁ j := by
          rw [← Finset.sum_subset (s₁ := {x₀, x₁}) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [twoPointBlockMat, hk.1, hk.2, hne.symm]
        rw [hsum]
        by_cases hj0 : j = x₀
        · subst j; simp [twoPointUnitaryMat, twoPointBlockMat, hne.symm, Matrix.mul_apply,
            Fin.sum_univ_two]
        · by_cases hj1 : j = x₁
          · subst j; simp [twoPointUnitaryMat, twoPointBlockMat, hne.symm, Matrix.mul_apply,
              Fin.sum_univ_two]
          · simp [twoPointUnitaryMat, twoPointBlockMat, hne.symm, hj0, hj1]
      · rw [Finset.sum_eq_single i]
        · by_cases hij : i = j
          · subst i; simp [twoPointUnitaryMat, twoPointBlockMat, hi0, hi1]
          · simp [twoPointUnitaryMat, twoPointBlockMat, hi0, hi1, hij]
        · intro k _ hk
          simp [twoPointBlockMat, hi0, hi1, Ne.symm hk]
        · simp
  change twoPointUnitaryMat x₀ x₁ V.val * twoPointBlockMat x₀ x₁ c B *
      (twoPointUnitaryMat x₀ x₁ V.val)ᴴ = _
  rw [twoPointUnitaryMat_conjTranspose hne, hmul, hmulR]

/-- A `2 × 2` Hadamard unitary matrix `(1 / √2) [[1, 1], [1, -1]]`. -/
def hadamard2 : Matrix.unitaryGroup (Fin 2) ℂ :=
  let s : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  ⟨![![s, s], ![s, -s]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hs : s * (starRingEnd ℂ) s = (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
      have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
      change (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (starRingEnd ℂ) (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = _
      rw [Complex.conj_ofReal]
      norm_cast
      rw [← mul_inv, h2]
    have h2inv : (((2 : ℝ)⁻¹ : ℝ) : ℂ) + (((2 : ℝ)⁻¹ : ℝ) : ℂ) = 1 := by
      norm_cast; norm_num
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
    · rw [hs, h2inv]
    · rw [hs, h2inv]⟩

lemma hadamard2_conj_sym2 (a b : ℂ) :
    hadamard2.val * !![a, b; b, a] * hadamard2.valᴴ =
      Matrix.diagonal ![a + b, a - b] := by
  have hs : ((Real.sqrt 2 : ℂ)⁻¹) * ((Real.sqrt 2 : ℂ)⁻¹) = (2 : ℂ)⁻¹ := by
    have h2 : (Real.sqrt 2 : ℝ) * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have h2c : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by exact_mod_cast h2
    rw [← mul_inv, h2c]
  have h2half : ∀ z : ℂ, z * (2 : ℂ)⁻¹ * 2 = z := by
    intro z; ring
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [hadamard2, Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply]
  · calc
      ((Real.sqrt 2 : ℂ)⁻¹ * a + (Real.sqrt 2 : ℂ)⁻¹ * b) * (Real.sqrt 2 : ℂ)⁻¹ +
          ((Real.sqrt 2 : ℂ)⁻¹ * b + (Real.sqrt 2 : ℂ)⁻¹ * a) * (Real.sqrt 2 : ℂ)⁻¹
        = (a + b) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * 2 := by ring
      _ = a + b := by rw [hs, h2half]
  · ring
  · ring
  · calc
      ((Real.sqrt 2 : ℂ)⁻¹ * a + -((Real.sqrt 2 : ℂ)⁻¹ * b)) * (Real.sqrt 2 : ℂ)⁻¹ +
          -(((Real.sqrt 2 : ℂ)⁻¹ * b + -((Real.sqrt 2 : ℂ)⁻¹ * a)) * (Real.sqrt 2 : ℂ)⁻¹)
        = (a - b) * ((Real.sqrt 2 : ℂ)⁻¹ * (Real.sqrt 2 : ℂ)⁻¹) * 2 := by ring
      _ = a - b := by rw [hs, h2half]

/-! ## Section 2: Generalized `n`-qubit Werner state (Eq. (6)) and exact spectrum (Eqs. (7)–(18)) -/

/-- Index `|0⟩^{⊗(n-1)}` of subsystem `A` (`Fin (2 ^ (n - 1))`). -/
def aZero (n : ℕ) : Fin (2 ^ (n - 1)) :=
  ⟨0, by positivity⟩

/-- Index `|1⟩^{⊗(n-1)}` of subsystem `A` (`Fin (2 ^ (n - 1))`). -/
def aOne (n : ℕ) : Fin (2 ^ (n - 1)) :=
  ⟨2 ^ (n - 1) - 1, Nat.sub_lt (by positivity) Nat.one_pos⟩

lemma two_le_two_pow_pred {n : ℕ} (hn : 2 ≤ n) : 2 ≤ 2 ^ (n - 1) := by
  have h1 : 1 ≤ n - 1 := Nat.le_sub_of_add_le hn
  calc
    2 = 2 ^ 1 := by norm_num
    _ ≤ 2 ^ (n - 1) := Nat.pow_le_pow_right (by norm_num) h1

lemma aZero_ne_aOne {n : ℕ} (hn : 2 ≤ n) : aZero n ≠ aOne n := by
  intro h
  have hval : (0 : ℕ) = 2 ^ (n - 1) - 1 := congrArg Fin.val h
  have h2 := two_le_two_pow_pred hn
  omega

lemma two_pow_pred_mul_two {n : ℕ} (hn : 2 ≤ n) : 2 ^ (n - 1) * 2 = 2 ^ n := by
  have h : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  conv_rhs => rw [← h, pow_succ]

lemma two_pow_pred_mul_two_real {n : ℕ} (hn : 2 ≤ n) :
    (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := by
  have h : n - 1 + 1 = n := Nat.sub_add_cancel (by omega)
  conv_rhs => rw [← h, pow_succ]

/-- The `n`-qubit GHZ pure state `|φ⟩_{AB} = (|0⟩^{⊗(n-1)}|0⟩ + |1⟩^{⊗(n-1)}|1⟩) / √2`
across the `A` (`n - 1` qubits) : `B` (1 qubit) bipartition (Eq. (6)). -/
def ghzKet (n : ℕ) (hn : 2 ≤ n) : Ket (Fin (2 ^ (n - 1)) × Fin 2) :=
  ⟨fun x =>
    if x = (aZero n, (0 : Fin 2)) ∨ x = (aOne n, (1 : Fin 2)) then
      (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
    else 0, by
    have hne : (aZero n, (0 : Fin 2)) ≠ (aOne n, (1 : Fin 2)) := by
      intro h; exact aZero_ne_aOne hn (congrArg Prod.fst h)
    have hsum :
        ∑ x : Fin (2 ^ (n - 1)) × Fin 2,
          ‖(if x = (aZero n, (0 : Fin 2)) ∨ x = (aOne n, (1 : Fin 2)) then
              (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) else 0)‖ ^ 2 =
        ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 + ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 := by
      rw [← Finset.sum_subset (s₁ := {(aZero n, (0 : Fin 2)), (aOne n, (1 : Fin 2))})
        (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne]; simp
      · intro x _ hx
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
        simp [hx.1, hx.2]
    rw [hsum]
    have hnorm : ‖(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)‖ ^ 2 = (2 : ℝ)⁻¹ := by
      rw [Complex.norm_real, Real.norm_of_nonneg (by positivity), inv_pow,
        Real.sq_sqrt (by norm_num)]
    rw [hnorm]; norm_num⟩

/-- Generalized `n`-qubit Werner state `ρ_{W_AB} = p |GHZ_n⟩⟨GHZ_n| + ((1 - p) / 2^n) I_{AB}`
(Eq. (6) of Ramkarthik–Tiwari–Barkataki 2020). -/
def nWernerState (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    MState (Fin (2 ^ (n - 1)) × Fin 2) where
  M := p • (MState.pure (ghzKet n hn)).M + (1 - p) • (MState.uniform).M
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    change (p • (MState.pure (ghzKet n hn)).m + (1 - p) • (MState.uniform).m).PosSemidef
    exact ((MState.pure (ghzKet n hn)).psd.smul hp0).add
      ((MState.uniform).psd.smul (sub_nonneg.mpr hp1))
  tr := by
    rw [HermitianMat.trace_add, HermitianMat.trace_smul, HermitianMat.trace_smul,
      (MState.pure (ghzKet n hn)).tr, MState.uniform.tr]
    simp only [mul_one]
    ring

lemma uniform_m_apply {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty ι] (i j : ι) :
    (MState.uniform : MState ι).m i j =
      if i = j then (((Fintype.card ι : ℝ)⁻¹ : ℝ) : ℂ) else 0 := by
  change (Matrix.diagonal fun x : ι => ((ProbDistribution.uniform x : ℝ) : ℂ)) i j = _
  rw [Matrix.diagonal_apply]
  split_ifs with h
  · simp [ProbDistribution.uniform]
  · rfl

/-- Exact matrix representation of `ρ_{W_AB}` as a `2 × 2` corner block plus uniform diagonal
`((1 - p) / 2^n)` (Eqs. (10)–(12)). -/
theorem nWernerState_m_eq_block (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    (nWernerState n hn p hp0 hp1).m =
      twoPointBlockMat (aZero n, (0 : Fin 2)) (aOne n, (1 : Fin 2))
        ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ))
        !![((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ)), (((p / 2 : ℝ) : ℂ));
           (((p / 2 : ℝ) : ℂ)), ((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ))] := by
  have hne : (aZero n, (0 : Fin 2)) ≠ (aOne n, (1 : Fin 2)) := by
    intro h; exact aZero_ne_aOne hn (congrArg Prod.fst h)
  have hcard : (Fintype.card (Fin (2 ^ (n - 1)) × Fin 2) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast two_pow_pred_mul_two hn
  have hsq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * star (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    rw [Complex.star_def, Complex.conj_ofReal]
    norm_cast
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  ext x y
  have hm_def : (nWernerState n hn p hp0 hp1).m =
      p • (MState.pure (ghzKet n hn)).m + (1 - p) • (MState.uniform).m := rfl
  rw [hm_def, Matrix.add_apply, Matrix.smul_apply, Matrix.smul_apply, uniform_m_apply, hcard]
  have hpure : (MState.pure (ghzKet n hn)).m x y = ghzKet n hn x * star (ghzKet n hn y) := rfl
  rw [hpure]
  simp only [ghzKet, Ket.apply, twoPointBlockMat, Matrix.of_apply, Complex.real_smul]
  by_cases hx0 : x = (aZero n, (0 : Fin 2))
  · subst hx0
    by_cases hy0 : y = (aZero n, (0 : Fin 2))
    · subst hy0
      simp only [true_or, ↓reduceIte, hsq, Matrix.cons_val_zero]
      push_cast; ring
    · by_cases hy1 : y = (aOne n, (1 : Fin 2))
      · subst hy1
        simp only [true_or, or_true, ↓reduceIte, hsq, hne, hne.symm, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero]
        push_cast; ring
      · simp [hy0, hy1, Ne.symm hy0]
  · by_cases hx1 : x = (aOne n, (1 : Fin 2))
    · subst hx1
      by_cases hy0 : y = (aZero n, (0 : Fin 2))
      · subst hy0
        simp only [true_or, or_true, ↓reduceIte, hsq, hne.symm, Matrix.cons_val_zero,
          Matrix.cons_val_one, mul_zero, add_zero]
        push_cast; ring
      · by_cases hy1 : y = (aOne n, (1 : Fin 2))
        · subst hy1
          simp only [or_true, ↓reduceIte, hsq, hne.symm, Matrix.cons_val_one]
          push_cast; ring
        · simp [hy0, hy1, Ne.symm hy1, hne.symm]
    · by_cases hxy : x = y
      · subst hxy
        simp only [hx0, hx1, or_self, ↓reduceIte]
        push_cast; ring
      · simp [hx0, hx1, hxy]

/-- Reduced density matrix `ρ_B = I₂ / 2` (Eqs. (7)–(8)) and single-qubit entropy `S_bit(B) = 1`
(Eq. (9)). -/
theorem nWernerState_traceLeft (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let ρ := nWernerState n hn p hp0 hp1
    ρ.traceLeft = MState.uniform ∧
    Sᵥₙ ρ.traceLeft = Real.log 2 ∧
    S_bit ρ.traceLeft = 1 := by
  intro ρ
  have hm := nWernerState_m_eq_block n hn p hp0 hp1
  have h2pow : (2 : ℝ) ^ (n - 1) * ((2 : ℝ) ^ n)⁻¹ = (2 : ℝ)⁻¹ := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    rw [← two_pow_pred_mul_two_real hn]
    field_simp
  have hne := aZero_ne_aOne hn
  have htrL : ρ.traceLeft = MState.uniform := by
    apply MState.ext_m
    ext b₁ b₂
    change (Matrix.traceLeft ρ.m) b₁ b₂ = (MState.uniform : MState (Fin 2)).m b₁ b₂
    rw [Matrix.traceLeft, Matrix.of_apply, hm, uniform_m_apply]
    have hcard2 : (Fintype.card (Fin 2) : ℝ) = 2 := by simp
    rw [hcard2]
    fin_cases b₁ <;> fin_cases b₂
    · -- (0, 0)
      dsimp only
      have hsum : ∑ a : Fin (2 ^ (n - 1)),
          twoPointBlockMat (aZero n, (0 : Fin 2)) (aOne n, (1 : Fin 2))
            ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ))
            !![((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ)), (((p / 2 : ℝ) : ℂ));
               (((p / 2 : ℝ) : ℂ)), ((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ))]
            (a, 0) (a, 0) =
          ∑ a : Fin (2 ^ (n - 1)),
            ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ) +
              if a = aZero n then (((p / 2 : ℝ) : ℂ)) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha0 : a = aZero n
        · subst ha0; simp [twoPointBlockMat]
        · simp [twoPointBlockMat, ha0]
      change (∑ a : Fin (2 ^ (n - 1)),
          twoPointBlockMat (aZero n, (0 : Fin 2)) (aOne n, (1 : Fin 2))
            ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ))
            !![((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ)), (((p / 2 : ℝ) : ℂ));
               (((p / 2 : ℝ) : ℂ)), ((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ))]
            (a, 0) (a, 0)) = _
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite_eq', nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      norm_cast
      have h2n : (2 : ℝ) ^ (n - 1) * ((1 - p) / (2 : ℝ) ^ n) = (1 - p) / 2 := by
        rw [div_eq_mul_inv, ← mul_assoc, mul_comm ((2 : ℝ) ^ (n - 1)), mul_assoc, h2pow]
        ring
      push_cast
      linarith
    · -- (0, 1)
      simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceEq, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha0 : a = aZero n
      · subst ha0; simp [twoPointBlockMat, hne]
      · simp [twoPointBlockMat, ha0]
    · -- (1, 0)
      simp only [Fin.mk_one, Fin.zero_eta, Fin.reduceEq, ↓reduceIte]
      refine Finset.sum_eq_zero fun a _ => ?_
      by_cases ha1 : a = aOne n
      · subst ha1; simp [twoPointBlockMat, hne.symm]
      · simp [twoPointBlockMat, ha1]
    · -- (1, 1)
      dsimp only
      have hsum : ∑ a : Fin (2 ^ (n - 1)),
          twoPointBlockMat (aZero n, (0 : Fin 2)) (aOne n, (1 : Fin 2))
            ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ))
            !![((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ)), (((p / 2 : ℝ) : ℂ));
               (((p / 2 : ℝ) : ℂ)), ((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ))]
            (a, 1) (a, 1) =
          ∑ a : Fin (2 ^ (n - 1)),
            ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ) +
              if a = aOne n then (((p / 2 : ℝ) : ℂ)) else 0) := by
        refine Finset.sum_congr rfl fun a _ => ?_
        by_cases ha1 : a = aOne n
        · subst ha1; simp [twoPointBlockMat]
        · simp [twoPointBlockMat, ha1]
      change (∑ a : Fin (2 ^ (n - 1)),
          twoPointBlockMat (aZero n, (0 : Fin 2)) (aOne n, (1 : Fin 2))
            ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ))
            !![((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ)), (((p / 2 : ℝ) : ℂ));
               (((p / 2 : ℝ) : ℂ)), ((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ))]
            (a, 1) (a, 1)) = _
      rw [hsum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        Finset.sum_ite_eq', nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      norm_cast
      have h2n : (2 : ℝ) ^ (n - 1) * ((1 - p) / (2 : ℝ) ^ n) = (1 - p) / 2 := by
        rw [div_eq_mul_inv, ← mul_assoc, mul_comm ((2 : ℝ) ^ (n - 1)), mul_assoc, h2pow]
        ring
      push_cast
      linarith
  have hS : Sᵥₙ ρ.traceLeft = Real.log 2 := by
    rw [htrL, MState.uniform, Sᵥₙ_ofClassical ProbDistribution.uniform, Hₛ_uniform]
    simp
  have hSbit : S_bit ρ.traceLeft = 1 := by
    unfold S_bit
    rw [hS, div_self (ne_of_gt (Real.log_pos (by norm_num)))]
  exact ⟨htrL, hS, hSbit⟩

/-- Joint entropy `S(A, B)` in nats for the generalized `n`-qubit Werner state (Eq. (18)). -/
def nWernerJointEntropyNat (n : ℕ) (p : ℝ) : ℝ :=
  ((2 : ℝ) ^ n - 1) * Real.negMulLog ((1 - p) / (2 : ℝ) ^ n) +
    Real.negMulLog ((1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n)

/-- Exact joint von Neumann entropy `S(A, B)` of `ρ_{W_AB}` in nats and bits (Eqs. (13)–(18)). -/
theorem nWernerState_joint_entropy (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let ρ := nWernerState n hn p hp0 hp1
    Sᵥₙ ρ = nWernerJointEntropyNat n p ∧
    S_bit ρ = nWernerJointEntropyNat n p / Real.log 2 := by
  intro ρ
  have hne : (aZero n, (0 : Fin 2)) ≠ (aOne n, (1 : Fin 2)) := by
    intro h; exact aZero_ne_aOne hn (congrArg Prod.fst h)
  let U := twoPointUnitary (aZero n, (0 : Fin 2)) (aOne n, (1 : Fin 2)) hne hadamard2
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by
    exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  have hlam1_nn : 0 ≤ (1 - p) / (2 : ℝ) ^ n := div_nonneg (sub_nonneg.mpr hp1) h2n_pos.le
  have hlam1_le : (1 - p) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one h2n_pos]; linarith
  have hlam2_nn : 0 ≤ (1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n := by
    apply div_nonneg _ h2n_pos.le
    nlinarith
  have hlam2_le : (1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n ≤ 1 := by
    rw [div_le_one h2n_pos]; nlinarith
  have hcard : (Fintype.card (Fin (2 ^ (n - 1)) × Fin 2) : ℝ) = (2 : ℝ) ^ n := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact_mod_cast two_pow_pred_mul_two hn
  let dist : ProbDistribution (Fin (2 ^ (n - 1)) × Fin 2) :=
    ⟨fun x =>
      if x = (aZero n, (0 : Fin 2)) then
        ⟨(1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n, ⟨hlam2_nn, hlam2_le⟩⟩
      else
        ⟨(1 - p) / (2 : ℝ) ^ n, ⟨hlam1_nn, hlam1_le⟩⟩, by
      have hsum :
          ∑ x : Fin (2 ^ (n - 1)) × Fin 2,
            (if x = (aZero n, (0 : Fin 2)) then (1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n
             else (1 - p) / (2 : ℝ) ^ n) =
          (1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n +
            ((2 : ℝ) ^ n - 1) * ((1 - p) / (2 : ℝ) ^ n) := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (aZero n, (0 : Fin 2)))]
        simp only [↓reduceIte]
        congr 1
        have hrest :
            ∑ x ∈ Finset.univ.erase (aZero n, (0 : Fin 2)),
              (if x = (aZero n, (0 : Fin 2)) then (1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n
               else (1 - p) / (2 : ℝ) ^ n) =
            ∑ _x ∈ Finset.univ.erase (aZero n, (0 : Fin 2)), ((1 - p) / (2 : ℝ) ^ n) := by
          refine Finset.sum_congr rfl fun x hx => ?_
          simp [Finset.ne_of_mem_erase hx]
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
          Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos), hcard, Nat.cast_one]
      have hcoe : (∑ x : Fin (2 ^ (n - 1)) × Fin 2,
            (((if x = (aZero n, (0 : Fin 2)) then
                (⟨(1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n, ⟨hlam2_nn, hlam2_le⟩⟩ : Prob)
              else (⟨(1 - p) / (2 : ℝ) ^ n, ⟨hlam1_nn, hlam1_le⟩⟩ : Prob)) : Prob) : ℝ)) = 1 := by
        have : ∀ x : Fin (2 ^ (n - 1)) × Fin 2,
            (((if x = (aZero n, (0 : Fin 2)) then
                (⟨(1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n, ⟨hlam2_nn, hlam2_le⟩⟩ : Prob)
              else (⟨(1 - p) / (2 : ℝ) ^ n, ⟨hlam1_nn, hlam1_le⟩⟩ : Prob)) : Prob) : ℝ) =
            if x = (aZero n, (0 : Fin 2)) then (1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n
            else (1 - p) / (2 : ℝ) ^ n := fun x => by split_ifs <;> rfl
        simp_rw [this]
        rw [hsum]
        field_simp
        ring
      exact hcoe⟩
  have hdiag : ρ.uConj U = MState.ofClassical dist := by
    apply MState.ext_m
    have hconj : (ρ.uConj U).m = U.val * ρ.m * U.valᴴ := rfl
    rw [hconj, nWernerState_m_eq_block n hn p hp0 hp1, twoPointUnitary_conj_block,
      hadamard2_conj_sym2]
    have hsum_val :
        ((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)) =
          (((1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n : ℝ) : ℂ) := by
      have hreal : (1 - p) / (2 : ℝ) ^ n + p / 2 + p / 2 =
          (1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n := by
        field_simp; ring
      exact_mod_cast hreal
    have hdiff_val :
        ((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ) - ((p / 2 : ℝ) : ℂ)) =
          (((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ) := by
      norm_cast; ring
    ext x y
    change twoPointBlockMat (aZero n, (0 : Fin 2)) (aOne n, (1 : Fin 2))
        ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ))
        (Matrix.diagonal ![((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ) + ((p / 2 : ℝ) : ℂ)),
          ((((1 - p) / (2 : ℝ) ^ n + p / 2 : ℝ) : ℂ) - ((p / 2 : ℝ) : ℂ))]) x y =
      if x = y then ((dist x : ℝ) : ℂ) else 0
    rw [hsum_val, hdiff_val]
    by_cases hx0 : x = (aZero n, (0 : Fin 2))
    · subst hx0
      by_cases hy0 : y = (aZero n, (0 : Fin 2))
      · subst hy0; simp [twoPointBlockMat, dist]
      · by_cases hy1 : y = (aOne n, (1 : Fin 2))
        · subst hy1; simp [twoPointBlockMat, hne, hne.symm]
        · simp [twoPointBlockMat, hy0, Ne.symm hy0]
    · by_cases hx1 : x = (aOne n, (1 : Fin 2))
      · subst hx1
        by_cases hy0 : y = (aZero n, (0 : Fin 2))
        · subst hy0; simp [twoPointBlockMat, hne.symm]
        · by_cases hy1 : y = (aOne n, (1 : Fin 2))
          · subst hy1; simp [twoPointBlockMat, dist, hne.symm]
          · simp [twoPointBlockMat, hy0, hy1, Ne.symm hy1, hne.symm]
      · by_cases hxy : x = y
        · subst hxy; simp [twoPointBlockMat, dist, hx0, hx1]
        · simp [twoPointBlockMat, hx0, hx1, hxy]
  have hS : Sᵥₙ ρ = nWernerJointEntropyNat n p := by
    have hu : Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ := congrArg Hₛ (MState.uConj_spectrum_eq ρ U)
    rw [← hu, hdiag, Sᵥₙ_ofClassical]
    change ∑ x : Fin (2 ^ (n - 1)) × Fin 2, Real.negMulLog (dist x : ℝ) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (aZero n, (0 : Fin 2)))]
    have h0 : Real.negMulLog (dist (aZero n, (0 : Fin 2)) : ℝ) =
        Real.negMulLog ((1 + ((2 : ℝ) ^ n - 1) * p) / (2 : ℝ) ^ n) := by
      simp [dist]
    have hrest :
        ∑ x ∈ Finset.univ.erase (aZero n, (0 : Fin 2)), Real.negMulLog (dist x : ℝ) =
        ((2 : ℝ) ^ n - 1) * Real.negMulLog ((1 - p) / (2 : ℝ) ^ n) := by
      have hcongr :
          ∑ x ∈ Finset.univ.erase (aZero n, (0 : Fin 2)), Real.negMulLog (dist x : ℝ) =
          ∑ _x ∈ Finset.univ.erase (aZero n, (0 : Fin 2)),
            Real.negMulLog ((1 - p) / (2 : ℝ) ^ n) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        simp [dist, Finset.ne_of_mem_erase hx]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, nsmul_eq_mul, Nat.cast_sub (Fintype.card_pos), hcard, Nat.cast_one]
    rw [h0, hrest, nWernerJointEntropyNat]
    ring
  exact ⟨hS, by unfold S_bit; rw [hS]⟩

/-! ## Section 3: Post-measurement states, projective independence (Eqs. (19)–(34)),
and general-POVM exact quantum discord (Eq. (35)) -/

/-- Exact post-measurement conditional entropy `S(A|B)` in nats (Eq. (33)). -/
def nWernerCondEntropyNat (n : ℕ) (p : ℝ) : ℝ :=
  ((2 : ℝ) ^ (n - 1) - 1) * Real.negMulLog ((1 - p) / (2 : ℝ) ^ (n - 1)) +
    Real.negMulLog ((1 + ((2 : ℝ) ^ (n - 1) - 1) * p) / (2 : ℝ) ^ (n - 1))

/-- Exact quantum discord formula Eq. (35) in bits: `1 - S_bit(A, B) + S_bit(A|B)`. -/
def nWernerDiscordFormula (n : ℕ) (p : ℝ) : ℝ :=
  1 - nWernerJointEntropyNat n p / Real.log 2 + nWernerCondEntropyNat n p / Real.log 2

/-- For any Hermitian effect `E` on qubit `B`, `Tr_B((I_A ⊗ E) ρ_{W_AB})` is the exact two-point
block matrix `p/2 · Eᵀ` on `{aZero, aOne}` plus `((1 - p) / 2^n) Tr(E)` on the diagonal. -/
theorem nWernerState_unnormPostMat (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (E : HermitianMat (Fin 2) ℂ) :
    let ρ := nWernerState n hn p hp0 hp1
    let t : ℂ := E.mat.trace
    unnormPostMat ρ E =
      twoPointBlockMat (aZero n) (aOne n) ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ) * t)
        (![![(((p / 2 : ℝ) : ℂ)) * E.mat 0 0 + (((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ) * t,
             (((p / 2 : ℝ) : ℂ)) * E.mat 1 0],
           ![(((p / 2 : ℝ) : ℂ)) * E.mat 0 1,
             (((p / 2 : ℝ) : ℂ)) * E.mat 1 1 + (((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ) * t]]) := by
  intro ρ t
  have hne := aZero_ne_aOne hn
  have hm := nWernerState_m_eq_block n hn p hp0 hp1
  have ht : t = E.mat 0 0 + E.mat 1 1 := by
    simp [t, Matrix.trace, Matrix.diag, Fin.sum_univ_two]
  ext a₁ a₂
  rw [unnormPostMat_apply, hm]
  simp only [Fin.sum_univ_two]
  by_cases ha₁0 : a₁ = aZero n
  · subst ha₁0
    by_cases ha₂0 : a₂ = aZero n
    · subst ha₂0
      simp [twoPointBlockMat, hne, ht]; ring
    · by_cases ha₂1 : a₂ = aOne n
      · subst ha₂1
        simp [twoPointBlockMat, hne, hne.symm]
      · simp [twoPointBlockMat, ha₂0, ha₂1, Ne.symm ha₂0, hne]
  · by_cases ha₁1 : a₁ = aOne n
    · subst ha₁1
      by_cases ha₂0 : a₂ = aZero n
      · subst ha₂0
        simp [twoPointBlockMat, hne, hne.symm]
      · by_cases ha₂1 : a₂ = aOne n
        · subst ha₂1
          simp [twoPointBlockMat, hne.symm, ht]; ring
        · simp [twoPointBlockMat, ha₂0, ha₂1, Ne.symm ha₂1, hne.symm]
    · by_cases ha : a₁ = a₂
      · subst ha
        simp [twoPointBlockMat, ha₁0, ha₁1, ht]; ring
      · simp [twoPointBlockMat, ha₁0, ha₁1, ha]

/-- Outcome probability `p_x = Tr(E_x) / 2` for any POVM `Λ` measured on qubit `B` of
`ρ_{W_AB}` (generalizing Eqs. (20)–(21)). -/
theorem nWernerState_povmOutcomeProb {X : Type} [Fintype X] [DecidableEq X]
    (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Λ : POVM X (Fin 2)) (x : X) :
    (povmOutcomeProb (nWernerState n hn p hp0 hp1) Λ x : ℝ) =
      (Λ.mats x).trace / 2 := by
  have htrL := (nWernerState_traceLeft n hn p hp0 hp1).1
  change ⟪Λ.mats x, (nWernerState n hn p hp0 hp1).traceLeft.M⟫_ℝ = _
  rw [htrL, HermitianMat.inner_eq_re_trace, HermitianMat.trace_eq_re_trace]
  change ((Λ.mats x).mat * (MState.uniform : MState (Fin 2)).m).trace.re = _
  have hunif : (MState.uniform : MState (Fin 2)).m =
      (((2 : ℝ)⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    rw [uniform_m_apply]
    simp [Matrix.one_apply]
  rw [hunif, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  simp [Complex.mul_re]
  ring

/-- Exact post-measurement entropy lower bound for ANY outcome of ANY finite-outcome POVM `Λ` on
qubit `B`: `Sᵥₙ(ρ_{A|x}) ≥ nWernerCondEntropyNat n p` whenever `p_x > 0`, with equality whenever
`Λ.mats x` has rank `1` (in particular for every projective measurement Eq. (5)). -/
theorem nWernerState_postState_entropy_ge {X : Type} [Fintype X] [DecidableEq X]
    (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (Λ : POVM X (Fin 2)) (x : X)
    (hx : (povmOutcomeProb (nWernerState n hn p hp0 hp1) Λ x : ℝ) ≠ 0) :
    nWernerCondEntropyNat n p ≤ Sᵥₙ (postState (nWernerState n hn p hp0 hp1) Λ x) := by
  let ρ := nWernerState n hn p hp0 hp1
  let E := Λ.mats x
  have hpx_eq : (povmOutcomeProb ρ Λ x : ℝ) = E.trace / 2 :=
    nWernerState_povmOutcomeProb n hn p hp0 hp1 Λ x
  have hpx_pos : 0 < (povmOutcomeProb ρ Λ x : ℝ) :=
    lt_of_le_of_ne (povmOutcomeProb ρ Λ x).zero_le (Ne.symm hx)
  have ht_pos : 0 < E.trace := by linarith
  have ht_ne : E.trace ≠ 0 := ne_of_gt ht_pos
  have hE_psd : E.mat.PosSemidef := (HermitianMat.zero_le_iff).mp (Λ.nonneg x)
  -- Normalized transpose `N = (1 / t) • Eᵀ` is a 2×2 Hermitian PSD matrix of trace 1.
  let N : Matrix (Fin 2) (Fin 2) ℂ := (E.trace⁻¹ : ℝ) • E.matᵀ
  have hN_psd : N.PosSemidef := by
    have hEt : E.matᵀ.PosSemidef := hE_psd.transpose
    exact hEt.smul (inv_nonneg.mpr ht_pos.le)
  have hN_herm : N.IsHermitian := hN_psd.isHermitian
  have hN_tr : N.trace = 1 := by
    rw [Matrix.trace_smul, Matrix.trace_transpose]
    have htrC : E.mat.trace = (E.trace : ℂ) := by
      have hre : E.mat.trace.re = E.trace := (HermitianMat.trace_eq_re_trace E).symm
      have him : E.mat.trace.im = 0 := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      exact Complex.ext (by simp [hre]) (by simp [him])
    rw [htrC, Complex.real_smul]
    norm_cast
    exact inv_mul_cancel₀ ht_ne
  -- Diagonalize `N` by a 2×2 unitary `V := (hN_herm.eigenvectorUnitary)ᴴ`.
  let V : Matrix.unitaryGroup (Fin 2) ℂ := star hN_herm.eigenvectorUnitary
  let ev : Fin 2 → ℝ := hN_herm.eigenvalues
  have hev_nn : ∀ i, 0 ≤ ev i := hN_psd.eigenvalues_nonneg
  have hev_sum : ev 0 + ev 1 = 1 := by
    have htr_ev := hN_herm.trace_eq_sum_eigenvalues
    rw [hN_tr, Fin.sum_univ_two] at htr_ev
    have hre := congrArg Complex.re htr_ev
    simpa [ev] using hre.symm
  have hev0_le : ev 0 ≤ 1 := by linarith [hev_nn 1]
  have hev1_eq : ev 1 = 1 - ev 0 := by linarith
  have hV_diag : V.val * N * V.valᴴ = Matrix.diagonal (fun i => (ev i : ℂ)) := by
    have hspec := hN_herm.spectral_theorem
    have hU := Matrix.mem_unitaryGroup_iff'.mp hN_herm.eigenvectorUnitary.property
    have hU2 := Matrix.mem_unitaryGroup_iff.mp hN_herm.eigenvectorUnitary.property
    -- `N = U * diag(ev) * Uᴴ`, so `Uᴴ * N * U = diag(ev)`.
    have hN_eq : N = (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
        Matrix.diagonal (RCLike.ofReal ∘ ev) *
        (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ := by
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, ev] using hspec
    change (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * N *
        ((hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ)ᴴ = _
    rw [Matrix.conjTranspose_conjTranspose]
    have hUU : (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
        (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using hU
    calc
      (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ * N *
          (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
        = (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
          ((hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) *
            Matrix.diagonal (RCLike.ofReal ∘ ev) *
            (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) *
          (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ) := by
            rw [← hN_eq]
      _ = ((hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
            (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) *
            Matrix.diagonal (RCLike.ofReal ∘ ev) *
            ((hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)ᴴ *
              (hN_herm.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)) := by
            simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (RCLike.ofReal ∘ ev) := by rw [hUU, Matrix.one_mul, Matrix.mul_one]
      _ = Matrix.diagonal (fun i => (ev i : ℂ)) := rfl
  -- Express `(postState ρ Λ x).m` as `twoPointBlockMat (aZero n) (aOne n) c (p • N + c • 1)`.
  have hne := aZero_ne_aOne hn
  let c : ℝ := (1 - p) / (2 : ℝ) ^ (n - 1)
  have hpost_m : (postState ρ Λ x).m =
      twoPointBlockMat (aZero n) (aOne n) (c : ℂ)
        ((p : ℂ) • N + (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
    have hdef : (postState ρ Λ x).m = ((povmOutcomeProb ρ Λ x : ℝ)⁻¹ : ℝ) • unnormPostMat ρ E := by
      unfold postState
      split_ifs with h
      · exact absurd h hx
      · rfl
    rw [hdef, nWernerState_unnormPostMat n hn p hp0 hp1 E, hpx_eq]
    have htrC : E.mat.trace = (E.trace : ℂ) := by
      have hre : E.mat.trace.re = E.trace := (HermitianMat.trace_eq_re_trace E).symm
      have him : E.mat.trace.im = 0 := by
        simp [Matrix.trace, Matrix.diag, Fin.sum_univ_two]
      exact Complex.ext (by simp [hre]) (by simp [him])
    have hc_eq : (((E.trace / 2)⁻¹ : ℝ) : ℂ) * ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ) * E.mat.trace) =
        (c : ℂ) := by
      rw [htrC]
      have hreal : (E.trace / 2)⁻¹ * ((1 - p) / (2 : ℝ) ^ n * E.trace) = c := by
        dsimp only [c]
        rw [← two_pow_pred_mul_two_real hn]
        field_simp
      exact_mod_cast hreal
    have hp_eq : ∀ z : ℂ, (((E.trace / 2)⁻¹ : ℝ) : ℂ) * ((((p / 2 : ℝ) : ℂ)) * z) =
        (p : ℂ) * (((E.trace⁻¹ : ℝ) : ℂ) * z) := by
      intro z
      have hscalar : (((E.trace / 2)⁻¹ : ℝ) : ℂ) * (((p / 2 : ℝ) : ℂ)) =
          (p : ℂ) * ((E.trace⁻¹ : ℝ) : ℂ) := by
        norm_cast; field_simp
      rw [← mul_assoc, hscalar, mul_assoc]
    ext a₁ a₂
    rw [Matrix.smul_apply, Complex.real_smul]
    simp only [twoPointBlockMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, smul_eq_mul, N, Complex.real_smul, Matrix.transpose_apply]
    by_cases ha₁0 : a₁ = aZero n
    · subst ha₁0
      by_cases ha₂0 : a₂ = aZero n
      · subst ha₂0
        simp only [↓reduceIte, mul_one, mul_add, Matrix.cons_val_zero]
        rw [hp_eq, hc_eq]
      · by_cases ha₂1 : a₂ = aOne n
        · subst ha₂1
          simp only [hne.symm, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          rw [hp_eq]
        · simp [ha₂0, ha₂1]
    · by_cases ha₁1 : a₁ = aOne n
      · subst ha₁1
        by_cases ha₂0 : a₂ = aZero n
        · subst ha₂0
          simp only [hne.symm, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, Matrix.cons_val_zero,
            Matrix.cons_val_one]
          rw [hp_eq]
        · by_cases ha₂1 : a₂ = aOne n
          · subst ha₂1
            simp only [hne.symm, ↓reduceIte, mul_one, mul_add, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            rw [hp_eq, hc_eq]
          · simp [ha₂0, ha₂1]
      · by_cases ha : a₁ = a₂
        · subst ha
          simp only [ha₁0, ha₁1, ↓reduceIte]
          exact hc_eq
        · simp [ha₁0, ha₁1, ha]
  -- Lift `V` to `U_A` on `Fin (2^(n-1))` to diagonalize `postState ρ Λ x`.
  let UA := twoPointUnitary (aZero n) (aOne n) hne V
  have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hL_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast two_le_two_pow_pred hn
  have hc_nn : 0 ≤ c := div_nonneg (sub_nonneg.mpr hp1) hL_pos.le
  have hc_le1 : c ≤ 1 := by
    dsimp only [c]; rw [div_le_one hL_pos]; linarith
  have hb0_nn : 0 ≤ c + p * ev 0 := by nlinarith [hev_nn 0]
  have hb1_nn : 0 ≤ c + p * ev 1 := by nlinarith [hev_nn 1]
  have hb0_le1 : c + p * ev 0 ≤ 1 := by
    have : c + p ≤ 1 := by
      dsimp only [c]; rw [div_add' _ _ _ hL_pos.ne', div_le_one hL_pos]; nlinarith
    nlinarith [hev0_le]
  have hb1_le1 : c + p * ev 1 ≤ 1 := by
    have : c + p ≤ 1 := by
      dsimp only [c]; rw [div_add' _ _ _ hL_pos.ne', div_le_one hL_pos]; nlinarith
    have hev1_le : ev 1 ≤ 1 := by linarith [hev_nn 0]
    nlinarith
  let dist : ProbDistribution (Fin (2 ^ (n - 1))) :=
    ⟨fun a =>
      if a = aZero n then ⟨c + p * ev 0, ⟨hb0_nn, hb0_le1⟩⟩
      else if a = aOne n then ⟨c + p * ev 1, ⟨hb1_nn, hb1_le1⟩⟩
      else ⟨c, ⟨hc_nn, hc_le1⟩⟩, by
      have hcoe : ∀ a : Fin (2 ^ (n - 1)),
          (((if a = aZero n then (⟨c + p * ev 0, ⟨hb0_nn, hb0_le1⟩⟩ : Prob)
            else if a = aOne n then (⟨c + p * ev 1, ⟨hb1_nn, hb1_le1⟩⟩ : Prob)
            else (⟨c, ⟨hc_nn, hc_le1⟩⟩ : Prob)) : Prob) : ℝ) =
          c + (if a = aZero n then p * ev 0 else 0) + (if a = aOne n then p * ev 1 else 0) := by
        intro a
        by_cases h0 : a = aZero n
        · subst h0; simp [hne]
        · by_cases h1 : a = aOne n
          · subst h1; simp [hne.symm]
          · simp [h0, h1]
      simp_rw [hcoe]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, Finset.sum_ite_eq', Finset.sum_ite_eq', nsmul_eq_mul]
      simp only [Finset.mem_univ, ↓reduceIte]
      have hsumc : ((2 ^ (n - 1) : ℕ) : ℝ) * c = 1 - p := by
        dsimp only [c]; push_cast; field_simp
      rw [hsumc]
      nlinarith [hev_sum]⟩
  have hdiag : (postState ρ Λ x).uConj UA = MState.ofClassical dist := by
    apply MState.ext_m
    have hconj : ((postState ρ Λ x).uConj UA).m = UA.val * (postState ρ Λ x).m * UA.valᴴ := rfl
    rw [hconj, hpost_m, twoPointUnitary_conj_block]
    have hblock : V.val * ((p : ℂ) • N + (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * V.valᴴ =
        Matrix.diagonal (fun i => ((c + p * ev i : ℝ) : ℂ)) := by
      have hVV : V.val * V.valᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.property
      have ht1 : V.val * ((p : ℂ) • N) * V.valᴴ = (p : ℂ) • (V.val * N * V.valᴴ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul]
      have ht2 : V.val * ((c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) * V.valᴴ =
          (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hVV]
      rw [Matrix.mul_add, Matrix.add_mul, ht1, ht2, hV_diag]
      ext i j
      fin_cases i <;> fin_cases j <;> simp <;> ring
    rw [hblock]
    ext a₁ a₂
    change twoPointBlockMat (aZero n) (aOne n) (c : ℂ)
        (Matrix.diagonal (fun i => ((c + p * ev i : ℝ) : ℂ))) a₁ a₂ =
      if a₁ = a₂ then ((dist a₁ : ℝ) : ℂ) else 0
    by_cases ha₁0 : a₁ = aZero n
    · subst ha₁0
      by_cases ha₂0 : a₂ = aZero n
      · subst ha₂0; simp [twoPointBlockMat, dist]
      · by_cases ha₂1 : a₂ = aOne n
        · subst ha₂1; simp [twoPointBlockMat, hne, hne.symm]
        · simp [twoPointBlockMat, ha₂0, Ne.symm ha₂0]
    · by_cases ha₁1 : a₁ = aOne n
      · subst ha₁1
        by_cases ha₂0 : a₂ = aZero n
        · subst ha₂0; simp [twoPointBlockMat, hne.symm]
        · by_cases ha₂1 : a₂ = aOne n
          · subst ha₂1; simp [twoPointBlockMat, dist, hne.symm]
          · simp [twoPointBlockMat, ha₂0, ha₂1, Ne.symm ha₂1, hne.symm]
      · by_cases ha : a₁ = a₂
        · subst ha; simp [twoPointBlockMat, dist, ha₁0, ha₁1]
        · simp [twoPointBlockMat, ha₁0, ha₁1, ha]
  have hS_post : Sᵥₙ (postState ρ Λ x) =
      ((2 : ℝ) ^ (n - 1) - 2) * Real.negMulLog c +
        Real.negMulLog (c + p * ev 0) + Real.negMulLog (c + p * ev 1) := by
    have hu : Sᵥₙ ((postState ρ Λ x).uConj UA) = Sᵥₙ (postState ρ Λ x) :=
      congrArg Hₛ (MState.uConj_spectrum_eq (postState ρ Λ x) UA)
    rw [← hu, hdiag, Sᵥₙ_ofClassical]
    change ∑ a : Fin (2 ^ (n - 1)), Real.negMulLog (dist a : ℝ) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ (aZero n))]
    have ha1_mem : aOne n ∈ Finset.univ.erase (aZero n) :=
      Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ _⟩
    rw [← Finset.add_sum_erase _ _ ha1_mem]
    have h0 : Real.negMulLog (dist (aZero n) : ℝ) = Real.negMulLog (c + p * ev 0) := by
      simp [dist]
    have h1 : Real.negMulLog (dist (aOne n) : ℝ) = Real.negMulLog (c + p * ev 1) := by
      simp [dist, hne.symm]
    have hrest :
        ∑ a ∈ (Finset.univ.erase (aZero n)).erase (aOne n), Real.negMulLog (dist a : ℝ) =
        ((2 : ℝ) ^ (n - 1) - 2) * Real.negMulLog c := by
      have hcongr :
          ∑ a ∈ (Finset.univ.erase (aZero n)).erase (aOne n), Real.negMulLog (dist a : ℝ) =
          ∑ _a ∈ (Finset.univ.erase (aZero n)).erase (aOne n), Real.negMulLog c := by
        refine Finset.sum_congr rfl fun a ha => ?_
        have hna1 : a ≠ aOne n := (Finset.mem_erase.mp ha).1
        have hna0 : a ≠ aZero n := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
        simp [dist, hna0, hna1]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem ha1_mem,
        Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul]
      have hcard_sub : ((2 ^ (n - 1) - 1 - 1 : ℕ) : ℝ) = (2 : ℝ) ^ (n - 1) - 2 := by
        have h2 := two_le_two_pow_pred hn
        rw [Nat.sub_sub, Nat.cast_sub h2]
        push_cast; ring
      rw [hcard_sub]
    rw [h0, h1, hrest]; ring
  -- Apply 1D concavity of `Real.negMulLog` on `[0, ∞)`:
  -- `negMulLog (c + p * μ) + negMulLog (c + p * (1 - μ)) ≥ negMulLog c + negMulLog (c + p)`.
  have hconc := Real.concaveOn_negMulLog
  have hc_mem : c ∈ Set.Ici (0 : ℝ) := hc_nn
  have hcp_mem : c + p ∈ Set.Ici (0 : ℝ) := add_nonneg hc_nn hp0
  have h1 : (1 - ev 0) * Real.negMulLog c + ev 0 * Real.negMulLog (c + p) ≤
      Real.negMulLog (c + p * ev 0) := by
    have hcomb := hconc.2 hc_mem hcp_mem (sub_nonneg.mpr hev0_le) (hev_nn 0) (by ring)
    have harg : (1 - ev 0) • c + ev 0 • (c + p) = c + p * ev 0 := by simp; ring
    rw [harg] at hcomb
    simpa [smul_eq_mul] using hcomb
  have h2 : ev 0 * Real.negMulLog c + (1 - ev 0) * Real.negMulLog (c + p) ≤
      Real.negMulLog (c + p * ev 1) := by
    have hcomb := hconc.2 hc_mem hcp_mem (hev_nn 0) (sub_nonneg.mpr hev0_le) (by ring)
    have harg : ev 0 • c + (1 - ev 0) • (c + p) = c + p * ev 1 := by
      rw [hev1_eq]; simp; ring
    rw [harg] at hcomb
    simpa [smul_eq_mul] using hcomb
  have hcp_eq : c + p = (1 + ((2 : ℝ) ^ (n - 1) - 1) * p) / (2 : ℝ) ^ (n - 1) := by
    dsimp only [c]; field_simp; ring
  rw [hS_post, nWernerCondEntropyNat, ← hcp_eq]
  change ((2 : ℝ) ^ (n - 1) - 1) * Real.negMulLog c + Real.negMulLog (c + p) ≤ _
  linarith

/-- Orthogonal projective measurement basis Eq. (5) on qubit `B`:
`|u⟩ = cos θ |0⟩ + e^{iφ} sin θ |1⟩`, `|v⟩ = sin θ |0⟩ - e^{iφ} cos θ |1⟩`. -/
def projMeasUnitary (θ φ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  let c : ℂ := Real.cos θ
  let s : ℂ := Real.sin θ
  let e : ℂ := Complex.exp (Complex.I * φ)
  ⟨![![c, s], ![e * s, -(e * c)]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hcs : c * c + s * s = 1 := by
      dsimp only [c, s]
      norm_cast
      rw [← sq, ← sq]
      exact Real.cos_sq_add_sin_sq θ
    have he : e * (starRingEnd ℂ) e = 1 := by
      have : (starRingEnd ℂ) e = Complex.exp (-(Complex.I * φ)) := by
        simp only [e, ← Complex.exp_conj, map_mul, Complex.conj_I,
          Complex.conj_ofReal, neg_mul]
      rw [this, ← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
    have hc_conj : (starRingEnd ℂ) c = c := Complex.conj_ofReal _
    have hs_conj : (starRingEnd ℂ) s = s := Complex.conj_ofReal _
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply, hc_conj, hs_conj]
    · exact hcs
    · ring
    · ring
    · calc
        e * s * ((starRingEnd ℂ) e * s) + e * c * ((starRingEnd ℂ) e * c)
          = (e * (starRingEnd ℂ) e) * (c * c + s * s) := by ring
        _ = 1 := by rw [he, hcs, mul_one]⟩

/-- Rank-1 projective measurement POVM `{Π₁(θ, φ), Π₂(θ, φ)}` on qubit `B` (Eq. (5)). -/
def projMeasPOVM (θ φ : ℝ) : POVM (Fin 2) (Fin 2) where
  mats k :=
    let U := (projMeasUnitary θ φ).val
    ⟨Matrix.of fun i j => U i k * star (U j k), by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
      ext i j
      simp [Matrix.conjTranspose_apply, mul_comm]⟩
  nonneg k := by
    rw [HermitianMat.zero_le_iff]
    let v : Fin 2 → ℂ := fun i => (projMeasUnitary θ φ).val i k
    change (Matrix.of fun i j => v i * star (v j)).PosSemidef
    have hmat : Matrix.of (fun i j => v i * star (v j)) = Matrix.vecMulVec v (star v) := by
      ext i j; rfl
    rw [hmat]
    exact Matrix.posSemidef_vecMulVec_self_star v
  normalized := by
    apply HermitianMat.ext
    ext i j
    change (∑ k : Fin 2, Matrix.of (fun r c => (projMeasUnitary θ φ).val r k *
      star ((projMeasUnitary θ φ).val c k))) i j = (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    have hU : (projMeasUnitary θ φ).val * (projMeasUnitary θ φ).valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff.mp (projMeasUnitary θ φ).property
    have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M i j) hU
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply] using hij

/-- Measurement independence of projective conditional entropy (Eqs. (19)–(34)):
for EVERY `(θ, φ)` and both outcomes `k ∈ {0, 1}`, `p_k = 1 / 2` and
`Sᵥₙ(ρ_{A|Π_k(θ, φ)}) = nWernerCondEntropyNat n p`, independent of `θ` and `φ`. -/
theorem nWernerState_projMeas_exact (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (θ φ : ℝ) :
    let ρ := nWernerState n hn p hp0 hp1
    let Λ := projMeasPOVM θ φ
    (∀ k : Fin 2, (povmOutcomeProb ρ Λ k : ℝ) = 1 / 2) ∧
    (∀ k : Fin 2, Sᵥₙ (postState ρ Λ k) = nWernerCondEntropyNat n p) ∧
    (∑ k : Fin 2, (povmOutcomeProb ρ Λ k : ℝ) * Sᵥₙ (postState ρ Λ k)) =
      nWernerCondEntropyNat n p := by
  intro ρ Λ
  have htr_one : ∀ k : Fin 2, ((Λ.mats k).trace) = 1 := by
    intro k
    rw [HermitianMat.trace_eq_re_trace]
    have hU : (projMeasUnitary θ φ).valᴴ * (projMeasUnitary θ φ).val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (projMeasUnitary θ φ).property
    have hkk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M k k) hU
    have htrC : (Λ.mats k).mat.trace = 1 := by
      change (Matrix.of fun i j => (projMeasUnitary θ φ).val i k *
        star ((projMeasUnitary θ φ).val j k)).trace = 1
      simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Matrix.conjTranspose_apply, mul_comm] using hkk
    rw [htrC]; simp
  have hprob : ∀ k : Fin 2, (povmOutcomeProb ρ Λ k : ℝ) = 1 / 2 := by
    intro k
    rw [nWernerState_povmOutcomeProb n hn p hp0 hp1 Λ k, htr_one k]
  -- Compute exact entropy of `postState ρ Λ k` using `V := (projMeasUnitary θ φ)ᵀ` (unitary).
  have hEnt : ∀ k : Fin 2, Sᵥₙ (postState ρ Λ k) = nWernerCondEntropyNat n p := by
    intro k
    have hpk_ne : (povmOutcomeProb ρ Λ k : ℝ) ≠ 0 := by rw [hprob k]; norm_num
    let U2 := (projMeasUnitary θ φ).val
    -- Unitary `V := U2ᴴᵀ` (i.e. conjugate of `U2`, so `Vᴴ = U2ᵀ`): check `Vᴴ * (E_k)ᵀ * V = |k⟩⟨k|`!
    -- Wait: `(E_k)ᵀ = (u_k u_kᴴ)ᵀ = (star u_k) (star u_k)ᴴ`, where `u_k` is column `k` of `U2`.
    -- Since columns of `U2` are orthonormal, columns of `star U2` (entrywise conjugate) are
    -- orthonormal, i.e., `V := (U2ᴴ)ᵀ` is unitary and `Vᴴ * (E_k)ᵀ * V = Matrix.single k k 1`!
    let V : Matrix.unitaryGroup (Fin 2) ℂ :=
      ⟨U2.map (starRingEnd ℂ), by
        rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
        have hU : U2 * U2ᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff.mp (projMeasUnitary θ φ).property
        ext i j
        have hij := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (starRingEnd ℂ) (M i j)) hU
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, map_sum, map_mul,
          Matrix.one_apply] using hij⟩
    have hne := aZero_ne_aOne hn
    let c : ℝ := (1 - p) / (2 : ℝ) ^ (n - 1)
    have hpost_m : (postState ρ Λ k).m =
        twoPointBlockMat (aZero n) (aOne n) (c : ℂ)
          ((p : ℂ) • (Λ.mats k).matᵀ + (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) := by
      have hdef : (postState ρ Λ k).m = ((povmOutcomeProb ρ Λ k : ℝ)⁻¹ : ℝ) • unnormPostMat ρ (Λ.mats k) := by
        unfold postState
        split_ifs with h
        · exact absurd h hpk_ne
        · rfl
      rw [hdef, nWernerState_unnormPostMat n hn p hp0 hp1 (Λ.mats k), hprob k]
      have htrC : (Λ.mats k).mat.trace = 1 := by
        have hU : U2ᴴ * U2 = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            Matrix.mem_unitaryGroup_iff'.mp (projMeasUnitary θ φ).property
        have hkk := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => M k k) hU
        change (Matrix.of fun i j => U2 i k * star (U2 j k)).trace = 1
        simpa [Matrix.trace, Matrix.diag, Matrix.mul_apply,
          Matrix.conjTranspose_apply, mul_comm] using hkk
      have hc_eq : (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((((1 - p) / (2 : ℝ) ^ n : ℝ) : ℂ) * (Λ.mats k).mat.trace) =
          (c : ℂ) := by
        rw [htrC, mul_one]
        have hreal : (1 / 2 : ℝ)⁻¹ * ((1 - p) / (2 : ℝ) ^ n) = c := by
          dsimp only [c]
          rw [← two_pow_pred_mul_two_real hn]
          field_simp
        exact_mod_cast hreal
      have hp_eq : ∀ z : ℂ, (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) * ((((p / 2 : ℝ) : ℂ)) * z) = (p : ℂ) * z := by
        intro z
        have hsc : (((1 / 2 : ℝ)⁻¹ : ℝ) : ℂ) * (((p / 2 : ℝ) : ℂ)) = (p : ℂ) := by
          norm_cast; ring
        rw [← mul_assoc, hsc]
      ext a₁ a₂
      rw [Matrix.smul_apply, Complex.real_smul]
      simp only [twoPointBlockMat, Matrix.of_apply, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply, smul_eq_mul, Matrix.transpose_apply]
      by_cases ha₁0 : a₁ = aZero n
      · subst ha₁0
        by_cases ha₂0 : a₂ = aZero n
        · subst ha₂0
          simp only [↓reduceIte, mul_one, mul_add, Matrix.cons_val_zero]
          rw [hp_eq, hc_eq]
        · by_cases ha₂1 : a₂ = aOne n
          · subst ha₂1
            simp only [hne.symm, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            rw [hp_eq]
          · simp [ha₂0, ha₂1]
      · by_cases ha₁1 : a₁ = aOne n
        · subst ha₁1
          by_cases ha₂0 : a₂ = aZero n
          · subst ha₂0
            simp only [hne.symm, ↓reduceIte, Fin.reduceEq, mul_zero, add_zero, Matrix.cons_val_zero,
              Matrix.cons_val_one]
            rw [hp_eq]
          · by_cases ha₂1 : a₂ = aOne n
            · subst ha₂1
              simp only [hne.symm, ↓reduceIte, mul_one, mul_add, Matrix.cons_val_zero,
                Matrix.cons_val_one]
              rw [hp_eq, hc_eq]
            · simp [ha₂0, ha₂1]
        · by_cases ha : a₁ = a₂
          · subst ha
            simp only [ha₁0, ha₁1, ↓reduceIte]
            exact hc_eq
          · simp [ha₁0, ha₁1, ha]
    have hV_diag : (star V).val * (Λ.mats k).matᵀ * (star V).valᴴ =
        Matrix.diagonal (fun i : Fin 2 => if i = k then (1 : ℂ) else 0) := by
      have hU : U2ᴴ * U2 = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using
          Matrix.mem_unitaryGroup_iff'.mp (projMeasUnitary θ φ).property
      have hVstar : (star V).val = V.valᴴ := rfl
      rw [hVstar, Matrix.conjTranspose_conjTranspose]
      ext i j
      have hfactor :
          (V.valᴴ * (Λ.mats k).matᵀ * V.val) i j =
            (∑ r : Fin 2, V.valᴴ i r * star (U2 r k)) * (∑ s : Fin 2, U2 s k * V.val s j) := by
        have hmat : ∀ r s : Fin 2, (Λ.mats k).matᵀ r s = star (U2 r k) * U2 s k := by
          intro r s
          change U2 s k * star (U2 r k) = _
          ring
        simp only [Matrix.mul_apply, hmat, Fin.sum_univ_two]
        ring
      rw [hfactor]
      have hleft : ∑ r : Fin 2, V.valᴴ i r * star (U2 r k) = if i = k then 1 else 0 := by
        have hik := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (starRingEnd ℂ) (M i k)) hU
        have hstep : ∑ r : Fin 2, V.valᴴ i r * star (U2 r k) =
            (starRingEnd ℂ) (∑ r : Fin 2, U2ᴴ i r * U2 r k) := by
          simp only [map_sum, map_mul, Matrix.conjTranspose_apply, V, Matrix.map_apply,
            Complex.star_def, starRingEnd_self_apply]
        rw [hstep]
        simpa [Matrix.mul_apply, Matrix.one_apply] using hik
      have hright : ∑ s : Fin 2, U2 s k * V.val s j = if k = j then 1 else 0 := by
        have hkj := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (starRingEnd ℂ) (M k j)) hU
        have hstep : ∑ s : Fin 2, U2 s k * V.val s j =
            (starRingEnd ℂ) (∑ s : Fin 2, U2ᴴ k s * U2 s j) := by
          simp only [map_sum, map_mul, Matrix.conjTranspose_apply, V, Matrix.map_apply,
            Complex.star_def, starRingEnd_self_apply]
        rw [hstep]
        simpa [Matrix.mul_apply, Matrix.one_apply] using hkj
      rw [hleft, hright, Matrix.diagonal_apply]
      by_cases hij : i = j
      · subst hij; by_cases hik : i = k <;> simp [hik]
      · by_cases hik : i = k
        · subst hik; simp [hij]
        · simp [hik, hij]
    -- Lift `star V` to `UA` on `Fin (2^(n-1))`.
    let UA := twoPointUnitary (aZero n) (aOne n) hne (star V)
    have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hL_ge2 : (2 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast two_le_two_pow_pred hn
    have hc_nn : 0 ≤ c := div_nonneg (sub_nonneg.mpr hp1) hL_pos.le
    have hc_le1 : c ≤ 1 := by dsimp only [c]; rw [div_le_one hL_pos]; linarith
    have hcp_nn : 0 ≤ c + p := add_nonneg hc_nn hp0
    have hcp_le1 : c + p ≤ 1 := by
      dsimp only [c]; rw [div_add' _ _ _ hL_pos.ne', div_le_one hL_pos]; nlinarith
    let peak : Fin (2 ^ (n - 1)) := if k = 0 then aZero n else aOne n
    let dist : ProbDistribution (Fin (2 ^ (n - 1))) :=
      ⟨fun a =>
        if a = peak then ⟨c + p, ⟨hcp_nn, hcp_le1⟩⟩ else ⟨c, ⟨hc_nn, hc_le1⟩⟩, by
        have hcoe : ∀ a : Fin (2 ^ (n - 1)),
            (((if a = peak then (⟨c + p, ⟨hcp_nn, hcp_le1⟩⟩ : Prob)
              else (⟨c, ⟨hc_nn, hc_le1⟩⟩ : Prob)) : Prob) : ℝ) =
            c + (if a = peak then p else 0) := fun a => by split_ifs <;> simp
        simp_rw [hcoe]
        rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
          Finset.sum_ite_eq', nsmul_eq_mul]
        simp only [Finset.mem_univ, ↓reduceIte]
        have hsumc : ((2 ^ (n - 1) : ℕ) : ℝ) * c = 1 - p := by
          dsimp only [c]; push_cast; field_simp
        rw [hsumc]; ring⟩
    have hdiag : (postState ρ Λ k).uConj UA = MState.ofClassical dist := by
      apply MState.ext_m
      have hconj : ((postState ρ Λ k).uConj UA).m = UA.val * (postState ρ Λ k).m * UA.valᴴ := rfl
      rw [hconj, hpost_m, twoPointUnitary_conj_block]
      have hVV : (star V).val * (star V).valᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp (star V).property
      have hblock :
          (star V).val * ((p : ℂ) • (Λ.mats k).matᵀ + (c : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *
            (star V).valᴴ =
          Matrix.diagonal (fun i : Fin 2 => if i = k then ((c + p : ℝ) : ℂ) else (c : ℂ)) := by
        rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
          Matrix.smul_mul, Matrix.mul_one, hV_diag, hVV]
        ext i j
        fin_cases i <;> fin_cases j <;> fin_cases k <;>
          simp <;> ring
      rw [hblock]
      ext a₁ a₂
      change twoPointBlockMat (aZero n) (aOne n) (c : ℂ)
          (Matrix.diagonal (fun i : Fin 2 => if i = k then ((c + p : ℝ) : ℂ) else (c : ℂ))) a₁ a₂ =
        if a₁ = a₂ then ((dist a₁ : ℝ) : ℂ) else 0
      by_cases ha₁0 : a₁ = aZero n
      · subst ha₁0
        by_cases ha₂0 : a₂ = aZero n
        · subst ha₂0; fin_cases k <;> simp [twoPointBlockMat, dist, peak, hne]
        · by_cases ha₂1 : a₂ = aOne n
          · subst ha₂1; simp [twoPointBlockMat, hne, hne.symm]
          · simp [twoPointBlockMat, ha₂0, Ne.symm ha₂0]
      · by_cases ha₁1 : a₁ = aOne n
        · subst ha₁1
          by_cases ha₂0 : a₂ = aZero n
          · subst ha₂0; simp [twoPointBlockMat, hne.symm]
          · by_cases ha₂1 : a₂ = aOne n
            · subst ha₂1; fin_cases k <;> simp [twoPointBlockMat, dist, peak, hne.symm]
            · simp [twoPointBlockMat, ha₂0, ha₂1, Ne.symm ha₂1, hne.symm]
        · by_cases ha : a₁ = a₂
          · subst ha
            have hnp : a₁ ≠ peak := by fin_cases k <;> simp [peak, ha₁0, ha₁1]
            simp [twoPointBlockMat, dist, ha₁0, ha₁1, hnp]
          · simp [twoPointBlockMat, ha₁0, ha₁1, ha]
    have hu : Sᵥₙ ((postState ρ Λ k).uConj UA) = Sᵥₙ (postState ρ Λ k) :=
      congrArg Hₛ (MState.uConj_spectrum_eq (postState ρ Λ k) UA)
    rw [← hu, hdiag, Sᵥₙ_ofClassical]
    change ∑ a : Fin (2 ^ (n - 1)), Real.negMulLog (dist a : ℝ) = _
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ peak)]
    have h0 : Real.negMulLog (dist peak : ℝ) = Real.negMulLog (c + p) := by simp [dist]
    have hrest :
        ∑ a ∈ Finset.univ.erase peak, Real.negMulLog (dist a : ℝ) =
        ((2 : ℝ) ^ (n - 1) - 1) * Real.negMulLog c := by
      have hcongr :
          ∑ a ∈ Finset.univ.erase peak, Real.negMulLog (dist a : ℝ) =
          ∑ _a ∈ Finset.univ.erase peak, Real.negMulLog c := by
        refine Finset.sum_congr rfl fun a ha => ?_
        simp [dist, Finset.ne_of_mem_erase ha]
      rw [hcongr, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Nat.cast_sub (Nat.one_le_pow _ _ (by norm_num))]
      push_cast; rfl
    have hcp_eq : c + p = (1 + ((2 : ℝ) ^ (n - 1) - 1) * p) / (2 : ℝ) ^ (n - 1) := by
      dsimp only [c]; field_simp; ring
    rw [h0, hrest, hcp_eq, nWernerCondEntropyNat]
    ring
  refine ⟨hprob, hEnt, ?_⟩
  rw [Fin.sum_univ_two, hprob 0, hprob 1, hEnt 0, hEnt 1]
  ring

/-- Main Theorem of Section 2 (Eq. (35)): the exact general-POVM quantum discord `D_bit` of the
generalized `n`-qubit Werner state `ρ_{W_AB}` equals `nWernerDiscordFormula n p`, achieved by
every single-qubit projective measurement `{Π₁(θ, φ), Π₂(θ, φ)}`. -/
theorem nWernerState_quantumDiscord_exact (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let ρ := nWernerState n hn p hp0 hp1
    classicalCorr ρ = Sᵥₙ ρ.traceRight - nWernerCondEntropyNat n p ∧
    quantumDiscord ρ = Real.log 2 - nWernerJointEntropyNat n p + nWernerCondEntropyNat n p ∧
    D_bit ρ = nWernerDiscordFormula n p := by
  intro ρ
  let target : ℝ := Sᵥₙ ρ.traceRight - nWernerCondEntropyNat n p
  -- Upper bound on `classicalCorr ρ`: every finite-outcome POVM achieves `≤ target`.
  have hle_all : ∀ (m : ℕ+) (Λ : POVM (Fin m) (Fin 2)),
      qMutualInfo (qcState ρ Λ) ≤ target := by
    intro m Λ
    rw [qMutualInfo_qcState_eq_povmHolevo]
    unfold povmHolevo target
    have hsum_ge : nWernerCondEntropyNat n p ≤
        ∑ x : Fin m, (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x) := by
      have hterm : ∀ x : Fin m,
          (povmOutcomeProb ρ Λ x : ℝ) * nWernerCondEntropyNat n p ≤
            (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x) := by
        intro x
        by_cases hx : (povmOutcomeProb ρ Λ x : ℝ) = 0
        · simp [hx]
        · exact mul_le_mul_of_nonneg_left
            (nWernerState_postState_entropy_ge n hn p hp0 hp1 Λ x hx)
            (povmOutcomeProb ρ Λ x).zero_le
      calc
        nWernerCondEntropyNat n p
          = (∑ x : Fin m, (povmOutcomeProb ρ Λ x : ℝ)) * nWernerCondEntropyNat n p := by
              rw [(povmOutcomeProb ρ Λ).normalized, one_mul]
        _ = ∑ x : Fin m, (povmOutcomeProb ρ Λ x : ℝ) * nWernerCondEntropyNat n p := by
              rw [Finset.sum_mul]
        _ ≤ ∑ x : Fin m, (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x) :=
              Finset.sum_le_sum fun x _ => hterm x
    linarith
  have hJ_le : classicalCorr ρ ≤ target := by
    unfold classicalCorr
    refine ciSup_le fun m => ?_
    have : Nonempty (POVM (Fin m) (Fin 2)) :=
      ⟨⟨fun x => if x = ⟨0, m.pos⟩ then 1 else 0,
        fun x => by split_ifs <;> simp,
        by rw [Finset.sum_ite_eq']; simp only [Finset.mem_univ, ↓reduceIte]⟩⟩
    refine ciSup_le fun Λ => ?_
    exact hle_all m Λ
  -- Lower bound: projective measurement `projMeasPOVM 0 0` achieves `target`.
  have hJ_ge : target ≤ classicalCorr ρ := by
    have hach : qMutualInfo (qcState ρ (projMeasPOVM 0 0)) = target := by
      rw [qMutualInfo_qcState_eq_povmHolevo]
      unfold povmHolevo target
      rw [(nWernerState_projMeas_exact n hn p hp0 hp1 0 0).2.2]
    rw [← hach]
    exact qMutualInfo_qcState_le_classicalCorr ρ (projMeasPOVM 0 0)
  have hJ : classicalCorr ρ = target := le_antisymm hJ_le hJ_ge
  have hD : quantumDiscord ρ =
      Real.log 2 - nWernerJointEntropyNat n p + nWernerCondEntropyNat n p := by
    unfold quantumDiscord qMutualInfo
    rw [hJ]
    dsimp only [target]
    rw [(nWernerState_traceLeft n hn p hp0 hp1).2.1,
      (nWernerState_joint_entropy n hn p hp0 hp1).1]
    ring
  have hDbit : D_bit ρ = nWernerDiscordFormula n p := by
    unfold D_bit nWernerDiscordFormula
    rw [hD]
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    field_simp
  exact ⟨hJ, hD, hDbit⟩

/-! ## Section 4: Simplified Eq. (A.16), two-qubit recovery, and Thermodynamic Limit Lemma 1 -/

/-- Simplified closed-form Eq. (A.16) of Appendix A:
`D_n(p) = (1 / 2^n) (x log₂ x + y log₂ y - 2 z log₂ z)` with
`x = 1 - p`, `y = 1 + (2^n - 1) p`, `z = 1 + (2^(n-1) - 1) p`. -/
def nWernerDiscordA16 (n : ℕ) (p : ℝ) : ℝ :=
  let x := 1 - p
  let y := 1 + ((2 : ℝ) ^ n - 1) * p
  let z := 1 + ((2 : ℝ) ^ (n - 1) - 1) * p
  (x * Real.log x + y * Real.log y - 2 * z * Real.log z) / ((2 : ℝ) ^ n * Real.log 2)

/-- Exact equivalence between Eq. (35) and Appendix A Eq. (A.16) for all `n ≥ 2` and `p ∈ [0, 1]`. -/
theorem nWernerDiscordFormula_eq_A16 (n : ℕ) (hn : 2 ≤ n) (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    nWernerDiscordFormula n p = nWernerDiscordA16 n p := by
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h2pow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := two_pow_pred_mul_two_real hn
  have hlog2n : Real.log ((2 : ℝ) ^ n) = (n : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hlog2L : Real.log ((2 : ℝ) ^ (n - 1)) = ((n - 1 : ℕ) : ℝ) * Real.log 2 := by rw [Real.log_pow]
  have hcast_n : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
  -- Helper: `negMulLog (u / d) = (-u * log u + u * log d) / d` for `u ≥ 0`, `d > 0`.
  have hNML_div : ∀ (u d : ℝ), 0 ≤ u → 0 < d →
      Real.negMulLog (u / d) = (-u * Real.log u + u * Real.log d) / d := by
    intro u d hu hd
    rcases eq_or_lt_of_le hu with rfl | hu_pos
    · simp [Real.negMulLog]
    · unfold Real.negMulLog
      rw [Real.log_div hu_pos.ne' hd.ne']
      ring
  have hx_nn : 0 ≤ 1 - p := sub_nonneg.mpr hp1
  have hy_nn : 0 ≤ 1 + ((2 : ℝ) ^ n - 1) * p := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
    nlinarith
  have hz_nn : 0 ≤ 1 + ((2 : ℝ) ^ (n - 1) - 1) * p := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by exact_mod_cast Nat.one_le_pow (n - 1) 2 (by norm_num)
    nlinarith
  unfold nWernerDiscordFormula nWernerJointEntropyNat nWernerCondEntropyNat nWernerDiscordA16
  rw [hNML_div _ _ hx_nn h2n_pos, hNML_div _ _ hy_nn h2n_pos,
      hNML_div _ _ hx_nn hL_pos, hNML_div _ _ hz_nn hL_pos,
      hlog2n, hlog2L, hcast_n]
  rw [← h2pow]
  field_simp [hL_pos.ne', hlog2]
  ring

/-- Endpoint values `D_n(0) = 0` and `D_n(1) = 1` for every `n ≥ 2`. -/
theorem nWernerDiscordFormula_zero_one (n : ℕ) (hn : 2 ≤ n) :
    nWernerDiscordFormula n 0 = 0 ∧ nWernerDiscordFormula n 1 = 1 := by
  have h0 : nWernerDiscordFormula n 0 = 0 := by
    rw [nWernerDiscordFormula_eq_A16 n hn 0 le_rfl (by norm_num)]
    simp [nWernerDiscordA16]
  have h1 : nWernerDiscordFormula n 1 = 1 := by
    rw [nWernerDiscordFormula_eq_A16 n hn 1 (by norm_num) le_rfl]
    unfold nWernerDiscordA16
    simp only [sub_self, zero_mul, zero_add, mul_one, add_sub_cancel]
    rw [Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    have h2pow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := two_pow_pred_mul_two_real hn
    have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
    rw [← h2pow]
    field_simp [hL_pos.ne', hlog2]
    ring
  exact ⟨h0, h1⟩

/-- Self-consistency check for `n = 2` (Sec. 2, p. 7): recovers the two-qubit Werner state
quantum discord `((1 - p) log₂(1 - p) + (1 + 3p) log₂(1 + 3p) - 2(1 + p) log₂(1 + p)) / 4`. -/
theorem nWernerDiscord_twoQubit (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    D_bit (nWernerState 2 le_rfl p hp0 hp1) =
      ((1 - p) * Real.log (1 - p) + (1 + 3 * p) * Real.log (1 + 3 * p) -
        2 * (1 + p) * Real.log (1 + p)) / (4 * Real.log 2) := by
  rw [(nWernerState_quantumDiscord_exact 2 le_rfl p hp0 hp1).2.2,
    nWernerDiscordFormula_eq_A16 2 le_rfl p hp0 hp1]
  unfold nWernerDiscordA16
  norm_num

/-- Helper: `(n : ℝ) / 2^n → 0` as `n → ∞`. -/
private lemma tendsto_nat_div_two_pow :
    Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ => (n : ℝ) * ((2 : ℝ)⁻¹) ^ n) atTop (nhds 0) := by
    have hlim := tendsto_pow_const_mul_const_pow_of_lt_one (k := 1) (r := (2 : ℝ)⁻¹)
      (by positivity) (by norm_num)
    simpa [pow_one] using hlim
  refine h1.congr fun n => ?_
  rw [inv_pow, div_eq_mul_inv]

/-- Helper: `(1 : ℝ) / 2^n → 0` as `n → ∞`. -/
private lemma tendsto_one_div_two_pow :
    Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0) := by
  have h := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (2 : ℝ)⁻¹) (by positivity) (by norm_num)
  refine h.congr fun n => ?_
  rw [inv_pow, one_div]

/-- **Lemma 1 (Eq. (41), Section 3)**: in the thermodynamic limit `n → ∞`, the quantum discord of
the generalized `n`-qubit Werner state converges to the straight line with unit slope `p` for
every mixing probability `p ∈ [0, 1]`. -/
theorem tendsto_nWernerDiscord_atTop (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    Tendsto (fun n : ℕ => nWernerDiscordFormula n p) atTop (nhds p) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp_pos
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (nWernerDiscordFormula_zero_one n hn).1.symm
  rcases eq_or_lt_of_le hp1 with rfl | hp_lt1
  · refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact (nWernerDiscordFormula_zero_one n hn).2.symm
  -- Interior case `0 < p < 1`: rewrite via Eq. (A.16) and factor out `2^n` and `2^(n-1)`.
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  let a : ℕ → ℝ := fun n => p + (1 - p) / (2 : ℝ) ^ n
  let b : ℕ → ℝ := fun n => p + (1 - p) / (2 : ℝ) ^ (n - 1)
  have hRewrite : ∀ n : ℕ, 2 ≤ n →
      nWernerDiscordFormula n p =
        p + (1 - p) * ((2 - (n : ℝ)) / (2 : ℝ) ^ n) +
          ((1 - p) * Real.log (1 - p) / Real.log 2) * (1 / (2 : ℝ) ^ n) +
          (a n * Real.log (a n) - b n * Real.log (b n)) / Real.log 2 := by
    intro n hn
    rw [nWernerDiscordFormula_eq_A16 n hn p hp0 hp1]
    dsimp only [nWernerDiscordA16]
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have h2pow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := two_pow_pred_mul_two_real hn
    have ha_pos : 0 < a n := by
      dsimp only [a]; positivity
    have hb_pos : 0 < b n := by
      dsimp only [b]; positivity
    have hy_eq : 1 + ((2 : ℝ) ^ n - 1) * p = (2 : ℝ) ^ n * a n := by
      dsimp only [a]; field_simp; ring
    have hz_eq : 1 + ((2 : ℝ) ^ (n - 1) - 1) * p = (2 : ℝ) ^ (n - 1) * b n := by
      dsimp only [b]; field_simp; ring
    rw [hy_eq, hz_eq, Real.log_mul h2n_pos.ne' ha_pos.ne', Real.log_mul hL_pos.ne' hb_pos.ne',
      Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    dsimp only [a, b]
    rw [← h2pow]
    field_simp [hL_pos.ne', hlog2]
    ring
  have ha_lim : Tendsto a atTop (nhds p) := by
    have h := (tendsto_const_nhds (x := p)).add
      ((tendsto_const_nhds (x := 1 - p)).mul tendsto_one_div_two_pow)
    refine (by simpa using h : Tendsto (fun n : ℕ => p + (1 - p) * (1 / (2 : ℝ) ^ n)) atTop (nhds p)).congr fun n => ?_
    dsimp only [a]; ring
  have hb_lim : Tendsto b atTop (nhds p) := by
    have hshift : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ (n - 1)) atTop (nhds 0) :=
      tendsto_one_div_two_pow.comp (tendsto_sub_atTop_nat 1)
    have h := (tendsto_const_nhds (x := p)).add
      ((tendsto_const_nhds (x := 1 - p)).mul hshift)
    refine (by simpa using h : Tendsto (fun n : ℕ => p + (1 - p) * (1 / (2 : ℝ) ^ (n - 1))) atTop (nhds p)).congr fun n => ?_
    dsimp only [b]; ring
  have h1 : Tendsto (fun n : ℕ => (1 - p) * ((2 - (n : ℝ)) / (2 : ℝ) ^ n)) atTop (nhds 0) := by
    have hdiff : Tendsto (fun n : ℕ => 2 * ((1 : ℝ) / (2 : ℝ) ^ n) - (n : ℝ) / (2 : ℝ) ^ n)
        atTop (nhds (2 * 0 - 0)) :=
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_two_pow).sub tendsto_nat_div_two_pow
    have h0 : Tendsto (fun n : ℕ => (2 - (n : ℝ)) / (2 : ℝ) ^ n) atTop (nhds 0) := by
      refine (by simpa using hdiff :
        Tendsto (fun n : ℕ => 2 * ((1 : ℝ) / (2 : ℝ) ^ n) - (n : ℝ) / (2 : ℝ) ^ n) atTop (nhds 0)).congr fun n => ?_
      ring
    simpa using (tendsto_const_nhds (x := 1 - p)).mul h0
  have h2 : Tendsto (fun n : ℕ => ((1 - p) * Real.log (1 - p) / Real.log 2) * (1 / (2 : ℝ) ^ n))
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul tendsto_one_div_two_pow
      (a := (1 - p) * Real.log (1 - p) / Real.log 2)
  have h3 : Tendsto (fun n : ℕ => (a n * Real.log (a n) - b n * Real.log (b n)) / Real.log 2)
      atTop (nhds 0) := by
    have hcont : Continuous (fun t : ℝ => t * Real.log t) := Real.continuous_mul_log
    have hta : Tendsto (fun n => a n * Real.log (a n)) atTop (nhds (p * Real.log p)) :=
      (hcont.tendsto p).comp ha_lim
    have htb : Tendsto (fun n => b n * Real.log (b n)) atTop (nhds (p * Real.log p)) :=
      (hcont.tendsto p).comp hb_lim
    have hsub := (hta.sub htb).div_const (Real.log 2)
    simpa using hsub
  have htot : Tendsto (fun n : ℕ =>
      p + (1 - p) * ((2 - (n : ℝ)) / (2 : ℝ) ^ n) +
        ((1 - p) * Real.log (1 - p) / Real.log 2) * (1 / (2 : ℝ) ^ n) +
        (a n * Real.log (a n) - b n * Real.log (b n)) / Real.log 2) atTop (nhds p) := by
    have := ((tendsto_const_nhds (x := p)).add h1).add h2 |>.add h3
    simpa using this
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (hRewrite n hn).symm

/-! ## Section 5: Derivatives, slope limit Eq. (42), and Appendix A Strict Convexity -/

/-- Exact first derivative `∂D_n(p) / ∂p` (Eq. (A.18) simplified using `-1 + (2^n - 1) - 2(2^(n-1) - 1) = 0`). -/
def nWernerDiscordDeriv (n : ℕ) (p : ℝ) : ℝ :=
  (-Real.log (1 - p) + ((2 : ℝ) ^ n - 1) * Real.log (1 + ((2 : ℝ) ^ n - 1) * p) -
    2 * ((2 : ℝ) ^ (n - 1) - 1) * Real.log (1 + ((2 : ℝ) ^ (n - 1) - 1) * p)) /
    ((2 : ℝ) ^ n * Real.log 2)

/-- Exact second derivative `∂²D_n(p) / ∂p²` (Eqs. (A.24)–(A.31)). -/
def nWernerDiscordSecondDeriv (n : ℕ) (p : ℝ) : ℝ :=
  (2 : ℝ) ^ (n - 1) /
    (Real.log 2 * (1 - p) * (1 + ((2 : ℝ) ^ n - 1) * p) * (1 + ((2 : ℝ) ^ (n - 1) - 1) * p))

/-- Helper: derivative of `t ↦ (a + b * t) * log (a + b * t)` where `a + b * t ≠ 0`. -/
private lemma hasDerivAt_linear_mul_log (a b p : ℝ) (hne : a + b * p ≠ 0) :
    HasDerivAt (fun t => (a + b * t) * Real.log (a + b * t))
      (b * (1 + Real.log (a + b * p))) p := by
  have hlin : HasDerivAt (fun t => a + b * t) b p := by
    have := ((hasDerivAt_id' p).const_mul b).const_add a
    simpa using this
  have hlog : HasDerivAt (fun t => Real.log (a + b * t)) (b / (a + b * p)) p :=
    hlin.log hne
  have hmul := hlin.fun_mul hlog
  convert hmul using 1
  field_simp [hne]
  ring

/-- First-order derivative of `nWernerDiscordA16 n` on `(-1 / (2^n - 1), 1)` (Eqs. (A.17)–(A.18)). -/
theorem nWernerDiscordA16_hasDerivAt (n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp_lo : 0 < 1 + ((2 : ℝ) ^ n - 1) * p) (hp_hi : p < 1) :
    HasDerivAt (nWernerDiscordA16 n) (nWernerDiscordDeriv n p) p := by
  have h2pow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := two_pow_pred_mul_two_real hn
  have hx_pos : 0 < 1 - p := sub_pos.mpr hp_hi
  have hz_pos : 0 < 1 + ((2 : ℝ) ^ (n - 1) - 1) * p := by
    have h1 : 1 + ((2 : ℝ) ^ (n - 1) - 1) * p = ((1 - p) + (1 + ((2 : ℝ) ^ n - 1) * p)) / 2 := by
      rw [← h2pow]; ring
    linarith
  have hd1 := hasDerivAt_linear_mul_log 1 (-1) p (by linarith)
  have hd2 := hasDerivAt_linear_mul_log 1 ((2 : ℝ) ^ n - 1) p hp_lo.ne'
  have hd3 := hasDerivAt_linear_mul_log 1 ((2 : ℝ) ^ (n - 1) - 1) p hz_pos.ne'
  have hd_num : HasDerivAt
      (fun t => (1 + -1 * t) * Real.log (1 + -1 * t) +
        (1 + ((2 : ℝ) ^ n - 1) * t) * Real.log (1 + ((2 : ℝ) ^ n - 1) * t) -
        2 * ((1 + ((2 : ℝ) ^ (n - 1) - 1) * t) * Real.log (1 + ((2 : ℝ) ^ (n - 1) - 1) * t)))
      (-1 * (1 + Real.log (1 + -1 * p)) +
        ((2 : ℝ) ^ n - 1) * (1 + Real.log (1 + ((2 : ℝ) ^ n - 1) * p)) -
        2 * (((2 : ℝ) ^ (n - 1) - 1) * (1 + Real.log (1 + ((2 : ℝ) ^ (n - 1) - 1) * p)))) p :=
    (hd1.fun_add hd2).fun_sub (hd3.const_mul 2)
  have hd_div := hd_num.div_const ((2 : ℝ) ^ n * Real.log 2)
  have hfun_eq : (fun t => ((1 + -1 * t) * Real.log (1 + -1 * t) +
      (1 + ((2 : ℝ) ^ n - 1) * t) * Real.log (1 + ((2 : ℝ) ^ n - 1) * t) -
      2 * ((1 + ((2 : ℝ) ^ (n - 1) - 1) * t) * Real.log (1 + ((2 : ℝ) ^ (n - 1) - 1) * t))) /
      ((2 : ℝ) ^ n * Real.log 2)) = nWernerDiscordA16 n := by
    ext t; unfold nWernerDiscordA16; ring_nf
  rw [hfun_eq] at hd_div
  convert hd_div using 1
  unfold nWernerDiscordDeriv
  have hlin : (1 : ℝ) + -1 * p = 1 - p := by ring
  rw [hlin]
  have hcancel : -1 + ((2 : ℝ) ^ n - 1) - 2 * ((2 : ℝ) ^ (n - 1) - 1) = 0 := by
    rw [← h2pow]; ring
  have hnum_eq :
      -Real.log (1 - p) + ((2 : ℝ) ^ n - 1) * Real.log (1 + ((2 : ℝ) ^ n - 1) * p) -
        2 * ((2 : ℝ) ^ (n - 1) - 1) * Real.log (1 + ((2 : ℝ) ^ (n - 1) - 1) * p) =
      -1 * (1 + Real.log (1 - p)) +
        ((2 : ℝ) ^ n - 1) * (1 + Real.log (1 + ((2 : ℝ) ^ n - 1) * p)) -
        2 * (((2 : ℝ) ^ (n - 1) - 1) * (1 + Real.log (1 + ((2 : ℝ) ^ (n - 1) - 1) * p))) := by
    linear_combination -hcancel
  rw [hnum_eq]

/-- At `p = 0`, the derivative of `D_n` vanishes for every `n ≥ 2` (`(∂D_n/∂p)(0) = 0`).
Hence Eq. (42) (`lim_{n → ∞} ∂D_n/∂p = 1`) fails at `p = 0` and requires `p ∈ (0, 1)`. -/
theorem nWernerDiscordDeriv_at_zero (n : ℕ) (hn : 2 ≤ n) :
    HasDerivAt (nWernerDiscordA16 n) 0 0 ∧ nWernerDiscordDeriv n 0 = 0 := by
  have h0 : nWernerDiscordDeriv n 0 = 0 := by
    simp [nWernerDiscordDeriv]
  have hd := nWernerDiscordA16_hasDerivAt n hn 0 (by norm_num) (by norm_num)
  rw [h0] at hd
  exact ⟨hd, h0⟩

/-- **Slope saturation Eq. (42) on `(0, 1)`**: for every interior mixing probability `p ∈ (0, 1)`,
`lim_{n → ∞} (∂D_n/∂p)(p) = 1`. -/
theorem tendsto_nWernerDiscordDeriv_atTop (p : ℝ) (hp0 : 0 < p) (hp1 : p < 1) :
    Tendsto (fun n : ℕ => nWernerDiscordDeriv n p) atTop (nhds 1) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  let a : ℕ → ℝ := fun n => p + (1 - p) / (2 : ℝ) ^ n
  let b : ℕ → ℝ := fun n => p + (1 - p) / (2 : ℝ) ^ (n - 1)
  have hRewrite : ∀ n : ℕ, 2 ≤ n →
      nWernerDiscordDeriv n p =
        1 + ((n : ℝ) - 2) / (2 : ℝ) ^ n -
          (Real.log (1 - p) / Real.log 2) * (1 / (2 : ℝ) ^ n) +
          ((1 - 1 / (2 : ℝ) ^ n) * Real.log (a n) -
            (1 - 1 / (2 : ℝ) ^ (n - 1)) * Real.log (b n)) / Real.log 2 := by
    intro n hn
    unfold nWernerDiscordDeriv
    have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
    have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
    have h2pow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := two_pow_pred_mul_two_real hn
    have ha_pos : 0 < a n := by dsimp only [a]; positivity
    have hb_pos : 0 < b n := by dsimp only [b]; positivity
    have hy_eq : 1 + ((2 : ℝ) ^ n - 1) * p = (2 : ℝ) ^ n * a n := by
      dsimp only [a]; field_simp; ring
    have hz_eq : 1 + ((2 : ℝ) ^ (n - 1) - 1) * p = (2 : ℝ) ^ (n - 1) * b n := by
      dsimp only [b]; field_simp; ring
    rw [hy_eq, hz_eq, Real.log_mul h2n_pos.ne' ha_pos.ne', Real.log_mul hL_pos.ne' hb_pos.ne',
      Real.log_pow, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
    rw [← h2pow]
    field_simp [hL_pos.ne', hlog2]
    ring
  have ha_lim : Tendsto a atTop (nhds p) := by
    have h := (tendsto_const_nhds (x := p)).add
      ((tendsto_const_nhds (x := 1 - p)).mul tendsto_one_div_two_pow)
    refine (by simpa using h : Tendsto (fun n : ℕ => p + (1 - p) * (1 / (2 : ℝ) ^ n)) atTop (nhds p)).congr fun n => ?_
    dsimp only [a]; ring
  have hb_lim : Tendsto b atTop (nhds p) := by
    have hshift : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ (n - 1)) atTop (nhds 0) :=
      tendsto_one_div_two_pow.comp (tendsto_sub_atTop_nat 1)
    have h := (tendsto_const_nhds (x := p)).add
      ((tendsto_const_nhds (x := 1 - p)).mul hshift)
    refine (by simpa using h : Tendsto (fun n : ℕ => p + (1 - p) * (1 / (2 : ℝ) ^ (n - 1))) atTop (nhds p)).congr fun n => ?_
    dsimp only [b]; ring
  have h1 : Tendsto (fun n : ℕ => ((n : ℝ) - 2) / (2 : ℝ) ^ n) atTop (nhds 0) := by
    have h := tendsto_nat_div_two_pow.sub
      ((tendsto_const_nhds (x := (2 : ℝ))).mul tendsto_one_div_two_pow)
    refine (by simpa using h :
      Tendsto (fun n : ℕ => (n : ℝ) / (2 : ℝ) ^ n - 2 * ((1 : ℝ) / (2 : ℝ) ^ n)) atTop (nhds 0)).congr fun n => ?_
    ring
  have h2 : Tendsto (fun n : ℕ => (Real.log (1 - p) / Real.log 2) * (1 / (2 : ℝ) ^ n))
      atTop (nhds 0) := by
    simpa using tendsto_const_nhds.mul tendsto_one_div_two_pow (a := Real.log (1 - p) / Real.log 2)
  have h3 : Tendsto (fun n : ℕ =>
      ((1 - 1 / (2 : ℝ) ^ n) * Real.log (a n) -
        (1 - 1 / (2 : ℝ) ^ (n - 1)) * Real.log (b n)) / Real.log 2) atTop (nhds 0) := by
    have hshift : Tendsto (fun n : ℕ => (1 : ℝ) / (2 : ℝ) ^ (n - 1)) atTop (nhds 0) :=
      tendsto_one_div_two_pow.comp (tendsto_sub_atTop_nat 1)
    have hca : Tendsto (fun n => 1 - 1 / (2 : ℝ) ^ n) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub tendsto_one_div_two_pow
    have hcb : Tendsto (fun n => 1 - 1 / (2 : ℝ) ^ (n - 1)) atTop (nhds 1) := by
      simpa using tendsto_const_nhds.sub hshift
    have hla : Tendsto (fun n => Real.log (a n)) atTop (nhds (Real.log p)) :=
      (Real.continuousAt_log hp0.ne').tendsto.comp ha_lim
    have hlb : Tendsto (fun n => Real.log (b n)) atTop (nhds (Real.log p)) :=
      (Real.continuousAt_log hp0.ne').tendsto.comp hb_lim
    have hsub := ((hca.mul hla).sub (hcb.mul hlb)).div_const (Real.log 2)
    simpa using hsub
  have htot : Tendsto (fun n : ℕ =>
      1 + ((n : ℝ) - 2) / (2 : ℝ) ^ n -
        (Real.log (1 - p) / Real.log 2) * (1 / (2 : ℝ) ^ n) +
        ((1 - 1 / (2 : ℝ) ^ n) * Real.log (a n) -
          (1 - 1 / (2 : ℝ) ^ (n - 1)) * Real.log (b n)) / Real.log 2) atTop (nhds 1) := by
    have := (((tendsto_const_nhds (x := (1 : ℝ))).add h1).sub h2).add h3
    simpa using this
  refine htot.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (hRewrite n hn).symm

/-- **Appendix A (Eqs. (A.19)–(A.32))**: exact second derivative identity
`∂²D_n(p)/∂p² = 2^(n-1) / (ln 2 · (1 - p)(1 + (2^n - 1)p)(1 + (2^(n-1) - 1)p)) > 0`
for all `n ≥ 2` and `p ∈ (0, 1)`. -/
theorem nWernerDiscord_hasDerivAt_second (n : ℕ) (hn : 2 ≤ n) (p : ℝ)
    (hp0 : 0 < p) (hp1 : p < 1) :
    HasDerivAt (nWernerDiscordDeriv n) (nWernerDiscordSecondDeriv n p) p ∧
    0 < nWernerDiscordSecondDeriv n p := by
  have h2pow : (2 : ℝ) ^ (n - 1) * 2 = (2 : ℝ) ^ n := two_pow_pred_mul_two_real hn
  have hL_pos : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := by positivity
  have h2n_pos : (0 : ℝ) < (2 : ℝ) ^ n := by positivity
  have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  have hL_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (n - 1) := by
    exact_mod_cast Nat.one_le_pow (n - 1) 2 (by norm_num)
  have hx_pos : 0 < 1 - p := sub_pos.mpr hp1
  have hy_pos : 0 < 1 + ((2 : ℝ) ^ n - 1) * p := by nlinarith
  have hz_pos : 0 < 1 + ((2 : ℝ) ^ (n - 1) - 1) * p := by nlinarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hd1 : HasDerivAt (fun t => -Real.log (1 - t)) (1 / (1 - p)) p := by
    have hlin : HasDerivAt (fun t => 1 - t) (-1) p := by
      simpa using (hasDerivAt_id' p).const_sub 1
    have := (hlin.log hx_pos.ne').neg
    convert this using 1; ring
  have hd2 : HasDerivAt (fun t => ((2 : ℝ) ^ n - 1) * Real.log (1 + ((2 : ℝ) ^ n - 1) * t))
      (((2 : ℝ) ^ n - 1) ^ 2 / (1 + ((2 : ℝ) ^ n - 1) * p)) p := by
    have hlin : HasDerivAt (fun t => 1 + ((2 : ℝ) ^ n - 1) * t) ((2 : ℝ) ^ n - 1) p := by
      simpa using ((hasDerivAt_id' p).const_mul ((2 : ℝ) ^ n - 1)).const_add 1
    have := (hlin.log hy_pos.ne').const_mul ((2 : ℝ) ^ n - 1)
    convert this using 1; ring
  have hd3 : HasDerivAt (fun t => 2 * ((2 : ℝ) ^ (n - 1) - 1) *
        Real.log (1 + ((2 : ℝ) ^ (n - 1) - 1) * t))
      (2 * ((2 : ℝ) ^ (n - 1) - 1) ^ 2 / (1 + ((2 : ℝ) ^ (n - 1) - 1) * p)) p := by
    have hlin : HasDerivAt (fun t => 1 + ((2 : ℝ) ^ (n - 1) - 1) * t) ((2 : ℝ) ^ (n - 1) - 1) p := by
      simpa using ((hasDerivAt_id' p).const_mul ((2 : ℝ) ^ (n - 1) - 1)).const_add 1
    have := (hlin.log hz_pos.ne').const_mul (2 * ((2 : ℝ) ^ (n - 1) - 1))
    convert this using 1; ring
  have hd_tot := ((hd1.fun_add hd2).fun_sub hd3).div_const ((2 : ℝ) ^ n * Real.log 2)
  have hval :
      (1 / (1 - p) + ((2 : ℝ) ^ n - 1) ^ 2 / (1 + ((2 : ℝ) ^ n - 1) * p) -
        2 * ((2 : ℝ) ^ (n - 1) - 1) ^ 2 / (1 + ((2 : ℝ) ^ (n - 1) - 1) * p)) /
        ((2 : ℝ) ^ n * Real.log 2) =
      nWernerDiscordSecondDeriv n p := by
    unfold nWernerDiscordSecondDeriv
    rw [← h2pow] at hy_pos ⊢
    set L : ℝ := (2 : ℝ) ^ (n - 1)
    set x : ℝ := 1 - p
    set y : ℝ := 1 + (L * 2 - 1) * p
    set z : ℝ := 1 + (L - 1) * p
    have hD_ne : L * 2 * Real.log 2 ≠ 0 := by positivity
    have hR_ne : Real.log 2 * x * y * z ≠ 0 := by positivity
    rw [div_eq_div_iff hD_ne hR_ne]
    have hinner :
        (1 / x + (L * 2 - 1) ^ 2 / y - 2 * (L - 1) ^ 2 / z) * (x * y * z) = 2 * L ^ 2 := by
      have hx : x ≠ 0 := hx_pos.ne'
      have hy : y ≠ 0 := hy_pos.ne'
      have hz : z ≠ 0 := hz_pos.ne'
      calc
        (1 / x + (L * 2 - 1) ^ 2 / y - 2 * (L - 1) ^ 2 / z) * (x * y * z)
          = y * z + (L * 2 - 1) ^ 2 * (x * z) - 2 * (L - 1) ^ 2 * (x * y) := by
              field_simp
        _ = 2 * L ^ 2 := by dsimp only [x, y, z]; ring
    calc
      (1 / x + (L * 2 - 1) ^ 2 / y - 2 * (L - 1) ^ 2 / z) * (Real.log 2 * x * y * z)
        = Real.log 2 * ((1 / x + (L * 2 - 1) ^ 2 / y - 2 * (L - 1) ^ 2 / z) * (x * y * z)) := by
            ring
      _ = Real.log 2 * (2 * L ^ 2) := by rw [hinner]
      _ = L * (L * 2 * Real.log 2) := by ring
  rw [hval] at hd_tot
  refine ⟨hd_tot, ?_⟩
  unfold nWernerDiscordSecondDeriv
  positivity

/-- **Appendix A Main Theorem**: the quantum discord `p ↦ D_n(p)` is strictly convex (hence convex)
on `[0, 1]` for every `n ≥ 2`, and lies strictly below the unit-slope saturation chord `p` on
`(0, 1)`. -/
theorem nWernerDiscord_strictConvexOn (n : ℕ) (hn : 2 ≤ n) :
    StrictConvexOn ℝ (Set.Icc 0 1) (nWernerDiscordA16 n) ∧
    ConvexOn ℝ (Set.Icc 0 1) (nWernerDiscordA16 n) ∧
    (∀ p ∈ Set.Icc (0 : ℝ) 1, nWernerDiscordFormula n p ≤ p) ∧
    (∀ p ∈ Set.Ioo (0 : ℝ) 1, nWernerDiscordFormula n p < p) := by
  have h2n_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ n := by exact_mod_cast Nat.one_le_pow n 2 (by norm_num)
  have hcont : ContinuousOn (nWernerDiscordA16 n) (Set.Icc 0 1) := by
    unfold nWernerDiscordA16
    have h1 : Continuous (fun t : ℝ => (1 - t) * Real.log (1 - t)) :=
      Real.continuous_mul_log.comp (continuous_const.sub continuous_id)
    have h2 : Continuous (fun t : ℝ => (1 + ((2 : ℝ) ^ n - 1) * t) *
        Real.log (1 + ((2 : ℝ) ^ n - 1) * t)) :=
      Real.continuous_mul_log.comp (continuous_const.add (continuous_const.mul continuous_id))
    have h3 : Continuous (fun t : ℝ => 2 * (1 + ((2 : ℝ) ^ (n - 1) - 1) * t) *
        Real.log (1 + ((2 : ℝ) ^ (n - 1) - 1) * t)) := by
      have hmul : Continuous (fun t : ℝ => (1 + ((2 : ℝ) ^ (n - 1) - 1) * t) *
          Real.log (1 + ((2 : ℝ) ^ (n - 1) - 1) * t)) :=
        Real.continuous_mul_log.comp (continuous_const.add (continuous_const.mul continuous_id))
      have h2m : Continuous (fun t : ℝ => (2 : ℝ) * ((1 + ((2 : ℝ) ^ (n - 1) - 1) * t) *
          Real.log (1 + ((2 : ℝ) ^ (n - 1) - 1) * t))) :=
        continuous_const.mul hmul
      simpa [mul_assoc] using h2m
    exact (((h1.add h2).sub h3).div_const ((2 : ℝ) ^ n * Real.log 2)).continuousOn
  have hsc : StrictConvexOn ℝ (Set.Icc 0 1) (nWernerDiscordA16 n) := by
    apply strictConvexOn_of_deriv2_pos (convex_Icc 0 1) hcont
    intro p hp
    rw [interior_Icc] at hp
    have hd1 : ∀ q ∈ Set.Ioo (0 : ℝ) 1,
        HasDerivAt (nWernerDiscordA16 n) (nWernerDiscordDeriv n q) q := by
      intro q hq
      exact nWernerDiscordA16_hasDerivAt n hn q (by nlinarith [hq.1]) hq.2
    have hderiv_eq : deriv (nWernerDiscordA16 n) =ᶠ[𝓝 p] nWernerDiscordDeriv n := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hp] with q hq
      exact (hd1 q hq).deriv
    have hd2 := nWernerDiscord_hasDerivAt_second n hn p hp.1 hp.2
    have hderiv2 : deriv^[2] (nWernerDiscordA16 n) p = nWernerDiscordSecondDeriv n p := by
      change deriv (deriv (nWernerDiscordA16 n)) p = _
      rw [hderiv_eq.deriv_eq, hd2.1.deriv]
    rw [hderiv2]
    exact hd2.2
  have hconv : ConvexOn ℝ (Set.Icc 0 1) (nWernerDiscordA16 n) := hsc.convexOn
  have h01 := nWernerDiscordFormula_zero_one n hn
  have hA0 : nWernerDiscordA16 n 0 = 0 := by
    rw [← nWernerDiscordFormula_eq_A16 n hn 0 le_rfl (by norm_num), h01.1]
  have hA1 : nWernerDiscordA16 n 1 = 1 := by
    rw [← nWernerDiscordFormula_eq_A16 n hn 1 (by norm_num) le_rfl, h01.2]
  have hlt : ∀ p ∈ Set.Ioo (0 : ℝ) 1, nWernerDiscordFormula n p < p := by
    intro p hp
    rw [nWernerDiscordFormula_eq_A16 n hn p hp.1.le hp.2.le]
    have hcomb := hsc.2 (Set.left_mem_Icc.mpr (by norm_num)) (Set.right_mem_Icc.mpr (by norm_num))
      (by norm_num) (sub_pos.mpr hp.2) hp.1 (by ring)
    have harg : (1 - p) • (0 : ℝ) + p • (1 : ℝ) = p := by simp
    simpa [smul_eq_mul, harg, hA0, hA1] using hcomb
  have hle : ∀ p ∈ Set.Icc (0 : ℝ) 1, nWernerDiscordFormula n p ≤ p := by
    intro p hp
    rcases eq_or_lt_of_le hp.1 with rfl | hp0
    · rw [h01.1]
    rcases eq_or_lt_of_le hp.2 with rfl | hp1
    · rw [h01.2]
    exact (hlt p ⟨hp0, hp1⟩).le
  exact ⟨hsc, hconv, hle, hlt⟩

end

end QatlibQuantumInformation.Papers.NWernerQD22
