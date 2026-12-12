module

public import QatlibQuantumInformation.Concepts.POVM.JointMeasurability
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

@[expose] public section

/-!
# Joint measurability structures realizable with qubit measurements: marginal surgery

This module formalizes the core mathematical results of N. Andrejic and R. Kunjwal,
*Joint measurability structures realizable with qubit measurements: incompatibility via marginal
surgery* (arXiv:2003.00785v2; Phys. Rev. Research 2, 043147, 2020):

* **Bloch representation & positivity** (`blochEffect`, `blochEffect_nonneg_iff`,
  `binaryQubitPOVM`): exact characterization of `2 × 2` positive semidefinite qubit effects
  `α I + v · σ` and biased/unbiased binary qubit POVMs (Eq. (102)).
* **Symmetries of joint measurability** (`jointlyMeasurable_relabel`,
  `jointlyMeasurable_unitary_conj`, `jointlyMeasurable_transpose`,
  `jointlyMeasurable_subfamily`): Propositions 1–3 (outcome relabeling, unitary conjugation,
  and transposition / Bloch-plane reflection preserve joint measurability).
* **Theorem 8 (Eqs. (102)–(110))**: general sufficient condition
  `‖a₀ + a_{N-1}‖ + ∑_{p=0}^{N-2} ‖a_p - a_{p+1}‖ ≤ 2 (1 - max_k |b_k|)` for the joint
  measurability of `N` arbitrary (possibly biased, non-coplanar) binary qubit POVMs, proved
  via the explicit `2N`-outcome cyclic parent POVM construction `Gs`.
* **Theorem 7 (Eqs. (94)–(99))**: sufficient condition
  `η ≤ (∑_{k=1}^{N-1} sin((α_k - α_{k-1})/2) + cos(α_{N-1}/2))⁻¹` for `N` coplanar unbiased
  equal-purity binary qubit POVMs.
* **Theorem 4 part 1 (Eq. (26)) & Corollary 1**: general necessary condition
  `η ≤ (1/N) max_{x ∈ {±1}^N} ‖∑ x_k n_k‖` for `N` unbiased binary qubit POVMs, and exact
  Busch characterization `η ≤ (sin(φ/2) + cos(φ/2))⁻¹` for pairs of unbiased binary qubit POVMs.
* **Theorem 5 (Eqs. (32)–(35))**: exact necessary and sufficient condition
  `η ≤ (N sin(π / (2N)))⁻¹` for `N` planar symmetric qubit POVMs.
* **Section III.A (Eqs. (64)–(66))**: exact single-qubit realization of `N`-cycle compatibility
  scenarios for all `N ≥ 4`.
* **Lemma 2, Corollary 7, Corollary 8 (Eqs. (89)–(93))**: marginal-surgery compatibility threshold
  for arbitrary `M`-element and `(N - 1)`-element subsets of planar symmetric POVMs, and exact
  single-qubit realization of `N`-Specker scenarios for all `N ≥ 3`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.MargSurgJM20

open scoped BigOperators ComplexOrder RealInnerProductSpace Matrix
open QatlibQuantumInformation.Concepts.POVM

/-! ## Section 1: 3D Bloch vectors, Pauli operators, and binary qubit POVMs -/

/-- Real 3D Bloch vector. -/
abbrev Bloch3 := Fin 3 → ℝ

/-- Euclidean inner product on `ℝ³`. -/
def blochDot (u v : Bloch3) : ℝ :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Squared Euclidean norm on `ℝ³`. -/
def blochNormSq (v : Bloch3) : ℝ :=
  v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2

/-- Euclidean norm on `ℝ³`. -/
def blochNorm (v : Bloch3) : ℝ :=
  Real.sqrt (blochNormSq v)

theorem blochNormSq_nonneg (v : Bloch3) : 0 ≤ blochNormSq v := by
  unfold blochNormSq; positivity

theorem blochNorm_nonneg (v : Bloch3) : 0 ≤ blochNorm v :=
  Real.sqrt_nonneg _

theorem blochNorm_sq (v : Bloch3) : blochNorm v ^ 2 = blochNormSq v :=
  Real.sq_sqrt (blochNormSq_nonneg v)

theorem blochNorm_neg (v : Bloch3) : blochNorm (-v) = blochNorm v := by
  unfold blochNorm blochNormSq
  congr 1
  simp [Pi.neg_apply]

theorem blochNorm_smul (c : ℝ) (v : Bloch3) : blochNorm (c • v) = |c| * blochNorm v := by
  unfold blochNorm blochNormSq
  have h : (c * v 0) ^ 2 + (c * v 1) ^ 2 + (c * v 2) ^ 2 = c ^ 2 * (v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2) := by
    ring
  simp only [Pi.smul_apply, smul_eq_mul, h]
  rw [Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq_eq_abs]

theorem blochDot_le_norm_mul_norm (u v : Bloch3) :
    blochDot u v ≤ blochNorm u * blochNorm v := by
  have hcs : blochDot u v ^ 2 ≤ blochNormSq u * blochNormSq v := by
    unfold blochDot blochNormSq
    nlinarith [sq_nonneg (u 0 * v 1 - u 1 * v 0),
      sq_nonneg (u 0 * v 2 - u 2 * v 0),
      sq_nonneg (u 1 * v 2 - u 2 * v 1)]
  have hprod : (blochNorm u * blochNorm v) ^ 2 = blochNormSq u * blochNormSq v := by
    rw [mul_pow, blochNorm_sq, blochNorm_sq]
  have hnn : 0 ≤ blochNorm u * blochNorm v := mul_nonneg (blochNorm_nonneg u) (blochNorm_nonneg v)
  nlinarith [sq_nonneg (blochNorm u * blochNorm v - blochDot u v)]

theorem blochNorm_add_le (u v : Bloch3) : blochNorm (u + v) ≤ blochNorm u + blochNorm v := by
  have hnn : 0 ≤ blochNorm u + blochNorm v := add_nonneg (blochNorm_nonneg u) (blochNorm_nonneg v)
  have hsq : blochNorm (u + v) ^ 2 ≤ (blochNorm u + blochNorm v) ^ 2 := by
    rw [blochNorm_sq]
    have h1 : blochNormSq (u + v) = blochNormSq u + blochNormSq v + 2 * blochDot u v := by
      unfold blochNormSq blochDot; simp [Pi.add_apply]; ring
    rw [h1]
    have hcs := blochDot_le_norm_mul_norm u v
    have hu := blochNorm_sq u
    have hv := blochNorm_sq v
    nlinarith
  nlinarith [blochNorm_nonneg (u + v)]

theorem blochNorm_eq_zero_iff (v : Bloch3) : blochNorm v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have hsq : blochNormSq v = 0 := by rw [← blochNorm_sq v, h]; ring
    unfold blochNormSq at hsq
    funext i
    fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1), sq_nonneg (v 2)]
  · rintro rfl
    unfold blochNorm blochNormSq
    simp

/-- Pauli `X` Hermitian matrix. -/
def pauliX : HermitianMat (Fin 2) ℂ :=
  ⟨!![0, 1; 1, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Pauli `Y` Hermitian matrix. -/
def pauliY : HermitianMat (Fin 2) ℂ :=
  ⟨!![0, -Complex.I; Complex.I, 0], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Pauli `Z` Hermitian matrix. -/
def pauliZ : HermitianMat (Fin 2) ℂ :=
  ⟨!![1, 0; 0, -1], by ext i j; fin_cases i <;> fin_cases j <;> simp⟩

/-- Pauli vector operator `v · σ = v₀ σ_x + v₁ σ_y + v₂ σ_z`. -/
def pauliDot (v : Bloch3) : HermitianMat (Fin 2) ℂ :=
  v 0 • pauliX + v 1 • pauliY + v 2 • pauliZ

/-- Qubit Hermitian operator `α I + v · σ`. -/
def blochEffect (α : ℝ) (v : Bloch3) : HermitianMat (Fin 2) ℂ :=
  α • (1 : HermitianMat (Fin 2) ℂ) + pauliDot v

private lemma pauliDot_add (u v : Bloch3) : pauliDot (u + v) = pauliDot u + pauliDot v := by
  unfold pauliDot
  simp only [Pi.add_apply, add_smul]
  abel

private lemma pauliDot_neg (v : Bloch3) : pauliDot (-v) = -pauliDot v := by
  unfold pauliDot
  simp only [Pi.neg_apply, neg_smul]
  abel

private lemma pauliDot_smul (c : ℝ) (v : Bloch3) : pauliDot (c • v) = c • pauliDot v := by
  unfold pauliDot
  simp only [Pi.smul_apply, smul_eq_mul, smul_add, smul_smul]

private lemma pauliDot_zero : pauliDot 0 = 0 := by
  unfold pauliDot
  simp

private lemma pauliDot_sum {ι : Type*} (s : Finset ι) (f : ι → Bloch3) :
    pauliDot (∑ i ∈ s, f i) = ∑ i ∈ s, pauliDot (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pauliDot_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, pauliDot_add, ih]

private lemma blochEffect_add (α₁ α₂ : ℝ) (v₁ v₂ : Bloch3) :
    blochEffect α₁ v₁ + blochEffect α₂ v₂ = blochEffect (α₁ + α₂) (v₁ + v₂) := by
  unfold blochEffect
  rw [add_smul, pauliDot_add]
  abel

private lemma blochEffect_sum {ι : Type*} (s : Finset ι) (α : ι → ℝ) (v : ι → Bloch3) :
    ∑ i ∈ s, blochEffect (α i) (v i) = blochEffect (∑ i ∈ s, α i) (∑ i ∈ s, v i) := by
  unfold blochEffect
  rw [Finset.sum_add_distrib, ← Finset.sum_smul, pauliDot_sum]

private lemma blochEffect_entries (α : ℝ) (v : Bloch3) :
    (blochEffect α v).mat 0 0 = ((α + v 2 : ℝ) : ℂ) ∧
    (blochEffect α v).mat 0 1 = (v 0 : ℂ) - (v 1 : ℂ) * Complex.I ∧
    (blochEffect α v).mat 1 0 = (v 0 : ℂ) + (v 1 : ℂ) * Complex.I ∧
    (blochEffect α v).mat 1 1 = ((α - v 2 : ℝ) : ℂ) := by
  unfold blochEffect pauliDot
  rw [HermitianMat.mat_add, HermitianMat.mat_add, HermitianMat.mat_add,
    HermitianMat.mat_smul, HermitianMat.mat_smul, HermitianMat.mat_smul,
    HermitianMat.mat_smul, HermitianMat.mat_one]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
    simp [pauliX, pauliY, pauliZ, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul,
      sub_eq_add_neg]

private lemma pauliDot_inner_pauliDot (u v : Bloch3) :
    ⟪pauliDot u, pauliDot v⟫ = 2 * blochDot u v := by
  have hu : pauliDot u = blochEffect 0 u := by unfold blochEffect; simp
  have hv : pauliDot v = blochEffect 0 v := by unfold blochEffect; simp
  rw [hu, hv, HermitianMat.inner_eq_re_trace]
  obtain ⟨u00, u01, u10, u11⟩ := blochEffect_entries 0 u
  obtain ⟨v00, v01, v10, v11⟩ := blochEffect_entries 0 v
  simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
    u00, u01, u10, u11, v00, v01, v10, v11, zero_add, zero_sub]
  unfold blochDot
  simp [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.sub_im, Complex.add_im,
    Complex.mul_im, Complex.I_re, Complex.I_im, Complex.ofReal_re, Complex.ofReal_im]
  ring

private lemma pauliDot_sub (u v : Bloch3) : pauliDot (u - v) = pauliDot u - pauliDot v := by
  rw [sub_eq_add_neg, pauliDot_add, pauliDot_neg, ← sub_eq_add_neg]

/-- Exact positivity criterion for a `2 × 2` qubit operator `α I + v · σ`:
`0 ≤ α I + v · σ` if and only if `‖v‖ ≤ α`. -/
theorem blochEffect_nonneg_iff (α : ℝ) (v : Bloch3) :
    0 ≤ blochEffect α v ↔ blochNorm v ≤ α := by
  obtain ⟨h00, h01, h10, h11⟩ := blochEffect_entries α v
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec]
  constructor
  · rintro ⟨_, hpsd⟩
    have h0 : 0 ≤ α + v 2 := by
      have hv := hpsd ![1, 0]
      have hre := (Complex.le_def.mp hv).1
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h00, h01, h10, h11] at hre
      simpa using hre
    have h1 : 0 ≤ α - v 2 := by
      have hv := hpsd ![0, 1]
      have hre := (Complex.le_def.mp hv).1
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, h00, h01, h10, h11] at hre
      simpa using hre
    have hα : 0 ≤ α := by linarith
    set w : ℂ := (v 0 : ℂ) + (v 1 : ℂ) * Complex.I
    have hw_sq : w.re ^ 2 + w.im ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
      simp [w]
    have hquad : ∀ r : ℝ, 0 ≤ (α + v 2) * r ^ 2 - 2 * (v 0 ^ 2 + v 1 ^ 2) * r +
        (α - v 2) * (v 0 ^ 2 + v 1 ^ 2) := by
      intro r
      have hv := hpsd ![((r : ℂ)), -w]
      have hre : 0 ≤ (star ![((r : ℂ)), -w] ⬝ᵥ (blochEffect α v).mat *ᵥ ![((r : ℂ)), -w]).re := by
        simpa using (Complex.le_def.mp hv).1
      have hexp : (star ![((r : ℂ)), -w] ⬝ᵥ (blochEffect α v).mat *ᵥ ![((r : ℂ)), -w]).re =
          (α + v 2) * r ^ 2 - 2 * (v 0 ^ 2 + v 1 ^ 2) * r +
          (α - v 2) * (v 0 ^ 2 + v 1 ^ 2) := by
        simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one, h00, h01, h10, h11, w]
        simp [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.mul_im,
          Complex.add_im, Complex.sub_im, Complex.I_re, Complex.I_im,
          Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im]
        ring
      linarith
    have hdet : v 0 ^ 2 + v 1 ^ 2 ≤ (α + v 2) * (α - v 2) := by
      by_cases hxy : v 0 ^ 2 + v 1 ^ 2 = 0
      · rw [hxy]; exact mul_nonneg h0 h1
      · have hxy_pos : 0 < v 0 ^ 2 + v 1 ^ 2 := lt_of_le_of_ne (by positivity) (Ne.symm hxy)
        by_cases ha0 : α + v 2 = 0
        · exfalso
          have hbad := hquad ((α - v 2) + 1)
          rw [ha0] at hbad
          nlinarith
        · have ha_pos : 0 < α + v 2 := lt_of_le_of_ne h0 (Ne.symm ha0)
          have hq := hquad ((v 0 ^ 2 + v 1 ^ 2) / (α + v 2))
          have hsimp : (α + v 2) * ((v 0 ^ 2 + v 1 ^ 2) / (α + v 2)) ^ 2 -
              2 * (v 0 ^ 2 + v 1 ^ 2) * ((v 0 ^ 2 + v 1 ^ 2) / (α + v 2)) +
              (α - v 2) * (v 0 ^ 2 + v 1 ^ 2) =
              (v 0 ^ 2 + v 1 ^ 2) * ((α - v 2) * (α + v 2) - (v 0 ^ 2 + v 1 ^ 2)) / (α + v 2) := by
            field_simp [ha_pos.ne']
            ring
          rw [hsimp] at hq
          have hnum : 0 ≤ (v 0 ^ 2 + v 1 ^ 2) * ((α - v 2) * (α + v 2) - (v 0 ^ 2 + v 1 ^ 2)) := by
            exact (div_nonneg_iff.mp hq).elim (fun h => h.1) (fun h => by linarith)
          nlinarith
    have hsq : blochNormSq v ≤ α ^ 2 := by
      unfold blochNormSq; nlinarith
    rw [← blochNorm_sq] at hsq
    nlinarith [blochNorm_nonneg v]
  · intro hle
    have hα : 0 ≤ α := le_trans (blochNorm_nonneg v) hle
    have hsq : v 0 ^ 2 + v 1 ^ 2 + v 2 ^ 2 ≤ α ^ 2 := by
      have h1 : blochNorm v ^ 2 ≤ α ^ 2 := by nlinarith [blochNorm_nonneg v]
      rwa [blochNorm_sq, blochNormSq] at h1
    refine ⟨(blochEffect α v).H, ?_⟩
    intro u
    set w : ℂ := (v 0 : ℂ) - (v 1 : ℂ) * Complex.I
    have hu : star u ⬝ᵥ (blochEffect α v).mat *ᵥ u =
        (((α + v 2) * Complex.normSq (u 0) + (α - v 2) * Complex.normSq (u 1) +
          2 * (star (u 0) * w * u 1).re : ℝ) : ℂ) := by
      simp only [dotProduct, Matrix.mulVec, Fin.sum_univ_two, Pi.star_apply, h00, h01, h10, h11, w]
      apply Complex.ext
      · simp [Complex.normSq_apply]
        ring
      · simp [Complex.normSq_apply]
        ring
    rw [hu, Complex.le_def]
    refine ⟨?_, by simp⟩
    simp only [Complex.zero_re, Complex.ofReal_re]
    set r0 : ℝ := ‖u 0‖
    set r1 : ℝ := ‖u 1‖
    set ρ : ℝ := Real.sqrt (v 0 ^ 2 + v 1 ^ 2)
    have hn0 : Complex.normSq (u 0) = r0 ^ 2 := Complex.normSq_eq_norm_sq (u 0)
    have hn1 : Complex.normSq (u 1) = r1 ^ 2 := Complex.normSq_eq_norm_sq (u 1)
    have hw_norm : ‖w‖ = ρ := by
      have hnsq : Complex.normSq w = v 0 ^ 2 + v 1 ^ 2 := by
        simp [w, Complex.normSq_apply]; ring
      rw [← Real.sqrt_sq (norm_nonneg w), ← Complex.normSq_eq_norm_sq, hnsq]
    have hre : |(star (u 0) * w * u 1).re| ≤ ρ * r0 * r1 := by
      calc |(star (u 0) * w * u 1).re| ≤ ‖star (u 0) * w * u 1‖ := Complex.abs_re_le_norm _
        _ = r0 * ρ * r1 := by simp [r0, r1, hw_norm]
        _ = ρ * r0 * r1 := by ring
    have hcross : -(2 * ρ * r0 * r1) ≤ 2 * (star (u 0) * w * u 1).re := by
      linarith [(abs_le.mp hre).1]
    have hρsq : ρ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := Real.sq_sqrt (by positivity)
    rw [hn0, hn1]
    have hrad : 0 ≤ (α + v 2) * r0 ^ 2 + (α - v 2) * r1 ^ 2 - 2 * ρ * r0 * r1 := by
      by_cases ha0 : α + v 2 = 0
      · have hv2 : v 2 = -α := by linarith
        have hρ0 : ρ = 0 := by nlinarith [hsq, hρsq, hv2, Real.sqrt_nonneg (v 0 ^ 2 + v 1 ^ 2)]
        rw [hρ0]; nlinarith [ha0, hv2, hα, sq_nonneg r1]
      · have hpos : 0 < α + v 2 := lt_of_le_of_ne (by nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)])
          (Ne.symm ha0)
        have hdisc : ρ ^ 2 ≤ (α + v 2) * (α - v 2) := by nlinarith [hsq, hρsq]
        have hkey : 0 ≤ (α + v 2) * ((α + v 2) * r0 ^ 2 + (α - v 2) * r1 ^ 2 - 2 * ρ * r0 * r1) := by
          nlinarith [sq_nonneg ((α + v 2) * r0 - ρ * r1), hdisc, sq_nonneg r1]
        nlinarith
    linarith

/-- For any positive semidefinite `2 × 2` matrix `M` and any Bloch vector `v`,
`⟪v · σ, M⟫ ≤ ‖v‖ * Tr(M)`. -/
theorem inner_pauliDot_le_norm_mul_trace (v : Bloch3) {M : HermitianMat (Fin 2) ℂ} (hM : 0 ≤ M) :
    ⟪pauliDot v, M⟫ ≤ blochNorm v * M.trace := by
  have hW : 0 ≤ blochEffect (blochNorm v) (-v) := by
    rw [blochEffect_nonneg_iff, blochNorm_neg]
  have hnn : 0 ≤ ⟪blochEffect (blochNorm v) (-v), M⟫ := HermitianMat.inner_ge_zero hW hM
  unfold blochEffect at hnn
  rw [pauliDot_neg, inner_add_left, real_inner_smul_left, inner_neg_left,
    HermitianMat.one_inner] at hnn
  linarith

/-- Binary qubit POVM (Eq. (102) of arXiv:2003.00785v2):
`false ↦ E(+1) = ((1 + b)/2) I + (1/2) a · σ`,
`true  ↦ E(-1) = ((1 - b)/2) I - (1/2) a · σ`. -/
def binaryQubitPOVM (b : ℝ) (a : Bloch3) (h : blochNorm a ≤ 1 - |b|) : POVM Bool (Fin 2) where
  mats x := match x with
    | false => blochEffect ((1 + b) / 2) ((1 / 2 : ℝ) • a)
    | true => blochEffect ((1 - b) / 2) ((-(1 / 2 : ℝ)) • a)
  nonneg x := by
    cases x <;> rw [blochEffect_nonneg_iff, blochNorm_smul]
    · rw [abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hb : -b ≤ |b| := neg_le_abs b
      linarith
    · rw [abs_neg, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have hb : b ≤ |b| := le_abs_self b
      linarith
  normalized := by
    rw [Fintype.sum_bool]
    dsimp only
    rw [blochEffect_add]
    have h1 : (1 - b) / 2 + (1 + b) / 2 = 1 := by ring
    have h2 : (-(1 / 2 : ℝ)) • a + (1 / 2 : ℝ) • a = 0 := by ext i; simp
    rw [h1, h2]
    unfold blochEffect
    rw [one_smul, pauliDot_zero, add_zero]

/-- Unbiased binary qubit POVM `E(±1) = (I ± η n · σ) / 2` (Eq. (94)). -/
def unbiasedQubitPOVM (η : ℝ) (n : Bloch3) (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hn : blochNorm n = 1) : POVM Bool (Fin 2) :=
  binaryQubitPOVM 0 (η • n) (by
    rw [abs_zero, sub_zero, blochNorm_smul, abs_of_nonneg hη0, hn, mul_one]; exact hη1)

/-! ## Section 2: Geometric symmetries preserving joint measurability (Props. 1–3) -/

/-- **Subfamily monotonicity**: any subfamily of a jointly measurable family is jointly measurable. -/
theorem jointlyMeasurable_subfamily {ι κ X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (E : ι → POVM X d) (f : κ → ι) (h : JointlyMeasurable E) :
    JointlyMeasurable (fun k => E (f k)) := by
  rcases h with ⟨Λ, hFin, G, P, hP⟩
  exact ⟨Λ, hFin, G, fun k => P (f k), fun k => hP (f k)⟩

/-- **Proposition 1 (Outcome relabeling / permutation invariance)**:
Permuting the outcomes of each POVM `E i` via a family of bijections `π i : X ≃ X`
preserves joint measurability. -/
theorem jointlyMeasurable_relabel {ι X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (E : ι → POVM X d) (π : ι → Equiv.Perm X) :
    JointlyMeasurable (fun i =>
      ({ mats := fun x => (E i).mats (π i x)
         nonneg := fun x => (E i).nonneg (π i x)
         normalized := by
           rw [Equiv.sum_comp (π i)]
           exact (E i).normalized } : POVM X d)) ↔ JointlyMeasurable E := by
  constructor
  · rintro ⟨Λ, hFin, G, P, hP⟩
    refine ⟨Λ, hFin, G, fun i =>
      { prob := fun l x => (P i).prob l ((π i).symm x)
        nonneg := fun l x => (P i).nonneg l _
        sum_one := fun l => by
          rw [Equiv.sum_comp (π i).symm]
          exact (P i).sum_one l }, fun i => ?_⟩
    apply povm_ext
    intro x
    have hi := congrArg (fun M => M.mats ((π i).symm x)) (hP i)
    simpa [PostProcessing.apply] using hi
  · rintro ⟨Λ, hFin, G, P, hP⟩
    refine ⟨Λ, hFin, G, fun i =>
      { prob := fun l x => (P i).prob l (π i x)
        nonneg := fun l x => (P i).nonneg l _
        sum_one := fun l => by
          rw [Equiv.sum_comp (π i)]
          exact (P i).sum_one l }, fun i => ?_⟩
    apply povm_ext
    intro x
    have hi := congrArg (fun M => M.mats (π i x)) (hP i)
    simpa [PostProcessing.apply] using hi

/-- **Proposition 2 (Unitary equivalence invariance)**:
Simultaneous unitary conjugation `E_i(x) ↦ U E_i(x) U†` preserves joint measurability. -/
theorem jointlyMeasurable_unitary_conj {ι X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (U : Matrix.unitaryGroup d ℂ) (E : ι → POVM X d)
    (h : JointlyMeasurable E) :
    JointlyMeasurable (fun i =>
      ({ mats := fun x => (E i).mats x |>.conj U.1
         nonneg := fun x => HermitianMat.conj_nonneg U.1 ((E i).nonneg x)
         normalized := by
           have hU : U.1 * U.1ᴴ = 1 := by
             simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
           apply HermitianMat.ext
           rw [HermitianMat.mat_finset_sum]
           simp only [HermitianMat.conj_apply_mat, ← Matrix.mul_sum, ← Matrix.sum_mul]
           have hsum : ∑ x : X, ((E i).mats x).mat = (1 : Matrix d d ℂ) := by
             have hn := congrArg HermitianMat.mat (E i).normalized
             rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at hn
           rw [hsum, Matrix.mul_one, hU, HermitianMat.mat_one] } : POVM X d)) := by
  have hU : U.1 * U.1ᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.2
  rcases h with ⟨Λ, hFin, G, P, hP⟩
  let GU : POVM Λ d := {
    mats := fun l => (G.mats l).conj U.1
    nonneg := fun l => HermitianMat.conj_nonneg U.1 (G.nonneg l)
    normalized := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_finset_sum]
      simp only [HermitianMat.conj_apply_mat, ← Matrix.mul_sum, ← Matrix.sum_mul]
      have hsum : ∑ l : Λ, (G.mats l).mat = (1 : Matrix d d ℂ) := by
        have hn := congrArg HermitianMat.mat G.normalized
        rwa [HermitianMat.mat_finset_sum, HermitianMat.mat_one] at hn
      rw [hsum, Matrix.mul_one, hU, HermitianMat.mat_one]
  }
  refine ⟨Λ, hFin, GU, P, fun i => ?_⟩
  apply povm_ext
  intro x
  have hi := congrArg (fun M => M.mats x) (hP i)
  apply HermitianMat.ext
  change (((E i).mats x).conj U.1).mat =
    (∑ l : Λ, (P i).prob l x • (G.mats l).conj U.1).mat
  rw [hi]
  change ((∑ l : Λ, (P i).prob l x • G.mats l).conj U.1).mat =
    (∑ l : Λ, (P i).prob l x • (G.mats l).conj U.1).mat
  rw [HermitianMat.conj_apply_mat, HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum]
  simp only [HermitianMat.mat_smul, HermitianMat.conj_apply_mat, Matrix.mul_sum, Matrix.sum_mul,
    Matrix.mul_smul, Matrix.smul_mul]

/-- Hermitian matrix transpose `Aᵀ` (anti-unitary reflection on the Bloch ball). -/
def transposeHerm {d : Type*} [Fintype d] [DecidableEq d]
    (A : HermitianMat d ℂ) : HermitianMat d ℂ :=
  ⟨A.mat.transpose, by
    ext i j
    have hH := congrFun (congrFun A.H j) i
    simpa [Matrix.conjTranspose_apply, Matrix.transpose_apply] using hH⟩

theorem transposeHerm_nonneg {d : Type*} [Fintype d] [DecidableEq d]
    {A : HermitianMat d ℂ} (hA : 0 ≤ A) : 0 ≤ transposeHerm A := by
  rw [HermitianMat.zero_le_iff, Matrix.posSemidef_iff_dotProduct_mulVec] at hA ⊢
  refine ⟨(transposeHerm A).H, fun v => ?_⟩
  have hv := hA.2 (star v)
  have heq : star v ⬝ᵥ (transposeHerm A).mat *ᵥ v = star (star v) ⬝ᵥ A.mat *ᵥ (star v) := by
    simp only [dotProduct, Matrix.mulVec, transposeHerm, Pi.star_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    change star (v i) * (A.mat j i * v j) = star (star (v j)) * (A.mat j i * star (v i))
    simp only [star_star]
    ring
  rw [heq]
  exact hv

/-- **Proposition 3 (Transpose / anti-unitary invariance)**:
Transposing all effects `E_i(x) ↦ E_i(x)ᵀ` (reflection in the `xz` plane of the Bloch ball)
preserves joint measurability. -/
theorem jointlyMeasurable_transpose {ι X d : Type} [Fintype X] [Fintype d] [DecidableEq d]
    (E : ι → POVM X d) (h : JointlyMeasurable E) :
    JointlyMeasurable (fun i =>
      ({ mats := fun x => transposeHerm ((E i).mats x)
         nonneg := fun x => transposeHerm_nonneg ((E i).nonneg x)
         normalized := by
           apply HermitianMat.ext
           rw [HermitianMat.mat_finset_sum]
           have hn := congrArg (fun M => M.mat.transpose) (E i).normalized
           rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one, Matrix.transpose_one] at hn
           ext a b
           have hsum := congrFun (congrFun hn a) b
           simpa [transposeHerm, Matrix.sum_apply, Matrix.transpose_apply] using hsum } : POVM X d)) := by
  rcases h with ⟨Λ, hFin, G, P, hP⟩
  let GT : POVM Λ d := {
    mats := fun l => transposeHerm (G.mats l)
    nonneg := fun l => transposeHerm_nonneg (G.nonneg l)
    normalized := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_finset_sum]
      have hn := congrArg (fun M => M.mat.transpose) G.normalized
      rw [HermitianMat.mat_finset_sum, HermitianMat.mat_one, Matrix.transpose_one] at hn
      ext a b
      have hsum := congrFun (congrFun hn a) b
      simpa [transposeHerm, Matrix.sum_apply, Matrix.transpose_apply] using hsum
  }
  refine ⟨Λ, hFin, GT, P, fun i => ?_⟩
  apply povm_ext
  intro x
  have hi := congrArg (fun M => M.mats x) (hP i)
  apply HermitianMat.ext
  change (transposeHerm ((E i).mats x)).mat = (((P i).apply GT).mats x).mat
  rw [hi]
  change ((∑ l : Λ, (P i).prob l x • G.mats l).mat)ᵀ =
    (∑ l : Λ, (P i).prob l x • transposeHerm (G.mats l)).mat
  rw [HermitianMat.mat_finset_sum, HermitianMat.mat_finset_sum]
  simp_rw [HermitianMat.mat_smul]
  ext a b
  simp [transposeHerm, Matrix.sum_apply, Matrix.transpose_apply, Matrix.smul_apply]

/-! ## Section 3: Theorem 8 — General sufficient condition for binary qubit POVMs -/

/-- Auxiliary telescoping sum identity on `Fin N` for `ℝ`. -/
private lemma telescope_real {N : ℕ} (hN : 1 ≤ N) (f : Fin N → ℝ)
    (k : Fin N) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (N - 1) => p.1 < k.1),
      (f ⟨p.1 + 1, by omega⟩ - f ⟨p.1, by omega⟩) =
    f k - f ⟨0, by omega⟩ := by
  have hbij : ∀ m : ℕ, (hm : m < N) →
      ∑ p ∈ Finset.univ.filter (fun p : Fin (N - 1) => p.1 < m),
        (f ⟨p.1 + 1, by omega⟩ - f ⟨p.1, by omega⟩) =
      f ⟨m, hm⟩ - f ⟨0, by omega⟩ := by
    intro m
    induction m with
    | zero =>
      intro hm
      have hempty : Finset.univ.filter (fun p : Fin (N - 1) => p.1 < 0) = ∅ := by
        ext p; simp
      rw [hempty, Finset.sum_empty, sub_self]
    | succ m ih =>
      intro hm
      have hm' : m < N := by omega
      have hsplit :
          Finset.univ.filter (fun p : Fin (N - 1) => p.1 < m + 1) =
          insert ⟨m, by omega⟩ (Finset.univ.filter (fun p : Fin (N - 1) => p.1 < m)) := by
        ext p
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Fin.ext_iff]
        omega
      have hnotmem : (⟨m, by omega⟩ : Fin (N - 1)) ∉
          Finset.univ.filter (fun p : Fin (N - 1) => p.1 < m) := by
        simp
      rw [hsplit, Finset.sum_insert hnotmem, ih hm']
      ring
  exact hbij k.1 k.2

/-- Auxiliary telescoping sum identity on `Fin N` for `Bloch3`. -/
private lemma telescope_bloch_lower {N : ℕ} (hN : 1 ≤ N) (a : Fin N → Bloch3)
    (k : Fin N) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (N - 1) => p.1 < k.1),
      (a ⟨p.1 + 1, by omega⟩ - a ⟨p.1, by omega⟩) =
    a k - a ⟨0, by omega⟩ := by
  funext j
  simp only [Finset.sum_apply, Pi.sub_apply]
  exact telescope_real hN (fun i => a i j) k

private lemma telescope_bloch_upper {N : ℕ} (hN : 1 ≤ N) (a : Fin N → Bloch3)
    (k : Fin N) :
    ∑ p ∈ Finset.univ.filter (fun p : Fin (N - 1) => k.1 ≤ p.1),
      (a ⟨p.1, by omega⟩ - a ⟨p.1 + 1, by omega⟩) =
    a k - a ⟨N - 1, by omega⟩ := by
  have hall :
      ∑ p : Fin (N - 1), (a ⟨p.1 + 1, by omega⟩ - a ⟨p.1, by omega⟩) =
      a ⟨N - 1, by omega⟩ - a ⟨0, by omega⟩ := by
    have h := telescope_bloch_lower hN a ⟨N - 1, by omega⟩
    have hfilt : Finset.univ.filter (fun p : Fin (N - 1) => p.1 < N - 1) = Finset.univ := by
      ext p; simp
    rwa [hfilt] at h
  have hpart := Finset.sum_filter_add_sum_filter_not
    (s := (Finset.univ : Finset (Fin (N - 1))))
    (p := fun p : Fin (N - 1) => p.1 < k.1)
    (f := fun p : Fin (N - 1) => a ⟨p.1 + 1, by omega⟩ - a ⟨p.1, by omega⟩)
  have hlow := telescope_bloch_lower hN a k
  have hnot : Finset.univ.filter (fun p : Fin (N - 1) => ¬ p.1 < k.1) =
      Finset.univ.filter (fun p : Fin (N - 1) => k.1 ≤ p.1) := by
    ext p; simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
  rw [hlow, hnot, hall] at hpart
  have hneg :
      ∑ p ∈ Finset.univ.filter (fun p : Fin (N - 1) => k.1 ≤ p.1),
        (a ⟨p.1, by omega⟩ - a ⟨p.1 + 1, by omega⟩) =
      -(∑ p ∈ Finset.univ.filter (fun p : Fin (N - 1) => k.1 ≤ p.1),
        (a ⟨p.1 + 1, by omega⟩ - a ⟨p.1, by omega⟩)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun p _ => by ext j; simp
  rw [hneg]
  funext j
  have hj := congrFun hpart j
  simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply] at hj ⊢
  linarith

/-- **Theorem 8 (Andrejic–Kunjwal 2020, Sec. IV, Eqs. (102)–(110))**:
Let `E_k(±1) = ((1 ± b_k) I ± a_k · σ) / 2` (`k = 0, ..., N - 1`, `N ≥ 1`) be `N` arbitrary
(possibly biased, non-coplanar) binary qubit POVMs ordered with non-decreasing non-negative bias
`0 ≤ b₀ ≤ b₁ ≤ ... ≤ b_{N-1}`. If
`‖a₀ + a_{N-1}‖ + ∑_{p=0}^{N-2} ‖a_p - a_{p+1}‖ ≤ 2 (1 - b_{N-1})`,
then the family `{E_k}` is jointly measurable via the explicit `2N`-outcome cyclic parent POVM `Gs`
of Eqs. (104)–(105). -/
theorem theorem8_general_sufficient {N : ℕ} (hN : 1 ≤ N)
    (b : Fin N → ℝ) (a : Fin N → Bloch3)
    (hb_nonneg : ∀ k, 0 ≤ b k)
    (hb_mono : Monotone b)
    (hvalid : ∀ k, blochNorm (a k) ≤ 1 - |b k|)
    (hcond : blochNorm (a ⟨0, by omega⟩ + a ⟨N - 1, by omega⟩) +
      ∑ p : Fin (N - 1), blochNorm (a ⟨p.1, by omega⟩ - a ⟨p.1 + 1, by omega⟩) ≤
      2 * (1 - b ⟨N - 1, by omega⟩)) :
    JointlyMeasurable (fun k : Fin N => binaryQubitPOVM (b k) (a k) (hvalid k)) := by
  let T : Fin (N - 1) → Bloch3 := fun p =>
    (1 / 4 : ℝ) • (a ⟨p.1, by omega⟩ - a ⟨p.1 + 1, by omega⟩)
  let S : Bloch3 := (1 / 4 : ℝ) • (a ⟨0, by omega⟩ + a ⟨N - 1, by omega⟩)
  let α : Fin (N - 1) → ℝ := fun p => blochNorm (T p)
  let γ : Fin (N - 1) → ℝ := fun p =>
    blochNorm (T p) + (b ⟨p.1 + 1, by omega⟩ - b ⟨p.1, by omega⟩) / 2
  let β : ℝ := (1 + b ⟨0, by omega⟩) / 2 - ∑ p : Fin (N - 1), blochNorm (T p)
  let δ : ℝ := (1 - b ⟨N - 1, by omega⟩) / 2 - ∑ p : Fin (N - 1), blochNorm (T p)
  have hTnorm : ∀ p : Fin (N - 1),
      blochNorm (T p) = (1 / 4) * blochNorm (a ⟨p.1, by omega⟩ - a ⟨p.1 + 1, by omega⟩) := by
    intro p
    dsimp only [T]
    rw [blochNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hSnorm : blochNorm S = (1 / 4) * blochNorm (a ⟨0, by omega⟩ + a ⟨N - 1, by omega⟩) := by
    dsimp only [S]
    rw [blochNorm_smul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 4)]
  have hS_le_δ : blochNorm S ≤ δ := by
    dsimp only [δ]
    rw [hSnorm]
    simp_rw [hTnorm]
    rw [← Finset.mul_sum]
    linarith
  have hS_le_β : blochNorm S ≤ β := by
    have h0 := hb_nonneg ⟨0, by omega⟩
    have hlast := hb_nonneg ⟨N - 1, by omega⟩
    dsimp only [β, δ] at hS_le_δ ⊢
    linarith
  -- Construct the 2N-outcome parent POVM on `Bool × (Fin (N - 1) ⊕ Unit)`:
  -- (false, inl p) ↦ α_p I + T_p · σ
  -- (true,  inl p) ↦ γ_p I - T_p · σ
  -- (false, inr ()) ↦ β I + S · σ
  -- (true,  inr ()) ↦ δ I - S · σ
  let eff : Bool × (Fin (N - 1) ⊕ Unit) → HermitianMat (Fin 2) ℂ
    | (false, Sum.inl p) => blochEffect (α p) (T p)
    | (true,  Sum.inl p) => blochEffect (γ p) (-T p)
    | (false, Sum.inr ()) => blochEffect β S
    | (true,  Sum.inr ()) => blochEffect δ (-S)
  have heff_nn : ∀ l : Bool × (Fin (N - 1) ⊕ Unit), 0 ≤ eff l := by
    rintro ⟨_ | _, p | ⟨⟩⟩
    · change 0 ≤ blochEffect (α p) (T p)
      rw [blochEffect_nonneg_iff]
    · change 0 ≤ blochEffect β S
      rw [blochEffect_nonneg_iff]; exact hS_le_β
    · change 0 ≤ blochEffect (γ p) (-T p)
      rw [blochEffect_nonneg_iff, blochNorm_neg]
      have hmono : b ⟨p.1, by omega⟩ ≤ b ⟨p.1 + 1, by omega⟩ :=
        hb_mono (show (⟨p.1, by omega⟩ : Fin N) ≤ ⟨p.1 + 1, by omega⟩ by
          simp only [Fin.le_def]; omega)
      dsimp only [γ]; linarith
    · change 0 ≤ blochEffect δ (-S)
      rw [blochEffect_nonneg_iff, blochNorm_neg]; exact hS_le_δ
  have hG_norm : ∑ l : Bool × (Fin (N - 1) ⊕ Unit), eff l = 1 := by
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_subsingleton _ (), Fintype.sum_subsingleton _ ()]
    change (∑ p : Fin (N - 1), blochEffect (γ p) (-T p) + blochEffect δ (-S)) +
      (∑ p : Fin (N - 1), blochEffect (α p) (T p) + blochEffect β S) = 1
    rw [blochEffect_sum, blochEffect_sum, blochEffect_add, blochEffect_add, blochEffect_add]
    have htele : ∑ p : Fin (N - 1), (b ⟨p.1 + 1, by omega⟩ - b ⟨p.1, by omega⟩) =
        b ⟨N - 1, by omega⟩ - b ⟨0, by omega⟩ := by
      have h := telescope_real hN b ⟨N - 1, by omega⟩
      have hfilt : Finset.univ.filter (fun p : Fin (N - 1) => p.1 < N - 1) = Finset.univ := by
        ext p; simp
      rwa [hfilt] at h
    have hscalar : (∑ p : Fin (N - 1), γ p + δ) + (∑ p : Fin (N - 1), α p + β) = 1 := by
      dsimp only [α, γ, β, δ]
      rw [Finset.sum_add_distrib, ← Finset.sum_div, htele]
      ring
    have hvec : ((∑ p : Fin (N - 1), -T p) + -S) + ((∑ p : Fin (N - 1), T p) + S) = 0 := by
      rw [Finset.sum_neg_distrib]
      ext j; simp; ring
    rw [hscalar, hvec]
    unfold blochEffect
    rw [one_smul, pauliDot_zero, add_zero]
  let G : POVM (Bool × (Fin (N - 1) ⊕ Unit)) (Fin 2) :=
    { mats := eff, nonneg := heff_nn, normalized := hG_norm }
  -- Deterministic post-processing `P k` for each measurement `k : Fin N`:
  -- outcome `false` (+1) collects:
  --   `(false, inl p)` for `k ≤ p`
  --   `(true,  inl p)` for `p < k`
  --   `(false, inr ())`
  let sel : Fin N → Bool × (Fin (N - 1) ⊕ Unit) → Bool := fun k l =>
    match l with
    | (false, Sum.inl p) => decide (p.1 < k.1)
    | (true,  Sum.inl p) => decide (k.1 ≤ p.1)
    | (false, Sum.inr ()) => false
    | (true,  Sum.inr ()) => true
  let P : Fin N → PostProcessing (Bool × (Fin (N - 1) ⊕ Unit)) Bool := fun k => {
    prob := fun l x => if sel k l = x then 1 else 0
    nonneg := fun l x => by split_ifs <;> norm_num
    sum_one := fun l => by
      rw [Fintype.sum_bool]
      cases sel k l <;> simp
  }
  refine ⟨Bool × (Fin (N - 1) ⊕ Unit), inferInstance, G, P, fun k => ?_⟩
  apply povm_ext
  -- First verify the `false` (+1) effect; then `true` (-1) follows from normalization!
  have hfalse : (binaryQubitPOVM (b k) (a k) (hvalid k)).mats false = ((P k).apply G).mats false := by
    change blochEffect ((1 + b k) / 2) ((1 / 2 : ℝ) • a k) =
      ∑ l : Bool × (Fin (N - 1) ⊕ Unit), (if sel k l = false then (1 : ℝ) else 0) • eff l
    rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_sum_type, Fintype.sum_sum_type,
      Fintype.sum_subsingleton _ (), Fintype.sum_subsingleton _ ()]
    have htf : ∀ (p : Fin (N - 1)),
        (if sel k (true, Sum.inl p) = false then (1 : ℝ) else 0) • eff (true, Sum.inl p) =
        if p.1 < k.1 then blochEffect (γ p) (-T p) else 0 := by
      intro p
      dsimp only [sel, eff]
      by_cases hpk : p.1 < k.1
      · have hnot : ¬ k.1 ≤ p.1 := by omega
        simp [hpk, hnot]
      · have hge : k.1 ≤ p.1 := by omega
        simp [hpk, hge]
    have hff : ∀ (p : Fin (N - 1)),
        (if sel k (false, Sum.inl p) = false then (1 : ℝ) else 0) • eff (false, Sum.inl p) =
        if k.1 ≤ p.1 then blochEffect (α p) (T p) else 0 := by
      intro p
      dsimp only [sel, eff]
      by_cases hge : k.1 ≤ p.1
      · have hnot : ¬ p.1 < k.1 := by omega
        simp [hge, hnot]
      · have hpk : p.1 < k.1 := by omega
        simp [hge, hpk]
    simp_rw [htf, hff]
    have hu1 : (if sel k (true, Sum.inr ()) = false then (1 : ℝ) else 0) • eff (true, Sum.inr ()) = 0 := by
      simp [sel]
    have hu0 : (if sel k (false, Sum.inr ()) = false then (1 : ℝ) else 0) • eff (false, Sum.inr ()) =
        blochEffect β S := by
      simp [sel, eff]
    rw [hu1, hu0, add_zero, ← Finset.sum_filter, ← Finset.sum_filter,
      blochEffect_sum, blochEffect_sum, blochEffect_add, blochEffect_add]
    congr 1
    · -- Scalar part: ∑_{p<k} γ_p + ∑_{k≤p} α_p + β = (1 + b_k) / 2
      have hpart := Finset.sum_filter_add_sum_filter_not
        (s := (Finset.univ : Finset (Fin (N - 1))))
        (p := fun p : Fin (N - 1) => p.1 < k.1)
        (f := fun p : Fin (N - 1) => blochNorm (T p))
      have hnot : Finset.univ.filter (fun p : Fin (N - 1) => ¬ p.1 < k.1) =
          Finset.univ.filter (fun p : Fin (N - 1) => k.1 ≤ p.1) := by
        ext p; simp [not_lt]
      rw [hnot] at hpart
      have hγsum : ∑ p ∈ Finset.univ.filter (fun p : Fin (N - 1) => p.1 < k.1), γ p =
          (∑ p ∈ Finset.univ.filter (fun p : Fin (N - 1) => p.1 < k.1), blochNorm (T p)) +
          (b k - b ⟨0, by omega⟩) / 2 := by
        dsimp only [γ]
        rw [Finset.sum_add_distrib, ← Finset.sum_div, telescope_real hN b k]
      dsimp only [α, β]
      rw [hγsum]
      linarith
    · -- Bloch vector part: ∑_{p<k} (-T_p) + ∑_{k≤p} T_p + S = (1/2) • a_k
      have hlow : ∑ p ∈ Finset.univ.filter (fun p : Fin (N - 1) => p.1 < k.1), -T p =
          (1 / 4 : ℝ) • (a k - a ⟨0, by omega⟩) := by
        have hstep : ∀ p : Fin (N - 1),
            -T p = (1 / 4 : ℝ) • (a ⟨p.1 + 1, by omega⟩ - a ⟨p.1, by omega⟩) := by
          intro p; dsimp only [T]; ext j; simp; ring
        simp_rw [hstep]
        rw [← Finset.smul_sum, telescope_bloch_lower hN a k]
      have hhigh : ∑ p ∈ Finset.univ.filter (fun p : Fin (N - 1) => k.1 ≤ p.1), T p =
          (1 / 4 : ℝ) • (a k - a ⟨N - 1, by omega⟩) := by
        dsimp only [T]
        rw [← Finset.smul_sum, telescope_bloch_upper hN a k]
      rw [hlow, hhigh]
      dsimp only [S]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
      ring
  intro x
  cases x
  · exact hfalse
  · have h1 := (binaryQubitPOVM (b k) (a k) (hvalid k)).normalized
    have h2 := ((P k).apply G).normalized
    rw [Fintype.sum_bool] at h1 h2
    rw [hfalse] at h1
    have hsub := h1.trans h2.symm
    exact add_right_cancel hsub

/-- **Unbiased specialization of Theorem 8 (Eq. (103) with `b_k = 0`)**:
For any `N ≥ 1` unbiased binary qubit POVMs with Bloch vectors `a : Fin N → Bloch3`,
if `‖a₀ + a_{N-1}‖ + ∑_{p=0}^{N-2} ‖a_p - a_{p+1}‖ ≤ 2`, then they are jointly measurable. -/
theorem theorem8_unbiased_sufficient {N : ℕ} (hN : 1 ≤ N)
    (a : Fin N → Bloch3)
    (hvalid : ∀ k, blochNorm (a k) ≤ 1 - |(0 : ℝ)|)
    (hcond : blochNorm (a ⟨0, by omega⟩ + a ⟨N - 1, by omega⟩) +
      ∑ p : Fin (N - 1), blochNorm (a ⟨p.1, by omega⟩ - a ⟨p.1 + 1, by omega⟩) ≤ 2) :
    JointlyMeasurable (fun k : Fin N => binaryQubitPOVM 0 (a k) (hvalid k)) :=
  theorem8_general_sufficient hN (fun _ => 0) a (fun _ => le_rfl)
    (fun _ _ _ => le_rfl) hvalid (by simpa using hcond)

/-! ## Section 4: Theorem 7 — Coplanar unbiased equal-purity POVMs -/

/-- Equatorial unit Bloch vector `n(θ) = (cos θ, sin θ, 0)`. -/
def eqUnitVec (θ : ℝ) : Bloch3 :=
  ![Real.cos θ, Real.sin θ, 0]

private lemma eqUnitVec_zero (θ : ℝ) : eqUnitVec θ 0 = Real.cos θ := rfl
private lemma eqUnitVec_one (θ : ℝ) : eqUnitVec θ 1 = Real.sin θ := rfl
private lemma eqUnitVec_two (θ : ℝ) : eqUnitVec θ 2 = 0 := rfl

theorem blochNorm_eqUnitVec (θ : ℝ) : blochNorm (eqUnitVec θ) = 1 := by
  unfold blochNorm blochNormSq
  rw [eqUnitVec_zero, eqUnitVec_one, eqUnitVec_two]
  simp [Real.cos_sq_add_sin_sq]

/-- Euclidean distance between two equatorial unit vectors:
`‖n(θ₁) - n(θ₂)‖ = 2 sin((θ₂ - θ₁) / 2)` for `0 ≤ θ₂ - θ₁ ≤ 2π`. -/
theorem blochNorm_eqUnitVec_sub {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₂ - θ₁) (h2π : θ₂ - θ₁ ≤ 2 * Real.pi) :
    blochNorm (eqUnitVec θ₁ - eqUnitVec θ₂) = 2 * Real.sin ((θ₂ - θ₁) / 2) := by
  have hsin_nn : 0 ≤ Real.sin ((θ₂ - θ₁) / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq : blochNormSq (eqUnitVec θ₁ - eqUnitVec θ₂) =
      (2 * Real.sin ((θ₂ - θ₁) / 2)) ^ 2 := by
    unfold blochNormSq
    simp only [Pi.sub_apply, eqUnitVec_zero, eqUnitVec_one, eqUnitVec_two]
    have hcos : Real.cos (θ₂ - θ₁) = Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ :=
      Real.cos_sub θ₂ θ₁
    have hhalf : Real.cos (θ₂ - θ₁) = 1 - 2 * Real.sin ((θ₂ - θ₁) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((θ₂ - θ₁) / 2)
      have h2 : 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ := by ring
      rw [h2] at h
      linarith [Real.cos_sq_add_sin_sq ((θ₂ - θ₁) / 2)]
    have h1 := Real.cos_sq_add_sin_sq θ₁
    have h2 := Real.cos_sq_add_sin_sq θ₂
    nlinarith
  unfold blochNorm
  rw [hsq, Real.sqrt_sq (by linarith)]

/-- Euclidean norm of the sum of two equatorial unit vectors:
`‖n(θ₁) + n(θ₂)‖ = 2 cos((θ₂ - θ₁) / 2)` for `0 ≤ θ₂ - θ₁ ≤ π`. -/
theorem blochNorm_eqUnitVec_add {θ₁ θ₂ : ℝ} (h0 : 0 ≤ θ₂ - θ₁) (hπ : θ₂ - θ₁ ≤ Real.pi) :
    blochNorm (eqUnitVec θ₁ + eqUnitVec θ₂) = 2 * Real.cos ((θ₂ - θ₁) / 2) := by
  have hcos_nn : 0 ≤ Real.cos ((θ₂ - θ₁) / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], by linarith⟩
  have hsq : blochNormSq (eqUnitVec θ₁ + eqUnitVec θ₂) =
      (2 * Real.cos ((θ₂ - θ₁) / 2)) ^ 2 := by
    unfold blochNormSq
    simp only [Pi.add_apply, eqUnitVec_zero, eqUnitVec_one, eqUnitVec_two]
    have hcos : Real.cos (θ₂ - θ₁) = Real.cos θ₂ * Real.cos θ₁ + Real.sin θ₂ * Real.sin θ₁ :=
      Real.cos_sub θ₂ θ₁
    have hhalf : Real.cos (θ₂ - θ₁) = 2 * Real.cos ((θ₂ - θ₁) / 2) ^ 2 - 1 := by
      have h := Real.cos_two_mul ((θ₂ - θ₁) / 2)
      have h2 : 2 * ((θ₂ - θ₁) / 2) = θ₂ - θ₁ := by ring
      rwa [h2] at h
    have h1 := Real.cos_sq_add_sin_sq θ₁
    have h2 := Real.cos_sq_add_sin_sq θ₂
    nlinarith
  unfold blochNorm
  rw [hsq, Real.sqrt_sq (by linarith)]

/-- **Theorem 7 (Andrejic–Kunjwal 2020, Sec. IV, Eqs. (94)–(99))**:
Let `E_k(±1) = (I ± η n(α_k) · σ) / 2` (`k = 0, ..., N - 1`, `N ≥ 1`) be coplanar unbiased
binary qubit POVMs of common purity `η ∈ [0, 1]` with ordered angles
`0 ≤ α₀ ≤ α₁ ≤ ... ≤ α_{N-1} ≤ α₀ + π`. Then they are jointly measurable whenever
`η * (∑_{p=0}^{N-2} sin((α_{p+1} - α_p)/2) + cos((α_{N-1} - α₀)/2)) ≤ 1`. -/
theorem theorem7_coplanar_sufficient {N : ℕ} (hN : 1 ≤ N)
    (α : Fin N → ℝ) (hmono : Monotone α)
    (hspan : α ⟨N - 1, by omega⟩ - α ⟨0, by omega⟩ ≤ Real.pi)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hbound : η * (∑ p : Fin (N - 1), Real.sin ((α ⟨p.1 + 1, by omega⟩ - α ⟨p.1, by omega⟩) / 2) +
      Real.cos ((α ⟨N - 1, by omega⟩ - α ⟨0, by omega⟩) / 2)) ≤ 1) :
    JointlyMeasurable (fun k : Fin N =>
      unbiasedQubitPOVM η (eqUnitVec (α k)) hη0 hη1 (blochNorm_eqUnitVec (α k))) := by
  have hcond :
      blochNorm (η • eqUnitVec (α ⟨0, by omega⟩) + η • eqUnitVec (α ⟨N - 1, by omega⟩)) +
      ∑ p : Fin (N - 1),
        blochNorm (η • eqUnitVec (α ⟨p.1, by omega⟩) - η • eqUnitVec (α ⟨p.1 + 1, by omega⟩)) ≤ 2 := by
    have hadd_eq :
        blochNorm (η • eqUnitVec (α ⟨0, by omega⟩) + η • eqUnitVec (α ⟨N - 1, by omega⟩)) =
        2 * η * Real.cos ((α ⟨N - 1, by omega⟩ - α ⟨0, by omega⟩) / 2) := by
      rw [← smul_add, blochNorm_smul, abs_of_nonneg hη0]
      have h0 : 0 ≤ α ⟨N - 1, by omega⟩ - α ⟨0, by omega⟩ :=
        sub_nonneg.mpr (hmono (show (⟨0, by omega⟩ : Fin N) ≤ ⟨N - 1, by omega⟩ by
          simp only [Fin.le_def]; omega))
      rw [blochNorm_eqUnitVec_add h0 hspan]
      ring
    have hsub_eq : ∀ p : Fin (N - 1),
        blochNorm (η • eqUnitVec (α ⟨p.1, by omega⟩) - η • eqUnitVec (α ⟨p.1 + 1, by omega⟩)) =
        2 * η * Real.sin ((α ⟨p.1 + 1, by omega⟩ - α ⟨p.1, by omega⟩) / 2) := by
      intro p
      rw [← smul_sub, blochNorm_smul, abs_of_nonneg hη0]
      have hp0 : 0 ≤ α ⟨p.1 + 1, by omega⟩ - α ⟨p.1, by omega⟩ :=
        sub_nonneg.mpr (hmono (show (⟨p.1, by omega⟩ : Fin N) ≤ ⟨p.1 + 1, by omega⟩ by
          simp only [Fin.le_def]; omega))
      have hpπ : α ⟨p.1 + 1, by omega⟩ - α ⟨p.1, by omega⟩ ≤ 2 * Real.pi := by
        have hlo : α ⟨0, by omega⟩ ≤ α ⟨p.1, by omega⟩ :=
          hmono (show (⟨0, by omega⟩ : Fin N) ≤ ⟨p.1, by omega⟩ by simp only [Fin.le_def]; omega)
        have hhi : α ⟨p.1 + 1, by omega⟩ ≤ α ⟨N - 1, by omega⟩ :=
          hmono (show (⟨p.1 + 1, by omega⟩ : Fin N) ≤ ⟨N - 1, by omega⟩ by
            simp only [Fin.le_def]; omega)
        linarith [Real.pi_pos]
      rw [blochNorm_eqUnitVec_sub hp0 hpπ]
      ring
    rw [hadd_eq]
    simp_rw [hsub_eq, ← Finset.mul_sum]
    linarith
  exact theorem8_unbiased_sufficient hN (fun k => η • eqUnitVec (α k)) _ hcond

/-! ## Section 5: Theorem 4 part 1 (necessary condition) & Corollary 1 (two POVMs) -/

/-- Convexity of the Bloch norm over the hypercube `[-1, 1]^N` with an arbitrary offset `w`:
if `|c_k| ≤ 1` for all `k : Fin N`, then `‖w + ∑ c_k v_k‖` is bounded above by any uniform
bound `M` valid at all sign vertices `x : Fin N → Bool`. -/
private lemma blochNorm_add_cube_le :
    ∀ {N : ℕ} (w : Bloch3) (v : Fin N → Bloch3) (c : Fin N → ℝ) (M : ℝ),
      (∀ k, -1 ≤ c k ∧ c k ≤ 1) →
      (∀ x : Fin N → Bool,
        blochNorm (w + ∑ k : Fin N, (if x k then (-1 : ℝ) else 1) • v k) ≤ M) →
      blochNorm (w + ∑ k : Fin N, c k • v k) ≤ M
  | 0, w, _, _, M, _, hM => by
    have h0 := hM (fun k => Fin.elim0 k)
    simpa using h0
  | N + 1, w, v, c, M, hc, hM => by
    have hdecomp : w + ∑ k : Fin (N + 1), c k • v k =
        ((1 + c 0) / 2) • ((w + v 0) + ∑ k : Fin N, c k.succ • v k.succ) +
        ((1 - c 0) / 2) • ((w + (-v 0)) + ∑ k : Fin N, c k.succ • v k.succ) := by
      rw [Fin.sum_univ_succ]
      ext j
      simp only [Pi.add_apply, Pi.smul_apply, Pi.neg_apply, smul_eq_mul]
      ring
    have hplus : blochNorm ((w + v 0) + ∑ k : Fin N, c k.succ • v k.succ) ≤ M := by
      apply blochNorm_add_cube_le (w + v 0) (fun k => v k.succ) (fun k => c k.succ) M
        (fun k => hc k.succ)
      intro x
      have hx := hM (Fin.cons false x)
      rw [Fin.sum_univ_succ] at hx
      have heq : w + ((if (Fin.cons (α := fun _ => Bool) false x) 0 then (-1 : ℝ) else 1) • v 0 +
          ∑ k : Fin N, (if (Fin.cons (α := fun _ => Bool) false x) k.succ then (-1 : ℝ) else 1) • v k.succ) =
          (w + v 0) + ∑ k : Fin N, (if x k then (-1 : ℝ) else 1) • v k.succ := by
        simp [add_assoc]
      rwa [heq] at hx
    have hminus : blochNorm ((w + (-v 0)) + ∑ k : Fin N, c k.succ • v k.succ) ≤ M := by
      apply blochNorm_add_cube_le (w + (-v 0)) (fun k => v k.succ) (fun k => c k.succ) M
        (fun k => hc k.succ)
      intro x
      have hx := hM (Fin.cons true x)
      rw [Fin.sum_univ_succ] at hx
      have heq : w + ((if (Fin.cons (α := fun _ => Bool) true x) 0 then (-1 : ℝ) else 1) • v 0 +
          ∑ k : Fin N, (if (Fin.cons (α := fun _ => Bool) true x) k.succ then (-1 : ℝ) else 1) • v k.succ) =
          (w + (-v 0)) + ∑ k : Fin N, (if x k then (-1 : ℝ) else 1) • v k.succ := by
        simp [add_assoc]
      rwa [heq] at hx
    have hc0 := hc 0
    have h1 : 0 ≤ (1 + c 0) / 2 := by linarith
    have h2 : 0 ≤ (1 - c 0) / 2 := by linarith
    rw [hdecomp]
    calc
      blochNorm (((1 + c 0) / 2) • ((w + v 0) + ∑ k : Fin N, c k.succ • v k.succ) +
          ((1 - c 0) / 2) • ((w + (-v 0)) + ∑ k : Fin N, c k.succ • v k.succ))
        ≤ blochNorm (((1 + c 0) / 2) • ((w + v 0) + ∑ k : Fin N, c k.succ • v k.succ)) +
          blochNorm (((1 - c 0) / 2) • ((w + (-v 0)) + ∑ k : Fin N, c k.succ • v k.succ)) :=
        blochNorm_add_le _ _
      _ = ((1 + c 0) / 2) * blochNorm ((w + v 0) + ∑ k : Fin N, c k.succ • v k.succ) +
          ((1 - c 0) / 2) * blochNorm ((w + (-v 0)) + ∑ k : Fin N, c k.succ • v k.succ) := by
        rw [blochNorm_smul, blochNorm_smul, abs_of_nonneg h1, abs_of_nonneg h2]
      _ ≤ ((1 + c 0) / 2) * M + ((1 - c 0) / 2) * M := by nlinarith
      _ = M := by ring

/-- **Theorem 4 part 1 (Andrejic–Kunjwal 2020, Sec. II.B.3, Eq. (26))**:
Let `E_k(±1) = (I ± η n_k · σ) / 2` (`k = 0, ..., N - 1`) be `N` unbiased binary qubit POVMs
with unit Bloch vectors `n_k` (`‖n_k‖ = 1`). If `{E_k}` is jointly measurable and `M` upper-bounds
`‖∑_k x_k n_k‖` over all sign assignments `x ∈ {±1}^N`, then `N * η ≤ M`. -/
theorem theorem4_necessary {N : ℕ} (n : Fin N → Bloch3) (hn : ∀ k, blochNorm (n k) = 1)
    {η M : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hM : ∀ x : Fin N → Bool,
      blochNorm (∑ k : Fin N, (if x k then (-1 : ℝ) else 1) • n k) ≤ M)
    (hjm : JointlyMeasurable (fun k : Fin N => unbiasedQubitPOVM η (n k) hη0 hη1 (hn k))) :
    (N : ℝ) * η ≤ M := by
  rcases hjm with ⟨Λ, _, G, P, hP⟩
  let c : Λ → Fin N → ℝ := fun l k => (P k).prob l false - (P k).prob l true
  have hc : ∀ l k, -1 ≤ c l k ∧ c l k ≤ 1 := by
    intro l k
    have h0 := (P k).nonneg l false
    have h1 := (P k).nonneg l true
    have hs := (P k).sum_one l
    rw [Fintype.sum_bool] at hs
    dsimp only [c]
    constructor <;> linarith
  have hdiff : ∀ k : Fin N,
      η • pauliDot (n k) = ∑ l : Λ, c l k • G.mats l := by
    intro k
    have hkf := congrArg (fun M => M.mats false) (hP k)
    have hkt := congrArg (fun M => M.mats true) (hP k)
    have hsub : (unbiasedQubitPOVM η (n k) hη0 hη1 (hn k)).mats false -
        (unbiasedQubitPOVM η (n k) hη0 hη1 (hn k)).mats true = η • pauliDot (n k) := by
      change blochEffect ((1 + 0) / 2) ((1 / 2 : ℝ) • (η • n k)) -
          blochEffect ((1 - 0) / 2) ((-(1 / 2 : ℝ)) • (η • n k)) = η • pauliDot (n k)
      unfold blochEffect
      rw [pauliDot_smul, pauliDot_smul, pauliDot_smul, pauliDot_smul]
      simp only [add_zero, sub_zero]
      module
    rw [← hsub, hkf, hkt]
    change ∑ l : Λ, (P k).prob l false • G.mats l - ∑ l : Λ, (P k).prob l true • G.mats l = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [c]
    rw [sub_smul]
  have hLHS : 2 * (N : ℝ) * η =
      ∑ l : Λ, ⟪pauliDot (∑ k : Fin N, c l k • n k), G.mats l⟫ := by
    have hterm : ∀ k : Fin N, ⟪pauliDot (n k), η • pauliDot (n k)⟫ = 2 * η := by
      intro k
      rw [real_inner_smul_right, pauliDot_inner_pauliDot]
      have hdot : blochDot (n k) (n k) = 1 := by
        have hsq := blochNorm_sq (n k)
        rw [hn k, one_pow] at hsq
        unfold blochDot blochNormSq at *
        linarith
      rw [hdot]; ring
    calc
      2 * (N : ℝ) * η = ∑ _k : Fin N, (2 * η) := by simp; ring
      _ = ∑ k : Fin N, ⟪pauliDot (n k), η • pauliDot (n k)⟫ := by
        refine Finset.sum_congr rfl fun k _ => (hterm k).symm
      _ = ∑ k : Fin N, ⟪pauliDot (n k), ∑ l : Λ, c l k • G.mats l⟫ := by
        refine Finset.sum_congr rfl fun k _ => by rw [hdiff k]
      _ = ∑ k : Fin N, ∑ l : Λ, c l k * ⟪pauliDot (n k), G.mats l⟫ := by
        refine Finset.sum_congr rfl fun k _ => by
          rw [inner_sum]
          refine Finset.sum_congr rfl fun l _ => by rw [real_inner_smul_right]
      _ = ∑ l : Λ, ∑ k : Fin N, c l k * ⟪pauliDot (n k), G.mats l⟫ := Finset.sum_comm
      _ = ∑ l : Λ, ⟪pauliDot (∑ k : Fin N, c l k • n k), G.mats l⟫ := by
        refine Finset.sum_congr rfl fun l _ => by
          rw [pauliDot_sum, sum_inner]
          refine Finset.sum_congr rfl fun k _ => by
            rw [pauliDot_smul, real_inner_smul_left]
  have hRHS : ∑ l : Λ, ⟪pauliDot (∑ k : Fin N, c l k • n k), G.mats l⟫ ≤ 2 * M := by
    have hstep : ∀ l : Λ,
        ⟪pauliDot (∑ k : Fin N, c l k • n k), G.mats l⟫ ≤ M * (G.mats l).trace := by
      intro l
      have h1 := inner_pauliDot_le_norm_mul_trace (∑ k : Fin N, c l k • n k) (G.nonneg l)
      have h2 : blochNorm (∑ k : Fin N, c l k • n k) ≤ M := by
        have h0 := blochNorm_add_cube_le 0 n (c l) M (hc l) (fun x => by simpa using hM x)
        simpa using h0
      have htr : 0 ≤ (G.mats l).trace := by
        rw [← HermitianMat.one_inner]
        exact HermitianMat.inner_ge_zero (by rw [HermitianMat.zero_le_iff]; exact Matrix.PosSemidef.one)
          (G.nonneg l)
      exact le_trans h1 (mul_le_mul_of_nonneg_right h2 htr)
    have htr_sum : ∑ l : Λ, (G.mats l).trace = 2 := by
      have h1 : ∀ l : Λ, (G.mats l).trace = ⟪(1 : HermitianMat (Fin 2) ℂ), G.mats l⟫ :=
        fun l => (HermitianMat.one_inner _).symm
      simp_rw [h1, ← inner_sum, G.normalized, HermitianMat.one_inner]
      simp [HermitianMat.trace, Matrix.trace, Matrix.diag]
    calc
      ∑ l : Λ, ⟪pauliDot (∑ k : Fin N, c l k • n k), G.mats l⟫
        ≤ ∑ l : Λ, M * (G.mats l).trace := Finset.sum_le_sum fun l _ => hstep l
      _ = M * ∑ l : Λ, (G.mats l).trace := (Finset.mul_sum _ _ _).symm
      _ = 2 * M := by rw [htr_sum]; ring
  linarith

/-- **Corollary 1 (Busch 1986; Andrejic–Kunjwal 2020, Sec. II.B.1)**:
Two coplanar unbiased binary qubit POVMs of equal purity `η ∈ [0, 1]` at angles `θ₁ ≤ θ₂ ≤ θ₁ + π`
are jointly measurable if and only if `η * (sin((θ₂ - θ₁)/2) + cos((θ₂ - θ₁)/2)) ≤ 1`. -/
theorem corollary1_two_unbiased_iff {θ₁ θ₂ η : ℝ}
    (h0 : 0 ≤ θ₂ - θ₁) (hπ : θ₂ - θ₁ ≤ Real.pi)
    (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    JointlyMeasurablePair
      (unbiasedQubitPOVM η (eqUnitVec θ₁) hη0 hη1 (blochNorm_eqUnitVec θ₁))
      (unbiasedQubitPOVM η (eqUnitVec θ₂) hη0 hη1 (blochNorm_eqUnitVec θ₂)) ↔
    η * (Real.sin ((θ₂ - θ₁) / 2) + Real.cos ((θ₂ - θ₁) / 2)) ≤ 1 := by
  let E₁ := unbiasedQubitPOVM η (eqUnitVec θ₁) hη0 hη1 (blochNorm_eqUnitVec θ₁)
  let E₂ := unbiasedQubitPOVM η (eqUnitVec θ₂) hη0 hη1 (blochNorm_eqUnitVec θ₂)
  constructor
  · intro hjm
    rcases (jointlyMeasurablePair_iff_exists_marginal E₁ E₂).mp hjm with ⟨M, hE₁, hE₂⟩
    let φ : ℝ := (θ₂ - θ₁) / 2
    let ψ : ℝ := (θ₁ + θ₂) / 2
    let e₁ : Bloch3 := ![Real.cos ψ, Real.sin ψ, 0]
    let e₂ : Bloch3 := ![Real.sin ψ, -Real.cos ψ, 0]
    have he₁_norm : blochNorm e₁ = 1 := by
      unfold blochNorm blochNormSq e₁
      simp [Real.cos_sq_add_sin_sq]
    have he₂_norm : blochNorm e₂ = 1 := by
      unfold blochNorm blochNormSq e₂
      simp [Real.sin_sq_add_cos_sq]
    have hff := inner_pauliDot_le_norm_mul_trace e₁ (M.nonneg (false, false))
    have htt := inner_pauliDot_le_norm_mul_trace (-e₁) (M.nonneg (true, true))
    have hft := inner_pauliDot_le_norm_mul_trace e₂ (M.nonneg (false, true))
    have htf := inner_pauliDot_le_norm_mul_trace (-e₂) (M.nonneg (true, false))
    rw [he₁_norm, one_mul] at hff
    rw [blochNorm_neg, he₁_norm, one_mul, pauliDot_neg, inner_neg_left] at htt
    rw [he₂_norm, one_mul] at hft
    rw [blochNorm_neg, he₂_norm, one_mul, pauliDot_neg, inner_neg_left] at htf
    have htr_sum : (M.mats (false, false)).trace + (M.mats (true, true)).trace +
        (M.mats (false, true)).trace + (M.mats (true, false)).trace = 2 := by
      have h := congrArg HermitianMat.trace M.normalized
      rw [Fintype.sum_prod_type, Fintype.sum_bool, Fintype.sum_bool, Fintype.sum_bool] at h
      simp only [HermitianMat.trace_add] at h
      have hone : (1 : HermitianMat (Fin 2) ℂ).trace = 2 := by
        simp [HermitianMat.trace, Matrix.trace, Matrix.diag]
      linarith
    have hE₁_diff : E₁.mats false - E₁.mats true = η • pauliDot (eqUnitVec θ₁) := by
      change blochEffect ((1 + 0) / 2) ((1 / 2 : ℝ) • (η • eqUnitVec θ₁)) -
          blochEffect ((1 - 0) / 2) ((-(1 / 2 : ℝ)) • (η • eqUnitVec θ₁)) = _
      unfold blochEffect
      rw [pauliDot_smul, pauliDot_smul, pauliDot_smul, pauliDot_smul]
      simp only [add_zero, sub_zero]
      module
    have hE₂_diff : E₂.mats false - E₂.mats true = η • pauliDot (eqUnitVec θ₂) := by
      change blochEffect ((1 + 0) / 2) ((1 / 2 : ℝ) • (η • eqUnitVec θ₂)) -
          blochEffect ((1 - 0) / 2) ((-(1 / 2 : ℝ)) • (η • eqUnitVec θ₂)) = _
      unfold blochEffect
      rw [pauliDot_smul, pauliDot_smul, pauliDot_smul, pauliDot_smul]
      simp only [add_zero, sub_zero]
      module
    have hM1 : M.mats (false, false) + M.mats (false, true) -
        (M.mats (true, false) + M.mats (true, true)) = η • pauliDot (eqUnitVec θ₁) := by
      rw [← hE₁_diff, hE₁]
      unfold marginalFst
      dsimp only
      rw [Fintype.sum_bool, Fintype.sum_bool]
      abel
    have hM2 : M.mats (false, false) + M.mats (true, false) -
        (M.mats (false, true) + M.mats (true, true)) = η • pauliDot (eqUnitVec θ₂) := by
      rw [← hE₂_diff, hE₂]
      unfold marginalSnd
      dsimp only
      rw [Fintype.sum_bool, Fintype.sum_bool]
      abel
    have hMdiag : (2 : ℝ) • (M.mats (false, false) - M.mats (true, true)) =
        η • pauliDot (eqUnitVec θ₁ + eqUnitVec θ₂) := by
      rw [pauliDot_add, smul_add, ← hM1, ← hM2]
      module
    have hManti : (2 : ℝ) • (M.mats (false, true) - M.mats (true, false)) =
        η • pauliDot (eqUnitVec θ₁ - eqUnitVec θ₂) := by
      rw [pauliDot_sub, smul_sub, smul_sub, ← hM1, ← hM2]
      module
    have hdot1 : blochDot e₁ (eqUnitVec θ₁ + eqUnitVec θ₂) = 2 * Real.cos φ := by
      unfold blochDot
      have he10 : e₁ 0 = Real.cos ψ := rfl
      have he11 : e₁ 1 = Real.sin ψ := rfl
      have he12 : e₁ 2 = 0 := rfl
      simp only [Pi.add_apply, he10, he11, he12, eqUnitVec_zero, eqUnitVec_one, eqUnitVec_two]
      have h1 : Real.cos ψ * Real.cos θ₁ + Real.sin ψ * Real.sin θ₁ = Real.cos (ψ - θ₁) :=
        (Real.cos_sub ψ θ₁).symm
      have h2 : Real.cos ψ * Real.cos θ₂ + Real.sin ψ * Real.sin θ₂ = Real.cos (θ₂ - ψ) := by
        rw [Real.cos_sub]; ring
      have ha1 : ψ - θ₁ = φ := by dsimp only [φ, ψ]; ring
      have ha2 : θ₂ - ψ = φ := by dsimp only [φ, ψ]; ring
      rw [ha1] at h1; rw [ha2] at h2
      linarith
    have hdot2 : blochDot e₂ (eqUnitVec θ₁ - eqUnitVec θ₂) = 2 * Real.sin φ := by
      unfold blochDot
      have he20 : e₂ 0 = Real.sin ψ := rfl
      have he21 : e₂ 1 = -Real.cos ψ := rfl
      have he22 : e₂ 2 = 0 := rfl
      simp only [Pi.sub_apply, he20, he21, he22, eqUnitVec_zero, eqUnitVec_one, eqUnitVec_two]
      have h1 : Real.sin ψ * Real.cos θ₁ - Real.cos ψ * Real.sin θ₁ = Real.sin (ψ - θ₁) :=
        (Real.sin_sub ψ θ₁).symm
      have h2 : Real.sin θ₂ * Real.cos ψ - Real.cos θ₂ * Real.sin ψ = Real.sin (θ₂ - ψ) :=
        (Real.sin_sub θ₂ ψ).symm
      have ha1 : ψ - θ₁ = φ := by dsimp only [φ, ψ]; ring
      have ha2 : θ₂ - ψ = φ := by dsimp only [φ, ψ]; ring
      rw [ha1] at h1; rw [ha2] at h2
      linarith
    have hI1 : 2 * (⟪pauliDot e₁, M.mats (false, false)⟫ - ⟪pauliDot e₁, M.mats (true, true)⟫) =
        4 * η * Real.cos φ := by
      rw [← inner_sub_right, ← real_inner_smul_right, hMdiag, real_inner_smul_right,
        pauliDot_inner_pauliDot, hdot1]
      ring
    have hI2 : 2 * (⟪pauliDot e₂, M.mats (false, true)⟫ - ⟪pauliDot e₂, M.mats (true, false)⟫) =
        4 * η * Real.sin φ := by
      rw [← inner_sub_right, ← real_inner_smul_right, hManti, real_inner_smul_right,
        pauliDot_inner_pauliDot, hdot2]
      ring
    change η * (Real.sin φ + Real.cos φ) ≤ 1
    linarith
  · intro hbound
    let α : Fin 2 → ℝ := fun k => if k = 0 then θ₁ else θ₂
    have hmono : Monotone α := by
      intro i j hij
      fin_cases i <;> fin_cases j <;> simp [α] at hij ⊢
      linarith
    have hspan : α ⟨2 - 1, by omega⟩ - α ⟨0, by omega⟩ ≤ Real.pi := by
      simpa [α] using hπ
    have hcond : η * (∑ p : Fin (2 - 1),
        Real.sin ((α ⟨p.1 + 1, by omega⟩ - α ⟨p.1, by omega⟩) / 2) +
        Real.cos ((α ⟨2 - 1, by omega⟩ - α ⟨0, by omega⟩) / 2)) ≤ 1 := by
      simpa [α] using hbound
    rcases theorem7_coplanar_sufficient (by omega : 1 ≤ 2) α hmono hspan hη0 hη1 hcond with
      ⟨Λ, hFin, G, P, hP⟩
    refine ⟨Λ, hFin, G, P 0, P 1, ?_, ?_⟩
    · simpa [E₁, α] using hP 0
    · simpa [E₂, α] using hP 1

/-! ## Section 6: Theorem 5 — Planar symmetric POVMs (necessary and sufficient) -/

/-- `N` planar symmetric binary qubit POVMs (Definition 6, Eq. (32)):
`E_k(±1) = (I ± η n_k · σ) / 2` with `n_k = (cos(kπ/N), sin(kπ/N), 0)` for `k : Fin N`. -/
def planarSymPOVM (N : ℕ) (η : ℝ) (hη0 : 0 ≤ η) (hη1 : η ≤ 1) (k : Fin N) : POVM Bool (Fin 2) :=
  unbiasedQubitPOVM η (eqUnitVec ((k.1 : ℝ) * Real.pi / N)) hη0 hη1 (blochNorm_eqUnitVec _)

/-- Key trigonometric sum bound for regular `2N`-gon projections:
for every `N ≥ 1` and every `φ : ℝ`,
`∑_{k=0}^{N-1} |cos(kπ/N - φ)| ≤ 1 / sin(π/(2N))`. -/
private lemma sum_abs_cos_planar_le {N : ℕ} (hN : 1 ≤ N) (φ : ℝ) :
    ∑ k : Fin N, |Real.cos ((k.1 : ℝ) * Real.pi / N - φ)| ≤
      1 / Real.sin (Real.pi / (2 * N)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hstep_pos : 0 < Real.pi / N := div_pos Real.pi_pos hNpos
  have hhalf_pos : 0 < Real.pi / (2 * N) := div_pos Real.pi_pos (by positivity)
  have hhalf_le : Real.pi / (2 * N) ≤ Real.pi / 2 := by
    have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
    have h2 : (2 : ℝ) ≤ 2 * N := by linarith
    exact div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h2
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * N)) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [Real.pi_pos])
  -- Shift by `m = ⌊(φ + π/2) / (π/N)⌋ + 1` so all angles lie in `(-π/2, π/2]`.
  let step : ℝ := Real.pi / N
  let m : ℤ := ⌊(φ + Real.pi / 2) / step⌋ + 1
  let t : ℝ := (m : ℝ) * step - (φ + Real.pi / 2)
  have ht_pos : 0 < t := by
    have hlt := Int.lt_floor_add_one ((φ + Real.pi / 2) / step)
    have hmul : (φ + Real.pi / 2) < ((⌊(φ + Real.pi / 2) / step⌋ : ℝ) + 1) * step := by
      rwa [div_lt_iff₀ hstep_pos] at hlt
    dsimp only [t, m]
    push_cast
    linarith
  have ht_le : t ≤ step := by
    have hle := Int.floor_le ((φ + Real.pi / 2) / step)
    have hmul : (⌊(φ + Real.pi / 2) / step⌋ : ℝ) * step ≤ φ + Real.pi / 2 := by
      rwa [le_div_iff₀ hstep_pos] at hle
    dsimp only [t, m]
    push_cast
    linarith
  -- Bijection `j ↦ ((m + j) % N).toNat` on `Fin N` preserves `|cos(· * step - φ)|`.
  let perm : Fin N ≃ Fin N :=
    Equiv.ofBijective (fun j : Fin N => ⟨((m + (j.1 : ℤ)) % (N : ℤ)).toNat, by
      have hmod_nn : 0 ≤ (m + (j.1 : ℤ)) % (N : ℤ) :=
        Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (by omega))
      have hmod_lt : (m + (j.1 : ℤ)) % (N : ℤ) < (N : ℤ) :=
        Int.emod_lt_of_pos _ (Nat.cast_pos.mpr (by omega))
      omega⟩) (by
      refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, rfl⟩
      intro j₁ j₂ h
      have hval : ((m + (j₁.1 : ℤ)) % (N : ℤ)).toNat = ((m + (j₂.1 : ℤ)) % (N : ℤ)).toNat :=
        congrArg Fin.val h
      have hnn1 : 0 ≤ (m + (j₁.1 : ℤ)) % (N : ℤ) :=
        Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (by omega))
      have hnn2 : 0 ≤ (m + (j₂.1 : ℤ)) % (N : ℤ) :=
        Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (by omega))
      have hmod_eq : (m + (j₁.1 : ℤ)) % (N : ℤ) = (m + (j₂.1 : ℤ)) % (N : ℤ) := by omega
      have hdvd : (N : ℤ) ∣ ((m + (j₁.1 : ℤ)) - (m + (j₂.1 : ℤ))) :=
        Int.ModEq.dvd hmod_eq.symm
      have hsub_eq : (m + (j₁.1 : ℤ)) - (m + (j₂.1 : ℤ)) = (j₁.1 : ℤ) - (j₂.1 : ℤ) := by ring
      have hdvd' : (N : ℤ) ∣ ((j₁.1 : ℤ) - (j₂.1 : ℤ)) := by rwa [hsub_eq] at hdvd
      have hj1 : (j₁.1 : ℤ) < N := by exact_mod_cast j₁.2
      have hj2 : (j₂.1 : ℤ) < N := by exact_mod_cast j₂.2
      rcases hdvd' with ⟨q, hq⟩
      have hq0 : q = 0 := by nlinarith
      rw [hq0, mul_zero] at hq
      have hjeq : (j₁.1 : ℤ) = (j₂.1 : ℤ) := by linarith
      ext
      exact Int.ofNat.inj hjeq)
  have hcos_eq : ∀ j : Fin N,
      |Real.cos (((perm j).1 : ℝ) * Real.pi / N - φ)| =
      Real.cos (-Real.pi / 2 + t + (j.1 : ℝ) * step) := by
    intro j
    let q : ℤ := (m + (j.1 : ℤ)) / (N : ℤ)
    have hnn : 0 ≤ (m + (j.1 : ℤ)) % (N : ℤ) :=
      Int.emod_nonneg _ (Int.ofNat_ne_zero.mpr (by omega))
    have hdiv : (m + (j.1 : ℤ)) = (N : ℤ) * q + ((perm j).1 : ℤ) := by
      have h := Int.mul_ediv_add_emod (m + (j.1 : ℤ)) (N : ℤ)
      have hp : ((perm j).1 : ℤ) = (m + (j.1 : ℤ)) % (N : ℤ) := by
        change ((((m + (j.1 : ℤ)) % (N : ℤ)).toNat) : ℤ) = _
        exact Int.toNat_of_nonneg hnn
      linarith
    have hang : -Real.pi / 2 + t + (j.1 : ℝ) * step =
        ((perm j).1 : ℝ) * Real.pi / N - φ + ((q - 1 : ℤ) : ℝ) * Real.pi := by
      have hdivR : (m : ℝ) + (j.1 : ℝ) = (N : ℝ) * (q : ℝ) + ((perm j).1 : ℝ) := by
        exact_mod_cast hdiv
      have h1 : -Real.pi / 2 + t + (j.1 : ℝ) * step =
          ((m : ℝ) + (j.1 : ℝ)) * (Real.pi / N) - φ - Real.pi := by
        dsimp only [t, step]; ring
      rw [h1, hdivR]
      have h2 : ((N : ℝ) * (q : ℝ) + ((perm j).1 : ℝ)) * (Real.pi / N) =
          (q : ℝ) * Real.pi + ((perm j).1 : ℝ) * Real.pi / N := by
        field_simp [hNpos.ne']
      rw [h2]; push_cast; ring
    have habs_shift : ∀ (x : ℝ) (z : ℤ), |Real.cos (x + (z : ℝ) * Real.pi)| = |Real.cos x| := by
      intro x z
      rcases Int.even_or_odd z with ⟨k, rfl⟩ | ⟨k, rfl⟩
      · have heq : x + ((k + k : ℤ) : ℝ) * Real.pi = x + (k : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [heq, Real.cos_add_int_mul_two_pi]
      · have heq : x + ((2 * k + 1 : ℤ) : ℝ) * Real.pi =
            (x + Real.pi) + (k : ℝ) * (2 * Real.pi) := by
          push_cast; ring
        rw [heq, Real.cos_add_int_mul_two_pi, Real.cos_add_pi, abs_neg]
    have hcos_nn : 0 ≤ Real.cos (-Real.pi / 2 + t + (j.1 : ℝ) * step) := by
      apply Real.cos_nonneg_of_mem_Icc
      have hj_le : (j.1 : ℝ) ≤ (N : ℝ) - 1 := by
        have h : j.1 + 1 ≤ N := j.2
        have h' : (j.1 : ℝ) + 1 ≤ N := by exact_mod_cast h
        linarith
      have hNstep : (N : ℝ) * step = Real.pi := by
        dsimp only [step]; field_simp [hNpos.ne']
      constructor
      · have hj0 : 0 ≤ (j.1 : ℝ) * step := mul_nonneg (Nat.cast_nonneg _) hstep_pos.le
        linarith
      · have hjmul : (j.1 : ℝ) * step ≤ ((N : ℝ) - 1) * step :=
          mul_le_mul_of_nonneg_right hj_le hstep_pos.le
        linarith
    rw [← abs_of_nonneg hcos_nn, hang, habs_shift]
  have hsum_eq : ∑ k : Fin N, |Real.cos ((k.1 : ℝ) * Real.pi / N - φ)| =
      ∑ j : Fin N, Real.cos (-Real.pi / 2 + t + (j.1 : ℝ) * step) := by
    rw [← Equiv.sum_comp perm]
    refine Finset.sum_congr rfl fun j _ => hcos_eq j
  rw [hsum_eq, le_div_iff₀ hsin_pos]
  -- Telescoping: `2 sin(step/2) * ∑ cos(A + j*step) = 2 cos(t - step/2) ≤ 2`
  have htele_step : ∀ j : Fin N,
      2 * Real.sin (step / 2) * Real.cos (-Real.pi / 2 + t + (j.1 : ℝ) * step) =
      Real.sin (-Real.pi / 2 + t + ((j.1 : ℝ) + 1) * step - step / 2) -
      Real.sin (-Real.pi / 2 + t + (j.1 : ℝ) * step - step / 2) := by
    intro j
    set A : ℝ := -Real.pi / 2 + t + (j.1 : ℝ) * step
    have h2 : -Real.pi / 2 + t + ((j.1 : ℝ) + 1) * step - step / 2 = A + step / 2 := by
      dsimp only [A]; ring
    have h3 : -Real.pi / 2 + t + (j.1 : ℝ) * step - step / 2 = A - step / 2 := rfl
    rw [h2, h3, Real.sin_add, Real.sin_sub]
    ring
  have htele_sum : ∀ m : ℕ,
      ∑ j ∈ Finset.range m,
        (Real.sin (-Real.pi / 2 + t + ((j : ℝ) + 1) * step - step / 2) -
         Real.sin (-Real.pi / 2 + t + (j : ℝ) * step - step / 2)) =
      Real.sin (-Real.pi / 2 + t + (m : ℝ) * step - step / 2) -
      Real.sin (-Real.pi / 2 + t - step / 2) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, ih]
      push_cast
      ring
  have hhalf_eq : step / 2 = Real.pi / (2 * N) := by
    dsimp only [step]; ring
  have hNstep : (N : ℝ) * step = Real.pi := by
    dsimp only [step]; field_simp [hNpos.ne']
  have h2sum :
      2 * Real.sin (Real.pi / (2 * N)) *
        ∑ j : Fin N, Real.cos (-Real.pi / 2 + t + (j.1 : ℝ) * step) =
      2 * Real.cos (t - step / 2) := by
    rw [← hhalf_eq, Finset.mul_sum]
    simp_rw [htele_step]
    rw [Fin.sum_univ_eq_sum_range
      (fun j : ℕ => Real.sin (-Real.pi / 2 + t + ((j : ℝ) + 1) * step - step / 2) -
        Real.sin (-Real.pi / 2 + t + (j : ℝ) * step - step / 2)) N,
      htele_sum N, hNstep]
    have h1 : -Real.pi / 2 + t + Real.pi - step / 2 = (t - step / 2) + Real.pi / 2 := by ring
    have h2 : -Real.pi / 2 + t - step / 2 = (t - step / 2) - Real.pi / 2 := by ring
    rw [h1, h2, Real.sin_add_pi_div_two, Real.sin_sub_pi_div_two]
    ring
  have hcos_le : Real.cos (t - step / 2) ≤ 1 := Real.cos_le_one _
  linarith

/-- **Theorem 5 (Andrejic–Kunjwal 2020, Sec. II.B.6, Eqs. (32)–(35))**:
For every `N ≥ 1`, `N` planar symmetric binary qubit POVMs of sharpness `η ∈ [0, 1]` are jointly
measurable if and only if `η ≤ 1 / (N * sin(π / (2N)))`. -/
theorem theorem5_planar_symmetric_iff {N : ℕ} (hN : 1 ≤ N) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    JointlyMeasurable (planarSymPOVM N η hη0 hη1) ↔
      η ≤ 1 / ((N : ℝ) * Real.sin (Real.pi / (2 * N))) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hhalf_pos : 0 < Real.pi / (2 * N) := div_pos Real.pi_pos (by positivity)
  have hsin_pos : 0 < Real.sin (Real.pi / (2 * N)) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by
      have h1 : (1 : ℝ) ≤ N := by exact_mod_cast hN
      have h2 : Real.pi / (2 * N) ≤ Real.pi / 2 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
      linarith [Real.pi_pos])
  have hdenom_pos : 0 < (N : ℝ) * Real.sin (Real.pi / (2 * N)) := mul_pos hNpos hsin_pos
  rw [le_div_iff₀ hdenom_pos]
  constructor
  · intro hjm
    have hM : ∀ x : Fin N → Bool,
        blochNorm (∑ k : Fin N, (if x k then (-1 : ℝ) else 1) •
          eqUnitVec ((k.1 : ℝ) * Real.pi / N)) ≤ 1 / Real.sin (Real.pi / (2 * N)) := by
      intro x
      set v : Bloch3 := ∑ k : Fin N, (if x k then (-1 : ℝ) else 1) •
        eqUnitVec ((k.1 : ℝ) * Real.pi / N)
      by_cases hv : blochNorm v = 0
      · rw [hv]; exact (div_pos one_pos hsin_pos).le
      · have hv_pos : 0 < blochNorm v := lt_of_le_of_ne (blochNorm_nonneg v) (Ne.symm hv)
        have hv2 : v 2 = 0 := by
          dsimp only [v]
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, eqUnitVec_two, mul_zero,
            Finset.sum_const_zero]
        set ux : ℝ := v 0 / blochNorm v
        set uy : ℝ := v 1 / blochNorm v
        have hunit : ux ^ 2 + uy ^ 2 = 1 := by
          have hsq := blochNorm_sq v
          unfold blochNormSq at hsq
          rw [hv2] at hsq
          dsimp only [ux, uy]
          field_simp [hv_pos.ne']
          linarith
        have hux_le : -1 ≤ ux ∧ ux ≤ 1 := by
          constructor <;> nlinarith [sq_nonneg uy]
        let φ : ℝ := if 0 ≤ uy then Real.arccos ux else -Real.arccos ux
        have hcosφ : Real.cos φ = ux := by
          dsimp only [φ]
          split_ifs
          · exact Real.cos_arccos hux_le.1 hux_le.2
          · rw [Real.cos_neg]; exact Real.cos_arccos hux_le.1 hux_le.2
        have hsinφ : Real.sin φ = uy := by
          dsimp only [φ]
          have hsin_arccos : Real.sin (Real.arccos ux) = Real.sqrt (1 - ux ^ 2) :=
            Real.sin_arccos ux
          have h1 : 1 - ux ^ 2 = uy ^ 2 := by linarith
          split_ifs with h
          · rw [hsin_arccos, h1, Real.sqrt_sq h]
          · rw [Real.sin_neg, hsin_arccos, h1, Real.sqrt_sq_eq_abs, abs_of_neg (not_le.mp h)]
            ring
        have hnorm_eq : blochNorm v = blochDot (eqUnitVec φ) v := by
          unfold blochDot
          rw [eqUnitVec_zero, eqUnitVec_one, eqUnitVec_two, hcosφ, hsinφ, zero_mul, add_zero]
          dsimp only [ux, uy]
          have hsq := blochNorm_sq v
          unfold blochNormSq at hsq
          rw [hv2] at hsq
          field_simp [hv_pos.ne']
          linarith
        have hdot_expand : blochDot (eqUnitVec φ) v =
            ∑ k : Fin N, (if x k then (-1 : ℝ) else 1) *
              Real.cos ((k.1 : ℝ) * Real.pi / N - φ) := by
          dsimp only [v]
          unfold blochDot
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
            eqUnitVec_zero, eqUnitVec_one, eqUnitVec_two,
            mul_zero, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [Real.cos_sub]
          ring
        have hle_abs : blochNorm v ≤ ∑ k : Fin N, |Real.cos ((k.1 : ℝ) * Real.pi / N - φ)| := by
          rw [hnorm_eq, hdot_expand]
          refine Finset.sum_le_sum fun k _ => ?_
          cases x k <;> simp [le_abs_self, neg_le_abs]
        exact le_trans hle_abs (sum_abs_cos_planar_le hN φ)
    have hnec := theorem4_necessary (fun k : Fin N => eqUnitVec ((k.1 : ℝ) * Real.pi / N))
      (fun k => blochNorm_eqUnitVec _) hη0 hη1 hM hjm
    rw [le_div_iff₀ hsin_pos] at hnec
    linarith
  · intro hbound
    let α : Fin N → ℝ := fun k => (k.1 : ℝ) * Real.pi / N
    have hmono : Monotone α := by
      intro i j hij
      dsimp only [α]
      have hcast : (i.1 : ℝ) ≤ (j.1 : ℝ) := by exact_mod_cast hij
      exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast Real.pi_pos.le) hNpos.le
    have hspan : α ⟨N - 1, by omega⟩ - α ⟨0, by omega⟩ ≤ Real.pi := by
      dsimp only [α]
      simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero]
      have hle : ((N - 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast Nat.sub_le N 1
      rw [div_le_iff₀ hNpos]
      nlinarith [Real.pi_pos]
    have hsum_val :
        ∑ p : Fin (N - 1), Real.sin ((α ⟨p.1 + 1, by omega⟩ - α ⟨p.1, by omega⟩) / 2) +
        Real.cos ((α ⟨N - 1, by omega⟩ - α ⟨0, by omega⟩) / 2) =
        (N : ℝ) * Real.sin (Real.pi / (2 * N)) := by
      have hstep : ∀ p : Fin (N - 1),
          (α ⟨p.1 + 1, by omega⟩ - α ⟨p.1, by omega⟩) / 2 = Real.pi / (2 * N) := by
        intro p
        dsimp only [α]
        push_cast
        field_simp [hNpos.ne']
        ring
      simp_rw [hstep, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      have hlast : (α ⟨N - 1, by omega⟩ - α ⟨0, by omega⟩) / 2 =
          Real.pi / 2 - Real.pi / (2 * N) := by
        dsimp only [α]
        simp only [Nat.cast_zero, zero_mul, zero_div, sub_zero]
        have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
        rw [hcast]
        field_simp [hNpos.ne']
      rw [hlast, Real.cos_pi_div_two_sub]
      have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
      rw [hcast]
      ring
    have hcond :
        η * (∑ p : Fin (N - 1), Real.sin ((α ⟨p.1 + 1, by omega⟩ - α ⟨p.1, by omega⟩) / 2) +
          Real.cos ((α ⟨N - 1, by omega⟩ - α ⟨0, by omega⟩) / 2)) ≤ 1 := by
      rw [hsum_val]; linarith
    exact theorem7_coplanar_sufficient hN α hmono hspan hη0 hη1 hcond

/-! ## Section 7: Section III.A — N-Cycle scenarios on a single qubit -/

/-- Monotonicity of `sin(x/2) + cos(x/2)` on `[0, π/2]` and symmetry about `π/2`:
for `0 ≤ x ≤ π`, `sin(x/2) + cos(x/2) = √2 * sin(x/2 + π/4)`, which achieves its minimum at
`x = 0, π` and is symmetric under `x ↦ π - x`. -/
private lemma sin_add_cos_half_eq (x : ℝ) :
    Real.sin (x / 2) + Real.cos (x / 2) = Real.sqrt 2 * Real.sin (x / 2 + Real.pi / 4) := by
  rw [Real.sin_add, Real.sin_pi_div_four, Real.cos_pi_div_four]
  have h1 : Real.sqrt 2 * (Real.sin (x / 2) * (Real.sqrt 2 / 2) +
      Real.cos (x / 2) * (Real.sqrt 2 / 2)) =
      (Real.sqrt 2 * Real.sqrt 2) / 2 * (Real.sin (x / 2) + Real.cos (x / 2)) := by ring
  rw [h1, Real.mul_self_sqrt (by norm_num)]
  ring

/-- **Section III.A (Andrejic–Kunjwal 2020, Eqs. (64)–(66)): `N`-Cycle scenarios on a qubit**:
For every `N ≥ 4`:
1. The interval `((sin(π/N) + cos(π/N))⁻¹, (sin(π/(2N)) + cos(π/(2N)))⁻¹]` is nonempty and
   lies inside `(0, 1]`.
2. For every purity `η` in this interval, the `N` planar symmetric qubit POVMs realize the
   exact `N`-cycle compatibility graph: a pair `{E_j, E_k}` (`j ≠ k`) is jointly measurable if
   and only if `j` and `k` are cyclically adjacent (`|j - k| = 1` or `|j - k| = N - 1`). -/
theorem ncycle_planar_symmetric_realization {N : ℕ} (hN : 4 ≤ N) :
    let ηLo := 1 / (Real.sin (Real.pi / N) + Real.cos (Real.pi / N))
    let ηHi := 1 / (Real.sin (Real.pi / (2 * N)) + Real.cos (Real.pi / (2 * N)))
    (0 < ηLo ∧ ηLo < ηHi ∧ ηHi ≤ 1) ∧
    ∀ η : ℝ, (hη0 : 0 ≤ η) → (hη1 : η ≤ 1) → ηLo < η → η ≤ ηHi →
      ∀ j k : Fin N, j ≠ k →
        (JointlyMeasurablePair (planarSymPOVM N η hη0 hη1 j) (planarSymPOVM N η hη0 hη1 k) ↔
          (j.1 + 1 = k.1 ∨ k.1 + 1 = j.1 ∨ (j.1 = 0 ∧ k.1 = N - 1) ∨ (k.1 = 0 ∧ j.1 = N - 1))) := by
  intro ηLo ηHi
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN4 : (4 : ℝ) ≤ N := by exact_mod_cast hN
  have hdenHi_pos : 0 < Real.sin (Real.pi / (2 * N)) + Real.cos (Real.pi / (2 * N)) := by
    have ha0 : 0 < Real.pi / (2 * N) := div_pos Real.pi_pos (by positivity)
    have ha1 : Real.pi / (2 * N) ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hs := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
    have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha1⟩
    linarith
  have hdenLo_pos : 0 < Real.sin (Real.pi / N) + Real.cos (Real.pi / N) := by
    have ha0 : 0 < Real.pi / N := div_pos Real.pi_pos hNpos
    have ha1 : Real.pi / N ≤ Real.pi / 2 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith)
    have hs := Real.sin_pos_of_pos_of_lt_pi ha0 (by linarith [Real.pi_pos])
    have hc := Real.cos_nonneg_of_mem_Icc ⟨by linarith [Real.pi_pos], ha1⟩
    linarith
  have hden_lt : Real.sin (Real.pi / (2 * N)) + Real.cos (Real.pi / (2 * N)) <
      Real.sin (Real.pi / N) + Real.cos (Real.pi / N) := by
    have h1 : Real.sin (Real.pi / (2 * N)) + Real.cos (Real.pi / (2 * N)) =
        Real.sqrt 2 * Real.sin (Real.pi / (2 * N) + Real.pi / 4) := by
      have h := sin_add_cos_half_eq (Real.pi / N)
      have heq : Real.pi / N / 2 = Real.pi / (2 * N) := by ring
      rwa [heq] at h
    have h2 : Real.sin (Real.pi / N) + Real.cos (Real.pi / N) =
        Real.sqrt 2 * Real.sin (Real.pi / N + Real.pi / 4) := by
      have h := sin_add_cos_half_eq (2 * Real.pi / N)
      have heq : 2 * Real.pi / N / 2 = Real.pi / N := by ring
      rwa [heq] at h
    rw [h1, h2]
    apply mul_lt_mul_of_pos_left _ (Real.sqrt_pos.mpr (by norm_num))
    apply Real.sin_lt_sin_of_lt_of_le_pi_div_two
    · have : 0 < Real.pi / (2 * N) := div_pos Real.pi_pos (by positivity)
      linarith [Real.pi_pos]
    · have hle : Real.pi / N ≤ Real.pi / 4 :=
        div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) hN4
      linarith
    · have hlt : Real.pi / (2 * N) < Real.pi / N := by
        apply div_lt_div_of_pos_left Real.pi_pos hNpos (by linarith)
      linarith
  have hdenHi_ge_one : 1 ≤ Real.sin (Real.pi / (2 * N)) + Real.cos (Real.pi / (2 * N)) := by
    have h1 := sin_add_cos_half_eq (Real.pi / N)
    have heq : Real.pi / N / 2 = Real.pi / (2 * N) := by ring
    rw [heq] at h1
    rw [h1]
    have hsin_ge : Real.sin (Real.pi / 4) ≤ Real.sin (Real.pi / (2 * N) + Real.pi / 4) := by
      apply Real.sin_le_sin_of_le_of_le_pi_div_two
      · linarith [Real.pi_pos]
      · have hle : Real.pi / (2 * N) ≤ Real.pi / 8 :=
          div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num : (0 : ℝ) < 8) (by linarith)
        linarith [Real.pi_pos]
      · have : 0 ≤ Real.pi / (2 * N) := (div_pos Real.pi_pos (by positivity)).le
        linarith
    have hval : Real.sqrt 2 * Real.sin (Real.pi / 4) = 1 := by
      rw [Real.sin_pi_div_four]
      have h := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
      linarith
    nlinarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)]
  refine ⟨⟨div_pos one_pos hdenLo_pos,
      one_div_lt_one_div_of_lt hdenHi_pos hden_lt,
      (div_le_one hdenHi_pos).mpr hdenHi_ge_one⟩, ?_⟩
  intro η hη0 hη1 hgt hle j k hne
  -- Reduce to `d := |j - k| ∈ {1, ..., N - 1}` via symmetry of `JointlyMeasurablePair`.
  have hpair_symm : ∀ {A B : POVM Bool (Fin 2)},
      JointlyMeasurablePair A B ↔ JointlyMeasurablePair B A := by
    intro A B
    constructor <;> (rintro ⟨Λ, hF, G, P₁, P₂, h₁, h₂⟩; exact ⟨Λ, hF, G, P₂, P₁, h₂, h₁⟩)
  have hpair_iff : ∀ a b : Fin N, a.1 < b.1 →
      (JointlyMeasurablePair (planarSymPOVM N η hη0 hη1 a) (planarSymPOVM N η hη0 hη1 b) ↔
        η * (Real.sin (((b.1 - a.1 : ℕ) : ℝ) * Real.pi / (2 * N)) +
          Real.cos (((b.1 - a.1 : ℕ) : ℝ) * Real.pi / (2 * N))) ≤ 1) := by
    intro a b hab
    have h0 : 0 ≤ (b.1 : ℝ) * Real.pi / N - (a.1 : ℝ) * Real.pi / N := by
      have hcast : (a.1 : ℝ) ≤ (b.1 : ℝ) := by exact_mod_cast hab.le
      have hdiff : (b.1 : ℝ) * Real.pi / N - (a.1 : ℝ) * Real.pi / N =
          ((b.1 : ℝ) - (a.1 : ℝ)) * Real.pi / N := by ring
      rw [hdiff]
      exact div_nonneg (mul_nonneg (by linarith) Real.pi_pos.le) hNpos.le
    have hπ : (b.1 : ℝ) * Real.pi / N - (a.1 : ℝ) * Real.pi / N ≤ Real.pi := by
      have hlt : (b.1 : ℝ) - (a.1 : ℝ) ≤ N := by
        have hb : (b.1 : ℝ) ≤ N := by exact_mod_cast b.2.le
        have ha : (0 : ℝ) ≤ a.1 := Nat.cast_nonneg _
        linarith
      have hdiff : (b.1 : ℝ) * Real.pi / N - (a.1 : ℝ) * Real.pi / N =
          ((b.1 : ℝ) - (a.1 : ℝ)) * Real.pi / N := by ring
      rw [hdiff, div_le_iff₀ hNpos]
      nlinarith [Real.pi_pos]
    have hiff := corollary1_two_unbiased_iff h0 hπ hη0 hη1
    have hang : ((b.1 : ℝ) * Real.pi / N - (a.1 : ℝ) * Real.pi / N) / 2 =
        ((b.1 - a.1 : ℕ) : ℝ) * Real.pi / (2 * N) := by
      rw [Nat.cast_sub hab.le]; ring
    rw [hang] at hiff
    exact hiff
  have hcheck_d : ∀ d : ℕ, 1 ≤ d → d ≤ N - 1 →
      (η * (Real.sin ((d : ℝ) * Real.pi / (2 * N)) +
        Real.cos ((d : ℝ) * Real.pi / (2 * N))) ≤ 1 ↔ (d = 1 ∨ d = N - 1)) := by
    intro d hd1 hdN
    have hval_eq : Real.sin ((d : ℝ) * Real.pi / (2 * N)) +
        Real.cos ((d : ℝ) * Real.pi / (2 * N)) =
        Real.sqrt 2 * Real.sin ((d : ℝ) * Real.pi / (2 * N) + Real.pi / 4) := by
      have h := sin_add_cos_half_eq ((d : ℝ) * Real.pi / N)
      have heq : (d : ℝ) * Real.pi / N / 2 = (d : ℝ) * Real.pi / (2 * N) := by ring
      rwa [heq] at h
    constructor
    · intro hle_d
      by_contra hnot
      push Not at hnot
      have hd2 : 2 ≤ d := by omega
      have hdN2 : d ≤ N - 2 := by omega
      have hge_lo : Real.sin (Real.pi / N) + Real.cos (Real.pi / N) ≤
          Real.sin ((d : ℝ) * Real.pi / (2 * N)) + Real.cos ((d : ℝ) * Real.pi / (2 * N)) := by
        rw [hval_eq]
        have hlo_eq : Real.sin (Real.pi / N) + Real.cos (Real.pi / N) =
            Real.sqrt 2 * Real.sin (Real.pi / N + Real.pi / 4) := by
          have h := sin_add_cos_half_eq (2 * Real.pi / N)
          have heq : 2 * Real.pi / N / 2 = Real.pi / N := by ring
          rwa [heq] at h
        rw [hlo_eq]
        apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg 2)
        -- Use symmetry `sin(x) = sin(π - x)` to fold into `[π/4, π/2]`.
        by_cases hmid : (d : ℝ) * Real.pi / (2 * N) ≤ Real.pi / 4
        · apply Real.sin_le_sin_of_le_of_le_pi_div_two
          · linarith [Real.pi_pos, div_pos Real.pi_pos hNpos]
          · linarith
          · have h2le : (2 : ℝ) ≤ d := by exact_mod_cast hd2
            have hcmp : Real.pi / N ≤ (d : ℝ) * Real.pi / (2 * N) := by
              rw [div_le_div_iff₀ hNpos (by positivity)]
              have hprod : (2 : ℝ) * Real.pi * N ≤ (d : ℝ) * Real.pi * N :=
                mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h2le Real.pi_pos.le) hNpos.le
              linarith
            linarith
        · push Not at hmid
          have hfold : Real.sin ((d : ℝ) * Real.pi / (2 * N) + Real.pi / 4) =
              Real.sin (Real.pi - ((d : ℝ) * Real.pi / (2 * N) + Real.pi / 4)) :=
            (Real.sin_pi_sub _).symm
          rw [hfold]
          apply Real.sin_le_sin_of_le_of_le_pi_div_two
          · linarith [Real.pi_pos, div_pos Real.pi_pos hNpos]
          · linarith
          · have hleN2 : (d : ℝ) ≤ (N : ℝ) - 2 := by
              have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := by
                rw [Nat.cast_sub (by omega), Nat.cast_ofNat]
              have h' : (d : ℝ) ≤ ((N - 2 : ℕ) : ℝ) := by exact_mod_cast hdN2
              linarith
            have hcmp : Real.pi / N + (d : ℝ) * Real.pi / (2 * N) ≤ Real.pi / 2 := by
              have h1 : Real.pi / N + (d : ℝ) * Real.pi / (2 * N) =
                  ((d : ℝ) + 2) * Real.pi / (2 * N) := by field_simp [hNpos.ne']; ring
              rw [h1, div_le_div_iff₀ (by positivity) (by norm_num)]
              nlinarith [Real.pi_pos]
            linarith
      have hgt1 : 1 < η * (Real.sin (Real.pi / N) + Real.cos (Real.pi / N)) := by
        rwa [div_lt_iff₀ hdenLo_pos] at hgt
      have hη_ge : η * (Real.sin (Real.pi / N) + Real.cos (Real.pi / N)) ≤
          η * (Real.sin ((d : ℝ) * Real.pi / (2 * N)) + Real.cos ((d : ℝ) * Real.pi / (2 * N))) :=
        mul_le_mul_of_nonneg_left hge_lo hη0
      linarith
    · rintro (rfl | rfl)
      · have hle1 : η * (Real.sin (Real.pi / (2 * N)) + Real.cos (Real.pi / (2 * N))) ≤ 1 :=
          (le_div_iff₀ hdenHi_pos).mp hle
        simpa using hle1
      · have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_one]
        have hang : ((N - 1 : ℕ) : ℝ) * Real.pi / (2 * N) = Real.pi / 2 - Real.pi / (2 * N) := by
          rw [hcast]; field_simp [hNpos.ne']
        rw [hang, Real.sin_pi_div_two_sub, Real.cos_pi_div_two_sub, add_comm]
        exact (le_div_iff₀ hdenHi_pos).mp hle
  rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt'
  · rw [hpair_iff j k hlt, hcheck_d (k.1 - j.1) (by omega) (by omega)]
    constructor <;> intro h <;> omega
  · rw [hpair_symm, hpair_iff k j hgt', hcheck_d (j.1 - k.1) (by omega) (by omega)]
    constructor <;> intro h <;> omega

/-! ## Section 8: Lemma 2, Corollary 7, Corollary 8 — N-Specker scenarios on a single qubit -/

/-- **Lemma 2 (Andrejic–Kunjwal 2020, Sec. III.B, Eq. (89))**:
For any `M`-element strictly increasing subset `idx : Fin M → Fin N` (`M ≥ 1`) of the `N`
planar symmetric qubit POVMs, the subset is jointly measurable whenever
`η * (∑_{p=0}^{M-2} sin((idx(p+1) - idx(p))π/(2N)) + cos((idx(M-1) - idx(0))π/(2N))) ≤ 1`. -/
theorem lemma2_subset_sufficient {N M : ℕ} (hM : 1 ≤ M)
    (idx : Fin M → Fin N) (hstrict : StrictMono idx)
    {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hbound : η * (∑ p : Fin (M - 1),
        Real.sin ((((idx ⟨p.1 + 1, by omega⟩).1 - (idx ⟨p.1, by omega⟩).1 : ℕ) : ℝ) *
          Real.pi / (2 * N)) +
        Real.cos ((((idx ⟨M - 1, by omega⟩).1 - (idx ⟨0, by omega⟩).1 : ℕ) : ℝ) *
          Real.pi / (2 * N))) ≤ 1) :
    JointlyMeasurable (fun r : Fin M => planarSymPOVM N η hη0 hη1 (idx r)) := by
  have hN1 : 1 ≤ N := by
    have h0 := (idx ⟨0, by omega⟩).2
    omega
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let α : Fin M → ℝ := fun r => ((idx r).1 : ℝ) * Real.pi / N
  have hmono : Monotone α := by
    intro i j hij
    dsimp only [α]
    have hlt : (idx i).1 ≤ (idx j).1 := hstrict.monotone hij
    have hcast : ((idx i).1 : ℝ) ≤ ((idx j).1 : ℝ) := by exact_mod_cast hlt
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hcast Real.pi_pos.le) hNpos.le
  have hspan : α ⟨M - 1, by omega⟩ - α ⟨0, by omega⟩ ≤ Real.pi := by
    dsimp only [α]
    have hdiff : ((idx ⟨M - 1, by omega⟩).1 : ℝ) * Real.pi / N -
        ((idx ⟨0, by omega⟩).1 : ℝ) * Real.pi / N =
        (((idx ⟨M - 1, by omega⟩).1 : ℝ) - ((idx ⟨0, by omega⟩).1 : ℝ)) * Real.pi / N := by ring
    rw [hdiff, div_le_iff₀ hNpos]
    have hle : ((idx ⟨M - 1, by omega⟩).1 : ℝ) ≤ N := by
      exact_mod_cast (idx ⟨M - 1, by omega⟩).2.le
    have h0 : (0 : ℝ) ≤ (idx ⟨0, by omega⟩).1 := Nat.cast_nonneg _
    nlinarith [Real.pi_pos]
  have hstep : ∀ p : Fin (M - 1),
      (α ⟨p.1 + 1, by omega⟩ - α ⟨p.1, by omega⟩) / 2 =
      (((idx ⟨p.1 + 1, by omega⟩).1 - (idx ⟨p.1, by omega⟩).1 : ℕ) : ℝ) *
        Real.pi / (2 * N) := by
    intro p
    dsimp only [α]
    have hle : (idx ⟨p.1, by omega⟩).1 ≤ (idx ⟨p.1 + 1, by omega⟩).1 :=
      hstrict.monotone (show (⟨p.1, by omega⟩ : Fin M) ≤ ⟨p.1 + 1, by omega⟩ by
        simp only [Fin.le_def]; omega)
    rw [Nat.cast_sub hle]
    ring
  have hlast : (α ⟨M - 1, by omega⟩ - α ⟨0, by omega⟩) / 2 =
      (((idx ⟨M - 1, by omega⟩).1 - (idx ⟨0, by omega⟩).1 : ℕ) : ℝ) *
        Real.pi / (2 * N) := by
    dsimp only [α]
    have hle : (idx ⟨0, by omega⟩).1 ≤ (idx ⟨M - 1, by omega⟩).1 :=
      hstrict.monotone (show (⟨0, by omega⟩ : Fin M) ≤ ⟨M - 1, by omega⟩ by
        simp only [Fin.le_def]; omega)
    rw [Nat.cast_sub hle]
    ring
  have hcond :
      η * (∑ p : Fin (M - 1), Real.sin ((α ⟨p.1 + 1, by omega⟩ - α ⟨p.1, by omega⟩) / 2) +
        Real.cos ((α ⟨M - 1, by omega⟩ - α ⟨0, by omega⟩) / 2)) ≤ 1 := by
    simp_rw [hstep, hlast]
    exact hbound
  exact theorem7_coplanar_sufficient hM α hmono hspan hη0 hη1 hcond

/-- Order-preserving index embedding `Fin (N - 1) → Fin N` omitting `miss : Fin N`. -/
def omitIdx {N : ℕ} (miss : Fin N) (r : Fin (N - 1)) : Fin N :=
  ⟨if r.1 < miss.1 then r.1 else r.1 + 1, by
    have hr := r.2; have hm := miss.2; split_ifs <;> omega⟩

/-- **Corollary 7 (Andrejic–Kunjwal 2020, Sec. III.B, Eq. (90))**:
For `N ≥ 3`, every `(N - 1)`-element subset (obtained by omitting any `miss : Fin N`) of the `N`
planar symmetric qubit POVMs is jointly measurable whenever
`η ≤ 1 / ((N - 2) * sin(π / (2N)) + sin(π / N))`. -/
theorem corollary7_N_minus_one_subset_sufficient {N : ℕ} (hN : 3 ≤ N)
    (miss : Fin N) {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1)
    (hbound : η * (((N : ℝ) - 2) * Real.sin (Real.pi / (2 * N)) + Real.sin (Real.pi / N)) ≤ 1) :
    JointlyMeasurable (fun r : Fin (N - 1) =>
      planarSymPOVM N η hη0 hη1 (omitIdx miss r)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  let idx : Fin (N - 1) → Fin N := omitIdx miss
  have hstrict : StrictMono idx := by
    intro a b hab
    change (if a.1 < miss.1 then a.1 else a.1 + 1) < (if b.1 < miss.1 then b.1 else b.1 + 1)
    have hlt : a.1 < b.1 := hab
    split_ifs <;> omega
  have hidx_val : ∀ r : Fin (N - 1),
      (idx r).1 = if r.1 < miss.1 then r.1 else r.1 + 1 := fun _ => rfl
  -- Evaluate the Lemma 2 denominator in all three cases: `miss = 0`, `miss = N - 1`, or interior.
  have hsum_eq :
      ∑ p : Fin (N - 1 - 1),
        Real.sin ((((idx ⟨p.1 + 1, by omega⟩).1 - (idx ⟨p.1, by omega⟩).1 : ℕ) : ℝ) *
          Real.pi / (2 * N)) +
      Real.cos ((((idx ⟨N - 1 - 1, by omega⟩).1 - (idx ⟨0, by omega⟩).1 : ℕ) : ℝ) *
        Real.pi / (2 * N)) =
      ((N : ℝ) - 2) * Real.sin (Real.pi / (2 * N)) + Real.sin (Real.pi / N) := by
    by_cases hm0 : miss.1 = 0
    · -- Case 1a: `miss = 0`, consecutive `1, ..., N - 1`
      have hstep : ∀ p : Fin (N - 1 - 1),
          (idx ⟨p.1 + 1, by omega⟩).1 - (idx ⟨p.1, by omega⟩).1 = 1 := by
        intro p
        rw [hidx_val, hidx_val]
        simp only [hm0, Nat.not_lt_zero, ↓reduceIte]
        omega
      have hspan : (idx ⟨N - 1 - 1, by omega⟩).1 - (idx ⟨0, by omega⟩).1 = N - 2 := by
        rw [hidx_val, hidx_val]
        simp only [hm0, Nat.not_lt_zero, ↓reduceIte]
        omega
      simp_rw [hstep, hspan, Nat.cast_one, one_mul, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub (by omega)
      have hcast2 : ((N - 1 - 1 : ℕ) : ℝ) = (N : ℝ) - 2 := by
        have : N - 1 - 1 = N - 2 := by omega
        rw [this]; exact hcast
      have hcos_eq : Real.cos (((N - 2 : ℕ) : ℝ) * Real.pi / (2 * N)) = Real.sin (Real.pi / N) := by
        rw [hcast]
        have hang : ((N : ℝ) - 2) * Real.pi / (2 * N) = Real.pi / 2 - Real.pi / N := by
          field_simp [hNpos.ne']
        rw [hang, Real.cos_pi_div_two_sub]
      rw [hcast2, hcos_eq]
    · by_cases hmN : miss.1 = N - 1
      · -- Case 1b: `miss = N - 1`, consecutive `0, ..., N - 2`
        have hstep : ∀ p : Fin (N - 1 - 1),
            (idx ⟨p.1 + 1, by omega⟩).1 - (idx ⟨p.1, by omega⟩).1 = 1 := by
          intro p
          rw [hidx_val, hidx_val]
          have h1 : p.1 + 1 < miss.1 := by omega
          have h2 : p.1 < miss.1 := by omega
          simp only [h1, h2, ↓reduceIte]
          omega
        have hspan : (idx ⟨N - 1 - 1, by omega⟩).1 - (idx ⟨0, by omega⟩).1 = N - 2 := by
          rw [hidx_val, hidx_val]
          have h1 : N - 1 - 1 < miss.1 := by omega
          have h2 : 0 < miss.1 := by omega
          simp only [h1, h2, ↓reduceIte]
          omega
        simp_rw [hstep, hspan, Nat.cast_one, one_mul, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        have hcast : ((N - 2 : ℕ) : ℝ) = (N : ℝ) - 2 := Nat.cast_sub (by omega)
        have hcast2 : ((N - 1 - 1 : ℕ) : ℝ) = (N : ℝ) - 2 := by
          have : N - 1 - 1 = N - 2 := by omega
          rw [this]; exact hcast
        have hcos_eq : Real.cos (((N - 2 : ℕ) : ℝ) * Real.pi / (2 * N)) = Real.sin (Real.pi / N) := by
          rw [hcast]
          have hang : ((N : ℝ) - 2) * Real.pi / (2 * N) = Real.pi / 2 - Real.pi / N := by
            field_simp [hNpos.ne']
          rw [hang, Real.cos_pi_div_two_sub]
        rw [hcast2, hcos_eq]
      · -- Case 2: interior `0 < miss < N - 1`, exactly one gap of size 2 at `p₀ = miss - 1`
        let p₀ : Fin (N - 1 - 1) := ⟨miss.1 - 1, by omega⟩
        have hstep_eq : ∀ p : Fin (N - 1 - 1),
            (idx ⟨p.1 + 1, by omega⟩).1 - (idx ⟨p.1, by omega⟩).1 =
            if p = p₀ then 2 else 1 := by
          intro p
          rw [hidx_val, hidx_val]
          by_cases hp : p = p₀
          · subst hp
            have h1 : ¬ (miss.1 - 1 + 1 < miss.1) := by omega
            have h2 : miss.1 - 1 < miss.1 := by omega
            simp only [p₀, h1, h2, ↓reduceIte]
            omega
          · have hp_ne : p.1 ≠ miss.1 - 1 := fun h => hp (Fin.ext h)
            by_cases hlt : p.1 < miss.1 - 1
            · have h1 : p.1 + 1 < miss.1 := by omega
              have h2 : p.1 < miss.1 := by omega
              simp only [hp, h1, h2, ↓reduceIte]
              omega
            · have h1 : ¬ (p.1 + 1 < miss.1) := by omega
              have h2 : ¬ (p.1 < miss.1) := by omega
              simp only [hp, h1, h2, ↓reduceIte]
              omega
        have hspan : (idx ⟨N - 1 - 1, by omega⟩).1 - (idx ⟨0, by omega⟩).1 = N - 1 := by
          rw [hidx_val, hidx_val]
          have h1 : ¬ (N - 1 - 1 < miss.1) := by omega
          have h2 : 0 < miss.1 := by omega
          simp only [h1, h2, ↓reduceIte]
          omega
        have hsin_sum :
            ∑ p : Fin (N - 1 - 1),
              Real.sin ((((idx ⟨p.1 + 1, by omega⟩).1 - (idx ⟨p.1, by omega⟩).1 : ℕ) : ℝ) *
                Real.pi / (2 * N)) =
            ((N : ℝ) - 3) * Real.sin (Real.pi / (2 * N)) + Real.sin (Real.pi / N) := by
          have hsplit := Finset.add_sum_erase Finset.univ
            (fun p : Fin (N - 1 - 1) =>
              Real.sin ((((idx ⟨p.1 + 1, by omega⟩).1 - (idx ⟨p.1, by omega⟩).1 : ℕ) : ℝ) *
                Real.pi / (2 * N)))
            (Finset.mem_univ p₀)
          rw [← hsplit, hstep_eq p₀]
          simp only [↓reduceIte, Nat.cast_ofNat]
          have h2eq : (2 : ℝ) * Real.pi / (2 * N) = Real.pi / N := by
            field_simp [hNpos.ne']
          rw [h2eq]
          have herase :
              ∑ p ∈ Finset.univ.erase p₀,
                Real.sin ((((idx ⟨p.1 + 1, by omega⟩).1 - (idx ⟨p.1, by omega⟩).1 : ℕ) : ℝ) *
                  Real.pi / (2 * N)) =
              ∑ _p ∈ Finset.univ.erase p₀, Real.sin (Real.pi / (2 * N)) := by
            refine Finset.sum_congr rfl fun p hp => ?_
            have hne : p ≠ p₀ := Finset.ne_of_mem_erase hp
            rw [hstep_eq p]
            simp only [hne, ↓reduceIte, Nat.cast_one, one_mul]
          rw [herase, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ p₀),
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcast : ((N - 1 - 1 - 1 : ℕ) : ℝ) = (N : ℝ) - 3 := by
            have : N - 1 - 1 - 1 = N - 3 := by omega
            rw [this]
            exact Nat.cast_sub hN
          rw [hcast]
          ring
        have hcos_eq : Real.cos (((N - 1 : ℕ) : ℝ) * Real.pi / (2 * N)) =
            Real.sin (Real.pi / (2 * N)) := by
          have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega), Nat.cast_one]
          rw [hcast]
          have hang : ((N : ℝ) - 1) * Real.pi / (2 * N) = Real.pi / 2 - Real.pi / (2 * N) := by
            field_simp [hNpos.ne']
          rw [hang, Real.cos_pi_div_two_sub]
        rw [hsin_sum, hspan, hcos_eq]
        ring
  have hcond :
      η * (∑ p : Fin (N - 1 - 1),
          Real.sin ((((idx ⟨p.1 + 1, by omega⟩).1 - (idx ⟨p.1, by omega⟩).1 : ℕ) : ℝ) *
            Real.pi / (2 * N)) +
        Real.cos ((((idx ⟨N - 1 - 1, by omega⟩).1 - (idx ⟨0, by omega⟩).1 : ℕ) : ℝ) *
          Real.pi / (2 * N))) ≤ 1 := by
    rw [hsum_eq]
    exact hbound
  exact lemma2_subset_sufficient (by omega : 1 ≤ N - 1) idx hstrict hη0 hη1 hcond

/-- **Corollary 8 (Andrejic–Kunjwal 2020, Sec. III.B, Eq. (93)): `N`-Specker scenarios on a qubit**:
For every integer `N ≥ 3`:
1. The interval `((N * sin(π / (2N)))⁻¹, ((N - 2) * sin(π / (2N)) + sin(π / N))⁻¹]` is nonempty
   and lies inside `(0, 1]`.
2. For every purity `η` in this interval, the `N` planar symmetric qubit POVMs realize an exact
   `N`-Specker scenario on a single qubit (`dim H = 2`): the full set of `N` POVMs is NOT
   jointly measurable, while EVERY `(N - 1)`-element subset (and hence every proper subset) IS
   jointly measurable. -/
theorem corollary8_N_specker_realization {N : ℕ} (hN : 3 ≤ N) :
    let ηMin := 1 / ((N : ℝ) * Real.sin (Real.pi / (2 * N)))
    let ηMax := 1 / (((N : ℝ) - 2) * Real.sin (Real.pi / (2 * N)) + Real.sin (Real.pi / N))
    (0 < ηMin ∧ ηMin < ηMax ∧ ηMax ≤ 1) ∧
    ∀ η : ℝ, (hη0 : 0 ≤ η) → (hη1 : η ≤ 1) → ηMin < η → η ≤ ηMax →
      ¬ JointlyMeasurable (planarSymPOVM N η hη0 hη1) ∧
      ∀ miss : Fin N,
        JointlyMeasurable (fun r : Fin (N - 1) =>
          planarSymPOVM N η hη0 hη1 (omitIdx miss r)) := by
  intro ηMin ηMax
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have hhalf_pos : 0 < Real.pi / (2 * N) := div_pos Real.pi_pos (by positivity)
  have hhalf_lt : Real.pi / (2 * N) < Real.pi / 2 := by
    apply div_lt_div_of_pos_left Real.pi_pos (by norm_num) (by linarith)
  have hsin_half_pos : 0 < Real.sin (Real.pi / (2 * N)) :=
    Real.sin_pos_of_pos_of_lt_pi hhalf_pos (by linarith [Real.pi_pos])
  have hcos_half_lt_one : Real.cos (Real.pi / (2 * N)) < 1 := by
    have hlt := Real.cos_lt_cos_of_nonneg_of_le_pi (le_refl 0) (by linarith [Real.pi_pos]) hhalf_pos
    simpa using hlt
  have hsin_double : Real.sin (Real.pi / N) =
      2 * Real.sin (Real.pi / (2 * N)) * Real.cos (Real.pi / (2 * N)) := by
    have h := Real.sin_two_mul (Real.pi / (2 * N))
    have heq : 2 * (Real.pi / (2 * N)) = Real.pi / N := by ring
    rwa [heq] at h
  have hsin_full_pos : 0 < Real.sin (Real.pi / N) := by
    have ha0 : 0 < Real.pi / N := div_pos Real.pi_pos hNpos
    have ha1 : Real.pi / N < Real.pi := div_lt_self Real.pi_pos (by linarith)
    exact Real.sin_pos_of_pos_of_lt_pi ha0 ha1
  have hdenMax_pos : 0 < ((N : ℝ) - 2) * Real.sin (Real.pi / (2 * N)) + Real.sin (Real.pi / N) := by
    nlinarith
  have hdenMin_pos : 0 < (N : ℝ) * Real.sin (Real.pi / (2 * N)) := mul_pos hNpos hsin_half_pos
  have hden_lt : ((N : ℝ) - 2) * Real.sin (Real.pi / (2 * N)) + Real.sin (Real.pi / N) <
      (N : ℝ) * Real.sin (Real.pi / (2 * N)) := by
    rw [hsin_double]
    nlinarith
  -- Show `ηMax ≤ 1`, i.e., `1 ≤ (N - 2) sin(π/(2N)) + sin(π/N)`:
  -- From `sin x ≥ (2/π) x` on `[0, π/2]` (or `sin(π/(2N)) ≥ (3/π) * ...`):
  -- Even simpler: `sin x ≥ (2 / π) * x` for `x ∈ [0, π/2]`!
  -- Wait: `(N - 2) * (2/π)*(π/(2N)) + (2/π)*(π/N) = (N - 2)/N + 2/N = 1`!!
  -- WHOA! That hits `1` EXACTLY for ALL `N ≥ 3`!
  have hsin_jordan : ∀ x : ℝ, 0 ≤ x → x ≤ Real.pi / 2 → (2 / Real.pi) * x ≤ Real.sin x := by
    intro x hx0 hx1
    exact Real.mul_le_sin hx0 hx1
  have hdenMax_ge_one : 1 ≤ ((N : ℝ) - 2) * Real.sin (Real.pi / (2 * N)) + Real.sin (Real.pi / N) := by
    have h1 := hsin_jordan (Real.pi / (2 * N)) hhalf_pos.le hhalf_lt.le
    have h2 := hsin_jordan (Real.pi / N) (div_pos Real.pi_pos hNpos).le
      (div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) (by linarith))
    have hs1 : (2 / Real.pi) * (Real.pi / (2 * N)) = 1 / N := by
      field_simp [Real.pi_pos.ne', hNpos.ne']
    have hs2 : (2 / Real.pi) * (Real.pi / N) = 2 / N := by
      field_simp [Real.pi_pos.ne', hNpos.ne']
    rw [hs1] at h1
    rw [hs2] at h2
    have hsum : ((N : ℝ) - 2) * (1 / N) + 2 / N = 1 := by
      field_simp [hNpos.ne']
      ring
    nlinarith
  refine ⟨⟨div_pos one_pos hdenMin_pos,
      one_div_lt_one_div_of_lt hdenMax_pos hden_lt,
      (div_le_one hdenMax_pos).mpr hdenMax_ge_one⟩, ?_⟩
  intro η hη0 hη1 hgt hle
  refine ⟨?_, ?_⟩
  · rw [theorem5_planar_symmetric_iff (by omega : 1 ≤ N) hη0 hη1]
    linarith
  · intro miss
    exact corollary7_N_minus_one_subset_sufficient hN miss hη0 hη1
      ((le_div_iff₀ hdenMax_pos).mp hle)

end QatlibQuantumInformation.Papers.MargSurgJM20
