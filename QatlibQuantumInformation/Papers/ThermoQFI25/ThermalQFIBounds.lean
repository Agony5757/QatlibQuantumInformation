module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

/-!
# Bounds on Quantum Fisher Information and Uncertainty Relations for Thermodynamically Conjugate Variables

Formalization of Ye-Ming Meng and Zhe-Yu Shi,
*Bounds on quantum Fisher information and uncertainty relations for thermodynamically conjugate
variables*, SciPost Phys. **20**, 177 (2026), arXiv:2511.05042v1 (2025).

## Main results

- `tanh_le_self_of_nonneg`, `qfiKernel`, `qfiKernel_pos`, `qfiKernel_le_half_beta`,
  `qfiKernel_chain`: exact proof of the kernel inequality
  `0 < tanh²(βω/2) / ω² ≤ (β / (2ω)) tanh(βω/2) ≤ β² / 4` (with continuous value `β / 2` at
  `ω = 0`), used to derive Eq. (5) from Eqs. (4), (10), (11).
- `gibbsProb`, `gibbs_tanh_identity`, `gibbsQFI_eq_spectralQFI`, `gibbsVar_eq_spectralUB2`:
  for any finite-dimensional Gibbs ensemble `p_n = e^{-β E_n} / Z` and Hermitian observable
  matrix elements `O_{mn}`, establishes the exact discrete spectral (fluctuation-dissipation)
  representation (Eqs. 4, 7, 10, 11) linking the Lehmann QFI formula (Eq. 7) to the positive
  fluctuation spectrum `S_{mn} = ((p_m + p_n)/2) |ΔO_{mn}|²`.
- `spectral_qfi_chain_eq5`, `spectral_cauchy_schwarz_eq12`, `ub1_geometric_mean`:
  **Eqs. (5) and (12)** — for any finite nonnegative fluctuation spectrum `S(ω) ≥ 0` and `β > 0`,
  proves the full chain `LB ≤ F_θ ≤ UB₁ ≤ UB₂`, the Cauchy–Schwarz inequality `F_θ · UB₂ ≥ UB₁²`,
  and the geometric-mean identity `UB₁² = UB₂ · LB` (Fig. 1).
- `tur_variance_eq3`, `tur_response_eq13`, `indirect_precision_eq14`: **Eqs. (1), (3), (13), (14)**
  — derives both the conventional variance thermodynamic uncertainty relation `Δθ · ΔO ≥ 1/β`
  and the tighter response-based thermodynamic uncertainty relation `Δθ · ΔO_resp ≥ 1/β`
  (`ΔO_resp = (∂_θ ⟨O⟩) Δθ`), together with the indirect-measurement advantage `ΔO_resp ≤ ΔO`
  at Cramér–Rao saturation `Δθ² = F_θ⁻¹`.
- `zero_freq_collapse`: exact degeneracy `LB = F_θ = UB₁ = UB₂` when the fluctuation spectrum is
  supported at `ω = 0` (Sec. "Numerical verification").
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.ThermoQFI25

open scoped BigOperators
open Set

/-! ## Section 1: Hyperbolic tangent kernel inequality -/

/-- For all `u ≥ 0`, `Real.sinh u ≤ u * Real.cosh u`. -/
theorem sinh_le_mul_cosh {u : ℝ} (hu : 0 ≤ u) : Real.sinh u ≤ u * Real.cosh u := by
  let g : ℝ → ℝ := fun t => t * Real.cosh t - Real.sinh t
  have hg_deriv : ∀ t : ℝ, HasDerivAt g (t * Real.sinh t) t := fun t => by
    have h1 : HasDerivAt (fun x => x * Real.cosh x) (1 * Real.cosh t + t * Real.sinh t) t :=
      (hasDerivAt_id t).mul (Real.hasDerivAt_cosh t)
    have h2 : HasDerivAt Real.sinh (Real.cosh t) t := Real.hasDerivAt_sinh t
    exact (h1.sub h2).congr_deriv (by ring)
  have hmono : MonotoneOn g (Ici 0) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact fun t _ => (hg_deriv t).continuousAt.continuousWithinAt
    · exact fun t _ => (hg_deriv t).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [interior_Ici] at ht
      rw [(hg_deriv t).deriv]
      have hsinh_nn : 0 ≤ Real.sinh t := by
        rw [← Real.sinh_zero]
        exact Real.sinh_strictMono.monotone (le_of_lt ht)
      exact mul_nonneg (le_of_lt ht) hsinh_nn
  have h0 : g 0 ≤ g u := hmono (mem_Ici.mpr (le_refl 0)) (mem_Ici.mpr hu) hu
  simp only [g, zero_mul, Real.sinh_zero, sub_self] at h0
  linarith

/-- For all `u ≥ 0`, `Real.tanh u ≤ u`. -/
theorem tanh_le_self_of_nonneg {u : ℝ} (hu : 0 ≤ u) : Real.tanh u ≤ u := by
  rw [Real.tanh_eq_sinh_div_cosh]
  exact (div_le_iff₀ (Real.cosh_pos u)).mpr (sinh_le_mul_cosh hu)

/-- For all `u > 0`, `0 < Real.tanh u`. -/
theorem tanh_pos_of_pos {u : ℝ} (hu : 0 < u) : 0 < Real.tanh u := by
  rw [Real.tanh_eq_sinh_div_cosh]
  have hsinh : 0 < Real.sinh u := by
    rw [← Real.sinh_zero]
    exact Real.sinh_strictMono hu
  exact div_pos hsinh (Real.cosh_pos u)

/-- Continuous thermal QFI kernel `k(β, ω) = tanh(βω/2) / ω` for `ω ≠ 0`, extended continuously
to `β / 2` at `ω = 0`. -/
def qfiKernel (β ω : ℝ) : ℝ :=
  if ω = 0 then β / 2 else Real.tanh (β * ω / 2) / ω

/-- For `β > 0` and all `ω : ℝ`, `0 < qfiKernel β ω`. -/
theorem qfiKernel_pos {β : ℝ} (hβ : 0 < β) (ω : ℝ) : 0 < qfiKernel β ω := by
  unfold qfiKernel
  split_ifs with hω
  · positivity
  · rcases lt_or_gt_of_ne hω with hneg | hpos
    · have hpos' : 0 < -ω := neg_pos.mpr hneg
      have harg : 0 < β * (-ω) / 2 := by positivity
      have heq : Real.tanh (β * ω / 2) / ω = Real.tanh (β * (-ω) / 2) / (-ω) := by
        have h1 : β * ω / 2 = -(β * (-ω) / 2) := by ring
        rw [h1, Real.tanh_neg, neg_div, div_neg]
      rw [heq]
      exact div_pos (tanh_pos_of_pos harg) hpos'
    · exact div_pos (tanh_pos_of_pos (by positivity)) hpos

/-- For `β > 0` and all `ω : ℝ`, `qfiKernel β ω ≤ β / 2`. -/
theorem qfiKernel_le_half_beta {β : ℝ} (hβ : 0 < β) (ω : ℝ) : qfiKernel β ω ≤ β / 2 := by
  unfold qfiKernel
  split_ifs with hω
  · exact le_refl _
  · rcases lt_or_gt_of_ne hω with hneg | hpos
    · have hpos' : 0 < -ω := neg_pos.mpr hneg
      have harg : 0 ≤ β * (-ω) / 2 := by positivity
      have heq : Real.tanh (β * ω / 2) / ω = Real.tanh (β * (-ω) / 2) / (-ω) := by
        have h1 : β * ω / 2 = -(β * (-ω) / 2) := by ring
        rw [h1, Real.tanh_neg, neg_div, div_neg]
      rw [heq, div_le_iff₀ hpos']
      have ht := tanh_le_self_of_nonneg harg
      linarith
    · rw [div_le_iff₀ hpos]
      have ht := tanh_le_self_of_nonneg (show 0 ≤ β * ω / 2 by positivity)
      linarith

/-- **Pointwise kernel chain (Sec. "Upper and lower bounds on F_θ")**:
`0 < k(β, ω)² ≤ (β/2) k(β, ω) ≤ β²/4`, i.e.,
`tanh²(βω/2) / ω² ≤ (β / (2ω)) tanh(βω/2) ≤ β² / 4`. -/
theorem qfiKernel_chain {β : ℝ} (hβ : 0 < β) (ω : ℝ) :
    0 < qfiKernel β ω ^ 2 ∧
    qfiKernel β ω ^ 2 ≤ (β / 2) * qfiKernel β ω ∧
    (β / 2) * qfiKernel β ω ≤ β ^ 2 / 4 := by
  have hpos := qfiKernel_pos hβ ω
  have hle := qfiKernel_le_half_beta hβ ω
  refine ⟨sq_pos_of_pos hpos, ?_, ?_⟩
  · rw [sq]
    exact mul_le_mul_of_nonneg_right hle hpos.le
  · have hmul := mul_le_mul_of_nonneg_left hle (by positivity : (0 : ℝ) ≤ β / 2)
    linarith

/-! ## Section 2: Spectral representation, QFI chain (Eq. 5), and Cauchy–Schwarz (Eq. 12) -/

/-- Spectral quantum Fisher information `F_θ = ∑_i k(β, ω_i)² w_i` for a finite nonnegative
fluctuation spectrum `w : ι → ℝ` at frequencies `ω : ι → ℝ` (discrete form of Eq. 4). -/
def spectralQFI {ι : Type*} [Fintype ι] (β : ℝ) (ω w : ι → ℝ) : ℝ :=
  ∑ i, qfiKernel β (ω i) ^ 2 * w i

/-- Tighter susceptibility upper bound `UB₁ = ∑_i (β/2) k(β, ω_i) w_i` (discrete form of Eq. 10). -/
def spectralUB1 {ι : Type*} [Fintype ι] (β : ℝ) (ω w : ι → ℝ) : ℝ :=
  ∑ i, (β / 2) * qfiKernel β (ω i) * w i

/-- Conventional variance upper bound `UB₂ = ∑_i (β²/4) w_i` (discrete form of Eq. 11). -/
def spectralUB2 {ι : Type*} [Fintype ι] (β : ℝ) (w : ι → ℝ) : ℝ :=
  ∑ i, (β ^ 2 / 4) * w i

/-- Holevo lower bound `LB = UB₁² / UB₂` (Eq. 5). -/
def spectralLB {ι : Type*} [Fintype ι] (β : ℝ) (ω w : ι → ℝ) : ℝ :=
  spectralUB1 β ω w ^ 2 / spectralUB2 β w

/-- **Eq. (12)** (Cauchy–Schwarz inequality): `F_θ · UB₂ ≥ UB₁²`. -/
theorem spectral_cauchy_schwarz_eq12 {ι : Type*} [Fintype ι] {β : ℝ} (_hβ : 0 < β)
    (ω w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    spectralUB1 β ω w ^ 2 ≤ spectralQFI β ω w * spectralUB2 β w := by
  let f : ι → ℝ := fun i => qfiKernel β (ω i) * Real.sqrt (w i)
  let g : ι → ℝ := fun i => (β / 2) * Real.sqrt (w i)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset ι) f g
  have hL : ∑ i, f i * g i = spectralUB1 β ω w := by
    unfold spectralUB1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f, g]
    have hsq : Real.sqrt (w i) * Real.sqrt (w i) = w i := Real.mul_self_sqrt (hw i)
    calc qfiKernel β (ω i) * Real.sqrt (w i) * ((β / 2) * Real.sqrt (w i))
        = (β / 2) * qfiKernel β (ω i) * (Real.sqrt (w i) * Real.sqrt (w i)) := by ring
      _ = (β / 2) * qfiKernel β (ω i) * w i := by rw [hsq]
  have hR1 : ∑ i, f i ^ 2 = spectralQFI β ω w := by
    unfold spectralQFI
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [f]
    rw [mul_pow, Real.sq_sqrt (hw i)]
  have hR2 : ∑ i, g i ^ 2 = spectralUB2 β w := by
    unfold spectralUB2
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp only [g]
    rw [mul_pow, Real.sq_sqrt (hw i)]
    ring
  rw [hL, hR1, hR2] at hcs
  exact hcs

/-- **Eq. (5)** (universal chain of inequalities): `LB ≤ F_θ ≤ UB₁ ≤ UB₂` whenever `β > 0`,
`w_i ≥ 0`, and `UB₂ > 0` (also `F_θ ≤ UB₁ ≤ UB₂` unconditionally for `w_i ≥ 0`). -/
theorem spectral_qfi_chain_eq5 {ι : Type*} [Fintype ι] {β : ℝ} (hβ : 0 < β)
    (ω w : ι → ℝ) (hw : ∀ i, 0 ≤ w i) :
    spectralQFI β ω w ≤ spectralUB1 β ω w ∧
    spectralUB1 β ω w ≤ spectralUB2 β w ∧
    (0 < spectralUB2 β w → spectralLB β ω w ≤ spectralQFI β ω w) := by
  refine ⟨?_, ?_, ?_⟩
  · unfold spectralQFI spectralUB1
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (qfiKernel_chain hβ (ω i)).2.1 (hw i)
  · unfold spectralUB1 spectralUB2
    exact Finset.sum_le_sum fun i _ =>
      mul_le_mul_of_nonneg_right (qfiKernel_chain hβ (ω i)).2.2 (hw i)
  · intro hpos
    unfold spectralLB
    exact (div_le_iff₀ hpos).mpr (spectral_cauchy_schwarz_eq12 hβ ω w hw)

/-- **Fig. 1 geometric-mean relation**: `UB₁² = UB₂ · LB` whenever `UB₂ ≠ 0`. -/
theorem ub1_geometric_mean {ι : Type*} [Fintype ι] (β : ℝ) (ω w : ι → ℝ)
    (hpos : spectralUB2 β w ≠ 0) :
    spectralUB1 β ω w ^ 2 = spectralUB2 β w * spectralLB β ω w := by
  unfold spectralLB
  field_simp [hpos]

/-- **Zero-frequency collapse (Sec. "Numerical verification")**: if every mode with `w_i ≠ 0`
has `ω_i = 0`, then `F_θ = UB₁ = UB₂` (and `LB = UB₂` when `UB₂ ≠ 0`). -/
theorem zero_freq_collapse {ι : Type*} [Fintype ι] (β : ℝ) (ω w : ι → ℝ)
    (hzero : ∀ i, w i ≠ 0 → ω i = 0) :
    spectralQFI β ω w = spectralUB2 β w ∧
    spectralUB1 β ω w = spectralUB2 β w ∧
    (spectralUB2 β w ≠ 0 → spectralLB β ω w = spectralUB2 β w) := by
  have hQ : spectralQFI β ω w = spectralUB2 β w := by
    unfold spectralQFI spectralUB2
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hw0 : w i = 0
    · simp [hw0]
    · simp only [qfiKernel, hzero i hw0, ↓reduceIte]; ring
  have h1 : spectralUB1 β ω w = spectralUB2 β w := by
    unfold spectralUB1 spectralUB2
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hw0 : w i = 0
    · simp [hw0]
    · simp only [qfiKernel, hzero i hw0, ↓reduceIte]; ring
  refine ⟨hQ, h1, fun hne => ?_⟩
  unfold spectralLB
  rw [h1]
  field_simp [hne]

/-! ## Section 3: Exact discrete Gibbs-ensemble Lehmann identity (Eqs. 2, 4, 7, 10, 11) -/

/-- Partition function `Z(β) = ∑_n e^{-β E_n}` of a finite-dimensional Hamiltonian with
eigen-energies `E : d → ℝ`. -/
def partitionFn {d : Type*} [Fintype d] (β : ℝ) (E : d → ℝ) : ℝ :=
  ∑ n, Real.exp (-(β * E n))

theorem partitionFn_pos {d : Type*} [Fintype d] [Nonempty d] (β : ℝ) (E : d → ℝ) :
    0 < partitionFn β E :=
  Finset.sum_pos (fun _ _ => Real.exp_pos _) Finset.univ_nonempty

/-- Gibbs Boltzmann population `p_n = e^{-β E_n} / Z(β)` (Eq. 2). -/
def gibbsProb {d : Type*} [Fintype d] (β : ℝ) (E : d → ℝ) (n : d) : ℝ :=
  Real.exp (-(β * E n)) / partitionFn β E

theorem gibbsProb_pos {d : Type*} [Fintype d] [Nonempty d] (β : ℝ) (E : d → ℝ) (n : d) :
    0 < gibbsProb β E n :=
  div_pos (Real.exp_pos _) (partitionFn_pos β E)

theorem gibbsProb_sum_one {d : Type*} [Fintype d] [Nonempty d] (β : ℝ) (E : d → ℝ) :
    ∑ n, gibbsProb β E n = 1 := by
  unfold gibbsProb
  rw [← Finset.sum_div]
  exact div_self (partitionFn_pos β E).ne'

/-- Fluctuation-dissipation identity for Gibbs populations:
`(p_m − p_n) / (p_m + p_n) = −tanh(β (E_m − E_n) / 2)`. -/
theorem gibbs_tanh_identity {d : Type*} [Fintype d] [Nonempty d] (β : ℝ) (E : d → ℝ) (m n : d) :
    (gibbsProb β E m - gibbsProb β E n) / (gibbsProb β E m + gibbsProb β E n) =
      -Real.tanh (β * (E m - E n) / 2) := by
  have hZ : partitionFn β E ≠ 0 := (partitionFn_pos β E).ne'
  set u : ℝ := β * (E m - E n) / 2
  set s : ℝ := β * (E m + E n) / 2
  have hEm : -(β * E m) = -s - u := by dsimp only [u, s]; ring
  have hEn : -(β * E n) = -s + u := by dsimp only [u, s]; ring
  have hexp_s : Real.exp (-s) ≠ 0 := (Real.exp_pos _).ne'
  have hcosh : Real.cosh u ≠ 0 := (Real.cosh_pos u).ne'
  have hsum_pos : 0 < Real.exp (-s - u) + Real.exp (-s + u) :=
    add_pos (Real.exp_pos _) (Real.exp_pos _)
  unfold gibbsProb
  rw [hEm, hEn, ← sub_div, ← add_div, div_div_div_cancel_right₀ hZ]
  rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
  rw [Real.exp_sub, Real.exp_add]
  have h1 : Real.exp (-s) / Real.exp u - Real.exp (-s) * Real.exp u =
      Real.exp (-s) * (Real.exp (-u) - Real.exp u) := by
    rw [Real.exp_neg u]; field_simp
  have h2 : Real.exp (-s) / Real.exp u + Real.exp (-s) * Real.exp u =
      Real.exp (-s) * (Real.exp (-u) + Real.exp u) := by
    rw [Real.exp_neg u]; field_simp
  rw [h1, h2, mul_div_mul_left _ _ hexp_s]
  have hden : Real.exp (-u) + Real.exp u ≠ 0 := (add_pos (Real.exp_pos _) (Real.exp_pos _)).ne'
  field_simp [hden]
  ring

/-- Thermal expectation value `⟨O⟩ = ∑_n p_n O_{nn}` of an observable with diagonal elements
`(O n n).re`. -/
def gibbsExp {d : Type*} [Fintype d] (β : ℝ) (E : d → ℝ) (O : d → d → ℂ) : ℝ :=
  ∑ n, gibbsProb β E n * (O n n).re

/-- Centered matrix elements `ΔO_{mn} = O_{mn} − ⟨O⟩ δ_{mn}`. -/
def centeredElem {d : Type*} [Fintype d] [DecidableEq d] (β : ℝ) (E : d → ℝ)
    (O : d → d → ℂ) (m n : d) : ℂ :=
  O m n - if m = n then (gibbsExp β E O : ℂ) else 0

/-- Discrete symmetrized fluctuation spectrum weight
`w_{mn} = 2 (p_m + p_n) |ΔO_{mn}|²` (so `4 * ((p_m + p_n)/2) |ΔO_{mn}|² = 2 (p_m + p_n) |ΔO_{mn}|²`). -/
def gibbsSpectrum {d : Type*} [Fintype d] [DecidableEq d] (β : ℝ) (E : d → ℝ)
    (O : d → d → ℂ) (p : d × d) : ℝ :=
  2 * (gibbsProb β E p.1 + gibbsProb β E p.2) * ‖centeredElem β E O p.1 p.2‖ ^ 2

theorem gibbsSpectrum_nonneg {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (β : ℝ) (E : d → ℝ) (O : d → d → ℂ) (p : d × d) :
    0 ≤ gibbsSpectrum β E O p := by
  unfold gibbsSpectrum
  have h1 : 0 < gibbsProb β E p.1 := gibbsProb_pos β E p.1
  have h2 : 0 < gibbsProb β E p.2 := gibbsProb_pos β E p.2
  positivity

/-- **Eq. (7)**: Lehmann quantum Fisher information of a Gibbs ensemble (for an observable `O`
commuting with degenerate energy blocks, i.e., `E_m = E_n ∧ m ≠ n → O_{mn} = 0`):
`F_θ = β² ∑_n p_n (O_{nn} − ⟨O⟩)² + 2 ∑_{E_m ≠ E_n} ((p_m − p_n)² / (p_m + p_n)) |O_{mn}|² / (E_m − E_n)²`. -/
def gibbsQFI {d : Type*} [Fintype d] [DecidableEq d] (β : ℝ) (E : d → ℝ) (O : d → d → ℂ) : ℝ :=
  β ^ 2 * (∑ n, gibbsProb β E n * ((O n n).re - gibbsExp β E O) ^ 2) +
    2 * ∑ p : d × d,
      if E p.1 ≠ E p.2 then
        (gibbsProb β E p.1 - gibbsProb β E p.2) ^ 2 /
          (gibbsProb β E p.1 + gibbsProb β E p.2) *
          (1 / (E p.1 - E p.2) ^ 2) * ‖O p.1 p.2‖ ^ 2
      else 0

/-- **Eq. (7) = Eq. (4)** (exact discrete spectral identity): for a Hermitian observable `O`
diagonal on degenerate energy eigenspaces (`(O n n).im = 0` and `E_m = E_n ∧ m ≠ n → O_{mn} = 0`),
the Lehmann QFI formula (7) equals `spectralQFI β (fun p => E p.1 - E p.2) (gibbsSpectrum β E O)`. -/
theorem gibbsQFI_eq_spectralQFI {d : Type*} [Fintype d] [DecidableEq d] [Nonempty d]
    (β : ℝ) (E : d → ℝ) (O : d → d → ℂ)
    (hdiag_real : ∀ n, (O n n).im = 0)
    (hdeg : ∀ m n, E m = E n → m ≠ n → O m n = 0) :
    gibbsQFI β E O =
      spectralQFI β (fun p : d × d => E p.1 - E p.2) (gibbsSpectrum β E O) := by
  unfold gibbsQFI spectralQFI gibbsSpectrum
  rw [Fintype.sum_prod_type]
  have hdiag_term : ∀ m : d,
      qfiKernel β (E m - E m) ^ 2 *
        (2 * (gibbsProb β E m + gibbsProb β E m) * ‖centeredElem β E O m m‖ ^ 2) =
      β ^ 2 * (gibbsProb β E m * ((O m m).re - gibbsExp β E O) ^ 2) := by
    intro m
    have hnorm : ‖centeredElem β E O m m‖ ^ 2 = ((O m m).re - gibbsExp β E O) ^ 2 := by
      have hc : centeredElem β E O m m = (((O m m).re - gibbsExp β E O : ℝ) : ℂ) := by
        apply Complex.ext
        · simp [centeredElem]
        · simp [centeredElem, hdiag_real m]
      rw [hc, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    simp only [sub_self, qfiKernel, ↓reduceIte, hnorm]
    ring
  have hoff_term : ∀ m n : d, m ≠ n →
      qfiKernel β (E m - E n) ^ 2 *
        (2 * (gibbsProb β E m + gibbsProb β E n) * ‖centeredElem β E O m n‖ ^ 2) =
      2 * (if E m ≠ E n then
        (gibbsProb β E m - gibbsProb β E n) ^ 2 /
          (gibbsProb β E m + gibbsProb β E n) *
          (1 / (E m - E n) ^ 2) * ‖O m n‖ ^ 2
      else 0) := by
    intro m n hmn
    have hc : centeredElem β E O m n = O m n := by simp [centeredElem, hmn]
    rw [hc]
    by_cases hE : E m = E n
    · simp [hE, hdeg m n hE hmn]
    · have hsub : E m - E n ≠ 0 := sub_ne_zero.mpr hE
      have hsum_pos : 0 < gibbsProb β E m + gibbsProb β E n :=
        add_pos (gibbsProb_pos β E m) (gibbsProb_pos β E n)
      have ht := gibbs_tanh_identity β E m n
      simp only [qfiKernel, hsub, ↓reduceIte]
      have hif : (if E m ≠ E n then
          (gibbsProb β E m - gibbsProb β E n) ^ 2 /
            (gibbsProb β E m + gibbsProb β E n) *
            (1 / (E m - E n) ^ 2) * ‖O m n‖ ^ 2
        else 0) =
          (gibbsProb β E m - gibbsProb β E n) ^ 2 /
            (gibbsProb β E m + gibbsProb β E n) *
            (1 / (E m - E n) ^ 2) * ‖O m n‖ ^ 2 := by
        split_ifs with hne
        · rfl
        · exact absurd hE hne
      rw [hif]
      have htsq : Real.tanh (β * (E m - E n) / 2) ^ 2 =
          ((gibbsProb β E m - gibbsProb β E n) / (gibbsProb β E m + gibbsProb β E n)) ^ 2 := by
        rw [ht, neg_sq]
      rw [div_pow, htsq, div_pow]
      field_simp [hsum_pos.ne', hsub]
  rw [Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ m)]
  simp only [ne_eq, not_true_eq_false, ↓reduceIte, zero_add]
  rw [hdiag_term m]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun n hn => ?_
  exact (hoff_term m n (Ne.symm (Finset.ne_of_mem_erase hn))).symm

/-- **Eq. (11)** (exact discrete variance identity): for any Hermitian observable `O`
(`‖O n m‖ = ‖O m n‖`), `β² ⟨(ΔO)²⟩ = β² ∑_{m, n} p_m |ΔO_{mn}|²` equals
`spectralUB2 β (gibbsSpectrum β E O)`. -/
theorem gibbsVar_eq_spectralUB2 {d : Type*} [Fintype d] [DecidableEq d]
    (β : ℝ) (E : d → ℝ) (O : d → d → ℂ)
    (hHerm : ∀ m n, ‖O n m‖ = ‖O m n‖) :
    β ^ 2 * (∑ m : d, ∑ n : d, gibbsProb β E m * ‖centeredElem β E O m n‖ ^ 2) =
      spectralUB2 β (gibbsSpectrum β E O) := by
  have hcsym : ∀ m n : d, ‖centeredElem β E O n m‖ = ‖centeredElem β E O m n‖ := by
    intro m n
    by_cases hmn : m = n
    · subst hmn; rfl
    · have hnm : n ≠ m := Ne.symm hmn
      simp [centeredElem, hmn, hnm, hHerm m n]
  unfold spectralUB2 gibbsSpectrum
  rw [Fintype.sum_prod_type]
  have hsplit :
      ∑ m : d, ∑ n : d,
        β ^ 2 / 4 * (2 * (gibbsProb β E m + gibbsProb β E n) * ‖centeredElem β E O m n‖ ^ 2) =
      (β ^ 2 / 2) * (∑ m : d, ∑ n : d, gibbsProb β E m * ‖centeredElem β E O m n‖ ^ 2) +
      (β ^ 2 / 2) * (∑ m : d, ∑ n : d, gibbsProb β E n * ‖centeredElem β E O m n‖ ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun n _ => by ring
  have hswap :
      ∑ m : d, ∑ n : d, gibbsProb β E n * ‖centeredElem β E O m n‖ ^ 2 =
      ∑ m : d, ∑ n : d, gibbsProb β E m * ‖centeredElem β E O m n‖ ^ 2 := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun n _ => ?_
    rw [hcsym n m]
  rw [hsplit, hswap]
  ring

/-! ## Section 4: Thermodynamic uncertainty relations (Eqs. 1, 3, 13, 14) -/

/-- **Eq. (3)**: conventional thermodynamic uncertainty relation `Δθ · ΔO ≥ 1 / β`, derived from
the quantum Cramér–Rao bound `Δθ² ≥ F_θ⁻¹` (Eq. 1) and the variance upper bound
`F_θ ≤ β² (ΔO)²`. -/
theorem tur_variance_eq3 {β F dθ dO : ℝ} (hβ : 0 < β) (hF : 0 < F) (hdθ : 0 ≤ dθ) (hdO : 0 ≤ dO)
    (hcr : F⁻¹ ≤ dθ ^ 2) (hub2 : F ≤ β ^ 2 * dO ^ 2) :
    1 / β ≤ dθ * dO := by
  have h1 : 1 ≤ F * dθ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hcr hF.le
    rwa [mul_inv_cancel₀ hF.ne'] at hm
  have h2 : 1 ≤ (β * (dθ * dO)) ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hub2 (sq_nonneg dθ)
    have hsq : β ^ 2 * dO ^ 2 * dθ ^ 2 = (β * (dθ * dO)) ^ 2 := by ring
    linarith
  have h3 : 1 ≤ β * (dθ * dO) := by
    have hnn : 0 ≤ β * (dθ * dO) := by positivity
    nlinarith
  exact (div_le_iff₀ hβ).mpr (by linarith)

/-- **Eq. (13)**: tighter response-based thermodynamic uncertainty relation `Δθ · ΔO_resp ≥ 1 / β`
with `ΔO_resp = susc · Δθ` (where `susc = ∂_θ ⟨O⟩ ≥ 0`), derived from the quantum Cramér–Rao
bound `Δθ² ≥ F_θ⁻¹` (Eq. 1) and the susceptibility upper bound `F_θ ≤ β · susc` (Eq. 5). -/
theorem tur_response_eq13 {β F dθ susc : ℝ} (hβ : 0 < β) (hF : 0 < F) (_hdθ : 0 ≤ dθ)
    (hcr : F⁻¹ ≤ dθ ^ 2) (hub1 : F ≤ β * susc) :
    1 / β ≤ dθ * (susc * dθ) := by
  have h1 : 1 ≤ F * dθ ^ 2 := by
    have hm := mul_le_mul_of_nonneg_left hcr hF.le
    rwa [mul_inv_cancel₀ hF.ne'] at hm
  have h2 : 1 ≤ β * (dθ * (susc * dθ)) := by
    have hmul := mul_le_mul_of_nonneg_right hub1 (sq_nonneg dθ)
    have hsq : β * susc * dθ ^ 2 = β * (dθ * (susc * dθ)) := by ring
    linarith
  exact (div_le_iff₀ hβ).mpr (by linarith)

/-- **Eq. (14)**: indirect-measurement precision advantage `ΔO_resp ≤ ΔO` whenever the Holevo
lower bound `susc² / ΔO² ≤ F_θ` holds and the Cramér–Rao bound is saturated (`dθ² = F_θ⁻¹`),
together with the general inequality `ΔO_resp² ≤ (F_θ dθ²) · ΔO²`. -/
theorem indirect_precision_eq14 {F dθ dO susc : ℝ} (hF : 0 < F) (hdθ : 0 ≤ dθ) (hdO : 0 < dO)
    (hsusc : 0 ≤ susc) (hlb : susc ^ 2 / dO ^ 2 ≤ F) :
    (susc * dθ) ^ 2 ≤ (F * dθ ^ 2) * dO ^ 2 ∧
    (dθ ^ 2 = F⁻¹ → susc * dθ ≤ dO) := by
  have hsq : susc ^ 2 ≤ F * dO ^ 2 := (div_le_iff₀ (sq_pos_of_pos hdO)).mp hlb
  have hgen : (susc * dθ) ^ 2 ≤ (F * dθ ^ 2) * dO ^ 2 := by
    have hm := mul_le_mul_of_nonneg_right hsq (sq_nonneg dθ)
    linarith
  refine ⟨hgen, fun hsat => ?_⟩
  have h1 : (susc * dθ) ^ 2 ≤ dO ^ 2 := by
    rw [hsat, mul_inv_cancel₀ hF.ne', one_mul] at hgen
    exact hgen
  have hnn : 0 ≤ susc * dθ := mul_nonneg hsusc hdθ
  nlinarith

end QatlibQuantumInformation.Papers.ThermoQFI25
