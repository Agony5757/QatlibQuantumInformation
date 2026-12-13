module

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Data.Matrix.Basic
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Entanglement Condition via `su(2)` and `su(1,1)` Algebra Using the Schrödinger–Robertson Relation

Formalization of Hyunchul Nha,
*Entanglement condition via `su(2)` and `su(1,1)` algebra using Schrödinger-Robertson uncertainty
relation*, Phys. Rev. A **76**, 014305 (2007), arXiv:0704.1939v2.

## Main results

- `eq9_hur_separability`, `eq12_srr_separability`, `eq12_strictly_stronger_than_eq9`:
  **Eqs. (6)–(12)** — from the partial-transposition (PT) moment identities connecting `su(1,1)`
  and `su(2)` generators (`⟨(ΔK_x)²⟩_PT = 1/4 + ⟨(ΔJ_x)²⟩`, `⟨(ΔK_y)²⟩_PT = 1/4 + ⟨(ΔJ_y)²⟩`,
  `⟨ΔK_x ΔK_y⟩_{S,PT} = ⟨ΔJ_x ΔJ_y⟩_S`, `⟨K_z⟩_PT = (1 + ⟨N_+⟩)/2`), derives both the
  Heisenberg–Robertson separability condition (9) and the stricter Schrödinger–Robertson
  condition (12).
- `covMat`, `eq14_covMat_equiv`, `rotMat`, `rotatedCovMat`, `eq14_phase_shift_invariant`:
  **Eqs. (13)–(15)** — equivalence between (12) and the covariance-matrix form
  `Det C + (1/4) Tr C ≥ (1/16)(⟨N_+⟩² + 2⟨N_+⟩)` (14), and invariance of both `Det C` and `Tr C`
  under local phase-shift rotations `R(φ)` (15).
- `eq18_rotated_offdiag`, `eq19_diagonalizing_phase`, `eq19_eq12_equiv_rotated_eq9`:
  **Eqs. (18)–(19)** — transformation of the off-diagonal covariance under a local phase shift,
  existence of a phase shift `φ` eliminating `⟨ΔJ_x' ΔJ_y'⟩_S`, and operational equivalence of
  (12) with (9) optimized over local phase shifts.
- `eq16_Nminus_zero`, `eq16_Nminus_pi_div_two`, `eq17_anticomm_from_beam_splitter`:
  **Eqs. (16)–(17)** — linear-optical measurement of `J_x`, `J_y`, and `J_x J_y + J_y J_x` via
  the 50:50 beam-splitter output difference `N_{-,φ} = 2(cos φ J_x + sin φ J_y)` at
  `φ = 0, π/2, ±π/4`.
- `Jx2`, `Jy2`, `Jz2`, `psi2`, `psi2_comm_Jx_Jy`, `psi2_satisfies_eq9`, `psi2_violates_eq12_iff`:
  explicit verification on the two-photon Fock subspace `{|2,0⟩, |1,1⟩, |0,2⟩}` for
  `|Ψ(θ)⟩ = cos θ |2,0⟩ + i sin θ |0,2⟩` (Sec. III): (9) is saturated (`9/16 = 9/16`) for all
  `θ`, while (12) is violated if and only if `sin(2θ) ≠ 0` (noting that the paper's phrase
  "regardless of the parameter `θ`" implicitly excludes the separable Fock-state boundary points
  `sin(2θ) = 0`).
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.SRsu2Ent07

open scoped BigOperators Matrix

/-! ## Section 1: PT moment identities and separability conditions (Eqs. 6–12) -/

/-- Second-order moments of the two-mode `su(2)` generators `(J_x, J_y)` and total excitation
number `N_+ = a†a + b†b`. -/
structure SU2Moments where
  varJx : ℝ
  varJy : ℝ
  covJxJy : ℝ
  expNplus : ℝ

/-- Second-order moments of the two-mode `su(1,1)` generators `(K_x, K_y, K_z)` evaluated on the
partially transposed state `ρ^{PT}`. -/
structure SU11PTMoments where
  varKxPT : ℝ
  varKyPT : ℝ
  covKxKyPT : ℝ
  expKzPT : ℝ

/-- **Eqs. (8) & (11)**: partial-transposition identities relating the `su(1,1)` moments of `ρ^{PT}`
to the `su(2)` moments of `ρ`. -/
def SatisfiesPTIdentities (m : SU2Moments) (p : SU11PTMoments) : Prop :=
  p.varKxPT = 1 / 4 + m.varJx ∧
  p.varKyPT = 1 / 4 + m.varJy ∧
  p.covKxKyPT = m.covJxJy ∧
  p.expKzPT = (1 + m.expNplus) / 2

/-- **Eq. (7)**: Heisenberg uncertainty relation for `[K_x, K_y] = -i K_z` under partial
transposition. -/
def SatisfiesSU11HUR (p : SU11PTMoments) : Prop :=
  p.varKxPT * p.varKyPT ≥ (1 / 4) * p.expKzPT ^ 2

/-- **Eq. (10)** under PT: Schrödinger–Robertson uncertainty relation for `[K_x, K_y] = -i K_z`
on `ρ^{PT}`. -/
def SatisfiesSU11SRR (p : SU11PTMoments) : Prop :=
  p.varKxPT * p.varKyPT ≥ (1 / 4) * p.expKzPT ^ 2 + p.covKxKyPT ^ 2

/-- **Eq. (9)**: separability condition derived from the `su(1,1)` Heisenberg uncertainty
relation and partial transposition. -/
def SatisfiesEq9 (m : SU2Moments) : Prop :=
  (1 / 4 + m.varJx) * (1 / 4 + m.varJy) ≥ (1 / 16) * (1 + m.expNplus) ^ 2

/-- **Eq. (12)**: stricter separability condition derived from the `su(1,1)` Schrödinger–Robertson
uncertainty relation and partial transposition. -/
def SatisfiesEq12 (m : SU2Moments) : Prop :=
  (1 / 4 + m.varJx) * (1 / 4 + m.varJy) ≥ (1 / 16) * (1 + m.expNplus) ^ 2 + m.covJxJy ^ 2

/-- Derivation of Eq. (9) from Eq. (7) and the PT moment identities (8). -/
theorem eq9_hur_separability (m : SU2Moments) (p : SU11PTMoments)
    (hpt : SatisfiesPTIdentities m p) (hhur : SatisfiesSU11HUR p) :
    SatisfiesEq9 m := by
  rcases hpt with ⟨hx, hy, _, hz⟩
  unfold SatisfiesSU11HUR at hhur
  unfold SatisfiesEq9
  rw [hx, hy, hz] at hhur
  linarith

/-- Derivation of Eq. (12) from the Schrödinger–Robertson relation (10) and PT identities
(8), (11). -/
theorem eq12_srr_separability (m : SU2Moments) (p : SU11PTMoments)
    (hpt : SatisfiesPTIdentities m p) (hsrr : SatisfiesSU11SRR p) :
    SatisfiesEq12 m := by
  rcases hpt with ⟨hx, hy, hc, hz⟩
  unfold SatisfiesSU11SRR at hsrr
  unfold SatisfiesEq12
  rw [hx, hy, hc, hz] at hsrr
  linarith

/-- Eq. (12) always implies Eq. (9), and whenever `⟨ΔJ_x ΔJ_y⟩_S ≠ 0` the right-hand side of
Eq. (12) is strictly larger than that of Eq. (9). -/
theorem eq12_strictly_stronger_than_eq9 (m : SU2Moments) :
    (SatisfiesEq12 m → SatisfiesEq9 m) ∧
    (m.covJxJy ≠ 0 →
      (1 / 16) * (1 + m.expNplus) ^ 2 < (1 / 16) * (1 + m.expNplus) ^ 2 + m.covJxJy ^ 2) := by
  constructor
  · intro h12
    unfold SatisfiesEq12 at h12
    unfold SatisfiesEq9
    nlinarith [sq_nonneg m.covJxJy]
  · intro hc
    have hpos : 0 < m.covJxJy ^ 2 := sq_pos_of_ne_zero hc
    linarith

/-! ## Section 2: Covariance-matrix form and local phase-shift invariance (Eqs. 13–15, 18–19) -/

/-- **Eq. (13)**: the `2 × 2` symmetric covariance matrix `C` of `(J_x, J_y)`. -/
def covMat (vx vy c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![vx, c], ![c, vy]]

theorem covMat_det (vx vy c : ℝ) : (covMat vx vy c).det = vx * vy - c ^ 2 := by
  rw [Matrix.det_fin_two]
  simp [covMat]
  ring

theorem covMat_trace (vx vy c : ℝ) : (covMat vx vy c).trace = vx + vy := by
  rw [Matrix.trace, Fin.sum_univ_two]
  simp [covMat]

/-- **Eq. (14)**: exact algebraic equivalence between the separability condition (12) and the
covariance-matrix inequality `Det C + (1/4) Tr C ≥ (1/16)(⟨N_+⟩² + 2⟨N_+⟩)`. -/
theorem eq14_covMat_equiv (m : SU2Moments) :
    SatisfiesEq12 m ↔
      (covMat m.varJx m.varJy m.covJxJy).det + (1 / 4) * (covMat m.varJx m.varJy m.covJxJy).trace ≥
        (1 / 16) * (m.expNplus ^ 2 + 2 * m.expNplus) := by
  unfold SatisfiesEq12
  rw [covMat_det, covMat_trace]
  constructor <;> intro h <;> linarith

/-- **Eq. (15)**: the `2 × 2` rotation matrix induced on `(J_x, J_y)` by the local phase shift
`b' = b e^{-iφ}`. -/
def rotMat (φ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos φ, Real.sin φ], ![-Real.sin φ, Real.cos φ]]

theorem rotMat_det (φ : ℝ) : (rotMat φ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMat, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_neg, sub_neg_eq_add]
  have h := Real.cos_sq_add_sin_sq φ
  nlinarith

theorem rotMat_mul_transpose (φ : ℝ) : rotMat φ * (rotMat φ)ᵀ = 1 := by
  ext i j
  rw [Matrix.mul_apply, Fin.sum_univ_two]
  have h := Real.cos_sq_add_sin_sq φ
  fin_cases i <;> fin_cases j <;> simp [rotMat] <;> nlinarith

/-- Covariance matrix after local phase shift `φ`: `C'(φ) = R(φ) C R(φ)ᵀ`. -/
def rotatedCovMat (φ vx vy c : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMat φ * covMat vx vy c * (rotMat φ)ᵀ

/-- Determinant of the covariance matrix is invariant under local phase shifts (Sec. III). -/
theorem rotatedCovMat_det (φ vx vy c : ℝ) :
    (rotatedCovMat φ vx vy c).det = (covMat vx vy c).det := by
  unfold rotatedCovMat
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, rotMat_det, one_mul, mul_one]

/-- Trace of the covariance matrix is invariant under local phase shifts (Sec. III). -/
theorem rotatedCovMat_trace (φ vx vy c : ℝ) :
    (rotatedCovMat φ vx vy c).trace = (covMat vx vy c).trace := by
  unfold rotatedCovMat
  have h : (rotMat φ)ᵀ * rotMat φ = 1 := by
    ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    have hcs := Real.cos_sq_add_sin_sq φ
    fin_cases i <;> fin_cases j <;> simp [rotMat] <;> nlinarith
  rw [Matrix.trace_mul_cycle, h, one_mul]

/-- **Eq. (14) invariance**: the Schrödinger–Robertson separability condition is invariant under
every local phase shift `φ`. -/
theorem eq14_phase_shift_invariant (φ : ℝ) (m : SU2Moments) :
    (rotatedCovMat φ m.varJx m.varJy m.covJxJy).det +
        (1 / 4) * (rotatedCovMat φ m.varJx m.varJy m.covJxJy).trace ≥
      (1 / 16) * (m.expNplus ^ 2 + 2 * m.expNplus) ↔
    SatisfiesEq12 m := by
  rw [rotatedCovMat_det, rotatedCovMat_trace, ← eq14_covMat_equiv]

/-- **Eq. (18)**: off-diagonal covariance in the rotated frame:
`⟨ΔJ_x' ΔJ_y'⟩_S = (1/2) sin(2φ)(⟨(ΔJ_y)²⟩ − ⟨(ΔJ_x)²⟩) + cos(2φ) ⟨ΔJ_x ΔJ_y⟩_S`. -/
theorem eq18_rotated_offdiag (φ vx vy c : ℝ) :
    rotatedCovMat φ vx vy c 0 1 =
      (1 / 2) * Real.sin (2 * φ) * (vy - vx) + Real.cos (2 * φ) * c := by
  unfold rotatedCovMat
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, rotMat, covMat,
    Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
  rw [Real.sin_two_mul, Real.cos_two_mul]
  linear_combination -c * Real.cos_sq_add_sin_sq φ

/-- Rotated moments associated with a local phase shift `φ`. -/
def rotatedMoments (φ : ℝ) (m : SU2Moments) : SU2Moments where
  varJx := rotatedCovMat φ m.varJx m.varJy m.covJxJy 0 0
  varJy := rotatedCovMat φ m.varJx m.varJy m.covJxJy 1 1
  covJxJy := rotatedCovMat φ m.varJx m.varJy m.covJxJy 0 1
  expNplus := m.expNplus

theorem rotatedCovMat_eq_covMat_rotatedMoments (φ : ℝ) (m : SU2Moments) :
    rotatedCovMat φ m.varJx m.varJy m.covJxJy =
      covMat (rotatedMoments φ m).varJx (rotatedMoments φ m).varJy (rotatedMoments φ m).covJxJy := by
  ext i j
  fin_cases i <;> fin_cases j
  · rfl
  · rfl
  · change rotatedCovMat φ m.varJx m.varJy m.covJxJy 1 0 =
      rotatedCovMat φ m.varJx m.varJy m.covJxJy 0 1
    unfold rotatedCovMat
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, rotMat, covMat,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  · rfl

/-- **Eq. (19)**: for any second-order `su(2)` moments, there exists a local phase shift `φ`
such that the rotated off-diagonal covariance `⟨ΔJ_x' ΔJ_y'⟩_S` vanishes. -/
theorem eq19_diagonalizing_phase (vx vy c : ℝ) :
    ∃ φ : ℝ, rotatedCovMat φ vx vy c 0 1 = 0 := by
  by_cases hdiff : vx - vy = 0
  · refine ⟨Real.pi / 4, ?_⟩
    rw [eq18_rotated_offdiag]
    have hv : vy - vx = 0 := by linarith
    rw [hv, show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    ring
  · let t : ℝ := 2 * c / (vx - vy)
    let φ : ℝ := Real.arctan t / 2
    refine ⟨φ, ?_⟩
    have h2φ : 2 * φ = Real.arctan t := by dsimp only [φ]; ring
    rw [eq18_rotated_offdiag, h2φ]
    have hcos_pos : 0 < Real.cos (Real.arctan t) := Real.cos_arctan_pos t
    have htan : Real.sin (Real.arctan t) = t * Real.cos (Real.arctan t) := by
      have h1 : Real.sin (Real.arctan t) / Real.cos (Real.arctan t) = t := by
        rw [← Real.tan_eq_sin_div_cos, Real.tan_arctan]
      exact (div_eq_iff hcos_pos.ne').mp h1
    rw [htan]
    have hvy : vy - vx = -(vx - vy) := by ring
    rw [hvy]
    dsimp only [t]
    field_simp [hdiff]
    ring

/-- **Sec. IV operational equivalence**: Eq. (12) holds if and only if Eq. (9) holds for all
local phase shifts `φ` (and in particular at the diagonalizing phase shift of Eq. 19, where
Eq. 12 reduces identically to Eq. 9). -/
theorem eq19_eq12_equiv_rotated_eq9 (m : SU2Moments) :
    SatisfiesEq12 m ↔ ∀ φ : ℝ, SatisfiesEq9 (rotatedMoments φ m) := by
  constructor
  · intro h12 φ
    have h14 := (eq14_phase_shift_invariant φ m).mpr h12
    rw [rotatedCovMat_eq_covMat_rotatedMoments φ m] at h14
    have h12φ : SatisfiesEq12 (rotatedMoments φ m) :=
      (eq14_covMat_equiv (rotatedMoments φ m)).mpr h14
    exact (eq12_strictly_stronger_than_eq9 (rotatedMoments φ m)).1 h12φ
  · intro hall
    obtain ⟨φ, h0⟩ := eq19_diagonalizing_phase m.varJx m.varJy m.covJxJy
    have h9 := hall φ
    have h12φ : SatisfiesEq12 (rotatedMoments φ m) := by
      unfold SatisfiesEq12
      unfold SatisfiesEq9 at h9
      have hc : (rotatedMoments φ m).covJxJy = 0 := h0
      rw [hc]
      linarith
    have h14 := (eq14_covMat_equiv (rotatedMoments φ m)).mp h12φ
    rw [← rotatedCovMat_eq_covMat_rotatedMoments φ m] at h14
    exact (eq14_phase_shift_invariant φ m).mp h14

/-! ## Section 3: Linear-optical beam-splitter measurement identity (Eqs. 16–17) -/

/-- **Eq. (16)**: photon-number difference at the 50:50 beam-splitter output after phase shift `φ`:
`N_{-,φ} = c†c − d†d = a†b e^{-iφ} + a b† e^{iφ} = 2(cos φ J_x + sin φ J_y)`. -/
def Nminus {d : Type*} [Fintype d] [DecidableEq d] (φ : ℝ)
    (Jx Jy : Matrix d d ℂ) : Matrix d d ℂ :=
  ((2 * Real.cos φ : ℝ) : ℂ) • Jx + ((2 * Real.sin φ : ℝ) : ℂ) • Jy

/-- At `φ = 0`, `N_{-,0} = 2 J_x`. -/
theorem eq16_Nminus_zero {d : Type*} [Fintype d] [DecidableEq d]
    (Jx Jy : Matrix d d ℂ) :
    Nminus 0 Jx Jy = (2 : ℂ) • Jx := by
  simp [Nminus]

/-- At `φ = π/2`, `N_{-,π/2} = 2 J_y`. -/
theorem eq16_Nminus_pi_div_two {d : Type*} [Fintype d] [DecidableEq d]
    (Jx Jy : Matrix d d ℂ) :
    Nminus (Real.pi / 2) Jx Jy = (2 : ℂ) • Jy := by
  simp [Nminus]

/-- **Eq. (17)**: the anticommutator `J_x J_y + J_y J_x` is directly obtained from the squared
photon-number differences at `φ = π/4` and `φ = −π/4`:
`J_x J_y + J_y J_x = (1/4)(N_{-,π/4}² − N_{-,-π/4}²)`. -/
theorem eq17_anticomm_from_beam_splitter {d : Type*} [Fintype d] [DecidableEq d]
    (Jx Jy : Matrix d d ℂ) :
    Jx * Jy + Jy * Jx =
      ((1 / 4 : ℝ) : ℂ) • (Nminus (Real.pi / 4) Jx Jy * Nminus (Real.pi / 4) Jx Jy -
        Nminus (-(Real.pi / 4)) Jx Jy * Nminus (-(Real.pi / 4)) Jx Jy) := by
  have hc : 2 * Real.cos (Real.pi / 4) = Real.sqrt 2 := by
    rw [Real.cos_pi_div_four]; ring
  have hs : 2 * Real.sin (Real.pi / 4) = Real.sqrt 2 := by
    rw [Real.sin_pi_div_four]; ring
  have hcn : 2 * Real.cos (-(Real.pi / 4)) = Real.sqrt 2 := by
    rw [Real.cos_neg, Real.cos_pi_div_four]; ring
  have hsn : 2 * Real.sin (-(Real.pi / 4)) = -Real.sqrt 2 := by
    rw [Real.sin_neg, Real.sin_pi_div_four]; ring
  have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = (2 : ℂ) := by
    rw [sq, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  unfold Nminus
  rw [hc, hs, hcn, hsn, Complex.ofReal_neg]
  ext i j
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul]
  rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  push_cast
  linear_combination
    -((1 / 2 : ℂ) * (Jx i k * Jy k j + Jy i k * Jx k j)) * hsq

/-! ## Section 4: Two-photon example `|Ψ(θ)⟩ = cos θ |2,0⟩ + i sin θ |0,2⟩` (Sec. III) -/

/-- Matrix representation of `J_x = (a†b + ab†)/2` on the two-photon Fock subspace
`{|2,0⟩, |1,1⟩, |0,2⟩}`. -/
def Jx2 : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) • Matrix.of ![![0, 1, 0], ![1, 0, 1], ![0, 1, 0]]

/-- Matrix representation of `J_y = (a†b − ab†)/(2i)` on the two-photon Fock subspace
`{|2,0⟩, |1,1⟩, |0,2⟩}`. -/
def Jy2 : Matrix (Fin 3) (Fin 3) ℂ :=
  (((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * Complex.I) • Matrix.of ![![0, -1, 0], ![1, 0, -1], ![0, 1, 0]]

/-- Matrix representation of `J_z = (a†a − b†b)/2` on the two-photon Fock subspace
`{|2,0⟩, |1,1⟩, |0,2⟩}`. -/
def Jz2 : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.of ![![1, 0, 0], ![0, 0, 0], ![0, 0, -1]]

/-- Matrix representation of `N_+ = a†a + b†b` on the two-photon Fock subspace (equals `2 I`). -/
def Nplus2 : Matrix (Fin 3) (Fin 3) ℂ := (2 : ℂ) • (1 : Matrix (Fin 3) (Fin 3) ℂ)

private lemma inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
  rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
    Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  ring

/-- Verification of the `su(2)` commutation relation `[J_x, J_y] = i J_z` on the two-photon
subspace. -/
theorem psi2_comm_Jx_Jy : Jx2 * Jy2 - Jy2 * Jx2 = Complex.I • Jz2 := by
  have hsq : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 = (1 / 2 : ℂ) := by
    rw [sq]; exact inv_sqrt_two_mul_self
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Jx2, Jy2, Jz2]
  · linear_combination 2 * Complex.I * hsq
  · ring
  · ring
  · linear_combination -2 * Complex.I * hsq

/-- The two-photon state `|Ψ(θ)⟩ = cos θ |2,0⟩ + i sin θ |0,2⟩` (Sec. III). -/
def psi2 (θ : ℝ) : Fin 3 → ℂ :=
  ![(Real.cos θ : ℂ), 0, Complex.I * (Real.sin θ : ℂ)]

/-- `|Ψ(θ)⟩` is normalized for every `θ : ℝ`. -/
theorem psi2_norm (θ : ℝ) : star (psi2 θ) ⬝ᵥ psi2 θ = 1 := by
  rw [dotProduct, Fin.sum_univ_three]
  simp only [psi2, Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, star_zero, zero_mul, add_zero,
    star_mul', Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
  have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  linear_combination hcs - (Real.sin θ : ℂ) ^ 2 * Complex.I_sq

/-- Action of `J_x` on `|Ψ(θ)⟩`: `J_x |Ψ(θ)⟩ = (1/√2)(cos θ + i sin θ) |1,1⟩`. -/
theorem Jx2_mulVec_psi2 (θ : ℝ) :
    Jx2 *ᵥ psi2 θ = ![0, ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ)), 0] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · simp [Jx2, psi2]
  · simp only [Jx2, psi2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.isValue, Fin.mk_one]
    ring
  · simp [Jx2, psi2]

/-- Action of `J_y` on `|Ψ(θ)⟩`: `J_y |Ψ(θ)⟩ = (1/√2)(i cos θ + sin θ) |1,1⟩`. -/
theorem Jy2_mulVec_psi2 (θ : ℝ) :
    Jy2 *ᵥ psi2 θ = ![0, ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (Complex.I * (Real.cos θ : ℂ) + (Real.sin θ : ℂ)), 0] := by
  ext i
  rw [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  fin_cases i
  · simp [Jy2, psi2]
  · simp only [Jy2, psi2, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, Fin.isValue, Fin.mk_one]
    linear_combination -(((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * (Real.sin θ : ℂ)) * Complex.I_sq
  · simp [Jy2, psi2]

/-- Exact second-order `su(2)` moments of `|Ψ(θ)⟩ = cos θ |2,0⟩ + i sin θ |0,2⟩`:
`⟨J_x⟩ = ⟨J_y⟩ = 0`, `⟨(ΔJ_x)²⟩ = ⟨(ΔJ_y)²⟩ = 1/2`, `⟨ΔJ_x ΔJ_y⟩_S = sin θ cos θ`, and
`⟨N_+⟩ = 2`. -/
theorem psi2_moments_exact (θ : ℝ) :
    star (psi2 θ) ⬝ᵥ (Jx2 *ᵥ psi2 θ) = 0 ∧
    star (psi2 θ) ⬝ᵥ (Jy2 *ᵥ psi2 θ) = 0 ∧
    star (Jx2 *ᵥ psi2 θ) ⬝ᵥ (Jx2 *ᵥ psi2 θ) = (1 / 2 : ℂ) ∧
    star (Jy2 *ᵥ psi2 θ) ⬝ᵥ (Jy2 *ᵥ psi2 θ) = (1 / 2 : ℂ) ∧
    (1 / 2 : ℂ) * (star (Jx2 *ᵥ psi2 θ) ⬝ᵥ (Jy2 *ᵥ psi2 θ) +
      star (Jy2 *ᵥ psi2 θ) ⬝ᵥ (Jx2 *ᵥ psi2 θ)) = ((Real.sin θ * Real.cos θ : ℝ) : ℂ) ∧
    star (psi2 θ) ⬝ᵥ (Nplus2 *ᵥ psi2 θ) = (2 : ℂ) := by
  have hinv := inv_sqrt_two_mul_self
  have hcs : ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq θ
  have hstar_inv : star ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) := by
    rw [Complex.star_def, ← Complex.ofReal_inv, Complex.conj_ofReal]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [Jx2_mulVec_psi2, dotProduct, Fin.sum_univ_three]
    simp [psi2]
  · rw [Jy2_mulVec_psi2, dotProduct, Fin.sum_univ_three]
    simp [psi2]
  · rw [Jx2_mulVec_psi2, dotProduct, Fin.sum_univ_three]
    simp only [Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, star_zero, zero_mul, add_zero, zero_add,
      star_mul', star_add, hstar_inv, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    linear_combination
      ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * hinv + (1 / 2 : ℂ) * hcs -
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * (Real.sin θ : ℂ) ^ 2 * Complex.I_sq
  · rw [Jy2_mulVec_psi2, dotProduct, Fin.sum_univ_three]
    simp only [Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, star_zero, zero_mul, add_zero, zero_add,
      star_mul', star_add, hstar_inv, Complex.star_def, Complex.conj_ofReal, Complex.conj_I]
    linear_combination
      ((Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2) * hinv + (1 / 2 : ℂ) * hcs -
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * (Real.cos θ : ℂ) ^ 2 * Complex.I_sq
  · rw [Jx2_mulVec_psi2, Jy2_mulVec_psi2, dotProduct, dotProduct, Fin.sum_univ_three, Fin.sum_univ_three]
    simp only [Pi.star_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.tail_cons, Matrix.head_cons, star_zero, zero_mul, add_zero, zero_add,
      star_mul', star_add, hstar_inv, Complex.star_def, Complex.conj_ofReal, Complex.conj_I,
      Complex.ofReal_mul]
    linear_combination
      (2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ)) * hinv -
        ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) ^ 2 * (Real.sin θ : ℂ) * (Real.cos θ : ℂ) * Complex.I_sq
  · unfold Nplus2
    rw [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul, psi2_norm, mul_one]

/-- `SU2Moments` of the two-photon state `|Ψ(θ)⟩`. -/
def psi2Moments (θ : ℝ) : SU2Moments where
  varJx := 1 / 2
  varJy := 1 / 2
  covJxJy := Real.sin θ * Real.cos θ
  expNplus := 2

/-- For every `θ`, the two-photon state `|Ψ(θ)⟩` saturates (hence satisfies) the HUR
separability condition Eq. (9): `(1/4 + 1/2)(1/4 + 1/2) = 9/16 = (1/16)(1 + 2)²`. -/
theorem psi2_satisfies_eq9 (θ : ℝ) : SatisfiesEq9 (psi2Moments θ) := by
  unfold SatisfiesEq9 psi2Moments
  norm_num

/-- **Sec. III entanglement detection**: the two-photon state `|Ψ(θ)⟩ = cos θ |2,0⟩ + i sin θ |0,2⟩`
violates the stricter Schrödinger–Robertson separability condition Eq. (12) if and only if
`sin(2θ) ≠ 0` (i.e., whenever `|Ψ(θ)⟩` is not one of the separable Fock states `±|2,0⟩, ±i|0,2⟩`). -/
theorem psi2_violates_eq12_iff (θ : ℝ) :
    ¬ SatisfiesEq12 (psi2Moments θ) ↔ Real.sin (2 * θ) ≠ 0 := by
  unfold SatisfiesEq12 psi2Moments
  have hsin : Real.sin (2 * θ) = 2 * Real.sin θ * Real.cos θ := Real.sin_two_mul θ
  rw [hsin]
  constructor
  · intro h hzero
    apply h
    have hprod : Real.sin θ * Real.cos θ = 0 := by linarith
    rw [hprod]
    norm_num
  · intro hne hle
    have hprod : Real.sin θ * Real.cos θ ≠ 0 := by
      intro h0
      exact hne (by linarith)
    have hpos : 0 < (Real.sin θ * Real.cos θ) ^ 2 := sq_pos_of_ne_zero hprod
    linarith

end QatlibQuantumInformation.Papers.SRsu2Ent07
