module

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import QuantumInfo.States.Mixed.MState
public import QatlibQuantumInformation.Papers.QFIVariance22.QFIVarianceUR
public import QatlibQuantumInformation.Papers.SuperUnsteer23.Eq14Counterexample

@[expose] public section

set_option autoImplicit false

/-!
# The quantum-classical box and its dimension-three LHV-LHS model

This module formalizes the canonical `σ_z`/`σ_x` mutually unbiased realization
of box (23) in arXiv:2307.09116v4 and the explicit LHV-LHS model (13) with three
hidden variables. The source's extension to arbitrary mutually unbiased bases is
not assumed here.
-/

namespace QatlibQuantumInformation.Papers.SuperUnsteer23

noncomputable section

open scoped BigOperators Matrix ComplexOrder Kronecker
open QatlibQuantumInformation.Papers.QFIVariance22

/-- Definition 4: an LHV-LHS decomposition with hidden-variable type `dEll` and
projective measurements on Bob's hidden states. -/
structure LHVLSHModel {dB : Type*} [Fintype dB] [DecidableEq dB]
    (P : Box) (dEll : Type*) [Fintype dEll] where
  prob : dEll → ℝ
  respA : dEll → Fin 2 → Fin 2 → ℝ
  state : dEll → MState dB
  proj : Fin 2 → Fin 2 → HermitianMat dB ℂ
  hprob_nonneg : ∀ ell, 0 ≤ prob ell
  hprob_sum : ∑ ell, prob ell = 1
  hrespA : ∀ ell x, 0 ≤ respA ell x 0 ∧ respA ell x 0 + respA ell x 1 = 1
  hproj : ∀ y b, (proj y b).mat.PosSemidef ∧ ∑ b, (proj y b).mat = 1
  hmodel : ∀ x y a b,
    ∑ ell, prob ell * respA ell x a * ((proj y b).mat * (state ell).m).trace =
      P x y a b

private theorem star_mul_self_coe (z : ℂ) : star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def]
  exact (RCLike.conj_mul z).trans (Complex.ofReal_pow _ _).symm

/-- Sign `(-1)^b` for a binary outcome. -/
def sgn : Fin 2 → ℝ := ![1, -1]

/-- Alice's `σ_x` and `σ_z` observables. -/
def alicePauli : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliX, pauliZ]

/-- Bob's outcome signs for the canonical mutually unbiased measurements. -/
def bobCoef : Fin 2 → Fin 2 → ℝ := tab4 (-1) 1 1 (-1)

/-- Bob's `σ_z` and `σ_x` observables. -/
def bobPauli : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ := ![pauliZ, pauliX]

/-- Alice's projectors `(I + (-1)^a A_x)/2`. -/
def projA (x a : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + ((sgn a : ℂ)) • alicePauli x)

/-- Bob's canonical projectors `(I + c(y,b) B_y)/2`. -/
def projB (y b : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  (1 / 2 : ℂ) • (1 + ((bobCoef y b : ℂ)) • bobPauli y)

/-- Bob's projectors are Hermitian. -/
theorem projB_herm (y b : Fin 2) : (projB y b)ᴴ = projB y b := by
  fin_cases y <;> fin_cases b <;>
    simp [projB, bobPauli, bobCoef, tab4, pauliX_herm, pauliZ_herm]

/-- Bob's projectors are idempotent. -/
theorem projB_sq (y b : Fin 2) : projB y b * projB y b = projB y b := by
  fin_cases y <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projB, bobPauli, bobCoef, tab4, pauliX, pauliZ, Matrix.mul_apply,
      Fin.sum_univ_two] <;> ring

/-- Bob's projectors are positive semidefinite. -/
theorem projB_posSemidef (y b : Fin 2) : (projB y b).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (projB y b)
  rwa [projB_herm, projB_sq] at h

/-- Each canonical measurement has projectors summing to the identity. -/
theorem projB_sum (y : Fin 2) : ∑ b, projB y b = 1 := by
  fin_cases y <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [projB, bobPauli, bobCoef, tab4, pauliX, pauliZ, Fin.sum_univ_two] <;> ring

/-- Bob's projectors bundled as Hermitian matrices. -/
def projH (y b : Fin 2) : HermitianMat (Fin 2) ℂ := ⟨projB y b, projB_herm y b⟩

/-- Born probabilities for Bob's canonical measurements on a Bloch state. -/
theorem probB_bloch (y b : Fin 2) (r₀ r₁ r₂ : ℝ)
    (hr : r₀ ^ 2 + r₁ ^ 2 + r₂ ^ 2 ≤ 1) :
    (projB y b * (blochState r₀ r₁ r₂ hr).m).trace =
      (1 + bobCoef y b * (if y = 0 then r₂ else r₀)) / 2 := by
  change (projB y b * blochMat r₀ r₁ r₂).trace = _
  fin_cases y <;> fin_cases b <;>
    simp [projB, bobPauli, bobCoef, tab4, blochMat, pauliX, pauliZ,
      Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

/-- The separable quantum-classical state from Eq. (11). -/
def rho11Mat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ := Matrix.of fun i j =>
  if i = (0, 0) ∧ j = (0, 0) then (1 / 2 : ℂ)
  else if i.2 = 1 ∧ j.2 = 1 then (1 / 4 : ℂ)
  else 0

/-- The matrix of Eq. (11) is Hermitian. -/
theorem rho11Mat_herm : rho11Mat.IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [rho11Mat, Matrix.of_apply, Matrix.conjTranspose_apply]

/-- The matrix of Eq. (11) is positive semidefinite. -/
theorem rho11Mat_posSemidef : rho11Mat.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨rho11Mat_herm, fun w => ?_⟩
  have hq : star w ⬝ᵥ rho11Mat.mulVec w =
      (1 / 2 : ℂ) * (star (w (0, 0)) * w (0, 0)) +
        (1 / 4 : ℂ) * (star (w (0, 1) + w (1, 1)) * (w (0, 1) + w (1, 1))) := by
    simp [dotProduct, Matrix.mulVec, rho11Mat, Matrix.of_apply,
      Fintype.sum_prod_type, Fin.sum_univ_two]
    ring
  rw [hq, star_mul_self_coe, star_mul_self_coe]
  positivity

/-- The matrix of Eq. (11) has trace one. -/
theorem rho11Mat_trace : rho11Mat.trace = 1 := by
  simp [Matrix.trace, Matrix.diag, rho11Mat, Matrix.of_apply, Fintype.sum_prod_type,
    Fin.sum_univ_two]
  ring

/-- Eq. (11) as a mixed quantum state. -/
def qcState11 : MState (Fin 2 × Fin 2) where
  M := ⟨rho11Mat, rho11Mat_herm⟩
  nonneg := HermitianMat.zero_le_iff.mpr rho11Mat_posSemidef
  tr := by
    change rho11Mat.trace.re = 1
    rw [rho11Mat_trace]
    simp

/-- The Born rule for Eq. (11) and the canonical Pauli measurements produces all
sixteen entries of box (23). -/
theorem box23_quantum_realization (x y a b : Fin 2) :
    ((projA x a ⊗ₖ projB y b) * qcState11.m).trace = ((box23 x y a b : ℝ) : ℂ) := by
  change ((projA x a ⊗ₖ projB y b) * rho11Mat).trace = ((box23 x y a b : ℝ) : ℂ)
  fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, projA, projB, alicePauli, bobPauli, bobCoef, sgn,
      pauliX, pauliZ, rho11Mat, Matrix.of_apply, Matrix.kroneckerMap_apply,
      Matrix.smul_apply, smul_eq_mul, Matrix.add_apply, Matrix.one_apply,
      tab4, box23] <;> ring

/-- The hidden-variable distribution in Eq. (13). -/
def p3 : Fin 3 → ℝ := ![1 / 2, 1 / 4, 1 / 4]

/-- Alice's three deterministic response strategies in Eq. (13). -/
def respA3 : Fin 3 → Fin 2 → Fin 2 → ℝ := ![respDet 0 0, respDet 1 0, respDet 1 1]

/-- Bob's hidden states `|y_+⟩`, `|1⟩`, and `|0⟩` in Eq. (13). -/
def state3 : Fin 3 → MState (Fin 2) :=
  ![blochState 0 1 0 (by norm_num), blochState 0 0 (-1) (by norm_num),
    blochState 0 0 1 (by norm_num)]

/-- Eq. (13): an exact LHV-LHS model of box (23) with hidden-variable dimension
three, using the canonical mutually unbiased projectors. -/
def lhvLshModel3 : @LHVLSHModel (Fin 2) _ _ box23 (Fin 3) _ where
  prob := p3
  respA := respA3
  state := state3
  proj := projH
  hprob_nonneg := by
    intro ell
    fin_cases ell <;> simp [p3]
  hprob_sum := by
    simp [p3, Fin.sum_univ_three]
    ring
  hrespA := by
    intro ell x
    fin_cases ell <;> fin_cases x <;> simp [respA3, respDet, mul2, xor2]
  hproj := by
    intro y b
    refine ⟨projB_posSemidef y b, ?_⟩
    change ∑ b, projB y b = 1
    exact projB_sum y
  hmodel := by
    intro x y a b
    fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
      simp [p3, respA3, respDet, mul2, xor2, state3, probB_bloch, tab4, box23,
        bobCoef, projH, Fin.sum_univ_three] <;> norm_num

/-- The dimension-three model reproduces every entry of box (23). -/
theorem lhvLshModel3_reproduces (x y a b : Fin 2) :
    ∑ ell, lhvLshModel3.prob ell * lhvLshModel3.respA ell x a *
      ((lhvLshModel3.proj y b).mat * (lhvLshModel3.state ell).m).trace =
        box23 x y a b :=
  lhvLshModel3.hmodel x y a b

end

end QatlibQuantumInformation.Papers.SuperUnsteer23
