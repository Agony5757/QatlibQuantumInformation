module

public import QatlibQuantumInformation.Papers.SuperUnsteer23.CorrectedLocalModel
public import QatlibQuantumInformation.Papers.SuperUnsteer23.SteeringDefinitions

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Arbitrary qubit MUB models for Eq. (13) and repaired Eq. (14)

Formalizes arbitrary mutually unbiased projective measurements (MUBs) on `ℂ²`
and constructs:
* The dimension-three LHV-LHS model of Eq. (13) for **arbitrary** qubit MUBs on
  Bob's side, both with a phase-adapted pure hidden state `|ψ'₀⟩` and with the
  maximally mixed state `I₂/2`.
* A counterexample (`erratum_eq13_printed_psi0_fails_zy`) showing that the fixed
  relative phase `+i` printed in Eq. (13) (`|ψ'₀⟩ = (|↑₀⟩ + i|↓₀⟩)/√2`) fails
  when `{|↑₀⟩, |↓₀⟩}` is the `σ_z` basis and `{|↑₁⟩, |↓₁⟩}` is the `σ_y` basis.
* The repaired dimension-two **LHS-LHV** model for the reverse direction
  (Bob to Alice) for **arbitrary** qubit MUBs on Alice's side, proving that
  box (23) is not super-unsteerable from Bob to Alice and not superlocal.
-/

namespace QatlibQuantumInformation.Papers.SuperUnsteer23

noncomputable section

open scoped BigOperators Matrix ComplexOrder Kronecker
open QatlibQuantumInformation.Papers.QFIVariance22

private theorem star_mul_self_eq_norm_sq (z : ℂ) :
    star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := by
  rw [Complex.star_def]
  exact (RCLike.conj_mul z).trans (Complex.ofReal_pow _ _).symm

/-- Two mutually unbiased orthonormal bases on `ℂ²`, given by unitary matrices
`U 0, U 1 ∈ U(2)` whose columns satisfy `|⟨e_{0,i} | e_{1,j}⟩|² = 1/2`. -/
structure QubitMUBPair where
  U : Fin 2 → Matrix.unitaryGroup (Fin 2) ℂ
  hmub : ∀ i j : Fin 2, ‖((U 0).valᴴ * (U 1).val) i j‖ ^ 2 = (1 / 2 : ℝ)

/-- Rank-one projector onto column `b` of unitary `U`. -/
def colProjectorMat (U : Matrix.unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => U.val i b * star (U.val j b)

/-- Column rank-one projectors are Hermitian. -/
theorem colProjectorMat_herm (U : Matrix.unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    (colProjectorMat U b).IsHermitian := by
  ext i j
  simp [colProjectorMat, Matrix.conjTranspose_apply, mul_comm]

/-- Each column of a `2 × 2` unitary matrix has unit Euclidean norm. -/
theorem unitary_col_norm_sq (U : Matrix.unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    ∑ i : Fin 2, ‖U.val i b‖ ^ 2 = 1 := by
  have hU : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.property)
  have hbb := congrFun₂ hU b b
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply_eq] at hbb
  have hsum : (∑ i : Fin 2, star (U.val i b) * U.val i b) =
      ((∑ i : Fin 2, ‖U.val i b‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => star_mul_self_eq_norm_sq (U.val i b)
  rw [hsum] at hbb
  exact_mod_cast hbb

/-- Multiplying a vector by a `2 × 2` unitary preserves its squared norm. -/
theorem unitary_mulVec_norm_sq (U : Matrix.unitaryGroup (Fin 2) ℂ) (w : Fin 2 → ℂ) :
    ∑ i : Fin 2, ‖U.val.mulVec w i‖ ^ 2 = ∑ j : Fin 2, ‖w j‖ ^ 2 := by
  have hU : U.valᴴ * U.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.property)
  have hdot : star (U.val.mulVec w) ⬝ᵥ U.val.mulVec w = star w ⬝ᵥ w := by
    calc
      star (U.val.mulVec w) ⬝ᵥ U.val.mulVec w
          = (star w ᵥ* U.valᴴ) ⬝ᵥ U.val.mulVec w := by
            rw [Matrix.star_mulVec]
      _ = star w ⬝ᵥ (U.valᴴ * U.val).mulVec w := by
            rw [← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec]
      _ = star w ⬝ᵥ w := by rw [hU, Matrix.one_mulVec]
  have hL : star (U.val.mulVec w) ⬝ᵥ U.val.mulVec w =
      ((∑ i : Fin 2, ‖U.val.mulVec w i‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => star_mul_self_eq_norm_sq _
  have hR : star w ⬝ᵥ w = ((∑ j : Fin 2, ‖w j‖ ^ 2 : ℝ) : ℂ) := by
    simp only [dotProduct, Pi.star_apply, Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun j _ => star_mul_self_eq_norm_sq _
  rw [hL, hR] at hdot
  exact_mod_cast hdot

/-- Column rank-one projectors are idempotent. -/
theorem colProjectorMat_sq (U : Matrix.unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    colProjectorMat U b * colProjectorMat U b = colProjectorMat U b := by
  ext i j
  simp only [Matrix.mul_apply, colProjectorMat, Matrix.of_apply]
  have hnorm : (∑ k : Fin 2, star (U.val k b) * U.val k b) = 1 := by
    have hU : U.valᴴ * U.val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp U.property)
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using congrFun₂ hU b b
  calc
    ∑ k : Fin 2, U.val i b * star (U.val k b) * (U.val k b * star (U.val j b))
        = U.val i b * (∑ k : Fin 2, star (U.val k b) * U.val k b) * star (U.val j b) := by
          rw [Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun k _ => by ring
    _ = U.val i b * star (U.val j b) := by rw [hnorm, mul_one]

/-- Column rank-one projectors are positive semidefinite. -/
theorem colProjectorMat_posSemidef (U : Matrix.unitaryGroup (Fin 2) ℂ) (b : Fin 2) :
    (colProjectorMat U b).PosSemidef := by
  have h := Matrix.posSemidef_conjTranspose_mul_self (colProjectorMat U b)
  rwa [colProjectorMat_herm U b, colProjectorMat_sq U b] at h

/-- Column rank-one projectors of a unitary matrix sum to the identity. -/
theorem colProjectorMat_sum (U : Matrix.unitaryGroup (Fin 2) ℂ) :
    ∑ b : Fin 2, colProjectorMat U b = 1 := by
  have hU : U.val * U.valᴴ = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff.mp U.property)
  ext i j
  simpa [Matrix.sum_apply, colProjectorMat, Matrix.of_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply] using congrFun₂ hU i j

/-- The projective measurement `{Π_{b|y}}` associated with a qubit MUB pair. -/
def QubitMUBPair.toProjMeas (M : QubitMUBPair) : BinaryProjectiveMeas (Fin 2) where
  effect y b := ⟨colProjectorMat (M.U y) b, colProjectorMat_herm (M.U y) b⟩
  hnonneg y b := colProjectorMat_posSemidef (M.U y) b
  hsum y := colProjectorMat_sum (M.U y)
  hidem y b := colProjectorMat_sq (M.U y) b

/-- The POVM interface of a qubit MUB pair. -/
def QubitMUBPair.toPOVM (M : QubitMUBPair) : BinaryPOVM (Fin 2) :=
  M.toProjMeas.toBinaryPOVM

/-- Born probability of a column projector on any pure qubit state `|ψ⟩`. -/
theorem trace_colProjectorMat_pure (U : Matrix.unitaryGroup (Fin 2) ℂ) (b : Fin 2)
    (ψ : Ket (Fin 2)) :
    (colProjectorMat U b * (MState.pure ψ).m).trace =
      ((‖(U.valᴴ.mulVec ψ.vec) b‖ ^ 2 : ℝ) : ℂ) := by
  rw [← star_mul_self_eq_norm_sq]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, colProjectorMat, Matrix.of_apply,
    MState.pure_apply, Ket.apply, Matrix.mulVec, dotProduct, Matrix.conjTranspose_apply,
    star_sum, star_mul, Complex.star_def, starRingEnd_self_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

/-- The basis ket equal to column `b` of a unitary matrix `U`. -/
def ketOfCol (U : Matrix.unitaryGroup (Fin 2) ℂ) (b : Fin 2) : Ket (Fin 2) where
  vec i := U.val i b
  normalized' := unitary_col_norm_sq U b

/-- The pure basis state `|e_{y,b}⟩⟨e_{y,b}|` of a qubit MUB pair. -/
def mubBasisState (M : QubitMUBPair) (y b : Fin 2) : MState (Fin 2) :=
  MState.pure (ketOfCol (M.U y) b)

/-- Measuring a basis state in its own basis gives deterministic outcomes. -/
theorem mub_prob_same (M : QubitMUBPair) (y b b' : Fin 2) :
    ((M.toPOVM.effect y b').mat * (mubBasisState M y b).m).trace =
      if b' = b then 1 else 0 := by
  change (colProjectorMat (M.U y) b' * (MState.pure (ketOfCol (M.U y) b)).m).trace = _
  rw [trace_colProjectorMat_pure]
  have hU : (M.U y).valᴴ * (M.U y).val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (M.U y).property)
  have hmv : ((M.U y).valᴴ.mulVec (ketOfCol (M.U y) b).vec) b' =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) b' b := by
    simpa [Matrix.mulVec, dotProduct, ketOfCol, Matrix.mul_apply] using congrFun₂ hU b' b
  rw [hmv, Matrix.one_apply]
  split_ifs <;> simp

/-- Measuring a basis state of basis `0` in basis `1` gives uniform `1/2` outcomes. -/
theorem mub_prob_zero_in_one (M : QubitMUBPair) (b b' : Fin 2) :
    ((M.toPOVM.effect 1 b').mat * (mubBasisState M 0 b).m).trace = (1 / 2 : ℂ) := by
  change (colProjectorMat (M.U 1) b' * (MState.pure (ketOfCol (M.U 0) b)).m).trace = _
  rw [trace_colProjectorMat_pure]
  have hmv : ((M.U 1).valᴴ.mulVec (ketOfCol (M.U 0) b).vec) b' =
      star (((M.U 0).valᴴ * (M.U 1).val) b b') := by
    have hconj : ((M.U 0).valᴴ * (M.U 1).val)ᴴ = (M.U 1).valᴴ * (M.U 0).val := by
      simp [Matrix.conjTranspose_mul]
    have h := congrFun₂ hconj b' b
    simpa [Matrix.mulVec, dotProduct, ketOfCol, Matrix.mul_apply,
      Matrix.conjTranspose_apply] using h.symm
  rw [hmv, norm_star, M.hmub b b']
  norm_num

/-- Measuring a basis state of basis `1` in basis `0` gives uniform `1/2` outcomes. -/
theorem mub_prob_one_in_zero (M : QubitMUBPair) (b b' : Fin 2) :
    ((M.toPOVM.effect 0 b').mat * (mubBasisState M 1 b).m).trace = (1 / 2 : ℂ) := by
  change (colProjectorMat (M.U 0) b' * (MState.pure (ketOfCol (M.U 1) b)).m).trace = _
  rw [trace_colProjectorMat_pure]
  have hmv : ((M.U 0).valᴴ.mulVec (ketOfCol (M.U 1) b).vec) b' =
      ((M.U 0).valᴴ * (M.U 1).val) b' b := by
    rfl
  rw [hmv, M.hmub b' b]
  norm_num

/-- Measuring the maximally mixed qubit state in any MUB gives uniform `1/2` outcomes. -/
theorem mub_prob_uniform (M : QubitMUBPair) (y b : Fin 2) :
    ((M.toPOVM.effect y b).mat * (MState.uniform : MState (Fin 2)).m).trace = (1 / 2 : ℂ) := by
  have hunif : (MState.uniform : MState (Fin 2)).m = (1 / 2 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext i j
    have hdiag : (MState.uniform : MState (Fin 2)).m i j =
        if i = j then ((ProbDistribution.uniform (α := Fin 2) i : ℝ) : ℂ) else 0 := rfl
    rw [hdiag]
    fin_cases i <;> fin_cases j <;> simp [ProbDistribution.uniform_def]
  change (colProjectorMat (M.U y) b * (MState.uniform : MState (Fin 2)).m).trace = _
  rw [hunif, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, smul_eq_mul]
  have htr : (colProjectorMat (M.U y) b).trace = 1 := by
    have hU : (M.U y).valᴴ * (M.U y).val = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (M.U y).property)
    have hbb := congrFun₂ hU b b
    simpa [Matrix.trace, Matrix.diag, colProjectorMat, Matrix.of_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, mul_comm] using hbb
  rw [htr, mul_one]

/-- Phase-adapted pure state `|ψ'₀⟩ = α|↑₀⟩ + iβ|↓₀⟩` (with `α = ⟨↑₀|↑₁⟩`, `β = ⟨↓₀|↑₁⟩`)
that yields uniform `(1/2, 1/2)` probabilities for **every** qubit MUB pair `M`. -/
def mubUniformPureKet (M : QubitMUBPair) : Ket (Fin 2) where
  vec := (M.U 0).val.mulVec
    ![((M.U 0).valᴴ * (M.U 1).val) 0 0, Complex.I * ((M.U 0).valᴴ * (M.U 1).val) 1 0]
  normalized' := by
    rw [unitary_mulVec_norm_sq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, Complex.norm_I, one_mul, M.hmub 0 0, M.hmub 1 0]
    norm_num

/-- The pure density state `|ψ'₀⟩⟨ψ'₀|` adapted to an arbitrary qubit MUB pair `M`. -/
def mubUniformPureState (M : QubitMUBPair) : MState (Fin 2) :=
  MState.pure (mubUniformPureKet M)

/-- The phase-adapted pure state `mubUniformPureState M` gives probability `1/2`
for every outcome of both MUB measurements. -/
theorem mub_prob_uniformPure (M : QubitMUBPair) (y b : Fin 2) :
    ((M.toPOVM.effect y b).mat * (mubUniformPureState M).m).trace = (1 / 2 : ℂ) := by
  have hU0 : (M.U 0).valᴴ * (M.U 0).val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using (Matrix.mem_unitaryGroup_iff'.mp (M.U 0).property)
  fin_cases y
  · change (colProjectorMat (M.U 0) b * (MState.pure (mubUniformPureKet M)).m).trace = _
    rw [trace_colProjectorMat_pure]
    have hmv : (M.U 0).valᴴ.mulVec (mubUniformPureKet M).vec =
        ![((M.U 0).valᴴ * (M.U 1).val) 0 0, Complex.I * ((M.U 0).valᴴ * (M.U 1).val) 1 0] := by
      simp only [mubUniformPureKet, Matrix.mulVec_mulVec, hU0, Matrix.one_mulVec]
    rw [hmv]
    fin_cases b
    · simp [M.hmub 0 0]
    · simp [M.hmub 1 0]
  · have h10 : ((M.toPOVM.effect 1 0).mat * (mubUniformPureState M).m).trace = (1 / 2 : ℂ) := by
      change (colProjectorMat (M.U 1) 0 * (MState.pure (mubUniformPureKet M)).m).trace = _
      rw [trace_colProjectorMat_pure]
      have hconj : ((M.U 0).valᴴ * (M.U 1).val)ᴴ = (M.U 1).valᴴ * (M.U 0).val := by
        simp [Matrix.conjTranspose_mul]
      have hmv : ((M.U 1).valᴴ.mulVec (mubUniformPureKet M).vec) 0 =
          ((1 / 2 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ) := by
        have hm0 : ((M.U 1).valᴴ.mulVec (mubUniformPureKet M).vec) 0 =
            (((M.U 1).valᴴ * (M.U 0).val).mulVec
              ![((M.U 0).valᴴ * (M.U 1).val) 0 0,
                Complex.I * ((M.U 0).valᴴ * (M.U 1).val) 1 0]) 0 := by
          simp [mubUniformPureKet, Matrix.mulVec_mulVec]
        rw [hm0, ← hconj]
        simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.conjTranspose_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        have h00 : star (((M.U 0).valᴴ * (M.U 1).val) 0 0) * ((M.U 0).valᴴ * (M.U 1).val) 0 0 =
            ((1 / 2 : ℝ) : ℂ) := by
          rw [star_mul_self_eq_norm_sq, M.hmub 0 0]
        have h10' : star (((M.U 0).valᴴ * (M.U 1).val) 1 0) *
            (Complex.I * ((M.U 0).valᴴ * (M.U 1).val) 1 0) =
            Complex.I * ((1 / 2 : ℝ) : ℂ) := by
          rw [← mul_assoc, mul_comm (star _) Complex.I, mul_assoc, star_mul_self_eq_norm_sq,
            M.hmub 1 0]
        rw [h00, h10']
      rw [hmv]
      have hnsq : ‖(((1 / 2 : ℝ) : ℂ) + Complex.I * ((1 / 2 : ℝ) : ℂ))‖ ^ 2 = (1 / 2 : ℝ) := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        norm_num
      rw [hnsq]
      norm_num
    fin_cases b
    · exact h10
    · have hsum : ((M.toPOVM.effect 1 0).mat * (mubUniformPureState M).m).trace +
          ((M.toPOVM.effect 1 1).mat * (mubUniformPureState M).m).trace = 1 := by
        have hr := M.toPOVM.prob_sum (mubUniformPureState M) 1
        rw [Fin.sum_univ_two] at hr
        rw [trace_hermitian_mul_state_eq_re (M.toPOVM.effect 1 0),
          trace_hermitian_mul_state_eq_re (M.toPOVM.effect 1 1)]
        exact_mod_cast hr
      rw [h10] at hsum
      have h11 : ((M.toPOVM.effect 1 1).mat * (mubUniformPureState M).m).trace = (1 / 2 : ℂ) := by
        calc
          ((M.toPOVM.effect 1 1).mat * (mubUniformPureState M).m).trace
              = 1 - (1 / 2 : ℂ) := eq_sub_of_add_eq' hsum
          _ = (1 / 2 : ℂ) := by ring
      exact h11

/-- Repaired Eq. (13) for **arbitrary** qubit MUBs on Bob's side using the
phase-adapted pure hidden state `mubUniformPureState MB` together with `|↑₀⟩, |↓₀⟩`. -/
def lhvLshModel3_arbitrary_mub_pure (MB : QubitMUBPair) :
    LHVLSHBoxModel box23 MB.toPOVM (Fin 3) where
  prob := p3
  respA := respA3
  state := ![mubUniformPureState MB, mubBasisState MB 0 0, mubBasisState MB 0 1]
  hprob_nonneg ell := by fin_cases ell <;> simp [p3]
  hprob_sum := by simp [p3, Fin.sum_univ_three]; ring
  hrespA_nonneg ell x a := by
    fin_cases ell <;> fin_cases x <;> fin_cases a <;> simp [respA3, respDet, mul2, xor2]
  hrespA_sum ell x := by
    fin_cases ell <;> fin_cases x <;> simp [respA3, respDet, mul2, xor2]
  hmodel x y a b := by
    fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
      simp [p3, respA3, respDet, mul2, xor2, box23, tab4, Fin.sum_univ_three,
        mub_prob_uniformPure, mub_prob_same, mub_prob_zero_in_one] <;> norm_num

/-- Eq. (13) for **arbitrary** qubit MUBs on Bob's side using `I₂/2` as `ρ₀`
together with `|↑₀⟩, |↓₀⟩`. -/
def lhvLshModel3_arbitrary_mub_mixed (MB : QubitMUBPair) :
    LHVLSHBoxModel box23 MB.toPOVM (Fin 3) where
  prob := p3
  respA := respA3
  state := ![MState.uniform, mubBasisState MB 0 0, mubBasisState MB 0 1]
  hprob_nonneg ell := by fin_cases ell <;> simp [p3]
  hprob_sum := by simp [p3, Fin.sum_univ_three]; ring
  hrespA_nonneg ell x a := by
    fin_cases ell <;> fin_cases x <;> fin_cases a <;> simp [respA3, respDet, mul2, xor2]
  hrespA_sum ell x := by
    fin_cases ell <;> fin_cases x <;> simp [respA3, respDet, mul2, xor2]
  hmodel x y a b := by
    fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
      simp [p3, respA3, respDet, mul2, xor2, box23, tab4, Fin.sum_univ_three,
        mub_prob_uniform, mub_prob_same, mub_prob_zero_in_one] <;> norm_num

/-- The `σ_y` eigenbasis unitary matrix `[[1/√2, 1/√2], [i/√2, -i/√2]]`. -/
def pauliYBasisMat : Matrix (Fin 2) (Fin 2) ℂ :=
  !![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), ((Real.sqrt 2 : ℝ)⁻¹ : ℂ);
    Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ), -Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]

/-- The `σ_y` eigenbasis unitary in `U(2)`. -/
def pauliYBasisU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨pauliYBasisMat, by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [pauliYBasisMat, Matrix.mul_apply, Fin.sum_univ_two,
        Complex.conj_I, Complex.conj_ofReal] <;>
      ring_nf <;>
      norm_num [← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]⟩

/-- The `(σ_z, σ_y)` mutually unbiased basis pair on `ℂ²`. -/
def zyMUBPair : QubitMUBPair where
  U := ![1, pauliYBasisU]
  hmub i j := by
    fin_cases i <;> fin_cases j <;>
      simp [pauliYBasisU, pauliYBasisMat, norm_neg, Complex.norm_I, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- The ket `|ψ'₀⟩ = (1/√2)|↑₀⟩ + i(1/√2)|↓₀⟩` printed on p. 4 for Eq. (13). -/
def printedPsi0Ket (M : QubitMUBPair) : Ket (Fin 2) where
  vec := (M.U 0).val.mulVec
    ![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), Complex.I * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)]
  normalized' := by
    rw [unitary_mulVec_norm_sq]
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      norm_mul, Complex.norm_I, one_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num

/-- Erratum to Eq. (13) on arbitrary MUBs: for the valid `(σ_z, σ_y)` MUB pair,
the printed fixed-phase state `|ψ'₀⟩ = (|↑₀⟩ + i|↓₀⟩)/√2` coincides with `|↑₁⟩`
and therefore yields `P(0|1, ρ₀) = 1 ≠ 1/2`. -/
theorem erratum_eq13_printed_psi0_fails_zy :
    ((zyMUBPair.toPOVM.effect 1 0).mat * (MState.pure (printedPsi0Ket zyMUBPair)).m).trace = 1 ∧
      ((zyMUBPair.toPOVM.effect 1 0).mat * (MState.pure (printedPsi0Ket zyMUBPair)).m).trace ≠
        (1 / 2 : ℂ) := by
  have heq : printedPsi0Ket zyMUBPair = ketOfCol (zyMUBPair.U 1) 0 := by
    ext i
    change (printedPsi0Ket zyMUBPair).vec i = (ketOfCol (zyMUBPair.U 1) 0).vec i
    fin_cases i <;>
      simp [printedPsi0Ket, ketOfCol, zyMUBPair, pauliYBasisU, pauliYBasisMat]
  have h1 : ((zyMUBPair.toPOVM.effect 1 0).mat *
      (MState.pure (printedPsi0Ket zyMUBPair)).m).trace = 1 := by
    rw [heq]
    simpa [mubBasisState] using mub_prob_same zyMUBPair 1 0 0
  exact ⟨h1, by rw [h1]; norm_num⟩

/-- Repaired reverse LHS-LHV model (Bob to Alice) with `d_λ = 2` for **arbitrary**
qubit MUBs on Alice's side, proving that box (23) is not super-unsteerable from
Bob to Alice. -/
def lhsLhvModel2_arbitrary_mub (MA : QubitMUBPair) :
    LHSLHVBoxModel box23 MA.toPOVM (Fin 2) where
  prob := ![1 / 2, 1 / 2]
  state := ![mubBasisState MA 0 0, mubBasisState MA 1 0]
  respB := correctedBob2
  hprob_nonneg ell := by fin_cases ell <;> norm_num
  hprob_sum := by simp [Fin.sum_univ_two]; ring
  hrespB_nonneg ell y b := by
    fin_cases ell <;> fin_cases y <;> fin_cases b <;> norm_num [correctedBob2, tab4]
  hrespB_sum ell y := by
    fin_cases ell <;> fin_cases y <;>
      norm_num [correctedBob2, tab4, Fin.sum_univ_two]
  hmodel x y a b := by
    fin_cases x <;> fin_cases y <;> fin_cases a <;> fin_cases b <;>
      simp [correctedBob2, box23, tab4, Fin.sum_univ_two,
        mub_prob_same, mub_prob_zero_in_one, mub_prob_one_in_zero] <;> norm_num

/-- Box (23) is not super-unsteerable from Bob to Alice for any pair of mutually
unbiased projective measurements on Alice's side (valid second clause of Theorem 1). -/
theorem not_superUnsteerableFromB_box23 (MA : QubitMUBPair) :
    ¬ SuperUnsteerableFromB box23 MA.toPOVM 2 := by
  intro hsup
  exact (hsup 2 le_rfl).false (lhsLhvModel2_arbitrary_mub MA)

/-- Box (23) is not superlocal under Definition 3 (`d_A = d_B = 2`). -/
theorem not_superlocal_box23 : ¬ Superlocal box23 2 2 :=
  not_superlocal_of_not_superUnsteerableFromB le_rfl (not_superUnsteerableFromB_box23 zyMUBPair)

/-- The Hadamard unitary matrix in `U(2)`. -/
def hadamardU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨!![((Real.sqrt 2 : ℝ)⁻¹ : ℂ), ((Real.sqrt 2 : ℝ)⁻¹ : ℂ);
      ((Real.sqrt 2 : ℝ)⁻¹ : ℂ), -((Real.sqrt 2 : ℝ)⁻¹ : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Complex.conj_ofReal] <;>
      ring_nf <;>
      norm_num [← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]⟩

/-- The Pauli-X unitary matrix in `U(2)` (swapping `|0⟩` and `|1⟩`). -/
def pauliXU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨pauliX, by
    rw [Matrix.mem_unitaryGroup_iff]
    rw [Matrix.star_eq_conjTranspose, pauliX_herm, pauliX_sq]⟩

/-- Alice's canonical `(σ_x, σ_z)` MUB pair matching `projA`. -/
def canonicalAliceMUB : QubitMUBPair where
  U := ![hadamardU, 1]
  hmub i j := by
    fin_cases i <;> fin_cases j <;>
      simp [hadamardU, Matrix.conjTranspose_apply, Complex.conj_ofReal, norm_neg, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- Bob's canonical `(-σ_z, σ_x)` MUB pair matching `projB` and `projH`. -/
def canonicalBobMUB : QubitMUBPair where
  U := ![pauliXU, hadamardU]
  hmub i j := by
    fin_cases i <;> fin_cases j <;>
      simp [pauliXU, hadamardU, pauliX, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, norm_neg, norm_inv,
        Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
        Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- `canonicalAliceMUB` produces the exact matrices `projA` of `QuantumModel`. -/
theorem canonicalAliceMUB_effect_eq_projA (x a : Fin 2) :
    (canonicalAliceMUB.toPOVM.effect x a).mat = projA x a := by
  change colProjectorMat (canonicalAliceMUB.U x) a = projA x a
  fin_cases x <;> fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [canonicalAliceMUB, colProjectorMat, hadamardU, projA, alicePauli, sgn,
      pauliX, pauliZ] <;>
    ring_nf <;>
    norm_num [← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

/-- `canonicalBobMUB` produces the exact matrices `projB` of `QuantumModel`. -/
theorem canonicalBobMUB_effect_eq_projB (y b : Fin 2) :
    (canonicalBobMUB.toPOVM.effect y b).mat = projB y b := by
  change colProjectorMat (canonicalBobMUB.U y) b = projB y b
  fin_cases y <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [canonicalBobMUB, colProjectorMat, pauliXU, hadamardU, projB, bobPauli, bobCoef,
      tab4, pauliX, pauliZ] <;>
    ring_nf <;>
    norm_num [← Complex.ofReal_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]

end

end QatlibQuantumInformation.Papers.SuperUnsteer23
