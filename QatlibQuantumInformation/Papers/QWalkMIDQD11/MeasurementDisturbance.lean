module

public import QatlibQuantumInformation.Papers.DiscordUpper12.QuantumDiscord
public import QuantumInfo.States.Entanglement
public import QuantumInfo.States.Pure.Qubit

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Measurement-induced disturbance and quantum discord

Formalization of Section III, Theorem 2, of Balaji R. Rao, R. Srikanth,
C. M. Chandrashekar, and Subhashish Banerjee,
*Quantumness of noisy quantum walks: a comparison between measurement-induced
disturbance and quantum discord*, Phys. Rev. A 83, 064302 (2011),
arXiv:1012.5040v3.

A rank-one projective measurement in the basis obtained from a unitary `U` is
represented by `basisPOVM U`.  The associated disturbed state is written as the
outcome state `qcState`, followed by the unitary that turns the classical outcome
register back into the measured quantum system.  Theorem 2 is proved for arbitrary
local measurement bases, hence in particular for eigenbases of the two marginals.

Theorem 1 needs an additional Schmidt-alignment condition when a marginal has
degenerate eigenvalues.  The companion module `DegenerateCounterexample` gives a
counterexample using the Bell state and mutually unbiased local bases.
-/

namespace QatlibQuantumInformation.Papers.QWalkMIDQD11

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker ENNReal NNReal

open QatlibQuantumInformation.Papers.DiscordUpper12

variable {d dA dB : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]

/-- The computational-basis ket labelled by `i`. -/
def basisKet (i : d) : Ket d where
  vec x := if x = i then 1 else 0
  normalized' := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro x _ hx
      simp [hx]
    · simp

/-- The rank-one projector onto the basis vector `U i`. -/
def basisEffect (U : Matrix.unitaryGroup d ℂ) (i : d) : HermitianMat d ℂ :=
  ⟨U.val * Matrix.single i i 1 * U.valᴴ, by
    simp [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul,
      Matrix.mul_assoc]⟩

/-- The underlying ordinary matrix of a rotated rank-one basis projector. -/
@[simp] theorem basisEffect_mat (U : Matrix.unitaryGroup d ℂ) (i : d) :
    (basisEffect U i).mat = U.val * Matrix.single i i 1 * U.valᴴ := rfl

/-- Pointwise entries of a rotated rank-one basis projector. -/
@[simp] theorem basisEffect_apply (U : Matrix.unitaryGroup d ℂ) (i x y : d) :
    (basisEffect U i) x y = (U.val * Matrix.single i i 1 * U.valᴴ : Matrix d d ℂ) x y := rfl

/-- The rank-one projective POVM obtained by rotating the computational basis by `U`. -/
def basisPOVM (U : Matrix.unitaryGroup d ℂ) : POVM d d where
  mats := basisEffect U
  nonneg i := by
    rw [HermitianMat.zero_le_iff]
    have hpure : (MState.pure (basisKet i)).m = Matrix.single i i 1 := by
      ext x y
      simp only [MState.pure_apply, basisKet, Ket.apply, Matrix.single_apply]
      by_cases hix : i = x <;> by_cases hiy : i = y <;> simp [hix, hiy, eq_comm]
    change (U.val * Matrix.single i i 1 * U.valᴴ).PosSemidef
    rw [← hpure]
    exact (MState.pure (basisKet i)).psd.mul_mul_conjTranspose_same _
  normalized := by
    rw [HermitianMat.ext_iff, HermitianMat.mat_finset_sum]
    change ∑ i : d, U.val * Matrix.single i i 1 * U.valᴴ = 1
    rw [← Matrix.sum_mul, ← Matrix.mul_sum]
    have hsum : ∑ i : d, Matrix.single i i (1 : ℂ) = (1 : Matrix d d ℂ) := by
      ext x y
      simp only [Matrix.sum_apply, Matrix.single_apply, Matrix.one_apply]
      by_cases hxy : x = y
      · subst y
        rw [Finset.sum_eq_single x]
        · simp
        · intro i _ hi
          simp [hi]
        · simp
      · simp only [hxy, ↓reduceIte]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : ¬(i = x ∧ i = y) := by
          intro h
          exact hxy (h.1.symm.trans h.2)
        simp [hne]
    rw [hsum, Matrix.mul_one]
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property

/-- Dephasing on the right subsystem in the rank-one basis determined by `U`.
The classical outcome register of `qcState` is mapped back onto the measured system by `U`. -/
def dephaseRightBasis (ρ : MState (dA × dB)) (U : Matrix.unitaryGroup dB ℂ) :
    MState (dA × dB) :=
  (qcState ρ (basisPOVM U)).uConj (kronUnitary 1 U)

/-- Matrix entries of right-local rank-one basis dephasing. -/
theorem dephaseRightBasis_apply (ρ : MState (dA × dB)) (U : Matrix.unitaryGroup dB ℂ)
    (a₁ a₂ : dA) (b₁ b₂ : dB) :
    (dephaseRightBasis ρ U).m (a₁, b₁) (a₂, b₂) =
      ∑ x : dB, U.val b₁ x * unnormPostMat ρ ((basisPOVM U).mats x) a₁ a₂ *
        star (U.val b₂ x) := by
  change (((1 : Matrix dA dA ℂ) ⊗ₖ U.val) * (qcState ρ (basisPOVM U)).m *
    ((1 : Matrix dA dA ℂ) ⊗ₖ U.val)ᴴ) (a₁, b₁) (a₂, b₂) = _
  simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, qcState_m_apply, mul_assoc]
  rw [Finset.sum_eq_single a₂]
  · simp
  · intro x _ hx
    simp [Ne.symm hx]
  · simp

/-- Local rank-one projective dephasing in the bases determined by `UA` and `UB`. -/
def dephaseBasis (ρ : MState (dA × dB)) (UA : Matrix.unitaryGroup dA ℂ)
    (UB : Matrix.unitaryGroup dB ℂ) : MState (dA × dB) :=
  (dephaseRightBasis (dephaseRightBasis ρ UB).SWAP UA).SWAP

/-- Measurement-induced disturbance for the two specified local measurement bases. -/
def midWith (ρ : MState (dA × dB)) (UA : Matrix.unitaryGroup dA ℂ)
    (UB : Matrix.unitaryGroup dB ℂ) : ℝ :=
  qMutualInfo ρ - qMutualInfo (dephaseBasis ρ UA UB)

/-- Measurement-induced disturbance in eigenbases of the two reduced states. -/
def spectralMID [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB)) : ℝ :=
  midWith ρ ρ.traceRight.M.H.eigenvectorUnitary ρ.traceLeft.M.H.eigenvectorUnitary

/-- Mutual information is invariant under conjugation by a product of local unitaries. -/
theorem qMutualInfo_kronUnitary (ρ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    qMutualInfo (ρ.uConj (kronUnitary UA UB)) = qMutualInfo ρ := by
  have h := quantumDiscord_localUnitary ρ UA UB
  have hJ := h.2.2.2.1
  have hD := h.2.2.2.2
  unfold quantumDiscord at hD
  linarith

/-- A local basis measurement followed by outcome recording gives a lower bound on classical
correlation after restoring the measured quantum register. -/
theorem qMutualInfo_dephaseRightBasis_le_classicalCorr [Nonempty dB]
    (ρ : MState (dA × dB)) (UB : Matrix.unitaryGroup dB ℂ) :
    qMutualInfo (dephaseRightBasis ρ UB) ≤ classicalCorr ρ := by
  have hI : qMutualInfo (dephaseRightBasis ρ UB) =
      qMutualInfo (qcState ρ (basisPOVM UB)) :=
    qMutualInfo_kronUnitary _ _ _
  rw [hI]
  exact qMutualInfo_qcState_le_classicalCorr ρ (basisPOVM UB)

/-- The second local measurement cannot increase mutual information. -/
theorem qMutualInfo_dephaseBasis_le_right (ρ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    qMutualInfo (dephaseBasis ρ UA UB) ≤ qMutualInfo (dephaseRightBasis ρ UB) := by
  unfold dephaseBasis
  have hI : qMutualInfo (dephaseRightBasis (dephaseRightBasis ρ UB).SWAP UA) =
      qMutualInfo (qcState (dephaseRightBasis ρ UB).SWAP (basisPOVM UA)) :=
    qMutualInfo_kronUnitary _ _ _
  rw [qMutualInfo_symm, hI]
  simpa only [qMutualInfo_symm] using
    qMutualInfo_qcState_le (dephaseRightBasis ρ UB).SWAP (basisPOVM UA)

/-- The mutual information left after arbitrary local rank-one basis measurements is at most
the optimized classical correlation. -/
theorem qMutualInfo_dephaseBasis_le_classicalCorr [Nonempty dA] [Nonempty dB]
    (ρ : MState (dA × dB)) (UA : Matrix.unitaryGroup dA ℂ)
    (UB : Matrix.unitaryGroup dB ℂ) :
    qMutualInfo (dephaseBasis ρ UA UB) ≤ classicalCorr ρ :=
  (qMutualInfo_dephaseBasis_le_right ρ UA UB).trans
    (qMutualInfo_dephaseRightBasis_le_classicalCorr ρ UB)

/-- Rao–Srikanth–Chandrashekar–Banerjee, Theorem 2: quantum discord is bounded above by
measurement-induced disturbance.  The proof applies to every pair of local rank-one bases,
including eigenbases of the marginals. -/
theorem theorem2_quantumDiscord_le_midWith [Nonempty dA] [Nonempty dB]
    (ρ : MState (dA × dB)) (UA : Matrix.unitaryGroup dA ℂ)
    (UB : Matrix.unitaryGroup dB ℂ) :
    quantumDiscord ρ ≤ midWith ρ UA UB := by
  have h := qMutualInfo_dephaseBasis_le_classicalCorr ρ UA UB
  unfold midWith quantumDiscord
  linarith

/-- Theorem 2 specialized to eigenbases of the two reduced states. -/
theorem theorem2_quantumDiscord_le_spectralMID [Nonempty dA] [Nonempty dB]
    (ρ : MState (dA × dB)) : quantumDiscord ρ ≤ spectralMID ρ :=
  theorem2_quantumDiscord_le_midWith ρ _ _

end

end QatlibQuantumInformation.Papers.QWalkMIDQD11
