module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Qatlib.Concepts.Information.Entropy.QuantumEntropy.EntropyCalculus
public import QuantumInfo.Entropy.DPI
public import QuantumInfo.Entropy.Relative
public import QuantumInfo.Entropy.SSA
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.Measurements.POVM
public import QuantumInfo.Operators.Unitary
public import QuantumInfo.States.Ensemble
public import QuantumInfo.States.Entanglement
public import QuantumInfo.States.Mixed.MState

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Quantum discord, classical correlation, and the Koashi–Winter trade-off

Formalization of Sections II and III.A–B (Eqs. (1)–(14)) of:
Zhengjun Xi, Xiao-Ming Lu, Xiaoguang Wang, and Yongming Li,
*Necessary and sufficient condition for saturating the upper bound of quantum discord*,
Phys. Rev. A 85, 032109 (2012), arXiv:1111.3837v4.

All results in this module are proved unconditionally from first principles using the
finite-dimensional quantum state, POVM, von Neumann entropy, relative entropy, and
entanglement-of-formation infrastructure from `QuantumInfo` and `Qatlib`.
-/

namespace QatlibQuantumInformation.Papers.DiscordUpper12

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker ENNReal NNReal

section Definitions

variable {d dA dB dC dE X : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype dC] [DecidableEq dC]
variable [Fintype dE] [DecidableEq dE]
variable [Fintype X] [DecidableEq X]

/-- Equivalence `(dA × dB) × dE ≃ dA × dE × dB` reordering tripartite indices so that tracing out
the right factor yields the `AB` marginal. -/
def swapMidRight (dA dE dB : Type) : (dA × dB) × dE ≃ dA × dE × dB where
  toFun x := (x.1.1, x.2, x.1.2)
  invFun y := ((y.1, y.2.2), y.2.1)
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equivalence `(dC × dB) × dE ≃ (dC × dE) × dB` moving the traced-out middle subsystem to the
right factor. -/
def swapRightAssoc (dC dE dB : Type) : (dC × dB) × dE ≃ (dC × dE) × dB where
  toFun x := ((x.1.1, x.2), x.1.2)
  invFun y := ((y.1.1, y.2), y.1.2)
  left_inv _ := rfl
  right_inv _ := rfl

/-- The classical-quantum post-measurement state `(id_A ⊗ Λ.measureDiscard)(ρ^{AB})` obtained by
measuring subsystem `B` with the POVM `Λ` and recording the classical outcome in `X`. -/
def qcState (ρ : MState (dA × dB)) (Λ : POVM X dB) : MState (dA × X) :=
  ((CPTPMap.id (dIn := dA)).prod Λ.measureDiscard) ρ

/-- The unnormalized post-measurement matrix `Tr_B((I_A ⊗ E^B) ρ^{AB})` on subsystem `A`
associated with a POVM effect `E` on subsystem `B`. -/
def unnormPostMat (ρ : MState (dA × dB)) (E : HermitianMat dB ℂ) : Matrix dA dA ℂ :=
  Matrix.traceRight (ρ.m * ((1 : Matrix dA dA ℂ) ⊗ₖ E.mat))

/-- Outcome probability distribution `p_x = Tr(E_x^B ρ^B)` of measuring subsystem `B` of `ρ^{AB}`
with POVM `Λ`. -/
def povmOutcomeProb (ρ : MState (dA × dB)) (Λ : POVM X dB) : ProbDistribution X :=
  Λ.measure ρ.traceLeft

/-- The normalized post-measurement state `ρ_x^A = (1 / p_x) Tr_B((I_A ⊗ E_x^B) ρ^{AB})` when
`p_x > 0`, and the default reduced state `ρ^A` when `p_x = 0`. -/
def postState (ρ : MState (dA × dB)) (Λ : POVM X dB) (x : X) : MState dA :=
  if h : (povmOutcomeProb ρ Λ x : ℝ) = 0 then
    ρ.traceRight
  else
    let p : ℝ := (povmOutcomeProb ρ Λ x : ℝ)
    let E : HermitianMat dB ℂ := Λ.mats x
    have hp_pos : 0 < p := lt_of_le_of_ne (povmOutcomeProb ρ Λ x).zero_le (Ne.symm h)
    have hEsq : E.sqrt.mat * E.sqrt.mat = E.mat := HermitianMat.sqrt_sq (Λ.nonneg x)
    have hEq_conj : unnormPostMat ρ E =
        Matrix.traceRight (((1 : Matrix dA dA ℂ) ⊗ₖ E.sqrt.mat) * ρ.m *
          ((1 : Matrix dA dA ℂ) ⊗ₖ E.sqrt.mat)ᴴ) := by
      ext a₁ a₂
      have hS_H : E.sqrt.matᴴ = E.sqrt.mat := E.sqrt.2
      have hLHS : unnormPostMat ρ E a₁ a₂ =
          ∑ b₁ : dB, ∑ b₂ : dB, ρ.m (a₁, b₁) (a₂, b₂) * E.mat b₂ b₁ := by
        simp only [unnormPostMat, Matrix.traceRight, Matrix.of_apply, Matrix.mul_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single a₂]
        · simp
        · intro a' _ ha; simp [ha]
        · simp
      have hRHS : Matrix.traceRight (((1 : Matrix dA dA ℂ) ⊗ₖ E.sqrt.mat) * ρ.m *
            ((1 : Matrix dA dA ℂ) ⊗ₖ E.sqrt.mat)ᴴ) a₁ a₂ =
          ∑ b₁ : dB, ∑ b₂ : dB, ρ.m (a₁, b₁) (a₂, b₂) * (E.sqrt.mat * E.sqrt.mat) b₂ b₁ := by
        rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one, hS_H]
        simp only [Matrix.traceRight, Matrix.of_apply, Matrix.mul_apply,
          Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
        have hstep : ∀ b : dB,
            (∑ a₂' : dA, ∑ b₂ : dB,
              (∑ a₁' : dA, ∑ b₁ : dB,
                (if a₁ = a₁' then (1 : ℂ) else 0) * E.sqrt.mat b b₁ * ρ.m (a₁', b₁) (a₂', b₂)) *
              ((if a₂' = a₂ then (1 : ℂ) else 0) * E.sqrt.mat b₂ b)) =
            ∑ b₁ : dB, ∑ b₂ : dB,
              ρ.m (a₁, b₁) (a₂, b₂) * (E.sqrt.mat b₂ b * E.sqrt.mat b b₁) := by
          intro b
          rw [Finset.sum_eq_single a₂]
          · simp only [↓reduceIte, one_mul]
            have hinner : ∀ b₂ : dB,
                (∑ a₁' : dA, ∑ b₁ : dB,
                  (if a₁ = a₁' then (1 : ℂ) else 0) * E.sqrt.mat b b₁ * ρ.m (a₁', b₁) (a₂, b₂)) *
                  E.sqrt.mat b₂ b =
                ∑ b₁ : dB, ρ.m (a₁, b₁) (a₂, b₂) * (E.sqrt.mat b₂ b * E.sqrt.mat b b₁) := by
              intro b₂
              rw [Finset.sum_eq_single a₁]
              · simp only [↓reduceIte, one_mul, Finset.sum_mul]
                refine Finset.sum_congr rfl fun b₁ _ => by ring
              · intro a₁' _ ha; simp [Ne.symm ha]
              · simp
            simp_rw [hinner]
            exact Finset.sum_comm
          · intro a₂' _ ha; simp [ha]
          · simp
        simp_rw [hstep]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [← Finset.mul_sum]
      rw [hLHS, hRHS, hEsq]
    have hpsd : (unnormPostMat ρ E).PosSemidef := by
      rw [hEq_conj]
      exact (ρ.psd.mul_mul_conjTranspose_same _).traceRight
    have htrC : (unnormPostMat ρ E).trace = (p : ℂ) := by
      unfold unnormPostMat
      rw [Matrix.traceRight_trace, Matrix.trace_mul_one_kron_right, Matrix.trace_mul_comm]
      have hinner := HermitianMat.inner_eq_trace_rc (𝕜 := ℂ) E ρ.traceLeft.M
      change (E.mat * ρ.traceLeft.M.mat).trace = (⟪E, ρ.traceLeft.M⟫ : ℂ)
      exact hinner.symm
    { M := ⟨(p⁻¹ : ℝ) • unnormPostMat ρ E, by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_smul,
          star_trivial]
        exact congrArg (fun M : Matrix dA dA ℂ => (p⁻¹ : ℝ) • M) hpsd.1⟩
      nonneg := by
        rw [HermitianMat.zero_le_iff]
        exact hpsd.smul (inv_nonneg.mpr hp_pos.le)
      tr := by
        rw [HermitianMat.trace_eq_re_trace]
        change ((p⁻¹ : ℝ) • unnormPostMat ρ E).trace.re = 1
        rw [Matrix.trace_smul, htrC]
        simp only [Complex.real_smul, ← Complex.ofReal_mul, Complex.ofReal_re]
        exact inv_mul_cancel₀ h }

/-- The Holevo-style post-measurement mutual-information functional
`S(A) - ∑_x p_x S(ρ_x^A)` in Eq. (2) of Xi–Lu–Wang–Li (2012). -/
def povmHolevo (ρ : MState (dA × dB)) (Λ : POVM X dB) : ℝ :=
  Sᵥₙ ρ.traceRight - ∑ x : X, (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x)

/-- Classical correlation `J(A|B)` in Eq. (2): supremum of `I(A:X)` over all finite-outcome
POVMs on subsystem `B`. -/
def classicalCorr (ρ : MState (dA × dB)) : ℝ :=
  ⨆ (n : ℕ+), ⨆ (Λ : POVM (Fin n) dB), qMutualInfo (qcState ρ Λ)

/-- Quantum discord `D(A|B) := I(A:B) - J(A|B)` in Eq. (3). -/
def quantumDiscord (ρ : MState (dA × dB)) : ℝ :=
  qMutualInfo ρ - classicalCorr ρ

/-- Classical correlative capacity `J̃(B/A) := S(B) - D(A|B)` in Eq. (8). -/
def classicalCorrCapacity (ρ : MState (dA × dB)) : ℝ :=
  Sᵥₙ ρ.traceLeft - quantumDiscord ρ

/-- Tensor product of two unitary matrices as an element of `Matrix.unitaryGroup (dA × dB) ℂ`. -/
def kronUnitary (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    Matrix.unitaryGroup (dA × dB) ℂ :=
  ⟨UA.val ⊗ₖ UB.val, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
      ← Matrix.mul_kronecker_mul]
    have hA : UA.val * UA.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UA.property
    have hB : UB.val * UB.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp UB.property
    rw [hA, hB, Matrix.one_kronecker_one]⟩

/-- Von Neumann entropy measured in bits (`log₂`). -/
def S_bit (ρ : MState d) : ℝ := Sᵥₙ ρ / Real.log 2

/-- Quantum mutual information measured in bits (`log₂`). -/
def I_bit (ρ : MState (dA × dB)) : ℝ := qMutualInfo ρ / Real.log 2

/-- Classical correlation measured in bits (`log₂`). -/
def J_bit (ρ : MState (dA × dB)) : ℝ := classicalCorr ρ / Real.log 2

/-- Quantum discord measured in bits (`log₂`). -/
def D_bit (ρ : MState (dA × dB)) : ℝ := quantumDiscord ρ / Real.log 2

/-- Entanglement of formation measured in bits (`log₂`). -/
def EoF_bit [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB)) : ℝ :=
  (EoF ρ : ℝ) / Real.log 2

end Definitions

section BlockDiagonalAndHolevo

variable {d dA dB X : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype X] [DecidableEq X]

private lemma unnormPostMat_apply (ρ : MState (dA × dB)) (E : HermitianMat dB ℂ) (a₁ a₂ : dA) :
    unnormPostMat ρ E a₁ a₂ = ∑ b₁ : dB, ∑ b₂ : dB, ρ.m (a₁, b₁) (a₂, b₂) * E.mat b₂ b₁ := by
  simp only [unnormPostMat, Matrix.traceRight, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_eq_single a₂]
  · simp
  · intro a' _ ha; simp [ha]
  · simp

private lemma unnormPostMat_trace (ρ : MState (dA × dB)) (E : HermitianMat dB ℂ) :
    (unnormPostMat ρ E).trace = (⟪E, ρ.traceLeft.M⟫ : ℂ) := by
  unfold unnormPostMat
  rw [Matrix.traceRight_trace, Matrix.trace_mul_one_kron_right, Matrix.trace_mul_comm]
  exact (HermitianMat.inner_eq_trace_rc (𝕜 := ℂ) E ρ.traceLeft.M).symm

omit [DecidableEq X] in
private lemma unnormPostMat_povm_trace (ρ : MState (dA × dB)) (Λ : POVM X dB) (x : X) :
    (unnormPostMat ρ (Λ.mats x)).trace = ((povmOutcomeProb ρ Λ x : ℝ) : ℂ) := by
  rw [unnormPostMat_trace]
  rfl

private lemma qcState_m_apply (ρ : MState (dA × dB)) (Λ : POVM X dB)
    (a₁ a₂ : dA) (x₁ x₂ : X) :
    (qcState ρ Λ).m (a₁, x₁) (a₂, x₂) =
      if x₁ = x₂ then unnormPostMat ρ (Λ.mats x₁) a₁ a₂ else 0 := by
  have hmeas : ∀ (b₁ b₂ : dB),
      Λ.measureDiscard.map (Matrix.single b₁ b₂ (1 : ℂ)) x₁ x₂ =
        if x₁ = x₂ then (Λ.mats x₁).mat b₂ b₁ else 0 := by
    intro b₁ b₂
    have hcomp : Λ.measureDiscard.map (Matrix.single b₁ b₂ (1 : ℂ)) =
        Matrix.traceLeft (Λ.measurementMap.map (Matrix.single b₁ b₂ (1 : ℂ))) := rfl
    rw [hcomp, Λ.measurementMap_apply_matrix]
    simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.sum_apply, Matrix.kroneckerMap_apply,
      Matrix.single_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, mul_ite, mul_one, mul_zero]
      have hsingle : ∀ b : dB,
          (∑ x : X, if x = x₁ ∧ x = x₁ then
            (((Λ.mats x) ^ (1 / 2 : ℝ)).mat * Matrix.single b₁ b₂ (1 : ℂ) *
              ((Λ.mats x) ^ (1 / 2 : ℝ)).mat) b b else 0) =
          (((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat * Matrix.single b₁ b₂ (1 : ℂ) *
            ((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat) b b := by
        intro b
        rw [Finset.sum_eq_single x₁]
        · simp
        · intro y _ hy; simp [hy]
        · simp
      simp_rw [hsingle]
      change Matrix.trace
        (((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat * Matrix.single b₁ b₂ (1 : ℂ) *
          ((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat) = (Λ.mats x₁).mat b₂ b₁
      rw [Matrix.trace_mul_cycle]
      have hsq : ((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat * ((Λ.mats x₁) ^ (1 / 2 : ℝ)).mat =
          (Λ.mats x₁).mat := HermitianMat.pow_half_mul (Λ.nonneg x₁)
      rw [hsq]
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.single_apply,
        mul_ite, mul_one, mul_zero]
      rw [Finset.sum_eq_single b₂]
      · simp
      · intro y _ hy; simp [Ne.symm hy]
      · simp
    · simp only [hx, ↓reduceIte]
      refine Finset.sum_eq_zero fun b _ => Finset.sum_eq_zero fun x _ => ?_
      have hne : ¬ (x = x₁ ∧ x = x₂) := fun ⟨h1, h2⟩ => hx (h1.symm.trans h2)
      simp [hne]
  rw [qcState, CPTPMap.mat_coe_eq_apply_mat]
  change ((CPTPMap.id (dIn := dA)).map.kron Λ.measureDiscard.map) ρ.m (a₁, x₁) (a₂, x₂) = _
  rw [MatrixMap.kron_def]
  simp only [CPTPMap.id_map, LinearMap.id_apply, hmeas]
  simp only [Matrix.single_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_irrel,
    Finset.sum_const_zero]
  rw [Finset.sum_eq_single a₁]
  · rw [Finset.sum_eq_single a₂]
    · simp only [and_self, ↓reduceIte]
      by_cases hx : x₁ = x₂
      · simp only [hx, ↓reduceIte, unnormPostMat_apply]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => mul_comm _ _
      · simp [hx]
    · intro y _ hy; simp [hy]
    · simp
  · intro y _ hy; simp [hy]
  · simp

private lemma unnormPostMat_posSemidef (ρ : MState (dA × dB)) (Λ : POVM X dB) (x : X) :
    (unnormPostMat ρ (Λ.mats x)).PosSemidef := by
  have hsub : unnormPostMat ρ (Λ.mats x) =
      (qcState ρ Λ).m.submatrix (fun a => (a, x)) (fun a => (a, x)) := by
    ext a₁ a₂
    simp [Matrix.submatrix_apply, qcState_m_apply]
  rw [hsub]
  exact (qcState ρ Λ).psd.submatrix (fun a => (a, x))

private lemma unnormPostMat_eq_zero_of_prob_zero (ρ : MState (dA × dB)) (Λ : POVM X dB) (x : X)
    (h0 : (povmOutcomeProb ρ Λ x : ℝ) = 0) :
    unnormPostMat ρ (Λ.mats x) = 0 := by
  have hpsd := unnormPostMat_posSemidef ρ Λ x
  have htr : (unnormPostMat ρ (Λ.mats x)).trace = 0 := by
    rw [unnormPostMat_povm_trace, h0, Complex.ofReal_zero]
  have heig0 : ∀ i : dA, hpsd.1.eigenvalues i = 0 := by
    have hsum : ∑ i : dA, hpsd.1.eigenvalues i = 0 := by
      have h1 := hpsd.1.trace_eq_sum_eigenvalues
      rw [htr] at h1
      have h2 : ((∑ i : dA, hpsd.1.eigenvalues i : ℝ) : ℂ) = 0 := by
        simpa [Complex.ofReal_sum] using h1.symm
      exact Complex.ofReal_eq_zero.mp h2
    intro i
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hpsd.eigenvalues_nonneg j).mp hsum i
      (Finset.mem_univ i)
  exact hpsd.1.eigenvalues_eq_zero_iff.mp (funext heig0)

private lemma smul_postState_eq_unnormPostMat (ρ : MState (dA × dB)) (Λ : POVM X dB) (x : X) :
    ((povmOutcomeProb ρ Λ x : ℝ) : ℂ) • (postState ρ Λ x).m = unnormPostMat ρ (Λ.mats x) := by
  by_cases h : (povmOutcomeProb ρ Λ x : ℝ) = 0
  · rw [h, Complex.ofReal_zero, zero_smul, unnormPostMat_eq_zero_of_prob_zero ρ Λ x h]
  · simp only [postState, h, ↓reduceDIte, MState.m, HermitianMat.mat_mk]
    ext a₁ a₂
    simp only [Matrix.smul_apply, smul_eq_mul, Complex.real_smul]
    rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ h, Complex.ofReal_one, one_mul]

private lemma qcState_traceRight (ρ : MState (dA × dB)) (Λ : POVM X dB) :
    (qcState ρ Λ).traceRight = ρ.traceRight := by
  apply MState.ext_m
  ext a₁ a₂
  simp only [MState.traceRight, MState.m, HermitianMat.traceRight, Matrix.traceRight,
    HermitianMat.mat_mk, Matrix.of_apply]
  change ∑ x : X, (qcState ρ Λ).m (a₁, x) (a₂, x) = ∑ b : dB, ρ.m (a₁, b) (a₂, b)
  have hterm : ∀ x : X, (qcState ρ Λ).m (a₁, x) (a₂, x) =
      ∑ b₁ : dB, ∑ b₂ : dB, ρ.m (a₁, b₁) (a₂, b₂) * (Λ.mats x).mat b₂ b₁ := by
    intro x
    rw [qcState_m_apply]
    simp only [↓reduceIte, unnormPostMat_apply]
  simp_rw [hterm]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext b₁
    rw [Finset.sum_comm]
  have hsum : ∀ b₁ b₂ : dB,
      ∑ x : X, ρ.m (a₁, b₁) (a₂, b₂) * (Λ.mats x).mat b₂ b₁ =
        ρ.m (a₁, b₁) (a₂, b₂) * (1 : Matrix dB dB ℂ) b₂ b₁ := by
    intro b₁ b₂
    rw [← Finset.mul_sum]
    congr 1
    have h1 := congrArg (fun M : HermitianMat dB ℂ => M.mat b₂ b₁) Λ.normalized
    rw [HermitianMat.mat_finset_sum] at h1
    simpa [Matrix.sum_apply] using h1
  simp_rw [hsum, Matrix.one_apply, mul_ite, mul_one, mul_zero]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_eq_single b₁]
  · simp
  · intro b₂ _ hb; simp [hb]
  · simp

private lemma qcState_traceLeft (ρ : MState (dA × dB)) (Λ : POVM X dB) :
    (qcState ρ Λ).traceLeft = MState.ofClassical (povmOutcomeProb ρ Λ) := by
  apply MState.ext_m
  ext x₁ x₂
  simp only [MState.traceLeft, MState.m, HermitianMat.traceLeft, Matrix.traceLeft,
    HermitianMat.mat_mk, Matrix.of_apply, MState.coe_ofClassical, HermitianMat.diagonal_mat,
    Matrix.diagonal_apply]
  change ∑ a : dA, (qcState ρ Λ).m (a, x₁) (a, x₂) = _
  simp_rw [qcState_m_apply]
  by_cases hx : x₁ = x₂
  · subst hx
    simp only [↓reduceIte]
    exact unnormPostMat_povm_trace ρ Λ x₁
  · simp [hx]

private lemma Sᵥₙ_uConj (ρ : MState d) (U : Matrix.unitaryGroup d ℂ) :
    Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ :=
  congrArg Hₛ (MState.uConj_spectrum_eq ρ U)

private def cqMixState (p : ProbDistribution X) (σ : X → MState dA) : MState (dA × X) where
  M := ⟨Matrix.blockDiagonal (fun x => ((p x : ℝ) : ℂ) • (σ x).m), by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.blockDiagonal_conjTranspose]
    congr 1
    funext x
    rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (σ x).Hermitian]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    change (Matrix.blockDiagonal (fun x => ((p x : ℝ) : ℂ) • (σ x).m)).PosSemidef
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun v => ?_⟩
    · change (Matrix.blockDiagonal (fun x => ((p x : ℝ) : ℂ) • (σ x).m))ᴴ = _
      rw [Matrix.blockDiagonal_conjTranspose]
      congr 1; funext x
      rw [Matrix.conjTranspose_smul, Complex.star_def, Complex.conj_ofReal, (σ x).Hermitian]
    · have hsum : star v ⬝ᵥ (Matrix.blockDiagonal (fun x => ((p x : ℝ) : ℂ) • (σ x).m) *ᵥ v) =
          ∑ x : X, ((p x : ℝ) : ℂ) *
            (star (fun a : dA => v (a, x)) ⬝ᵥ ((σ x).m *ᵥ (fun a : dA => v (a, x)))) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₂ _ => ?_
        rw [Finset.sum_eq_single x]
        · simp only [Matrix.blockDiagonal_apply_eq, Matrix.smul_apply, smul_eq_mul]
          ring
        · intro y _ hy; simp [Matrix.blockDiagonal_apply_ne _ _ _ hy.symm]
        · simp
      rw [hsum]
      refine Finset.sum_nonneg fun x _ => ?_
      have h1 : (0 : ℂ) ≤ ((p x : ℝ) : ℂ) := by exact_mod_cast (p x).zero_le
      have h2 := (Matrix.posSemidef_iff_dotProduct_mulVec.mp (σ x).psd).2 (fun a => v (a, x))
      exact mul_nonneg h1 h2
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (Matrix.blockDiagonal (fun x => ((p x : ℝ) : ℂ) • (σ x).m)).trace.re = 1
    rw [Matrix.trace_blockDiagonal]
    simp only [Matrix.trace_smul, MState.tr', smul_eq_mul, mul_one, Complex.re_sum,
      Complex.ofReal_re]
    exact p.normalized

private lemma Sᵥₙ_cqMixState (p : ProbDistribution X) (σ : X → MState dA) :
    Sᵥₙ (cqMixState p σ) = Hₛ p + ∑ x : X, (p x : ℝ) * Sᵥₙ (σ x) := by
  let Umat : Matrix (dA × X) (dA × X) ℂ :=
    Matrix.blockDiagonal (fun x => ((σ x).M.H.eigenvectorUnitary.val)ᴴ)
  have hUmem : Umat ∈ Matrix.unitaryGroup (dA × X) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    simp only [Umat, Matrix.blockDiagonal_conjTranspose, Matrix.conjTranspose_conjTranspose,
      ← Matrix.blockDiagonal_mul]
    have h1 : (fun x : X => ((σ x).M.H.eigenvectorUnitary.val)ᴴ *
        (σ x).M.H.eigenvectorUnitary.val) = (1 : X → Matrix dA dA ℂ) := by
      funext x
      simpa [Matrix.star_eq_conjTranspose] using
        Matrix.mem_unitaryGroup_iff'.mp (σ x).M.H.eigenvectorUnitary.property
    rw [h1, Matrix.blockDiagonal_one]
  let U : Matrix.unitaryGroup (dA × X) ℂ := ⟨Umat, hUmem⟩
  let q : ProbDistribution (dA × X) := ProbDistribution.mk'
    (f := fun kx : dA × X => (p kx.2 : ℝ) * ((σ kx.2).spectrum kx.1 : ℝ))
    (h₁ := fun kx => mul_nonneg (p kx.2).zero_le ((σ kx.2).spectrum kx.1).zero_le)
    (hN := by
      rw [Fintype.sum_prod_type, Finset.sum_comm]
      calc
        ∑ x : X, ∑ k : dA, (p x : ℝ) * ((σ x).spectrum k : ℝ)
            = ∑ x : X, (p x : ℝ) * ∑ k : dA, ((σ x).spectrum k : ℝ) :=
              Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
        _ = ∑ x : X, (p x : ℝ) := by
              refine Finset.sum_congr rfl fun x _ => ?_
              rw [(σ x).spectrum.normalized, mul_one]
        _ = 1 := p.normalized)
  have hdiag : (cqMixState p σ).uConj U = MState.ofClassical q := by
    apply MState.ext_m
    have hconj : ((cqMixState p σ).uConj U).m =
        Matrix.blockDiagonal (fun x => ((p x : ℝ) : ℂ) •
          Matrix.diagonal (fun k : dA => (((σ x).M.H.eigenvalues k : ℝ) : ℂ))) := by
      change Umat * Matrix.blockDiagonal (fun x => ((p x : ℝ) : ℂ) • (σ x).m) * Umatᴴ = _
      simp only [Umat, Matrix.blockDiagonal_conjTranspose, Matrix.conjTranspose_conjTranspose,
        ← Matrix.blockDiagonal_mul]
      congr 1
      funext x
      rw [Matrix.mul_smul, Matrix.smul_mul]
      congr 1
      have hspec := (σ x).M.H.conjStarAlgAut_star_eigenvectorUnitary
      simpa [Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
        Function.comp_def] using hspec
    rw [hconj]
    ext ⟨k₁, x₁⟩ ⟨k₂, x₂⟩
    simp only [MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat, Matrix.diagonal_apply,
      Matrix.blockDiagonal_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, Matrix.diagonal_apply,
        Prod.mk.injEq, and_true]
      by_cases hk : k₁ = k₂
      · subst hk
        simp only [↓reduceIte]
        change ((p x₁ : ℝ) : ℂ) * (((σ x₁).M.H.eigenvalues k₁ : ℝ) : ℂ) =
          (((p x₁ : ℝ) * ((σ x₁).M.H.eigenvalues k₁) : ℝ) : ℂ)
        rw [Complex.ofReal_mul]
      · simp [hk]
    · simp [hx]
  have hS : Sᵥₙ (cqMixState p σ) = Hₛ q := by
    rw [← Sᵥₙ_uConj (cqMixState p σ) U, hdiag, Sᵥₙ_ofClassical]
  rw [hS]
  change ∑ kx : dA × X, Real.negMulLog (q kx : ℝ) =
      (∑ x : X, Real.negMulLog (p x : ℝ)) +
        ∑ x : X, (p x : ℝ) * ∑ k : dA, Real.negMulLog ((σ x).spectrum k : ℝ)
  rw [Fintype.sum_prod_type, Finset.sum_comm]
  have hsplit : ∀ x : X,
      ∑ k : dA, Real.negMulLog ((p x : ℝ) * ((σ x).spectrum k : ℝ)) =
        Real.negMulLog (p x : ℝ) +
          (p x : ℝ) * ∑ k : dA, Real.negMulLog ((σ x).spectrum k : ℝ) := by
    intro x
    simp_rw [Real.negMulLog_mul, Finset.sum_add_distrib]
    have h1 : ∑ k : dA, ((σ x).spectrum k : ℝ) * Real.negMulLog (p x : ℝ) =
        Real.negMulLog (p x : ℝ) := by
      rw [← Finset.sum_mul, (σ x).spectrum.normalized, one_mul]
    have h2 : ∑ k : dA, (p x : ℝ) * Real.negMulLog ((σ x).spectrum k : ℝ) =
        (p x : ℝ) * ∑ k : dA, Real.negMulLog ((σ x).spectrum k : ℝ) :=
      (Finset.mul_sum _ _ _).symm
    rw [h1, h2]
  calc
    ∑ x : X, ∑ k : dA, Real.negMulLog (q (k, x) : ℝ)
        = ∑ x : X, (Real.negMulLog (p x : ℝ) +
            (p x : ℝ) * ∑ k : dA, Real.negMulLog ((σ x).spectrum k : ℝ)) :=
          Finset.sum_congr rfl fun x _ => hsplit x
    _ = (∑ x : X, Real.negMulLog (p x : ℝ)) +
          ∑ x : X, (p x : ℝ) * ∑ k : dA, Real.negMulLog ((σ x).spectrum k : ℝ) :=
        Finset.sum_add_distrib

/-- Eq. (2) Holevo identity: for every bipartite state `ρ^{AB}` and finite POVM `Λ` on `B`,
the quantum mutual information of the classical-quantum state `qcState ρ Λ` equals
`S(A) - ∑_x p_x S(ρ_x^A)`. -/
theorem qMutualInfo_qcState_eq_povmHolevo (ρ : MState (dA × dB)) (Λ : POVM X dB) :
    qMutualInfo (qcState ρ Λ) = povmHolevo ρ Λ := by
  have heq : qcState ρ Λ = cqMixState (povmOutcomeProb ρ Λ) (postState ρ Λ) := by
    apply MState.ext_m
    ext ⟨a₁, x₁⟩ ⟨a₂, x₂⟩
    rw [qcState_m_apply]
    change _ = Matrix.blockDiagonal
      (fun x => ((povmOutcomeProb ρ Λ x : ℝ) : ℂ) • (postState ρ Λ x).m) (a₁, x₁) (a₂, x₂)
    rw [Matrix.blockDiagonal_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte]
      exact (congrFun (congrFun (smul_postState_eq_unnormPostMat ρ Λ x₁) a₁) a₂).symm
    · simp [hx]
  unfold qMutualInfo povmHolevo
  rw [qcState_traceLeft, qcState_traceRight, Sᵥₙ_ofClassical, heq, Sᵥₙ_cqMixState]
  ring

/-- Concavity of von Neumann entropy: `∑_x p_x S(σ_x) ≤ S(∑_x p_x σ_x)` for any finite
mixed-state ensemble. -/
theorem Sᵥₙ_concave (e : MEnsemble dA X) :
    ∑ x : X, (e.distr x : ℝ) * Sᵥₙ (e.states x) ≤ Sᵥₙ (Ensemble.mix e) := by
  let ω := cqMixState e.distr e.states
  have htrR : ω.traceRight = Ensemble.mix e := by
    apply MState.ext_m
    rw [Ensemble.mix_of]
    ext a₁ a₂
    simp only [ω, cqMixState, MState.traceRight, MState.m, HermitianMat.traceRight,
      Matrix.traceRight, HermitianMat.mat_mk, Matrix.of_apply, Matrix.sum_apply,
      Matrix.smul_apply, Matrix.blockDiagonal_apply_eq]
    refine Finset.sum_congr rfl fun x _ => ?_
    rfl
  have htrL : ω.traceLeft = MState.ofClassical e.distr := by
    apply MState.ext_m
    ext x₁ x₂
    simp only [ω, cqMixState, MState.traceLeft, MState.m, HermitianMat.traceLeft,
      Matrix.traceLeft, HermitianMat.mat_mk, Matrix.of_apply, MState.coe_ofClassical,
      HermitianMat.diagonal_mat, Matrix.diagonal_apply, Matrix.blockDiagonal_apply]
    by_cases hx : x₁ = x₂
    · subst hx
      simp only [↓reduceIte, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
      change ((e.distr x₁ : ℝ) : ℂ) * ∑ a : dA, (e.states x₁).m a a = ((e.distr x₁ : ℝ) : ℂ)
      have htr : ∑ a : dA, (e.states x₁).m a a = 1 := (e.states x₁).tr'
      rw [htr, mul_one]
    · simp [hx]
  have hsub := Sᵥₙ_subadditivity ω
  rw [htrR, htrL, Sᵥₙ_ofClassical, Sᵥₙ_cqMixState] at hsub
  linarith

private lemma qRelativeEnt_eq_zero_iff (ρ σ : MState d) :
    qRelativeEnt ρ σ = 0 ↔ ρ = σ := by
  have hbridge := Qatlib.Concepts.QuantumEntropy.EntropyCalculus.relative_entropy_density_bridge.1
    d (Qatlib.Concepts.QuantumEntropy.EntropyCalculus.localState ρ)
    (Qatlib.Concepts.QuantumEntropy.EntropyCalculus.localState σ)
  have hiff := hbridge.2.2.2
  simp only [Qatlib.Concepts.QuantumEntropy.EntropyCalculus.relative,
    Qatlib.Concepts.QuantumEntropy.EntropyCalculus.state_localState] at hiff
  constructor
  · intro h0
    have hloc := hiff.mp h0
    exact MState.ext_m (by simpa using congrArg Subtype.val hloc)
  · intro hEq
    subst hEq
    exact qRelEntropy_self ρ

/-- Quantum mutual information is nonnegative and vanishes iff the state is a product state;
equivalently, Eq. (14) of Xi–Lu–Wang–Li (2012): `S(AB) = S(A) + S(B) ↔ ρ^{AB} = ρ^A ⊗ ρ^B`. -/
theorem qMutualInfo_eq_zero_iff_prod (ρ : MState (dA × dB)) :
    0 ≤ qMutualInfo ρ ∧
      (qMutualInfo ρ = 0 ↔ ρ = ρ.traceRight ⊗ᴹ ρ.traceLeft) ∧
      (Sᵥₙ ρ = Sᵥₙ ρ.traceRight + Sᵥₙ ρ.traceLeft ↔ ρ = ρ.traceRight ⊗ᴹ ρ.traceLeft) := by
  have hnn : 0 ≤ qMutualInfo ρ := by
    unfold qMutualInfo
    linarith [Sᵥₙ_subadditivity ρ]
  have hI0 : qMutualInfo ρ = 0 ↔ ρ = ρ.traceRight ⊗ᴹ ρ.traceLeft := by
    constructor
    · intro h0
      have hrel := qMutualInfo_as_qRelativeEnt ρ
      rw [h0] at hrel
      have hD0 : qRelativeEnt ρ (ρ.traceRight ⊗ᴹ ρ.traceLeft) = 0 :=
        EReal.coe_ennreal_eq_zero.mp (by simpa using hrel.symm)
      exact (qRelativeEnt_eq_zero_iff ρ (ρ.traceRight ⊗ᴹ ρ.traceLeft)).mp hD0
    · intro hprod
      have hrel := qMutualInfo_as_qRelativeEnt ρ
      rw [← hprod, qRelEntropy_self] at hrel
      exact EReal.coe_eq_zero.mp (by simpa using hrel)
  refine ⟨hnn, hI0, ?_⟩
  constructor
  · intro hadd
    apply hI0.mp
    unfold qMutualInfo
    linarith
  · intro hprod
    have h0 := hI0.mpr hprod
    unfold qMutualInfo at h0
    linarith

private lemma qMutualInfo_qcState_le (ρ : MState (dA × dB)) (Λ : POVM X dB) :
    qMutualInfo (qcState ρ Λ) ≤ qMutualInfo ρ := by
  let Φ : CPTPMap (dA × dB) (dA × X) := (CPTPMap.id (dIn := dA)).prod Λ.measureDiscard
  have hdpi := sandwichedRenyiEntropy_DPI_eq_one ρ (ρ.traceRight ⊗ᴹ ρ.traceLeft) Φ
  have hprod : Φ (ρ.traceRight ⊗ᴹ ρ.traceLeft) =
      (qcState ρ Λ).traceRight ⊗ᴹ (qcState ρ Λ).traceLeft := by
    simp only [Φ, CPTPMap.prod_apply_prod, CPTPMap.id_MState, POVM.measureDiscard_apply,
      qcState_traceRight, qcState_traceLeft, povmOutcomeProb]
  rw [hprod] at hdpi
  have h1 := qMutualInfo_as_qRelativeEnt (qcState ρ Λ)
  have h2 := qMutualInfo_as_qRelativeEnt ρ
  have hleE : ((qMutualInfo (qcState ρ Λ) : ℝ) : EReal) ≤ ((qMutualInfo ρ : ℝ) : EReal) := by
    rw [h1, h2]
    exact EReal.coe_ennreal_le_coe_ennreal_iff.mpr hdpi
  exact EReal.coe_le_coe_iff.mp hleE

private lemma qMutualInfo_qcState_le_entropy_left (ρ : MState (dA × dB)) (Λ : POVM X dB) :
    qMutualInfo (qcState ρ Λ) ≤ Sᵥₙ ρ.traceRight := by
  rw [qMutualInfo_qcState_eq_povmHolevo]
  unfold povmHolevo
  have hsum : 0 ≤ ∑ x : X, (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (povmOutcomeProb ρ Λ x).zero_le (Sᵥₙ_nonneg _)
  linarith

private def trivialPOVM (dB : Type) [Fintype dB] [DecidableEq dB] : POVM (Fin 1) dB where
  mats _ := 1
  nonneg _ := HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
  normalized := by simp

private lemma classicalCorr_bddAbove_inner (ρ : MState (dA × dB)) (n : ℕ+) :
    BddAbove (Set.range fun Λ : POVM (Fin n) dB => qMutualInfo (qcState ρ Λ)) :=
  ⟨qMutualInfo ρ, by rintro _ ⟨Λ, rfl⟩; exact qMutualInfo_qcState_le ρ Λ⟩

private lemma povm_nonempty (n : ℕ+) (dB : Type) [Fintype dB] [DecidableEq dB] :
    Nonempty (POVM (Fin n) dB) :=
  ⟨{ mats := fun i => if i.val = 0 then 1 else 0
     nonneg := fun i => by
       split_ifs
       · exact HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
       · exact le_rfl
     normalized := by
       rw [Finset.sum_eq_single (⟨0, n.pos⟩ : Fin n)]
       · simp
       · intro b _ hb
         have hb0 : b.val ≠ 0 := fun h => hb (Fin.ext h)
         simp [hb0]
       · simp }⟩

private lemma classicalCorr_bddAbove_outer (ρ : MState (dA × dB)) :
    BddAbove (Set.range fun n : ℕ+ => ⨆ Λ : POVM (Fin n) dB, qMutualInfo (qcState ρ Λ)) := by
  refine ⟨qMutualInfo ρ, ?_⟩
  rintro _ ⟨n, rfl⟩
  have _ : Nonempty (POVM (Fin n) dB) := povm_nonempty n dB
  exact ciSup_le fun Λ => qMutualInfo_qcState_le ρ Λ

private lemma qMutualInfo_qcState_le_classicalCorr (ρ : MState (dA × dB))
    [Nonempty X] (Λ : POVM X dB) :
    qMutualInfo (qcState ρ Λ) ≤ classicalCorr ρ := by
  let n : ℕ+ := ⟨Fintype.card X, Fintype.card_pos⟩
  let e : Fin n ≃ X := (Fintype.equivFin X).symm
  let Λ' : POVM (Fin n) dB :=
    { mats := fun i => Λ.mats (e i)
      nonneg := fun i => Λ.nonneg (e i)
      normalized := by
        rw [Equiv.sum_comp e (fun x => Λ.mats x)]
        exact Λ.normalized }
  have hI : qMutualInfo (qcState ρ Λ') = qMutualInfo (qcState ρ Λ) := by
    rw [qMutualInfo_qcState_eq_povmHolevo, qMutualInfo_qcState_eq_povmHolevo]
    unfold povmHolevo
    congr 1
    rw [← Equiv.sum_comp e (fun x => (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x))]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hp : (povmOutcomeProb ρ Λ' i : ℝ) = (povmOutcomeProb ρ Λ (e i) : ℝ) := rfl
    have hps : postState ρ Λ' i = postState ρ Λ (e i) := by
      apply MState.ext_m
      by_cases h0 : (povmOutcomeProb ρ Λ (e i) : ℝ) = 0
      · have h0' : (povmOutcomeProb ρ Λ' i : ℝ) = 0 := by rwa [hp]
        simp [postState, h0, h0']
      · simp [postState, h0, hp, Λ']
    rw [hp, hps]
  rw [← hI]
  exact le_trans (le_ciSup (classicalCorr_bddAbove_inner ρ n) Λ')
    (le_ciSup (classicalCorr_bddAbove_outer ρ) n)

private lemma classicalCorr_le_of_forall (ρ : MState (dA × dB)) {c : ℝ}
    (hc : ∀ (n : ℕ+) (Λ : POVM (Fin n) dB), qMutualInfo (qcState ρ Λ) ≤ c) :
    classicalCorr ρ ≤ c := by
  refine ciSup_le fun n => ?_
  have _ : Nonempty (POVM (Fin n) dB) := povm_nonempty n dB
  exact ciSup_le fun Λ => hc n Λ

/-- Sec. II fundamental inequalities: classical correlation is bounded between `0` and
`min(I(A:B), S(A))`, and quantum discord `D(A|B) = I(A:B) - J(A|B)` is always nonnegative. -/
theorem quantumDiscord_nonneg (ρ : MState (dA × dB)) :
    0 ≤ classicalCorr ρ ∧
      classicalCorr ρ ≤ qMutualInfo ρ ∧
      classicalCorr ρ ≤ Sᵥₙ ρ.traceRight ∧
      0 ≤ quantumDiscord ρ := by
  have hJ_nn : 0 ≤ classicalCorr ρ := by
    have htriv := qMutualInfo_qcState_le_classicalCorr ρ (trivialPOVM dB)
    exact le_trans (qMutualInfo_eq_zero_iff_prod (qcState ρ (trivialPOVM dB))).1 htriv
  have hJ_le_I : classicalCorr ρ ≤ qMutualInfo ρ :=
    classicalCorr_le_of_forall ρ fun _ Λ => qMutualInfo_qcState_le ρ Λ
  have hJ_le_SA : classicalCorr ρ ≤ Sᵥₙ ρ.traceRight :=
    classicalCorr_le_of_forall ρ fun _ Λ => qMutualInfo_qcState_le_entropy_left ρ Λ
  refine ⟨hJ_nn, hJ_le_I, hJ_le_SA, ?_⟩
  unfold quantumDiscord
  linarith

end BlockDiagonalAndHolevo

section ProductInvarianceAndPure

variable {d dA dB dA' dB' : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype dA'] [DecidableEq dA']
variable [Fintype dB'] [DecidableEq dB']

private def rankOneProj (v : d → ℂ) (hv : ∑ i : d, ‖v i‖ ^ 2 = 1) : HermitianMat d ℂ :=
  (MState.pure ⟨v, hv⟩).M

private lemma rankOneProj_bounds (v : d → ℂ) (hv : ∑ i : d, ‖v i‖ ^ 2 = 1) :
    0 ≤ rankOneProj v hv ∧ rankOneProj v hv ≤ 1 :=
  ⟨(MState.pure ⟨v, hv⟩).nonneg, (MState.pure ⟨v, hv⟩).le_one⟩

private def binaryPOVM (E : HermitianMat dB ℂ) (h0 : 0 ≤ E) (h1 : E ≤ 1) : POVM (Fin 2) dB where
  mats i := if i = 0 then E else 1 - E
  nonneg i := by
    by_cases hi : i = 0
    · simp [hi, h0]
    · simp only [hi, ↓reduceIte]
      exact sub_nonneg.mpr h1
  normalized := by
    rw [Fin.sum_univ_two]
    simp

/-- Eq. (13) of Xi–Lu–Wang–Li (2012): classical correlation `J(A|B)` vanishes if and only if
`ρ^{AB}` is a product state `ρ^A ⊗ ρ^B`. -/
theorem classicalCorr_eq_zero_iff_prod (ρ : MState (dA × dB)) :
    classicalCorr ρ = 0 ↔ ρ = ρ.traceRight ⊗ᴹ ρ.traceLeft := by
  constructor
  · intro hJ0
    have hE_eq : ∀ (E : HermitianMat dB ℂ), 0 ≤ E → E ≤ 1 →
        ∀ a₁ a₂ : dA,
          unnormPostMat ρ E a₁ a₂ = (⟪E, ρ.traceLeft.M⟫ : ℂ) * ρ.traceRight.m a₁ a₂ := by
      intro E h0 h1 a₁ a₂
      let Λ := binaryPOVM E h0 h1
      have hI_le : qMutualInfo (qcState ρ Λ) ≤ 0 := by
        rw [← hJ0]
        exact qMutualInfo_qcState_le_classicalCorr ρ Λ
      have hI_nn := (qMutualInfo_eq_zero_iff_prod (qcState ρ Λ)).1
      have hI0 : qMutualInfo (qcState ρ Λ) = 0 := le_antisymm hI_le hI_nn
      have hprod := (qMutualInfo_eq_zero_iff_prod (qcState ρ Λ)).2.1.mp hI0
      have hentry := congrArg (fun σ : MState (dA × Fin 2) => σ.m (a₁, 0) (a₂, 0)) hprod
      rw [qcState_m_apply] at hentry
      simp only [↓reduceIte] at hentry
      rw [qcState_traceRight, qcState_traceLeft] at hentry
      have hΛ0 : Λ.mats 0 = E := by simp [Λ, binaryPOVM]
      rw [hΛ0] at hentry
      have hrhs : ((ρ.traceRight ⊗ᴹ MState.ofClassical (povmOutcomeProb ρ Λ)).m) (a₁, 0) (a₂, 0) =
          (⟪E, ρ.traceLeft.M⟫ : ℂ) * ρ.traceRight.m a₁ a₂ := by
        change ρ.traceRight.m a₁ a₂ * (MState.ofClassical (povmOutcomeProb ρ Λ)).m 0 0 = _
        simp only [MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat,
          Matrix.diagonal_apply_eq, povmOutcomeProb, POVM.measure, ProbDistribution.mk',
          ProbDistribution.funlike_apply, hΛ0]
        exact mul_comm _ _
      exact hentry.trans hrhs
    have hproj_eq : ∀ (v : dB → ℂ), (∑ b : dB, ‖v b‖ ^ 2 = 1) →
        ∀ a₁ a₂ : dA,
          ∑ b₁ : dB, ∑ b₂ : dB, ρ.m (a₁, b₁) (a₂, b₂) * (v b₂ * star (v b₁)) =
            (∑ b₁ : dB, ∑ b₂ : dB, ρ.traceLeft.m b₁ b₂ * (v b₂ * star (v b₁))) *
              ρ.traceRight.m a₁ a₂ := by
      intro v hv a₁ a₂
      have h := hE_eq (rankOneProj v hv) (rankOneProj_bounds v hv).1 (rankOneProj_bounds v hv).2 a₁ a₂
      have htr : (⟪rankOneProj v hv, ρ.traceLeft.M⟫ : ℂ) =
          ∑ b₁ : dB, ∑ b₂ : dB, ρ.traceLeft.m b₁ b₂ * (v b₂ * star (v b₁)) := by
        have h1 := HermitianMat.inner_eq_trace_rc (𝕜 := ℂ) (rankOneProj v hv) ρ.traceLeft.M
        have h1' : (⟪rankOneProj v hv, ρ.traceLeft.M⟫ : ℂ) =
            ((rankOneProj v hv).mat * ρ.traceLeft.M.mat).trace := h1
        rw [h1']
        simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, MState.mat_M,
          rankOneProj, MState.pure_apply, Complex.star_def]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by
          rw [mul_comm]; rfl
      rw [unnormPostMat_apply, htr] at h
      have hEentry : ∀ b₂ b₁ : dB, (rankOneProj v hv).mat b₂ b₁ = v b₂ * star (v b₁) := fun _ _ => rfl
      simp_rw [hEentry] at h
      exact h
    have hdiag : ∀ (a₁ a₂ : dA) (b : dB),
        ρ.m (a₁, b) (a₂, b) = ρ.traceRight.m a₁ a₂ * ρ.traceLeft.m b b := by
      intro a₁ a₂ b
      let v : dB → ℂ := fun x => if x = b then 1 else 0
      have hv : ∑ x : dB, ‖v x‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single b]
        · simp [v]
        · intro x _ hx; simp [v, hx]
        · simp
      have h := hproj_eq v hv a₁ a₂
      have hl : ∑ b₁ : dB, ∑ b₂ : dB, ρ.m (a₁, b₁) (a₂, b₂) * (v b₂ * star (v b₁)) =
          ρ.m (a₁, b) (a₂, b) := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single b]
          · simp [v]
          · intro b₂ _ hb; simp [v, hb]
          · simp
        · intro b₁ _ hb; exact Finset.sum_eq_zero fun b₂ _ => by simp [v, hb]
        · simp
      have hr : ∑ b₁ : dB, ∑ b₂ : dB, ρ.traceLeft.m b₁ b₂ * (v b₂ * star (v b₁)) =
          ρ.traceLeft.m b b := by
        rw [Finset.sum_eq_single b]
        · rw [Finset.sum_eq_single b]
          · simp [v]
          · intro b₂ _ hb; simp [v, hb]
          · simp
        · intro b₁ _ hb; exact Finset.sum_eq_zero fun b₂ _ => by simp [v, hb]
        · simp
      rw [hl, hr, mul_comm] at h
      exact h
    apply MState.ext_m
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change ρ.m (a₁, b₁) (a₂, b₂) = ρ.traceRight.m a₁ a₂ * ρ.traceLeft.m b₁ b₂
    by_cases hbb : b₁ = b₂
    · subst hbb; exact hdiag a₁ a₂ b₁
    · let c : ℂ := ((Real.sqrt 2 : ℝ)⁻¹ : ℂ)
      have hc2 : c * star c = (2 : ℂ)⁻¹ := by
        simp only [c, Complex.star_def, map_inv₀, Complex.conj_ofReal, ← mul_inv,
          ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      have hc_norm : ‖c‖ ^ 2 = (2 : ℝ)⁻¹ := by
        simp only [c, norm_inv, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2),
          inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
      let vp : dB → ℂ := fun x => if x = b₁ then c else if x = b₂ then c else 0
      let vi : dB → ℂ := fun x => if x = b₁ then c else if x = b₂ then Complex.I * c else 0
      have hvp : ∑ x : dB, ‖vp x‖ ^ 2 = 1 := by
        have hsub : ∑ x : dB, ‖vp x‖ ^ 2 = ‖vp b₁‖ ^ 2 + ‖vp b₂‖ ^ 2 := by
          rw [← Finset.sum_pair (f := fun x => ‖vp x‖ ^ 2) hbb]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [vp, hx.1, hx.2]
        rw [hsub]
        simp only [vp, ↓reduceIte, Ne.symm hbb, hc_norm]
        norm_num
      have hvi : ∑ x : dB, ‖vi x‖ ^ 2 = 1 := by
        have hsub : ∑ x : dB, ‖vi x‖ ^ 2 = ‖vi b₁‖ ^ 2 + ‖vi b₂‖ ^ 2 := by
          rw [← Finset.sum_pair (f := fun x => ‖vi x‖ ^ 2) hbb]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x _ hx => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [vi, hx.1, hx.2]
        rw [hsub]
        simp only [vi, ↓reduceIte, Ne.symm hbb, norm_mul, Complex.norm_I, one_mul, hc_norm]
        norm_num
      have hexpand : ∀ (A : Matrix dB dB ℂ) (v : dB → ℂ),
          (∀ x, x ≠ b₁ → x ≠ b₂ → v x = 0) →
          ∑ x₁ : dB, ∑ x₂ : dB, A x₁ x₂ * (v x₂ * star (v x₁)) =
            A b₁ b₁ * (v b₁ * star (v b₁)) + A b₁ b₂ * (v b₂ * star (v b₁)) +
            A b₂ b₁ * (v b₁ * star (v b₂)) + A b₂ b₂ * (v b₂ * star (v b₂)) := by
        intro A v hv0
        have hinner : ∀ x₁ : dB,
            ∑ x₂ : dB, A x₁ x₂ * (v x₂ * star (v x₁)) =
              A x₁ b₁ * (v b₁ * star (v x₁)) + A x₁ b₂ * (v b₂ * star (v x₁)) := by
          intro x₁
          rw [← Finset.sum_pair (f := fun x₂ => A x₁ x₂ * (v x₂ * star (v x₁))) hbb]
          symm
          refine Finset.sum_subset (Finset.subset_univ _) fun x₂ _ hx₂ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₂
          simp [hv0 x₂ hx₂.1 hx₂.2]
        simp_rw [hinner]
        have houter :
            ∑ x₁ ∈ ({b₁, b₂} : Finset dB),
                (A x₁ b₁ * (v b₁ * star (v x₁)) + A x₁ b₂ * (v b₂ * star (v x₁))) =
              ∑ x₁ : dB,
                (A x₁ b₁ * (v b₁ * star (v x₁)) + A x₁ b₂ * (v b₂ * star (v x₁))) := by
          refine Finset.sum_subset (Finset.subset_univ _) fun x₁ _ hx₁ => ?_
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx₁
          simp [hv0 x₁ hx₁.1 hx₁.2]
        rw [← houter, Finset.sum_pair hbb]
        ring
      have hvp0 : ∀ x, x ≠ b₁ → x ≠ b₂ → vp x = 0 := fun x h1 h2 => by simp [vp, h1, h2]
      have hvi0 : ∀ x, x ≠ b₁ → x ≠ b₂ → vi x = 0 := fun x h1 h2 => by simp [vi, h1, h2]
      let A : Matrix dB dB ℂ := Matrix.of fun x₁ x₂ =>
        ρ.m (a₁, x₁) (a₂, x₂) - ρ.traceRight.m a₁ a₂ * ρ.traceLeft.m x₁ x₂
      have hA_zero : ∀ (v : dB → ℂ) (hv : ∑ x : dB, ‖v x‖ ^ 2 = 1),
          ∑ x₁ : dB, ∑ x₂ : dB, A x₁ x₂ * (v x₂ * star (v x₁)) = 0 := by
        intro v hv
        have h := hproj_eq v hv a₁ a₂
        simp only [A, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
        have h2 : ∑ x₁ : dB, ∑ x₂ : dB,
            ρ.traceRight.m a₁ a₂ * ρ.traceLeft.m x₁ x₂ * (v x₂ * star (v x₁)) =
          (∑ x₁ : dB, ∑ x₂ : dB, ρ.traceLeft.m x₁ x₂ * (v x₂ * star (v x₁))) *
            ρ.traceRight.m a₁ a₂ := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun x₂ _ => by ring
        rw [h2, h, sub_self]
      have hAb1 : A b₁ b₁ = 0 := by simp [A, hdiag a₁ a₂ b₁]
      have hAb2 : A b₂ b₂ = 0 := by simp [A, hdiag a₁ a₂ b₂]
      have hp_eq := hA_zero vp hvp
      rw [hexpand A vp hvp0, hAb1, hAb2] at hp_eq
      have hi_eq := hA_zero vi hvi
      rw [hexpand A vi hvi0, hAb1, hAb2] at hi_eq
      simp only [vp, vi, ↓reduceIte, Ne.symm hbb, zero_mul, zero_add, add_zero,
        star_mul', Complex.star_def, Complex.conj_I] at hp_eq hi_eq
      have hp_s : (A b₁ b₂ + A b₂ b₁) * (c * star c) = 0 := by
        calc
          (A b₁ b₂ + A b₂ b₁) * (c * star c) =
              A b₁ b₂ * (c * star c) + A b₂ b₁ * (c * star c) := by ring
          _ = 0 := hp_eq
      have hi_s : (Complex.I * (A b₁ b₂ - A b₂ b₁)) * (c * star c) = 0 := by
        calc
          (Complex.I * (A b₁ b₂ - A b₂ b₁)) * (c * star c) =
              A b₁ b₂ * (Complex.I * c * star c) + A b₂ b₁ * (c * (-Complex.I * star c)) := by ring
          _ = 0 := hi_eq
      rw [hc2] at hp_s hi_s
      have hinv_ne : ((2 : ℂ)⁻¹) ≠ 0 := by norm_num
      have hsum0 : A b₁ b₂ + A b₂ b₁ = 0 := (mul_eq_zero.mp hp_s).resolve_right hinv_ne
      have hdiff0 : A b₁ b₂ - A b₂ b₁ = 0 := by
        have h1 : Complex.I * (A b₁ b₂ - A b₂ b₁) = 0 := (mul_eq_zero.mp hi_s).resolve_right hinv_ne
        exact (mul_eq_zero.mp h1).resolve_left Complex.I_ne_zero
      have hA12 : A b₁ b₂ = 0 := by
        have h2 : (2 : ℂ) * A b₁ b₂ = (A b₁ b₂ + A b₂ b₁) + (A b₁ b₂ - A b₂ b₁) := by ring
        rw [hsum0, hdiff0, add_zero] at h2
        exact (mul_eq_zero.mp h2).resolve_left (by norm_num)
      exact sub_eq_zero.mp hA12
  · intro hprod
    have hI0 := (qMutualInfo_eq_zero_iff_prod ρ).2.1.mpr hprod
    have hbounds := quantumDiscord_nonneg ρ
    linarith [hbounds.1, hbounds.2.1]

/-- Local basis relabeling preserves classical correlation and quantum discord. -/
theorem classicalCorr_relabel (ρ : MState (dA × dB)) (eA : dA' ≃ dA) (eB : dB' ≃ dB) :
    classicalCorr (ρ.relabel (Equiv.prodCongr eA eB)) = classicalCorr ρ ∧
      quantumDiscord (ρ.relabel (Equiv.prodCongr eA eB)) = quantumDiscord ρ := by
  have hle : ∀ {dA₁ dB₁ dA₂ dB₂ : Type}
      [Fintype dA₁] [DecidableEq dA₁] [Fintype dB₁] [DecidableEq dB₁]
      [Fintype dA₂] [DecidableEq dA₂] [Fintype dB₂] [DecidableEq dB₂]
      (σ : MState (dA₁ × dB₁)) (fA : dA₂ ≃ dA₁) (fB : dB₂ ≃ dB₁),
      classicalCorr (σ.relabel (Equiv.prodCongr fA fB)) ≤ classicalCorr σ := by
    intro dA₁ dB₁ dA₂ dB₂ _ _ _ _ _ _ _ _ σ fA fB
    refine classicalCorr_le_of_forall _ fun n Λ => ?_
    let Λ' : POVM (Fin n) dB₁ :=
      { mats := fun i => (Λ.mats i).reindex fB
        nonneg := fun i => by
          rw [HermitianMat.zero_le_iff, HermitianMat.mat_reindex, Matrix.reindex_apply]
          exact ((HermitianMat.zero_le_iff).mp (Λ.nonneg i)).submatrix fB.symm
        normalized := by
          rw [HermitianMat.ext_iff, HermitianMat.mat_finset_sum]
          ext b₁ b₂
          have h1 := congrArg (fun M : HermitianMat dB₂ ℂ => M.mat (fB.symm b₁) (fB.symm b₂))
            Λ.normalized
          rw [HermitianMat.mat_finset_sum] at h1
          simp only [Matrix.sum_apply, HermitianMat.mat_one, Matrix.one_apply] at h1
          simp only [Matrix.sum_apply, HermitianMat.mat_reindex, Matrix.reindex_apply,
            Matrix.submatrix_apply, HermitianMat.mat_one, Matrix.one_apply]
          rw [h1]
          simp }
    have hqc : qcState (σ.relabel (Equiv.prodCongr fA fB)) Λ =
        (qcState σ Λ').relabel (Equiv.prodCongr fA (Equiv.refl (Fin n))) := by
      apply MState.ext_m
      ext ⟨a₁', i₁⟩ ⟨a₂', i₂⟩
      rw [qcState_m_apply, MState.relabel_m, Matrix.submatrix_apply]
      simp only [Equiv.prodCongr_apply, Equiv.refl_apply, Prod.map_apply]
      rw [qcState_m_apply]
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceIte, unnormPostMat_apply, MState.relabel_m,
          Matrix.submatrix_apply, Equiv.prodCongr_apply, Prod.map_apply, Λ',
          HermitianMat.mat_reindex, Matrix.reindex_apply]
        rw [← Equiv.sum_comp fB]
        refine Finset.sum_congr rfl fun b₁' _ => ?_
        rw [← Equiv.sum_comp fB]
        refine Finset.sum_congr rfl fun b₂' _ => by simp
      · simp [hi]
    have hI : qMutualInfo (qcState (σ.relabel (Equiv.prodCongr fA fB)) Λ) =
        qMutualInfo (qcState σ Λ') := by
      rw [hqc]
      unfold qMutualInfo
      have htrL : ((qcState σ Λ').relabel (Equiv.prodCongr fA (Equiv.refl (Fin n)))).traceLeft =
          (qcState σ Λ').traceLeft := by
        apply MState.ext_m
        ext i₁ i₂
        change ∑ a' : dA₂, (qcState σ Λ').m (fA a', i₁) (fA a', i₂) =
            ∑ a : dA₁, (qcState σ Λ').m (a, i₁) (a, i₂)
        exact Equiv.sum_comp fA (fun a => (qcState σ Λ').m (a, i₁) (a, i₂))
      have htrR : ((qcState σ Λ').relabel (Equiv.prodCongr fA (Equiv.refl (Fin n)))).traceRight =
          (qcState σ Λ').traceRight.relabel fA := by
        apply MState.ext_m
        ext a₁' a₂'
        rfl
      rw [htrL, htrR, Sᵥₙ_relabel, Sᵥₙ_relabel]
    rw [hI]
    exact qMutualInfo_qcState_le_classicalCorr σ Λ'
  have hJ : classicalCorr (ρ.relabel (Equiv.prodCongr eA eB)) = classicalCorr ρ := by
    apply le_antisymm (hle ρ eA eB)
    have h2 := hle (ρ.relabel (Equiv.prodCongr eA eB)) eA.symm eB.symm
    have hback : (ρ.relabel (Equiv.prodCongr eA eB)).relabel (Equiv.prodCongr eA.symm eB.symm) = ρ := by
      apply MState.ext_m
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [MState.relabel_m]
    rw [hback] at h2
    exact h2
  have htrL : (ρ.relabel (Equiv.prodCongr eA eB)).traceLeft = ρ.traceLeft.relabel eB := by
    apply MState.ext_m
    ext b₁' b₂'
    change ∑ a' : dA', ρ.m (eA a', eB b₁') (eA a', eB b₂') =
        ∑ a : dA, ρ.m (a, eB b₁') (a, eB b₂')
    exact Equiv.sum_comp eA (fun a => ρ.m (a, eB b₁') (a, eB b₂'))
  have htrR : (ρ.relabel (Equiv.prodCongr eA eB)).traceRight = ρ.traceRight.relabel eA := by
    apply MState.ext_m
    ext a₁' a₂'
    change ∑ b' : dB', ρ.m (eA a₁', eB b') (eA a₂', eB b') =
        ∑ b : dB, ρ.m (eA a₁', b) (eA a₂', b)
    exact Equiv.sum_comp eB (fun b => ρ.m (eA a₁', b) (eA a₂', b))
  refine ⟨hJ, ?_⟩
  unfold quantumDiscord qMutualInfo
  rw [htrL, htrR, Sᵥₙ_relabel, Sᵥₙ_relabel, Sᵥₙ_relabel, hJ]

omit [DecidableEq dA] in
private lemma traceRight_mul_kron_left (A : Matrix dA dA ℂ) (M : Matrix (dA × dB) (dA × dB) ℂ) :
    Matrix.traceRight ((A ⊗ₖ (1 : Matrix dB dB ℂ)) * M) = A * Matrix.traceRight M := by
  ext a₁ a₂
  simp only [Matrix.traceRight, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hstep : ∀ b : dB,
      (∑ a' : dA, ∑ b' : dB, A a₁ a' * (if b = b' then (1 : ℂ) else 0) * M (a', b') (a₂, b)) =
      ∑ a' : dA, A a₁ a' * M (a', b) (a₂, b) := by
    intro b
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => (Finset.mul_sum _ _ _).symm

omit [DecidableEq dA] in
private lemma traceRight_mul_kron_right (M : Matrix (dA × dB) (dA × dB) ℂ) (A : Matrix dA dA ℂ) :
    Matrix.traceRight (M * (A ⊗ₖ (1 : Matrix dB dB ℂ))) = Matrix.traceRight M * A := by
  ext a₁ a₂
  simp only [Matrix.traceRight, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hstep : ∀ b : dB,
      (∑ a' : dA, ∑ b' : dB, M (a₁, b) (a', b') * (A a' a₂ * (if b' = b then (1 : ℂ) else 0))) =
      ∑ a' : dA, M (a₁, b) (a', b) * A a' a₂ := by
    intro b
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b]
    · simp
    · intro b' _ hb; simp [hb]
    · simp
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a' _ => (Finset.sum_mul _ _ _).symm

omit [DecidableEq dB] in
private lemma traceRight_cycle_right (B : Matrix dB dB ℂ) (M : Matrix (dA × dB) (dA × dB) ℂ) :
    Matrix.traceRight (((1 : Matrix dA dA ℂ) ⊗ₖ B) * M) =
      Matrix.traceRight (M * ((1 : Matrix dA dA ℂ) ⊗ₖ B)) := by
  ext a₁ a₂
  simp only [Matrix.traceRight, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hL : ∀ b : dB,
      (∑ a' : dA, ∑ b' : dB, (if a₁ = a' then (1 : ℂ) else 0) * B b b' * M (a', b') (a₂, b)) =
      ∑ b' : dB, B b b' * M (a₁, b') (a₂, b) := by
    intro b
    rw [Finset.sum_eq_single a₁]
    · simp
    · intro a' _ ha; simp [Ne.symm ha]
    · simp
  have hR : ∀ b : dB,
      (∑ a' : dA, ∑ b' : dB, M (a₁, b) (a', b') * ((if a' = a₂ then (1 : ℂ) else 0) * B b' b)) =
      ∑ b' : dB, M (a₁, b) (a₂, b') * B b' b := by
    intro b
    rw [Finset.sum_eq_single a₂]
    · simp
    · intro a' _ ha; simp [ha]
    · simp
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => mul_comm _ _

omit [DecidableEq dB] in
private lemma traceLeft_mul_kron_left (B : Matrix dB dB ℂ) (M : Matrix (dA × dB) (dA × dB) ℂ) :
    Matrix.traceLeft (((1 : Matrix dA dA ℂ) ⊗ₖ B) * M) = B * Matrix.traceLeft M := by
  ext b₁ b₂
  simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hstep : ∀ a : dA,
      (∑ a' : dA, ∑ b' : dB, (if a = a' then (1 : ℂ) else 0) * B b₁ b' * M (a', b') (a, b₂)) =
      ∑ b' : dB, B b₁ b' * M (a, b') (a, b₂) := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha; simp [Ne.symm ha]
    · simp
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => (Finset.mul_sum _ _ _).symm

omit [DecidableEq dB] in
private lemma traceLeft_mul_kron_right (M : Matrix (dA × dB) (dA × dB) ℂ) (B : Matrix dB dB ℂ) :
    Matrix.traceLeft (M * ((1 : Matrix dA dA ℂ) ⊗ₖ B)) = Matrix.traceLeft M * B := by
  ext b₁ b₂
  simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hstep : ∀ a : dA,
      (∑ a' : dA, ∑ b' : dB, M (a, b₁) (a', b') * ((if a' = a then (1 : ℂ) else 0) * B b' b₂)) =
      ∑ b' : dB, M (a, b₁) (a, b') * B b' b₂ := by
    intro a
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha; simp [ha]
    · simp
  simp_rw [hstep]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b' _ => (Finset.sum_mul _ _ _).symm

omit [DecidableEq dA] in
private lemma traceLeft_cycle_left (A : Matrix dA dA ℂ) (M : Matrix (dA × dB) (dA × dB) ℂ) :
    Matrix.traceLeft ((A ⊗ₖ (1 : Matrix dB dB ℂ)) * M) =
      Matrix.traceLeft (M * (A ⊗ₖ (1 : Matrix dB dB ℂ))) := by
  ext b₁ b₂
  simp only [Matrix.traceLeft, Matrix.of_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type]
  have hL : ∀ a : dA,
      (∑ a' : dA, ∑ b' : dB, A a a' * (if b₁ = b' then (1 : ℂ) else 0) * M (a', b') (a, b₂)) =
      ∑ a' : dA, A a a' * M (a', b₁) (a, b₂) := by
    intro a
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b₁]
    · simp
    · intro b' _ hb; simp [Ne.symm hb]
    · simp
  have hR : ∀ a : dA,
      (∑ a' : dA, ∑ b' : dB, M (a, b₁) (a', b') * (A a' a * (if b' = b₂ then (1 : ℂ) else 0))) =
      ∑ a' : dA, M (a, b₁) (a', b₂) * A a' a := by
    intro a
    refine Finset.sum_congr rfl fun a' _ => ?_
    rw [Finset.sum_eq_single b₂]
    · simp
    · intro b' _ hb; simp [hb]
    · simp
  simp_rw [hL, hR]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a₁ _ => Finset.sum_congr rfl fun a₂ _ => mul_comm _ _

private lemma uConj_traceRight (ρ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    (ρ.uConj (kronUnitary UA UB)).traceRight = ρ.traceRight.uConj UA := by
  apply MState.ext_m
  change Matrix.traceRight ((UA.val ⊗ₖ UB.val) * ρ.m * (UA.val ⊗ₖ UB.val)ᴴ) =
      UA.val * Matrix.traceRight ρ.m * UA.valᴴ
  have hUB : UB.valᴴ * UB.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UB.property
  have hsplitL : UA.val ⊗ₖ UB.val = (UA.val ⊗ₖ (1 : Matrix dB dB ℂ)) * ((1 : Matrix dA dA ℂ) ⊗ₖ UB.val) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hsplitR : (UA.val ⊗ₖ UB.val)ᴴ =
      ((1 : Matrix dA dA ℂ) ⊗ₖ UB.valᴴ) * (UA.valᴴ ⊗ₖ (1 : Matrix dB dB ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  rw [hsplitR, hsplitL, Matrix.mul_assoc, Matrix.mul_assoc, traceRight_mul_kron_left]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, traceRight_mul_kron_right]
  rw [Matrix.mul_assoc, traceRight_cycle_right, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hUB, Matrix.one_kronecker_one, Matrix.mul_one, ← Matrix.mul_assoc]

private lemma uConj_traceLeft (ρ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    (ρ.uConj (kronUnitary UA UB)).traceLeft = ρ.traceLeft.uConj UB := by
  apply MState.ext_m
  change Matrix.traceLeft ((UA.val ⊗ₖ UB.val) * ρ.m * (UA.val ⊗ₖ UB.val)ᴴ) =
      UB.val * Matrix.traceLeft ρ.m * UB.valᴴ
  have hUA : UA.valᴴ * UA.val = 1 := by
    simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UA.property
  have hsplitL : UA.val ⊗ₖ UB.val = ((1 : Matrix dA dA ℂ) ⊗ₖ UB.val) * (UA.val ⊗ₖ (1 : Matrix dB dB ℂ)) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.one_mul, Matrix.mul_one]
  have hsplitR : (UA.val ⊗ₖ UB.val)ᴴ =
      (UA.valᴴ ⊗ₖ (1 : Matrix dB dB ℂ)) * ((1 : Matrix dA dA ℂ) ⊗ₖ UB.valᴴ) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  rw [hsplitR, hsplitL, Matrix.mul_assoc, Matrix.mul_assoc, traceLeft_mul_kron_left]
  rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, traceLeft_mul_kron_right]
  rw [Matrix.mul_assoc, traceLeft_cycle_left, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, hUA, Matrix.one_kronecker_one, Matrix.mul_one, ← Matrix.mul_assoc]

private lemma unnormPostMat_uConj (ρ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) (E : HermitianMat dB ℂ) :
    unnormPostMat (ρ.uConj (kronUnitary UA UB)) E =
      UA.val * unnormPostMat ρ (E.conj UB.valᴴ) * UA.valᴴ := by
  unfold unnormPostMat
  change Matrix.traceRight ((UA.val ⊗ₖ UB.val) * ρ.m * (UA.val ⊗ₖ UB.val)ᴴ *
      ((1 : Matrix dA dA ℂ) ⊗ₖ E.mat)) =
    UA.val * Matrix.traceRight (ρ.m * ((1 : Matrix dA dA ℂ) ⊗ₖ (UB.valᴴ * E.mat * (UB.valᴴ)ᴴ))) * UA.valᴴ
  have hsplitL : UA.val ⊗ₖ UB.val =
      (UA.val ⊗ₖ (1 : Matrix dB dB ℂ)) * ((1 : Matrix dA dA ℂ) ⊗ₖ UB.val) := by
    rw [← Matrix.mul_kronecker_mul, Matrix.mul_one, Matrix.one_mul]
  have hsplitR : (UA.val ⊗ₖ UB.val)ᴴ * ((1 : Matrix dA dA ℂ) ⊗ₖ E.mat) =
      ((1 : Matrix dA dA ℂ) ⊗ₖ (UB.valᴴ * E.mat)) * (UA.valᴴ ⊗ₖ (1 : Matrix dB dB ℂ)) := by
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul,
      Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]
  rw [Matrix.mul_assoc ((UA.val ⊗ₖ UB.val) * ρ.m), hsplitR, hsplitL]
  rw [Matrix.mul_assoc (UA.val ⊗ₖ (1 : Matrix dB dB ℂ)),
    Matrix.mul_assoc (UA.val ⊗ₖ (1 : Matrix dB dB ℂ)), traceRight_mul_kron_left]
  rw [← Matrix.mul_assoc, traceRight_mul_kron_right]
  rw [Matrix.mul_assoc, traceRight_cycle_right, Matrix.mul_assoc, ← Matrix.mul_kronecker_mul,
    Matrix.mul_one, Matrix.conjTranspose_conjTranspose, ← Matrix.mul_assoc]

/-- Local unitary conjugation `(U_A ⊗ U_B) ρ (U_A ⊗ U_B)†` preserves marginals up to local
unitaries, mutual information, classical correlation, and quantum discord. -/
theorem quantumDiscord_localUnitary (ρ : MState (dA × dB))
    (UA : Matrix.unitaryGroup dA ℂ) (UB : Matrix.unitaryGroup dB ℂ) :
    let σ := ρ.uConj (kronUnitary UA UB)
    σ.traceRight = ρ.traceRight.uConj UA ∧
      σ.traceLeft = ρ.traceLeft.uConj UB ∧
      Sᵥₙ σ = Sᵥₙ ρ ∧
      classicalCorr σ = classicalCorr ρ ∧
      quantumDiscord σ = quantumDiscord ρ := by
  let σ := ρ.uConj (kronUnitary UA UB)
  have htrR : σ.traceRight = ρ.traceRight.uConj UA := uConj_traceRight ρ UA UB
  have htrL : σ.traceLeft = ρ.traceLeft.uConj UB := uConj_traceLeft ρ UA UB
  have hS : Sᵥₙ σ = Sᵥₙ ρ := Sᵥₙ_uConj ρ (kronUnitary UA UB)
  have hJ_le : ∀ (τ : MState (dA × dB)) (VA : Matrix.unitaryGroup dA ℂ)
      (VB : Matrix.unitaryGroup dB ℂ),
      classicalCorr (τ.uConj (kronUnitary VA VB)) ≤ classicalCorr τ := by
    intro τ VA VB
    refine classicalCorr_le_of_forall _ fun n Λ => ?_
    let Λ' : POVM (Fin n) dB :=
      { mats := fun i => (Λ.mats i).conj VB.valᴴ
        nonneg := fun i => HermitianMat.conj_nonneg VB.valᴴ (Λ.nonneg i)
        normalized := by
          rw [HermitianMat.ext_iff, HermitianMat.mat_finset_sum]
          ext b₁ b₂
          have hsum : (∑ i : Fin n, VB.valᴴ * (Λ.mats i).mat * VB.val) =
              VB.valᴴ * (∑ i : Fin n, (Λ.mats i).mat) * VB.val := by
            rw [Matrix.mul_sum, Matrix.sum_mul]
          have hΛ1 : ∑ i : Fin n, (Λ.mats i).mat = 1 := by
            have h := congrArg HermitianMat.mat Λ.normalized
            rwa [HermitianMat.mat_finset_sum] at h
          have hVB1 : VB.valᴴ * VB.val = 1 := by
            simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp VB.property
          have htot : (∑ i : Fin n, VB.valᴴ * (Λ.mats i).mat * (VB.valᴴ)ᴴ) = 1 := by
            rw [Matrix.conjTranspose_conjTranspose, hsum, hΛ1, Matrix.mul_one, hVB1]
          have hval := congrFun (congrFun htot b₁) b₂
          simpa [HermitianMat.conj_apply] using hval }
    have hqc : qcState (τ.uConj (kronUnitary VA VB)) Λ =
        (qcState τ Λ').uConj (kronUnitary VA (1 : Matrix.unitaryGroup (Fin n) ℂ)) := by
      apply MState.ext_m
      ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
      rw [qcState_m_apply]
      change _ = ((VA.val ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (qcState τ Λ').m *
          (VA.val ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ) (a₁, i₁) (a₂, i₂)
      have hrhs :
          ((VA.val ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ)) * (qcState τ Λ').m *
              (VA.val ⊗ₖ (1 : Matrix (Fin n) (Fin n) ℂ))ᴴ) (a₁, i₁) (a₂, i₂) =
            if i₁ = i₂ then (VA.val * unnormPostMat τ (Λ'.mats i₁) * VA.valᴴ) a₁ a₂ else 0 := by
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
          Matrix.one_apply, Fintype.sum_prod_type]
        have hstep1 : ∀ a₂' : dA,
            ∑ j₂ : Fin n,
              (∑ a₁' : dA, ∑ j₁ : Fin n,
                VA.val a₁ a₁' * (if i₁ = j₁ then 1 else 0) * (qcState τ Λ').m (a₁', j₁) (a₂', j₂)) *
              star (VA.val a₂ a₂' * (if i₂ = j₂ then 1 else 0)) =
            (∑ a₁' : dA, VA.val a₁ a₁' * (qcState τ Λ').m (a₁', i₁) (a₂', i₂)) *
              star (VA.val a₂ a₂') := by
          intro a₂'
          rw [Finset.sum_eq_single i₂]
          · simp only [↓reduceIte, mul_one]
            congr 1
            refine Finset.sum_congr rfl fun a₁' _ => ?_
            rw [Finset.sum_eq_single i₁]
            · simp
            · intro j₁ _ hj; simp [Ne.symm hj]
            · simp
          · intro j₂ _ hj; simp [Ne.symm hj]
          · simp
        simp_rw [hstep1, qcState_m_apply]
        by_cases hi : i₁ = i₂
        · subst hi; simp
        · simp [hi]
      rw [hrhs]
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceIte]
        exact congrFun (congrFun (unnormPostMat_uConj τ VA VB (Λ.mats i₁)) a₁) a₂
      · simp [hi]
    have hI : qMutualInfo (qcState (τ.uConj (kronUnitary VA VB)) Λ) = qMutualInfo (qcState τ Λ') := by
      rw [hqc]
      unfold qMutualInfo
      rw [uConj_traceLeft, uConj_traceRight, Sᵥₙ_uConj, Sᵥₙ_uConj, Sᵥₙ_uConj]
    rw [hI]
    exact qMutualInfo_qcState_le_classicalCorr τ Λ'
  have hJ : classicalCorr σ = classicalCorr ρ := by
    apply le_antisymm (hJ_le ρ UA UB)
    have hback : σ.uConj (kronUnitary (star UA) (star UB)) = ρ := by
      apply MState.ext_m
      change ((UA.valᴴ ⊗ₖ UB.valᴴ) * ((UA.val ⊗ₖ UB.val) * ρ.m * (UA.val ⊗ₖ UB.val)ᴴ) *
        (UA.valᴴ ⊗ₖ UB.valᴴ)ᴴ) = ρ.m
      have hUA1 : UA.valᴴ * UA.val = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UA.property
      have hUB1 : UB.valᴴ * UB.val = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp UB.property
      rw [Matrix.conjTranspose_kronecker, Matrix.conjTranspose_kronecker,
        Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_conjTranspose]
      rw [← Matrix.mul_assoc (UA.valᴴ ⊗ₖ UB.valᴴ), ← Matrix.mul_assoc (UA.valᴴ ⊗ₖ UB.valᴴ),
        ← Matrix.mul_kronecker_mul, hUA1, hUB1, Matrix.one_kronecker_one, Matrix.one_mul]
      rw [Matrix.mul_assoc, ← Matrix.mul_kronecker_mul, hUA1, hUB1, Matrix.one_kronecker_one,
        Matrix.mul_one]
    have h2 := hJ_le σ (star UA) (star UB)
    rw [hback] at h2
    exact h2
  refine ⟨htrR, htrL, hS, hJ, ?_⟩
  unfold quantumDiscord qMutualInfo
  rw [htrR, htrL, hS, hJ, Sᵥₙ_uConj, Sᵥₙ_uConj]

/-- Eq. (4) of Xi–Lu–Wang–Li (2012): for any bipartite pure state `|ψ⟩^{AB}`, both classical
correlations and both quantum discords equal the entanglement entropy `S(A) = S(B)`. -/
theorem quantumDiscord_pure [Nonempty dA] [Nonempty dB] (ψ : Ket (dA × dB)) :
    let ρ := MState.pure ψ
    classicalCorr ρ = Sᵥₙ ρ.traceRight ∧
      quantumDiscord ρ = Sᵥₙ ρ.traceRight ∧
      quantumDiscord ρ = Sᵥₙ ρ.traceLeft ∧
      quantumDiscord ρ = quantumDiscord ρ.SWAP := by
  have hpure_one : ∀ (d₁ d₂ : Type) [Fintype d₁] [DecidableEq d₁] [Nonempty d₁]
      [Fintype d₂] [DecidableEq d₂] [Nonempty d₂] (φ : Ket (d₁ × d₂)),
      classicalCorr (MState.pure φ) = Sᵥₙ (MState.pure φ).traceRight ∧
        quantumDiscord (MState.pure φ) = Sᵥₙ (MState.pure φ).traceRight := by
    intro d₁ d₂ _ _ _ _ _ _ φ
    let σ := MState.pure φ
    let Λ : POVM d₂ d₂ :=
      { mats := fun b =>
          ⟨Matrix.single b b (1 : ℂ), by
            rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
            ext x y
            simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
            by_cases h : b = y ∧ b = x
            · simp [h.1]
            · have h' : ¬(b = x ∧ b = y) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
              simp [h, h']⟩
        nonneg := fun b => by
          rw [HermitianMat.zero_le_iff]
          change (Matrix.single b b (1 : ℂ)).PosSemidef
          rw [Matrix.posSemidef_iff_dotProduct_mulVec]
          refine ⟨?_, fun v => ?_⟩
          · ext x y
            simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
            by_cases h : b = y ∧ b = x
            · simp [h.1]
            · have h' : ¬(b = x ∧ b = y) := fun ⟨h1, h2⟩ => h ⟨h2, h1⟩
              simp [h, h']
          · simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.single_apply]
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single b]
              · simp only [and_self, ↓reduceIte, one_mul]
                exact star_mul_self_nonneg (v b)
              · intro y _ hy; simp [Ne.symm hy]
              · simp
            · intro x _ hx
              have h0 : ∑ y : d₂, (if b = x ∧ b = y then (1 : ℂ) else 0) * v y = 0 :=
                Finset.sum_eq_zero fun y _ => by simp [Ne.symm hx]
              rw [h0, mul_zero]
            · simp
        normalized := by
          rw [HermitianMat.ext_iff, HermitianMat.mat_finset_sum]
          ext x y
          simp only [Matrix.sum_apply, HermitianMat.mat_mk, Matrix.single_apply,
            HermitianMat.mat_one, Matrix.one_apply]
          by_cases hxy : x = y
          · subst hxy
            rw [Finset.sum_eq_single x]
            · simp
            · intro b _ hb; simp [hb]
            · simp
          · simp only [hxy, ↓reduceIte]
            refine Finset.sum_eq_zero fun b _ => ?_
            have hne : ¬ (b = x ∧ b = y) := fun ⟨h1, h2⟩ => hxy (h1.symm.trans h2)
            simp [hne] }
    have hΛ_mat : ∀ b b₂ b₁ : d₂, (Λ.mats b).mat b₂ b₁ = if b = b₂ ∧ b = b₁ then 1 else 0 := by
      intro b b₂ b₁
      change Matrix.single b b (1 : ℂ) b₂ b₁ = _
      simp [Matrix.single_apply]
    have hzero : ∀ b : d₂, (povmOutcomeProb σ Λ b : ℝ) * Sᵥₙ (postState σ Λ b) = 0 := by
      intro b
      by_cases hp0 : (povmOutcomeProb σ Λ b : ℝ) = 0
      · simp [hp0]
      · have hp_pos : 0 < (povmOutcomeProb σ Λ b : ℝ) :=
          lt_of_le_of_ne (povmOutcomeProb σ Λ b).zero_le (Ne.symm hp0)
        have hnorm : ∑ a : d₁, ‖φ (a, b)‖ ^ 2 = (povmOutcomeProb σ Λ b : ℝ) := by
          have htr := unnormPostMat_povm_trace σ Λ b
          have hdiag : ∀ a : d₁, unnormPostMat σ (Λ.mats b) a a = φ (a, b) * star (φ (a, b)) := by
            intro a
            rw [unnormPostMat_apply]
            simp_rw [hΛ_mat]
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single b]
              · simp [σ, MState.pure_apply]
              · intro b₂ _ hb; simp [Ne.symm hb]
              · simp
            · intro b₁ _ hb
              exact Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm hb]
            · simp
          have hsumC : ((∑ a : d₁, ‖φ (a, b)‖ ^ 2 : ℝ) : ℂ) = ((povmOutcomeProb σ Λ b : ℝ) : ℂ) := by
            rw [← htr]
            simp only [Matrix.trace, Matrix.diag_apply, hdiag, Complex.ofReal_sum]
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          exact Complex.ofReal_injective hsumC
        let c : ℝ := (Real.sqrt (povmOutcomeProb σ Λ b : ℝ))⁻¹
        let χ : Ket d₁ :=
          ⟨fun a => (c : ℂ) * φ (a, b), by
            have hcsq : c ^ 2 = (povmOutcomeProb σ Λ b : ℝ)⁻¹ := by
              simp only [c, inv_pow, Real.sq_sqrt hp_pos.le]
            calc
              ∑ a : d₁, ‖(c : ℂ) * φ (a, b)‖ ^ 2
                  = ∑ a : d₁, c ^ 2 * ‖φ (a, b)‖ ^ 2 := by
                    refine Finset.sum_congr rfl fun a _ => ?_
                    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
              _ = c ^ 2 * ∑ a : d₁, ‖φ (a, b)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
              _ = 1 := by rw [hcsq, hnorm, inv_mul_cancel₀ hp0]⟩
        have hpost_pure : postState σ Λ b = MState.pure χ := by
          apply MState.ext_m
          have hsmul := smul_postState_eq_unnormPostMat σ Λ b
          ext a₁ a₂
          have hEntry : unnormPostMat σ (Λ.mats b) a₁ a₂ = φ (a₁, b) * star (φ (a₂, b)) := by
            rw [unnormPostMat_apply]
            simp_rw [hΛ_mat]
            rw [Finset.sum_eq_single b]
            · rw [Finset.sum_eq_single b]
              · simp [σ, MState.pure_apply]
              · intro b₂ _ hb; simp [Ne.symm hb]
              · simp
            · intro b₁ _ hb
              exact Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm hb]
            · simp
          have h1 := congrFun (congrFun hsmul a₁) a₂
          simp only [Matrix.smul_apply, smul_eq_mul, hEntry] at h1
          have hne : ((povmOutcomeProb σ Λ b : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
          apply mul_left_cancel₀ hne
          rw [h1]
          change φ (a₁, b) * star (φ (a₂, b)) =
            ((povmOutcomeProb σ Λ b : ℝ) : ℂ) * (((c : ℂ) * φ (a₁, b)) * star ((c : ℂ) * φ (a₂, b)))
          have hc_mul : ((povmOutcomeProb σ Λ b : ℝ) : ℂ) * ((c : ℂ) * star (c : ℂ)) = 1 := by
            rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_mul]
            have hcc : (povmOutcomeProb σ Λ b : ℝ) * (c * c) = 1 := by
              have hsq : c * c = (povmOutcomeProb σ Λ b : ℝ)⁻¹ := by
                simp only [c, ← mul_inv, Real.mul_self_sqrt hp_pos.le]
              rw [hsq, mul_inv_cancel₀ hp0]
            rw [hcc, Complex.ofReal_one]
          calc
            φ (a₁, b) * star (φ (a₂, b)) = 1 * (φ (a₁, b) * star (φ (a₂, b))) := (one_mul _).symm
            _ = (((povmOutcomeProb σ Λ b : ℝ) : ℂ) * ((c : ℂ) * star (c : ℂ))) *
                  (φ (a₁, b) * star (φ (a₂, b))) := by rw [hc_mul]
            _ = ((povmOutcomeProb σ Λ b : ℝ) : ℂ) *
                  (((c : ℂ) * φ (a₁, b)) * star ((c : ℂ) * φ (a₂, b))) := by
                rw [star_mul']; ring
        rw [hpost_pure, Sᵥₙ_of_pure_zero, mul_zero]
    have hJ_ge : Sᵥₙ σ.traceRight ≤ classicalCorr σ := by
      have h1 := qMutualInfo_qcState_le_classicalCorr σ Λ
      rw [qMutualInfo_qcState_eq_povmHolevo] at h1
      unfold povmHolevo at h1
      have hsum0 : ∑ b : d₂, (povmOutcomeProb σ Λ b : ℝ) * Sᵥₙ (postState σ Λ b) = 0 :=
        Finset.sum_eq_zero fun b _ => hzero b
      rw [hsum0, sub_zero] at h1
      exact h1
    have hJ_eq : classicalCorr σ = Sᵥₙ σ.traceRight :=
      le_antisymm (quantumDiscord_nonneg σ).2.2.1 hJ_ge
    refine ⟨hJ_eq, ?_⟩
    unfold quantumDiscord qMutualInfo
    rw [hJ_eq, Sᵥₙ_of_pure_zero, Sᵥₙ_of_partial_eq]
    ring
  have h1 := hpure_one dA dB ψ
  let ψSwap : Ket (dB × dA) := ψ.relabel (Equiv.prodComm dB dA)
  have hSwap : (MState.pure ψ).SWAP = MState.pure ψSwap := by
    apply MState.ext_m
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    simp [ψSwap, MState.SWAP, MState.pure_apply, Ket.relabel]
  have h2 := hpure_one dB dA ψSwap
  refine ⟨h1.1, h1.2, ?_, ?_⟩
  · rw [h1.2, Sᵥₙ_of_partial_eq]
  · rw [hSwap, h1.2, h2.2, ← hSwap, MState.traceRight_SWAP, Sᵥₙ_of_partial_eq]

end ProductInvarianceAndPure

section KoashiWinterAndTradeoff

variable {dA dB dC dE : Type}
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype dC] [DecidableEq dC]
variable [Fintype dE] [DecidableEq dE]

/-- Entanglement of formation is symmetric under swapping the two subsystems:
`E_F(ρ^{BA}) = E_F(ρ^{AB})`. -/
theorem EoF_symm [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB)) :
    EoF ρ.SWAP = EoF ρ := by
  have hle : ∀ (d₁ d₂ : Type) [Fintype d₁] [DecidableEq d₁] [Nonempty d₁]
      [Fintype d₂] [DecidableEq d₂] [Nonempty d₂] (σ : MState (d₁ × d₂)),
      EoF σ.SWAP ≤ EoF σ := by
    intro d₁ d₂ _ _ _ _ _ _ σ
    apply le_convex_roof
    intro n hnpos e hmix
    apply convex_roof_le
    let e' : PEnsemble (d₂ × d₁) (Fin n) :=
      ⟨fun i => (e.states i).relabel (Equiv.prodComm d₂ d₁), e.distr⟩
    refine ⟨n, hnpos, e', ?_, ?_⟩
    · apply MState.ext_m
      rw [Ensemble.mix_of]
      have hmixM := congrArg MState.m hmix
      rw [Ensemble.mix_of] at hmixM
      ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
      have hval := congrFun (congrFun hmixM (a₁, b₁)) (a₂, b₂)
      simp only [Matrix.sum_apply, Matrix.smul_apply] at hval ⊢
      change ∑ i : Fin n, (e'.distr i : ℝ) • (MState.pure (e'.states i)).m (b₁, a₁) (b₂, a₂) =
        σ.m (a₁, b₁) (a₂, b₂)
      rw [← hval]
      refine Finset.sum_congr rfl fun i _ => ?_
      rfl
    · apply le_of_eq
      apply NNReal.coe_injective
      change ∑ i : Fin n, (e'.distr i : ℝ) * Sᵥₙ (MState.pure (e'.states i)).traceRight =
          ∑ i : Fin n, (e.distr i : ℝ) * Sᵥₙ (MState.pure (e.states i)).traceRight
      refine Finset.sum_congr rfl fun i _ => ?_
      congr 1
      have htr : (MState.pure (e'.states i)).traceRight = (MState.pure (e.states i)).traceLeft := by
        apply MState.ext_m
        ext b₁ b₂
        rfl
      rw [htr, Sᵥₙ_of_partial_eq]
  apply le_antisymm (hle dA dB ρ)
  have h2 := hle dB dA ρ.SWAP
  simpa [MState.SWAP_SWAP] using h2

private lemma koashi_winter_le [Nonempty dA] [Nonempty dE] [Nonempty dB]
    (ψ : Ket (dA × dE × dB)) :
    let ρ := MState.pure ψ
    let ρAE : MState (dA × dE) := ρ.assoc'.traceRight
    let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dE dB)).traceRight
    let ρA : MState dA := ρ.traceRight
    (EoF ρAE : ℝ) + classicalCorr ρAB ≤ Sᵥₙ ρA := by
  let ρ := MState.pure ψ
  let ρAE : MState (dA × dE) := ρ.assoc'.traceRight
  let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dE dB)).traceRight
  let ρA : MState dA := ρ.traceRight
  have hρA_AB : ρAB.traceRight = ρA := by
    apply MState.ext_m
    ext a₁ a₂
    change ∑ b : dB, ∑ e : dE, ρ.m (a₁, e, b) (a₂, e, b) =
      ∑ eb : dE × dB, ρ.m (a₁, eb) (a₂, eb)
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hρAE_m : ∀ ae₁ ae₂ : dA × dE,
      ρAE.m ae₁ ae₂ = ∑ b : dB, ψ (ae₁.1, ae₁.2, b) * star (ψ (ae₂.1, ae₂.2, b)) := by
    intro ae₁ ae₂
    rfl
  have hρAB_m : ∀ a₁ a₂ : dA, ∀ b₁ b₂ : dB,
      ρAB.m (a₁, b₁) (a₂, b₂) = ∑ e : dE, ψ (a₁, e, b₁) * star (ψ (a₂, e, b₂)) := by
    intro a₁ a₂ b₁ b₂
    rfl
  have hJ_le : classicalCorr ρAB ≤ Sᵥₙ ρA - (EoF ρAE : ℝ) := by
    refine classicalCorr_le_of_forall ρAB fun n Λ => ?_
    rw [qMutualInfo_qcState_eq_povmHolevo]
    unfold povmHolevo
    rw [hρA_AB]
    have hEoF : (EoF ρAE : ℝ) ≤
        ∑ x : Fin n, (povmOutcomeProb ρAB Λ x : ℝ) * Sᵥₙ (postState ρAB Λ x) := by
      let ev : Fin n → dB → ℝ := fun x k => (Λ.mats x).H.eigenvalues k
      let u : Fin n → dB → dB → ℂ := fun x k b => (Λ.mats x).H.eigenvectorUnitary.val b k
      have hev_nn : ∀ x k, 0 ≤ ev x k := fun x k =>
        (HermitianMat.zero_le_iff.mp (Λ.nonneg x)).eigenvalues_nonneg k
      have hspec : ∀ x b₂ b₁,
          (Λ.mats x).mat b₂ b₁ = ∑ k : dB, u x k b₂ * ((ev x k : ℝ) : ℂ) * star (u x k b₁) := by
        intro x b₂ b₁
        have hs := (Λ.mats x).H.spectral_theorem
        have h1 := congrFun (congrFun hs b₂) b₁
        simpa [Unitary.conjStarAlgAut_apply, Matrix.mul_apply, Matrix.diagonal_apply,
          Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply, u, ev] using h1
      let w : Fin n → dB → (dA × dE) → ℂ := fun x k ae =>
        ((Real.sqrt (ev x k) : ℝ) : ℂ) * ∑ b : dB, ψ (ae.1, ae.2, b) * star (u x k b)
      let q : Fin n × dB → ℝ := fun xk => ∑ ae : dA × dE, ‖w xk.1 xk.2 ae‖ ^ 2
      have hq_nn : ∀ xk, 0 ≤ q xk := fun xk => Finset.sum_nonneg fun ae _ => sq_nonneg _
      have hw_sum_x : ∀ x a₁ a₂,
          ∑ k : dB, ∑ e : dE, w x k (a₁, e) * star (w x k (a₂, e)) =
            unnormPostMat ρAB (Λ.mats x) a₁ a₂ := by
        intro x a₁ a₂
        rw [unnormPostMat_apply]
        simp_rw [hρAB_m, hspec]
        have hterm : ∀ k : dB, ∀ e : dE,
            w x k (a₁, e) * star (w x k (a₂, e)) =
              ∑ b₁ : dB, ∑ b₂ : dB,
                ψ (a₁, e, b₁) * star (ψ (a₂, e, b₂)) *
                  (u x k b₂ * ((ev x k : ℝ) : ℂ) * star (u x k b₁)) := by
          intro k e
          have hsq : ((Real.sqrt (ev x k) : ℝ) : ℂ) * ((Real.sqrt (ev x k) : ℝ) : ℂ) =
              ((ev x k : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nn x k)]
          simp only [w, star_mul', star_sum, Complex.star_def, Complex.conj_ofReal,
            starRingEnd_self_apply]
          calc
            _ = ((ev x k : ℝ) : ℂ) *
                    ((∑ b₁ : dB, ψ (a₁, e, b₁) * starRingEnd ℂ (u x k b₁)) *
                      (∑ b₂ : dB, starRingEnd ℂ (ψ (a₂, e, b₂)) * u x k b₂)) := by
                  rw [← hsq]; ring
            _ = ∑ b₁ : dB, ∑ b₂ : dB,
                  ψ (a₁, e, b₁) * starRingEnd ℂ (ψ (a₂, e, b₂)) *
                    (u x k b₂ * ((ev x k : ℝ) : ℂ) * starRingEnd ℂ (u x k b₁)) := by
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b₁ _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b₂ _ => by ring
        simp_rw [hterm]
        have hLHS_flat2 :
            (∑ e : dE, ∑ b₁ : dB, ∑ b₂ : dB, ∑ k : dB,
              ψ (a₁, e, b₁) * star (ψ (a₂, e, b₂)) *
                (u x k b₂ * ((ev x k : ℝ) : ℂ) * star (u x k b₁))) =
            ∑ b₁ : dB, ∑ b₂ : dB, ∑ e : dE, ∑ k : dB,
              ψ (a₁, e, b₁) * star (ψ (a₂, e, b₂)) *
                (u x k b₂ * ((ev x k : ℝ) : ℂ) * star (u x k b₁)) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
        rw [Finset.sum_comm]
        have hstep1 :
            (∑ e : dE, ∑ k : dB, ∑ b₁ : dB, ∑ b₂ : dB,
              ψ (a₁, e, b₁) * star (ψ (a₂, e, b₂)) *
                (u x k b₂ * ((ev x k : ℝ) : ℂ) * star (u x k b₁))) =
            ∑ e : dE, ∑ b₁ : dB, ∑ b₂ : dB, ∑ k : dB,
              ψ (a₁, e, b₁) * star (ψ (a₂, e, b₂)) *
                (u x k b₂ * ((ev x k : ℝ) : ℂ) * star (u x k b₁)) := by
          refine Finset.sum_congr rfl fun e _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
        rw [hstep1, hLHS_flat2]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e _ => (Finset.mul_sum _ _ _).symm
      have hq_sum_x : ∀ x : Fin n, ∑ k : dB, q (x, k) = (povmOutcomeProb ρAB Λ x : ℝ) := by
        intro x
        apply Complex.ofReal_injective
        rw [← unnormPostMat_povm_trace ρAB Λ x]
        simp only [Matrix.trace, Matrix.diag_apply, ← hw_sum_x, q, Complex.ofReal_sum,
          Fintype.sum_prod_type]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun a _ =>
          Finset.sum_congr rfl fun e _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hq_sum : ∑ xk : Fin n × dB, q xk = 1 := by
        rw [Fintype.sum_prod_type]
        simp_rw [hq_sum_x]
        exact (povmOutcomeProb ρAB Λ).normalized
      have hw_sum_all : ∀ ae₁ ae₂ : dA × dE,
          ∑ x : Fin n, ∑ k : dB, w x k ae₁ * star (w x k ae₂) = ρAE.m ae₁ ae₂ := by
        intro ae₁ ae₂
        have hterm : ∀ x k,
            w x k ae₁ * star (w x k ae₂) =
              ∑ b₁ : dB, ∑ b₂ : dB,
                ψ (ae₁.1, ae₁.2, b₁) * star (ψ (ae₂.1, ae₂.2, b₂)) *
                  (u x k b₂ * ((ev x k : ℝ) : ℂ) * star (u x k b₁)) := by
          intro x k
          have hsq : ((Real.sqrt (ev x k) : ℝ) : ℂ) * ((Real.sqrt (ev x k) : ℝ) : ℂ) =
              ((ev x k : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, Real.mul_self_sqrt (hev_nn x k)]
          simp only [w, star_mul', star_sum, Complex.star_def, Complex.conj_ofReal,
            starRingEnd_self_apply]
          calc
            _ = ((ev x k : ℝ) : ℂ) *
                    ((∑ b₁ : dB, ψ (ae₁.1, ae₁.2, b₁) * starRingEnd ℂ (u x k b₁)) *
                      (∑ b₂ : dB, starRingEnd ℂ (ψ (ae₂.1, ae₂.2, b₂)) * u x k b₂)) := by
                  rw [← hsq]; ring
            _ = ∑ b₁ : dB, ∑ b₂ : dB,
                  ψ (ae₁.1, ae₁.2, b₁) * starRingEnd ℂ (ψ (ae₂.1, ae₂.2, b₂)) *
                    (u x k b₂ * ((ev x k : ℝ) : ℂ) * starRingEnd ℂ (u x k b₁)) := by
                  rw [Finset.sum_mul, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b₁ _ => ?_
                  rw [Finset.mul_sum, Finset.mul_sum]
                  refine Finset.sum_congr rfl fun b₂ _ => by ring
        simp_rw [hterm]
        have hper_x : ∀ x : Fin n,
            (∑ k : dB, ∑ b₁ : dB, ∑ b₂ : dB,
              ψ (ae₁.1, ae₁.2, b₁) * star (ψ (ae₂.1, ae₂.2, b₂)) *
                (u x k b₂ * ((ev x k : ℝ) : ℂ) * star (u x k b₁))) =
            ∑ b₁ : dB, ∑ b₂ : dB,
              ψ (ae₁.1, ae₁.2, b₁) * star (ψ (ae₂.1, ae₂.2, b₂)) * (Λ.mats x).mat b₂ b₁ := by
          intro x
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun b₂ _ => ?_
          rw [← Finset.mul_sum, ← hspec]
        simp_rw [hper_x]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b₁
          rw [Finset.sum_comm]
        have hΛ1 : ∀ b₂ b₁ : dB, ∑ x : Fin n, (Λ.mats x).mat b₂ b₁ = (1 : Matrix dB dB ℂ) b₂ b₁ := by
          intro b₂ b₁
          have h1 := congrArg (fun M : HermitianMat dB ℂ => M.mat b₂ b₁) Λ.normalized
          rw [HermitianMat.mat_finset_sum] at h1
          simpa [Matrix.sum_apply] using h1
        simp_rw [← Finset.mul_sum, hΛ1, Matrix.one_apply, mul_ite, mul_one, mul_zero]
        rw [hρAE_m]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b₂ _ hb; simp [hb]
        · simp
      let ae0 : dA × dE := (Classical.arbitrary dA, Classical.arbitrary dE)
      let defaultKet : Ket (dA × dE) :=
        ⟨fun ae => if ae = ae0 then 1 else 0, by
          rw [Finset.sum_eq_single ae0]
          · simp
          · intro ae _ ha; simp [ha]
          · simp⟩
      let φ : Fin n × dB → Ket (dA × dE) := fun xk =>
        if h0 : q xk = 0 then defaultKet
        else
          have hpos : 0 < q xk := lt_of_le_of_ne (hq_nn xk) (Ne.symm h0)
          ⟨fun ae => ((Real.sqrt (q xk) : ℝ)⁻¹ : ℂ) * w xk.1 xk.2 ae, by
            have h1 : ∑ ae : dA × dE, ‖((Real.sqrt (q xk) : ℝ)⁻¹ : ℂ) * w xk.1 xk.2 ae‖ ^ 2 =
                (q xk)⁻¹ * q xk := by
              calc
                ∑ ae : dA × dE, ‖((Real.sqrt (q xk) : ℝ)⁻¹ : ℂ) * w xk.1 xk.2 ae‖ ^ 2
                    = ∑ ae : dA × dE, (Real.sqrt (q xk))⁻¹ ^ 2 * ‖w xk.1 xk.2 ae‖ ^ 2 := by
                      refine Finset.sum_congr rfl fun ae _ => ?_
                      rw [norm_mul, mul_pow, norm_inv, Complex.norm_real,
                        Real.norm_of_nonneg (Real.sqrt_nonneg _)]
                _ = (Real.sqrt (q xk))⁻¹ ^ 2 * ∑ ae : dA × dE, ‖w xk.1 xk.2 ae‖ ^ 2 :=
                      (Finset.mul_sum _ _ _).symm
                _ = (q xk)⁻¹ * q xk := by rw [inv_pow, Real.sq_sqrt hpos.le]
            rw [h1, inv_mul_cancel₀ h0]⟩
      have hφ_outer : ∀ xk ae₁ ae₂,
          ((q xk : ℝ) : ℂ) * (MState.pure (φ xk)).m ae₁ ae₂ = w xk.1 xk.2 ae₁ * star (w xk.1 xk.2 ae₂) := by
        intro xk ae₁ ae₂
        by_cases h0 : q xk = 0
        · have hw0 : ∀ ae, w xk.1 xk.2 ae = 0 := by
            intro ae
            have hsq0 : ‖w xk.1 xk.2 ae‖ ^ 2 = 0 :=
              (Finset.sum_eq_zero_iff_of_nonneg fun z _ => sq_nonneg _).mp h0 ae (Finset.mem_univ ae)
            exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
          simp [h0, hw0]
        · have hpos : 0 < q xk := lt_of_le_of_ne (hq_nn xk) (Ne.symm h0)
          simp only [φ, h0, ↓reduceDIte, MState.pure_apply, Ket.apply, Complex.star_def,
            map_mul, map_inv₀, Complex.conj_ofReal]
          have hmul : ((q xk : ℝ) : ℂ) *
              (((Real.sqrt (q xk) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (q xk) : ℝ) : ℂ)⁻¹) = 1 := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le,
              mul_inv_cancel₀ (Complex.ofReal_ne_zero.mpr h0)]
          calc
            _ = (((q xk : ℝ) : ℂ) *
                    (((Real.sqrt (q xk) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (q xk) : ℝ) : ℂ)⁻¹)) *
                  (w xk.1 xk.2 ae₁ * starRingEnd ℂ (w xk.1 xk.2 ae₂)) := by ring
            _ = w xk.1 xk.2 ae₁ * starRingEnd ℂ (w xk.1 xk.2 ae₂) := by rw [hmul, one_mul]
      let N : ℕ := Fintype.card (Fin n × dB)
      have hNpos : 0 < N := Fintype.card_pos
      let eIdx : Fin N ≃ Fin n × dB := (Fintype.equivFin (Fin n × dB)).symm
      let distAll : ProbDistribution (Fin N) := ProbDistribution.mk'
        (f := fun j => q (eIdx j))
        (h₁ := fun j => hq_nn (eIdx j))
        (hN := by rw [Equiv.sum_comp eIdx q]; exact hq_sum)
      let peAll : PEnsemble (dA × dE) (Fin N) := ⟨fun j => φ (eIdx j), distAll⟩
      have hmixAll : Ensemble.mix (Ensemble.toMEnsemble peAll) = ρAE := by
        apply MState.ext_m
        rw [Ensemble.mix_of]
        ext ae₁ ae₂
        simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul]
        change ∑ j : Fin N, ((q (eIdx j) : ℝ) : ℂ) * (MState.pure (φ (eIdx j))).m ae₁ ae₂ =
          ρAE.m ae₁ ae₂
        rw [Equiv.sum_comp eIdx (fun xk => ((q xk : ℝ) : ℂ) * (MState.pure (φ xk)).m ae₁ ae₂)]
        simp_rw [hφ_outer]
        rw [Fintype.sum_prod_type]
        exact hw_sum_all ae₁ ae₂
      have hEoF_le : (EoF ρAE : ℝ) ≤
          ∑ x : Fin n, ∑ k : dB, q (x, k) * Sᵥₙ (MState.pure (φ (x, k))).traceRight := by
        have havg_nn : 0 ≤ ∑ x : Fin n, ∑ k : dB, q (x, k) * Sᵥₙ (MState.pure (φ (x, k))).traceRight :=
          Finset.sum_nonneg fun x _ => Finset.sum_nonneg fun k _ =>
            mul_nonneg (hq_nn (x, k)) (Sᵥₙ_nonneg _)
        have hroof : EoF ρAE ≤ ⟨∑ x : Fin n, ∑ k : dB,
            q (x, k) * Sᵥₙ (MState.pure (φ (x, k))).traceRight, havg_nn⟩ := by
          apply convex_roof_le
          refine ⟨N, hNpos, peAll, hmixAll, ?_⟩
          apply le_of_eq
          apply NNReal.coe_injective
          change ∑ j : Fin N, q (eIdx j) * Sᵥₙ (MState.pure (φ (eIdx j))).traceRight =
              ∑ x : Fin n, ∑ k : dB, q (x, k) * Sᵥₙ (MState.pure (φ (x, k))).traceRight
          rw [Equiv.sum_comp eIdx (fun xk => q xk * Sᵥₙ (MState.pure (φ xk)).traceRight),
            Fintype.sum_prod_type]
        exact_mod_cast hroof
      refine le_trans hEoF_le (Finset.sum_le_sum fun x _ => ?_)
      by_cases hp0 : (povmOutcomeProb ρAB Λ x : ℝ) = 0
      · have hqk0 : ∀ k : dB, q (x, k) = 0 := by
          have hsum0 : ∑ k : dB, q (x, k) = 0 := by rw [hq_sum_x x, hp0]
          intro k
          exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hq_nn (x, j)).mp hsum0 k (Finset.mem_univ k)
        simp [hp0, hqk0]
      · have hp_pos : 0 < (povmOutcomeProb ρAB Λ x : ℝ) :=
          lt_of_le_of_ne (povmOutcomeProb ρAB Λ x).zero_le (Ne.symm hp0)
        let r : ProbDistribution dB := ProbDistribution.mk'
          (f := fun k => q (x, k) / (povmOutcomeProb ρAB Λ x : ℝ))
          (h₁ := fun k => div_nonneg (hq_nn (x, k)) hp_pos.le)
          (hN := by rw [← Finset.sum_div, hq_sum_x x, div_self hp0])
        let meX : MEnsemble dA dB := ⟨fun k => (MState.pure (φ (x, k))).traceRight, r⟩
        have hmixX : Ensemble.mix meX = postState ρAB Λ x := by
          apply MState.ext_m
          rw [Ensemble.mix_of]
          have hsmul := smul_postState_eq_unnormPostMat ρAB Λ x
          have hne : ((povmOutcomeProb ρAB Λ x : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp0
          ext a₁ a₂
          apply mul_left_cancel₀ hne
          have hR := congrFun (congrFun hsmul a₁) a₂
          simp only [Matrix.smul_apply, smul_eq_mul] at hR
          rw [hR, ← hw_sum_x x a₁ a₂]
          simp only [Matrix.sum_apply, Matrix.smul_apply, Complex.real_smul, meX, r,
            ProbDistribution.mk', ProbDistribution.funlike_apply]
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          have hcancel : ((povmOutcomeProb ρAB Λ x : ℝ) : ℂ) *
              ((q (x, k) / (povmOutcomeProb ρAB Λ x : ℝ) : ℝ) : ℂ) = ((q (x, k) : ℝ) : ℂ) := by
            rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hp0]
          rw [← mul_assoc, hcancel]
          change ((q (x, k) : ℝ) : ℂ) * ∑ e : dE, (MState.pure (φ (x, k))).m (a₁, e) (a₂, e) =
            ∑ e : dE, w x k (a₁, e) * star (w x k (a₂, e))
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun e _ => hφ_outer (x, k) (a₁, e) (a₂, e)
        have hconc := Sᵥₙ_concave meX
        rw [hmixX] at hconc
        have hmul := mul_le_mul_of_nonneg_left hconc hp_pos.le
        rw [Finset.mul_sum] at hmul
        refine le_trans (le_of_eq ?_) hmul
        refine Finset.sum_congr rfl fun k _ => ?_
        change q (x, k) * Sᵥₙ (MState.pure (φ (x, k))).traceRight =
          (povmOutcomeProb ρAB Λ x : ℝ) *
            ((q (x, k) / (povmOutcomeProb ρAB Λ x : ℝ)) * Sᵥₙ (MState.pure (φ (x, k))).traceRight)
        rw [← mul_assoc, mul_div_cancel₀ _ hp0]
    linarith
  linarith

private lemma koashi_winter_ge [Nonempty dA] [Nonempty dE] [Nonempty dB]
    (ψ : Ket (dA × dE × dB)) :
    let ρ := MState.pure ψ
    let ρAE : MState (dA × dE) := ρ.assoc'.traceRight
    let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dE dB)).traceRight
    let ρA : MState dA := ρ.traceRight
    Sᵥₙ ρA ≤ (EoF ρAE : ℝ) + classicalCorr ρAB := by
  let ρ := MState.pure ψ
  let ρAE : MState (dA × dE) := ρ.assoc'.traceRight
  let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dE dB)).traceRight
  let ρA : MState dA := ρ.traceRight
  have hρA_AB : ρAB.traceRight = ρA := by
    apply MState.ext_m
    ext a₁ a₂
    change ∑ b : dB, ∑ e : dE, ρ.m (a₁, e, b) (a₂, e, b) =
      ∑ eb : dE × dB, ρ.m (a₁, eb) (a₂, eb)
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hρAE_m : ∀ ae₁ ae₂ : dA × dE,
      ρAE.m ae₁ ae₂ = ∑ b : dB, ψ (ae₁.1, ae₁.2, b) * star (ψ (ae₂.1, ae₂.2, b)) :=
    fun _ _ => rfl
  have hρAB_m : ∀ a₁ a₂ : dA, ∀ b₁ b₂ : dB,
      ρAB.m (a₁, b₁) (a₂, b₂) = ∑ e : dE, ψ (a₁, e, b₁) * star (ψ (a₂, e, b₂)) :=
    fun _ _ _ _ => rfl
  have hdiff_nn : 0 ≤ Sᵥₙ ρA - classicalCorr ρAB := by
    have hJ := (quantumDiscord_nonneg ρAB).2.2.1
    rw [hρA_AB] at hJ
    linarith
  suffices hroof : (⟨Sᵥₙ ρA - classicalCorr ρAB, hdiff_nn⟩ : ℝ≥0) ≤ EoF ρAE by
    have hR : Sᵥₙ ρA - classicalCorr ρAB ≤ (EoF ρAE : ℝ) := by exact_mod_cast hroof
    linarith
  apply le_convex_roof
  intro n hnpos e hmix
  let Ψ : Matrix (dA × dE) dB ℂ := Matrix.of fun ae b => ψ (ae.1, ae.2, b)
  have hρAE_Ψ : ρAE.m = Ψ * Ψᴴ := by
    ext ae₁ ae₂
    simp only [hρAE_m, Matrix.mul_apply, Matrix.conjTranspose_apply, Ψ, Matrix.of_apply]
  let lam : dA × dE → ℝ := ρAE.M.H.eigenvalues
  have hlam_nn : ∀ r, 0 ≤ lam r := fun r => ρAE.psd.eigenvalues_nonneg r
  let U : Matrix (dA × dE) (dA × dE) ℂ := ρAE.M.H.eigenvectorUnitary.val
  have hU_mul : U * Uᴴ = 1 := by
    simpa [U, Matrix.star_eq_conjTranspose] using
      Matrix.mem_unitaryGroup_iff.mp ρAE.M.H.eigenvectorUnitary.property
  have hU_diag : Uᴴ * ρAE.m * U = Matrix.diagonal (fun r => (lam r : ℂ)) := by
    have hspec := ρAE.M.H.conjStarAlgAut_star_eigenvectorUnitary
    simpa [U, lam, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose, Matrix.mul_assoc,
      Function.comp_def] using hspec
  let M : Matrix (dA × dE) dB ℂ := Uᴴ * Ψ
  have hMM : M * Mᴴ = Matrix.diagonal (fun r => (lam r : ℂ)) := by
    calc
      M * Mᴴ = Uᴴ * (Ψ * Ψᴴ) * U := by
        simp only [M, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.mul_assoc]
      _ = Uᴴ * ρAE.m * U := by rw [← hρAE_Ψ]
      _ = Matrix.diagonal (fun r => (lam r : ℂ)) := hU_diag
  have hM_zero : ∀ r, lam r = 0 → ∀ b, M r b = 0 := by
    intro r hr b
    have hdiag_r : ∑ b' : dB, ‖M r b'‖ ^ 2 = 0 := by
      have h1 := congrFun (congrFun hMM r) r
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply_eq, hr,
        Complex.ofReal_zero] at h1
      have h2 : ((∑ b' : dB, ‖M r b'‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← h1, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_eq_zero.mp h2
    have hsq0 : ‖M r b‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (f := fun b' : dB => ‖M r b'‖ ^ 2)
        fun b' _ => sq_nonneg _).mp hdiag_r b (Finset.mem_univ b)
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  let w : (dA × dE) → dB → ℂ := fun r b =>
    if lam r = 0 then 0 else ((Real.sqrt (lam r) : ℝ)⁻¹ : ℂ) * M r b
  have hw_orth : ∀ r₁ r₂ : dA × dE,
      ∑ b : dB, w r₁ b * star (w r₂ b) = if r₁ = r₂ ∧ lam r₁ ≠ 0 then 1 else 0 := by
    intro r₁ r₂
    by_cases h1 : lam r₁ = 0
    · simp [w, h1]
    · by_cases h2 : lam r₂ = 0
      · have hne : ¬ (r₁ = r₂ ∧ lam r₁ ≠ 0) := fun ⟨heq, hne1⟩ => hne1 (heq ▸ h2)
        simp [w, h2, hne]
      · have hM12 : ∑ b : dB, M r₁ b * star (M r₂ b) =
            if r₁ = r₂ then (lam r₁ : ℂ) else 0 := by
          simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] using
            congrFun (congrFun hMM r₁) r₂
        have hcalc : ∑ b : dB, w r₁ b * star (w r₂ b) =
            ((Real.sqrt (lam r₁) : ℝ)⁻¹ : ℂ) * ((Real.sqrt (lam r₂) : ℝ)⁻¹ : ℂ) *
              ∑ b : dB, M r₁ b * star (M r₂ b) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => ?_
          simp only [w, h1, h2, ↓reduceIte, star_mul', Complex.star_def, map_inv₀,
            Complex.conj_ofReal]
          ring
        rw [hcalc, hM12]
        by_cases heq : r₁ = r₂
        · subst heq
          simp only [↓reduceIte, ne_eq, h1, not_false_eq_true, and_self]
          rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn r₁),
            inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h1)]
        · simp [heq]
  have hΨ_reconstruct : ∀ ae b,
      Ψ ae b = ∑ r : dA × dE, U ae r * ((Real.sqrt (lam r) : ℝ) : ℂ) * w r b := by
    intro ae b
    have hUM : (U * M) ae b = Ψ ae b := by
      change (U * (Uᴴ * Ψ)) ae b = Ψ ae b
      rw [← Matrix.mul_assoc, hU_mul, Matrix.one_mul]
    rw [← hUM]
    simp only [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : lam r = 0
    · simp [w, hr, hM_zero r hr b]
    · simp only [w, hr, ↓reduceIte]
      have hsqrt_ne : ((Real.sqrt (lam r) : ℝ) : ℂ) ≠ 0 := by
        exact Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hlam_nn r) (Ne.symm hr)))
      calc
        U ae r * M r b = U ae r * (1 * M r b) := by rw [one_mul]
        _ = U ae r * ((((Real.sqrt (lam r) : ℝ) : ℂ) * ((Real.sqrt (lam r) : ℝ) : ℂ)⁻¹) * M r b) := by
              rw [mul_inv_cancel₀ hsqrt_ne]
        _ = U ae r * ((Real.sqrt (lam r) : ℝ) : ℂ) * (((Real.sqrt (lam r) : ℝ) : ℂ)⁻¹ * M r b) := by ring
  have hΨ_w : ∀ ae r,
      ∑ b : dB, Ψ ae b * star (w r b) = U ae r * ((Real.sqrt (lam r) : ℝ) : ℂ) := by
    intro ae r
    simp_rw [hΨ_reconstruct ae, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ r' : dA × dE,
        ∑ b : dB, U ae r' * ((Real.sqrt (lam r') : ℝ) : ℂ) * w r' b * star (w r b) =
          U ae r' * ((Real.sqrt (lam r') : ℝ) : ℂ) * (if r' = r ∧ lam r' ≠ 0 then 1 else 0) := by
      intro r'
      rw [← hw_orth r' r, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => by ring
    simp_rw [hinner]
    rw [Finset.sum_eq_single r]
    · by_cases hr : lam r = 0
      · simp [hr]
      · simp [hr]
    · intro r' _ hr'; simp [hr']
    · simp
  let c : Fin n → (dA × dE) → ℂ := fun i r => ∑ ae : dA × dE, star (U ae r) * (e.states i) ae
  have hc_sum : ∀ r₁ r₂ : dA × dE,
      ∑ i : Fin n, ((e.distr i : ℝ) : ℂ) * c i r₁ * star (c i r₂) =
        if r₁ = r₂ then (lam r₁ : ℂ) else 0 := by
    intro r₁ r₂
    have h1 := congrFun (congrFun hU_diag r₁) r₂
    have hmixM := congrArg MState.m hmix
    rw [Ensemble.mix_of] at hmixM
    rw [← hmixM] at h1
    simp only [Matrix.diagonal_apply] at h1
    rw [← h1]
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.sum_apply,
      Matrix.smul_apply, Complex.real_smul, c, star_sum, star_mul', star_star]
    change ∑ i : Fin n, ((e.distr i : ℝ) : ℂ) *
        (∑ ae₁ : dA × dE, star (U ae₁ r₁) * (e.states i) ae₁) *
        (∑ ae₂ : dA × dE, U ae₂ r₂ * star ((e.states i) ae₂)) =
      ∑ ae₂ : dA × dE, (∑ ae₁ : dA × dE, star (U ae₁ r₁) *
        (∑ i : Fin n, ((e.distr i : ℝ) : ℂ) * ((e.states i) ae₁ * star ((e.states i) ae₂)))) * U ae₂ r₂
    have hL : ∀ i : Fin n,
        ((e.distr i : ℝ) : ℂ) * (∑ ae₁ : dA × dE, star (U ae₁ r₁) * (e.states i) ae₁) *
          (∑ ae₂ : dA × dE, U ae₂ r₂ * star ((e.states i) ae₂)) =
        ∑ ae₂ : dA × dE, ∑ ae₁ : dA × dE,
          star (U ae₁ r₁) * (((e.distr i : ℝ) : ℂ) * ((e.states i) ae₁ * star ((e.states i) ae₂))) *
            U ae₂ r₂ := by
      intro i
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun ae₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun ae₁ _ => by ring
    simp_rw [hL]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun ae₂ _ => ?_
    rw [Finset.sum_comm, Finset.sum_mul]
    refine Finset.sum_congr rfl fun ae₁ _ => ?_
    rw [Finset.mul_sum, Finset.sum_mul]
  have hc_zero : ∀ r, lam r = 0 → ∀ i : Fin n,
      ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * c i r = 0 := by
    intro r hr i
    have hsum0 : ∑ j : Fin n, (e.distr j : ℝ) * ‖c j r‖ ^ 2 = 0 := by
      have h1 := hc_sum r r
      simp only [↓reduceIte, hr, Complex.ofReal_zero] at h1
      have h2 : ((∑ j : Fin n, (e.distr j : ℝ) * ‖c j r‖ ^ 2 : ℝ) : ℂ) = 0 := by
        rw [← h1, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [Complex.ofReal_mul, mul_assoc, Complex.star_def, Complex.mul_conj,
          Complex.normSq_eq_norm_sq]
      exact Complex.ofReal_eq_zero.mp h2
    have hterm0 : (e.distr i : ℝ) * ‖c i r‖ ^ 2 = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg (f := fun j : Fin n => (e.distr j : ℝ) * ‖c j r‖ ^ 2)
        fun j _ => mul_nonneg (e.distr j).zero_le (sq_nonneg _)).mp hsum0 i (Finset.mem_univ i)
    rcases mul_eq_zero.mp hterm0 with hp0 | hc0
    · simp [hp0]
    · have hci0 : c i r = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hc0)
      simp [hci0]
  let invS : (dA × dE) → ℂ := fun r => if lam r = 0 then 0 else ((Real.sqrt (lam r) : ℝ)⁻¹ : ℂ)
  have hinvS_star : ∀ r, star (invS r) = invS r := by
    intro r
    by_cases hr : lam r = 0
    · simp [invS, hr]
    · simp only [invS, hr, ↓reduceIte, Complex.star_def, map_inv₀, Complex.conj_ofReal]
  let v : Fin n → dB → ℂ := fun i b =>
    ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) *
      ∑ r : dA × dE, invS r * star (c i r) * w r b
  let Emat : Fin n → Matrix dB dB ℂ := fun i => Matrix.of fun b₁ b₂ => v i b₁ * star (v i b₂)
  have hEmat_psd : ∀ i : Fin n, (Emat i).PosSemidef := by
    intro i
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, fun z => ?_⟩
    · ext b₁ b₂
      simp only [Matrix.conjTranspose_apply, Emat, Matrix.of_apply, star_mul', star_star]
      exact mul_comm _ _
    · have hrew : star z ⬝ᵥ (Emat i *ᵥ z) =
          star (∑ b : dB, star (v i b) * z b) * (∑ b : dB, star (v i b) * z b) := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Emat, Matrix.of_apply,
          star_sum, star_mul', star_star, Finset.mul_sum, Finset.sum_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => by ring
      rw [hrew]
      exact star_mul_self_nonneg _
  let P : Matrix dB dB ℂ := Matrix.of fun b₁ b₂ =>
    ∑ r : dA × dE, (if lam r = 0 then (0 : ℂ) else 1) * (w r b₁ * star (w r b₂))
  have hSumE : ∑ i : Fin n, Emat i = P := by
    ext b₁ b₂
    simp only [Matrix.sum_apply, Emat, P, Matrix.of_apply]
    have hterm : ∀ i : Fin n,
        v i b₁ * star (v i b₂) =
        ∑ r₁ : dA × dE, ∑ r₂ : dA × dE,
          invS r₁ * invS r₂ * (((e.distr i : ℝ) : ℂ) * c i r₂ * star (c i r₁)) *
            (w r₁ b₁ * star (w r₂ b₂)) := by
      intro i
      have hsq : ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) =
          ((e.distr i : ℝ) : ℂ) := by
        rw [← Complex.ofReal_mul, Real.mul_self_sqrt (e.distr i).zero_le]
      have hstar_v : star (v i b₂) =
          ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) *
            ∑ r₂ : dA × dE, invS r₂ * c i r₂ * star (w r₂ b₂) := by
        simp only [v, star_mul', star_sum, star_star, hinvS_star]
        rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
      rw [hstar_v]
      simp only [v]
      calc
        ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * (∑ r₁ : dA × dE, invS r₁ * star (c i r₁) * w r₁ b₁) *
            (((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * ∑ r₂ : dA × dE, invS r₂ * c i r₂ * star (w r₂ b₂))
            = ((e.distr i : ℝ) : ℂ) *
                ((∑ r₁ : dA × dE, invS r₁ * star (c i r₁) * w r₁ b₁) *
                  (∑ r₂ : dA × dE, invS r₂ * c i r₂ * star (w r₂ b₂))) := by
              rw [← hsq]; ring
        _ = ∑ r₁ : dA × dE, ∑ r₂ : dA × dE,
              invS r₁ * invS r₂ * (((e.distr i : ℝ) : ℂ) * c i r₂ * star (c i r₁)) *
                (w r₁ b₁ * star (w r₂ b₂)) := by
              rw [Finset.sum_mul, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r₁ _ => ?_
              rw [Finset.mul_sum, Finset.mul_sum]
              refine Finset.sum_congr rfl fun r₂ _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ r₂ : dA × dE,
        (∑ i : Fin n,
          invS r₁ * invS r₂ * (((e.distr i : ℝ) : ℂ) * c i r₂ * star (c i r₁)) *
            (w r₁ b₁ * star (w r₂ b₂))) =
        if r₂ = r₁ then (if lam r₁ = 0 then (0 : ℂ) else 1) * (w r₁ b₁ * star (w r₁ b₂)) else 0 := by
      intro r₂
      have hfac :
          (∑ i : Fin n,
            invS r₁ * invS r₂ * (((e.distr i : ℝ) : ℂ) * c i r₂ * star (c i r₁)) *
              (w r₁ b₁ * star (w r₂ b₂))) =
          invS r₁ * invS r₂ *
            (∑ i : Fin n, ((e.distr i : ℝ) : ℂ) * c i r₂ * star (c i r₁)) *
            (w r₁ b₁ * star (w r₂ b₂)) := by
        symm
        rw [Finset.mul_sum, Finset.sum_mul]
      rw [hfac, hc_sum r₂ r₁]
      by_cases h21 : r₂ = r₁
      · subst h21
        simp only [↓reduceIte, invS]
        by_cases h1 : lam r₂ = 0
        · simp [h1]
        · simp only [h1, ↓reduceIte]
          have hinv : ((Real.sqrt (lam r₂) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (lam r₂) : ℝ) : ℂ)⁻¹ *
              ((lam r₂ : ℝ) : ℂ) = 1 := by
            rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (hlam_nn r₂),
              inv_mul_cancel₀ (Complex.ofReal_ne_zero.mpr h1)]
          rw [hinv, one_mul]
      · simp [h21]
    simp_rw [hinner]
    rw [Finset.sum_eq_single r₁]
    · simp
    · intro r₂ _ hr; simp [hr]
    · simp
  have hP_herm : P.IsHermitian := by
    ext b₁ b₂
    simp only [Matrix.conjTranspose_apply, P, Matrix.of_apply, star_sum, star_mul', star_star]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : lam r = 0
    · simp [hr]
    · simp only [hr, ↓reduceIte, star_one, one_mul]
      exact mul_comm _ _
  have hP_idem : P * P = P := by
    ext b₁ b₂
    simp only [Matrix.mul_apply, P, Matrix.of_apply]
    have hterm : ∀ b : dB,
        (∑ r₁ : dA × dE, (if lam r₁ = 0 then (0 : ℂ) else 1) * (w r₁ b₁ * star (w r₁ b))) *
          (∑ r₂ : dA × dE, (if lam r₂ = 0 then (0 : ℂ) else 1) * (w r₂ b * star (w r₂ b₂))) =
        ∑ r₁ : dA × dE, ∑ r₂ : dA × dE,
          (if lam r₁ = 0 then (0 : ℂ) else 1) * (if lam r₂ = 0 then (0 : ℂ) else 1) *
            (w r₁ b₁ * star (w r₂ b₂)) * (w r₂ b * star (w r₁ b)) := by
      intro b
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun r₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r₂ _ => by ring
    simp_rw [hterm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun r₁ _ => ?_
    rw [Finset.sum_comm]
    have hinner : ∀ r₂ : dA × dE,
        (∑ b : dB,
          (if lam r₁ = 0 then (0 : ℂ) else 1) * (if lam r₂ = 0 then (0 : ℂ) else 1) *
            (w r₁ b₁ * star (w r₂ b₂)) * (w r₂ b * star (w r₁ b))) =
        if r₂ = r₁ then (if lam r₁ = 0 then (0 : ℂ) else 1) * (w r₁ b₁ * star (w r₁ b₂)) else 0 := by
      intro r₂
      rw [← Finset.mul_sum, hw_orth r₂ r₁]
      by_cases h21 : r₂ = r₁
      · subst h21; by_cases h1 : lam r₂ = 0 <;> simp [h1]
      · simp [h21]
    simp_rw [hinner]
    rw [Finset.sum_eq_single r₁]
    · simp
    · intro r₂ _ hr; simp [hr]
    · simp
  have hRem_psd : ((1 : Matrix dB dB ℂ) - P).PosSemidef := by
    have hsq : ((1 : Matrix dB dB ℂ) - P)ᴴ * ((1 : Matrix dB dB ℂ) - P) = (1 : Matrix dB dB ℂ) - P := by
      rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_one, hP_herm]
      rw [Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
        Matrix.one_mul, hP_idem]
      abel
    rw [← hsq]
    exact Matrix.posSemidef_conjTranspose_mul_self _
  let Λmats : Fin (n + 1) → HermitianMat dB ℂ := fun x =>
    if hx : x.val < n then ⟨Emat ⟨x.val, hx⟩, (hEmat_psd ⟨x.val, hx⟩).1⟩
    else ⟨(1 : Matrix dB dB ℂ) - P, hRem_psd.1⟩
  let Λ : POVM (Fin (n + 1)) dB :=
    { mats := Λmats
      nonneg := fun x => by
        rw [HermitianMat.zero_le_iff]
        dsimp only [Λmats]
        split_ifs with hx
        · exact hEmat_psd ⟨x.val, hx⟩
        · exact hRem_psd
      normalized := by
        rw [HermitianMat.ext_iff, HermitianMat.mat_finset_sum]
        ext b₁ b₂
        simp only [Matrix.sum_apply, HermitianMat.mat_one]
        rw [Fin.sum_univ_castSucc]
        have hcast : ∑ i : Fin n, (Λmats (Fin.castSucc i)).mat b₁ b₂ = P b₁ b₂ := by
          have h1 : ∀ i : Fin n, (Λmats (Fin.castSucc i)).mat b₁ b₂ = Emat i b₁ b₂ := by
            intro i
            dsimp only [Λmats]
            simp only [Fin.val_castSucc, i.isLt, ↓reduceDIte]
            rfl
          simp_rw [h1]
          simpa [Matrix.sum_apply] using congrFun (congrFun hSumE b₁) b₂
        have hlast : (Λmats (Fin.last n)).mat b₁ b₂ = ((1 : Matrix dB dB ℂ) - P) b₁ b₂ := by
          dsimp only [Λmats]
          simp only [Fin.val_last, lt_self_iff_false, ↓reduceDIte]
          rfl
        rw [hcast, hlast, Matrix.sub_apply]
        ring }
  have hΨ_v : ∀ i : Fin n, ∀ ae : dA × dE,
      ∑ b : dB, Ψ ae b * star (v i b) =
        ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * (e.states i) ae := by
    intro i ae
    have hstar_v : ∀ b : dB, star (v i b) =
        ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) *
          ∑ r : dA × dE, invS r * c i r * star (w r b) := by
      intro b
      simp only [v, star_mul', star_sum, star_star, hinvS_star]
      rw [Complex.star_def, Complex.conj_ofReal, mul_comm]
    simp_rw [hstar_v]
    have hsum :
        (∑ b : dB, Ψ ae b * (((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) *
            ∑ r : dA × dE, invS r * c i r * star (w r b))) =
        ∑ r : dA × dE,
          invS r * c i r * ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) *
            (∑ b : dB, Ψ ae b * star (w r b)) := by
      have hstep : ∀ b : dB,
          Ψ ae b * (((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) *
            ∑ r : dA × dE, invS r * c i r * star (w r b)) =
          ∑ r : dA × dE,
            invS r * c i r * ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * (Ψ ae b * star (w r b)) := by
        intro b
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun r _ => by ring
      simp_rw [hstep]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => (Finset.mul_sum _ _ _).symm
    rw [hsum]
    have hterm : ∀ r : dA × dE,
        invS r * c i r * ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) *
            (∑ b : dB, Ψ ae b * star (w r b)) =
        ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * (U ae r * c i r) := by
      intro r
      rw [hΨ_w ae r]
      by_cases hr : lam r = 0
      · have hz := hc_zero r hr i
        simp only [invS, hr, ↓reduceIte, zero_mul]
        calc
          (0 : ℂ) = U ae r * (((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * c i r) := by
            rw [hz, mul_zero]
          _ = ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * (U ae r * c i r) := by ring
      · simp only [invS, hr, ↓reduceIte]
        have hne : ((Real.sqrt (lam r) : ℝ) : ℂ) ≠ 0 :=
          Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (lt_of_le_of_ne (hlam_nn r) (Ne.symm hr)))
        calc
          ((Real.sqrt (lam r) : ℝ) : ℂ)⁻¹ * c i r * ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) *
              (U ae r * ((Real.sqrt (lam r) : ℝ) : ℂ))
              = ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * (U ae r * c i r) *
                  (((Real.sqrt (lam r) : ℝ) : ℂ)⁻¹ * ((Real.sqrt (lam r) : ℝ) : ℂ)) := by ring
          _ = ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * (U ae r * c i r) := by
              rw [inv_mul_cancel₀ hne, mul_one]
    simp_rw [hterm, ← Finset.mul_sum]
    congr 1
    have hUc : ∑ r : dA × dE, U ae r * c i r = ((U * Uᴴ) *ᵥ fun x => (e.states i) x) ae := by
      simp only [c, Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply]
      have h1 : ∀ r : dA × dE,
          U ae r * ∑ ae' : dA × dE, star (U ae' r) * (e.states i) ae' =
          ∑ ae' : dA × dE, U ae r * star (U ae' r) * (e.states i) ae' := by
        intro r
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun ae' _ => by ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ae' _ => (Finset.sum_mul _ _ _).symm
    rw [hUc, hU_mul, Matrix.one_mulVec]
  have hunnorm_cast : ∀ i : Fin n,
      unnormPostMat ρAB (Λ.mats (Fin.castSucc i)) =
        ((e.distr i : ℝ) : ℂ) • (MState.pure (e.states i)).traceRight.m := by
    intro i
    ext a₁ a₂
    rw [unnormPostMat_apply]
    have hmat : (Λ.mats (Fin.castSucc i)).mat = Emat i := by
      simp [Λ, Λmats, Fin.val_castSucc, i.isLt]
    rw [hmat]
    change ∑ b₁ : dB, ∑ b₂ : dB,
        (∑ e' : dE, ψ (a₁, e', b₁) * star (ψ (a₂, e', b₂))) * (v i b₂ * star (v i b₁)) =
      ((e.distr i : ℝ) : ℂ) * ∑ e' : dE, (e.states i) (a₁, e') * star ((e.states i) (a₂, e'))
    have hLHS :
        (∑ b₁ : dB, ∑ b₂ : dB,
          (∑ e' : dE, ψ (a₁, e', b₁) * star (ψ (a₂, e', b₂))) * (v i b₂ * star (v i b₁))) =
        ∑ e' : dE, (∑ b₁ : dB, Ψ (a₁, e') b₁ * star (v i b₁)) *
          star (∑ b₂ : dB, Ψ (a₂, e') b₂ * star (v i b₂)) := by
      have h1 : ∀ b₁ b₂ : dB,
          (∑ e' : dE, ψ (a₁, e', b₁) * star (ψ (a₂, e', b₂))) * (v i b₂ * star (v i b₁)) =
          ∑ e' : dE, (Ψ (a₁, e') b₁ * star (v i b₁)) * star (Ψ (a₂, e') b₂ * star (v i b₂)) := by
        intro b₁ b₂
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun e' _ => ?_
        simp only [Ψ, Matrix.of_apply, star_mul', star_star]
        ring
      simp_rw [h1]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext b₂
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e' _ => ?_
      rw [Finset.sum_comm, star_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun b₁ _ => (Finset.mul_sum _ _ _).symm
    rw [hLHS]
    simp_rw [hΨ_v i]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e' _ => ?_
    simp only [star_mul', Complex.star_def, Complex.conj_ofReal]
    have hsq : ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) =
        ((e.distr i : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul, Real.mul_self_sqrt (e.distr i).zero_le]
    calc
      _ = (((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ) * ((Real.sqrt (e.distr i : ℝ) : ℝ) : ℂ)) *
              ((e.states i) (a₁, e') * starRingEnd ℂ ((e.states i) (a₂, e'))) := by ring
      _ = ((e.distr i : ℝ) : ℂ) * ((e.states i) (a₁, e') * starRingEnd ℂ ((e.states i) (a₂, e'))) := by
          rw [hsq]
  have hprob_cast : ∀ i : Fin n,
      (povmOutcomeProb ρAB Λ (Fin.castSucc i) : ℝ) = (e.distr i : ℝ) := by
    intro i
    apply Complex.ofReal_injective
    rw [← unnormPostMat_povm_trace ρAB Λ (Fin.castSucc i), hunnorm_cast i, Matrix.trace_smul,
      MState.tr', smul_eq_mul, mul_one]
  have hprob_last : (povmOutcomeProb ρAB Λ (Fin.last n) : ℝ) = 0 := by
    have htot := (povmOutcomeProb ρAB Λ).normalized
    rw [Fin.sum_univ_castSucc] at htot
    simp_rw [hprob_cast] at htot
    rw [e.distr.normalized] at htot
    linarith
  have hpost_cast : ∀ i : Fin n, (e.distr i : ℝ) ≠ 0 →
      postState ρAB Λ (Fin.castSucc i) = (MState.pure (e.states i)).traceRight := by
    intro i hi
    apply MState.ext_m
    have hsmul := smul_postState_eq_unnormPostMat ρAB Λ (Fin.castSucc i)
    rw [hprob_cast i, hunnorm_cast i] at hsmul
    have hne : ((e.distr i : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hi
    ext a₁ a₂
    exact mul_left_cancel₀ hne (by simpa [Matrix.smul_apply, smul_eq_mul] using congrFun (congrFun hsmul a₁) a₂)
  have hHolevo : qMutualInfo (qcState ρAB Λ) =
      Sᵥₙ ρA - ∑ i : Fin n, (e.distr i : ℝ) * Sᵥₙ (MState.pure (e.states i)).traceRight := by
    rw [qMutualInfo_qcState_eq_povmHolevo]
    unfold povmHolevo
    rw [hρA_AB, Fin.sum_univ_castSucc, hprob_last, zero_mul, add_zero]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [hprob_cast i]
    by_cases hi : (e.distr i : ℝ) = 0
    · simp [hi]
    · rw [hpost_cast i hi]
  have hle_J := qMutualInfo_qcState_le_classicalCorr ρAB Λ
  rw [hHolevo] at hle_J
  have hR : Sᵥₙ ρA - classicalCorr ρAB ≤
      ∑ i : Fin n, (e.distr i : ℝ) * Sᵥₙ (MState.pure (e.states i)).traceRight := by linarith
  exact_mod_cast hR

private lemma koashi_winter_one [Nonempty dA] [Nonempty dE] [Nonempty dB]
    (ψ : Ket (dA × dE × dB)) :
    let ρ := MState.pure ψ
    let ρAE : MState (dA × dE) := ρ.assoc'.traceRight
    let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dE dB)).traceRight
    let ρA : MState dA := ρ.traceRight
    (EoF ρAE : ℝ) + classicalCorr ρAB = Sᵥₙ ρA :=
  le_antisymm (koashi_winter_le ψ) (koashi_winter_ge ψ)

/-- Eqs. (5a)–(5b) of Xi–Lu–Wang–Li (2012) (Koashi–Winter monogamy relation, proved
unconditionally): for any tripartite pure state `|ψ⟩^{AEB}`,
`E_F(A:E) + J(A|B) = S(A)` and `E_F(E:A) + J(E|B) = S(E)`. -/
theorem koashi_winter [Nonempty dA] [Nonempty dE] [Nonempty dB]
    (ψ : Ket (dA × dE × dB)) :
    let ρ := MState.pure ψ
    let ρAE : MState (dA × dE) := ρ.assoc'.traceRight
    let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dE dB)).traceRight
    let ρEB : MState (dE × dB) := ρ.traceLeft
    (EoF ρAE : ℝ) + classicalCorr ρAB = Sᵥₙ ρ.traceRight ∧
      (EoF ρAE : ℝ) + classicalCorr ρEB = Sᵥₙ ρEB.traceRight := by
  let ρ := MState.pure ψ
  let ρAE : MState (dA × dE) := ρ.assoc'.traceRight
  let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dE dB)).traceRight
  let ρEB : MState (dE × dB) := ρ.traceLeft
  refine ⟨koashi_winter_one ψ, ?_⟩
  let swapAE : dE × dA × dB ≃ dA × dE × dB :=
    { toFun := fun x => (x.2.1, x.1, x.2.2)
      invFun := fun y => (y.2.1, y.1, y.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ψ' : Ket (dE × dA × dB) := ψ.relabel swapAE
  have h5b := koashi_winter_one ψ'
  dsimp only at h5b
  have h1 : (MState.pure ψ').assoc'.traceRight = ρAE.SWAP := by
    apply MState.ext_m
    ext ⟨e₁, a₁⟩ ⟨e₂, a₂⟩
    rfl
  have h2 : ((MState.pure ψ').relabel (swapMidRight dE dA dB)).traceRight = ρEB := by
    apply MState.ext_m
    ext ⟨e₁, b₁⟩ ⟨e₂, b₂⟩
    rfl
  have h3 : (MState.pure ψ').traceRight = ρEB.traceRight := by
    apply MState.ext_m
    ext e₁ e₂
    change ∑ ab : dA × dB, ψ (ab.1, e₁, ab.2) * star (ψ (ab.1, e₂, ab.2)) =
      ∑ b : dB, ∑ a : dA, ψ (a, e₁, b) * star (ψ (a, e₂, b))
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  rw [h1, h2, h3, EoF_symm] at h5b
  exact h5b

/-- Eq. (6) of Xi–Lu–Wang–Li (2012): for any tripartite pure state `|ψ⟩^{AEB}`,
`J(A|B) - J(E|B) = S(A) - S(E)`. -/
theorem classicalCorr_diff_tripartite_pure [Nonempty dA] [Nonempty dE] [Nonempty dB]
    (ψ : Ket (dA × dE × dB)) :
    let ρ := MState.pure ψ
    let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dE dB)).traceRight
    let ρEB : MState (dE × dB) := ρ.traceLeft
    classicalCorr ρAB - classicalCorr ρEB = Sᵥₙ ρ.traceRight - Sᵥₙ ρEB.traceRight := by
  have hkw := koashi_winter ψ
  linarith [hkw.1, hkw.2]

/-- Eqs. (7)–(8) of Xi–Lu–Wang–Li (2012): for any tripartite pure state `|ψ⟩^{AEB}`,
the quantum discord `D(A|B)` and complementary classical correlation `J(E|B)` obey the exact
trade-off `D(A|B) + J(E|B) = S(B)`, equivalently `J(E|B) = J̃(B/A)`. -/
theorem discord_classicalCorr_tradeoff_pure [Nonempty dA] [Nonempty dE] [Nonempty dB]
    (ψ : Ket (dA × dE × dB)) :
    let ρ := MState.pure ψ
    let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dE dB)).traceRight
    let ρEB : MState (dE × dB) := ρ.traceLeft
    quantumDiscord ρAB + classicalCorr ρEB = Sᵥₙ ρAB.traceLeft ∧
      classicalCorr ρEB = classicalCorrCapacity ρAB := by
  let ρ := MState.pure ψ
  let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dE dB)).traceRight
  let ρEB : MState (dE × dB) := ρ.traceLeft
  have hρA : ρAB.traceRight = ρ.traceRight := by
    apply MState.ext_m
    ext a₁ a₂
    change ∑ b : dB, ∑ e : dE, ρ.m (a₁, e, b) (a₂, e, b) =
      ∑ eb : dE × dB, ρ.m (a₁, eb) (a₂, eb)
    rw [Fintype.sum_prod_type]
    exact Finset.sum_comm
  have hSE : Sᵥₙ ρEB.traceRight = Sᵥₙ ρAB := by
    have hcomp := Sᵥₙ_pure_complement ψ (swapMidRight dA dE dB)
    have hL : ((MState.pure ψ).relabel (swapMidRight dA dE dB)).traceLeft = ρEB.traceRight := by
      apply MState.ext_m
      ext e₁ e₂
      change ∑ ab : dA × dB, ρ.m (ab.1, e₁, ab.2) (ab.1, e₂, ab.2) =
        ∑ b : dB, ∑ a : dA, ρ.m (a, e₁, b) (a, e₂, b)
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [← hL, hcomp]
  have h6 := classicalCorr_diff_tripartite_pure ψ
  have h7 : quantumDiscord ρAB + classicalCorr ρEB = Sᵥₙ ρAB.traceLeft := by
    unfold quantumDiscord qMutualInfo
    rw [hρA]
    linarith [h6, hSE]
  refine ⟨h7, ?_⟩
  unfold classicalCorrCapacity
  linarith

/-- Eq. (9) of Xi–Lu–Wang–Li (2012): discarding part of the unmeasured subsystem cannot increase
classical correlation, i.e., `J(C|B) ≤ J(CE|B)` for any tripartite state `ρ^{CEB}`. -/
theorem classicalCorr_data_processing_left (ρ : MState ((dC × dE) × dB)) :
    let ρCB : MState (dC × dB) := (ρ.relabel (swapRightAssoc dC dE dB)).traceRight
    classicalCorr ρCB ≤ classicalCorr ρ := by
  let ρCB : MState (dC × dB) := (ρ.relabel (swapRightAssoc dC dE dB)).traceRight
  refine classicalCorr_le_of_forall ρCB fun n Λ => ?_
  have hle_I : qMutualInfo (qcState ρCB Λ) ≤ qMutualInfo (qcState ρ Λ) := by
    let e3 : Fin n × dC × dE ≃ (dC × dE) × Fin n :=
      { toFun := fun x => ((x.2.1, x.2.2), x.1)
        invFun := fun y => (y.2, y.1.1, y.1.2)
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
    let ω : MState (Fin n × dC × dE) := (qcState ρ Λ).relabel e3
    have hssa := qMutualInfo_strong_subadditivity ω
    have hω_I : qMutualInfo ω = qMutualInfo (qcState ρ Λ) := by
      have hswap : ω = (qcState ρ Λ).SWAP := by
        apply MState.ext_m
        ext ⟨i₁, c₁, e₁⟩ ⟨i₂, c₂, e₂⟩
        rfl
      rw [hswap, qMutualInfo_symm]
    have hω_red : ω.assoc'.traceRight = (qcState ρCB Λ).SWAP := by
      apply MState.ext_m
      ext ⟨i₁, c₁⟩ ⟨i₂, c₂⟩
      change ∑ e' : dE, (qcState ρ Λ).m ((c₁, e'), i₁) ((c₂, e'), i₂) =
        (qcState ρCB Λ).m (c₁, i₁) (c₂, i₂)
      rw [qcState_m_apply]
      have hterm : ∀ e' : dE, (qcState ρ Λ).m ((c₁, e'), i₁) ((c₂, e'), i₂) =
          if i₁ = i₂ then unnormPostMat ρ (Λ.mats i₁) (c₁, e') (c₂, e') else 0 :=
        fun e' => qcState_m_apply ρ Λ (c₁, e') (c₂, e') i₁ i₂
      simp_rw [hterm]
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceIte, unnormPostMat_apply]
        have hCB_m : ∀ b₁ b₂ : dB, ρCB.m (c₁, b₁) (c₂, b₂) = ∑ e' : dE, ρ.m ((c₁, e'), b₁) ((c₂, e'), b₂) :=
          fun _ _ => rfl
        simp_rw [hCB_m, Finset.sum_mul]
        rw [Finset.sum_comm]
        conv_lhs =>
          arg 2; ext b₁
          rw [Finset.sum_comm]
      · simp [hi]
    rw [hω_I, hω_red, qMutualInfo_symm] at hssa
    exact hssa
  exact le_trans hle_I (qMutualInfo_qcState_le_classicalCorr ρ Λ)

/-- Eq. (10) of Xi–Lu–Wang–Li (2012): for any tripartite mixed state `ρ^{ACB}`,
`D(A|B) + J(C|B) ≤ S(B)`. -/
theorem discord_classicalCorr_tradeoff_mixed [Nonempty dA] [Nonempty dC] [Nonempty dB]
    (ρ : MState (dA × dC × dB)) :
    let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dC dB)).traceRight
    let ρCB : MState (dC × dB) := ρ.traceLeft
    quantumDiscord ρAB + classicalCorr ρCB ≤ Sᵥₙ ρAB.traceLeft := by
  let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dC dB)).traceRight
  let ρCB : MState (dC × dB) := ρ.traceLeft
  let dE := dA × dC × dB
  let e4 : dA × (dC × dE) × dB ≃ (dA × dC × dB) × dE :=
    { toFun := fun x => ((x.1, x.2.1.1, x.2.2), x.2.1.2)
      invFun := fun y => (y.1.1, (y.1.2.1, y.2), y.1.2.2)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ψ : Ket (dA × (dC × dE) × dB) := ρ.purify.relabel e4
  have h7 := (discord_classicalCorr_tradeoff_pure ψ).1
  have hAB_eq : ((MState.pure ψ).relabel (swapMidRight dA (dC × dE) dB)).traceRight = ρAB := by
    have hpur := ρ.purify_spec
    apply MState.ext_m
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change ∑ ce : dC × dE, (MState.pure ρ.purify).m ((a₁, ce.1, b₁), ce.2) ((a₂, ce.1, b₂), ce.2) =
      ∑ c : dC, ρ.m (a₁, c, b₁) (a₂, c, b₂)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun c _ => ?_
    exact congrFun (congrFun (congrArg MState.m hpur) (a₁, c, b₁)) (a₂, c, b₂)
  have hCB_eq :
      ((((MState.pure ψ).traceLeft).relabel (swapRightAssoc dC dE dB)).traceRight) = ρCB := by
    have hpur := ρ.purify_spec
    apply MState.ext_m
    ext ⟨c₁, b₁⟩ ⟨c₂, b₂⟩
    change ∑ e : dE, ∑ a : dA, (MState.pure ρ.purify).m ((a, c₁, b₁), e) ((a, c₂, b₂), e) =
      ∑ a : dA, ρ.m (a, c₁, b₁) (a, c₂, b₂)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrFun (congrFun (congrArg MState.m hpur) (a, c₁, b₁)) (a, c₂, b₂)
  have hdp := classicalCorr_data_processing_left (MState.pure ψ).traceLeft
  rw [hAB_eq] at h7
  rw [hCB_eq] at hdp
  linarith

/-- Eq. (11) of Xi–Lu–Wang–Li (2012): quantum discord is always upper-bounded by the von Neumann
entropy of the measured subsystem, `D(A|B) ≤ S(B)`. -/
theorem quantumDiscord_le_entropy_measured [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB)) :
    quantumDiscord ρ ≤ Sᵥₙ ρ.traceLeft := by
  let dE := dA × dB
  let ψ : Ket (dA × dE × dB) := ρ.purify.relabel (swapMidRight dA dE dB).symm
  have h7 := (discord_classicalCorr_tradeoff_pure ψ).1
  have hAB_eq : ((MState.pure ψ).relabel (swapMidRight dA dE dB)).traceRight = ρ := by
    have hrel : (MState.pure ψ).relabel (swapMidRight dA dE dB) = MState.pure ρ.purify := by
      apply MState.ext_m
      ext x y
      rfl
    rw [hrel]
    exact ρ.purify_spec
  rw [hAB_eq] at h7
  have hJ_nn := (quantumDiscord_nonneg (MState.pure ψ).traceLeft).1
  linarith

/-- Confirmed erratum `e001` (Sec. II, discussion after Eq. (2)): Xi–Lu–Wang–Li write
`ρ_i = Tr_B(E_i^B ρ^{AB})` without dividing by `p_i = Tr(E_i^B ρ^{AB})`. For the two-qubit
maximally mixed state and projective effect `E_0 = |0⟩⟨0|`, the unnormalized matrix has trace
`1 / 2 ≠ 1` and is therefore not a normalized density matrix. -/
theorem erratum_eq2_unnormalized_post_state :
    let ρ : MState (Fin 2 × Fin 2) := MState.uniform
    let E0 : HermitianMat (Fin 2) ℂ :=
      ⟨Matrix.single 0 0 (1 : ℂ), by
        rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
        ext i j; fin_cases i <;> fin_cases j <;> simp⟩
    (unnormPostMat ρ E0).trace = (1 / 2 : ℂ) ∧ (unnormPostMat ρ E0).trace ≠ 1 := by
  let ρ : MState (Fin 2 × Fin 2) := MState.uniform
  let E0 : HermitianMat (Fin 2) ℂ :=
    ⟨Matrix.single 0 0 (1 : ℂ), by
      rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
      ext i j; fin_cases i <;> fin_cases j <;> simp⟩
  have htr : (unnormPostMat ρ E0).trace = (1 / 2 : ℂ) := by
    have hρm : ∀ p q : Fin 2 × Fin 2, ρ.m p q = if p = q then (1 / 4 : ℂ) else 0 := by
      intro p q
      change Matrix.diagonal (fun x : Fin 2 × Fin 2 => ((ProbDistribution.uniform x : ℝ) : ℂ)) p q = _
      simp only [Matrix.diagonal_apply, ProbDistribution.uniform_def]
      by_cases h : p = q
      · simp [h]
      · simp [h]
    have hE0 : ∀ b₁ b₂ : Fin 2, E0.mat b₁ b₂ = if 0 = b₁ ∧ 0 = b₂ then 1 else 0 := by
      intro b₁ b₂
      change Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) b₁ b₂ = _
      simp [Matrix.single_apply]
    simp only [Matrix.trace, Matrix.diag_apply, unnormPostMat_apply, hρm, hE0, Fin.sum_univ_two]
    norm_num
  refine ⟨htr, ?_⟩
  rw [htr]
  norm_num

end KoashiWinterAndTradeoff

end

end QatlibQuantumInformation.Papers.DiscordUpper12
