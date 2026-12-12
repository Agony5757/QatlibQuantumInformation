module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import QuantumInfo.Entropy.SSA
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.States.Entanglement
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Tightening the tripartite quantum-memory-assisted entropic uncertainty relation (Dolatkhah–Haseli–Salimi–Khorashad 2020)

This module formalizes and audits the mathematical claims of
H. Dolatkhah, S. Haseli, S. Salimi, and A. S. Khorashad,
*Tightening the tripartite quantum memory assisted entropic uncertainty relation*,
arXiv:2005.02109v2 (2020; Phys. Rev. A 102, 052227):

- Exact tripartite entropy identities and intermediate bounds Eqs. (10)–(12) derived from
  Berta's memory-free entropic uncertainty relation Eq. (4), using genuine Qatlib `MState`,
  `Sᵥₙ`, `qConditionalEnt`, `qMutualInfo`, and `Sᵥₙ_weak_monotonicity` (Eq. (25)).
- **Corrected Theorem 1**: combining Renes–Boileau/Berta Eq. (6) with Eq. (12) yields
  `S(X|B) + S(Z|C) ≥ q_MU + max{0, (S(A|B) + S(A|C))/2 + δ}`, together with the exact
  algebraic identity `(S(A|B) + S(A|C))/2 + δ = S(A) - I(X:B) - I(Z:C)`.
- **Valid regimes for printed Eq. (9)**: proves unconditionally that printed Eq. (9)
  (`q_MU + (S(A|B) + S(A|C))/2 + max{0, δ}`) holds whenever `0 ≤ δ`, and for every pure
  tripartite state `|ψ⟩_{ABC}` (where `S(A|B) + S(A|C) = 0`), plus the exact tightness
  criterion Eq. (14) and comparison with Ming et al. Eqs. (7)–(8).
- **Formal counterexample refuting printed Theorem 1 Eq. (9)/(13), Sec. IV.A Eq. (23), and
  Sec. IV.B SSA saturation (erratum `e001`)**: constructs the explicit 3-qubit classical-product
  density matrix `ρ_{ABC} = (1/2)(|000⟩⟨000| + |110⟩⟨110|)` as an `MState (Fin 2 × Fin 2 × Fin 2)`
  with complementary Pauli projective measurements `X = σ_z` and `Z = σ_x` (`q_MU = log 2`),
  proving directly via `Sᵥₙ` that:
  1. `S(X|B) + S(Z|C) = log 2 < (3/2) log 2 = q_MU + (S(A|B) + S(A|C))/2 + max{0, δ}`,
  2. Printed QSK bound Eq. (23) gives `(log 2)/2 > 0 = S(Z|E) - S(Z|B)` (exceeding the true
     Devetak–Winter rate on a separable classical state),
  3. `S(X|B) + S(Z|C) - q_MU - max{0, δ} = 0` while `(S(A|B) + S(A|C))/2 = (log 2)/2 ≠ 0`,
     refuting the Sec. IV.B SSA-equality criterion.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.TripartEUR20

open scoped BigOperators Matrix ComplexOrder

section GeneralTripartiteBounds

variable {dA dB dC dX dZ : Type}
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype dC] [DecidableEq dC]
variable [Fintype dX] [DecidableEq dX]
variable [Fintype dZ] [DecidableEq dZ]

/-- Bipartite `AB` marginal of a tripartite state `ρ_{ABC} : MState (dA × dB × dC)`. -/
def margAB (ρ : MState (dA × dB × dC)) : MState (dA × dB) :=
  ρ.assoc'.traceRight

/-- Bipartite `AC` marginal of a tripartite state `ρ_{ABC} : MState (dA × dB × dC)`. -/
def margAC (ρ : MState (dA × dB × dC)) : MState (dA × dC) :=
  ρ.SWAP.assoc.traceLeft.SWAP

/-- Single-party `A` marginal of a tripartite state `ρ_{ABC}`. -/
def margA (ρ : MState (dA × dB × dC)) : MState dA :=
  ρ.traceRight

/-- Dolatkhah–Haseli–Salimi–Khorashad correction term
`δ = (I(A:B) + I(A:C)) / 2 - [I(X:B) + I(Z:C)]` (Theorem 1, Eq. (9)). -/
def deltaTerm (ρ : MState (dA × dB × dC)) (ρXB : MState (dX × dB)) (ρZC : MState (dZ × dC)) : ℝ :=
  (qMutualInfo (margAB ρ) + qMutualInfo (margAC ρ)) / 2 - (qMutualInfo ρXB + qMutualInfo ρZC)

/-- Exact identity `S(A|B) = S(A) - I(A:B)` for any bipartite `MState`. -/
theorem qConditionalEnt_eq_marginal_sub_qMutualInfo (σ : MState (dA × dB)) :
    qConditionalEnt σ = Sᵥₙ σ.traceRight - qMutualInfo σ := by
  simp only [qConditionalEnt, qMutualInfo]
  ring

private lemma margAB_traceRight (ρ : MState (dA × dB × dC)) :
    (margAB ρ).traceRight = margA ρ := by
  simp [margAB, margA, MState.traceRight_right_assoc']

private lemma margAC_traceRight (ρ : MState (dA × dB × dC)) :
    (margAC ρ).traceRight = margA ρ := by
  simp [margAC, margA, MState.traceRight_SWAP, MState.traceLeft_left_assoc, MState.traceLeft_SWAP]

/-- **Weak monotonicity / SSA conditional-entropy form (Eq. (25))**:
`(S(A|B) + S(A|C)) / 2 ≥ 0` for every finite-dimensional tripartite state `ρ_{ABC}`. -/
theorem weak_monotonicity_half_nonneg (ρ : MState (dA × dB × dC)) :
    0 ≤ (qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 := by
  have h := Sᵥₙ_weak_monotonicity ρ
  dsimp only [margAB, margAC] at *
  linarith

/-- Exact algebraic identity:
`(S(A|B) + S(A|C)) / 2 + δ = S(A) - I(X:B) - I(Z:C)`. -/
theorem half_cond_add_delta_eq (ρ : MState (dA × dB × dC))
    (ρXB : MState (dX × dB)) (ρZC : MState (dZ × dC)) :
    (qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 + deltaTerm ρ ρXB ρZC =
      Sᵥₙ (margA ρ) - qMutualInfo ρXB - qMutualInfo ρZC := by
  have hAB : qConditionalEnt (margAB ρ) + qMutualInfo (margAB ρ) = Sᵥₙ (margA ρ) := by
    rw [qConditionalEnt_eq_marginal_sub_qMutualInfo, margAB_traceRight]
    ring
  have hAC : qConditionalEnt (margAC ρ) + qMutualInfo (margAC ρ) = Sᵥₙ (margA ρ) := by
    rw [qConditionalEnt_eq_marginal_sub_qMutualInfo, margAC_traceRight]
    ring
  simp only [deltaTerm]
  linarith

/-- **Intermediate tripartite bounds Eqs. (10), (11), and (12)**:
from Berta's memory-free uncertainty relation `q_MU + S(A) ≤ H(X) + H(Z)` (Eq. (4)),
all three inequalities Eqs. (10), (11), and (12) follow unconditionally for every
tripartite state `ρ_{ABC}` and post-measurement states `ρ_{XB}, ρ_{ZC}`. -/
theorem eq10_eq11_eq12_tripartite_bounds (ρ : MState (dA × dB × dC))
    (ρXB : MState (dX × dB)) (ρZC : MState (dZ × dC)) {qMU : ℝ}
    (hEq4 : qMU + Sᵥₙ (margA ρ) ≤ Sᵥₙ ρXB.traceRight + Sᵥₙ ρZC.traceRight) :
    qMU + qConditionalEnt (margAB ρ) + qMutualInfo (margAB ρ) -
        (qMutualInfo ρXB + qMutualInfo ρZC) ≤ qConditionalEnt ρXB + qConditionalEnt ρZC ∧
    qMU + qConditionalEnt (margAC ρ) + qMutualInfo (margAC ρ) -
        (qMutualInfo ρXB + qMutualInfo ρZC) ≤ qConditionalEnt ρXB + qConditionalEnt ρZC ∧
    qMU + (qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 +
        deltaTerm ρ ρXB ρZC ≤ qConditionalEnt ρXB + qConditionalEnt ρZC := by
  have hXB := qConditionalEnt_eq_marginal_sub_qMutualInfo ρXB
  have hZC := qConditionalEnt_eq_marginal_sub_qMutualInfo ρZC
  have hAB : qConditionalEnt (margAB ρ) + qMutualInfo (margAB ρ) = Sᵥₙ (margA ρ) := by
    rw [qConditionalEnt_eq_marginal_sub_qMutualInfo, margAB_traceRight]; ring
  have hAC : qConditionalEnt (margAC ρ) + qMutualInfo (margAC ρ) = Sᵥₙ (margA ρ) := by
    rw [qConditionalEnt_eq_marginal_sub_qMutualInfo, margAC_traceRight]; ring
  have h12 := half_cond_add_delta_eq ρ ρXB ρZC
  refine ⟨by linarith, by linarith, by linarith⟩

/-- **Corrected Theorem 1 (valid tightening of Renes–Boileau/Berta Eq. (6))**:
combining Renes–Boileau/Berta Eq. (6) (`q_MU ≤ S(X|B) + S(Z|C)`) with Eq. (12) yields
`q_MU + max 0 ((S(A|B) + S(A|C))/2 + δ) ≤ S(X|B) + S(Z|C)`,
which is strictly stronger than Eq. (6) whenever `S(A) > I(X:B) + I(Z:C)`. -/
theorem corrected_theorem1_tripartite_qma_eur (ρ : MState (dA × dB × dC))
    (ρXB : MState (dX × dB)) (ρZC : MState (dZ × dC)) {qMU : ℝ}
    (hEq4 : qMU + Sᵥₙ (margA ρ) ≤ Sᵥₙ ρXB.traceRight + Sᵥₙ ρZC.traceRight)
    (hEq6 : qMU ≤ qConditionalEnt ρXB + qConditionalEnt ρZC) :
    qMU + max 0 ((qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 +
      deltaTerm ρ ρXB ρZC) ≤ qConditionalEnt ρXB + qConditionalEnt ρZC := by
  have h12 := (eq10_eq11_eq12_tripartite_bounds ρ ρXB ρZC hEq4).2.2
  rcases le_total 0 ((qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 +
    deltaTerm ρ ρXB ρZC) with h | h
  · rw [max_eq_right h]; linarith
  · rw [max_eq_left h]; linarith

/-- For any pure tripartite state `|ψ⟩_{ABC}`, `S(A|B) + S(A|C) = 0` unconditionally. -/
theorem pure_tripartite_sum_cond_eq_zero (ψ : Ket (dA × dB × dC)) :
    qConditionalEnt (margAB (MState.pure ψ)) + qConditionalEnt (margAC (MState.pure ψ)) = 0 := by
  let ρ := MState.pure ψ
  have hAB_eq_C : Sᵥₙ (margAB ρ) = Sᵥₙ (margAC ρ).traceLeft := by
    have h1 := Sᵥₙ_pure_complement ψ (Equiv.prodAssoc dA dB dC)
    have hR : ((MState.pure ψ).relabel (Equiv.prodAssoc dA dB dC)).traceRight = margAB ρ := by
      ext i j
      simp [margAB, ρ, MState.assoc', MState.relabel, MState.traceRight, MState.SWAP, MState.assoc,
        HermitianMat.traceRight, Matrix.traceRight, HermitianMat.reindex, Matrix.reindex,
        Matrix.submatrix]
    have hL : ((MState.pure ψ).relabel (Equiv.prodAssoc dA dB dC)).traceLeft =
        (margAC ρ).traceLeft := by
      ext i j
      simp [margAC, ρ, MState.relabel, MState.traceLeft, MState.SWAP, MState.assoc,
        HermitianMat.traceLeft, Matrix.traceLeft, HermitianMat.reindex, Matrix.reindex,
        Matrix.submatrix]
      rw [Fintype.sum_prod_type, Finset.sum_comm]
    rw [hR, hL] at h1
    exact h1.symm
  have hAC_eq_B : Sᵥₙ (margAC ρ) = Sᵥₙ (margAB ρ).traceLeft := by
    let e : (dA × dC) × dB ≃ dA × dB × dC :=
      { toFun := fun p => (p.1.1, p.2, p.1.2)
        invFun := fun p => ((p.1, p.2.2), p.2.1)
        left_inv := fun ⟨⟨_, _⟩, _⟩ => rfl
        right_inv := fun ⟨_, _, _⟩ => rfl }
    have h1 := Sᵥₙ_pure_complement ψ e
    have hR : ((MState.pure ψ).relabel e).traceRight = margAC ρ := by
      ext i j
      simp [margAC, ρ, e, MState.relabel, MState.traceRight, MState.traceLeft, MState.SWAP,
        MState.assoc, HermitianMat.traceRight, HermitianMat.traceLeft, Matrix.traceRight,
        Matrix.traceLeft, HermitianMat.reindex, Matrix.reindex, Matrix.submatrix]
    have hL : ((MState.pure ψ).relabel e).traceLeft = (margAB ρ).traceLeft := by
      ext i j
      simp [margAB, ρ, e, MState.relabel, MState.traceRight, MState.traceLeft, MState.assoc',
        MState.SWAP, MState.assoc, HermitianMat.traceRight, HermitianMat.traceLeft,
        Matrix.traceRight, Matrix.traceLeft, HermitianMat.reindex, Matrix.reindex,
        Matrix.submatrix]
      rw [Fintype.sum_prod_type]
    rw [hR, hL] at h1
    exact h1.symm
  simp only [qConditionalEnt]
  linarith

/-- **Valid regimes for printed Theorem 1 Eq. (9)**:
the printed inequality `S(X|B) + S(Z|C) ≥ q_MU + (S(A|B) + S(A|C))/2 + max{0, δ}`
holds unconditionally (given Eqs. (4) & (6)) whenever EITHER `0 ≤ δ` OR `ρ` is a pure
tripartite state `MState.pure ψ`. -/
theorem printed_theorem1_valid_when_delta_nonneg_or_pure (ρ : MState (dA × dB × dC))
    (ρXB : MState (dX × dB)) (ρZC : MState (dZ × dC)) {qMU : ℝ}
    (hEq4 : qMU + Sᵥₙ (margA ρ) ≤ Sᵥₙ ρXB.traceRight + Sᵥₙ ρZC.traceRight)
    (hEq6 : qMU ≤ qConditionalEnt ρXB + qConditionalEnt ρZC)
    (hregime : 0 ≤ deltaTerm ρ ρXB ρZC ∨ ∃ ψ : Ket (dA × dB × dC), ρ = MState.pure ψ) :
    qMU + (qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 +
      max 0 (deltaTerm ρ ρXB ρZC) ≤ qConditionalEnt ρXB + qConditionalEnt ρZC := by
  have h12 := (eq10_eq11_eq12_tripartite_bounds ρ ρXB ρZC hEq4).2.2
  rcases hregime with hδ | ⟨ψ, rfl⟩
  · rw [max_eq_right hδ]; exact h12
  · have hsum0 := pure_tripartite_sum_cond_eq_zero ψ
    rw [hsum0, zero_div, add_zero]
    rw [hsum0, zero_div, add_zero] at h12
    rcases le_total 0 (deltaTerm (MState.pure ψ) ρXB ρZC) with h | h
    · rw [max_eq_right h]; exact h12
    · rw [max_eq_left h]; linarith

/-- **Exact tightness criterion (Sec. II, Eq. (14))**:
whenever `H(X) + H(Z) = q_MU + S(A)` (for instance, complementary observables with `X`
minimally disturbing `A` so `H(X) = S(A)` and `H(Z) = q_MU = log d`), Eq. (12) holds
with exact equality. -/
theorem eq14_tightness_criterion (ρ : MState (dA × dB × dC))
    (ρXB : MState (dX × dB)) (ρZC : MState (dZ × dC)) {qMU : ℝ}
    (hEq14 : Sᵥₙ ρXB.traceRight + Sᵥₙ ρZC.traceRight = qMU + Sᵥₙ (margA ρ)) :
    qConditionalEnt ρXB + qConditionalEnt ρZC =
      qMU + (qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 +
        deltaTerm ρ ρXB ρZC := by
  have hXB := qConditionalEnt_eq_marginal_sub_qMutualInfo ρXB
  have hZC := qConditionalEnt_eq_marginal_sub_qMutualInfo ρZC
  have h12 := half_cond_add_delta_eq ρ ρXB ρZC
  linarith

/-- **Comparison with Ming et al. Eqs. (7)–(8)**:
letting `Δ_Ming = q_MU + 2 S(A) - (I(A:B) + I(A:C)) + (I(Z:B) + I(X:C)) - H(X) - H(Z)` (Eq. 8),
the difference between the valid Eq. (12) lower bound and Ming et al.'s `q_MU + Δ_Ming` is
`(H(X) + H(Z) - q_MU - S(A)) + (I(A:B) + I(A:C) - I(X:B) - I(Z:C) - I(Z:B) - I(X:C))`. -/
theorem ming_vs_eq12_difference (ρ : MState (dA × dB × dC))
    (ρXB : MState (dX × dB)) (ρZC : MState (dZ × dC))
    (I_ZB I_XC qMU : ℝ) :
    let ΔMing := qMU + 2 * Sᵥₙ (margA ρ) - (qMutualInfo (margAB ρ) + qMutualInfo (margAC ρ)) +
      (I_ZB + I_XC) - Sᵥₙ ρXB.traceRight - Sᵥₙ ρZC.traceRight
    (qMU + (qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 + deltaTerm ρ ρXB ρZC) -
      (qMU + ΔMing) =
    (Sᵥₙ ρXB.traceRight + Sᵥₙ ρZC.traceRight - qMU - Sᵥₙ (margA ρ)) +
      (qMutualInfo (margAB ρ) + qMutualInfo (margAC ρ) -
        qMutualInfo ρXB - qMutualInfo ρZC - I_ZB - I_XC) := by
  have h12 := half_cond_add_delta_eq ρ ρXB ρZC
  dsimp only
  linarith

end GeneralTripartiteBounds

section CounterexampleErratum

/-- Probability `1/2`. -/
def halfProb : Prob := ⟨1 / 2, by norm_num, by norm_num⟩

/-- Probability `1/4`. -/
def quarterProb : Prob := ⟨1 / 4, by norm_num, by norm_num⟩

/-- Probability `1`. -/
def oneProb : Prob := ⟨1, by norm_num, by norm_num⟩

/-- Classical distribution on `Fin 2 × Fin 2 × Fin 2` placing probability `1/2` on `(0,0,0)` and
`1/2` on `(1,1,0)`, representing the 3-qubit classical-product state
`ρ_{ABC} = (1/2)(|000⟩⟨000| + |110⟩⟨110|)`. -/
def counterexampleDist : ProbDistribution (Fin 2 × Fin 2 × Fin 2) :=
  ⟨fun t => if t.1 = t.2.1 ∧ t.2.2 = 0 then halfProb else 0, by
    rw [Fintype.sum_prod_type]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two, halfProb]
    norm_num⟩

/-- Classical correlated 2-qubit distribution `(1/2)(|00⟩⟨00| + |11⟩⟨11|)`. -/
def classicalCorrABDist : ProbDistribution (Fin 2 × Fin 2) :=
  ⟨fun t => if t.1 = t.2 then halfProb else 0, by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, halfProb]
    norm_num⟩

/-- Classical product distribution `(I_2 / 2) ⊗ |0⟩⟨0|` on `Fin 2 × Fin 2`. -/
def halfTimesZeroDist : ProbDistribution (Fin 2 × Fin 2) :=
  ⟨fun t => if t.2 = 0 then halfProb else 0, by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, halfProb]
    norm_num⟩

/-- Uniform 2-qubit classical distribution `(I_2 / 2) ⊗ (I_2 / 2)` on `Fin 2 × Fin 2`. -/
def uniformTwoQubitDist : ProbDistribution (Fin 2 × Fin 2) :=
  ⟨fun _ => quarterProb, by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, quarterProb]
    norm_num⟩

/-- Deterministic classical distribution `|0⟩⟨0|` on `Fin 2`. -/
def zeroQubitDist : ProbDistribution (Fin 2) :=
  ⟨fun x => if x = 0 then oneProb else 0, by
    simp only [Fin.sum_univ_two, oneProb]
    norm_num⟩

/-- The explicit 3-qubit counterexample state `ρ_{ABC} = (1/2)(|000⟩⟨000| + |110⟩⟨110|)`. -/
def counterexampleState : MState (Fin 2 × Fin 2 × Fin 2) :=
  MState.ofClassical counterexampleDist

/-- Post-measurement state `ρ_{XB}` after measuring `X = σ_z` on `A` of `ρ_{AB}`. -/
def counterexampleRhoXB : MState (Fin 2 × Fin 2) :=
  MState.ofClassical classicalCorrABDist

/-- Post-measurement state `ρ_{ZC}` after measuring `Z = σ_x` on `A` of `ρ_{AC}`. -/
def counterexampleRhoZC : MState (Fin 2 × Fin 2) :=
  MState.ofClassical halfTimesZeroDist

/-- Post-measurement state `ρ_{ZB}` after measuring `Z = σ_x` on `A` of `ρ_{AB}`. -/
def counterexampleRhoZB : MState (Fin 2 × Fin 2) :=
  MState.ofClassical uniformTwoQubitDist

private lemma Sᵥₙ_uniform_fin2 : Sᵥₙ (MState.uniform (d := Fin 2)) = Real.log 2 := by
  rw [MState.uniform, Sᵥₙ_ofClassical]
  simp [Hₛ, H₁, Real.negMulLog, ProbDistribution.uniform_def]

private lemma Sᵥₙ_zeroQubit : Sᵥₙ (MState.ofClassical zeroQubitDist) = 0 := by
  rw [Sᵥₙ_ofClassical]
  simp [Hₛ, H₁, Real.negMulLog, zeroQubitDist, oneProb, Fin.sum_univ_two]

private lemma Sᵥₙ_classicalCorrAB : Sᵥₙ (MState.ofClassical classicalCorrABDist) = Real.log 2 := by
  rw [Sᵥₙ_ofClassical]
  simp only [Hₛ, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [H₁, Real.negMulLog, classicalCorrABDist, halfProb]
  ring

private lemma Sᵥₙ_halfTimesZero : Sᵥₙ (MState.ofClassical halfTimesZeroDist) = Real.log 2 := by
  rw [Sᵥₙ_ofClassical]
  simp only [Hₛ, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [H₁, Real.negMulLog, halfTimesZeroDist, halfProb]
  ring

private lemma Sᵥₙ_uniformTwoQubit :
    Sᵥₙ (MState.ofClassical uniformTwoQubitDist) = 2 * Real.log 2 := by
  rw [Sᵥₙ_ofClassical]
  have hlog4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
    have : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [this, Real.log_pow]
    ring
  simp only [Hₛ, Fintype.sum_prod_type, Fin.sum_univ_two]
  simp [H₁, Real.negMulLog, uniformTwoQubitDist, quarterProb]
  linarith

private lemma counterexample_margAB_eq :
    margAB counterexampleState = MState.ofClassical classicalCorrABDist := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [margAB, counterexampleState, MState.ofClassical, counterexampleDist, classicalCorrABDist,
      halfProb, MState.assoc', MState.SWAP, MState.assoc, MState.traceRight,
      HermitianMat.traceRight, Matrix.traceRight, HermitianMat.reindex, Matrix.reindex,
      Matrix.submatrix, HermitianMat.diagonal, Fin.sum_univ_two]

private lemma counterexample_margAC_eq :
    margAC counterexampleState = MState.ofClassical halfTimesZeroDist := by
  ext ⟨i1, i2⟩ ⟨j1, j2⟩
  fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
    simp [margAC, counterexampleState, MState.ofClassical, counterexampleDist, halfTimesZeroDist,
      halfProb, MState.SWAP, MState.assoc, MState.traceLeft, HermitianMat.traceLeft,
      Matrix.traceLeft, HermitianMat.reindex, Matrix.reindex, Matrix.submatrix,
      HermitianMat.diagonal, Fin.sum_univ_two]

private lemma counterexample_margA_eq :
    margA counterexampleState = MState.uniform := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [margA, counterexampleState, MState.ofClassical, counterexampleDist, halfProb,
      MState.uniform, MState.traceRight, HermitianMat.traceRight, Matrix.traceRight,
      HermitianMat.diagonal, ProbDistribution.uniform_def, Fintype.sum_prod_type, Fin.sum_univ_two]

private lemma counterexample_margB_eq :
    (margAB counterexampleState).traceLeft = MState.uniform := by
  rw [counterexample_margAB_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [MState.ofClassical, classicalCorrABDist, halfProb, MState.uniform, MState.traceLeft,
      HermitianMat.traceLeft, Matrix.traceLeft, HermitianMat.diagonal,
      ProbDistribution.uniform_def, Fin.sum_univ_two]

private lemma counterexample_margC_eq :
    (margAC counterexampleState).traceLeft = MState.ofClassical zeroQubitDist := by
  rw [counterexample_margAC_eq]
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [MState.ofClassical, halfTimesZeroDist, zeroQubitDist, halfProb, oneProb,
      MState.traceLeft, HermitianMat.traceLeft, Matrix.traceLeft, HermitianMat.diagonal,
      Fin.sum_univ_two]
     try norm_num)

private lemma counterexampleRhoZB_traceLeft :
    counterexampleRhoZB.traceLeft = MState.uniform := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    (simp [counterexampleRhoZB, MState.ofClassical, uniformTwoQubitDist, quarterProb,
      MState.uniform, MState.traceLeft, HermitianMat.traceLeft, Matrix.traceLeft,
      HermitianMat.diagonal, ProbDistribution.uniform_def, Fin.sum_univ_two]
     try norm_num)

/-- Verification that `counterexampleRhoXB`, `counterexampleRhoZC`, and `counterexampleRhoZB`
are the EXACT projective post-measurement states `∑_k (P_k ⊗ I) ρ (P_k ⊗ I)` for the
complementary Pauli bases `X = σ_z` (`{|0⟩, |1⟩}`) and `Z = σ_x` (`{|+⟩, |-⟩}`), whose
maximum overlap is `c = 1/2` (`q_MU = log 2`). -/
theorem counterexample_post_measurement_states_exact :
    let Pz0 : Matrix (Fin 2) (Fin 2) ℂ := !![1, 0; 0, 0]
    let Pz1 : Matrix (Fin 2) (Fin 2) ℂ := !![0, 0; 0, 1]
    let Px0 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), 1 / 2; 1 / 2, 1 / 2]
    let Px1 : Matrix (Fin 2) (Fin 2) ℂ := !![(1 / 2 : ℂ), -1 / 2; -1 / 2, 1 / 2]
    let I2 : Matrix (Fin 2) (Fin 2) ℂ := 1
    (Matrix.kroneckerMap (· * ·) Pz0 I2 * (margAB counterexampleState).M.mat *
        Matrix.kroneckerMap (· * ·) Pz0 I2 +
      Matrix.kroneckerMap (· * ·) Pz1 I2 * (margAB counterexampleState).M.mat *
        Matrix.kroneckerMap (· * ·) Pz1 I2 = counterexampleRhoXB.M.mat) ∧
    (Matrix.kroneckerMap (· * ·) Px0 I2 * (margAC counterexampleState).M.mat *
        Matrix.kroneckerMap (· * ·) Px0 I2 +
      Matrix.kroneckerMap (· * ·) Px1 I2 * (margAC counterexampleState).M.mat *
        Matrix.kroneckerMap (· * ·) Px1 I2 = counterexampleRhoZC.M.mat) ∧
    (Matrix.kroneckerMap (· * ·) Px0 I2 * (margAB counterexampleState).M.mat *
        Matrix.kroneckerMap (· * ·) Px0 I2 +
      Matrix.kroneckerMap (· * ·) Px1 I2 * (margAB counterexampleState).M.mat *
        Matrix.kroneckerMap (· * ·) Px1 I2 = counterexampleRhoZB.M.mat) := by
  intro Pz0 Pz1 Px0 Px1 I2
  rw [counterexample_margAB_eq, counterexample_margAC_eq]
  refine ⟨?_, ?_, ?_⟩
  · ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      simp [Pz0, Pz1, I2, counterexampleRhoXB, MState.ofClassical, classicalCorrABDist, halfProb,
        HermitianMat.diagonal, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
  · ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      (simp [Px0, Px1, I2, counterexampleRhoZC, MState.ofClassical, halfTimesZeroDist, halfProb,
        HermitianMat.diagonal, Matrix.mul_apply, Matrix.kroneckerMap_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two]
       try norm_num)
  · ext ⟨i1, i2⟩ ⟨j1, j2⟩
    fin_cases i1 <;> fin_cases i2 <;> fin_cases j1 <;> fin_cases j2 <;>
      (simp [Px0, Px1, I2, counterexampleRhoZB, MState.ofClassical, classicalCorrABDist,
        uniformTwoQubitDist, halfProb, quarterProb, HermitianMat.diagonal, Matrix.mul_apply,
        Matrix.kroneckerMap_apply, Fintype.sum_prod_type, Fin.sum_univ_two]
       try norm_num)

/-- **Erratum `e001` — Formal refutation of printed Theorem 1 Eq. (9)/(13), Sec. IV.A Eq. (23),
and Sec. IV.B SSA saturation criterion**:
on the explicit 3-qubit state `ρ_{ABC} = (1/2)(|000⟩⟨000| + |110⟩⟨110|)` with complementary
Pauli measurements `X = σ_z`, `Z = σ_x` (`q_MU = log 2`, in nats):
1. `S(A|B) = 0`, `S(A|C) = log 2`, so `(S(A|B) + S(A|C)) / 2 = (log 2) / 2 > 0`.
2. `δ = -(log 2) / 2 < 0`, so `max 0 δ = 0`.
3. **Printed Theorem 1 Eq. (9)/(13) FAILS strictly**:
   `S(X|B) + S(Z|C) = log 2 < (3 / 2) * log 2 = q_MU + (S(A|B) + S(A|C)) / 2 + max 0 δ`.
4. **Printed Sec. IV.A QSK bound Eq. (23) FAILS strictly**:
   with `E = C`, the Devetak–Winter key rate is `S(Z|E) - S(Z|B) = 0`, whereas printed Eq. (23)
   claims `K' ≥ (log 2) / 2 > 0`.
5. **Sec. IV.B SSA saturation claim FAILS strictly**:
   `S(X|B) + S(Z|C) - q_MU - max 0 δ = 0`, yet `(S(A|B) + S(A|C)) / 2 = (log 2) / 2 ≠ 0`. -/
theorem erratum_printed_theorem1_qsk_and_ssa_counterexample :
    let ρ := counterexampleState
    let ρXB := counterexampleRhoXB
    let ρZC := counterexampleRhoZC
    let ρZB := counterexampleRhoZB
    let qMU := Real.log 2
    qConditionalEnt (margAB ρ) = 0 ∧
    qConditionalEnt (margAC ρ) = Real.log 2 ∧
    deltaTerm ρ ρXB ρZC = -(Real.log 2) / 2 ∧
    qConditionalEnt ρXB + qConditionalEnt ρZC <
      qMU + (qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 +
        max 0 (deltaTerm ρ ρXB ρZC) ∧
    qConditionalEnt ρZC - qConditionalEnt ρZB <
      qMU + (qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 +
        max 0 (deltaTerm ρ ρXB ρZC) - qConditionalEnt ρXB - qConditionalEnt ρZB ∧
    (qConditionalEnt ρXB + qConditionalEnt ρZC - qMU - max 0 (deltaTerm ρ ρXB ρZC) = 0 ∧
      (qConditionalEnt (margAB ρ) + qConditionalEnt (margAC ρ)) / 2 ≠ 0) := by
  intro ρ ρXB ρZC ρZB qMU
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hSA : Sᵥₙ (margA ρ) = Real.log 2 := by rw [counterexample_margA_eq, Sᵥₙ_uniform_fin2]
  have hSB : Sᵥₙ (margAB ρ).traceLeft = Real.log 2 := by
    rw [counterexample_margB_eq, Sᵥₙ_uniform_fin2]
  have hSC : Sᵥₙ (margAC ρ).traceLeft = 0 := by
    rw [counterexample_margC_eq, Sᵥₙ_zeroQubit]
  have hSAB : Sᵥₙ (margAB ρ) = Real.log 2 := by
    rw [counterexample_margAB_eq, Sᵥₙ_classicalCorrAB]
  have hSAC : Sᵥₙ (margAC ρ) = Real.log 2 := by
    rw [counterexample_margAC_eq, Sᵥₙ_halfTimesZero]
  have hcondAB : qConditionalEnt (margAB ρ) = 0 := by
    simp only [qConditionalEnt, hSAB, hSB, sub_self]
  have hcondAC : qConditionalEnt (margAC ρ) = Real.log 2 := by
    simp only [qConditionalEnt, hSAC, hSC, sub_zero]
  have hIAB : qMutualInfo (margAB ρ) = Real.log 2 := by
    simp only [qMutualInfo, margAB_traceRight, hSA, hSB, hSAB]; ring
  have hIAC : qMutualInfo (margAC ρ) = 0 := by
    simp only [qMutualInfo, margAC_traceRight, hSA, hSC, hSAC]; ring
  have hXB_eq : ρXB = margAB ρ := counterexample_margAB_eq.symm
  have hZC_eq : ρZC = margAC ρ := counterexample_margAC_eq.symm
  have hcondXB : qConditionalEnt ρXB = 0 := by rw [hXB_eq]; exact hcondAB
  have hcondZC : qConditionalEnt ρZC = Real.log 2 := by rw [hZC_eq]; exact hcondAC
  have hIXB : qMutualInfo ρXB = Real.log 2 := by rw [hXB_eq]; exact hIAB
  have hIZC : qMutualInfo ρZC = 0 := by rw [hZC_eq]; exact hIAC
  have hcondZB : qConditionalEnt ρZB = Real.log 2 := by
    simp only [qConditionalEnt, ρZB]
    rw [counterexampleRhoZB_traceLeft, Sᵥₙ_uniform_fin2]
    change Sᵥₙ (MState.ofClassical uniformTwoQubitDist) - Real.log 2 = Real.log 2
    rw [Sᵥₙ_uniformTwoQubit]
    ring
  have hδ : deltaTerm ρ ρXB ρZC = -(Real.log 2) / 2 := by
    simp only [deltaTerm, hIAB, hIAC, hIXB, hIZC]; ring
  have hmax : max 0 (deltaTerm ρ ρXB ρZC) = 0 := by
    rw [hδ]; exact max_eq_left (by linarith)
  refine ⟨hcondAB, hcondAC, hδ, ?_, ?_, ?_, ?_⟩
  · rw [hcondXB, hcondZC, hcondAB, hcondAC, hmax]; simp only [qMU]; linarith
  · rw [hcondXB, hcondZC, hcondZB, hcondAB, hcondAC, hmax]; simp only [qMU]; linarith
  · rw [hcondXB, hcondZC, hmax]; simp only [qMU]; ring
  · rw [hcondAB, hcondAC]; linarith

end CounterexampleErratum

end QatlibQuantumInformation.Papers.TripartEUR20
