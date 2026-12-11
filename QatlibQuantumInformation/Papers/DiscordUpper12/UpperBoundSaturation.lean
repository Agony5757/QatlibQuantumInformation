module

public import QatlibQuantumInformation.Papers.DiscordUpper12.QuantumDiscord

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Necessary and sufficient condition for saturating the upper bound of quantum discord

Formalization of Sections III.B–C (Theorem 1, Lemma 2, Theorem 3, Eqs. (11)–(25), the `2 × 4`
example, and the corrected two-qubit strict bound) of:
Zhengjun Xi, Xiao-Ming Lu, Xiaoguang Wang, and Yongming Li,
*Necessary and sufficient condition for saturating the upper bound of quantum discord*,
Phys. Rev. A 85, 032109 (2012), arXiv:1111.3837v4.

Highlights:
- `lemma2_saturation_equiv`, `theorem1_sufficiency`, `saturation_precludes_env_correlation`,
  `theorem3_all_equals_of_trapped`, the explicit `2 × 4` example (Eqs. (22)–(24)), the
  counterexample to the unguarded two-qubit claim Eq. (25) (confirmed erratum `e002`), and the
  repaired strict two-qubit bound (`two_qubit_mixed_strict_discord_bound`,
  `two_qubit_both_marginals_mixed_strict`) are all proved unconditionally.
- The converse structure characterization from the Araki–Lieb equality condition
  (Zhang–Wu 2011 / Hayden–Jozsa–Petz–Winter 2004) is factored explicitly through the
  predicate `ArakiLiebEqualityStructure` so that Theorems 1 and 3 have transparent
  dependency boundaries.
-/

namespace QatlibQuantumInformation.Papers.DiscordUpper12

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker ENNReal NNReal

section Structures

variable {d dA dB dC : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype dC] [DecidableEq dC]

/-- Theorem 1 / Eqs. (12), (16) trapped pure-state decomposition on `A`: there exists a local unitary
factorization `ℋ_A ≅ ℋ_{A^L} ⊗ ℋ_{A^R}` under which
`ρ^{AB} ≅ ρ^{A^L} ⊗ |φ⟩⟨φ|^{A^R B}`. -/
def IsTrappedPureRight (ρ : MState (dA × dB)) : Prop :=
  ∃ (dAL dAR : Type) (_ : Fintype dAL) (_ : DecidableEq dAL) (_ : Nonempty dAL)
    (_ : Fintype dAR) (_ : DecidableEq dAR) (_ : Nonempty dAR)
    (U : Matrix.unitaryGroup dA ℂ) (e : dAL × dAR ≃ dA)
    (ρAL : MState dAL) (φ : Ket (dAR × dB)),
    ((ρ.uConj (kronUnitary U 1)).relabel (Equiv.prodCongr e (Equiv.refl dB))).assoc =
      ρAL ⊗ᴹ MState.pure φ

/-- Theorem 3 / Eq. (19) trapped pure-state decomposition on `B`: there exists a local unitary
factorization `ℋ_B ≅ ℋ_{B^L} ⊗ ℋ_{B^R}` under which
`ρ^{AB} ≅ |ψ⟩⟨ψ|^{A B^L} ⊗ ρ^{B^R}`. -/
def IsTrappedPureLeft (ρ : MState (dA × dB)) : Prop :=
  ∃ (dBL dBR : Type) (_ : Fintype dBL) (_ : DecidableEq dBL) (_ : Nonempty dBL)
    (_ : Fintype dBR) (_ : DecidableEq dBR) (_ : Nonempty dBR)
    (U : Matrix.unitaryGroup dB ℂ) (e : dBL × dBR ≃ dB)
    (ψ : Ket (dA × dBL)) (ρBR : MState dBR),
    ((ρ.uConj (kronUnitary 1 U)).relabel (Equiv.prodCongr (Equiv.refl dA) e)).assoc' =
      MState.pure ψ ⊗ᴹ ρBR

/-- External structural characterization cited in Xi–Lu–Wang–Li (2012) from Zhang–Wu (2011) and
Hayden–Jozsa–Petz–Winter (2004): saturating the Araki–Lieb inequality `S(A) - S(B) = S(AB)`
implies the factorized decomposition `ρ^{AB} ≅ ρ^{A^L} ⊗ |φ⟩⟨φ|^{A^R B}`. -/
def ArakiLiebEqualityStructure (dA dB : Type)
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] : Prop :=
  ∀ ρ : MState (dA × dB), Sᵥₙ ρ.traceRight - Sᵥₙ ρ.traceLeft = Sᵥₙ ρ → IsTrappedPureRight ρ

end Structures

section PrivateHelpers

variable {d dA dB X : Type}
variable [Fintype d] [DecidableEq d]
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype X] [DecidableEq X]

private lemma Sᵥₙ_uConj' (ρ : MState d) (U : Matrix.unitaryGroup d ℂ) :
    Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ :=
  congrArg Hₛ (MState.uConj_spectrum_eq ρ U)

private lemma Sᵥₙ_prod_eq (ρ₁ : MState dA) (ρ₂ : MState dB) :
    Sᵥₙ (ρ₁ ⊗ᴹ ρ₂) = Sᵥₙ ρ₁ + Sᵥₙ ρ₂ := by
  have h := (qMutualInfo_eq_zero_iff_prod (ρ₁ ⊗ᴹ ρ₂)).2.2.mpr
    (by rw [MState.traceRight_prod_eq, MState.traceLeft_prod_eq])
  rw [MState.traceRight_prod_eq, MState.traceLeft_prod_eq] at h
  exact h

private lemma Sᵥₙ_uniform_eq [Nonempty d] :
    Sᵥₙ (MState.uniform (d := d)) = Real.log (Fintype.card d : ℝ) := by
  change Sᵥₙ (MState.ofClassical ProbDistribution.uniform) = _
  rw [Sᵥₙ_ofClassical]
  change ∑ x : d, Real.negMulLog (ProbDistribution.uniform x : ℝ) = Real.log (Fintype.card d : ℝ)
  have hu : ∀ x : d, (ProbDistribution.uniform x : ℝ) = (Fintype.card d : ℝ)⁻¹ := fun x => by
    simp [ProbDistribution.uniform_def]
  have hpos : (0 : ℝ) < (Fintype.card d : ℝ) := by exact_mod_cast Fintype.card_pos (α := d)
  have hne : (Fintype.card d : ℝ) ≠ 0 := hpos.ne'
  simp_rw [hu]
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, Real.negMulLog, Real.log_inv]
  field_simp [hne]

private lemma povm_nonempty' (n : ℕ+) (dB : Type) [Fintype dB] [DecidableEq dB] :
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

private lemma qMutualInfo_qcState_le_SA' (ρ : MState (dA × dB)) (Λ : POVM X dB) :
    qMutualInfo (qcState ρ Λ) ≤ Sᵥₙ ρ.traceRight := by
  rw [qMutualInfo_qcState_eq_povmHolevo]
  unfold povmHolevo
  have hnn : 0 ≤ ∑ x : X, (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x) :=
    Finset.sum_nonneg fun x _ => mul_nonneg (povmOutcomeProb ρ Λ x).zero_le (Sᵥₙ_nonneg _)
  linarith

private lemma qMutualInfo_qcState_le_classicalCorr' (ρ : MState (dA × dB))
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
  have hbdd_in : BddAbove (Set.range fun Λ₀ : POVM (Fin n) dB => qMutualInfo (qcState ρ Λ₀)) :=
    ⟨Sᵥₙ ρ.traceRight, by rintro _ ⟨Λ₀, rfl⟩; exact qMutualInfo_qcState_le_SA' ρ Λ₀⟩
  have hbdd_out : BddAbove (Set.range fun m : ℕ+ =>
      ⨆ Λ₀ : POVM (Fin m) dB, qMutualInfo (qcState ρ Λ₀)) := by
    refine ⟨Sᵥₙ ρ.traceRight, ?_⟩
    rintro _ ⟨m, rfl⟩
    have _ : Nonempty (POVM (Fin m) dB) := povm_nonempty' m dB
    exact ciSup_le fun Λ₀ => qMutualInfo_qcState_le_SA' ρ Λ₀
  rw [← hI]
  exact le_trans (le_ciSup hbdd_in Λ') (le_ciSup hbdd_out n)

private lemma unnormPostMat_apply' (ρ : MState (dA × dB)) (E : HermitianMat dB ℂ) (a₁ a₂ : dA) :
    unnormPostMat ρ E a₁ a₂ = ∑ b₁ : dB, ∑ b₂ : dB, ρ.m (a₁, b₁) (a₂, b₂) * E.mat b₂ b₁ := by
  simp only [unnormPostMat, Matrix.traceRight, Matrix.of_apply, Matrix.mul_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.sum_eq_single a₂]
  · simp
  · intro a' _ ha; simp [ha]
  · simp

/-- Purifying a bipartite state `ρ : MState (dA × dB)` into `|ψ⟩^{AEB}` gives an `EB` marginal
whose product-state condition is equivalent to saturating `D(A|B) = S(B)`. -/
private lemma purify_EB_product_iff [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB)) :
    let dE := dA × dB
    let ψ : Ket (dA × dE × dB) := ρ.purify.relabel (swapMidRight dA dE dB).symm
    let ρEB : MState (dE × dB) := (MState.pure ψ).traceLeft
    (quantumDiscord ρ = Sᵥₙ ρ.traceLeft ↔ ρEB = ρEB.traceRight ⊗ᴹ ρEB.traceLeft) ∧
      (Sᵥₙ ρEB = Sᵥₙ ρ.traceRight ∧ Sᵥₙ ρEB.traceRight = Sᵥₙ ρ ∧ ρEB.traceLeft = ρ.traceLeft) := by
  let dE := dA × dB
  let ψ : Ket (dA × dE × dB) := ρ.purify.relabel (swapMidRight dA dE dB).symm
  let ρEB : MState (dE × dB) := (MState.pure ψ).traceLeft
  have hAB : ((MState.pure ψ).relabel (swapMidRight dA dE dB)).traceRight = ρ := by
    have hrel : (MState.pure ψ).relabel (swapMidRight dA dE dB) = MState.pure ρ.purify := by
      apply MState.ext_m
      ext x y
      rfl
    rw [hrel]
    exact ρ.purify_spec
  have hA : (MState.pure ψ).traceRight = ρ.traceRight := by
    have hpur := ρ.purify_spec
    apply MState.ext_m
    ext a₁ a₂
    change ∑ eb : dE × dB, (MState.pure ρ.purify).m ((a₁, eb.2), eb.1) ((a₂, eb.2), eb.1) =
      ∑ b : dB, ρ.m (a₁, b) (a₂, b)
    rw [Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun b _ => ?_
    exact congrFun (congrFun (congrArg MState.m hpur) (a₁, b)) (a₂, b)
  have hSEB : Sᵥₙ ρEB = Sᵥₙ ρ.traceRight := by
    rw [← hA]
    exact Sᵥₙ_of_partial_eq ψ
  have hSE : Sᵥₙ ρEB.traceRight = Sᵥₙ ρ := by
    have hcomp := Sᵥₙ_pure_complement ψ (swapMidRight dA dE dB)
    have hL : ((MState.pure ψ).relabel (swapMidRight dA dE dB)).traceLeft = ρEB.traceRight := by
      apply MState.ext_m
      ext e₁ e₂
      change ∑ ab : dA × dB, (MState.pure ψ).m (ab.1, e₁, ab.2) (ab.1, e₂, ab.2) =
        ∑ b : dB, ∑ a : dA, (MState.pure ψ).m (a, e₁, b) (a, e₂, b)
      rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    rw [← hL, hcomp, hAB]
  have hρB : ρEB.traceLeft = ρ.traceLeft := by
    have hpur := ρ.purify_spec
    apply MState.ext_m
    ext b₁ b₂
    change ∑ e : dE, ∑ a : dA, (MState.pure ρ.purify).m ((a, b₁), e) ((a, b₂), e) =
      ∑ a : dA, ρ.m (a, b₁) (a, b₂)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrFun (congrFun (congrArg MState.m hpur) (a, b₁)) (a, b₂)
  have h7 := (discord_classicalCorr_tradeoff_pure ψ).1
  rw [hAB] at h7
  have hiff : quantumDiscord ρ = Sᵥₙ ρ.traceLeft ↔ ρEB = ρEB.traceRight ⊗ᴹ ρEB.traceLeft := by
    rw [← classicalCorr_eq_zero_iff_prod ρEB]
    constructor
    · intro hD; linarith
    · intro hJ; linarith
  exact ⟨hiff, hSEB, hSE, hρB⟩

private lemma isTrappedPureLeft_iff_swap_right (ρ : MState (dA × dB)) :
    IsTrappedPureLeft ρ ↔ IsTrappedPureRight ρ.SWAP := by
  constructor
  · rintro ⟨dBL, dBR, _, _, _, _, _, _, U, e, ψ, ρBR, heq⟩
    let e' : dBR × dBL ≃ dB := (Equiv.prodComm dBR dBL).trans e
    let φ : Ket (dBL × dA) := ψ.relabel (Equiv.prodComm dBL dA)
    refine ⟨dBR, dBL, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, U, e', ρBR, φ, ?_⟩
    apply MState.ext_m
    ext ⟨bR₁, bL₁, a₁⟩ ⟨bR₂, bL₂, a₂⟩
    have h1 := congrFun (congrFun (congrArg MState.m heq) ((a₁, bL₁), bR₁)) ((a₂, bL₂), bR₂)
    have hL :
        (((ρ.SWAP.uConj (kronUnitary U 1)).relabel (Equiv.prodCongr e' (Equiv.refl dA))).assoc).m
          (bR₁, bL₁, a₁) (bR₂, bL₂, a₂) =
        (((ρ.uConj (kronUnitary 1 U)).relabel (Equiv.prodCongr (Equiv.refl dA) e)).assoc').m
          ((a₁, bL₁), bR₁) ((a₂, bL₂), bR₂) := by
      change ((U.val ⊗ₖ (1 : Matrix dA dA ℂ)) * ρ.SWAP.m * (U.val ⊗ₖ (1 : Matrix dA dA ℂ))ᴴ)
          (e (bL₁, bR₁), a₁) (e (bL₂, bR₂), a₂) =
        (((1 : Matrix dA dA ℂ) ⊗ₖ U.val) * ρ.m * ((1 : Matrix dA dA ℂ) ⊗ₖ U.val)ᴴ)
          (a₁, e (bL₁, bR₁)) (a₂, e (bL₂, bR₂))
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type, MState.SWAP, MState.relabel_m,
        Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
      have hLHS :
          (∑ b₂ : dB, ∑ a₂' : dA,
            (∑ b₁ : dB, ∑ a₁' : dA,
              U.val (e (bL₁, bR₁)) b₁ * (if a₁ = a₁' then 1 else 0) * ρ.m (a₁', b₁) (a₂', b₂)) *
            star (U.val (e (bL₂, bR₂)) b₂ * (if a₂ = a₂' then 1 else 0))) =
          ∑ b₂ : dB, (∑ b₁ : dB, U.val (e (bL₁, bR₁)) b₁ * ρ.m (a₁, b₁) (a₂, b₂)) *
            star (U.val (e (bL₂, bR₂)) b₂) := by
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_eq_single a₂]
        · simp only [↓reduceIte, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro a₁' _ ha; simp [Ne.symm ha]
          · simp
        · intro a₂' _ ha; simp [Ne.symm ha]
        · simp
      have hRHS :
          (∑ a₂' : dA, ∑ b₂ : dB,
            (∑ a₁' : dA, ∑ b₁ : dB,
              (if a₁ = a₁' then 1 else 0) * U.val (e (bL₁, bR₁)) b₁ * ρ.m (a₁', b₁) (a₂', b₂)) *
            star ((if a₂ = a₂' then 1 else 0) * U.val (e (bL₂, bR₂)) b₂)) =
          ∑ b₂ : dB, (∑ b₁ : dB, U.val (e (bL₁, bR₁)) b₁ * ρ.m (a₁, b₁) (a₂, b₂)) *
            star (U.val (e (bL₂, bR₂)) b₂) := by
        rw [Finset.sum_eq_single a₂]
        · refine Finset.sum_congr rfl fun b₂ _ => ?_
          simp only [↓reduceIte, one_mul]
          congr 1
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro a₁' _ ha; simp [Ne.symm ha]
          · simp
        · intro a₂' _ ha
          exact Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm ha]
        · simp
      rw [hLHS, hRHS]
    rw [hL, h1]
    change (MState.pure ψ).m (a₁, bL₁) (a₂, bL₂) * ρBR.m bR₁ bR₂ =
      ρBR.m bR₁ bR₂ * (MState.pure φ).m (bL₁, a₁) (bL₂, a₂)
    rw [mul_comm]
    rfl
  · rintro ⟨dBR, dBL, _, _, _, _, _, _, U, e', ρBR, φ, heq⟩
    let e : dBL × dBR ≃ dB := (Equiv.prodComm dBL dBR).trans e'
    let ψ : Ket (dA × dBL) := φ.relabel (Equiv.prodComm dA dBL)
    refine ⟨dBL, dBR, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, U, e, ψ, ρBR, ?_⟩
    apply MState.ext_m
    ext ⟨⟨a₁, bL₁⟩, bR₁⟩ ⟨⟨a₂, bL₂⟩, bR₂⟩
    have h1 := congrFun (congrFun (congrArg MState.m heq) (bR₁, bL₁, a₁)) (bR₂, bL₂, a₂)
    have hL :
        (((ρ.uConj (kronUnitary 1 U)).relabel (Equiv.prodCongr (Equiv.refl dA) e)).assoc').m
          ((a₁, bL₁), bR₁) ((a₂, bL₂), bR₂) =
        (((ρ.SWAP.uConj (kronUnitary U 1)).relabel (Equiv.prodCongr e' (Equiv.refl dA))).assoc).m
          (bR₁, bL₁, a₁) (bR₂, bL₂, a₂) := by
      change (((1 : Matrix dA dA ℂ) ⊗ₖ U.val) * ρ.m * ((1 : Matrix dA dA ℂ) ⊗ₖ U.val)ᴴ)
          (a₁, e' (bR₁, bL₁)) (a₂, e' (bR₂, bL₂)) =
        ((U.val ⊗ₖ (1 : Matrix dA dA ℂ)) * ρ.SWAP.m * (U.val ⊗ₖ (1 : Matrix dA dA ℂ))ᴴ)
          (e' (bR₁, bL₁), a₁) (e' (bR₂, bL₂), a₂)
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
        Matrix.one_apply, Fintype.sum_prod_type, MState.SWAP, MState.relabel_m,
        Matrix.submatrix_apply, Equiv.prodComm_symm, Equiv.prodComm_apply, Prod.swap_prod_mk]
      have hLHS :
          (∑ a₂' : dA, ∑ b₂ : dB,
            (∑ a₁' : dA, ∑ b₁ : dB,
              (if a₁ = a₁' then 1 else 0) * U.val (e' (bR₁, bL₁)) b₁ * ρ.m (a₁', b₁) (a₂', b₂)) *
            star ((if a₂ = a₂' then 1 else 0) * U.val (e' (bR₂, bL₂)) b₂)) =
          ∑ b₂ : dB, (∑ b₁ : dB, U.val (e' (bR₁, bL₁)) b₁ * ρ.m (a₁, b₁) (a₂, b₂)) *
            star (U.val (e' (bR₂, bL₂)) b₂) := by
        rw [Finset.sum_eq_single a₂]
        · refine Finset.sum_congr rfl fun b₂ _ => ?_
          simp only [↓reduceIte, one_mul]
          congr 1
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro a₁' _ ha; simp [Ne.symm ha]
          · simp
        · intro a₂' _ ha
          exact Finset.sum_eq_zero fun b₂ _ => by simp [Ne.symm ha]
        · simp
      have hRHS :
          (∑ b₂ : dB, ∑ a₂' : dA,
            (∑ b₁ : dB, ∑ a₁' : dA,
              U.val (e' (bR₁, bL₁)) b₁ * (if a₁ = a₁' then 1 else 0) * ρ.m (a₁', b₁) (a₂', b₂)) *
            star (U.val (e' (bR₂, bL₂)) b₂ * (if a₂ = a₂' then 1 else 0))) =
          ∑ b₂ : dB, (∑ b₁ : dB, U.val (e' (bR₁, bL₁)) b₁ * ρ.m (a₁, b₁) (a₂, b₂)) *
            star (U.val (e' (bR₂, bL₂)) b₂) := by
        refine Finset.sum_congr rfl fun b₂ _ => ?_
        rw [Finset.sum_eq_single a₂]
        · simp only [↓reduceIte, mul_one]
          congr 1
          refine Finset.sum_congr rfl fun b₁ _ => ?_
          rw [Finset.sum_eq_single a₁]
          · simp
          · intro a₁' _ ha; simp [Ne.symm ha]
          · simp
        · intro a₂' _ ha; simp [Ne.symm ha]
        · simp
      rw [hLHS, hRHS]
    rw [hL, h1]
    change ρBR.m bR₁ bR₂ * (MState.pure φ).m (bL₁, a₁) (bL₂, a₂) =
      (MState.pure ψ).m (a₁, bL₁) (a₂, bL₂) * ρBR.m bR₁ bR₂
    rw [mul_comm]
    rfl

end PrivateHelpers

section MainTheorems

variable {dA dB dC : Type}
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dB] [DecidableEq dB]
variable [Fintype dC] [DecidableEq dC]

/-- Lemma 2 of Xi–Lu–Wang–Li (2012) (arXiv:1111.3837v4, proved unconditionally): for any bipartite
quantum state `ρ^{AB}`, the three saturation conditions
1. `D(A|B) = S(B)`,
2. `S(A) - S(B) = S(AB)`, and
3. `E_F(A:B) = S(B)`
are pairwise equivalent. -/
theorem lemma2_saturation_equiv [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB)) :
    (quantumDiscord ρ = Sᵥₙ ρ.traceLeft ↔ Sᵥₙ ρ.traceRight - Sᵥₙ ρ.traceLeft = Sᵥₙ ρ) ∧
      (quantumDiscord ρ = Sᵥₙ ρ.traceLeft ↔ (EoF ρ : ℝ) = Sᵥₙ ρ.traceLeft) := by
  let dE := dA × dB
  let ψ : Ket (dA × dE × dB) := ρ.purify.relabel (swapMidRight dA dE dB).symm
  let ρEB : MState (dE × dB) := (MState.pure ψ).traceLeft
  obtain ⟨hD_prod, hSEB, hSE, hρB⟩ := purify_EB_product_iff ρ
  have h12 : quantumDiscord ρ = Sᵥₙ ρ.traceLeft ↔ Sᵥₙ ρ.traceRight - Sᵥₙ ρ.traceLeft = Sᵥₙ ρ := by
    rw [hD_prod, ← (qMutualInfo_eq_zero_iff_prod ρEB).2.2, hSEB, hSE, hρB]
    constructor <;> intro h <;> linarith
  -- For (1) ↔ (3), apply Koashi–Winter to `|ψ⟩^{BAE}` with `B` unmeasured and `E` measured.
  let eBAE : dB × dA × dE ≃ dA × dE × dB :=
    { toFun := fun x => (x.2.1, x.2.2, x.1)
      invFun := fun y => (y.2.2, y.1, y.2.1)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  let ψB : Ket (dB × dA × dE) := ψ.relabel eBAE
  have hkwB := (koashi_winter ψB).1
  have hBA : (MState.pure ψB).assoc'.traceRight = ρ.SWAP := by
    have hpur := ρ.purify_spec
    apply MState.ext_m
    ext ⟨b₁, a₁⟩ ⟨b₂, a₂⟩
    change ∑ e : dE, (MState.pure ρ.purify).m ((a₁, b₁), e) ((a₂, b₂), e) = ρ.m (a₁, b₁) (a₂, b₂)
    exact congrFun (congrFun (congrArg MState.m hpur) (a₁, b₁)) (a₂, b₂)
  have hBE : ((MState.pure ψB).relabel (swapMidRight dB dA dE)).traceRight = ρEB.SWAP := by
    apply MState.ext_m
    ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩
    rfl
  have hB : (MState.pure ψB).traceRight = ρ.traceLeft := by
    have hpur := ρ.purify_spec
    apply MState.ext_m
    ext b₁ b₂
    change ∑ ae : dA × dE, (MState.pure ρ.purify).m ((ae.1, b₁), ae.2) ((ae.1, b₂), ae.2) =
      ∑ a : dA, ρ.m (a, b₁) (a, b₂)
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    exact congrFun (congrFun (congrArg MState.m hpur) (a, b₁)) (a, b₂)
  rw [hBA, hBE, hB, EoF_symm] at hkwB
  have hprod_swap : ρEB.SWAP = ρEB.SWAP.traceRight ⊗ᴹ ρEB.SWAP.traceLeft ↔
      ρEB = ρEB.traceRight ⊗ᴹ ρEB.traceLeft := by
    constructor
    · intro h
      apply MState.ext_m
      ext ⟨e₁, b₁⟩ ⟨e₂, b₂⟩
      have h1 := congrFun (congrFun (congrArg MState.m h) (b₁, e₁)) (b₂, e₂)
      change ρEB.m (e₁, b₁) (e₂, b₂) = ρEB.traceRight.m e₁ e₂ * ρEB.traceLeft.m b₁ b₂
      have h1' : ρEB.m (e₁, b₁) (e₂, b₂) = ρEB.traceLeft.m b₁ b₂ * ρEB.traceRight.m e₁ e₂ := by
        rw [MState.traceRight_SWAP, MState.traceLeft_SWAP] at h1
        exact h1
      rw [h1', mul_comm]
    · intro h
      apply MState.ext_m
      ext ⟨b₁, e₁⟩ ⟨b₂, e₂⟩
      have h1 := congrFun (congrFun (congrArg MState.m h) (e₁, b₁)) (e₂, b₂)
      change ρEB.m (e₁, b₁) (e₂, b₂) = ρEB.SWAP.traceRight.m b₁ b₂ * ρEB.SWAP.traceLeft.m e₁ e₂
      rw [MState.traceRight_SWAP, MState.traceLeft_SWAP, mul_comm]
      exact h1
  have h13 : quantumDiscord ρ = Sᵥₙ ρ.traceLeft ↔ (EoF ρ : ℝ) = Sᵥₙ ρ.traceLeft := by
    rw [hD_prod, ← hprod_swap, ← classicalCorr_eq_zero_iff_prod ρEB.SWAP]
    constructor
    · intro hJ; linarith
    · intro hE; linarith
  exact ⟨h12, h13⟩

/-- Sufficiency half of Theorem 1 of Xi–Lu–Wang–Li (2012) (proved unconditionally): any bipartite
state admitting a trapped pure-state decomposition `ρ^{AB} ≅ ρ^{A^L} ⊗ |φ⟩⟨φ|^{A^R B}`
saturates the upper bound `D(A|B) = S(B)`, Araki–Lieb equality `S(A) - S(B) = S(AB)`, and
`E_F(A:B) = S(B)`. -/
theorem theorem1_sufficiency [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB))
    (h : IsTrappedPureRight ρ) :
    quantumDiscord ρ = Sᵥₙ ρ.traceLeft ∧
      Sᵥₙ ρ.traceRight - Sᵥₙ ρ.traceLeft = Sᵥₙ ρ ∧
      (EoF ρ : ℝ) = Sᵥₙ ρ.traceLeft := by
  rcases h with ⟨dAL, dAR, _, _, _, _, _, _, U, e, ρAL, φ, heq⟩
  let σ : MState ((dAL × dAR) × dB) :=
    (ρ.uConj (kronUnitary U 1)).relabel (Equiv.prodCongr e (Equiv.refl dB))
  have hSσ : Sᵥₙ σ = Sᵥₙ ρAL := by
    have h1 : Sᵥₙ σ = Sᵥₙ σ.assoc := (Sᵥₙ_of_assoc_eq σ).symm
    rw [h1, heq, Sᵥₙ_prod_eq, Sᵥₙ_of_pure_zero, add_zero]
  have hSρ : Sᵥₙ ρ = Sᵥₙ ρAL := by
    have hu := quantumDiscord_localUnitary ρ U 1
    have hS1 : Sᵥₙ σ = Sᵥₙ (ρ.uConj (kronUnitary U 1)) := Sᵥₙ_relabel _ _
    rw [← hu.2.2.1, ← hS1, hSσ]
  have hσR : σ.traceRight = ρAL ⊗ᴹ (MState.pure φ).traceRight := by
    apply MState.ext_m
    ext ⟨aL₁, aR₁⟩ ⟨aL₂, aR₂⟩
    change ∑ b : dB, σ.assoc.m (aL₁, aR₁, b) (aL₂, aR₂, b) =
      ρAL.m aL₁ aL₂ * ∑ b : dB, (MState.pure φ).m (aR₁, b) (aR₂, b)
    rw [heq, Finset.mul_sum]
    rfl
  have hσL : σ.traceLeft = (MState.pure φ).traceLeft := by
    apply MState.ext_m
    ext b₁ b₂
    change ∑ aLR : dAL × dAR, σ.assoc.m (aLR.1, aLR.2, b₁) (aLR.1, aLR.2, b₂) =
      ∑ aR : dAR, (MState.pure φ).m (aR, b₁) (aR, b₂)
    rw [heq, Fintype.sum_prod_type]
    have htr : ∑ aL : dAL, ρAL.m aL aL = 1 := ρAL.tr'
    calc
      ∑ aL : dAL, ∑ aR : dAR, ρAL.m aL aL * (MState.pure φ).m (aR, b₁) (aR, b₂)
          = (∑ aL : dAL, ρAL.m aL aL) * ∑ aR : dAR, (MState.pure φ).m (aR, b₁) (aR, b₂) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun aL _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ aR : dAR, (MState.pure φ).m (aR, b₁) (aR, b₂) := by rw [htr, one_mul]
  have hSA : Sᵥₙ ρ.traceRight = Sᵥₙ ρAL + Sᵥₙ (MState.pure φ).traceRight := by
    have hu := quantumDiscord_localUnitary ρ U 1
    have htrR : σ.traceRight = (ρ.uConj (kronUnitary U 1)).traceRight.relabel e := by
      apply MState.ext_m
      ext a₁ a₂
      rfl
    have h1 : Sᵥₙ σ.traceRight = Sᵥₙ ρ.traceRight := by
      rw [htrR, Sᵥₙ_relabel, hu.1, Sᵥₙ_uConj']
    rw [← h1, hσR, Sᵥₙ_prod_eq]
  have hSB : Sᵥₙ ρ.traceLeft = Sᵥₙ (MState.pure φ).traceLeft := by
    have hu := quantumDiscord_localUnitary ρ U 1
    have htrL : σ.traceLeft = (ρ.uConj (kronUnitary U 1)).traceLeft := by
      apply MState.ext_m
      ext b₁ b₂
      change ∑ aLR : dAL × dAR, (ρ.uConj (kronUnitary U 1)).m (e aLR, b₁) (e aLR, b₂) =
        ∑ a : dA, (ρ.uConj (kronUnitary U 1)).m (a, b₁) (a, b₂)
      exact Equiv.sum_comp e (fun a => (ρ.uConj (kronUnitary U 1)).m (a, b₁) (a, b₂))
    have h1 : Sᵥₙ σ.traceLeft = Sᵥₙ ρ.traceLeft := by
      rw [htrL, hu.2.1, Sᵥₙ_uConj']
    rw [← h1, hσL]
  have hAL : Sᵥₙ ρ.traceRight - Sᵥₙ ρ.traceLeft = Sᵥₙ ρ := by
    rw [hSA, hSB, hSρ, Sᵥₙ_of_partial_eq φ]
    ring
  have hL1 := lemma2_saturation_equiv ρ
  have hD : quantumDiscord ρ = Sᵥₙ ρ.traceLeft := hL1.1.mpr hAL
  exact ⟨hD, hAL, hL1.2.mp hD⟩

/-- Theorem 1 of Xi–Lu–Wang–Li (2012): assuming the Araki–Lieb equality structure theorem
(Zhang–Wu 2011 / Hayden–Jozsa–Petz–Winter 2004), `D(A|B) ≤ S(B)` holds with equality if and only
if `ρ^{AB}` admits a trapped pure-state decomposition `ρ^{A^L} ⊗ |φ⟩⟨φ|^{A^R B}`. -/
theorem theorem1_iff_of_araki_lieb_structure [Nonempty dA] [Nonempty dB]
    (hAL : ArakiLiebEqualityStructure dA dB) (ρ : MState (dA × dB)) :
    quantumDiscord ρ ≤ Sᵥₙ ρ.traceLeft ∧
      (quantumDiscord ρ = Sᵥₙ ρ.traceLeft ↔ IsTrappedPureRight ρ) := by
  refine ⟨quantumDiscord_le_entropy_measured ρ, ?_⟩
  constructor
  · intro hD
    exact hAL ρ ((lemma2_saturation_equiv ρ).1.mp hD)
  · intro hT
    exact (theorem1_sufficiency ρ hT).1

/-- Sec. III.B corollary (proved unconditionally): if a tripartite state `ρ^{ACB}` saturates
`D(A|B) = S(B)`, then the measured subsystem `B` cannot correlate with `C`, i.e., `J(C|B) = 0`
and `ρ^{CB} = ρ^C ⊗ ρ^B`. -/
theorem saturation_precludes_env_correlation [Nonempty dA] [Nonempty dC] [Nonempty dB]
    (ρ : MState (dA × dC × dB)) :
    let ρAB : MState (dA × dB) := (ρ.relabel (swapMidRight dA dC dB)).traceRight
    let ρCB : MState (dC × dB) := ρ.traceLeft
    quantumDiscord ρAB = Sᵥₙ ρAB.traceLeft →
      classicalCorr ρCB = 0 ∧ ρCB = ρCB.traceRight ⊗ᴹ ρCB.traceLeft := by
  intro ρAB ρCB hsat
  have htrade := discord_classicalCorr_tradeoff_mixed ρ
  have hnn := (quantumDiscord_nonneg ρCB).1
  have hJ0 : classicalCorr ρCB = 0 := by linarith
  exact ⟨hJ0, (classicalCorr_eq_zero_iff_prod ρCB).mp hJ0⟩

/-- Theorem 3 & Eqs. (18)–(21) of Xi–Lu–Wang–Li (2012) (arXiv:1111.3837v4, proved unconditionally
for any trapped-left state): if `ρ^{AB} ≅ |ψ⟩⟨ψ|^{A B^L} ⊗ ρ^{B^R}`, then
`D(A|B) = D(B|A) = E_F(A:B) = S(A)` and `S(B) - S(A) = S(AB)`. -/
theorem theorem3_all_equals_of_trapped [Nonempty dA] [Nonempty dB] (ρ : MState (dA × dB))
    (h : IsTrappedPureLeft ρ) :
    quantumDiscord ρ = Sᵥₙ ρ.traceRight ∧
      quantumDiscord ρ.SWAP = Sᵥₙ ρ.traceRight ∧
      (EoF ρ : ℝ) = Sᵥₙ ρ.traceRight ∧
      Sᵥₙ ρ.traceLeft - Sᵥₙ ρ.traceRight = Sᵥₙ ρ := by
  rcases h with ⟨dBL, dBR, _, _, _, _, _, _, U, e, ψ, ρBR, heq⟩
  let σ : MState (dA × (dBL × dBR)) :=
    (ρ.uConj (kronUnitary 1 U)).relabel (Equiv.prodCongr (Equiv.refl dA) e)
  have hSσ : Sᵥₙ σ = Sᵥₙ ρBR := by
    have h1 : Sᵥₙ σ = Sᵥₙ σ.assoc' := (Sᵥₙ_of_assoc'_eq σ).symm
    rw [h1, heq, Sᵥₙ_prod_eq, Sᵥₙ_of_pure_zero, zero_add]
  have hσR : σ.traceRight = (MState.pure ψ).traceRight := by
    apply MState.ext_m
    ext a₁ a₂
    change ∑ bLR : dBL × dBR, σ.assoc'.m ((a₁, bLR.1), bLR.2) ((a₂, bLR.1), bLR.2) =
      ∑ bL : dBL, (MState.pure ψ).m (a₁, bL) (a₂, bL)
    rw [heq, Fintype.sum_prod_type]
    have htr : ∑ bR : dBR, ρBR.m bR bR = 1 := ρBR.tr'
    calc
      ∑ bL : dBL, ∑ bR : dBR, (MState.pure ψ).m (a₁, bL) (a₂, bL) * ρBR.m bR bR
          = ∑ bL : dBL, (MState.pure ψ).m (a₁, bL) (a₂, bL) * ∑ bR : dBR, ρBR.m bR bR :=
            Finset.sum_congr rfl fun bL _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ bL : dBL, (MState.pure ψ).m (a₁, bL) (a₂, bL) := by simp [htr]
  have hσL : σ.traceLeft = (MState.pure ψ).traceLeft ⊗ᴹ ρBR := by
    apply MState.ext_m
    ext ⟨bL₁, bR₁⟩ ⟨bL₂, bR₂⟩
    change ∑ a : dA, σ.assoc'.m ((a, bL₁), bR₁) ((a, bL₂), bR₂) =
      (∑ a : dA, (MState.pure ψ).m (a, bL₁) (a, bL₂)) * ρBR.m bR₁ bR₂
    rw [heq, Finset.sum_mul]
    rfl
  -- Construct the lifted projective POVM `{|bL⟩⟨bL| ⊗ I_{B^R}}` on `B^L × B^R`.
  let Λ : POVM dBL (dBL × dBR) :=
    { mats := fun bL =>
        ⟨Matrix.single bL bL (1 : ℂ) ⊗ₖ (1 : Matrix dBR dBR ℂ), by
          rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
            Matrix.conjTranspose_one]
          congr 1
          ext x y
          simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
          by_cases hb : bL = y ∧ bL = x
          · simp [hb.1]
          · have hb' : ¬ (bL = x ∧ bL = y) := fun ⟨h1, h2⟩ => hb ⟨h2, h1⟩
            simp [hb, hb']⟩
      nonneg := fun bL => by
        rw [HermitianMat.zero_le_iff]
        change (Matrix.single bL bL (1 : ℂ) ⊗ₖ (1 : Matrix dBR dBR ℂ)).PosSemidef
        rw [Matrix.posSemidef_iff_dotProduct_mulVec]
        refine ⟨?_, fun v => ?_⟩
        · rw [Matrix.IsHermitian, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]
          congr 1
          ext x y
          simp only [Matrix.conjTranspose_apply, Matrix.single_apply]
          by_cases hb : bL = y ∧ bL = x
          · simp [hb.1]
          · have hb' : ¬ (bL = x ∧ bL = y) := fun ⟨h1, h2⟩ => hb ⟨h2, h1⟩
            simp [hb, hb']
        · have hrew : star v ⬝ᵥ ((Matrix.single bL bL (1 : ℂ) ⊗ₖ (1 : Matrix dBR dBR ℂ)) *ᵥ v) =
              ∑ bR : dBR, star (v (bL, bR)) * v (bL, bR) := by
            simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.kroneckerMap_apply,
              Matrix.single_apply, Matrix.one_apply, Fintype.sum_prod_type]
            rw [Finset.sum_eq_single bL]
            · refine Finset.sum_congr rfl fun bR _ => ?_
              congr 1
              rw [Finset.sum_eq_single bL]
              · rw [Finset.sum_eq_single bR]
                · simp
                · intro bR' _ hne; simp [Ne.symm hne]
                · simp
              · intro bL' _ hne
                exact Finset.sum_eq_zero fun bR' _ => by simp [Ne.symm hne]
              · simp
            · intro bL' _ hne
              refine Finset.sum_eq_zero fun bR _ => ?_
              have h0 : ∑ x : dBL, ∑ y : dBR,
                  (if bL = bL' ∧ bL = x then (1 : ℂ) else 0) * (if bR = y then 1 else 0) * v (x, y) = 0 :=
                Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => by simp [Ne.symm hne]
              rw [h0, mul_zero]
            · simp
          rw [hrew]
          exact Finset.sum_nonneg fun bR _ => star_mul_self_nonneg (v (bL, bR))
      normalized := by
        rw [HermitianMat.ext_iff, HermitianMat.mat_finset_sum]
        ext ⟨bL₁, bR₁⟩ ⟨bL₂, bR₂⟩
        simp only [Matrix.sum_apply, HermitianMat.mat_mk, Matrix.kroneckerMap_apply,
          Matrix.single_apply, Matrix.one_apply, HermitianMat.mat_one, Prod.mk.injEq]
        by_cases hL : bL₁ = bL₂
        · subst hL
          rw [Finset.sum_eq_single bL₁]
          · simp
          · intro b _ hb; simp [hb]
          · simp
        · simp only [hL, false_and, ↓reduceIte]
          refine Finset.sum_eq_zero fun b _ => ?_
          have hne : ¬ (b = bL₁ ∧ b = bL₂) := fun ⟨h1, h2⟩ => hL (h1.symm.trans h2)
          simp [hne] }
  have hUnnorm : ∀ bL a₁ a₂,
      unnormPostMat σ (Λ.mats bL) a₁ a₂ = ψ (a₁, bL) * star (ψ (a₂, bL)) := by
    intro bL a₁ a₂
    rw [unnormPostMat_apply']
    have hΛm : ∀ x y : dBL × dBR, (Λ.mats bL).mat x y =
        (if bL = x.1 ∧ bL = y.1 then (1 : ℂ) else 0) * (if x.2 = y.2 then 1 else 0) := by
      intro x y
      change (Matrix.single bL bL (1 : ℂ) ⊗ₖ (1 : Matrix dBR dBR ℂ)) x y = _
      simp [Matrix.kroneckerMap_apply, Matrix.single_apply, Matrix.one_apply]
    have hσm : ∀ p₁ p₂ : dA × (dBL × dBR),
        σ.m p₁ p₂ = (MState.pure ψ).m (p₁.1, p₁.2.1) (p₂.1, p₂.2.1) * ρBR.m p₁.2.2 p₂.2.2 := by
      intro p₁ p₂
      exact congrFun (congrFun (congrArg MState.m heq) ((p₁.1, p₁.2.1), p₁.2.2)) ((p₂.1, p₂.2.1), p₂.2.2)
    simp_rw [hσm, hΛm, Fintype.sum_prod_type]
    rw [Finset.sum_eq_single bL]
    · have hinner : ∀ bR₁ : dBR,
          ∑ bL₂ : dBL, ∑ bR₂ : dBR,
            (MState.pure ψ).m (a₁, bL) (a₂, bL₂) * ρBR.m bR₁ bR₂ *
              ((if bL = bL₂ ∧ bL = bL then (1 : ℂ) else 0) * (if bR₂ = bR₁ then 1 else 0)) =
          (MState.pure ψ).m (a₁, bL) (a₂, bL) * ρBR.m bR₁ bR₁ := by
        intro bR₁
        rw [Finset.sum_eq_single bL]
        · rw [Finset.sum_eq_single bR₁]
          · simp
          · intro bR₂ _ hb; simp [hb]
          · simp
        · intro bL₂ _ hb
          exact Finset.sum_eq_zero fun bR₂ _ => by simp [Ne.symm hb]
        · simp
      calc
        ∑ bR₁ : dBR, ∑ bL₂ : dBL, ∑ bR₂ : dBR,
            (MState.pure ψ).m (a₁, bL) (a₂, bL₂) * ρBR.m bR₁ bR₂ *
              ((if bL = bL₂ ∧ bL = bL then (1 : ℂ) else 0) * (if bR₂ = bR₁ then 1 else 0))
            = ∑ bR₁ : dBR, (MState.pure ψ).m (a₁, bL) (a₂, bL) * ρBR.m bR₁ bR₁ :=
              Finset.sum_congr rfl fun bR₁ _ => hinner bR₁
        _ = (MState.pure ψ).m (a₁, bL) (a₂, bL) * ∑ bR₁ : dBR, ρBR.m bR₁ bR₁ :=
              (Finset.mul_sum _ _ _).symm
        _ = ψ (a₁, bL) * star (ψ (a₂, bL)) := by
              have htr : ∑ bR : dBR, ρBR.m bR bR = 1 := ρBR.tr'
              rw [htr, mul_one]
              rfl
    · intro bL₁ _ hb
      refine Finset.sum_eq_zero fun bR₁ _ => Finset.sum_eq_zero fun bL₂ _ =>
        Finset.sum_eq_zero fun bR₂ _ => by simp [Ne.symm hb]
    · simp
  have hzero : ∀ bL : dBL, (povmOutcomeProb σ Λ bL : ℝ) * Sᵥₙ (postState σ Λ bL) = 0 := by
    intro bL
    by_cases hp0 : (povmOutcomeProb σ Λ bL : ℝ) = 0
    · simp [hp0]
    · have hp_pos : 0 < (povmOutcomeProb σ Λ bL : ℝ) :=
        lt_of_le_of_ne (povmOutcomeProb σ Λ bL).zero_le (Ne.symm hp0)
      have htrC : (unnormPostMat σ (Λ.mats bL)).trace = ((povmOutcomeProb σ Λ bL : ℝ) : ℂ) := by
        unfold unnormPostMat
        rw [Matrix.traceRight_trace, Matrix.trace_mul_one_kron_right, Matrix.trace_mul_comm]
        exact (HermitianMat.inner_eq_trace_rc (𝕜 := ℂ) (Λ.mats bL) σ.traceLeft.M).symm
      have hnorm : ∑ a : dA, ‖ψ (a, bL)‖ ^ 2 = (povmOutcomeProb σ Λ bL : ℝ) := by
        apply Complex.ofReal_injective
        rw [← htrC]
        simp only [Matrix.trace, Matrix.diag_apply, hUnnorm, Complex.ofReal_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      let c : ℝ := (Real.sqrt (povmOutcomeProb σ Λ bL : ℝ))⁻¹
      let χ : Ket dA :=
        ⟨fun a => (c : ℂ) * ψ (a, bL), by
          have hcsq : c ^ 2 = (povmOutcomeProb σ Λ bL : ℝ)⁻¹ := by
            simp only [c, inv_pow, Real.sq_sqrt hp_pos.le]
          calc
            ∑ a : dA, ‖(c : ℂ) * ψ (a, bL)‖ ^ 2
                = ∑ a : dA, c ^ 2 * ‖ψ (a, bL)‖ ^ 2 := by
                  refine Finset.sum_congr rfl fun a _ => ?_
                  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
            _ = c ^ 2 * ∑ a : dA, ‖ψ (a, bL)‖ ^ 2 := (Finset.mul_sum _ _ _).symm
            _ = 1 := by rw [hcsq, hnorm, inv_mul_cancel₀ hp0]⟩
      have hpost_pure : postState σ Λ bL = MState.pure χ := by
        apply MState.ext_m
        ext a₁ a₂
        have hL : (postState σ Λ bL).m a₁ a₂ =
            (((povmOutcomeProb σ Λ bL : ℝ)⁻¹ : ℝ) : ℂ) * unnormPostMat σ (Λ.mats bL) a₁ a₂ := by
          simp only [postState, hp0, ↓reduceDIte, MState.m, HermitianMat.mat_mk, Matrix.smul_apply,
            Complex.real_smul]
        have hR : (MState.pure χ).m a₁ a₂ = (c : ℂ) * ψ (a₁, bL) * ((c : ℂ) * star (ψ (a₂, bL))) := by
          change χ a₁ * star (χ a₂) = _
          simp only [χ, Ket.apply, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hcsq : ((c : ℂ) * (c : ℂ)) = (((povmOutcomeProb σ Λ bL : ℝ)⁻¹ : ℝ) : ℂ) := by
          rw [← Complex.ofReal_mul]
          congr 1
          simp only [c, ← mul_inv, Real.mul_self_sqrt hp_pos.le]
        rw [hL, hR, hUnnorm, ← hcsq]
        ring
      rw [hpost_pure, Sᵥₙ_of_pure_zero, mul_zero]
  have hJσ_ge : Sᵥₙ σ.traceRight ≤ classicalCorr σ := by
    have h1 := qMutualInfo_qcState_le_classicalCorr' σ Λ
    rw [qMutualInfo_qcState_eq_povmHolevo] at h1
    unfold povmHolevo at h1
    have hsum0 : ∑ bL : dBL, (povmOutcomeProb σ Λ bL : ℝ) * Sᵥₙ (postState σ Λ bL) = 0 :=
      Finset.sum_eq_zero fun bL _ => hzero bL
    rw [hsum0, sub_zero] at h1
    exact h1
  have hJσ : classicalCorr σ = Sᵥₙ σ.traceRight :=
    le_antisymm (quantumDiscord_nonneg σ).2.2.1 hJσ_ge
  have hDσ : quantumDiscord σ = Sᵥₙ σ.traceRight := by
    unfold quantumDiscord qMutualInfo
    rw [hJσ, hσL, hσR, hSσ, Sᵥₙ_prod_eq, Sᵥₙ_of_partial_eq ψ]
    ring
  have hDρ : quantumDiscord ρ = Sᵥₙ ρ.traceRight := by
    have hu := quantumDiscord_localUnitary ρ 1 U
    have hrel := classicalCorr_relabel (ρ.uConj (kronUnitary 1 U)) (Equiv.refl dA) e
    have htrR : σ.traceRight = ρ.traceRight := by
      apply MState.ext_m
      ext a₁ a₂
      have h1 : σ.traceRight.m a₁ a₂ = (ρ.uConj (kronUnitary 1 U)).traceRight.m a₁ a₂ := by
        change ∑ bLR : dBL × dBR, (ρ.uConj (kronUnitary 1 U)).m (a₁, e bLR) (a₂, e bLR) =
          ∑ b : dB, (ρ.uConj (kronUnitary 1 U)).m (a₁, b) (a₂, b)
        exact Equiv.sum_comp e (fun b => (ρ.uConj (kronUnitary 1 U)).m (a₁, b) (a₂, b))
      rw [h1, hu.1]
      change ((1 : Matrix dA dA ℂ) * ρ.traceRight.m * (1 : Matrix dA dA ℂ)ᴴ) a₁ a₂ = ρ.traceRight.m a₁ a₂
      simp
    rw [← hu.2.2.2.2, ← hrel.2, hDσ, htrR]
  have hSwap := theorem1_sufficiency ρ.SWAP
    ((isTrappedPureLeft_iff_swap_right ρ).mp
      ⟨dBL, dBR, inferInstance, inferInstance, inferInstance,
        inferInstance, inferInstance, inferInstance, U, e, ψ, ρBR, heq⟩)
  rw [MState.traceLeft_SWAP, MState.traceRight_SWAP, Sᵥₙ_of_SWAP_eq, EoF_symm] at hSwap
  exact ⟨hDρ, hSwap.1, hSwap.2.2, hSwap.2.1⟩

/-- Theorem 3 & Eq. (21) of Xi–Lu–Wang–Li (2012) (arXiv:1111.3837v4): assuming
`ArakiLiebEqualityStructure dB dA`, `S(B) - S(A) = S(AB)` implies
`D(A|B) = D(B|A) = E_F(A:B) = S(A)`. -/
theorem theorem3_of_araki_lieb_structure [Nonempty dA] [Nonempty dB]
    (hAL : ArakiLiebEqualityStructure dB dA) (ρ : MState (dA × dB))
    (h : Sᵥₙ ρ.traceLeft - Sᵥₙ ρ.traceRight = Sᵥₙ ρ) :
    quantumDiscord ρ = Sᵥₙ ρ.traceRight ∧
      quantumDiscord ρ.SWAP = Sᵥₙ ρ.traceRight ∧
      (EoF ρ : ℝ) = Sᵥₙ ρ.traceRight := by
  have hAL_swap : Sᵥₙ ρ.SWAP.traceRight - Sᵥₙ ρ.SWAP.traceLeft = Sᵥₙ ρ.SWAP := by
    rwa [MState.traceRight_SWAP, MState.traceLeft_SWAP, Sᵥₙ_of_SWAP_eq]
  have hT_left : IsTrappedPureLeft ρ :=
    (isTrappedPureLeft_iff_swap_right ρ).mpr (hAL ρ.SWAP hAL_swap)
  have hall := theorem3_all_equals_of_trapped ρ hT_left
  exact ⟨hall.1, hall.2.1, hall.2.2.1⟩

end MainTheorems

section Example2x4

/-- The maximally entangled Bell state `|Φ⁺⟩ = (|00⟩ + |11⟩) / √2` on `Fin 2 × Fin 2`. -/
def bellPhiPlus : Ket (Fin 2 × Fin 2) where
  vec p := if p.1 = p.2 then ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) else 0
  normalized' := by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, ↓reduceIte, zero_ne_one, one_ne_zero, norm_zero,
      ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero, zero_add, norm_inv,
      Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num

/-- Binary encoding `Fin 2 × Fin 2 ≃ Fin 4` mapping `(bL, bR) ↦ 2 * bL + bR`. -/
def fin2ProdFin2EquivFin4 : Fin 2 × Fin 2 ≃ Fin 4 where
  toFun p := ⟨2 * p.1.val + p.2.val, by omega⟩
  invFun k := (⟨k.val / 2, by omega⟩, ⟨k.val % 2, by omega⟩)
  left_inv p := by
    ext <;> dsimp <;> omega
  right_inv k := by
    ext; dsimp; omega

/-- The `2 × 4` bipartite state `ρ^{AB} = |Φ⁺⟩⟨Φ⁺|^{A B^L} ⊗ (I_2 / 2)^{B^R}` in Eq. (22) of
Xi–Lu–Wang–Li (2012) (arXiv:1111.3837v4), represented on `Fin 2 × Fin 4`. -/
def example2x4State : MState (Fin 2 × Fin 4) :=
  ((MState.pure bellPhiPlus ⊗ᴹ (MState.uniform (d := Fin 2))).assoc).relabel
    (Equiv.prodCongr (Equiv.refl (Fin 2)) fin2ProdFin2EquivFin4.symm)

/-- Explicit `8 × 8` matrix entries of Eq. (22) of Xi–Lu–Wang–Li (2012) (arXiv:1111.3837v4),
indexed by `Fin 2 × Fin 4` (lexicographic row/column index `4 * a + b ∈ {0, …, 7}`). -/
def example2x4Entry (p q : Fin 2 × Fin 4) : ℂ :=
  if (p = (0, 0) ∨ p = (1, 2)) ∧ (q = (0, 0) ∨ q = (1, 2)) then (1 / 4 : ℂ)
  else if (p = (0, 1) ∨ p = (1, 3)) ∧ (q = (0, 1) ∨ q = (1, 3)) then (1 / 4 : ℂ)
  else 0

/-- Eq. (22) verification: every matrix entry of `example2x4State` matches the explicit `8 × 8`
density matrix in Eq. (22) of Xi–Lu–Wang–Li (2012) (arXiv:1111.3837v4). -/
theorem example2x4_entries_eq22 (p q : Fin 2 × Fin 4) :
    example2x4State.m p q = example2x4Entry p q := by
  have hsqrt : ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) * ((Real.sqrt 2 : ℝ)⁻¹ : ℂ) = (1 / 2 : ℂ) := by
    rw [← Complex.ofReal_inv, ← Complex.ofReal_mul, ← mul_inv,
      Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rcases p with ⟨a₁, b₁⟩
  rcases q with ⟨a₂, b₂⟩
  change (MState.pure bellPhiPlus).m (a₁, (fin2ProdFin2EquivFin4.symm b₁).1)
        (a₂, (fin2ProdFin2EquivFin4.symm b₂).1) *
      (MState.uniform (d := Fin 2)).m (fin2ProdFin2EquivFin4.symm b₁).2
        (fin2ProdFin2EquivFin4.symm b₂).2 =
    example2x4Entry (a₁, b₁) (a₂, b₂)
  have hunif : ∀ x y : Fin 2, (MState.uniform (d := Fin 2)).m x y = if x = y then (1 / 2 : ℂ) else 0 := by
    intro x y
    change Matrix.diagonal (fun _ : Fin 2 => ((ProbDistribution.uniform (0 : Fin 2) : ℝ) : ℂ)) x y = _
    simp only [Matrix.diagonal_apply, ProbDistribution.uniform_def]
    by_cases h : x = y
    · simp [h]
    · simp [h]
  rw [hunif]
  simp only [MState.pure_apply, bellPhiPlus, Ket.apply, example2x4Entry, fin2ProdFin2EquivFin4,
    Equiv.coe_fn_symm_mk]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp [hsqrt] <;> norm_num

/-- Sec. III.B reduced states of Eq. (22): `ρ^A = I_2 / 2` and `ρ^B = I_4 / 4`. -/
theorem example2x4_reduced_states :
    example2x4State.traceRight = MState.uniform ∧
      example2x4State.traceLeft = MState.uniform := by
  have hunif2 : ∀ x y : Fin 2, (MState.uniform (d := Fin 2)).m x y = if x = y then (1 / 2 : ℂ) else 0 := by
    intro x y
    change Matrix.diagonal (fun _ : Fin 2 => ((ProbDistribution.uniform (0 : Fin 2) : ℝ) : ℂ)) x y = _
    simp only [Matrix.diagonal_apply, ProbDistribution.uniform_def]
    by_cases h : x = y <;> simp [h]
  have hunif4 : ∀ x y : Fin 4, (MState.uniform (d := Fin 4)).m x y = if x = y then (1 / 4 : ℂ) else 0 := by
    intro x y
    change Matrix.diagonal (fun _ : Fin 4 => ((ProbDistribution.uniform (0 : Fin 4) : ℝ) : ℂ)) x y = _
    simp only [Matrix.diagonal_apply, ProbDistribution.uniform_def]
    by_cases h : x = y <;> simp [h]
  constructor
  · apply MState.ext_m
    ext a₁ a₂
    change ∑ b : Fin 4, example2x4State.m (a₁, b) (a₂, b) = (MState.uniform (d := Fin 2)).m a₁ a₂
    simp_rw [example2x4_entries_eq22, hunif2]
    fin_cases a₁ <;> fin_cases a₂ <;>
      simp [Fin.sum_univ_four, example2x4Entry] <;> norm_num
  · apply MState.ext_m
    ext b₁ b₂
    change ∑ a : Fin 2, example2x4State.m (a, b₁) (a, b₂) = (MState.uniform (d := Fin 4)).m b₁ b₂
    simp_rw [example2x4_entries_eq22, hunif4]
    fin_cases b₁ <;> fin_cases b₂ <;>
      simp [Fin.sum_univ_two, example2x4Entry]

/-- Eqs. (23)–(24) of Xi–Lu–Wang–Li (2012) (arXiv:1111.3837v4, in bits, `log₂`):
`S(AB) = 1`, `S(A) = 1`, `S(B) = 2`, and `D(A|B) = D(B|A) = E_F(A:B) = 1`. -/
theorem example2x4_entropies_and_correlations :
    S_bit example2x4State = 1 ∧
      S_bit example2x4State.traceRight = 1 ∧
      S_bit example2x4State.traceLeft = 2 ∧
      D_bit example2x4State = 1 ∧
      D_bit example2x4State.SWAP = 1 ∧
      EoF_bit example2x4State = 1 := by
  have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num : (1 : ℝ) < 2)).ne'
  have htrapped : IsTrappedPureLeft example2x4State := by
    refine ⟨Fin 2, Fin 2, inferInstance, inferInstance, inferInstance,
      inferInstance, inferInstance, inferInstance, 1, fin2ProdFin2EquivFin4,
      bellPhiPlus, MState.uniform, ?_⟩
    apply MState.ext_m
    ext ⟨⟨a₁, bL₁⟩, bR₁⟩ ⟨⟨a₂, bL₂⟩, bR₂⟩
    have hu1 : example2x4State.uConj (kronUnitary (1 : Matrix.unitaryGroup (Fin 2) ℂ)
        (1 : Matrix.unitaryGroup (Fin 4) ℂ)) = example2x4State := by
      apply MState.ext_m
      change (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ)) *
        example2x4State.m * ((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ (1 : Matrix (Fin 4) (Fin 4) ℂ))ᴴ) =
        example2x4State.m
      simp
    rw [hu1]
    change example2x4State.m (a₁, fin2ProdFin2EquivFin4 (bL₁, bR₁))
        (a₂, fin2ProdFin2EquivFin4 (bL₂, bR₂)) =
      (MState.pure bellPhiPlus ⊗ᴹ (MState.uniform (d := Fin 2))).m ((a₁, bL₁), bR₁) ((a₂, bL₂), bR₂)
    simp [example2x4State, MState.relabel_m]
    rfl
  have hall := theorem3_all_equals_of_trapped example2x4State htrapped
  have hred := example2x4_reduced_states
  have hSA : Sᵥₙ example2x4State.traceRight = Real.log 2 := by
    rw [hred.1, Sᵥₙ_uniform_eq]
    norm_num
  have hSB : Sᵥₙ example2x4State.traceLeft = 2 * Real.log 2 := by
    rw [hred.2, Sᵥₙ_uniform_eq]
    have h4 : (Fintype.card (Fin 4) : ℝ) = (2 : ℝ) ^ (2 : ℕ) := by norm_num
    rw [h4, Real.log_pow]
    ring
  have hSAB : Sᵥₙ example2x4State = Real.log 2 := by
    linarith [hall.2.2.2, hSA, hSB]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold S_bit; rw [hSAB, div_self hlog2_ne]
  · unfold S_bit; rw [hSA, div_self hlog2_ne]
  · unfold S_bit; rw [hSB, mul_div_cancel_right₀ 2 hlog2_ne]
  · unfold D_bit; rw [hall.1, hSA, div_self hlog2_ne]
  · unfold D_bit; rw [hall.2.1, hSA, div_self hlog2_ne]
  · unfold EoF_bit; rw [hall.2.2.1, hSA, div_self hlog2_ne]

end Example2x4

section TwoQubitErratumAndRepairedBound

/-- Computational basis ket `|0⟩` on `Fin 2`. -/
def qubitZeroKet : Ket (Fin 2) where
  vec i := if i = 0 then 1 else 0
  normalized' := by simp [Fin.sum_univ_two]

/-- Counterexample state `ρ = (I_2 / 2) ⊗ |0⟩⟨0|` on `Fin 2 × Fin 2` for confirmed erratum `e002`
in Sec. III.C Eq. (25) of Xi–Lu–Wang–Li (2012) (arXiv:1111.3837v4). -/
def twoQubitCounterexample : MState (Fin 2 × Fin 2) :=
  (MState.uniform (d := Fin 2)) ⊗ᴹ MState.pure qubitZeroKet

/-- Confirmed erratum `e002` (Sec. III.C Eq. (25) of arXiv:1111.3837v4): Xi–Lu–Wang–Li assert
that for every mixed two-qubit state, `|S(A) - S(B)| < S(AB)` and `D(A|B) < S(B)`. However,
`ρ = (I_2 / 2) ⊗ |0⟩⟨0|` is a mixed two-qubit state (`S(AB) = log 2 > 0`, not pure) that
saturates both `|S(A) - S(B)| = S(AB)` and `D(A|B) = 0 = S(B)`. -/
theorem erratum_eq25_mixed_two_qubit_counterexample :
    0 < Sᵥₙ twoQubitCounterexample ∧
      (∀ ψ : Ket (Fin 2 × Fin 2), twoQubitCounterexample ≠ MState.pure ψ) ∧
      |Sᵥₙ twoQubitCounterexample.traceRight - Sᵥₙ twoQubitCounterexample.traceLeft| =
        Sᵥₙ twoQubitCounterexample ∧
      quantumDiscord twoQubitCounterexample = Sᵥₙ twoQubitCounterexample.traceLeft := by
  have hS : Sᵥₙ twoQubitCounterexample = Real.log 2 := by
    unfold twoQubitCounterexample
    rw [Sᵥₙ_prod_eq, Sᵥₙ_uniform_eq, Sᵥₙ_of_pure_zero, add_zero]
    norm_num
  have hSpos : 0 < Sᵥₙ twoQubitCounterexample := by
    rw [hS]
    exact Real.log_pos (by norm_num : (1 : ℝ) < 2)
  have hnotPure : ∀ ψ : Ket (Fin 2 × Fin 2), twoQubitCounterexample ≠ MState.pure ψ := by
    intro ψ hEq
    have h0 : Sᵥₙ twoQubitCounterexample = 0 := by rw [hEq, Sᵥₙ_of_pure_zero]
    linarith
  have hSA : Sᵥₙ twoQubitCounterexample.traceRight = Real.log 2 := by
    unfold twoQubitCounterexample
    rw [MState.traceRight_prod_eq, Sᵥₙ_uniform_eq]
    norm_num
  have hSB : Sᵥₙ twoQubitCounterexample.traceLeft = 0 := by
    unfold twoQubitCounterexample
    rw [MState.traceLeft_prod_eq, Sᵥₙ_of_pure_zero]
  have habs : |Sᵥₙ twoQubitCounterexample.traceRight - Sᵥₙ twoQubitCounterexample.traceLeft| =
      Sᵥₙ twoQubitCounterexample := by
    rw [hSA, hSB, hS, sub_zero, abs_of_pos (Real.log_pos (by norm_num : (1 : ℝ) < 2))]
  have hD : quantumDiscord twoQubitCounterexample = Sᵥₙ twoQubitCounterexample.traceLeft := by
    have hnn := (quantumDiscord_nonneg twoQubitCounterexample).2.2.2
    have hle := quantumDiscord_le_entropy_measured twoQubitCounterexample
    linarith
  exact ⟨hSpos, hnotPure, habs, hD⟩

/-- Any mixed state (`0 < S(σ)`) has at least two distinct strictly positive eigenvalues. -/
private lemma exists_two_pos_eigenvalues {d : Type} [Fintype d] [DecidableEq d]
    (σ : MState d) (hS : 0 < Sᵥₙ σ) :
    ∃ i₁ i₂ : d, i₁ ≠ i₂ ∧ 0 < σ.M.H.eigenvalues i₁ ∧ 0 < σ.M.H.eigenvalues i₂ := by
  by_contra hno
  push Not at hno
  have hsum : ∑ i : d, σ.M.H.eigenvalues i = 1 := by
    have h1 : σ.m.trace = ∑ i : d, (σ.M.H.eigenvalues i : ℂ) := σ.M.H.trace_eq_sum_eigenvalues
    have htr : σ.m.trace = 1 := σ.tr'
    rw [htr] at h1
    have h2 : ((∑ i : d, σ.M.H.eigenvalues i : ℝ) : ℂ) = (1 : ℂ) := by
      simpa [Complex.ofReal_sum] using h1.symm
    exact Complex.ofReal_injective (by simpa using h2)
  have hex : ∃ i₀ : d, 0 < σ.M.H.eigenvalues i₀ := by
    by_contra hall0
    push Not at hall0
    have h0 : ∑ i : d, σ.M.H.eigenvalues i ≤ 0 := Finset.sum_nonpos fun i _ => hall0 i
    linarith
  rcases hex with ⟨i₀, hi₀⟩
  have hother0 : ∀ j : d, j ≠ i₀ → σ.M.H.eigenvalues j = 0 := by
    intro j hj
    exact le_antisymm (hno i₀ j hj.symm hi₀) (σ.psd.eigenvalues_nonneg j)
  have hi₀_eq : σ.M.H.eigenvalues i₀ = 1 := by
    rw [← hsum, Finset.sum_eq_single i₀]
    · intro j _ hj; exact hother0 j hj
    · simp
  have hS0 : Sᵥₙ σ = 0 := by
    change ∑ i : d, Real.negMulLog (σ.M.H.eigenvalues i) = 0
    rw [Finset.sum_eq_single i₀]
    · simp [hi₀_eq]
    · intro j _ hj; simp [hother0 j hj]
    · simp
  linarith

/-- Elementary `ℂ²` orthogonality obstruction: three vectors in `Fin 2 → ℂ` cannot be
pairwise orthogonal and all nonzero. -/
private lemma not_three_pairwise_orth_in_C2 (x y z : Fin 2 → ℂ)
    (hx : star (x 0) * x 0 + star (x 1) * x 1 ≠ 0)
    (hy : star (y 0) * y 0 + star (y 1) * y 1 ≠ 0)
    (hz : star (z 0) * z 0 + star (z 1) * z 1 ≠ 0)
    (hxy : star (x 0) * y 0 + star (x 1) * y 1 = 0)
    (hxz : star (x 0) * z 0 + star (x 1) * z 1 = 0)
    (hyz : star (y 0) * z 0 + star (y 1) * z 1 = 0) : False := by
  have hzy : star (z 0) * y 0 + star (z 1) * y 1 = 0 := by
    have h := congrArg star hyz
    simpa [star_add, star_mul', star_star, mul_comm] using h
  have hdet0 : y 0 * z 1 - y 1 * z 0 = 0 := by
    have h0 : star (x 0) * (y 0 * z 1 - y 1 * z 0) = 0 := by
      calc
        star (x 0) * (y 0 * z 1 - y 1 * z 0)
            = (star (x 0) * y 0 + star (x 1) * y 1) * z 1 -
                y 1 * (star (x 0) * z 0 + star (x 1) * z 1) := by ring
        _ = 0 := by rw [hxy, hxz]; ring
    have h1 : star (x 1) * (y 0 * z 1 - y 1 * z 0) = 0 := by
      calc
        star (x 1) * (y 0 * z 1 - y 1 * z 0)
            = y 0 * (star (x 0) * z 0 + star (x 1) * z 1) -
                (star (x 0) * y 0 + star (x 1) * y 1) * z 0 := by ring
        _ = 0 := by rw [hxy, hxz]; ring
    by_cases hx0 : star (x 0) = 0
    · by_cases hx1 : star (x 1) = 0
      · exact False.elim (hx (by rw [hx0, hx1]; ring))
      · exact (mul_eq_zero.mp h1).resolve_left hx1
    · exact (mul_eq_zero.mp h0).resolve_left hx0
  have hlag : (star (y 0) * y 0 + star (y 1) * y 1) * (star (z 0) * z 0 + star (z 1) * z 1) -
      (star (y 0) * z 0 + star (y 1) * z 1) * (star (z 0) * y 0 + star (z 1) * y 1) =
      (y 0 * z 1 - y 1 * z 0) * star (y 0 * z 1 - y 1 * z 0) := by
    simp only [star_sub, star_mul']
    ring
  rw [hyz, hzy, hdet0, zero_mul, zero_mul, sub_zero] at hlag
  exact mul_ne_zero hy hz hlag

/-- Repaired Sec. III.C Eq. (25) single-sided strict upper bound (proved unconditionally,
without assuming Zhang–Wu / HJPW): for any mixed two-qubit state `ρ` whose measured marginal
`ρ^B` is also mixed (`0 < S(AB)` and `0 < S(B)`), we have strict Araki–Lieb inequality
`S(A) - S(B) < S(AB)` and strict discord upper bound `D(A|B) < S(B)`. -/
theorem two_qubit_mixed_strict_discord_bound (ρ : MState (Fin 2 × Fin 2))
    (hρ : 0 < Sᵥₙ ρ) (hB : 0 < Sᵥₙ ρ.traceLeft) :
    Sᵥₙ ρ.traceRight - Sᵥₙ ρ.traceLeft < Sᵥₙ ρ ∧ quantumDiscord ρ < Sᵥₙ ρ.traceLeft := by
  have hD_le : quantumDiscord ρ ≤ Sᵥₙ ρ.traceLeft := quantumDiscord_le_entropy_measured ρ
  have hAL_le : Sᵥₙ ρ.traceRight - Sᵥₙ ρ.traceLeft ≤ Sᵥₙ ρ :=
    le_trans (le_abs_self _) (Sᵥₙ_triangle_subaddivity ρ)
  suffices hne : quantumDiscord ρ ≠ Sᵥₙ ρ.traceLeft by
    have hD_lt : quantumDiscord ρ < Sᵥₙ ρ.traceLeft := lt_of_le_of_ne hD_le hne
    have hAL_ne : Sᵥₙ ρ.traceRight - Sᵥₙ ρ.traceLeft ≠ Sᵥₙ ρ := fun heq =>
      hne ((lemma2_saturation_equiv ρ).1.mpr heq)
    exact ⟨lt_of_le_of_ne hAL_le hAL_ne, hD_lt⟩
  intro hsat
  let dE := Fin 2 × Fin 2
  let ψ : Ket (Fin 2 × dE × Fin 2) := ρ.purify.relabel (swapMidRight (Fin 2) dE (Fin 2)).symm
  let ρEB : MState (dE × Fin 2) := (MState.pure ψ).traceLeft
  obtain ⟨hD_prod, _, hSE, hρB⟩ := purify_EB_product_iff ρ
  have hprod : ρEB = ρEB.traceRight ⊗ᴹ ρEB.traceLeft := hD_prod.mp hsat
  have hSE_pos : 0 < Sᵥₙ ρEB.traceRight := by rw [hSE]; exact hρ
  have hSB_pos : 0 < Sᵥₙ ρEB.traceLeft := by rw [hρB]; exact hB
  obtain ⟨e₁, e₂, he_ne, hlam₁, hlam₂⟩ := exists_two_pos_eigenvalues ρEB.traceRight hSE_pos
  obtain ⟨b₁, b₂, hb_ne, hmu₁, hmu₂⟩ := exists_two_pos_eigenvalues ρEB.traceLeft hSB_pos
  let UE : Matrix dE dE ℂ := ρEB.traceRight.M.H.eigenvectorUnitary.val
  let UB : Matrix (Fin 2) (Fin 2) ℂ := ρEB.traceLeft.M.H.eigenvectorUnitary.val
  have hUE_eig : ∀ i j : dE,
      ∑ x : dE, ∑ y : dE, star (UE x i) * ρEB.traceRight.m x y * UE y j =
        if i = j then (ρEB.traceRight.M.H.eigenvalues i : ℂ) else 0 := by
    intro i j
    have hspec := ρEB.traceRight.M.H.conjStarAlgAut_star_eigenvectorUnitary
    have hdiag : UEᴴ * ρEB.traceRight.m * UE =
        Matrix.diagonal (fun r => (ρEB.traceRight.M.H.eigenvalues r : ℂ)) := by
      have hspec' : UEᴴ * ρEB.traceRight.m * (UEᴴ)ᴴ =
          Matrix.diagonal (fun r => (ρEB.traceRight.M.H.eigenvalues r : ℂ)) := hspec
      rwa [Matrix.conjTranspose_conjTranspose] at hspec'
    have h1 := congrFun (congrFun hdiag i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at h1
    rw [← h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
  have hUB_eig : ∀ i j : Fin 2,
      ∑ x : Fin 2, ∑ y : Fin 2, star (UB x i) * ρEB.traceLeft.m x y * UB y j =
        if i = j then (ρEB.traceLeft.M.H.eigenvalues i : ℂ) else 0 := by
    intro i j
    have hspec := ρEB.traceLeft.M.H.conjStarAlgAut_star_eigenvectorUnitary
    have hdiag : UBᴴ * ρEB.traceLeft.m * UB =
        Matrix.diagonal (fun r => (ρEB.traceLeft.M.H.eigenvalues r : ℂ)) := by
      have hspec' : UBᴴ * ρEB.traceLeft.m * (UBᴴ)ᴴ =
          Matrix.diagonal (fun r => (ρEB.traceLeft.M.H.eigenvalues r : ℂ)) := hspec
      rwa [Matrix.conjTranspose_conjTranspose] at hspec'
    have h1 := congrFun (congrFun hdiag i) j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.diagonal_apply] at h1
    rw [← h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun y _ => (Finset.sum_mul _ _ _).symm
  -- Map each product eigenstate `u_r ⊗ v_s` into `ℂ²` via `y(r, s)(a) := ∑ p, star (ψ (a, p)) * (UE p.1 r * UB p.2 s)`.
  let yvec : dE → Fin 2 → Fin 2 → ℂ := fun r s a =>
    ∑ p : dE × Fin 2, star (ψ (a, p)) * (UE p.1 r * UB p.2 s)
  have hinner : ∀ (r₁ r₂ : dE) (s₁ s₂ : Fin 2),
      star (yvec r₁ s₁ 0) * yvec r₂ s₂ 0 + star (yvec r₁ s₁ 1) * yvec r₂ s₂ 1 =
        (if r₁ = r₂ then (ρEB.traceRight.M.H.eigenvalues r₁ : ℂ) else 0) *
          (if s₁ = s₂ then (ρEB.traceLeft.M.H.eigenvalues s₁ : ℂ) else 0) := by
    intro r₁ r₂ s₁ s₂
    have hsumA :
        star (yvec r₁ s₁ 0) * yvec r₂ s₂ 0 + star (yvec r₁ s₁ 1) * yvec r₂ s₂ 1 =
        ∑ p : dE × Fin 2, ∑ q : dE × Fin 2,
          star (UE p.1 r₁ * UB p.2 s₁) * ρEB.m p q * (UE q.1 r₂ * UB q.2 s₂) := by
      rw [← Fin.sum_univ_two (f := fun a : Fin 2 => star (yvec r₁ s₁ a) * yvec r₂ s₂ a)]
      have hterm : ∀ a : Fin 2,
          star (yvec r₁ s₁ a) * yvec r₂ s₂ a =
          ∑ p : dE × Fin 2, ∑ q : dE × Fin 2,
            star (UE p.1 r₁ * UB p.2 s₁) * (ψ (a, p) * star (ψ (a, q))) *
              (UE q.1 r₂ * UB q.2 s₂) := by
        intro a
        simp only [yvec, star_sum, star_mul', star_star]
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => by ring
      simp_rw [hterm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      change ∑ a : Fin 2, star (UE p.1 r₁ * UB p.2 s₁) * (ψ (a, p) * star (ψ (a, q))) *
          (UE q.1 r₂ * UB q.2 s₂) =
        star (UE p.1 r₁ * UB p.2 s₁) * (∑ a : Fin 2, ψ (a, p) * star (ψ (a, q))) *
          (UE q.1 r₂ * UB q.2 s₂)
      rw [Finset.mul_sum, Finset.sum_mul]
    rw [hsumA]
    have hprod_m : ∀ p q : dE × Fin 2,
        ρEB.m p q = ρEB.traceRight.m p.1 q.1 * ρEB.traceLeft.m p.2 q.2 :=
      fun p q => congrFun (congrFun (congrArg MState.m hprod) p) q
    simp_rw [hprod_m, Fintype.sum_prod_type]
    rw [← hUE_eig r₁ r₂, ← hUB_eig s₁ s₂]
    have hstep1 :
        (∑ e₁' : dE, ∑ b₁' : Fin 2, ∑ e₂' : dE, ∑ b₂' : Fin 2,
          star (UE e₁' r₁ * UB b₁' s₁) * (ρEB.traceRight.m e₁' e₂' * ρEB.traceLeft.m b₁' b₂') *
            (UE e₂' r₂ * UB b₂' s₂)) =
        ∑ e₁' : dE, ∑ e₂' : dE, ∑ b₁' : Fin 2, ∑ b₂' : Fin 2,
          (star (UE e₁' r₁) * ρEB.traceRight.m e₁' e₂' * UE e₂' r₂) *
            (star (UB b₁' s₁) * ρEB.traceLeft.m b₁' b₂' * UB b₂' s₂) := by
      refine Finset.sum_congr rfl fun e₁' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₂' _ => Finset.sum_congr rfl fun b₁' _ =>
        Finset.sum_congr rfl fun b₂' _ => by
          rw [star_mul']; ring
    rw [hstep1]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₁' _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun e₂' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b₁' _ => (Finset.mul_sum _ _ _).symm
  -- Three pairwise orthogonal nonzero vectors in `ℂ²`: `(e₁, b₁)`, `(e₁, b₂)`, `(e₂, b₁)`.
  have h11 : star (yvec e₁ b₁ 0) * yvec e₁ b₁ 0 + star (yvec e₁ b₁ 1) * yvec e₁ b₁ 1 ≠ 0 := by
    rw [hinner]
    simp only [↓reduceIte]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam₁.ne') (Complex.ofReal_ne_zero.mpr hmu₁.ne')
  have h12 : star (yvec e₁ b₂ 0) * yvec e₁ b₂ 0 + star (yvec e₁ b₂ 1) * yvec e₁ b₂ 1 ≠ 0 := by
    rw [hinner]
    simp only [↓reduceIte]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam₁.ne') (Complex.ofReal_ne_zero.mpr hmu₂.ne')
  have h21 : star (yvec e₂ b₁ 0) * yvec e₂ b₁ 0 + star (yvec e₂ b₁ 1) * yvec e₂ b₁ 1 ≠ 0 := by
    rw [hinner]
    simp only [↓reduceIte]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr hlam₂.ne') (Complex.ofReal_ne_zero.mpr hmu₁.ne')
  have ho1 : star (yvec e₁ b₁ 0) * yvec e₁ b₂ 0 + star (yvec e₁ b₁ 1) * yvec e₁ b₂ 1 = 0 := by
    rw [hinner]; simp [hb_ne]
  have ho2 : star (yvec e₁ b₁ 0) * yvec e₂ b₁ 0 + star (yvec e₁ b₁ 1) * yvec e₂ b₁ 1 = 0 := by
    rw [hinner]; simp [he_ne]
  have ho3 : star (yvec e₁ b₂ 0) * yvec e₂ b₁ 0 + star (yvec e₁ b₂ 1) * yvec e₂ b₁ 1 = 0 := by
    rw [hinner]; simp [he_ne]
  exact not_three_pairwise_orth_in_C2 (yvec e₁ b₁) (yvec e₁ b₂) (yvec e₂ b₁) h11 h12 h21 ho1 ho2 ho3

/-- Repaired Sec. III.C Eq. (25) two-sided strict bound (proved unconditionally): for any mixed
two-qubit state whose reduced states `ρ^A` and `ρ^B` are both mixed, both quantum discords
strictly obey `D(A|B) < S(B)` and `D(B|A) < S(A)`. -/
theorem two_qubit_both_marginals_mixed_strict (ρ : MState (Fin 2 × Fin 2))
    (hρ : 0 < Sᵥₙ ρ) (hA : 0 < Sᵥₙ ρ.traceRight) (hB : 0 < Sᵥₙ ρ.traceLeft) :
    quantumDiscord ρ < Sᵥₙ ρ.traceLeft ∧ quantumDiscord ρ.SWAP < Sᵥₙ ρ.traceRight := by
  have h1 := (two_qubit_mixed_strict_discord_bound ρ hρ hB).2
  have hρ_swap : 0 < Sᵥₙ ρ.SWAP := by rwa [Sᵥₙ_of_SWAP_eq]
  have hB_swap : 0 < Sᵥₙ ρ.SWAP.traceLeft := by rwa [MState.traceLeft_SWAP]
  have h2 := (two_qubit_mixed_strict_discord_bound ρ.SWAP hρ_swap hB_swap).2
  rw [MState.traceLeft_SWAP] at h2
  exact ⟨h1, h2⟩

end TwoQubitErratumAndRepairedBound

end

end QatlibQuantumInformation.Papers.DiscordUpper12
