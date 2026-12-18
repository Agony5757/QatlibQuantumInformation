module

public import QatlibQuantumInformation.Papers.SuperDiscord23.HighDimSuperDiscord

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Super quantum discord bounds, three-term spectrum, examples, and errata `e003`–`e005`

Continuation of `HighDimSuperDiscord` for Jianming Zhou, Xiaoli Hu, and Naihuan Jing,
*On super quantum discord for high-dimensional bipartite state*, arXiv:2312.13664v2.

Main results:
1. **Super quantum discord & `d = 2` exactness (`c002`, `c003`, `c004`)**:
   Defines `weakClassicalCorr`, `specialWeakClassicalCorr`, `superQuantumDiscord`, and
   `specialSuperDiscord`; proves `D_bit ρ.SWAP ≤ superQuantumDiscord d x ρ ≤ specialSuperDiscord d x ρ`,
   `0 ≤ superQuantumDiscord d x ρ`, and the exact `D = 2` (`d = 0`) equality
   `superQuantumDiscord 0 x ρ = specialSuperDiscord 0 x ρ`.
2. **Repaired Theorems 2.1 & 2.2 (`c002`, `c003`, `s004`, `s005`)**:
   Exact optimization `specialWeakClassicalCorr d x ρ = (2 / D²) paperH (c |tanh x|)` for
   diagonal `T = diag(c₁, c₂, c₃)` (Theorem 2.1 repaired), lower bound
   `(2 / D²) paperH (t̄ |tanh x|) ≤ specialWeakClassicalCorr d x ρ` for general `3 × 3` `T`
   (Theorem 2.2 repaired), monotonicity in `|x|`, and strong-measurement limits `x → ±∞`.
3. **Three-term state construction, exact spectrum & mutual information, Example 1, and errata
   `e003` & `e004` (`c002`, `c003`, `c004`, `s006`)**:
   Constructs `threeTermState d c₁ c₂ c₃` via the involutive embedded Bell basis unitary
   `bellBasisEmbed d`; proves exact eigenvalues (`τ_k / D²` and `D² - 4` copies of `1 / D²`),
   Eq. (2.19) mutual information, Eq. (2.20), repaired Example 1 with `(1 + 3c) log₂(1 + 3c)`
   and its `D → ∞` vanishing limit, plus confirmed counterexamples for `e003` (printed `2 / D`
   goes strictly negative on `D = 3`, Eq. (2.12) has trace `1 / D ≠ 1`, p. 7's `|c₁|+|c₂|+|c₃| ≤ 1`
   fails on the valid Werner singlet) and `e004` (Eq. (2.22)'s `1 - 3c < 0` on `(1/3, 1]` and
   Eq. (2.17)'s `D² - 4 ≠ D - 4` multiplicity miscount).
4. **Pure/classical weak-measurement refutations (`e005`) and `D(c₁, c₂, c₃, x)` (`c005`, `s007`)**:
   Refutes Eq. (2.23) (on `|Φ⁺⟩` at `x = 0`, `weakClassicalCorr = 0` and `SD = 2 ≠ 1 = E`),
   Eq. (2.25) (on `(1/2)(|00⟩⟨00| + |11⟩⟨11|)` at `x = 0`, `weakClassicalCorr = 0` and `SD = 1 ≠ 0`),
   and p. 11's `c = 0` strict increase of `D(c₁, c₂, c₃, x)`. Proves Eq. (2.26), strict increase of
   `D` on `(0, ∞)` whenever `c > 0`, and the valid strong-measurement pure-state relation.
-/

namespace QatlibQuantumInformation.Papers.SuperDiscord23

noncomputable section

open BigOperators ComplexOrder Matrix Filter Topology
open scoped RealInnerProductSpace InnerProductSpace Kronecker ENNReal NNReal

open QatlibQuantumInformation.Papers.DiscordUpper12

/-! ## Section 2b: Super quantum discord definitions, `D = 2` exactness, and repaired Theorems 2.1–2.2 -/

/-- The `SU(2)`-parameterized special weak-measurement classical correlation `J̃(ρ)` (Eqs. (2.3), (2.9))
measured in bits (`log₂`). -/
def specialWeakClassicalCorr (d : ℕ) (x : ℝ) (ρ : MState (Fin (d + 2) × Fin (d + 2))) : ℝ :=
  ⨆ q : { q : ℝ × ℝ × ℝ × ℝ // q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 1 },
    I_bit (qcState ρ.SWAP
      (rotWeakPOVM d x (su2Embed d q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2 q.property)))

/-- Full weak-measurement classical correlation `J_w(ρ)` over all unitaries `V ∈ U(d + 2)` in bits. -/
def weakClassicalCorr (d : ℕ) (x : ℝ) (ρ : MState (Fin (d + 2) × Fin (d + 2))) : ℝ :=
  ⨆ V : Matrix.unitaryGroup (Fin (d + 2)) ℂ,
    I_bit (qcState ρ.SWAP (rotWeakPOVM d x V))

/-- Super quantum discord `SD(ρ) = I_bit(ρ) - J_w(ρ)` in bits (Eq. (1.6)). -/
def superQuantumDiscord (d : ℕ) (x : ℝ) (ρ : MState (Fin (d + 2) × Fin (d + 2))) : ℝ :=
  I_bit ρ - weakClassicalCorr d x ρ

/-- Special super quantum discord upper bound `I_bit(ρ) - J̃(ρ)` in bits. -/
def specialSuperDiscord (d : ℕ) (x : ℝ) (ρ : MState (Fin (d + 2) × Fin (d + 2))) : ℝ :=
  I_bit ρ - specialWeakClassicalCorr d x ρ

/-- Diagonal three-term correlation matrix `D⁻² (I ⊗ I + ∑_{i=1}^3 c_i σ_i ⊗ σ_i)` (Eq. (2.1)). -/
def diagCorrMat (d : ℕ) (c₁ c₂ c₃ : ℝ) :
    Matrix (Fin (d + 2) × Fin (d + 2)) (Fin (d + 2) × Fin (d + 2)) ℂ :=
  corrMat3x3 d (fun j k => if j = k then ![c₁, c₂, c₃] j else 0)

private lemma I_bit_SWAP {dA dB : Type} [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB]
    (ρ : MState (dA × dB)) : I_bit ρ.SWAP = I_bit ρ := by
  unfold I_bit qMutualInfo
  rw [MState.traceLeft_SWAP, MState.traceRight_SWAP]
  have hS : Sᵥₙ ρ.SWAP = Sᵥₙ ρ := by unfold MState.SWAP; exact Sᵥₙ_relabel ρ (Equiv.prodComm dB dA)
  rw [hS]
  ring

private lemma weakClassicalCorr_bddAbove (d : ℕ) (x : ℝ)
    (ρ : MState (Fin (d + 2) × Fin (d + 2))) :
    BddAbove (Set.range fun V : Matrix.unitaryGroup (Fin (d + 2)) ℂ =>
      I_bit (qcState ρ.SWAP (rotWeakPOVM d x V))) := by
  refine ⟨J_bit ρ.SWAP, ?_⟩
  rintro _ ⟨V, rfl⟩
  unfold I_bit J_bit
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_le_div_of_nonneg_right
    (qMutualInfo_qcState_le_classicalCorr ρ.SWAP (rotWeakPOVM d x V)) hlog2.le

private lemma specialWeakClassicalCorr_bddAbove (d : ℕ) (x : ℝ)
    (ρ : MState (Fin (d + 2) × Fin (d + 2))) :
    BddAbove (Set.range fun q : { q : ℝ × ℝ × ℝ × ℝ // q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 1 } =>
      I_bit (qcState ρ.SWAP
        (rotWeakPOVM d x (su2Embed d q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2 q.property)))) := by
  refine ⟨J_bit ρ.SWAP, ?_⟩
  rintro _ ⟨q, rfl⟩
  unfold I_bit J_bit
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  exact div_le_div_of_nonneg_right
    (qMutualInfo_qcState_le_classicalCorr ρ.SWAP _) hlog2.le

private lemma su2Tuple_nonempty :
    Nonempty { q : ℝ × ℝ × ℝ × ℝ // q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 1 } :=
  ⟨⟨(1, 0, 0, 0), by norm_num⟩⟩

/-- General ordering inequalities for super quantum discord:
`0 ≤ D_bit(ρ.SWAP) ≤ superQuantumDiscord d x ρ ≤ specialSuperDiscord d x ρ`. -/
theorem superQuantumDiscord_general_bounds (d : ℕ) (x : ℝ)
    (ρ : MState (Fin (d + 2) × Fin (d + 2))) :
    D_bit ρ.SWAP ≤ superQuantumDiscord d x ρ ∧
      superQuantumDiscord d x ρ ≤ specialSuperDiscord d x ρ ∧
      0 ≤ superQuantumDiscord d x ρ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hWJ : weakClassicalCorr d x ρ ≤ J_bit ρ.SWAP := by
    unfold weakClassicalCorr
    refine ciSup_le fun V => ?_
    unfold I_bit J_bit
    exact div_le_div_of_nonneg_right
      (qMutualInfo_qcState_le_classicalCorr ρ.SWAP (rotWeakPOVM d x V)) hlog2.le
  have hSW : specialWeakClassicalCorr d x ρ ≤ weakClassicalCorr d x ρ := by
    have : Nonempty { q : ℝ × ℝ × ℝ × ℝ // q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 1 } :=
      su2Tuple_nonempty
    unfold specialWeakClassicalCorr weakClassicalCorr
    refine ciSup_le fun q => ?_
    exact le_ciSup (weakClassicalCorr_bddAbove d x ρ)
      (su2Embed d q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2 q.property)
  have hD_nonneg : 0 ≤ D_bit ρ.SWAP := div_nonneg (quantumDiscord_nonneg ρ.SWAP).2.2.2 hlog2.le
  have hD_eq : D_bit ρ.SWAP = I_bit ρ - J_bit ρ.SWAP := by
    rw [← I_bit_SWAP ρ]
    unfold D_bit I_bit J_bit quantumDiscord
    rw [sub_div]
  unfold superQuantumDiscord specialSuperDiscord
  refine ⟨by linarith [hD_eq, hWJ], by linarith [hSW], by linarith [hD_nonneg, hD_eq, hWJ]⟩

/-- Exact `D = 2` (`d = 0`) equality (`c004`): every unitary `U ∈ U(2)` generates the exact same
two-outcome weak POVM as an `SU(2)` unitary `su2Embed 0 t y₁ y₂ y₃`, hence
`weakClassicalCorr 0 x ρ = specialWeakClassicalCorr 0 x ρ` and
`superQuantumDiscord 0 x ρ = specialSuperDiscord 0 x ρ`. -/
theorem superQuantumDiscord_eq_special_dim2 (x : ℝ) (ρ : MState (Fin 2 × Fin 2)) :
    weakClassicalCorr 0 x ρ = specialWeakClassicalCorr 0 x ρ ∧
      superQuantumDiscord 0 x ρ = specialSuperDiscord 0 x ρ := by
  have hW_eq_S : weakClassicalCorr 0 x ρ = specialWeakClassicalCorr 0 x ρ := by
    apply le_antisymm
    · unfold weakClassicalCorr
      refine ciSup_le fun U => ?_
      -- Match the first column (U 0 0, U 1 0) using su2Embed 0 t y₁ y₂ y₃!
      let t : ℝ := (U.val 0 0).re
      let y₃ : ℝ := (U.val 0 0).im
      let y₂ : ℝ := -(U.val 1 0).re
      let y₁ : ℝ := (U.val 1 0).im
      have hU_col : (U.valᴴ * U.val) 0 0 = 1 := by
        have h1 : U.valᴴ * U.val = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
        rw [h1]; simp
      have hnorm : t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1 := by
        have hre := congrArg Complex.re hU_col
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Complex.one_re] at hre
        have h2 : (∑ x : Fin (0 + 2), star (U.val x 0) * U.val x 0) =
            star (U.val 0 0) * U.val 0 0 + star (U.val 1 0) * U.val 1 0 :=
          Fin.sum_univ_two _
        rw [h2] at hre
        simp only [Complex.add_re, Complex.star_def, Complex.mul_re,
          Complex.conj_re, Complex.conj_im] at hre
        dsimp only [t, y₁, y₂, y₃]
        nlinarith
      let W := su2Embed 0 t y₁ y₂ y₃ hnorm
      have hW00 : W.val 0 0 = U.val 0 0 := by
        apply Complex.ext <;>
          simp [W, su2Embed, su2EmbedMat, embProj01, embProjComp, embSigma1, embSigma2, embSigma3,
            t, y₁, y₂, y₃]
      have hW10 : W.val 1 0 = U.val 1 0 := by
        apply Complex.ext <;>
          simp [W, su2Embed, su2EmbedMat, embProj01, embProjComp, embSigma1, embSigma2, embSigma3,
            t, y₁, y₂, y₃]
      have hcol : ∀ a : Fin 2, W.val a 0 = U.val a 0 := by
        intro a; fin_cases a; exact hW00; exact hW10
      have hS3_eq : U.val * embSigma3 0 * U.valᴴ = W.val * embSigma3 0 * W.valᴴ := by
        have hS3_id : embSigma3 0 = (2 : ℂ) • compProj 0 0 - 1 := by
          ext a b
          fin_cases a <;> fin_cases b <;> simp [embSigma3, compProj]
          ring
        have hU1 : U.val * U.valᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
        have hW1 : W.val * W.valᴴ = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp W.property
        rw [hS3_id, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hU1, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one, hW1]
        congr 2
        ext a b
        simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, compProj, Matrix.single_apply]
        simp [hcol a, hcol b]
      have hP01_eq : embProj01 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
        ext a b; fin_cases a <;> fin_cases b <;> simp [embProj01]
      have hU1 : U.val * U.valᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp U.property
      have hW1 : W.val * W.valᴴ = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp W.property
      have hPOVM : rotWeakPOVM 0 x U = rotWeakPOVM 0 x W := by
        unfold rotWeakPOVM
        congr 1
        funext i
        apply HermitianMat.ext
        change U.val * (embWeakOp 0 x i * embWeakOp 0 x i) * U.valᴴ =
          W.val * (embWeakOp 0 x i * embWeakOp 0 x i) * W.valᴴ
        fin_cases i
        · change U.val * (embWeakOp 0 x 0 * embWeakOp 0 x 0) * U.valᴴ =
            W.val * (embWeakOp 0 x 0 * embWeakOp 0 x 0) * W.valᴴ
          rw [(embWeakOp_sq_eq 0 x).1, hP01_eq]
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hU1, hW1, hS3_eq]
        · change U.val * (embWeakOp 0 x 1 * embWeakOp 0 x 1) * U.valᴴ =
            W.val * (embWeakOp 0 x 1 * embWeakOp 0 x 1) * W.valᴴ
          rw [(embWeakOp_sq_eq 0 x).2.1, hP01_eq]
          simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_one, hU1, hW1, hS3_eq]
      rw [hPOVM]
      exact le_ciSup (specialWeakClassicalCorr_bddAbove 0 x ρ) ⟨(t, y₁, y₂, y₃), hnorm⟩
    · have : Nonempty { q : ℝ × ℝ × ℝ × ℝ // q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 1 } :=
        su2Tuple_nonempty
      unfold specialWeakClassicalCorr weakClassicalCorr
      refine ciSup_le fun q => ?_
      exact le_ciSup (weakClassicalCorr_bddAbove 0 x ρ)
        (su2Embed 0 q.val.1 q.val.2.1 q.val.2.2.1 q.val.2.2.2 q.property)
  refine ⟨hW_eq_S, ?_⟩
  unfold superQuantumDiscord specialSuperDiscord
  rw [hW_eq_S]

/-- Helper: axis-aligned `SU(2)` witnesses attaining each of the three coordinate axes `(1,0,0)`,
`(0,1,0)`, `(0,0,1)` for the Bloch vector `z` in `corrMat3x3_weak_classicalCorr`. -/
private lemma su2_axis_witnesses :
    (∃ t y₁ y₂ y₃ : ℝ, t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1 ∧
      2 * (y₁ * y₃ - t * y₂) = 1 ∧ 2 * (y₂ * y₃ + t * y₁) = 0 ∧
      t ^ 2 + y₃ ^ 2 - y₁ ^ 2 - y₂ ^ 2 = 0) ∧
    (∃ t y₁ y₂ y₃ : ℝ, t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1 ∧
      2 * (y₁ * y₃ - t * y₂) = 0 ∧ 2 * (y₂ * y₃ + t * y₁) = 1 ∧
      t ^ 2 + y₃ ^ 2 - y₁ ^ 2 - y₂ ^ 2 = 0) ∧
    (∃ t y₁ y₂ y₃ : ℝ, t ^ 2 + y₁ ^ 2 + y₂ ^ 2 + y₃ ^ 2 = 1 ∧
      2 * (y₁ * y₃ - t * y₂) = 0 ∧ 2 * (y₂ * y₃ + t * y₁) = 0 ∧
      t ^ 2 + y₃ ^ 2 - y₁ ^ 2 - y₂ ^ 2 = 1) := by
  have hsq : ((Real.sqrt 2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by
    rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hmul : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
    rw [← sq, hsq]
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨(Real.sqrt 2)⁻¹, 0, -(Real.sqrt 2)⁻¹, 0, ?_, ?_, by ring, ?_⟩
    · nlinarith [hsq]
    · nlinarith [hmul]
    · nlinarith [hsq]
  · refine ⟨(Real.sqrt 2)⁻¹, (Real.sqrt 2)⁻¹, 0, 0, ?_, by ring, ?_, ?_⟩
    · nlinarith [hsq]
    · nlinarith [hmul]
    · nlinarith [hsq]
  · exact ⟨1, 0, 0, 0, by norm_num, by ring, by ring, by ring⟩

private lemma diagCorrMat_entry (d : ℕ) (c₁ c₂ c₃ : ℝ) (a₁ b₁ a₂ b₂ : Fin (d + 2)) :
    diagCorrMat d c₁ c₂ c₃ (a₁, b₁) (a₂, b₂) =
      ((((d + 2 : ℝ) ^ 2)⁻¹ : ℝ) : ℂ) *
        ((1 : Matrix _ _ ℂ) a₁ a₂ * (1 : Matrix _ _ ℂ) b₁ b₂ +
          (c₁ : ℂ) * (embSigma1 d a₁ a₂ * embSigma1 d b₁ b₂) +
          (c₂ : ℂ) * (embSigma2 d a₁ a₂ * embSigma2 d b₁ b₂) +
          (c₃ : ℂ) * (embSigma3 d a₁ a₂ * embSigma3 d b₁ b₂)) := by
  unfold diagCorrMat corrMat3x3
  have h01 : (0 : Fin 3) ≠ 1 := by decide
  have h02 : (0 : Fin 3) ≠ 2 := by decide
  have h12 : (1 : Fin 3) ≠ 2 := by decide
  simp only [Matrix.smul_apply, Matrix.add_apply, Matrix.kroneckerMap_apply,
    smul_eq_mul, Fin.sum_univ_three, h01, h01.symm, h02, h02.symm, h12, h12.symm, ↓reduceIte,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Complex.ofReal_zero, zero_mul, add_zero, zero_add, Complex.ofReal_inv, Complex.ofReal_pow]
  ring

private lemma embSigma_apply_01 (d : ℕ) :
    (embSigma1 d 0 0 = 0 ∧ embSigma1 d 1 1 = 0 ∧ embSigma1 d 0 1 = 1 ∧ embSigma1 d 1 0 = 1) ∧
    (embSigma2 d 0 0 = 0 ∧ embSigma2 d 1 1 = 0 ∧ embSigma2 d 0 1 = -Complex.I ∧ embSigma2 d 1 0 = Complex.I) ∧
    (embSigma3 d 0 0 = 1 ∧ embSigma3 d 1 1 = -1 ∧ embSigma3 d 0 1 = 0 ∧ embSigma3 d 1 0 = 0) ∧
    (∀ a b : Fin (d + 2), (a ≠ 0 ∧ a ≠ 1) ∨ (b ≠ 0 ∧ b ≠ 1) →
      embSigma1 d a b = 0 ∧ embSigma2 d a b = 0 ∧ embSigma3 d a b = 0) := by
  have h01 : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
    intro h; have := congrArg Fin.val h; simp at this
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_⟩
  · simp [embSigma1, h01.symm]
  · simp [embSigma1, h01]
  · simp [embSigma1, h01]
  · simp [embSigma1, h01.symm]
  · simp [embSigma2, h01.symm]
  · simp [embSigma2, h01]
  · simp [embSigma2, h01]
  · simp [embSigma2, h01.symm]
  · simp [embSigma3, h01.symm]
  · simp [embSigma3, h01]
  · simp [embSigma3, h01]
  · simp [embSigma3, h01.symm]
  · intro a b hab
    rcases hab with ⟨ha0, ha1⟩ | ⟨hb0, hb1⟩
    · refine ⟨?_, ?_, ?_⟩
      · simp [embSigma1, Ne.symm ha0, Ne.symm ha1]
      · simp [embSigma2, Ne.symm ha0, Ne.symm ha1]
      · simp [embSigma3, Ne.symm ha0, Ne.symm ha1]
    · refine ⟨?_, ?_, ?_⟩
      · simp [embSigma1, Ne.symm hb0, Ne.symm hb1]
      · simp [embSigma2, Ne.symm hb0, Ne.symm hb1]
      · simp [embSigma3, Ne.symm hb0, Ne.symm hb1]

/-- Positivity of any `MState` with `ρ.m = diagCorrMat d c₁ c₂ c₃` automatically implies
the four Bell-eigenvalue inequalities `τ_k ≥ 0` and hence `|c₁|, |c₂|, |c₃| ≤ 1`. -/
theorem diagCorrMat_psd_bounds (d : ℕ) (c₁ c₂ c₃ : ℝ)
    (ρ : MState (Fin (d + 2) × Fin (d + 2))) (hρ : ρ.m = diagCorrMat d c₁ c₂ c₃) :
    0 ≤ 1 + c₁ - c₂ + c₃ ∧ 0 ≤ 1 - c₁ + c₂ + c₃ ∧
      0 ≤ 1 + c₁ + c₂ - c₃ ∧ 0 ≤ 1 - c₁ - c₂ - c₃ ∧
      max |c₁| (max |c₂| |c₃|) ≤ 1 := by
  let D : ℝ := d + 2
  have hD2 : 0 < D ^ 2 := by positivity
  have h01 : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
    intro h; have := congrArg Fin.val h; simp at this
  have hpsd := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2
  have hpair_eval : ∀ (p q : Fin (d + 2) × Fin (d + 2)) (s : ℝ), p ≠ q →
      0 ≤ (ρ.m p p + (s : ℂ) * ρ.m p q + (s : ℂ) * ρ.m q p + ((s ^ 2 : ℝ) : ℂ) * ρ.m q q).re := by
    intro p q s hpq
    let v : Fin (d + 2) × Fin (d + 2) → ℂ := fun r => if r = p then 1 else if r = q then (s : ℂ) else 0
    have h0 := (Complex.le_def.mp (hpsd v)).1
    have hval : star v ⬝ᵥ (ρ.m *ᵥ v) =
        ρ.m p p + (s : ℂ) * ρ.m p q + (s : ℂ) * ρ.m q p + ((s ^ 2 : ℝ) : ℂ) * ρ.m q q := by
      have hmv : ∀ r, (ρ.m *ᵥ v) r = ρ.m r p + ρ.m r q * (s : ℂ) := by
        intro r
        simp only [Matrix.mulVec, dotProduct]
        rw [← Finset.sum_sdiff (Finset.subset_univ ({p, q} : Finset _)), add_comm]
        have hrest : ∑ x ∈ (Finset.univ : Finset _) \ {p, q}, ρ.m r x * v x = 0 := by
          refine Finset.sum_eq_zero fun x hx => ?_
          simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
          simp [v, hx.2.1, hx.2.2]
        rw [hrest, add_zero, Finset.sum_pair hpq]
        simp [v, hpq.symm]
      simp only [dotProduct, Pi.star_apply]
      rw [← Finset.sum_sdiff (Finset.subset_univ ({p, q} : Finset _)), add_comm]
      have hrest : ∑ r ∈ (Finset.univ : Finset _) \ {p, q}, star (v r) * (ρ.m *ᵥ v) r = 0 := by
        refine Finset.sum_eq_zero fun r hr => ?_
        simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hr
        simp [v, hr.2.1, hr.2.2]
      rw [hrest, add_zero, Finset.sum_pair hpq, hmv p, hmv q]
      simp only [v, ↓reduceIte, hpq.symm, star_one, one_mul, Complex.star_def, Complex.conj_ofReal,
        Complex.ofReal_pow]
      ring
    rwa [hval] at h0
  obtain ⟨⟨s1_00, s1_11, s1_01, s1_10⟩, ⟨s2_00, s2_11, s2_01, s2_10⟩,
    ⟨s3_00, s3_11, s3_01, s3_10⟩, _⟩ := embSigma_apply_01 d
  have h00_00 : ρ.m (0, 0) (0, 0) = (((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 + (c₃ : ℂ)) := by
    rw [hρ, diagCorrMat_entry]; simp [s1_00, s2_00, s3_00, D]
  have h11_11 : ρ.m (1, 1) (1, 1) = (((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 + (c₃ : ℂ)) := by
    rw [hρ, diagCorrMat_entry]; simp [s1_11, s2_11, s3_11, D]
  have h00_11 : ρ.m (0, 0) (1, 1) = (((D ^ 2)⁻¹ : ℝ) : ℂ) * ((c₁ : ℂ) - (c₂ : ℂ)) := by
    rw [hρ, diagCorrMat_entry]
    simp only [s1_01, s2_01, s3_01, Matrix.one_apply_ne h01, neg_mul, mul_neg, neg_neg,
      Complex.I_mul_I, D]
    ring
  have h11_00 : ρ.m (1, 1) (0, 0) = (((D ^ 2)⁻¹ : ℝ) : ℂ) * ((c₁ : ℂ) - (c₂ : ℂ)) := by
    rw [hρ, diagCorrMat_entry]
    simp only [s1_10, s2_10, s3_10, Matrix.one_apply_ne h01.symm, Complex.I_mul_I, D]
    ring
  have h01_01 : ρ.m (0, 1) (0, 1) = (((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 - (c₃ : ℂ)) := by
    rw [hρ, diagCorrMat_entry]
    simp only [s1_00, s1_11, s2_00, s2_11, s3_00, s3_11, Matrix.one_apply_eq, D]
    ring
  have h10_10 : ρ.m (1, 0) (1, 0) = (((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 - (c₃ : ℂ)) := by
    rw [hρ, diagCorrMat_entry]
    simp only [s1_00, s1_11, s2_00, s2_11, s3_00, s3_11, Matrix.one_apply_eq, D]
    ring
  have h01_10 : ρ.m (0, 1) (1, 0) = (((D ^ 2)⁻¹ : ℝ) : ℂ) * ((c₁ : ℂ) + (c₂ : ℂ)) := by
    rw [hρ, diagCorrMat_entry]
    simp [s1_01, s1_10, s2_01, s2_10, s3_01, s3_10, Matrix.one_apply_ne h01, Complex.I_mul_I, D]
  have h10_01 : ρ.m (1, 0) (0, 1) = (((D ^ 2)⁻¹ : ℝ) : ℂ) * ((c₁ : ℂ) + (c₂ : ℂ)) := by
    rw [hρ, diagCorrMat_entry]
    simp [s1_01, s1_10, s2_01, s2_10, s3_01, s3_10, Matrix.one_apply_ne h01.symm, Complex.I_mul_I, D]
  have hne0 : ((0, 0) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 1) := fun h => h01 (congrArg Prod.fst h)
  have hne1 : ((0, 1) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 0) := fun h => h01 (congrArg Prod.fst h)
  have hinv_pos : 0 < (D ^ 2)⁻¹ := inv_pos.mpr hD2
  have ht0 : 0 ≤ 1 + c₁ - c₂ + c₃ := by
    have h := hpair_eval (0, 0) (1, 1) 1 hne0
    rw [h00_00, h00_11, h11_00, h11_11] at h
    have hre : ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 + ↑c₃) + ((1 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (↑c₁ - ↑c₂)) +
        ((1 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (↑c₁ - ↑c₂)) +
        ((1 ^ 2 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 + ↑c₃))).re =
        (D ^ 2)⁻¹ * (2 * (1 + c₁ - c₂ + c₃)) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
      ring
    rw [hre] at h
    nlinarith
  have ht1 : 0 ≤ 1 - c₁ + c₂ + c₃ := by
    have h := hpair_eval (0, 0) (1, 1) (-1) hne0
    rw [h00_00, h00_11, h11_00, h11_11] at h
    have hre : ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 + ↑c₃) + ((-1 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (↑c₁ - ↑c₂)) +
        ((-1 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (↑c₁ - ↑c₂)) +
        (((-1) ^ 2 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 + ↑c₃))).re =
        (D ^ 2)⁻¹ * (2 * (1 - c₁ + c₂ + c₃)) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
      ring
    rw [hre] at h
    nlinarith
  have ht2 : 0 ≤ 1 + c₁ + c₂ - c₃ := by
    have h := hpair_eval (0, 1) (1, 0) 1 hne1
    rw [h01_01, h01_10, h10_01, h10_10] at h
    have hre : ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 - ↑c₃) + ((1 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (↑c₁ + ↑c₂)) +
        ((1 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (↑c₁ + ↑c₂)) +
        ((1 ^ 2 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 - ↑c₃))).re =
        (D ^ 2)⁻¹ * (2 * (1 + c₁ + c₂ - c₃)) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
      ring
    rw [hre] at h
    nlinarith
  have ht3 : 0 ≤ 1 - c₁ - c₂ - c₃ := by
    have h := hpair_eval (0, 1) (1, 0) (-1) hne1
    rw [h01_01, h01_10, h10_01, h10_10] at h
    have hre : ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 - ↑c₃) + ((-1 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (↑c₁ + ↑c₂)) +
        ((-1 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (↑c₁ + ↑c₂)) +
        (((-1) ^ 2 : ℝ) : ℂ) * ((((D ^ 2)⁻¹ : ℝ) : ℂ) * (1 - ↑c₃))).re =
        (D ^ 2)⁻¹ * (2 * (1 - c₁ - c₂ - c₃)) := by
      simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.one_im,
        Complex.ofReal_re, Complex.ofReal_im, Complex.add_im, Complex.sub_im, Complex.mul_im]
      ring
    rw [hre] at h
    nlinarith
  refine ⟨ht0, ht1, ht2, ht3, ?_⟩
  have hc1 : |c₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc2 : |c₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  have hc3 : |c₃| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
  exact max_le hc1 (max_le hc2 hc3)

/-- Helper: `Real.tanh` is strictly increasing on `ℝ`. -/
private lemma tanh_strictMono : StrictMono Real.tanh := by
  intro a b hab
  rw [Real.tanh_eq_sinh_div_cosh, Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.sinh_eq,
    Real.cosh_eq, Real.cosh_eq]
  have h1 : 0 < Real.exp a + Real.exp (-a) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  have h2 : 0 < Real.exp b + Real.exp (-b) := add_pos (Real.exp_pos _) (Real.exp_pos _)
  rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0),
    div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), div_lt_div_iff₀ h1 h2]
  have hp1 : Real.exp a * Real.exp (-b) = Real.exp (a - b) := by rw [← Real.exp_add]; ring_nf
  have hp2 : Real.exp (-a) * Real.exp b = Real.exp (b - a) := by rw [← Real.exp_add]; ring_nf
  have hlt : Real.exp (a - b) < Real.exp (b - a) := Real.exp_lt_exp.mpr (by linarith)
  nlinarith

/-- Helper: `|Real.tanh x|` is monotone in `|x|` and tends to `1` as `x → ±∞`. -/
private lemma abs_tanh_mono_and_limits :
    (∀ x₁ x₂ : ℝ, |x₁| ≤ |x₂| → |Real.tanh x₁| ≤ |Real.tanh x₂|) ∧
      Filter.Tendsto (fun x : ℝ => |Real.tanh x|) Filter.atTop (nhds 1) ∧
      Filter.Tendsto (fun x : ℝ => |Real.tanh x|) Filter.atBot (nhds 1) := by
  have habs : ∀ x : ℝ, |Real.tanh x| = Real.tanh |x| := by
    intro x
    rcases le_total 0 x with hx | hx
    · rw [abs_of_nonneg hx, abs_of_nonneg]
      rw [← Real.tanh_zero]; exact tanh_strictMono.monotone hx
    · rw [abs_of_nonpos hx]
      have hle : Real.tanh x ≤ 0 := by rw [← Real.tanh_zero]; exact tanh_strictMono.monotone hx
      rw [abs_of_nonpos hle, Real.tanh_neg]
  have hlim := weakCoefficient_strong_limits
  have htanh_top : Filter.Tendsto Real.tanh Filter.atTop (nhds 1) := by
    have h1 : ∀ x : ℝ, Real.tanh x = 2 * weakCoefficient 1 x ^ 2 - 1 := by
      intro x
      unfold weakCoefficient
      rw [Real.sq_sqrt (by linarith [Real.neg_one_lt_tanh x])]; ring
    have hfun : Real.tanh = fun x => 2 * weakCoefficient 1 x ^ 2 - 1 := funext h1
    rw [hfun]
    have h := ((tendsto_const_nhds (x := (2 : ℝ)).mul (hlim.2.1.pow 2)).sub
      (tendsto_const_nhds (x := (1 : ℝ))))
    convert h using 2
    norm_num
  have htanh_bot : Filter.Tendsto Real.tanh Filter.atBot (nhds (-1)) := by
    have hneg : Real.tanh = fun x => -Real.tanh (-x) := by
      funext x; rw [Real.tanh_neg, neg_neg]
    rw [hneg]
    simpa using (htanh_top.comp Filter.tendsto_neg_atBot_atTop).neg
  refine ⟨fun x₁ x₂ h => ?_, ?_, ?_⟩
  · rw [habs x₁, habs x₂]; exact tanh_strictMono.monotone h
  · have hc := (continuous_abs.tendsto 1).comp htanh_top
    simpa [Function.comp_def, abs_one] using hc
  · have hc := (continuous_abs.tendsto (-1)).comp htanh_bot
    simpa [Function.comp_def, abs_neg, abs_one] using hc

/-- Continuity of `paperH` on `ℝ` (via `Real.continuous_negMulLog`). -/
theorem paperH_continuous : Continuous paperH := by
  unfold paperH
  exact ((Real.continuous_negMulLog.comp (continuous_const.add continuous_id)).add
    (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).neg.div_const _

/-- Repaired Theorem 2.1 (`c002` / `s004`, correcting `e003`'s `2 / D` prefactor to `2 / D²`):
for any valid bipartite state `ρ` with `ρ.m = diagCorrMat d c₁ c₂ c₃` and `c = max |c₁| (max |c₂| |c₃|)`:
1. `specialWeakClassicalCorr d x ρ = (2 / (d + 2)²) * paperH (c * |Real.tanh x|)` (Eq. (2.9)),
2. `superQuantumDiscord d x ρ ≤ I_bit ρ - (2 / (d + 2)²) * paperH (c * |Real.tanh x|)` (repaired Eq. (2.10)),
3. `specialSuperDiscord d x ρ` is nonincreasing in `|x|`,
4. As `x → +∞` and `x → -∞`, `specialWeakClassicalCorr d x ρ → (2 / (d + 2)²) * paperH c`
   and `specialSuperDiscord d x ρ → I_bit ρ - (2 / (d + 2)²) * paperH c`. -/
theorem theorem21_repaired_exact (d : ℕ) (c₁ c₂ c₃ : ℝ)
    (ρ : MState (Fin (d + 2) × Fin (d + 2))) (hρ : ρ.m = diagCorrMat d c₁ c₂ c₃) :
    let c : ℝ := max |c₁| (max |c₂| |c₃|)
    (∀ x : ℝ, specialWeakClassicalCorr d x ρ = (2 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x|)) ∧
    (∀ x : ℝ, superQuantumDiscord d x ρ ≤ I_bit ρ - (2 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x|)) ∧
    (∀ x₁ x₂ : ℝ, |x₁| ≤ |x₂| → specialSuperDiscord d x₂ ρ ≤ specialSuperDiscord d x₁ ρ) ∧
    Filter.Tendsto (fun x : ℝ => specialWeakClassicalCorr d x ρ) Filter.atTop
      (nhds ((2 / (d + 2 : ℝ) ^ 2) * paperH c)) ∧
    Filter.Tendsto (fun x : ℝ => specialWeakClassicalCorr d x ρ) Filter.atBot
      (nhds ((2 / (d + 2 : ℝ) ^ 2) * paperH c)) := by
  dsimp only
  let c : ℝ := max |c₁| (max |c₂| |c₃|)
  have hc0 : 0 ≤ c := le_trans (abs_nonneg c₁) (le_max_left _ _)
  have hc1 : c ≤ 1 := (diagCorrMat_psd_bounds d c₁ c₂ c₃ ρ hρ).2.2.2.2
  have hc1_le : |c₁| ≤ c := le_max_left _ _
  have hc2_le : |c₂| ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
  have hc3_le : |c₃| ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
  let T : Fin 3 → Fin 3 → ℝ := fun j k => if j = k then ![c₁, c₂, c₃] j else 0
  have hspec : ∀ x : ℝ, specialWeakClassicalCorr d x ρ =
      (2 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x|) := by
    intro x
    have htx0 : 0 ≤ |Real.tanh x| := abs_nonneg _
    have htx1 : |Real.tanh x| ≤ 1 := abs_le.mpr
      ⟨(Real.neg_one_lt_tanh x).le, (Real.tanh_lt_one x).le⟩
    have hct_le1 : c * |Real.tanh x| ≤ 1 := by nlinarith
    apply le_antisymm
    · have : Nonempty { q : ℝ × ℝ × ℝ × ℝ // q.1 ^ 2 + q.2.1 ^ 2 + q.2.2.1 ^ 2 + q.2.2.2 ^ 2 = 1 } :=
        su2Tuple_nonempty
      unfold specialWeakClassicalCorr
      refine ciSup_le fun ⟨⟨t, y₁, y₂, y₃⟩, hnorm⟩ => ?_
      have hcc := (corrMat3x3_weak_classicalCorr d T ρ hρ x t y₁ y₂ y₃ hnorm).2
      rw [hcc]
      let z0 : ℝ := 2 * (y₁ * y₃ - t * y₂)
      let z1 : ℝ := 2 * (y₂ * y₃ + t * y₁)
      let z2 : ℝ := t ^ 2 + y₃ ^ 2 - y₁ ^ 2 - y₂ ^ 2
      have hz_norm : z0 ^ 2 + z1 ^ 2 + z2 ^ 2 = 1 := by
        dsimp only [z0, z1, z2]; nlinarith [hnorm]
      have hw0 : (∑ j : Fin 3, (match j with | 0 => z0 | 1 => z1 | 2 => z2) * T j 0) = z0 * c₁ := by
        simp [T]
      have hw1 : (∑ j : Fin 3, (match j with | 0 => z0 | 1 => z1 | 2 => z2) * T j 1) = z1 * c₂ := by
        simp [T]
      have hw2 : (∑ j : Fin 3, (match j with | 0 => z0 | 1 => z1 | 2 => z2) * T j 2) = z2 * c₃ := by
        simp [T]
      change (2 / (d + 2 : ℝ) ^ 2) * paperH (|Real.tanh x| *
          Real.sqrt ((∑ j : Fin 3, (match j with | 0 => z0 | 1 => z1 | 2 => z2) * T j 0) ^ 2 +
            (∑ j : Fin 3, (match j with | 0 => z0 | 1 => z1 | 2 => z2) * T j 1) ^ 2 +
            (∑ j : Fin 3, (match j with | 0 => z0 | 1 => z1 | 2 => z2) * T j 2) ^ 2)) ≤ _
      rw [hw0, hw1, hw2]
      have hsq_le : (z0 * c₁) ^ 2 + (z1 * c₂) ^ 2 + (z2 * c₃) ^ 2 ≤ c ^ 2 := by
        have h1 : c₁ ^ 2 ≤ c ^ 2 := by nlinarith [sq_abs c₁, hc1_le, abs_nonneg c₁]
        have h2 : c₂ ^ 2 ≤ c ^ 2 := by nlinarith [sq_abs c₂, hc2_le, abs_nonneg c₂]
        have h3 : c₃ ^ 2 ≤ c ^ 2 := by nlinarith [sq_abs c₃, hc3_le, abs_nonneg c₃]
        have hm0 : z0 ^ 2 * c₁ ^ 2 ≤ z0 ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_left h1 (sq_nonneg z0)
        have hm1 : z1 ^ 2 * c₂ ^ 2 ≤ z1 ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_left h2 (sq_nonneg z1)
        have hm2 : z2 ^ 2 * c₃ ^ 2 ≤ z2 ^ 2 * c ^ 2 := mul_le_mul_of_nonneg_left h3 (sq_nonneg z2)
        calc (z0 * c₁) ^ 2 + (z1 * c₂) ^ 2 + (z2 * c₃) ^ 2
            = z0 ^ 2 * c₁ ^ 2 + z1 ^ 2 * c₂ ^ 2 + z2 ^ 2 * c₃ ^ 2 := by ring
          _ ≤ z0 ^ 2 * c ^ 2 + z1 ^ 2 * c ^ 2 + z2 ^ 2 * c ^ 2 := by linarith
          _ = (z0 ^ 2 + z1 ^ 2 + z2 ^ 2) * c ^ 2 := by ring
          _ = c ^ 2 := by rw [hz_norm, one_mul]
      have hθ_le : |Real.tanh x| * Real.sqrt ((z0 * c₁) ^ 2 + (z1 * c₂) ^ 2 + (z2 * c₃) ^ 2) ≤
          c * |Real.tanh x| := by
        have hrt : Real.sqrt ((z0 * c₁) ^ 2 + (z1 * c₂) ^ 2 + (z2 * c₃) ^ 2) ≤ c := by
          calc Real.sqrt ((z0 * c₁) ^ 2 + (z1 * c₂) ^ 2 + (z2 * c₃) ^ 2)
              ≤ Real.sqrt (c ^ 2) := Real.sqrt_le_sqrt hsq_le
            _ = c := Real.sqrt_sq hc0
        rw [mul_comm]
        exact mul_le_mul_of_nonneg_right hrt htx0
      have hθ_nonneg : 0 ≤ |Real.tanh x| * Real.sqrt ((z0 * c₁) ^ 2 + (z1 * c₂) ^ 2 + (z2 * c₃) ^ 2) :=
        mul_nonneg htx0 (Real.sqrt_nonneg _)
      exact mul_le_mul_of_nonneg_left
        (paperH_strictMonoOn.monotoneOn ⟨hθ_nonneg, le_trans hθ_le hct_le1⟩
          ⟨mul_nonneg hc0 htx0, hct_le1⟩ hθ_le)
        (by positivity)
    · -- Lower bound via the three axis-aligned witnesses!
      obtain ⟨⟨t1, a1, b1, g1, hn1, hz10, hz11, hz12⟩,
              ⟨t2, a2, b2, g2, hn2, hz20, hz21, hz22⟩,
              ⟨t3, a3, b3, g3, hn3, hz30, hz31, hz32⟩⟩ := su2_axis_witnesses
      have hle_axis : ∀ k : ℝ, k ∈ ({|c₁|, |c₂|, |c₃|} : Set ℝ) →
          (2 / (d + 2 : ℝ) ^ 2) * paperH (k * |Real.tanh x|) ≤ specialWeakClassicalCorr d x ρ := by
        rintro k (rfl | rfl | rfl)
        · have hcc := (corrMat3x3_weak_classicalCorr d T ρ hρ x t1 a1 b1 g1 hn1).2
          have hle := le_ciSup (specialWeakClassicalCorr_bddAbove d x ρ) ⟨(t1, a1, b1, g1), hn1⟩
          change I_bit (qcState ρ.SWAP (rotWeakPOVM d x (su2Embed d t1 a1 b1 g1 hn1))) ≤
            specialWeakClassicalCorr d x ρ at hle
          rw [hcc] at hle
          convert hle using 2
          dsimp only
          have hsum : (∑ j : Fin 3, (match j with | 0 => 2 * (a1 * g1 - t1 * b1) | 1 => 2 * (b1 * g1 + t1 * a1) | 2 => t1 ^ 2 + g1 ^ 2 - a1 ^ 2 - b1 ^ 2) * T j 0) ^ 2 +
              (∑ j : Fin 3, (match j with | 0 => 2 * (a1 * g1 - t1 * b1) | 1 => 2 * (b1 * g1 + t1 * a1) | 2 => t1 ^ 2 + g1 ^ 2 - a1 ^ 2 - b1 ^ 2) * T j 1) ^ 2 +
              (∑ j : Fin 3, (match j with | 0 => 2 * (a1 * g1 - t1 * b1) | 1 => 2 * (b1 * g1 + t1 * a1) | 2 => t1 ^ 2 + g1 ^ 2 - a1 ^ 2 - b1 ^ 2) * T j 2) ^ 2 =
              c₁ ^ 2 := by
            simp [T, hz10, hz11, hz12]
          rw [← Real.sqrt_sq_eq_abs c₁, mul_comm]
          congr 3
          exact hsum.symm
        · have hcc := (corrMat3x3_weak_classicalCorr d T ρ hρ x t2 a2 b2 g2 hn2).2
          have hle := le_ciSup (specialWeakClassicalCorr_bddAbove d x ρ) ⟨(t2, a2, b2, g2), hn2⟩
          change I_bit (qcState ρ.SWAP (rotWeakPOVM d x (su2Embed d t2 a2 b2 g2 hn2))) ≤
            specialWeakClassicalCorr d x ρ at hle
          rw [hcc] at hle
          convert hle using 2
          dsimp only
          have hsum : (∑ j : Fin 3, (match j with | 0 => 2 * (a2 * g2 - t2 * b2) | 1 => 2 * (b2 * g2 + t2 * a2) | 2 => t2 ^ 2 + g2 ^ 2 - a2 ^ 2 - b2 ^ 2) * T j 0) ^ 2 +
              (∑ j : Fin 3, (match j with | 0 => 2 * (a2 * g2 - t2 * b2) | 1 => 2 * (b2 * g2 + t2 * a2) | 2 => t2 ^ 2 + g2 ^ 2 - a2 ^ 2 - b2 ^ 2) * T j 1) ^ 2 +
              (∑ j : Fin 3, (match j with | 0 => 2 * (a2 * g2 - t2 * b2) | 1 => 2 * (b2 * g2 + t2 * a2) | 2 => t2 ^ 2 + g2 ^ 2 - a2 ^ 2 - b2 ^ 2) * T j 2) ^ 2 =
              c₂ ^ 2 := by
            simp [T, hz20, hz21, hz22]
          rw [← Real.sqrt_sq_eq_abs c₂, mul_comm]
          congr 3
          exact hsum.symm
        · have hcc := (corrMat3x3_weak_classicalCorr d T ρ hρ x t3 a3 b3 g3 hn3).2
          have hle := le_ciSup (specialWeakClassicalCorr_bddAbove d x ρ) ⟨(t3, a3, b3, g3), hn3⟩
          change I_bit (qcState ρ.SWAP (rotWeakPOVM d x (su2Embed d t3 a3 b3 g3 hn3))) ≤
            specialWeakClassicalCorr d x ρ at hle
          rw [hcc] at hle
          convert hle using 2
          dsimp only
          have hsum : (∑ j : Fin 3, (match j with | 0 => 2 * (a3 * g3 - t3 * b3) | 1 => 2 * (b3 * g3 + t3 * a3) | 2 => t3 ^ 2 + g3 ^ 2 - a3 ^ 2 - b3 ^ 2) * T j 0) ^ 2 +
              (∑ j : Fin 3, (match j with | 0 => 2 * (a3 * g3 - t3 * b3) | 1 => 2 * (b3 * g3 + t3 * a3) | 2 => t3 ^ 2 + g3 ^ 2 - a3 ^ 2 - b3 ^ 2) * T j 1) ^ 2 +
              (∑ j : Fin 3, (match j with | 0 => 2 * (a3 * g3 - t3 * b3) | 1 => 2 * (b3 * g3 + t3 * a3) | 2 => t3 ^ 2 + g3 ^ 2 - a3 ^ 2 - b3 ^ 2) * T j 2) ^ 2 =
              c₃ ^ 2 := by
            simp [T, hz30, hz31, hz32]
          rw [← Real.sqrt_sq_eq_abs c₃, mul_comm]
          congr 3
          exact hsum.symm
      rcases max_choice |c₁| (max |c₂| |c₃|) with h | h
      · rw [show c = |c₁| from h]; exact hle_axis |c₁| (by simp)
      · rcases max_choice |c₂| |c₃| with h2 | h2
        · rw [show c = |c₂| from h.trans h2]; exact hle_axis |c₂| (by simp)
        · rw [show c = |c₃| from h.trans h2]; exact hle_axis |c₃| (by simp)
  obtain ⟨hmono_th, hlim_top, hlim_bot⟩ := abs_tanh_mono_and_limits
  refine ⟨hspec, ?_, ?_, ?_, ?_⟩
  · intro x
    have hb := (superQuantumDiscord_general_bounds d x ρ).2.1
    unfold specialSuperDiscord at hb
    rw [hspec x] at hb
    exact hb
  · intro x₁ x₂ hle
    unfold specialSuperDiscord
    rw [hspec x₁, hspec x₂]
    have htx : |Real.tanh x₁| ≤ |Real.tanh x₂| := hmono_th x₁ x₂ hle
    have htx2 : |Real.tanh x₂| ≤ 1 := abs_le.mpr
      ⟨(Real.neg_one_lt_tanh x₂).le, (Real.tanh_lt_one x₂).le⟩
    have harg_le : c * |Real.tanh x₁| ≤ c * |Real.tanh x₂| := mul_le_mul_of_nonneg_left htx hc0
    have hH := paperH_strictMonoOn.monotoneOn
      ⟨mul_nonneg hc0 (abs_nonneg _), by nlinarith⟩
      ⟨mul_nonneg hc0 (abs_nonneg _), by nlinarith⟩ harg_le
    have hmul : (2 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x₁|) ≤
        (2 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x₂|) :=
      mul_le_mul_of_nonneg_left hH (by positivity)
    linarith
  · have hfun : (fun x : ℝ => specialWeakClassicalCorr d x ρ) =
        fun x => (2 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x|) := funext hspec
    rw [hfun]
    have h1 := (paperH_continuous.tendsto (c * 1)).comp (tendsto_const_nhds (x := c).mul hlim_top)
    simpa [mul_one] using (tendsto_const_nhds (x := (2 / (d + 2 : ℝ) ^ 2)).mul h1)
  · have hfun : (fun x : ℝ => specialWeakClassicalCorr d x ρ) =
        fun x => (2 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x|) := funext hspec
    rw [hfun]
    have h1 := (paperH_continuous.tendsto (c * 1)).comp (tendsto_const_nhds (x := c).mul hlim_bot)
    simpa [mul_one] using (tendsto_const_nhds (x := (2 / (d + 2 : ℝ) ^ 2)).mul h1)

/-- Repaired Theorem 2.2 (`c003` / `s005`, correcting `e003`'s `2 / D` prefactor to `2 / D²`):
for any valid bipartite state `ρ` with `ρ.m = corrMat3x3 d T`, letting
`t̄ = max_j √(T_{j0}² + T_{j1}² + T_{j2}²)`:
1. `(2 / (d + 2)²) * paperH (t̄ * |Real.tanh x|) ≤ specialWeakClassicalCorr d x ρ`,
2. `superQuantumDiscord d x ρ ≤ specialSuperDiscord d x ρ ≤ I_bit ρ - (2 / (d + 2)²) * paperH (t̄ * |Real.tanh x|)`,
3. Strong-measurement comparison and limit as `x → ±∞`: the lower bound
   `(2 / (d + 2)²) * paperH (t̄ * |Real.tanh x|)` is monotone in `|x|` and tends to
   `(2 / (d + 2)²) * paperH t̄`. -/
theorem theorem22_repaired_bounds (d : ℕ) (T : Fin 3 → Fin 3 → ℝ)
    (ρ : MState (Fin (d + 2) × Fin (d + 2))) (hρ : ρ.m = corrMat3x3 d T) :
    let r : Fin 3 → ℝ := fun j => Real.sqrt (T j 0 ^ 2 + T j 1 ^ 2 + T j 2 ^ 2)
    let tbar : ℝ := max (r 0) (max (r 1) (r 2))
    (∀ x : ℝ, (2 / (d + 2 : ℝ) ^ 2) * paperH (tbar * |Real.tanh x|) ≤ specialWeakClassicalCorr d x ρ) ∧
    (∀ x : ℝ, superQuantumDiscord d x ρ ≤ specialSuperDiscord d x ρ ∧
      specialSuperDiscord d x ρ ≤ I_bit ρ - (2 / (d + 2 : ℝ) ^ 2) * paperH (tbar * |Real.tanh x|)) ∧
    Filter.Tendsto (fun x : ℝ => (2 / (d + 2 : ℝ) ^ 2) * paperH (tbar * |Real.tanh x|))
      Filter.atTop (nhds ((2 / (d + 2 : ℝ) ^ 2) * paperH tbar)) ∧
    Filter.Tendsto (fun x : ℝ => (2 / (d + 2 : ℝ) ^ 2) * paperH (tbar * |Real.tanh x|))
      Filter.atBot (nhds ((2 / (d + 2 : ℝ) ^ 2) * paperH tbar)) := by
  dsimp only
  let r : Fin 3 → ℝ := fun j => Real.sqrt (T j 0 ^ 2 + T j 1 ^ 2 + T j 2 ^ 2)
  let tbar : ℝ := max (r 0) (max (r 1) (r 2))
  obtain ⟨⟨t1, a1, b1, g1, hn1, hz10, hz11, hz12⟩,
          ⟨t2, a2, b2, g2, hn2, hz20, hz21, hz22⟩,
          ⟨t3, a3, b3, g3, hn3, hz30, hz31, hz32⟩⟩ := su2_axis_witnesses
  have hlb : ∀ x : ℝ, (2 / (d + 2 : ℝ) ^ 2) * paperH (tbar * |Real.tanh x|) ≤
      specialWeakClassicalCorr d x ρ := by
    intro x
    have hrow : ∀ j : Fin 3,
        (2 / (d + 2 : ℝ) ^ 2) * paperH (r j * |Real.tanh x|) ≤ specialWeakClassicalCorr d x ρ := by
      intro j
      fin_cases j
      · have hcc := (corrMat3x3_weak_classicalCorr d T ρ hρ x t1 a1 b1 g1 hn1).2
        have hle := le_ciSup (specialWeakClassicalCorr_bddAbove d x ρ) ⟨(t1, a1, b1, g1), hn1⟩
        change I_bit (qcState ρ.SWAP (rotWeakPOVM d x (su2Embed d t1 a1 b1 g1 hn1))) ≤
          specialWeakClassicalCorr d x ρ at hle
        rw [hcc] at hle
        convert hle using 2
        simp [r, Fin.sum_univ_three, hz10, hz11, hz12, mul_comm]
      · have hcc := (corrMat3x3_weak_classicalCorr d T ρ hρ x t2 a2 b2 g2 hn2).2
        have hle := le_ciSup (specialWeakClassicalCorr_bddAbove d x ρ) ⟨(t2, a2, b2, g2), hn2⟩
        change I_bit (qcState ρ.SWAP (rotWeakPOVM d x (su2Embed d t2 a2 b2 g2 hn2))) ≤
          specialWeakClassicalCorr d x ρ at hle
        rw [hcc] at hle
        convert hle using 2
        simp [r, Fin.sum_univ_three, hz20, hz21, hz22, mul_comm]
      · have hcc := (corrMat3x3_weak_classicalCorr d T ρ hρ x t3 a3 b3 g3 hn3).2
        have hle := le_ciSup (specialWeakClassicalCorr_bddAbove d x ρ) ⟨(t3, a3, b3, g3), hn3⟩
        change I_bit (qcState ρ.SWAP (rotWeakPOVM d x (su2Embed d t3 a3 b3 g3 hn3))) ≤
          specialWeakClassicalCorr d x ρ at hle
        rw [hcc] at hle
        convert hle using 2
        simp [r, Fin.sum_univ_three, hz30, hz31, hz32, mul_comm]
    rcases max_choice (r 0) (max (r 1) (r 2)) with h | h
    · rw [show tbar = r 0 from h]; exact hrow 0
    · rcases max_choice (r 1) (r 2) with h2 | h2
      · rw [show tbar = r 1 from h.trans h2]; exact hrow 1
      · rw [show tbar = r 2 from h.trans h2]; exact hrow 2
  obtain ⟨_, hlim_top, hlim_bot⟩ := abs_tanh_mono_and_limits
  refine ⟨hlb, fun x => ⟨(superQuantumDiscord_general_bounds d x ρ).2.1, ?_⟩, ?_, ?_⟩
  · unfold specialSuperDiscord; linarith [hlb x]
  · have h1 := (paperH_continuous.tendsto (tbar * 1)).comp (tendsto_const_nhds (x := tbar).mul hlim_top)
    simpa [mul_one] using (tendsto_const_nhds (x := (2 / (d + 2 : ℝ) ^ 2)).mul h1)
  · have h1 := (paperH_continuous.tendsto (tbar * 1)).comp (tendsto_const_nhds (x := tbar).mul hlim_bot)
    simpa [mul_one] using (tendsto_const_nhds (x := (2 / (d + 2 : ℝ) ^ 2)).mul h1)

/-! ## Section 3: Three-term state construction, exact spectrum & Example 1, and errata `e003`–`e004` -/

/-- Involutive unitary matrix diagonalizing `diagCorrMat d c₁ c₂ c₃`: Hadamard on
`{(0,0), (1,1)}` and `{(0,1), (1,0)}`, identity on the `D² - 4` remaining basis states. -/
def bellBasisEmbedMat (d : ℕ) :
    Matrix (Fin (d + 2) × Fin (d + 2)) (Fin (d + 2) × Fin (d + 2)) ℂ :=
  let r : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
  fun p q =>
    if p = (0, 0) then if q = (0, 0) then r else if q = (1, 1) then r else 0
    else if p = (1, 1) then if q = (0, 0) then r else if q = (1, 1) then -r else 0
    else if p = (0, 1) then if q = (0, 1) then r else if q = (1, 0) then r else 0
    else if p = (1, 0) then if q = (0, 1) then r else if q = (1, 0) then -r else 0
    else if p = q then 1 else 0

private lemma bellBasisEmbedMat_hermitian (d : ℕ) :
    (bellBasisEmbedMat d)ᴴ = bellBasisEmbedMat d := by
  have h01 : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
    intro h; have := congrArg Fin.val h; simp at this
  have hne00_11 : ((0, 0) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 1) := fun h => h01 (congrArg Prod.fst h)
  have hne00_01 : ((0, 0) : Fin (d + 2) × Fin (d + 2)) ≠ (0, 1) := fun h => h01 (congrArg Prod.snd h)
  have hne00_10 : ((0, 0) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 0) := fun h => h01 (congrArg Prod.fst h)
  have hne11_01 : ((1, 1) : Fin (d + 2) × Fin (d + 2)) ≠ (0, 1) := fun h => h01.symm (congrArg Prod.fst h)
  have hne11_10 : ((1, 1) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 0) := fun h => h01.symm (congrArg Prod.snd h)
  have hne01_10 : ((0, 1) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 0) := fun h => h01 (congrArg Prod.fst h)
  ext p q
  rw [Matrix.conjTranspose_apply]
  unfold bellBasisEmbedMat
  by_cases hp00 : p = (0, 0)
  · subst hp00
    by_cases hq00 : q = (0, 0)
    · subst hq00; simp
    · by_cases hq11 : q = (1, 1)
      · subst hq11; simp [hne00_11.symm]
      · by_cases hq01 : q = (0, 1)
        · subst hq01; simp [hne00_01.symm, hne11_01.symm]
        · by_cases hq10 : q = (1, 0)
          · subst hq10; simp [hne00_10.symm, hne11_10.symm, hne01_10.symm]
          · simp [hq00, hq11, hq01, hq10]
  · by_cases hp11 : p = (1, 1)
    · subst hp11
      by_cases hq00 : q = (0, 0)
      · subst hq00; simp [hne00_11.symm]
      · by_cases hq11 : q = (1, 1)
        · subst hq11; simp [hne00_11.symm]
        · by_cases hq01 : q = (0, 1)
          · subst hq01; simp [hne00_01.symm, hne11_01.symm, hne00_11.symm]
          · by_cases hq10 : q = (1, 0)
            · subst hq10; simp [hne00_10.symm, hne11_10.symm, hne01_10.symm]
            · simp [hq00, hq11, hq01, hq10, hne00_11.symm]
    · by_cases hp01 : p = (0, 1)
      · subst hp01
        by_cases hq00 : q = (0, 0)
        · subst hq00; simp [hne00_01.symm, hne11_01.symm]
        · by_cases hq11 : q = (1, 1)
          · subst hq11; simp [hne00_11.symm, hne00_01.symm, hne11_01.symm]
          · by_cases hq01 : q = (0, 1)
            · subst hq01; simp [hne00_01.symm, hne11_01.symm]
            · by_cases hq10 : q = (1, 0)
              · subst hq10; simp [hne00_10.symm, hne11_10.symm, hne01_10.symm, hne00_01.symm, hne11_01.symm]
              · simp [hq00, hq11, hq01, hq10, hne00_01.symm, hne11_01.symm]
      · by_cases hp10 : p = (1, 0)
        · subst hp10
          by_cases hq00 : q = (0, 0)
          · subst hq00; simp [hne00_10.symm, hne11_10.symm, hne01_10.symm]
          · by_cases hq11 : q = (1, 1)
            · subst hq11; simp [hne00_11.symm, hne00_10.symm, hne11_10.symm, hne01_10.symm]
            · by_cases hq01 : q = (0, 1)
              · subst hq01; simp [hne00_01.symm, hne11_01.symm, hne01_10.symm, hne00_10.symm, hne11_10.symm]
              · by_cases hq10 : q = (1, 0)
                · subst hq10; simp [hne00_10.symm, hne11_10.symm, hne01_10.symm]
                · simp [hq00, hq11, hq01, hq10, hne00_10.symm, hne11_10.symm, hne01_10.symm]
        · by_cases hq00 : q = (0, 0)
          · subst hq00; simp [hp00, hp11, hp01, hp10]
          · by_cases hq11 : q = (1, 1)
            · subst hq11; simp [hp00, hp11, hp01, hp10]
            · by_cases hq01 : q = (0, 1)
              · subst hq01; simp [hp00, hp11, hp01, hp10]
              · by_cases hq10 : q = (1, 0)
                · subst hq10; simp [hp00, hp11, hp01, hp10]
                · by_cases hpq : p = q
                  · subst hpq; simp [hp00, hp11, hp01, hp10]
                  · simp [hp00, hp11, hp01, hp10, hq00, hq11, hq01, hq10, hpq, Ne.symm hpq]

/-- Helper computing `(bellBasisEmbedMat d * diagonal f * bellBasisEmbedMat d) p q` in closed form! -/
private lemma bellBasisEmbedMat_conj_diag (d : ℕ)
    (f : Fin (d + 2) × Fin (d + 2) → ℂ) (p q : Fin (d + 2) × Fin (d + 2)) :
    (bellBasisEmbedMat d * Matrix.diagonal f * bellBasisEmbedMat d) p q =
      if p = (0, 0) then
        if q = (0, 0) then (f (0, 0) + f (1, 1)) / 2
        else if q = (1, 1) then (f (0, 0) - f (1, 1)) / 2 else 0
      else if p = (1, 1) then
        if q = (0, 0) then (f (0, 0) - f (1, 1)) / 2
        else if q = (1, 1) then (f (0, 0) + f (1, 1)) / 2 else 0
      else if p = (0, 1) then
        if q = (0, 1) then (f (0, 1) + f (1, 0)) / 2
        else if q = (1, 0) then (f (0, 1) - f (1, 0)) / 2 else 0
      else if p = (1, 0) then
        if q = (0, 1) then (f (0, 1) - f (1, 0)) / 2
        else if q = (1, 0) then (f (0, 1) + f (1, 0)) / 2 else 0
      else if p = q then f p else 0 := by
  have h01 : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
    intro h; have := congrArg Fin.val h; simp at this
  have hne00_11 : ((0, 0) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 1) := fun h => h01 (congrArg Prod.fst h)
  have hne00_01 : ((0, 0) : Fin (d + 2) × Fin (d + 2)) ≠ (0, 1) := fun h => h01 (congrArg Prod.snd h)
  have hne00_10 : ((0, 0) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 0) := fun h => h01 (congrArg Prod.fst h)
  have hne11_01 : ((1, 1) : Fin (d + 2) × Fin (d + 2)) ≠ (0, 1) := fun h => h01.symm (congrArg Prod.fst h)
  have hne11_10 : ((1, 1) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 0) := fun h => h01.symm (congrArg Prod.snd h)
  have hne01_10 : ((0, 1) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 0) := fun h => h01 (congrArg Prod.fst h)
  have hmul : (bellBasisEmbedMat d * Matrix.diagonal f * bellBasisEmbedMat d) p q =
      ∑ k : Fin (d + 2) × Fin (d + 2),
        bellBasisEmbedMat d p k * f k * bellBasisEmbedMat d k q := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal]
  rw [hmul]
  have hr2 : ((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ)) = (2 : ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul, ← mul_inv, Real.mul_self_sqrt (by norm_num)]
    simp
  by_cases hp00 : p = (0, 0)
  · subst hp00
    rw [← Finset.sum_subset (s₁ := ({(0, 0), (1, 1)} : Finset _)) (Finset.subset_univ _)]
    · rw [Finset.sum_pair hne00_11]
      by_cases hq00 : q = (0, 0)
      · subst hq00
        simp only [bellBasisEmbedMat, ↓reduceIte, hne00_11.symm]
        linear_combination (f (0, 0) + f (1, 1)) * hr2
      · by_cases hq11 : q = (1, 1)
        · subst hq11
          simp only [bellBasisEmbedMat, ↓reduceIte, hne00_11.symm]
          linear_combination (f (0, 0) - f (1, 1)) * hr2
        · simp [bellBasisEmbedMat, hq00, hq11, hne00_11.symm]
    · intro k _ hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [bellBasisEmbedMat, hk.1, hk.2]
  · by_cases hp11 : p = (1, 1)
    · subst hp11
      rw [← Finset.sum_subset (s₁ := ({(0, 0), (1, 1)} : Finset _)) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne00_11]
        by_cases hq00 : q = (0, 0)
        · subst hq00
          simp only [bellBasisEmbedMat, ↓reduceIte, hne00_11.symm]
          linear_combination (f (0, 0) - f (1, 1)) * hr2
        · by_cases hq11 : q = (1, 1)
          · subst hq11
            simp only [bellBasisEmbedMat, ↓reduceIte, hne00_11.symm]
            linear_combination (f (0, 0) + f (1, 1)) * hr2
          · simp [bellBasisEmbedMat, hq00, hq11, hne00_11.symm]
      · intro k _ hk
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
        simp [bellBasisEmbedMat, hk.1, hk.2, hne00_11.symm]
    · by_cases hp01 : p = (0, 1)
      · subst hp01
        rw [← Finset.sum_subset (s₁ := ({(0, 1), (1, 0)} : Finset _)) (Finset.subset_univ _)]
        · rw [Finset.sum_pair hne01_10]
          by_cases hq01 : q = (0, 1)
          · subst hq01
            simp only [bellBasisEmbedMat, ↓reduceIte, hne00_01.symm, hne11_01.symm, hne00_10.symm,
              hne11_10.symm, hne01_10.symm]
            linear_combination (f (0, 1) + f (1, 0)) * hr2
          · by_cases hq10 : q = (1, 0)
            · subst hq10
              simp only [bellBasisEmbedMat, ↓reduceIte, hne00_01.symm, hne11_01.symm, hne00_10.symm,
                hne11_10.symm, hne01_10.symm]
              linear_combination (f (0, 1) - f (1, 0)) * hr2
            · simp [bellBasisEmbedMat, hq01, hq10, hne00_01.symm, hne11_01.symm, hne00_10.symm,
                hne11_10.symm, hne01_10.symm]
        · intro k _ hk
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
          simp [bellBasisEmbedMat, hk.1, hk.2, hne00_01.symm, hne11_01.symm]
      · by_cases hp10 : p = (1, 0)
        · subst hp10
          rw [← Finset.sum_subset (s₁ := ({(0, 1), (1, 0)} : Finset _)) (Finset.subset_univ _)]
          · rw [Finset.sum_pair hne01_10]
            by_cases hq01 : q = (0, 1)
            · subst hq01
              simp only [bellBasisEmbedMat, ↓reduceIte, hne00_01.symm, hne11_01.symm, hne00_10.symm,
                hne11_10.symm, hne01_10.symm]
              linear_combination (f (0, 1) - f (1, 0)) * hr2
            · by_cases hq10 : q = (1, 0)
              · subst hq10
                simp only [bellBasisEmbedMat, ↓reduceIte, hne00_01.symm, hne11_01.symm, hne00_10.symm,
                  hne11_10.symm, hne01_10.symm]
                linear_combination (f (0, 1) + f (1, 0)) * hr2
              · simp [bellBasisEmbedMat, hq01, hq10, hne00_01.symm, hne11_01.symm, hne00_10.symm,
                  hne11_10.symm, hne01_10.symm]
          · intro k _ hk
            simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
            simp [bellBasisEmbedMat, hk.1, hk.2, hne00_10.symm, hne11_10.symm, hne01_10.symm]
        · rw [Finset.sum_eq_single p]
          · by_cases hpq : p = q
            · subst hpq; simp [bellBasisEmbedMat, hp00, hp11, hp01, hp10]
            · simp [bellBasisEmbedMat, hp00, hp11, hp01, hp10, hpq]
          · intro k _ hkp; simp [bellBasisEmbedMat, hp00, hp11, hp01, hp10, Ne.symm hkp]
          · simp

/-- Unitary wrapper for `bellBasisEmbedMat d`. -/
def bellBasisEmbed (d : ℕ) : Matrix.unitaryGroup (Fin (d + 2) × Fin (d + 2)) ℂ :=
  ⟨bellBasisEmbedMat d, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose, bellBasisEmbedMat_hermitian]
    have h1 : bellBasisEmbedMat d * bellBasisEmbedMat d =
        bellBasisEmbedMat d * Matrix.diagonal (fun _ => (1 : ℂ)) * bellBasisEmbedMat d := by
      rw [Matrix.diagonal_one, Matrix.mul_one]
    rw [h1]
    ext p q
    rw [bellBasisEmbedMat_conj_diag]
    by_cases hpq : p = q
    · subst hpq
      by_cases h00 : p = (0, 0)
      · subst h00; simp
      · by_cases h11 : p = (1, 1)
        · subst h11; simp [h00]
        · by_cases h01 : p = (0, 1)
          · subst h01; simp [h00, h11]
          · by_cases h10 : p = (1, 0)
            · subst h10; simp [h00, h11, h01]
            · simp [h00, h11, h01, h10]
    · simp only [Matrix.one_apply_ne hpq]
      by_cases h00 : p = (0, 0)
      · subst h00; by_cases q11 : q = (1, 1) <;> simp [Ne.symm hpq, q11]
      · by_cases h11 : p = (1, 1)
        · subst h11; by_cases q00 : q = (0, 0) <;> simp [h00, Ne.symm hpq, q00]
        · by_cases h01 : p = (0, 1)
          · subst h01; by_cases q10 : q = (1, 0) <;> simp [h00, h11, Ne.symm hpq, q10]
          · by_cases h10 : p = (1, 0)
            · subst h10; by_cases q01 : q = (0, 1) <;> simp [h00, h11, h01, Ne.symm hpq, q01]
            · simp [h00, h11, h01, h10, hpq]⟩

/-- Eigenvalue distribution of the three-term state `diagCorrMat d c₁ c₂ c₃` (Eq. (2.17) repaired:
4 Bell eigenvalues `τ_k / D²` and `D² - 4` eigenvalues `1 / D²`). -/
def threeTermProb (d : ℕ) (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ 1 + c₁ - c₂ + c₃) (h1 : 0 ≤ 1 - c₁ + c₂ + c₃)
    (h2 : 0 ≤ 1 + c₁ + c₂ - c₃) (h3 : 0 ≤ 1 - c₁ - c₂ - c₃) :
    ProbDistribution (Fin (d + 2) × Fin (d + 2)) :=
  let D : ℝ := d + 2
  have hD2 : 0 < D ^ 2 := by positivity
  ProbDistribution.mk'
    (fun p =>
      if p = (0, 0) then (1 + c₁ - c₂ + c₃) / D ^ 2
      else if p = (1, 1) then (1 - c₁ + c₂ + c₃) / D ^ 2
      else if p = (0, 1) then (1 + c₁ + c₂ - c₃) / D ^ 2
      else if p = (1, 0) then (1 - c₁ - c₂ - c₃) / D ^ 2
      else 1 / D ^ 2)
    (fun p => by
      split_ifs
      · exact div_nonneg h0 hD2.le
      · exact div_nonneg h1 hD2.le
      · exact div_nonneg h2 hD2.le
      · exact div_nonneg h3 hD2.le
      · exact div_nonneg zero_le_one hD2.le)
    (by
      have h01 : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
        intro h; have := congrArg Fin.val h; simp at this
      let S4 : Finset (Fin (d + 2) × Fin (d + 2)) := {(0, 0), (1, 1), (0, 1), (1, 0)}
      have hcard4 : S4.card = 4 := by
        dsimp only [S4]
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [Prod.ext_iff, h01]
        · simp [Prod.ext_iff, h01.symm]
        · simp [Prod.ext_iff, h01]
      rw [← Finset.sum_sdiff (Finset.subset_univ S4), add_comm]
      have hsum4 : ∑ p ∈ S4,
          (if p = (0, 0) then (1 + c₁ - c₂ + c₃) / D ^ 2
          else if p = (1, 1) then (1 - c₁ + c₂ + c₃) / D ^ 2
          else if p = (0, 1) then (1 + c₁ + c₂ - c₃) / D ^ 2
          else if p = (1, 0) then (1 - c₁ - c₂ - c₃) / D ^ 2
          else 1 / D ^ 2) = 4 / D ^ 2 := by
        dsimp only [S4]
        rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
        · simp [Prod.ext_iff, h01, h01.symm]; ring
        · simp [Prod.ext_iff, h01]
        · simp [Prod.ext_iff, h01.symm]
        · simp [Prod.ext_iff, h01]
      have hrest : ∑ p ∈ (Finset.univ : Finset _) \ S4,
          (if p = (0, 0) then (1 + c₁ - c₂ + c₃) / D ^ 2
          else if p = (1, 1) then (1 - c₁ + c₂ + c₃) / D ^ 2
          else if p = (0, 1) then (1 + c₁ + c₂ - c₃) / D ^ 2
          else if p = (1, 0) then (1 - c₁ - c₂ - c₃) / D ^ 2
          else 1 / D ^ 2) = (((d + 2) * (d + 2) - 4 : ℕ) : ℝ) * (1 / D ^ 2) := by
        have hcongr : ∀ p ∈ (Finset.univ : Finset _) \ S4,
            (if p = (0, 0) then (1 + c₁ - c₂ + c₃) / D ^ 2
            else if p = (1, 1) then (1 - c₁ + c₂ + c₃) / D ^ 2
            else if p = (0, 1) then (1 + c₁ + c₂ - c₃) / D ^ 2
            else if p = (1, 0) then (1 - c₁ - c₂ - c₃) / D ^ 2
            else 1 / D ^ 2) = 1 / D ^ 2 := by
          intro p hp
          simp only [Finset.mem_sdiff, S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
          simp [hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2]
        rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
          Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hcard4, nsmul_eq_mul]
      rw [hsum4, hrest]
      have hge4 : 4 ≤ (d + 2) * (d + 2) := by nlinarith
      rw [Nat.cast_sub hge4]
      dsimp only [D]
      push_cast
      field_simp [hD2.ne']
      ring)

/-- Valid bipartite `MState` for the three-term correlation family `diagCorrMat d c₁ c₂ c₃` (Eq. (2.16)). -/
def threeTermState (d : ℕ) (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ 1 + c₁ - c₂ + c₃) (h1 : 0 ≤ 1 - c₁ + c₂ + c₃)
    (h2 : 0 ≤ 1 + c₁ + c₂ - c₃) (h3 : 0 ≤ 1 - c₁ - c₂ - c₃) :
    MState (Fin (d + 2) × Fin (d + 2)) :=
  (MState.ofClassical (threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3)).uConj (bellBasisEmbed d)

/-- Exact matrix identity `(threeTermState d c₁ c₂ c₃ ...).m = diagCorrMat d c₁ c₂ c₃`. -/
theorem threeTermState_m (d : ℕ) (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ 1 + c₁ - c₂ + c₃) (h1 : 0 ≤ 1 - c₁ + c₂ + c₃)
    (h2 : 0 ≤ 1 + c₁ + c₂ - c₃) (h3 : 0 ≤ 1 - c₁ - c₂ - c₃) :
    (threeTermState d c₁ c₂ c₃ h0 h1 h2 h3).m = diagCorrMat d c₁ c₂ c₃ := by
  let D : ℝ := d + 2
  have h01 : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
    intro h; have := congrArg Fin.val h; simp at this
  obtain ⟨⟨s1_00, s1_11, s1_01, s1_10⟩, ⟨s2_00, s2_11, s2_01, s2_10⟩,
    ⟨s3_00, s3_11, s3_01, s3_10⟩, s_other⟩ := embSigma_apply_01 d
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  change (bellBasisEmbedMat d *
    Matrix.diagonal (fun r => ((threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3 r : ℝ) : ℂ)) *
    (bellBasisEmbedMat d)ᴴ) (a₁, b₁) (a₂, b₂) = diagCorrMat d c₁ c₂ c₃ (a₁, b₁) (a₂, b₂)
  rw [bellBasisEmbedMat_hermitian, bellBasisEmbedMat_conj_diag, diagCorrMat_entry]
  have hp00 : ((threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3 (0, 0) : ℝ) : ℂ) =
      ((1 + c₁ - c₂ + c₃ : ℝ) : ℂ) / (D ^ 2 : ℂ) := by
    simp [threeTermProb, ProbDistribution.mk', D]
  have hp11 : ((threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3 (1, 1) : ℝ) : ℂ) =
      ((1 - c₁ + c₂ + c₃ : ℝ) : ℂ) / (D ^ 2 : ℂ) := by
    simp [threeTermProb, ProbDistribution.mk', Prod.ext_iff, h01.symm, D]
  have hp01 : ((threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3 (0, 1) : ℝ) : ℂ) =
      ((1 + c₁ + c₂ - c₃ : ℝ) : ℂ) / (D ^ 2 : ℂ) := by
    simp [threeTermProb, ProbDistribution.mk', Prod.ext_iff, h01, h01.symm, D]
  have hp10 : ((threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3 (1, 0) : ℝ) : ℂ) =
      ((1 - c₁ - c₂ - c₃ : ℝ) : ℂ) / (D ^ 2 : ℂ) := by
    simp [threeTermProb, ProbDistribution.mk', Prod.ext_iff, h01, h01.symm, D]
  by_cases ha1_0 : a₁ = 0
  · subst ha1_0
    by_cases hb1_0 : b₁ = 0
    · subst hb1_0
      by_cases h2_00 : a₂ = 0 ∧ b₂ = 0
      · rcases h2_00 with ⟨rfl, rfl⟩
        simp only [↓reduceIte, hp00, hp11, s1_00, s2_00, s3_00, Matrix.one_apply_eq,
          Complex.ofReal_inv, Complex.ofReal_pow]
        push_cast [D]; ring
      · by_cases h2_11 : a₂ = 1 ∧ b₂ = 1
        · rcases h2_11 with ⟨rfl, rfl⟩
          simp only [Prod.ext_iff, h01.symm, and_self, ↓reduceIte, hp00, hp11,
            s1_01, s2_01, s3_01, Matrix.one_apply_ne h01,
            Complex.ofReal_inv, Complex.ofReal_pow]
          push_cast [D]; ring_nf; simp only [Complex.I_sq]; ring
        · have hne00 : ((a₂, b₂) : Fin (d + 2) × Fin (d + 2)) ≠ (0, 0) := by
            intro h; exact h2_00 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          have hne11 : ((a₂, b₂) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 1) := by
            intro h; exact h2_11 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
          simp only [↓reduceIte, hne00, hne11]
          by_cases ha2_0 : a₂ = 0
          · subst ha2_0
            have hb2_0 : b₂ ≠ 0 := fun h => h2_00 ⟨rfl, h⟩
            by_cases hb2_1 : b₂ = 1
            · subst hb2_1; simp [s1_00, s2_00, s3_01, Matrix.one_apply_ne h01]
            · obtain ⟨h1, h2, h3⟩ := s_other 0 b₂ (Or.inr ⟨hb2_0, hb2_1⟩)
              simp [h1, h2, h3, Matrix.one_apply_ne (Ne.symm hb2_0)]
          · by_cases ha2_1 : a₂ = 1
            · subst ha2_1
              have hb2_1 : b₂ ≠ 1 := fun h => h2_11 ⟨rfl, h⟩
              by_cases hb2_0 : b₂ = 0
              · subst hb2_0; simp [s1_00, s2_00, s3_01, Matrix.one_apply_ne h01]
              · obtain ⟨h1, h2, h3⟩ := s_other 0 b₂ (Or.inr ⟨hb2_0, hb2_1⟩)
                simp [h1, h2, h3, Matrix.one_apply_ne h01]
            · obtain ⟨h1, h2, h3⟩ := s_other 0 a₂ (Or.inr ⟨ha2_0, ha2_1⟩)
              simp [h1, h2, h3, Matrix.one_apply_ne (Ne.symm ha2_0)]
    · by_cases hb1_1 : b₁ = 1
      · subst hb1_1
        by_cases h2_01 : a₂ = 0 ∧ b₂ = 1
        · rcases h2_01 with ⟨rfl, rfl⟩
          simp only [Prod.ext_iff, h01, h01.symm, and_false, false_and, ↓reduceIte,
            hp01, hp10, s1_00, s1_11, s2_00, s2_11, s3_00, s3_11, Matrix.one_apply_eq,
            Complex.ofReal_inv, Complex.ofReal_pow]
          push_cast [D]; ring
        · by_cases h2_10 : a₂ = 1 ∧ b₂ = 0
          · rcases h2_10 with ⟨rfl, rfl⟩
            simp only [Prod.ext_iff, h01, h01.symm, and_self, and_false, false_and, ↓reduceIte,
              hp01, hp10, s1_01, s1_10, s2_01, s2_10, s3_01, s3_10,
              Matrix.one_apply_ne h01, Matrix.one_apply_ne h01.symm,
              Complex.ofReal_inv, Complex.ofReal_pow]
            push_cast [D]; ring_nf; simp only [Complex.I_sq]; ring
          · have hne01 : ((a₂, b₂) : Fin (d + 2) × Fin (d + 2)) ≠ (0, 1) := by
              intro h; exact h2_01 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
            have hne10 : ((a₂, b₂) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 0) := by
              intro h; exact h2_10 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
            simp only [Prod.ext_iff, h01, h01.symm, and_false, false_and, ↓reduceIte,
              hne01, hne10]
            by_cases ha2_0 : a₂ = 0
            · subst ha2_0
              have hb2_1 : b₂ ≠ 1 := fun h => h2_01 ⟨rfl, h⟩
              by_cases hb2_0 : b₂ = 0
              · subst hb2_0; simp [s1_00, s2_00, s3_10, Matrix.one_apply_ne h01.symm]
              · obtain ⟨h1, h2, h3⟩ := s_other 1 b₂ (Or.inr ⟨hb2_0, hb2_1⟩)
                simp [h1, h2, h3, Matrix.one_apply_ne (Ne.symm hb2_1)]
            · by_cases ha2_1 : a₂ = 1
              · subst ha2_1
                have hb2_0 : b₂ ≠ 0 := fun h => h2_10 ⟨rfl, h⟩
                by_cases hb2_1 : b₂ = 1
                · subst hb2_1; simp [s1_11, s2_11, s3_01, Matrix.one_apply_ne h01]
                · obtain ⟨h1, h2, h3⟩ := s_other 1 b₂ (Or.inr ⟨hb2_0, hb2_1⟩)
                  simp [h1, h2, h3, Matrix.one_apply_ne h01]
              · obtain ⟨h1, h2, h3⟩ := s_other 0 a₂ (Or.inr ⟨ha2_0, ha2_1⟩)
                simp [h1, h2, h3, Matrix.one_apply_ne (Ne.symm ha2_0)]
      · obtain ⟨hs1, hs2, hs3⟩ := s_other b₁ b₂ (Or.inl ⟨hb1_0, hb1_1⟩)
        by_cases heq : ((0, b₁) : Fin (d + 2) × Fin (d + 2)) = (a₂, b₂)
        · cases heq
          simp [threeTermProb, ProbDistribution.mk', Prod.ext_iff, hb1_0, hb1_1, hs1, hs2, hs3,
            div_eq_inv_mul]
        · have hbne : (0 : Fin (d + 2)) ≠ a₂ ∨ b₁ ≠ b₂ := by
            by_contra h; push Not at h; exact heq (Prod.ext h.1 h.2)
          simp only [Prod.ext_iff, hb1_0, hb1_1, and_false, ↓reduceIte, hs1, hs2, hs3,
            mul_zero, add_zero]
          rcases hbne with ha | hb
          · simp [ha, Matrix.one_apply_ne ha]
          · simp [hb, Matrix.one_apply_ne hb]
  · by_cases ha1_1 : a₁ = 1
    · subst ha1_1
      by_cases hb1_1 : b₁ = 1
      · subst hb1_1
        by_cases h2_11 : a₂ = 1 ∧ b₂ = 1
        · rcases h2_11 with ⟨rfl, rfl⟩
          simp only [Prod.ext_iff, h01.symm, and_self, ↓reduceIte,
            hp00, hp11, s1_11, s2_11, s3_11, Matrix.one_apply_eq,
            Complex.ofReal_inv, Complex.ofReal_pow]
          push_cast [D]; ring
        · by_cases h2_00 : a₂ = 0 ∧ b₂ = 0
          · rcases h2_00 with ⟨rfl, rfl⟩
            simp only [Prod.ext_iff, h01.symm, and_self, ↓reduceIte,
              hp00, hp11, s1_10, s2_10, s3_10, Matrix.one_apply_ne h01.symm,
              Complex.ofReal_inv, Complex.ofReal_pow]
            push_cast [D]; ring_nf; simp only [Complex.I_sq]; ring
          · have hne00 : ((a₂, b₂) : Fin (d + 2) × Fin (d + 2)) ≠ (0, 0) := by
              intro h; exact h2_00 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
            have hne11 : ((a₂, b₂) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 1) := by
              intro h; exact h2_11 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
            simp only [Prod.ext_iff, h01.symm, and_self, ↓reduceIte,
              hne00, hne11]
            by_cases ha2_1 : a₂ = 1
            · subst ha2_1
              have hb2_1 : b₂ ≠ 1 := fun h => h2_11 ⟨rfl, h⟩
              by_cases hb2_0 : b₂ = 0
              · subst hb2_0; simp [s1_11, s2_11, s3_10, Matrix.one_apply_ne h01.symm]
              · obtain ⟨h1, h2, h3⟩ := s_other 1 b₂ (Or.inr ⟨hb2_0, hb2_1⟩)
                simp [h1, h2, h3, Matrix.one_apply_ne (Ne.symm hb2_1)]
            · by_cases ha2_0 : a₂ = 0
              · subst ha2_0
                have hb2_0 : b₂ ≠ 0 := fun h => h2_00 ⟨rfl, h⟩
                by_cases hb2_1 : b₂ = 1
                · subst hb2_1; simp [s1_11, s2_11, s3_10, Matrix.one_apply_ne h01.symm]
                · obtain ⟨h1, h2, h3⟩ := s_other 1 b₂ (Or.inr ⟨hb2_0, hb2_1⟩)
                  simp [h1, h2, h3, Matrix.one_apply_ne h01.symm]
              · obtain ⟨h1, h2, h3⟩ := s_other 1 a₂ (Or.inr ⟨ha2_0, ha2_1⟩)
                simp [h1, h2, h3, Matrix.one_apply_ne (Ne.symm ha2_1)]
      · by_cases hb1_0 : b₁ = 0
        · subst hb1_0
          by_cases h2_10 : a₂ = 1 ∧ b₂ = 0
          · rcases h2_10 with ⟨rfl, rfl⟩
            simp only [Prod.ext_iff, h01, h01.symm, and_self, and_false, false_and, ↓reduceIte,
              hp01, hp10, s1_00, s1_11, s2_00, s2_11, s3_00, s3_11, Matrix.one_apply_eq,
              Complex.ofReal_inv, Complex.ofReal_pow]
            push_cast [D]; ring
          · by_cases h2_01 : a₂ = 0 ∧ b₂ = 1
            · rcases h2_01 with ⟨rfl, rfl⟩
              simp only [Prod.ext_iff, h01, h01.symm, and_self, and_false, false_and, ↓reduceIte,
                hp01, hp10, s1_01, s1_10, s2_01, s2_10, s3_01, s3_10,
                Matrix.one_apply_ne h01, Matrix.one_apply_ne h01.symm,
                Complex.ofReal_inv, Complex.ofReal_pow]
              push_cast [D]; ring_nf; simp only [Complex.I_sq]; ring
            · have hne01 : ((a₂, b₂) : Fin (d + 2) × Fin (d + 2)) ≠ (0, 1) := by
                intro h; exact h2_01 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
              have hne10 : ((a₂, b₂) : Fin (d + 2) × Fin (d + 2)) ≠ (1, 0) := by
                intro h; exact h2_10 ⟨congrArg Prod.fst h, congrArg Prod.snd h⟩
              simp only [Prod.ext_iff, h01, h01.symm, and_self, and_false, false_and, ↓reduceIte,
                hne01, hne10]
              by_cases ha2_1 : a₂ = 1
              · subst ha2_1
                have hb2_0 : b₂ ≠ 0 := fun h => h2_10 ⟨rfl, h⟩
                by_cases hb2_1 : b₂ = 1
                · subst hb2_1; simp [s1_11, s2_11, s3_01, Matrix.one_apply_ne h01]
                · obtain ⟨h1, h2, h3⟩ := s_other 0 b₂ (Or.inr ⟨hb2_0, hb2_1⟩)
                  simp [h1, h2, h3, Matrix.one_apply_ne (Ne.symm hb2_0)]
              · by_cases ha2_0 : a₂ = 0
                · subst ha2_0
                  have hb2_1 : b₂ ≠ 1 := fun h => h2_01 ⟨rfl, h⟩
                  by_cases hb2_0 : b₂ = 0
                  · subst hb2_0; simp [s1_00, s2_00, s3_10, Matrix.one_apply_ne h01.symm]
                  · obtain ⟨h1, h2, h3⟩ := s_other 0 b₂ (Or.inr ⟨hb2_0, hb2_1⟩)
                    simp [h1, h2, h3, Matrix.one_apply_ne h01.symm]
                · obtain ⟨h1, h2, h3⟩ := s_other 1 a₂ (Or.inr ⟨ha2_0, ha2_1⟩)
                  simp [h1, h2, h3, Matrix.one_apply_ne (Ne.symm ha2_1)]
        · obtain ⟨hs1, hs2, hs3⟩ := s_other b₁ b₂ (Or.inl ⟨hb1_0, hb1_1⟩)
          by_cases heq : ((1, b₁) : Fin (d + 2) × Fin (d + 2)) = (a₂, b₂)
          · cases heq
            simp [threeTermProb, ProbDistribution.mk', Prod.ext_iff, hb1_0, hb1_1, hs1, hs2, hs3,
              div_eq_inv_mul]
          · have hbne : (1 : Fin (d + 2)) ≠ a₂ ∨ b₁ ≠ b₂ := by
              by_contra h; push Not at h; exact heq (Prod.ext h.1 h.2)
            simp only [Prod.ext_iff, hb1_0, hb1_1, and_false, ↓reduceIte, hs1, hs2, hs3,
              mul_zero, add_zero]
            rcases hbne with ha | hb
            · simp [ha, Matrix.one_apply_ne ha]
            · simp [hb, Matrix.one_apply_ne hb]
    · obtain ⟨hs1, hs2, hs3⟩ := s_other a₁ a₂ (Or.inl ⟨ha1_0, ha1_1⟩)
      by_cases heq : ((a₁, b₁) : Fin (d + 2) × Fin (d + 2)) = (a₂, b₂)
      · cases heq
        simp [threeTermProb, ProbDistribution.mk', Prod.ext_iff, ha1_0, ha1_1, hs1, hs2, hs3,
          div_eq_inv_mul]
      · have hbne : a₁ ≠ a₂ ∨ b₁ ≠ b₂ := by
          by_contra h; push Not at h; exact heq (Prod.ext h.1 h.2)
        simp only [Prod.ext_iff, ha1_0, ha1_1, false_and, ↓reduceIte, hs1, hs2, hs3,
          zero_mul, mul_zero, add_zero]
        rcases hbne with ha | hb
        · simp [ha, Matrix.one_apply_ne ha]
        · simp [hb, Matrix.one_apply_ne hb]

/-- Exact von Neumann entropy and mutual information (Eq. (2.19)) of `threeTermState d c₁ c₂ c₃`:
`I_bit(ρ) = -(negMulLog τ₀ + negMulLog τ₁ + negMulLog τ₂ + negMulLog τ₃) / (D² log 2)`,
i.e., `(1 / D²) ∑_{k=0}^3 τ_k log₂ τ_k`. -/
theorem threeTermState_entropy_and_I_bit (d : ℕ) (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ 1 + c₁ - c₂ + c₃) (h1 : 0 ≤ 1 - c₁ + c₂ + c₃)
    (h2 : 0 ≤ 1 + c₁ + c₂ - c₃) (h3 : 0 ≤ 1 - c₁ - c₂ - c₃) :
    let ρ := threeTermState d c₁ c₂ c₃ h0 h1 h2 h3
    let D : ℝ := d + 2
    S_bit ρ = 2 * Real.logb 2 D +
        (Real.negMulLog (1 + c₁ - c₂ + c₃) + Real.negMulLog (1 - c₁ + c₂ + c₃) +
          Real.negMulLog (1 + c₁ + c₂ - c₃) + Real.negMulLog (1 - c₁ - c₂ - c₃)) /
        (D ^ 2 * Real.log 2) ∧
      I_bit ρ =
        -(Real.negMulLog (1 + c₁ - c₂ + c₃) + Real.negMulLog (1 - c₁ + c₂ + c₃) +
          Real.negMulLog (1 + c₁ + c₂ - c₃) + Real.negMulLog (1 - c₁ - c₂ - c₃)) /
        (D ^ 2 * Real.log 2) := by
  dsimp only
  let ρ := threeTermState d c₁ c₂ c₃ h0 h1 h2 h3
  let D : ℝ := d + 2
  have hD : 0 < D := by positivity
  have hD2 : 0 < D ^ 2 := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h01 : (0 : Fin (d + 2)) ≠ (1 : Fin (d + 2)) := by
    intro h; have := congrArg Fin.val h; simp at this
  have hSρ : Sᵥₙ ρ = Hₛ (threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3) := by
    have h1 : Sᵥₙ ((MState.ofClassical (threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3)).uConj (bellBasisEmbed d)) =
        Sᵥₙ (MState.ofClassical (threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3)) :=
      congrArg Hₛ (MState.uConj_spectrum_eq _ _)
    exact h1.trans (Sᵥₙ_ofClassical _)
  have hscale : ∀ x : ℝ, 0 ≤ x →
      Real.negMulLog (x / D ^ 2) = Real.negMulLog x / D ^ 2 + (x / D ^ 2) * Real.log (D ^ 2) := by
    intro x hx
    unfold Real.negMulLog
    by_cases hx0 : x = 0
    · subst hx0; simp
    · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
      rw [Real.log_div hxpos.ne' hD2.ne']; ring
  let S4 : Finset (Fin (d + 2) × Fin (d + 2)) := {(0, 0), (1, 1), (0, 1), (1, 0)}
  have hcard4 : S4.card = 4 := by
    dsimp only [S4]
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
      Finset.card_insert_of_notMem, Finset.card_singleton]
    · simp [Prod.ext_iff, h01]
    · simp [Prod.ext_iff, h01.symm]
    · simp [Prod.ext_iff, h01]
  have hHs : Hₛ (threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3) =
      2 * Real.log D +
        (Real.negMulLog (1 + c₁ - c₂ + c₃) + Real.negMulLog (1 - c₁ + c₂ + c₃) +
          Real.negMulLog (1 + c₁ + c₂ - c₃) + Real.negMulLog (1 - c₁ - c₂ - c₃)) / D ^ 2 := by
    unfold Hₛ H₁
    rw [← Finset.sum_sdiff (Finset.subset_univ S4), add_comm]
    have hsum4 : ∑ p ∈ S4, Real.negMulLog (threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3 p) =
        Real.negMulLog ((1 + c₁ - c₂ + c₃) / D ^ 2) +
          Real.negMulLog ((1 - c₁ + c₂ + c₃) / D ^ 2) +
          Real.negMulLog ((1 + c₁ + c₂ - c₃) / D ^ 2) +
          Real.negMulLog ((1 - c₁ - c₂ - c₃) / D ^ 2) := by
      dsimp only [S4]
      rw [Finset.sum_insert, Finset.sum_insert, Finset.sum_insert, Finset.sum_singleton]
      · simp [threeTermProb, ProbDistribution.mk', Prod.ext_iff, h01, h01.symm, D]; ring
      · simp [Prod.ext_iff, h01]
      · simp [Prod.ext_iff, h01.symm]
      · simp [Prod.ext_iff, h01]
    have hrest : ∑ p ∈ (Finset.univ : Finset _) \ S4,
        Real.negMulLog (threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3 p) =
        (((d + 2) * (d + 2) - 4 : ℕ) : ℝ) * Real.negMulLog (1 / D ^ 2) := by
      have hcongr : ∀ p ∈ (Finset.univ : Finset _) \ S4,
          Real.negMulLog (threeTermProb d c₁ c₂ c₃ h0 h1 h2 h3 p) = Real.negMulLog (1 / D ^ 2) := by
        intro p hp
        simp only [Finset.mem_sdiff, S4, Finset.mem_insert, Finset.mem_singleton, not_or] at hp
        change Real.negMulLog (if p = (0, 0) then _ else _) = _
        simp [hp.2.1, hp.2.2.1, hp.2.2.2.1, hp.2.2.2.2, D]
      rw [Finset.sum_congr rfl hcongr, Finset.sum_const, Finset.card_sdiff, Finset.inter_univ,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fin, hcard4, nsmul_eq_mul]
    rw [hsum4, hrest, hscale _ h0, hscale _ h1, hscale _ h2, hscale _ h3, hscale 1 zero_le_one]
    simp only [Real.negMulLog_one, zero_div, zero_add]
    have hge4 : 4 ≤ (d + 2) * (d + 2) := by nlinarith
    rw [Nat.cast_sub hge4, Real.log_pow]
    dsimp only [D]
    push_cast
    field_simp [hD.ne']
    ring
  have hS_bit : S_bit ρ = 2 * Real.logb 2 D +
      (Real.negMulLog (1 + c₁ - c₂ + c₃) + Real.negMulLog (1 - c₁ + c₂ + c₃) +
        Real.negMulLog (1 + c₁ + c₂ - c₃) + Real.negMulLog (1 - c₁ - c₂ - c₃)) /
      (D ^ 2 * Real.log 2) := by
    unfold S_bit Real.logb
    rw [hSρ, hHs]
    field_simp [hlog2.ne', hD2.ne']
  -- Marginals of ρ are uniform: compute via MState.ext_m using threeTermState_m
  have hS_unif : S_bit (MState.uniform : MState (Fin (d + 2))) = Real.logb 2 D := by
    have hunif_m : (MState.uniform : MState (Fin (d + 2))).m =
        ((D⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) := by
      ext a b
      simp only [MState.uniform, MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat,
        Matrix.diagonal_apply, ProbDistribution.uniform_def,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, D]
      by_cases hab : a = b <;> simp [hab]
    have hb := blockState_S_bit d (MState.uniform : MState (Fin (d + 2))) 0 0 0 (by norm_num) (by
      rw [hunif_m]; simp [D])
    simpa [paperH_zero, D] using hb
  have hmarg : ρ.traceLeft = MState.uniform ∧ ρ.traceRight = MState.uniform := by
    -- We already proved traceLeft/traceRight of ρ.SWAP for any corrMat3x3, or compute directly!
    have hρm : ρ.m = diagCorrMat d c₁ c₂ c₃ := threeTermState_m d c₁ c₂ c₃ h0 h1 h2 h3
    have htr_s : (embSigma1 d).trace = 0 ∧ (embSigma2 d).trace = 0 ∧ (embSigma3 d).trace = 0 := by
      obtain ⟨⟨s1_00, s1_11, _, _⟩, ⟨s2_00, s2_11, _, _⟩, ⟨s3_00, s3_11, _, _⟩, s_other⟩ :=
        embSigma_apply_01 d
      have hsum_01 : ∀ M : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ,
          (∀ a : Fin (d + 2), a ≠ 0 → a ≠ 1 → M a a = 0) → M.trace = M 0 0 + M 1 1 := by
        intro M hM
        rw [Matrix.trace, ← Finset.sum_subset (s₁ := ({0, 1} : Finset _)) (Finset.subset_univ _)]
        · rw [Finset.sum_pair h01]; rfl
        · intro a _ ha
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
          exact hM a ha.1 ha.2
      refine ⟨?_, ?_, ?_⟩
      · rw [hsum_01 _ (fun a h0 h1 => (s_other a a (Or.inl ⟨h0, h1⟩)).1), s1_00, s1_11]; simp
      · rw [hsum_01 _ (fun a h0 h1 => (s_other a a (Or.inl ⟨h0, h1⟩)).2.1), s2_00, s2_11]; simp
      · rw [hsum_01 _ (fun a h0 h1 => (s_other a a (Or.inl ⟨h0, h1⟩)).2.2), s3_00, s3_11]; simp
    have hunif_m : (MState.uniform : MState (Fin (d + 2))).m =
        ((D⁻¹ : ℝ) : ℂ) • (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) := by
      ext a b
      simp only [MState.uniform, MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat,
        Matrix.diagonal_apply, ProbDistribution.uniform_def,
        Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, D]
      by_cases hab : a = b <;> simp [hab]
    have hentry : ∀ a₁ b₁ a₂ b₂ : Fin (d + 2),
        ρ.m (a₁, b₁) (a₂, b₂) =
          (((D ^ 2)⁻¹ : ℝ) : ℂ) *
            ((1 : Matrix _ _ ℂ) a₁ a₂ * (1 : Matrix _ _ ℂ) b₁ b₂ +
              (c₁ : ℂ) * (embSigma1 d a₁ a₂ * embSigma1 d b₁ b₂) +
              (c₂ : ℂ) * (embSigma2 d a₁ a₂ * embSigma2 d b₁ b₂) +
              (c₃ : ℂ) * (embSigma3 d a₁ a₂ * embSigma3 d b₁ b₂)) := by
      intro a₁ b₁ a₂ b₂; rw [hρm, diagCorrMat_entry]
    have hDc : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    refine ⟨?_, ?_⟩
    · apply MState.ext_m; ext b₁ b₂
      change ∑ a : Fin (d + 2), ρ.m (a, b₁) (a, b₂) = (MState.uniform : MState (Fin (d + 2))).m b₁ b₂
      rw [hunif_m]; simp_rw [hentry]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : (∑ a : Fin (d + 2), (c₁ : ℂ) * (embSigma1 d a a * embSigma1 d b₁ b₂)) = 0 := by
        have : (∑ a : Fin (d + 2), (c₁ : ℂ) * (embSigma1 d a a * embSigma1 d b₁ b₂)) =
            (c₁ : ℂ) * (embSigma1 d).trace * embSigma1 d b₁ b₂ := by
          rw [Matrix.trace, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by simp [Matrix.diag]; ring
        rw [this, htr_s.1, mul_zero, zero_mul]
      have hs2 : (∑ a : Fin (d + 2), (c₂ : ℂ) * (embSigma2 d a a * embSigma2 d b₁ b₂)) = 0 := by
        have : (∑ a : Fin (d + 2), (c₂ : ℂ) * (embSigma2 d a a * embSigma2 d b₁ b₂)) =
            (c₂ : ℂ) * (embSigma2 d).trace * embSigma2 d b₁ b₂ := by
          rw [Matrix.trace, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by simp [Matrix.diag]; ring
        rw [this, htr_s.2.1, mul_zero, zero_mul]
      have hs3 : (∑ a : Fin (d + 2), (c₃ : ℂ) * (embSigma3 d a a * embSigma3 d b₁ b₂)) = 0 := by
        have : (∑ a : Fin (d + 2), (c₃ : ℂ) * (embSigma3 d a a * embSigma3 d b₁ b₂)) =
            (c₃ : ℂ) * (embSigma3 d).trace * embSigma3 d b₁ b₂ := by
          rw [Matrix.trace, Finset.mul_sum, Finset.sum_mul]
          refine Finset.sum_congr rfl fun a _ => by simp [Matrix.diag]; ring
        rw [this, htr_s.2.2, mul_zero, zero_mul]
      have h1sum : (∑ a : Fin (d + 2), (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) a a *
          (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) b₁ b₂) =
          (D : ℂ) * (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) b₁ b₂ := by
        rw [← Finset.sum_mul]; simp [D]
      rw [h1sum, hs1, hs2, hs3, add_zero, add_zero, add_zero]
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp [hDc]
    · apply MState.ext_m; ext a₁ a₂
      change ∑ b : Fin (d + 2), ρ.m (a₁, b) (a₂, b) = (MState.uniform : MState (Fin (d + 2))).m a₁ a₂
      rw [hunif_m]; simp_rw [hentry]
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have hs1 : (∑ b : Fin (d + 2), (c₁ : ℂ) * (embSigma1 d a₁ a₂ * embSigma1 d b b)) = 0 := by
        have : (∑ b : Fin (d + 2), (c₁ : ℂ) * (embSigma1 d a₁ a₂ * embSigma1 d b b)) =
            (c₁ : ℂ) * embSigma1 d a₁ a₂ * (embSigma1 d).trace := by
          rw [Matrix.trace, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by simp [Matrix.diag]; ring
        rw [this, htr_s.1, mul_zero]
      have hs2 : (∑ b : Fin (d + 2), (c₂ : ℂ) * (embSigma2 d a₁ a₂ * embSigma2 d b b)) = 0 := by
        have : (∑ b : Fin (d + 2), (c₂ : ℂ) * (embSigma2 d a₁ a₂ * embSigma2 d b b)) =
            (c₂ : ℂ) * embSigma2 d a₁ a₂ * (embSigma2 d).trace := by
          rw [Matrix.trace, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by simp [Matrix.diag]; ring
        rw [this, htr_s.2.1, mul_zero]
      have hs3 : (∑ b : Fin (d + 2), (c₃ : ℂ) * (embSigma3 d a₁ a₂ * embSigma3 d b b)) = 0 := by
        have : (∑ b : Fin (d + 2), (c₃ : ℂ) * (embSigma3 d a₁ a₂ * embSigma3 d b b)) =
            (c₃ : ℂ) * embSigma3 d a₁ a₂ * (embSigma3 d).trace := by
          rw [Matrix.trace, Finset.mul_sum]
          refine Finset.sum_congr rfl fun b _ => by simp [Matrix.diag]; ring
        rw [this, htr_s.2.2, mul_zero]
      have h1sum : (∑ b : Fin (d + 2), (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) a₁ a₂ *
          (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) b b) =
          (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ) a₁ a₂ * (D : ℂ) := by
        rw [← Finset.mul_sum]; simp [D]
      rw [h1sum, hs1, hs2, hs3, add_zero, add_zero, add_zero]
      simp only [Matrix.smul_apply, smul_eq_mul, Complex.ofReal_inv, Complex.ofReal_pow]
      field_simp [hDc]
  refine ⟨hS_bit, ?_⟩
  have hI : I_bit ρ = S_bit ρ.traceRight + S_bit ρ.traceLeft - S_bit ρ := by
    unfold I_bit S_bit qMutualInfo; ring
  rw [hI, hmarg.1, hmarg.2, hS_unif, hS_bit]
  ring

/-- Confirmed erratum `e003` (Theorems 2.1 (2.10), 2.2 (2.15), 3.1 (3.4); Eq. (2.12); p. 7):
1. On the valid `D = 3` (`d = 1`) state `ρ = threeTermState 1 0 0 1` (`(1/9)(I ⊗ I + σ₃ ⊗ σ₃)`),
   `I_bit ρ = 4 / 9`, while the printed `2 / D` upper bound `I_bit ρ - (2 / 3) * paperH (Real.tanh x)`
   is **strictly negative** at `x = 2` (and converges to `-8 / 9 < 0` as `x → ∞`), contradicting
   `0 ≤ superQuantumDiscord 1 x ρ`!
2. Eq. (2.12)'s marginal `D⁻² I` has trace `D⁻¹ ≠ 1` for every `d : ℕ`.
3. Page 7's claim that `|c₁| + |c₂| + |c₃| ≤ 1` is necessary for positivity fails on the valid
   Werner singlet `c₁ = c₂ = c₃ = -1` (`|c₁| + |c₂| + |c₃| = 3 > 1`, `τ = (0, 0, 0, 4) ≥ 0`). -/
theorem erratum_e003_two_over_d_negative_and_auxiliary :
    let ρ : MState (Fin 3 × Fin 3) := threeTermState 1 0 0 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    I_bit ρ = 4 / 9 ∧
      I_bit ρ - (2 / 3 : ℝ) * paperH 1 = -(8 / 9) ∧
      I_bit ρ - (2 / 3 : ℝ) * paperH (Real.tanh 2) < 0 ∧
      (∀ d : ℕ, ((((d + 2 : ℝ) ^ 2)⁻¹ : ℂ) • (1 : Matrix (Fin (d + 2)) (Fin (d + 2)) ℂ)).trace ≠ 1) ∧
      (|(-1 : ℝ)| + |(-1 : ℝ)| + |(-1 : ℝ)| > 1 ∧
        0 ≤ (1 : ℝ) + (-1) - (-1) + (-1) ∧ 0 ≤ (1 : ℝ) - (-1) + (-1) + (-1) ∧
        0 ≤ (1 : ℝ) + (-1) + (-1) - (-1) ∧ 0 ≤ (1 : ℝ) - (-1) - (-1) - (-1)) := by
  dsimp only
  let ρ : MState (Fin 3 × Fin 3) := threeTermState 1 0 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hI : I_bit ρ = 4 / 9 := by
    have h := (threeTermState_entropy_and_I_bit 1 0 0 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).2
    rw [h]
    unfold Real.negMulLog
    norm_num
    field_simp [hlog2.ne']
    ring
  have hlim : I_bit ρ - (2 / 3 : ℝ) * paperH 1 = -(8 / 9) := by
    rw [hI, paperH_one]; norm_num
  have hneg2 : I_bit ρ - (2 / 3 : ℝ) * paperH (Real.tanh 2) < 0 := by
    have htanh2 : (7 / 8 : ℝ) ≤ Real.tanh 2 := by
      rw [Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq]
      have hpos : 0 < Real.exp 2 + Real.exp (-2) := add_pos (Real.exp_pos _) (Real.exp_pos _)
      rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0), le_div_iff₀ hpos]
      have he1 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
      have he2 : (4 : ℝ) ≤ Real.exp 2 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]; nlinarith
      have hprod : Real.exp 2 * Real.exp (-2) = 1 := by rw [← Real.exp_add]; simp
      have he4 : (16 : ℝ) ≤ Real.exp 2 * Real.exp 2 := by nlinarith
      nlinarith [Real.exp_pos (-2)]
    have hH78 : (1 : ℝ) < paperH (7 / 8) := by
      unfold paperH Real.negMulLog
      rw [lt_div_iff₀ hlog2]
      have h15 : (1 : ℝ) + 7 / 8 = 15 / 8 := by norm_num
      have h1 : (1 : ℝ) - 7 / 8 = 1 / 8 := by norm_num
      rw [h15, h1, Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_one]
      have h8 : Real.log 8 = 3 * Real.log 2 := by
        rw [show (8 : ℝ) = 2 ^ 3 by norm_num, Real.log_pow]; ring
      rw [h8]
      have h15_gt : 56 * Real.log 2 < 15 * Real.log 15 := by
        have hpow : ((2 : ℝ) ^ 56) < ((15 : ℝ) ^ 15) := by norm_num
        have hlog := Real.log_lt_log (by positivity) hpow
        simpa [Real.log_pow] using hlog
      linarith
    have hmono : paperH (7 / 8) ≤ paperH (Real.tanh 2) :=
      paperH_strictMonoOn.monotoneOn ⟨by norm_num, by norm_num⟩
        ⟨by linarith, (Real.tanh_lt_one 2).le⟩ htanh2
    rw [hI]
    linarith
  refine ⟨hI, hlim, hneg2, ?_, by norm_num⟩
  intro d
  rw [Matrix.trace_smul, Matrix.trace_one, Fintype.card_fin, smul_eq_mul]
  intro h
  have hD : (0 : ℝ) < d + 2 := by positivity
  have hval : (((d + 2 : ℝ) ^ 2)⁻¹ : ℂ) * ((d + 2 : ℕ) : ℂ) = (((d + 2 : ℝ)⁻¹ : ℝ) : ℂ) := by
    have hDc : ((d + 2 : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hD.ne'
    push_cast; field_simp [hDc]
  rw [hval] at h
  have hre2 := congrArg Complex.re h
  simp only [Complex.ofReal_re, Complex.one_re] at hre2
  have hgt : (1 : ℝ) < d + 2 := by linarith
  have hlt : (d + 2 : ℝ)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hgt
  linarith

/-- Confirmed erratum `e004` (Sec. 2, Eq. (2.22) p. 8 and Eq. (2.17) p. 7 / Eq. (3.6) p. 12):
1. Eq. (2.22) prints `(1 - 3c) log₂(1 - 3c)` instead of `(1 + 3c) log₂(1 + 3c)`; the printed
   argument `1 - 3c` is strictly negative for every `c ∈ (1 / 3, 1]` (e.g. `c = 1 / 2`).
2. Eqs. (2.17) and (3.6) list the remaining `1 / D²` eigenvalues as `λ₄ = ⋯ = λ_{D-1}` (`D - 4`
   entries) instead of `D² - 4` entries, which differs for every `D ≥ 3`. -/
theorem erratum_e004_eq222_and_multiplicity :
    (∀ c : ℝ, 1 / 3 < c → 1 - 3 * c < 0) ∧
      (1 - 3 * (1 / 2 : ℝ) = -(1 / 2)) ∧
      (∀ d : ℕ, 1 ≤ d → (d + 2) ^ 2 - 4 ≠ (d + 2) - 4) := by
  refine ⟨fun c hc => by linarith, by norm_num, fun d hd h => ?_⟩
  rcases eq_or_lt_of_le hd with rfl | hgt
  · norm_num at h
  · have hge1 : 4 ≤ (d + 2) ^ 2 := by nlinarith
    have hge2 : 4 ≤ d + 2 := by omega
    have hsq : (d + 2) ^ 2 = d + 2 := by omega
    nlinarith

/-- Repaired Example 1 (`c004` / `s006`, Eqs. (2.19)–(2.22) with corrected `(1 + 3c) log₂(1 + 3c)`):
for every `c ∈ [0, 1]`, the equal-negative-coefficient state `ρ(d, c) = threeTermState d (-c) (-c) (-c)`
satisfies:
1. Exact `I_bit(ρ(d, c)) = (1 / D²) * (-(3 negMulLog(1 - c) + negMulLog(1 + 3c)) / log 2)`,
2. Exact `specialSuperDiscord d x (ρ(d, c)) = I_bit(ρ(d, c)) - (2 / D²) * paperH (c * |Real.tanh x|)`
   (and for `d = 0`, `superQuantumDiscord 0 x (ρ(0, c))` equals this exact expression!),
3. Both `specialSuperDiscord d x (ρ(d, c))` and `superQuantumDiscord d x (ρ(d, c))` vanish as
   `d → ∞`. -/
theorem example1_repaired_and_vanishing (c : ℝ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x : ℝ) :
    let ρ : (d : ℕ) → MState (Fin (d + 2) × Fin (d + 2)) := fun d =>
      threeTermState d (-c) (-c) (-c) (by linarith) (by linarith) (by linarith) (by linarith)
    (∀ d : ℕ, I_bit (ρ d) =
        -(3 * Real.negMulLog (1 - c) + Real.negMulLog (1 + 3 * c)) /
          ((d + 2 : ℝ) ^ 2 * Real.log 2)) ∧
    (∀ d : ℕ, specialSuperDiscord d x (ρ d) =
        I_bit (ρ d) - (2 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x|)) ∧
    (superQuantumDiscord 0 x (ρ 0) =
        I_bit (ρ 0) - (1 / 2 : ℝ) * paperH (c * |Real.tanh x|)) ∧
    Filter.Tendsto (fun d : ℕ => specialSuperDiscord d x (ρ d)) Filter.atTop (nhds 0) ∧
    Filter.Tendsto (fun d : ℕ => superQuantumDiscord d x (ρ d)) Filter.atTop (nhds 0) := by
  dsimp only
  let ρ : (d : ℕ) → MState (Fin (d + 2) × Fin (d + 2)) := fun d =>
    threeTermState d (-c) (-c) (-c) (by linarith) (by linarith) (by linarith) (by linarith)
  have hI : ∀ d : ℕ, I_bit (ρ d) =
      -(3 * Real.negMulLog (1 - c) + Real.negMulLog (1 + 3 * c)) /
        ((d + 2 : ℝ) ^ 2 * Real.log 2) := by
    intro d
    have h := (threeTermState_entropy_and_I_bit d (-c) (-c) (-c)
      (by linarith) (by linarith) (by linarith) (by linarith)).2
    rw [h]
    have h1 : 1 + -c - -c + -c = 1 - c := by ring
    have h2 : 1 - -c + -c + -c = 1 - c := by ring
    have h3 : 1 + -c + -c - -c = 1 - c := by ring
    have h4 : 1 - -c - -c - -c = 1 + 3 * c := by ring
    rw [h1, h2, h3, h4]
    ring
  have hspec : ∀ d : ℕ, specialSuperDiscord d x (ρ d) =
      I_bit (ρ d) - (2 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x|) := by
    intro d
    have hm := threeTermState_m d (-c) (-c) (-c) (by linarith) (by linarith) (by linarith) (by linarith)
    have h21 := (theorem21_repaired_exact d (-c) (-c) (-c) (ρ d) hm).1 x
    have hmax : max |-c| (max |-c| |-c|) = c := by simp [abs_neg, abs_of_nonneg hc0]
    unfold specialSuperDiscord
    rw [h21, hmax]
  have hdim2 : superQuantumDiscord 0 x (ρ 0) =
      I_bit (ρ 0) - (1 / 2 : ℝ) * paperH (c * |Real.tanh x|) := by
    rw [(superQuantumDiscord_eq_special_dim2 x (ρ 0)).2, hspec 0]
    norm_num
  have hlim_spec : Filter.Tendsto (fun d : ℕ => specialSuperDiscord d x (ρ d)) Filter.atTop (nhds 0) := by
    let C : ℝ := -(3 * Real.negMulLog (1 - c) + Real.negMulLog (1 + 3 * c)) / Real.log 2 -
        2 * paperH (c * |Real.tanh x|)
    have hrew : (fun d : ℕ => specialSuperDiscord d x (ρ d)) =
        fun d : ℕ => C * (((d : ℝ) + 2) ^ 2)⁻¹ := by
      funext d
      rw [hspec d, hI d]
      dsimp only [C]
      have hD2 : ((d : ℝ) + 2) ^ 2 ≠ 0 := by positivity
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      field_simp [hD2, hlog2]
    rw [hrew]
    have hnat : Filter.Tendsto (fun d : ℕ => (d : ℝ)) Filter.atTop Filter.atTop :=
      tendsto_natCast_atTop_atTop
    have hadd : Filter.Tendsto (fun d : ℕ => (d : ℝ) + 2) Filter.atTop Filter.atTop :=
      Filter.tendsto_atTop_add_const_right Filter.atTop 2 hnat
    have hsq : Filter.Tendsto (fun d : ℕ => ((d : ℝ) + 2) ^ 2) Filter.atTop Filter.atTop := by
      simpa [sq] using hadd.atTop_mul_atTop₀ hadd
    have hinv : Filter.Tendsto (fun d : ℕ => (((d : ℝ) + 2) ^ 2)⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsq
    simpa [mul_zero] using (tendsto_const_nhds (x := C).mul hinv)
  have hlim_sd : Filter.Tendsto (fun d : ℕ => superQuantumDiscord d x (ρ d)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hlim_spec
      (fun d => (superQuantumDiscord_general_bounds d x (ρ d)).2.2)
      (fun d => (superQuantumDiscord_general_bounds d x (ρ d)).2.1)
  exact ⟨hI, hspec, hdim2, hlim_spec, hlim_sd⟩

/-! ## Section 4: Pure/classical weak-measurement refutations (`e005`) and `D(c₁, c₂, c₃, x)` (`c005`, `s007`) -/

/-- At `x = 0`, `weakClassicalCorr 0 0 ρ = 0` for EVERY two-qubit state `ρ`, because
`rotWeakEffect 0 0 V i = (1/2) I₂`, making `qcState ρ.SWAP (rotWeakPOVM 0 0 V)` a product state! -/
theorem weakClassicalCorr_zero_dim2 (ρ : MState (Fin 2 × Fin 2)) :
    weakClassicalCorr 0 0 ρ = 0 ∧ superQuantumDiscord 0 0 ρ = I_bit ρ := by
  have h0 : ∀ V : Matrix.unitaryGroup (Fin 2) ℂ,
      I_bit (qcState ρ.SWAP (rotWeakPOVM 0 0 V)) = 0 := by
    intro V
    have hV1 : V.val * V.valᴴ = 1 := by
      simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff.mp V.property
    have hP01 : embProj01 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext a b; fin_cases a <;> fin_cases b <;> simp [embProj01]
    have hE : ∀ i : Fin 2, (rotWeakEffect 0 0 V i).mat = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      intro i
      change V.val * (embWeakOp 0 0 i * embWeakOp 0 0 i) * V.valᴴ = _
      fin_cases i
      · change V.val * (embWeakOp 0 0 0 * embWeakOp 0 0 0) * V.valᴴ = _
        rw [(embWeakOp_sq_eq 0 0).1, Real.tanh_zero, zero_div, Complex.ofReal_zero, zero_smul,
          sub_zero, hP01, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV1]
      · change V.val * (embWeakOp 0 0 1 * embWeakOp 0 0 1) * V.valᴴ = _
        rw [(embWeakOp_sq_eq 0 0).2.1, Real.tanh_zero, zero_div, Complex.ofReal_zero, zero_smul,
          add_zero, hP01, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hV1]
    have hprod : qcState ρ.SWAP (rotWeakPOVM 0 0 V) =
        ρ.SWAP.traceRight.prod (MState.uniform : MState (Fin 2)) := by
      apply MState.ext_m
      ext ⟨a₁, i₁⟩ ⟨a₂, i₂⟩
      rw [qcState_m_apply]
      change (if i₁ = i₂ then unnormPostMat ρ.SWAP (rotWeakEffect 0 0 V i₁) a₁ a₂ else 0) =
        ρ.SWAP.traceRight.m a₁ a₂ * (MState.uniform : MState (Fin 2)).m i₁ i₂
      have hunif : (MState.uniform : MState (Fin 2)).m i₁ i₂ =
          if i₁ = i₂ then ((1 / 2 : ℝ) : ℂ) else 0 := by
        simp only [MState.uniform, MState.m, MState.coe_ofClassical, HermitianMat.diagonal_mat,
          Matrix.diagonal_apply, ProbDistribution.uniform_def]
        by_cases hi : i₁ = i₂ <;> simp [hi]
      rw [hunif]
      by_cases hi : i₁ = i₂
      · subst hi
        simp only [↓reduceIte, unnormPostMat_apply, hE i₁, Matrix.smul_apply, Matrix.one_apply,
          smul_eq_mul, mul_ite, mul_one, mul_zero]
        change (∑ b₁ : Fin 2, ∑ b₂ : Fin 2,
            if b₂ = b₁ then ρ.SWAP.m (a₁, b₁) (a₂, b₂) * ((1 / 2 : ℝ) : ℂ) else 0) =
          (∑ b₁ : Fin 2, ρ.SWAP.m (a₁, b₁) (a₂, b₁)) * ((1 / 2 : ℝ) : ℂ)
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b₁ _ => ?_
        rw [Finset.sum_eq_single b₁]
        · simp
        · intro b₂ _ hb; simp [hb]
        · simp
      · simp [hi]
    unfold I_bit
    rw [hprod]
    have htr_sum : ∀ (σ : MState (Fin 2)), ∑ i : Fin 2, σ.m i i = 1 := by
      intro σ
      apply Complex.ext
      · have hre := σ.tr
        rw [HermitianMat.trace_eq_re_trace] at hre
        simpa [MState.m, Matrix.trace, Matrix.diag] using hre
      · rw [Complex.im_sum]
        refine Finset.sum_eq_zero fun i _ => ?_
        have hH := congrFun (congrFun σ.M.H i) i
        have him := congrArg Complex.im hH
        simp [Matrix.conjTranspose_apply] at him
        linarith
    have htrR : (ρ.SWAP.traceRight.prod (MState.uniform : MState (Fin 2))).traceRight =
        ρ.SWAP.traceRight := by
      apply MState.ext_m; ext a₁ a₂
      change ∑ i : Fin 2, ρ.SWAP.traceRight.m a₁ a₂ * (MState.uniform : MState (Fin 2)).m i i = _
      rw [← Finset.mul_sum, htr_sum, mul_one]
    have htrL : (ρ.SWAP.traceRight.prod (MState.uniform : MState (Fin 2))).traceLeft =
        (MState.uniform : MState (Fin 2)) := by
      apply MState.ext_m; ext i₁ i₂
      change ∑ a : Fin 2, ρ.SWAP.traceRight.m a a * (MState.uniform : MState (Fin 2)).m i₁ i₂ = _
      rw [← Finset.sum_mul, htr_sum, one_mul]
    have hI0 := (qMutualInfo_eq_zero_iff_prod (ρ.SWAP.traceRight.prod (MState.uniform : MState (Fin 2)))).2.1.mpr
      (by rw [htrR, htrL])
    rw [hI0, zero_div]
  have hW : weakClassicalCorr 0 0 ρ = 0 := by
    unfold weakClassicalCorr
    simp_rw [h0]
    exact ciSup_const
  refine ⟨hW, ?_⟩
  unfold superQuantumDiscord
  rw [hW, sub_zero]

/-- Confirmed erratum `e005` (Sec. 2, Eqs. (2.23), (2.25) p. 9, and p. 11 monotonicity of `D`):
1. **Refutes Eq. (2.23)** (`J = E, SD = E` for arbitrary pure states under weak measurement `x`):
   on the pure Bell state `|Φ⁺⟩` (`threeTermState 0 1 (-1) 1`), `S_bit(ρ_A) = 1`, `I_bit(ρ) = 2`,
   yet at `x = 0`, `weakClassicalCorr 0 0 ρ = 0 ≠ 1` and `superQuantumDiscord 0 0 ρ = 2 ≠ 1`!
2. **Refutes Eq. (2.25)** (`J = I, SD = 0` for classical-classical states under weak measurement `x`):
   on the classical-classical state `(1/2)(|00⟩⟨00| + |11⟩⟨11|)` (`threeTermState 0 0 0 1`),
   `I_bit(ρ) = 1`, yet at `x = 0`, `weakClassicalCorr 0 0 ρ = 0 ≠ 1` and
   `superQuantumDiscord 0 0 ρ = 1 ≠ 0`!
3. **Refutes p. 11's unconditional strict increase of `D(c₁, c₂, c₃, x)` for `x > 0`**:
   at `c₁ = c₂ = c₃ = 0` (maximally mixed state), `D(0, 0, 0, x) = 0` for every `x`, hence not
   strictly increasing on `(0, ∞)`. -/
theorem erratum_e005_pure_classical_and_D_zero :
    let ρBell : MState (Fin 2 × Fin 2) := threeTermState 0 1 (-1) 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    let ρClass : MState (Fin 2 × Fin 2) := threeTermState 0 0 0 1
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (S_bit ρBell = 0 ∧ I_bit ρBell = 2 ∧
      weakClassicalCorr 0 0 ρBell = 0 ∧ superQuantumDiscord 0 0 ρBell = 2) ∧
    (I_bit ρClass = 1 ∧
      weakClassicalCorr 0 0 ρClass = 0 ∧ superQuantumDiscord 0 0 ρClass = 1) ∧
    (∀ d : ℕ, ¬StrictMonoOn
      (fun x : ℝ => (4 / (d + 2 : ℝ) ^ 2) * paperH (0 * |Real.tanh x|)) (Set.Ioi 0)) := by
  dsimp only
  let ρBell : MState (Fin 2 × Fin 2) := threeTermState 0 1 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let ρClass : MState (Fin 2 × Fin 2) := threeTermState 0 0 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hB_ent := threeTermState_entropy_and_I_bit 0 1 (-1) 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hB_ent
  have hB_S : S_bit ρBell = 0 := by
    rw [hB_ent.1]
    unfold Real.negMulLog Real.logb
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    norm_num [h4]
    field_simp [hlog2.ne']
    ring
  have hB_I : I_bit ρBell = 2 := by
    rw [hB_ent.2]
    unfold Real.negMulLog
    have h4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; ring
    norm_num [h4]
    field_simp [hlog2.ne']
  have hB_0 := weakClassicalCorr_zero_dim2 ρBell
  have hC_ent := threeTermState_entropy_and_I_bit 0 0 0 1
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  dsimp only at hC_ent
  have hC_I : I_bit ρClass = 1 := by
    rw [hC_ent.2]
    unfold Real.negMulLog
    norm_num
    field_simp [hlog2.ne']
    ring
  have hC_0 := weakClassicalCorr_zero_dim2 ρClass
  refine ⟨⟨hB_S, hB_I, hB_0.1, by rw [hB_0.2, hB_I]⟩,
    ⟨hC_I, hC_0.1, by rw [hC_0.2, hC_I]⟩, fun d hmono => ?_⟩
  have hlt := hmono (show (1 : ℝ) ∈ Set.Ioi 0 by norm_num)
    (show (2 : ℝ) ∈ Set.Ioi 0 by norm_num) (by norm_num)
  simp [paperH_zero] at hlt

/-- Positive part of `c005` (`s007`):
1. **Strong-measurement pure-state relation**: for any pure bipartite state `MState.pure ψ`,
   `I_bit = 2 E`, `J_bit = E`, and `D_bit = E` where `E = S_bit (MState.pure ψ).traceRight`.
2. **Eq. (2.26) lower bound `D(c₁, c₂, c₃, x)`**: for `ρ = threeTermState d c₁ c₂ c₃`,
   `paperD := (4 / D²) * paperH (c * |tanh x|) - I_bit ρ` satisfies
   `paperD ≤ weakClassicalCorr d x ρ - superQuantumDiscord d x ρ`,
   is strictly increasing on `[0, ∞)` whenever `c > 0`, and its sign is independent of `d`
   (since `D² * paperD` is independent of `d`). -/
theorem c005_pure_strong_and_eq226_D_positive :
    (∀ (dA dB : Type) [Fintype dA] [DecidableEq dA] [Nonempty dA]
      [Fintype dB] [DecidableEq dB] [Nonempty dB] (ψ : Ket (dA × dB)),
      let ρ := MState.pure ψ
      J_bit ρ = S_bit ρ.traceRight ∧
        D_bit ρ = S_bit ρ.traceRight ∧
        I_bit ρ = 2 * S_bit ρ.traceRight) ∧
    (∀ (d : ℕ) (c₁ c₂ c₃ : ℝ)
      (h0 : 0 ≤ 1 + c₁ - c₂ + c₃) (h1 : 0 ≤ 1 - c₁ + c₂ + c₃)
      (h2 : 0 ≤ 1 + c₁ + c₂ - c₃) (h3 : 0 ≤ 1 - c₁ - c₂ - c₃),
      let ρ := threeTermState d c₁ c₂ c₃ h0 h1 h2 h3
      let c := max |c₁| (max |c₂| |c₃|)
      let paperD : ℝ → ℝ := fun x => (4 / (d + 2 : ℝ) ^ 2) * paperH (c * |Real.tanh x|) - I_bit ρ
      (∀ x : ℝ, paperD x ≤ weakClassicalCorr d x ρ - superQuantumDiscord d x ρ) ∧
        (0 < c → StrictMonoOn paperD (Set.Ici 0))) := by
  refine ⟨?_, ?_⟩
  · intro dA dB _ _ _ _ _ _ ψ
    have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    have hp := quantumDiscord_pure ψ
    dsimp only at hp ⊢
    refine ⟨?_, ?_, ?_⟩
    · unfold J_bit S_bit; rw [hp.1]
    · unfold D_bit S_bit; rw [hp.2.1]
    · have hI : qMutualInfo (MState.pure ψ) =
          quantumDiscord (MState.pure ψ) + classicalCorr (MState.pure ψ) := by
        unfold quantumDiscord; ring
      unfold I_bit S_bit
      rw [hI, hp.1, hp.2.1]
      ring
  · intro d c₁ c₂ c₃ h0 h1 h2 h3
    dsimp only
    let ρ := threeTermState d c₁ c₂ c₃ h0 h1 h2 h3
    let c := max |c₁| (max |c₂| |c₃|)
    have hm := threeTermState_m d c₁ c₂ c₃ h0 h1 h2 h3
    have h21 := (theorem21_repaired_exact d c₁ c₂ c₃ ρ hm).1
    have hc1 : c ≤ 1 := (diagCorrMat_psd_bounds d c₁ c₂ c₃ ρ hm).2.2.2.2
    refine ⟨fun x => ?_, fun hcpos => ?_⟩
    · have hle := (superQuantumDiscord_general_bounds d x ρ).2.1
      unfold superQuantumDiscord at hle ⊢
      unfold specialSuperDiscord at hle
      have hSW : specialWeakClassicalCorr d x ρ ≤ weakClassicalCorr d x ρ := by linarith
      rw [h21 x] at hSW
      dsimp only [ρ] at hSW
      have h4 : (4 / (d + 2 : ℝ) ^ 2) * paperH (max |c₁| (max |c₂| |c₃|) * |Real.tanh x|) =
          2 * ((2 / (d + 2 : ℝ) ^ 2) * paperH (max |c₁| (max |c₂| |c₃|) * |Real.tanh x|)) := by
        ring
      linarith
    · intro x₁ hx₁ x₂ hx₂ hxlt
      dsimp only
      have ht1 : 0 ≤ Real.tanh x₁ := by rw [← Real.tanh_zero]; exact tanh_strictMono.monotone hx₁
      have ht2 : 0 ≤ Real.tanh x₂ := by rw [← Real.tanh_zero]; exact tanh_strictMono.monotone hx₂
      rw [abs_of_nonneg ht1, abs_of_nonneg ht2]
      have harg_lt : c * Real.tanh x₁ < c * Real.tanh x₂ :=
        mul_lt_mul_of_pos_left (tanh_strictMono hxlt) hcpos
      have hH_lt := paperH_strictMonoOn
        ⟨mul_nonneg hcpos.le ht1, by nlinarith [Real.tanh_lt_one x₁]⟩
        ⟨mul_nonneg hcpos.le ht2, by nlinarith [Real.tanh_lt_one x₂]⟩ harg_lt
      have hD : (0 : ℝ) < 4 / (d + 2 : ℝ) ^ 2 := by positivity
      have hmul := mul_lt_mul_of_pos_left hH_lt hD
      linarith

end

end QatlibQuantumInformation.Papers.SuperDiscord23
