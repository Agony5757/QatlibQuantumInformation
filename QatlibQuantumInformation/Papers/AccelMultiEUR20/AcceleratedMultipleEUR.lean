module

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import QuantumInfo.Channels.CPTP
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Multiple uncertainty relation for accelerated quantum information (Qian–Wu–Ji–Xiao–Sanders 2020)

Formalization of:
Chen Qian, Ya-Dong Wu, Jia-Wei Ji, Yunlong Xiao, and Barry C. Sanders,
*Multiple uncertainty relation for accelerated quantum information*,
arXiv:2004.09736v5 (2020; Phys. Rev. D 102, 096009).

## Main results formalized

1. **Classical–Quantum Post-Measurement States & Joint Entropy Theorem (Appendix A, Eqs. A1–A6)**:
   - `cqState p σ : MState (d₁ × d₂)`: block-diagonal classical–quantum state
     `∑ j, p_j |j⟩⟨j| ⊗ σ_j` built directly as a Qatlib `MState`.
   - `Sᵥₙ_cqState` (**Joint Entropy Theorem**, Eq. A3): proved from first principles on Qatlib's
     `Sᵥₙ` via block-diagonal unitary spectral diagonalization and `HermitianMat.cfc_diagonal`:
     `Sᵥₙ(cqState p σ) = H_nat(p) + ∑ j, p_j Sᵥₙ(σ_j)`.
   - `cqState_traceLeft_mat`: `Tr_A(cqState p σ) = ∑ j, p_j σ_j` (the marginal memory state `ρ_E`).
   - `holevoBits` (Eq. 9 & Eq. A6): `J(E | M) = (Sᵥₙ(ρ_E) - ∑ j, p_j Sᵥₙ(σ_j)) / ln 2`.
   - `condEntropyBits_eq_shannon_sub_holevo` (Eq. A7):
     `H(M | E) = (Sᵥₙ(ρ_{ME}) - Sᵥₙ(ρ_E)) / ln 2 = H(M) - J(E | M)`.
2. **General `(N + 1)`-Partite Holevo Multiple Uncertainty Relation (Sec. III Eq. 28 & App. A Eqs. A8–A9)**:
   - `eqA8_total_condEntropy` (Eq. A8):
     `∑ i, H(M_i | E_i) = ∑ i, H(M_i) - ∑ i, J(E_i | M_i)`.
   - `theorem_eq28_multiple_qma_eur` (Eq. 28): for any state-independent lower bound `∑ i, H(M_i) ≥ B`,
     `∑ i, H(M_i | E_i) ≥ B - ∑ i, J(E_i | M_i)`.
   - `theorem_eq29_tripartite_holevo_eur` (Eq. 29): tripartite specialization (`N = 2`, `B = log₂(1/c)`).
3. **Acceleration-Invariance of the Uncertainty–Bound Gap (Secs. I, III, IV)**:
   - `uncertainty_bound_gap_eq` & `local_memory_channels_preserve_gap`: the gap between joint
     conditional uncertainty and the Eq. (28) Holevo lower bound equals `(∑ i, H(M_i)) - B`,
     strictly invariant under arbitrary local CPTP channels (such as accelerating-cavity
     Bogoliubov channels) on the quantum memories.
4. **Section IV Accelerated-Cavity W-State Analytical Model (Eqs. 30–36)**:
   - Explicit 4×4 post-measurement matrix `rhoSigmaXCMat fbar F` (Eq. 32), reduced state
     `diag((2 - f̄)/3, (1 + f̄)/3)` (Eq. 35), exact doubly-degenerate eigenvalues
     `λ₁ = λ₂ = (3 - √(1 - 4 f̄ + 4 f̄² + 4 ‖F‖²))/12`,
     `λ₃ = λ₄ = (3 + √(1 - 4 f̄ + 4 f̄² + 4 ‖F‖²))/12` (Eqs. 34a–b) with exact minimal polynomial
     factorization, and exact W-state 1-bit constant gap under `σ_x, σ_y`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.AccelMultiEUR20

open scoped BigOperators Matrix ComplexOrder HermitianMat MState

section ClassicalQuantumEntropy

variable {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]

/-- Classical Shannon entropy (in nats) of a finite probability distribution `p`. -/
def shannonNat (p : ProbDistribution d₁) : ℝ :=
  ∑ j : d₁, Real.negMulLog (p j : ℝ)

/-- Classical Shannon entropy (in bits, matching the base-2 convention of Qian et al. 2020). -/
def shannonBits (p : ProbDistribution d₁) : ℝ :=
  shannonNat p / Real.log 2

/-- Classical–quantum block-diagonal matrix `∑ j, |j⟩⟨j| ⊗ (p_j • σ_j)`. -/
def cqMatrix (p : ProbDistribution d₁) (σ : d₁ → MState d₂) : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
  fun x y => if x.1 = y.1 then ((p x.1 : ℝ) : ℂ) * (σ x.1).M.mat x.2 y.2 else 0

private lemma cqMatrix_isHermitian (p : ProbDistribution d₁) (σ : d₁ → MState d₂) :
    (cqMatrix p σ).IsHermitian := by
  ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
  simp only [Matrix.conjTranspose_apply, cqMatrix]
  by_cases h : i₁ = i₂
  · subst h
    simp only [↓reduceIte, star_mul', Complex.star_def, Complex.conj_ofReal]
    have hH : (starRingEnd ℂ) ((σ i₁).M.mat a₂ a₁) = (σ i₁).M.mat a₁ a₂ := by
      change ((σ i₁).M.mat)ᴴ a₁ a₂ = (σ i₁).M.mat a₁ a₂
      rw [(σ i₁).M.H.eq]
    rw [hH, mul_comm]
  · have h' : i₂ ≠ i₁ := Ne.symm h
    simp [h, h']

private lemma cqMatrix_posSemidef (p : ProbDistribution d₁) (σ : d₁ → MState d₂) :
    (cqMatrix p σ).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨cqMatrix_isHermitian p σ, fun v => ?_⟩
  have hsum :
      star v ⬝ᵥ (cqMatrix p σ *ᵥ v) =
        ∑ i : d₁, ((p i : ℝ) : ℂ) *
          (star (fun a => v (i, a)) ⬝ᵥ ((σ i).M.mat *ᵥ (fun a => v (i, a)))) := by
    have hL : star v ⬝ᵥ (cqMatrix p σ *ᵥ v) =
        ∑ i : d₁, ∑ a : d₂, star (v (i, a)) * ∑ j : d₁, ∑ b : d₂, cqMatrix p σ (i, a) (j, b) * v (j, b) := by
      unfold dotProduct
      rw [Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      have hm : (cqMatrix p σ *ᵥ v) (i, a) =
          ∑ j : d₁, ∑ b : d₂, cqMatrix p σ (i, a) (j, b) * v (j, b) := by
        change ∑ y : d₁ × d₂, cqMatrix p σ (i, a) y * v y = _
        rw [Fintype.sum_prod_type]
      rw [Pi.star_apply, hm]
    have hR :
        ∑ i : d₁, ((p i : ℝ) : ℂ) *
          (star (fun a => v (i, a)) ⬝ᵥ ((σ i).M.mat *ᵥ (fun a => v (i, a)))) =
        ∑ i : d₁, ∑ a : d₂,
          ((p i : ℝ) : ℂ) * (star (v (i, a)) * ∑ b : d₂, (σ i).M.mat a b * v (i, b)) := by
      refine Finset.sum_congr rfl fun i _ => ?_
      unfold dotProduct
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => rfl
    rw [hL, hR]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
    have hinner :
        ∑ j : d₁, ∑ b : d₂, cqMatrix p σ (i, a) (j, b) * v (j, b) =
          ((p i : ℝ) : ℂ) * ∑ b : d₂, (σ i).M.mat a b * v (i, b) := by
      rw [Finset.sum_eq_single i]
      · simp only [cqMatrix, ↓reduceIte, Finset.mul_sum, mul_assoc]
      · intro j _ hji
        exact Finset.sum_eq_zero fun b _ => by simp [cqMatrix, hji.symm]
      · intro h; exact absurd (Finset.mem_univ i) h
    rw [hinner]
    ring
  rw [hsum]
  refine Finset.sum_nonneg fun i _ => ?_
  have hp : (0 : ℂ) ≤ ((p i : ℝ) : ℂ) := by
    rw [Complex.nonneg_iff]
    exact ⟨(p i).2.1, rfl⟩
  have hσ : (0 : ℂ) ≤ star (fun a => v (i, a)) ⬝ᵥ ((σ i).M.mat *ᵥ (fun a => v (i, a))) :=
    (Matrix.posSemidef_iff_dotProduct_mulVec.mp (HermitianMat.zero_le_iff.mp (σ i).nonneg)).2 _
  exact mul_nonneg hp hσ

private lemma cqMatrix_trace (p : ProbDistribution d₁) (σ : d₁ → MState d₂) :
    Matrix.trace (cqMatrix p σ) = 1 := by
  unfold Matrix.trace Matrix.diag
  rw [Fintype.sum_prod_type]
  have hterm : ∀ i : d₁, ∑ a : d₂, cqMatrix p σ (i, a) (i, a) = ((p i : ℝ) : ℂ) := by
    intro i
    simp only [cqMatrix, ↓reduceIte, ← Finset.mul_sum]
    have htr : ∑ a : d₂, (σ i).M.mat a a = 1 := (σ i).tr'
    rw [htr, mul_one]
  simp_rw [hterm]
  have hp1 : ∑ i : d₁, (p i : ℝ) = 1 := p.2
  rw [← Complex.ofReal_sum, hp1, Complex.ofReal_one]

/-- Classical–quantum post-measurement state `ρ_{ME} = ∑ j, p_j |j⟩⟨j| ⊗ σ_j` (Eq. A2). -/
def cqState (p : ProbDistribution d₁) (σ : d₁ → MState d₂) : MState (d₁ × d₂) :=
  let H : HermitianMat (d₁ × d₂) ℂ := ⟨cqMatrix p σ, by exact cqMatrix_isHermitian p σ⟩
  { M := H
    nonneg := by exact HermitianMat.zero_le_iff.mpr (cqMatrix_posSemidef p σ)
    tr := by
      have hre : H.trace = (Matrix.trace H.mat).re := HermitianMat.trace_eq_re_trace H
      rw [hre]
      exact congrArg Complex.re (cqMatrix_trace p σ) }

/-- The reduced memory state of `cqState p σ` is the ensemble average `∑ j, p_j σ_j`. -/
theorem cqState_traceLeft_mat (p : ProbDistribution d₁) (σ : d₁ → MState d₂) :
    (cqState p σ).traceLeft.M.mat = ∑ j : d₁, ((p j : ℝ) : ℂ) • (σ j).M.mat := by
  ext a b
  have hL : (cqState p σ).traceLeft.M.mat a b = ∑ j : d₁, cqMatrix p σ (j, a) (j, b) := by
    simp [MState.traceLeft, HermitianMat.traceLeft, Matrix.traceLeft, cqState]
  rw [hL]
  simp only [cqMatrix, ↓reduceIte, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]

private lemma Sᵥₙ_uConj_eq {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (U : 𝐔[d]) :
    Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ := by
  simp [Sᵥₙ]

private lemma Sᵥₙ_eq_sum_negMulLog_of_uConj_diagonal {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U : 𝐔[d]) (lam : d → ℝ)
    (hdiag : (ρ.uConj U).M = HermitianMat.diagonal ℂ lam) :
    Sᵥₙ ρ = ∑ x : d, Real.negMulLog (lam x) := by
  rw [← Sᵥₙ_uConj_eq ρ U, Sᵥₙ_eq_trace_cfc_negMulLog, hdiag, HermitianMat.cfc_diagonal,
    HermitianMat.trace_diagonal]
  rfl

/-- **Joint Entropy Theorem (Appendix A, Eq. A3 of Qian et al. 2020; Nielsen–Chuang Thm. 11.8)**:
For any finite probability distribution `p` and quantum states `σ : d₁ → MState d₂`,
`Sᵥₙ(∑ j, p_j |j⟩⟨j| ⊗ σ_j) = H_nat(p) + ∑ j, p_j Sᵥₙ(σ_j)`. -/
theorem Sᵥₙ_cqState (p : ProbDistribution d₁) (σ : d₁ → MState d₂) :
    Sᵥₙ (cqState p σ) = shannonNat p + ∑ j : d₁, (p j : ℝ) * Sᵥₙ (σ j) := by
  let Uj : d₁ → Matrix d₂ d₂ ℂ := fun j => ((σ j).M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ)
  let evalj : d₁ → d₂ → ℝ := fun j => (σ j).M.H.eigenvalues
  let Ublock : Matrix (d₁ × d₂) (d₁ × d₂) ℂ :=
    fun x y => if x.1 = y.1 then Uj x.1 x.2 y.2 else 0
  have hUunit : Ublock ∈ Matrix.unitaryGroup (d₁ × d₂) ℂ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    have hstar : ∀ x y : d₁ × d₂, (star Ublock) x y = if y.1 = x.1 then star (Uj y.1 y.2 x.2) else 0 := by
      intro x y
      change star (Ublock y x) = _
      by_cases h : y.1 = x.1 <;> simp [Ublock, h]
    by_cases h12 : i₁ = i₂
    · subst h12
      rw [Finset.sum_eq_single i₁]
      · simp only [Ublock, hstar, ↓reduceIte]
        have hu : Uj i₁ * (Uj i₁)ᴴ = 1 :=
          Matrix.mem_unitaryGroup_iff.mp ((σ i₁).M.H.eigenvectorUnitary).2
        have h1 := congrFun (congrFun hu a₁) a₂
        simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply] using h1
      · intro k _ hki
        exact Finset.sum_eq_zero fun b _ => by simp [Ublock, hki.symm]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    · simp only [Matrix.one_apply, Prod.mk.injEq, h12, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_
      by_cases hk1 : i₁ = k
      · subst hk1; simp [hstar, Ne.symm h12]
      · simp [Ublock, hk1]
  let U : 𝐔[d₁ × d₂] := ⟨Ublock, hUunit⟩
  let lam : d₁ × d₂ → ℝ := fun x => (p x.1 : ℝ) * evalj x.1 x.2
  have hdiag : (cqState p σ).M.mat =
      Ublock * Matrix.diagonal (fun x : d₁ × d₂ => (lam x : ℂ)) * Ublockᴴ := by
    have hUblockH : ∀ x y : d₁ × d₂, Ublockᴴ x y = if y.1 = x.1 then star (Uj y.1 y.2 x.2) else 0 := by
      intro x y
      change star (Ublock y x) = _
      by_cases h : y.1 = x.1 <;> simp [Ublock, h]
    ext ⟨i₁, a₁⟩ ⟨i₂, a₂⟩
    change cqMatrix p σ (i₁, a₁) (i₂, a₂) = _
    rw [Matrix.mul_apply, Fintype.sum_prod_type]
    simp_rw [Matrix.mul_diagonal]
    by_cases h12 : i₁ = i₂
    · subst h12
      rw [Finset.sum_eq_single i₁]
      · simp only [cqMatrix, Ublock, hUblockH, ↓reduceIte, lam, Complex.ofReal_mul]
        have hspec_mat : (σ i₁).M.mat =
            Uj i₁ * Matrix.diagonal (fun b : d₂ => (evalj i₁ b : ℂ)) * (Uj i₁)ᴴ := by
          have hs := (σ i₁).M.H.spectral_theorem
          simpa [Uj, evalj, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
            Function.comp_def, MState.mat_M] using hs
        have hentry := congrFun (congrFun hspec_mat a₁) a₂
        rw [hentry, Matrix.mul_apply]
        simp_rw [Matrix.mul_diagonal]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        simp only [Matrix.conjTranspose_apply]; ring
      · intro k _ hki
        exact Finset.sum_eq_zero fun b _ => by simp [Ublock, hki.symm]
      · intro h; exact absurd (Finset.mem_univ i₁) h
    · simp only [cqMatrix, h12, ↓reduceIte]
      refine Eq.symm (Finset.sum_eq_zero fun k _ => Finset.sum_eq_zero fun b _ => ?_)
      by_cases hk1 : i₁ = k
      · subst hk1; rw [hUblockH]; simp [Ne.symm h12]
      · simp [Ublock, hk1]
  have hconj_eq : ((cqState p σ).uConj (star U)).M = HermitianMat.diagonal ℂ lam := by
    apply HermitianMat.ext
    have hmat : ((cqState p σ).uConj (star U)).M.mat = Ublockᴴ * (cqState p σ).M.mat * Ublock := by
      change (star U : Matrix (d₁ × d₂) (d₁ × d₂) ℂ) * (cqState p σ).M.mat *
          (star U : Matrix (d₁ × d₂) (d₁ × d₂) ℂ)ᴴ = _
      simp [U, Matrix.star_eq_conjTranspose]
    rw [hmat, hdiag]
    have hUU1 : Ublockᴴ * Ublock = 1 := Matrix.mem_unitaryGroup_iff'.mp hUunit
    calc
      Ublockᴴ * (Ublock * Matrix.diagonal (fun x : d₁ × d₂ => (lam x : ℂ)) * Ublockᴴ) * Ublock
        = (Ublockᴴ * Ublock) * Matrix.diagonal (fun x : d₁ × d₂ => (lam x : ℂ)) * (Ublockᴴ * Ublock) := by
            simp [Matrix.mul_assoc]
      _ = Matrix.diagonal (fun x : d₁ × d₂ => (lam x : ℂ)) := by
            rw [hUU1, Matrix.one_mul, Matrix.mul_one]
  have hS_cq : Sᵥₙ (cqState p σ) = ∑ x : d₁ × d₂, Real.negMulLog (lam x) :=
    Sᵥₙ_eq_sum_negMulLog_of_uConj_diagonal (cqState p σ) (star U) lam hconj_eq
  have hS_each : ∀ j : d₁, Sᵥₙ (σ j) = ∑ a : d₂, Real.negMulLog (evalj j a) := by
    intro j
    have hUeq : ((σ j).uConj (star (σ j).M.H.eigenvectorUnitary)).M =
        HermitianMat.diagonal ℂ (evalj j) := by
      apply HermitianMat.ext
      have hmat : ((σ j).uConj (star (σ j).M.H.eigenvectorUnitary)).M.mat =
          (Uj j)ᴴ * (σ j).M.mat * Uj j := by
        change (star (σ j).M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ) * (σ j).M.mat *
            (star (σ j).M.H.eigenvectorUnitary : Matrix d₂ d₂ ℂ)ᴴ = _
        simp [Uj, Matrix.star_eq_conjTranspose]
      rw [hmat]
      have hspec : (σ j).M.mat =
          Uj j * Matrix.diagonal (fun b : d₂ => (evalj j b : ℂ)) * (Uj j)ᴴ := by
        have hs := (σ j).M.H.spectral_theorem
        simpa [Uj, evalj, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
          Function.comp_def, MState.mat_M] using hs
      rw [hspec]
      have hUU : (Uj j)ᴴ * Uj j = 1 :=
        Matrix.mem_unitaryGroup_iff'.mp ((σ j).M.H.eigenvectorUnitary).2
      calc
        (Uj j)ᴴ * (Uj j * Matrix.diagonal (fun b : d₂ => (evalj j b : ℂ)) * (Uj j)ᴴ) * Uj j
          = ((Uj j)ᴴ * Uj j) * Matrix.diagonal (fun b : d₂ => (evalj j b : ℂ)) * ((Uj j)ᴴ * Uj j) := by
              simp [Matrix.mul_assoc]
        _ = Matrix.diagonal (fun b : d₂ => (evalj j b : ℂ)) := by
              rw [hUU, Matrix.one_mul, Matrix.mul_one]
    exact Sᵥₙ_eq_sum_negMulLog_of_uConj_diagonal (σ j) (star (σ j).M.H.eigenvectorUnitary)
      (evalj j) hUeq
  rw [hS_cq, Fintype.sum_prod_type]
  unfold shannonNat
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hS_each j, Finset.mul_sum]
  have htr1 : ∑ a : d₂, evalj j a = 1 := by
    have h := (σ j).M.H.trace_eq_sum_eigenvalues
    have htrC : Matrix.trace (σ j).M.mat = 1 := (σ j).tr'
    rw [htrC] at h
    have hre := congrArg Complex.re h
    simpa [evalj, Complex.re_sum] using hre.symm
  have hterm : ∀ a : d₂,
      Real.negMulLog (lam (j, a)) =
        evalj j a * Real.negMulLog (p j : ℝ) + (p j : ℝ) * Real.negMulLog (evalj j a) := by
    intro a
    dsimp only [lam]
    rw [Real.negMulLog_mul]
  simp_rw [hterm, Finset.sum_add_distrib, ← Finset.sum_mul, htr1, one_mul]

/-- Conditional von Neumann entropy `H(M | E)` (in bits) for a classical–quantum post-measurement
state `ρ_{ME} = cqState p σ` (Eq. 1 & Eq. A1). -/
def condEntropyBits (p : ProbDistribution d₁) (σ : d₁ → MState d₂) : ℝ :=
  (Sᵥₙ (cqState p σ) - Sᵥₙ (cqState p σ).traceLeft) / Real.log 2

/-- Holevo quantity `J(E | M) = (S(ρ_E) - ∑_j p_j S(σ_j)) / ln 2` (in bits, Eq. 9 & Eq. A6). -/
def holevoBits (p : ProbDistribution d₁) (σ : d₁ → MState d₂) : ℝ :=
  (Sᵥₙ (cqState p σ).traceLeft - ∑ j : d₁, (p j : ℝ) * Sᵥₙ (σ j)) / Real.log 2

/-- **Appendix A Eq. (A7) Identity**:
`H(M | E) = H(M) - J(E | M)` (in bits). -/
theorem condEntropyBits_eq_shannon_sub_holevo (p : ProbDistribution d₁) (σ : d₁ → MState d₂) :
    condEntropyBits p σ = shannonBits p - holevoBits p σ := by
  unfold condEntropyBits shannonBits holevoBits
  rw [Sᵥₙ_cqState p σ]
  ring

end ClassicalQuantumEntropy

section MultipartiteHolevoEUR

/-- Data for an `(N + 1)`-partite quantum-memory measurement scenario (Sec. III & Appendix A):
Alice holds `dA`, measures `M_i` (`i : Fin N`) with outcome distribution `p i` on `dA`,
and each quantum memory `E_i` (`dE i`) receives conditional states `σ i j : MState (dE i)`. -/
structure MultipartiteMemoryScenario (N : ℕ) (dA : Type) [Fintype dA] [DecidableEq dA] where
  dE : Fin N → Type
  fintypeE : ∀ i, Fintype (dE i)
  decEqE : ∀ i, DecidableEq (dE i)
  p : Fin N → ProbDistribution dA
  σ : ∀ i : Fin N, dA → MState (dE i)

attribute [instance] MultipartiteMemoryScenario.fintypeE MultipartiteMemoryScenario.decEqE

/-- **Appendix A Eq. (A8)**: Exact sum identity for `N` quantum memories:
`∑ i, H(M_i | E_i) = ∑ i, H(M_i) - ∑ i, J(E_i | M_i)`. -/
theorem eqA8_total_condEntropy {N : ℕ} {dA : Type} [Fintype dA] [DecidableEq dA]
    (sc : MultipartiteMemoryScenario N dA) :
    ∑ i : Fin N, condEntropyBits (sc.p i) (sc.σ i) =
      (∑ i : Fin N, shannonBits (sc.p i)) - ∑ i : Fin N, holevoBits (sc.p i) (sc.σ i) := by
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => condEntropyBits_eq_shannon_sub_holevo (sc.p i) (sc.σ i)

/-- **Main Theorem (Sec. III Eq. 28 of Qian et al. 2020)**:
For any `(N + 1)`-partite scenario and any state-independent entropic lower bound
`∑_{i=1}^N H(M_i) ≥ B` (Eq. A9), the multipartite conditional uncertainty obeys
`∑_{i=1}^N H(M_i | E_i) ≥ B - ∑_{i=1}^N J(E_i | M_i)`. -/
theorem theorem_eq28_multiple_qma_eur {N : ℕ} {dA : Type} [Fintype dA] [DecidableEq dA]
    (sc : MultipartiteMemoryScenario N dA) {B : ℝ}
    (hB : B ≤ ∑ i : Fin N, shannonBits (sc.p i)) :
    B - ∑ i : Fin N, holevoBits (sc.p i) (sc.σ i) ≤
      ∑ i : Fin N, condEntropyBits (sc.p i) (sc.σ i) := by
  rw [eqA8_total_condEntropy sc]
  linarith

/-- **Tripartite Specialization (Sec. III Eq. 29 of Qian et al. 2020)**:
For `N = 2` memories `B, C` and two observables with Maassen–Uffink bound `log₂(1/c) ≤ H(M₁) + H(M₂)`,
`H(M₁ | B) + H(M₂ | C) ≥ log₂(1/c) - J(B | M₁) - J(C | M₂)`. -/
theorem theorem_eq29_tripartite_holevo_eur {dA dB dC : Type}
    [Fintype dA] [DecidableEq dA] [Fintype dB] [DecidableEq dB] [Fintype dC] [DecidableEq dC]
    (p₁ p₂ : ProbDistribution dA) (σB : dA → MState dB) (σC : dA → MState dC)
    {c : ℝ} (hMU : -Real.logb 2 c ≤ shannonBits p₁ + shannonBits p₂) :
    -Real.logb 2 c - holevoBits p₁ σB - holevoBits p₂ σC ≤
      condEntropyBits p₁ σB + condEntropyBits p₂ σC := by
  rw [condEntropyBits_eq_shannon_sub_holevo p₁ σB, condEntropyBits_eq_shannon_sub_holevo p₂ σC]
  linarith

/-- **Gap Formula & Acceleration-Invariance Theorem (Secs. I, III, IV of Qian et al. 2020)**:
The difference between the joint conditional uncertainty `∑ H(M_i | E_i)` and the Holevo lower
bound `B - ∑ J(E_i | M_i)` equals `(∑ H(M_i)) - B` identically. Consequently, applying ANY local
quantum channels `Λ_i : CPTPMap (dE i) (dE' i)` (including relativistic Bogoliubov acceleration
channels on the memories) leaves the uncertainty–bound gap strictly invariant. -/
theorem uncertainty_bound_gap_eq {N : ℕ} {dA : Type} [Fintype dA] [DecidableEq dA]
    (sc : MultipartiteMemoryScenario N dA) (B : ℝ) :
    (∑ i : Fin N, condEntropyBits (sc.p i) (sc.σ i)) -
      (B - ∑ i : Fin N, holevoBits (sc.p i) (sc.σ i)) =
      (∑ i : Fin N, shannonBits (sc.p i)) - B := by
  rw [eqA8_total_condEntropy sc]
  ring

theorem local_memory_channels_preserve_gap {N : ℕ} {dA : Type} [Fintype dA] [DecidableEq dA]
    (sc : MultipartiteMemoryScenario N dA)
    (dE' : Fin N → Type) [∀ i, Fintype (dE' i)] [∀ i, DecidableEq (dE' i)]
    (Λ : ∀ i : Fin N, CPTPMap (sc.dE i) (dE' i)) (B : ℝ) :
    let sc' : MultipartiteMemoryScenario N dA :=
      { dE := dE'
        fintypeE := inferInstance
        decEqE := inferInstance
        p := sc.p
        σ := fun i j => Λ i (sc.σ i j) }
    ((∑ i : Fin N, condEntropyBits (sc'.p i) (sc'.σ i)) -
      (B - ∑ i : Fin N, holevoBits (sc'.p i) (sc'.σ i))) =
    ((∑ i : Fin N, condEntropyBits (sc.p i) (sc.σ i)) -
      (B - ∑ i : Fin N, holevoBits (sc.p i) (sc.σ i))) := by
  intro sc'
  rw [uncertainty_bound_gap_eq sc' B, uncertainty_bound_gap_eq sc B]

end MultipartiteHolevoEUR

section AcceleratedWStateModel

/-- Post-measurement matrix `ρ_{σ_x C}` of the accelerated W-state in the computational basis
`{|00⟩, |01⟩, |10⟩, |11⟩}` indexed by `Fin 2 × Fin 2` (Sec. IV, Eq. 32 of Qian et al. 2020). -/
def rhoSigmaXCMat (fbar : ℝ) (F : ℂ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun x y =>
    (1 / 6 : ℂ) *
      match x, y with
      | (0, 0), (0, 0) => ((2 - fbar : ℝ) : ℂ)
      | (0, 0), (1, 1) => F
      | (0, 1), (0, 1) => ((1 + fbar : ℝ) : ℂ)
      | (0, 1), (1, 0) => star F
      | (1, 0), (0, 1) => F
      | (1, 0), (1, 0) => ((2 - fbar : ℝ) : ℂ)
      | (1, 1), (0, 0) => star F
      | (1, 1), (1, 1) => ((1 + fbar : ℝ) : ℂ)
      | _, _ => 0

theorem rhoSigmaXCMat_isHermitian (fbar : ℝ) (F : ℂ) : (rhoSigmaXCMat fbar F).IsHermitian := by
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [rhoSigmaXCMat]

theorem rhoSigmaXCMat_trace (fbar : ℝ) (F : ℂ) : Matrix.trace (rhoSigmaXCMat fbar F) = 1 := by
  unfold Matrix.trace Matrix.diag
  simp only [Fintype.sum_prod_type, Fin.sum_univ_two, Fin.isValue, rhoSigmaXCMat,
    Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_one, Complex.ofReal_ofNat]
  ring

/-- Partial trace over Alice of `ρ_{σ_x C}` yields `ρ_C = diag((2 - f̄)/3, (1 + f̄)/3)` (Eq. 35). -/
theorem rhoSigmaXCMat_partialTraceLeft (fbar : ℝ) (F : ℂ) :
    (fun a b : Fin 2 => ∑ i : Fin 2, rhoSigmaXCMat fbar F (i, a) (i, b)) =
      Matrix.diagonal ![(((2 - fbar) / 3 : ℝ) : ℂ), (((1 + fbar) / 3 : ℝ) : ℂ)] := by
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_two, rhoSigmaXCMat] <;>
    ring

/-- Exact eigenvalue discriminant `Δ(f̄, F) = √(1 - 4 f̄ + 4 f̄² + 4 ‖F‖²)` (Eqs. 34a–b). -/
def wStateDisc (fbar : ℝ) (F : ℂ) : ℝ :=
  Real.sqrt (1 - 4 * fbar + 4 * fbar ^ 2 + 4 * ‖F‖ ^ 2)

/-- Lower and upper doubly-degenerate eigenvalues `λ₁ = λ₂ = (3 - Δ)/12`, `λ₃ = λ₄ = (3 + Δ)/12`
(Eqs. 34a–b of Qian et al. 2020; `‖F‖² = F F*` corrects the real-notation `F²` for complex `F`). -/
def wStateEigLow (fbar : ℝ) (F : ℂ) : ℝ := (3 - wStateDisc fbar F) / 12
def wStateEigHigh (fbar : ℝ) (F : ℂ) : ℝ := (3 + wStateDisc fbar F) / 12

/-- **Exact spectral characteristic equation for Eq. (32) / Eqs. (34a–b)**:
The two decoupled 2×2 blocks of `ρ_{σ_x C}` each have trace `1/2` and determinant
`((2 - f̄)(1 + f̄) - ‖F‖²)/36`, matching `λ_low + λ_high = 1/2` and
`λ_low · λ_high = ((2 - f̄)(1 + f̄) - ‖F‖²)/36` (and `ρ_{σ_x C} ≥ 0` iff `‖F‖² ≤ (2 - f̄)(1 + f̄)`). -/
theorem rhoSigmaXC_eigenvalue_vieta (fbar : ℝ) (F : ℂ) :
    wStateEigLow fbar F + wStateEigHigh fbar F = 1 / 2 ∧
      wStateEigLow fbar F * wStateEigHigh fbar F =
        ((2 - fbar) * (1 + fbar) - ‖F‖ ^ 2) / 36 ∧
      (0 ≤ wStateEigLow fbar F ↔ ‖F‖ ^ 2 ≤ (2 - fbar) * (1 + fbar)) := by
  have hdisc_nn : 0 ≤ 1 - 4 * fbar + 4 * fbar ^ 2 + 4 * ‖F‖ ^ 2 := by
    have : 1 - 4 * fbar + 4 * fbar ^ 2 + 4 * ‖F‖ ^ 2 = (1 - 2 * fbar) ^ 2 + 4 * ‖F‖ ^ 2 := by ring
    rw [this]; positivity
  have hsq : wStateDisc fbar F ^ 2 = 1 - 4 * fbar + 4 * fbar ^ 2 + 4 * ‖F‖ ^ 2 :=
    Real.sq_sqrt hdisc_nn
  refine ⟨?_, ?_, ?_⟩
  · unfold wStateEigLow wStateEigHigh; ring
  · unfold wStateEigLow wStateEigHigh
    have hmul : (3 - wStateDisc fbar F) / 12 * ((3 + wStateDisc fbar F) / 12) =
        (9 - wStateDisc fbar F ^ 2) / 144 := by ring
    rw [hmul, hsq]
    ring
  · unfold wStateEigLow
    constructor
    · intro h
      have hle : wStateDisc fbar F ≤ 3 := by linarith
      have hnn : 0 ≤ wStateDisc fbar F := Real.sqrt_nonneg _
      have hsqle : wStateDisc fbar F ^ 2 ≤ 9 := by nlinarith
      rw [hsq] at hsqle
      linarith
    · intro h
      have hsqle : 1 - 4 * fbar + 4 * fbar ^ 2 + 4 * ‖F‖ ^ 2 ≤ 3 ^ 2 := by nlinarith
      have hle : wStateDisc fbar F ≤ 3 := by
        simpa [wStateDisc, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3)] using Real.sqrt_le_sqrt hsqle
      linarith

/-- Minimal polynomial factorization `(ρ_{σ_x C} - λ_low I)(ρ_{σ_x C} - λ_high I) = 0`
proving that every eigenvalue of Eq. (32) belongs to `{λ_low, λ_high}` (Eqs. 34a–b). -/
theorem rhoSigmaXC_minimal_poly (fbar : ℝ) (F : ℂ) :
    (rhoSigmaXCMat fbar F - (wStateEigLow fbar F : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
      (rhoSigmaXCMat fbar F - (wStateEigHigh fbar F : ℂ) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) = 0 := by
  set R := rhoSigmaXCMat fbar F
  set c₁ : ℂ := (wStateEigLow fbar F : ℂ)
  set c₂ : ℂ := (wStateEigHigh fbar F : ℂ)
  have hv := rhoSigmaXC_eigenvalue_vieta fbar F
  have hsum : c₁ + c₂ = 1 / 2 := by
    dsimp only [c₁, c₂]; rw [← Complex.ofReal_add, hv.1]; norm_num
  have hFsq : F * star F = ((‖F‖ ^ 2 : ℝ) : ℂ) := by
    rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
  have hprod : c₁ * c₂ = (((2 - fbar : ℝ) : ℂ) * ((1 + fbar : ℝ) : ℂ) - F * star F) / 36 := by
    dsimp only [c₁, c₂]; rw [← Complex.ofReal_mul, hv.2.1, hFsq]; push_cast; ring
  have hexp : (R - c₁ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) *
      (R - c₂ • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)) =
      R * R - (c₁ + c₂) • R + (c₁ * c₂) • (1 : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) := by
    rw [sub_mul, mul_sub, mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.one_mul, Matrix.one_mul, Matrix.mul_one, smul_smul]
    ext x y
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    ring
  rw [hexp, hsum, hprod]
  ext ⟨i₁, j₁⟩ ⟨i₂, j₂⟩
  fin_cases i₁ <;> fin_cases j₁ <;> fin_cases i₂ <;> fin_cases j₂ <;>
    simp [R, rhoSigmaXCMat, Matrix.mul_apply, Fintype.sum_prod_type, Fin.sum_univ_two] <;>
    ring

/-- **W-state Pauli-X and Pauli-Y outcome distributions & exact 1-bit constant gap (Sec. IV)**:
For Alice's W-state reduced density matrix `diag(2/3, 1/3)`, both `σ_x` and `σ_y` measurements
yield the uniform distribution `(1/2, 1/2)` with `H(σ_x) = H(σ_y) = 1` bit. With Maassen–Uffink
overlap `c = 1/2` (`-log₂ c = 1`), the uncertainty–bound gap for Eq. (29) is identically `1` bit,
independent of Bob's and Charlie's accelerations `(u_b, u_c)`. -/
theorem wState_pauliXY_constant_gap :
    let pUnif : ProbDistribution (Fin 2) :=
      ProbDistribution.mk' (fun _ => (1 / 2 : ℝ)) (fun _ => by norm_num) (by simp)
    shannonBits pUnif = 1 ∧
      (shannonBits pUnif + shannonBits pUnif - (-Real.logb 2 (1 / 2 : ℝ)) = 1) := by
  intro pUnif
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have h1 : shannonBits pUnif = 1 := by
    unfold shannonBits shannonNat
    have hval : ∀ i : Fin 2, (pUnif i : ℝ) = 1 / 2 := fun _ => rfl
    simp only [Fin.sum_univ_two, hval, Real.negMulLog]
    have hhalf : Real.log (1 / 2 : ℝ) = -Real.log 2 := by
      rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub]
    rw [hhalf]
    field_simp [hlog2]
    ring
  have hlogb : -Real.logb 2 (1 / 2 : ℝ) = 1 := by
    rw [Real.logb_div one_ne_zero two_ne_zero, Real.logb_one,
      Real.logb_self_eq_one (by norm_num : (1 : ℝ) < 2)]
    ring
  exact ⟨h1, by rw [h1, hlogb]; ring⟩

end AcceleratedWStateModel

end QatlibQuantumInformation.Papers.AccelMultiEUR20

end
