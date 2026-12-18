module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import QatlibQuantumInformation.Papers.DiscordRobust09.ChannelDynamics
public import QatlibQuantumInformation.Papers.DiscordRobust09.DephasingCounterexamples
public import QatlibQuantumInformation.Papers.DiscordUpper12.QuantumDiscord
public import QatlibQuantumInformation.Papers.QWalkMIDQD11.MeasurementDisturbance

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Exact Bell-diagonal quantum discord, repaired dephasing formula, and channel robustness

Formalization of the quantum-discord and robustness results in T. Werlang, S. Souza,
F. F. Fanchini, and C. J. Villas-Boas,
*Robustness of quantum discord to sudden death*, Phys. Rev. A 80, 024103 (2009),
arXiv:0905.3376v3.

Main results:
1. **Exact Luo (2008) theorem for two-qubit Bell-diagonal states** directly on
   `DiscordUpper12.quantumDiscord` (over all finite-outcome POVMs):
   - `bellDiag_classicalCorr`: `classicalCorr (bellDiagState c₁ c₂ c₃) = log 2 - binEnt ((1 + c)/2)`,
     where `c = max |c₁| (max |c₂| |c₃|)`;
   - `bellDiag_quantumDiscord`: exact closed-form `quantumDiscord` and `D_bit`.
2. **Repaired dephasing Werner-state discord** (`c001`, repair `s003` of `e001` & `e002`):
   - `dephasedWerner_D_bit_repaired`: exact bit-discord formula
     `D_bit = [F(a + b) + F(a - b)] / 4 - F(a) / 2` with the corrected parameter
     **`a = 1 + α`** (fixing the paper's `a = 1 - α`) and `b = 2 α (1 - γ)`;
   - `dephasedWerner_quantumDiscord_pos_iff`: `0 < quantumDiscord ↔ 0 < α ∧ γ < 1`;
   - `dephasedWerner_quantumDiscord_tendsto_zero`: asymptotic vanishing as `γ → 1⁻`.
3. **Exact depolarizing Bell-state discord** (`c003`):
   - At `α = 1/2`, `depolPhiState (1/2) γ` is Bell-diagonal with `c₁ = c₃ = (1-γ)²`,
     `c₂ = -(1-γ)²`, giving exact closed-form `quantumDiscord`, strict positivity
     `0 < quantumDiscord ↔ γ < 1` alongside finite-time ESD (`γ ≤ 1/2`), and
     asymptotic vanishing as `γ → 1⁻`.
4. **All four channel families as `MState (Fin 2 × Fin 2)` evolutions & finite-time
   non-classicality** (`c002`, `c003`, `c004`):
   - Exact `MState` wrappers `gadPhiState`, `depolPhiState`, `combinedPhiState`
     matching the Kraus evolutions in `ChannelDynamics`;
   - Exact `quantumDiscord = 0` at both separable endpoints `α = 0`, `α = 1` and at
     the asymptotic limit `γ = 1` across GAD, depolarizing, and combined AD+dephasing;
   - Strict finite-time non-classicality for every `0 < α < 1, 0 ≤ γ < 1` across GAD,
     depolarizing, and combined AD+dephasing: no local rank-one projective basis
     leaves the state invariant (`∀ U, dephaseRightBasis ρ U ≠ ρ`), every local
     basis measurement incurs strictly positive relative-entropy disturbance
     (`0 < qRelativeEnt ρ (dephaseRightBasis ρ U)`), and mutual information is
     strictly positive (`0 < qMutualInfo ρ`).
-/

namespace QatlibQuantumInformation.Papers.DiscordRobust09

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker ENNReal NNReal

open QatlibQuantumInformation.Papers.DiscordUpper12
open QatlibQuantumInformation.Papers.QWalkMIDQD11

/-! ## Section 1: Binary entropy, `F(x) = x log₂ x`, and qubit entropy bounds -/

/-- Binary entropy in nats: `h₂(p) = -p log p - (1 - p) log (1 - p)`. -/
def binEntNat (p : ℝ) : ℝ :=
  Real.negMulLog p + Real.negMulLog (1 - p)

/-- The paper's base-2 auxiliary function `F(x) = x log₂ x` (with `F(0) = 0`). -/
def bitMulLog (x : ℝ) : ℝ :=
  -(Real.negMulLog x) / Real.log 2

private lemma Sᵥₙ_uConj_eq {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (U : Matrix.unitaryGroup d ℂ) :
    Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ :=
  congrArg Hₛ (MState.uConj_spectrum_eq ρ U)

private lemma Sᵥₙ_eq_sum_negMulLog {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    Sᵥₙ ρ = ∑ i : d, Real.negMulLog (ρ.M.H.eigenvalues i) := by
  rfl

private lemma Sᵥₙ_uniform_fin2 :
    Sᵥₙ (MState.uniform : MState (Fin 2)) = Real.log 2 := by
  simp [MState.uniform, Sᵥₙ_ofClassical, Hₛ_uniform]

private lemma ofClassical_m_apply {d : Type} [Fintype d] [DecidableEq d]
    (p : ProbDistribution d) (i j : d) :
    (MState.ofClassical p).m i j = if i = j then (p i : ℂ) else 0 := rfl

private lemma uniform_fin2_m_apply (i j : Fin 2) :
    (MState.uniform : MState (Fin 2)).m i j = if i = j then ((1 / 2 : ℝ) : ℂ) else 0 := by
  rw [MState.uniform, ofClassical_m_apply]
  fin_cases i <;> fin_cases j <;> simp [ProbDistribution.uniform_def]

private lemma binEntNat_symm (p : ℝ) : binEntNat (1 - p) = binEntNat p := by
  unfold binEntNat
  rw [sub_sub_cancel, add_comm]

private lemma binEntNat_ge_of_abs_le {u c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hu : |2 * u - 1| ≤ c) :
    binEntNat ((1 + c) / 2) ≤ binEntNat u := by
  have hlo : (1 - c) / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have hhi : u ≤ (1 + c) / 2 := by linarith [(abs_le.mp hu).2]
  by_cases hc : c = 0
  · subst hc
    have hu_eq : u = 1 / 2 := by linarith
    rw [hu_eq]
    norm_num
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    set t : ℝ := (u - (1 - c) / 2) / c
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hcpos.le
    have ht1 : t ≤ 1 := (div_le_one hcpos).mpr (by linarith)
    have h1mt : 0 ≤ 1 - t := by linarith
    have hu_comb : u = (1 - t) * ((1 - c) / 2) + t * ((1 + c) / 2) := by
      dsimp only [t]
      field_simp [hcpos.ne']
      ring
    have h1mu_comb : 1 - u = (1 - t) * ((1 + c) / 2) + t * ((1 - c) / 2) := by
      rw [hu_comb]; ring
    have hmem1 : (1 - c) / 2 ∈ Set.Ici (0 : ℝ) := by simp; linarith
    have hmem2 : (1 + c) / 2 ∈ Set.Ici (0 : ℝ) := by simp; linarith
    have h1 := Real.concaveOn_negMulLog.2 hmem1 hmem2 h1mt ht0 (by ring)
    have h2 := Real.concaveOn_negMulLog.2 hmem2 hmem1 h1mt ht0 (by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [← hu_comb] at h1
    rw [← h1mu_comb] at h2
    have hsum : Real.negMulLog ((1 - c) / 2) + Real.negMulLog ((1 + c) / 2) ≤
        Real.negMulLog u + Real.negMulLog (1 - u) := by
      have hadd := add_le_add h1 h2
      have hid : (1 - t) * Real.negMulLog ((1 - c) / 2) + t * Real.negMulLog ((1 + c) / 2) +
          ((1 - t) * Real.negMulLog ((1 + c) / 2) + t * Real.negMulLog ((1 - c) / 2)) =
          Real.negMulLog ((1 - c) / 2) + Real.negMulLog ((1 + c) / 2) := by ring
      linarith
    have hsym : Real.negMulLog ((1 - c) / 2) + Real.negMulLog ((1 + c) / 2) =
        binEntNat ((1 + c) / 2) := by
      unfold binEntNat
      rw [show 1 - (1 + c) / 2 = (1 - c) / 2 by ring, add_comm]
    rw [← hsym]
    exact hsum

private lemma Sᵥₙ_fin2_eq_binEntNat (σ : MState (Fin 2)) {r : ℝ}
    (hdet : (σ.m.det).re = (1 - r ^ 2) / 4) :
    Sᵥₙ σ = binEntNat ((1 + r) / 2) := by
  let l0 := σ.M.H.eigenvalues 0
  let l1 := σ.M.H.eigenvalues 1
  have htrC : σ.m.trace = (l0 : ℂ) + (l1 : ℂ) := by
    have h := σ.M.H.trace_eq_sum_eigenvalues
    simpa [Fin.sum_univ_two, l0, l1] using h
  have htr1 : l0 + l1 = 1 := by
    have h1 := congrArg Complex.re htrC
    have htr_re : σ.m.trace.re = 1 := (HermitianMat.trace_eq_re_trace σ.M).symm.trans σ.tr
    simp only [htr_re, Complex.add_re, Complex.ofReal_re] at h1
    exact h1.symm
  have hdetC : σ.m.det = (l0 : ℂ) * (l1 : ℂ) := by
    have h := σ.M.H.det_eq_prod_eigenvalues
    simpa [Fin.prod_univ_two, l0, l1] using h
  have hprod : l0 * l1 = (1 - r ^ 2) / 4 := by
    have h1 := congrArg Complex.re hdetC
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h1
    linarith
  have hl1 : l1 = 1 - l0 := by linarith
  rw [hl1] at hprod
  have hsq : (2 * l0 - 1) ^ 2 = r ^ 2 := by linarith
  have hcases : 2 * l0 - 1 = r ∨ 2 * l0 - 1 = -r := sq_eq_sq_iff_eq_or_eq_neg.mp hsq
  have hS : Sᵥₙ σ = binEntNat l0 := by
    rw [Sᵥₙ_eq_sum_negMulLog, Fin.sum_univ_two]
    unfold binEntNat
    change Real.negMulLog l0 + Real.negMulLog l1 = Real.negMulLog l0 + Real.negMulLog (1 - l0)
    rw [hl1]
  rw [hS]
  rcases hcases with hpos | hneg
  · have hl0 : l0 = (1 + r) / 2 := by linarith
    rw [hl0]
  · have hl0 : l0 = 1 - (1 + r) / 2 := by linarith
    rw [hl0, binEntNat_symm]

private lemma Sᵥₙ_fin2_ge_of_det_ge (σ : MState (Fin 2)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hdet : (1 - c ^ 2) / 4 ≤ (σ.m.det).re) :
    binEntNat ((1 + c) / 2) ≤ Sᵥₙ σ := by
  let l0 := σ.M.H.eigenvalues 0
  let l1 := σ.M.H.eigenvalues 1
  have htrC : σ.m.trace = (l0 : ℂ) + (l1 : ℂ) := by
    simpa [Fin.sum_univ_two, l0, l1] using σ.M.H.trace_eq_sum_eigenvalues
  have htr1 : l0 + l1 = 1 := by
    have h1 := congrArg Complex.re htrC
    have htr_re : σ.m.trace.re = 1 := (HermitianMat.trace_eq_re_trace σ.M).symm.trans σ.tr
    simp only [htr_re, Complex.add_re, Complex.ofReal_re] at h1
    exact h1.symm
  have hdetC : σ.m.det = (l0 : ℂ) * (l1 : ℂ) := by
    simpa [Fin.prod_univ_two, l0, l1] using σ.M.H.det_eq_prod_eigenvalues
  have hprod : (1 - c ^ 2) / 4 ≤ l0 * l1 := by
    have h1 := congrArg Complex.re hdetC
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h1
    linarith
  have hl1 : l1 = 1 - l0 := by linarith
  rw [hl1] at hprod
  have hsq : (2 * l0 - 1) ^ 2 ≤ c ^ 2 := by linarith
  have habs : |2 * l0 - 1| ≤ c := by
    have h1 : |2 * l0 - 1| ≤ |c| := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hc0] at h1
  have hS : Sᵥₙ σ = binEntNat l0 := by
    rw [Sᵥₙ_eq_sum_negMulLog, Fin.sum_univ_two]
    unfold binEntNat
    change Real.negMulLog l0 + Real.negMulLog l1 = Real.negMulLog l0 + Real.negMulLog (1 - l0)
    rw [hl1]
  rw [hS]
  exact binEntNat_ge_of_abs_le hc0 hc1 habs

/-! ## Section 2: General real X-state `MState` constructor and Bell-diagonal states -/

/-- General real X-state `MState (Fin 2 × Fin 2)` constructor from nonnegativity, unit trace,
and `2 × 2` minor conditions `r₁₄² ≤ a d` and `r₂₃² ≤ b c`. -/
def xStateMState (a b c d r₁₄ r₂₃ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (htr : a + b + c + d = 1)
    (hr₁₄ : r₁₄ ^ 2 ≤ a * d) (hr₂₃ : r₂₃ ^ 2 ≤ b * c) :
    MState (Fin 2 × Fin 2) where
  M := ⟨xStateMat a b c d r₁₄ r₂₃, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [xStateMat, Matrix.conjTranspose_apply]⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    change (xStateMat a b c d r₁₄ r₂₃).PosSemidef
    rw [Matrix.posSemidef_iff_dotProduct_mulVec]
    refine ⟨?_, ?_⟩
    · ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [xStateMat, Matrix.conjTranspose_apply]
    · intro v
      have hquad :
          star v ⬝ᵥ (xStateMat a b c d r₁₄ r₂₃).mulVec v =
            ((a * Complex.normSq (v (0, 0)) + d * Complex.normSq (v (1, 1)) +
                2 * r₁₄ * (star (v (0, 0)) * v (1, 1)).re) +
              (b * Complex.normSq (v (0, 1)) + c * Complex.normSq (v (1, 0)) +
                2 * r₂₃ * (star (v (0, 1)) * v (1, 0)).re) : ℝ) := by
        apply Complex.ext
        · simp [dotProduct, Matrix.mulVec, xStateMat, Fintype.sum_prod_type, Fin.sum_univ_two,
            Complex.normSq_apply]
          ring
        · simp [dotProduct, Matrix.mulVec, xStateMat, Fintype.sum_prod_type, Fin.sum_univ_two]
          ring
      rw [hquad]
      have hblock : ∀ (x y r : ℝ) (z w : ℂ),
          0 ≤ x → 0 ≤ y → r ^ 2 ≤ x * y →
          0 ≤ x * Complex.normSq z + y * Complex.normSq w + 2 * r * (star z * w).re := by
        intro x y r z w hx hy hr
        have hcs : ((star z * w).re) ^ 2 ≤ Complex.normSq z * Complex.normSq w := by
          have h1 : ((starRingEnd ℂ) z * w).re ^ 2 + ((starRingEnd ℂ) z * w).im ^ 2 =
              Complex.normSq z * Complex.normSq w := by
            have h := Complex.normSq_apply ((starRingEnd ℂ) z * w)
            rw [Complex.normSq_mul, Complex.normSq_conj] at h
            nlinarith
          simp only [Complex.star_def]
          nlinarith [sq_nonneg ((starRingEnd ℂ) z * w).im]
        have hcross : (r * (star z * w).re) ^ 2 ≤
            (x * Complex.normSq z) * (y * Complex.normSq w) := by
          calc (r * (star z * w).re) ^ 2
              = r ^ 2 * ((star z * w).re) ^ 2 := by ring
            _ ≤ (x * y) * (Complex.normSq z * Complex.normSq w) :=
                mul_le_mul hr hcs (sq_nonneg _) (mul_nonneg hx hy)
            _ = (x * Complex.normSq z) * (y * Complex.normSq w) := by ring
        have h1 : 0 ≤ x * Complex.normSq z := mul_nonneg hx (Complex.normSq_nonneg z)
        have h2 : 0 ≤ y * Complex.normSq w := mul_nonneg hy (Complex.normSq_nonneg w)
        have hsum_sq : (2 * (r * (star z * w).re)) ^ 2 ≤
            (x * Complex.normSq z + y * Complex.normSq w) ^ 2 := by
          nlinarith [sq_nonneg (x * Complex.normSq z - y * Complex.normSq w)]
        have habs : |2 * (r * (star z * w).re)| ≤ x * Complex.normSq z + y * Complex.normSq w := by
          have h := sq_le_sq.mp hsum_sq
          rwa [abs_of_nonneg (add_nonneg h1 h2)] at h
        linarith [(abs_le.mp habs).1]
      exact Complex.le_def.mpr ⟨by
        simpa using add_nonneg (hblock a d r₁₄ (v (0, 0)) (v (1, 1)) ha hd hr₁₄)
          (hblock b c r₂₃ (v (0, 1)) (v (1, 0)) hb hc hr₂₃), by simp⟩
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (xStateMat a b c d r₁₄ r₂₃).trace.re = 1
    simp [Matrix.trace, Matrix.diag, xStateMat, Fintype.sum_prod_type, Fin.sum_univ_two]
    linarith

@[simp]
theorem xStateMState_m (a b c d r₁₄ r₂₃ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (htr : a + b + c + d = 1) (hr₁₄ : r₁₄ ^ 2 ≤ a * d) (hr₂₃ : r₂₃ ^ 2 ≤ b * c) :
    (xStateMState a b c d r₁₄ r₂₃ ha hb hc hd htr hr₁₄ hr₂₃).m =
      xStateMat a b c d r₁₄ r₂₃ := rfl

/-- The constant `1 / √2` used in Bell and Pauli-eigenbasis unitaries. -/
def invSqrt2 : ℝ := (Real.sqrt 2)⁻¹

private lemma invSqrt2_mul_self : invSqrt2 * invSqrt2 = 1 / 2 := by
  unfold invSqrt2
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

/-- Underlying `4 × 4` Bell-basis matrix. -/
def bellBasisMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q =>
    match p, q with
    | (0, 0), (0, 0) => (invSqrt2 : ℂ)
    | (1, 1), (0, 0) => (invSqrt2 : ℂ)
    | (0, 0), (0, 1) => (invSqrt2 : ℂ)
    | (1, 1), (0, 1) => -(invSqrt2 : ℂ)
    | (0, 1), (1, 0) => (invSqrt2 : ℂ)
    | (1, 0), (1, 0) => (invSqrt2 : ℂ)
    | (0, 1), (1, 1) => (invSqrt2 : ℂ)
    | (1, 0), (1, 1) => -(invSqrt2 : ℂ)
    | _, _ => 0

/-- The `4 × 4` Bell-basis unitary `U_Bell` whose columns are `|Φ⁺⟩, |Φ⁻⟩, |Ψ⁺⟩, |Ψ⁻⟩`. -/
def bellBasisUnitary : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  ⟨bellBasisMat, by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp only [bellBasisMat, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.one_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, Complex.star_def,
        map_zero, mul_zero, zero_mul, add_zero, zero_add,
        Prod.mk.injEq, and_self, ↓reduceIte] <;>
      apply Complex.ext <;>
      simp [invSqrt2_mul_self] <;>
      norm_num⟩

/-- The Bell-diagonal state `(1/4)(I ⊗ I + c₁ σ₁ ⊗ σ₁ + c₂ σ₂ ⊗ σ₂ + c₃ σ₃ ⊗ σ₃)` constructed
by conjugating its Bell-basis eigenvalue distribution by `bellBasisUnitary`. -/
def bellDiagProb (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    ProbDistribution (Fin 2 × Fin 2) :=
  ProbDistribution.mk'
    (fun q => match q with
      | (0, 0) => (1 + c₁ - c₂ + c₃) / 4
      | (0, 1) => (1 - c₁ + c₂ + c₃) / 4
      | (1, 0) => (1 + c₁ + c₂ - c₃) / 4
      | (1, 1) => (1 - c₁ - c₂ - c₃) / 4)
    (fun q => by rcases q with ⟨a, b⟩; fin_cases a <;> fin_cases b <;> assumption)
    (by simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring)

/-- Two-qubit Bell-diagonal mixed state `ρ(c₁, c₂, c₃)`. -/
def bellDiagState (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    MState (Fin 2 × Fin 2) :=
  (MState.ofClassical (bellDiagProb c₁ c₂ c₃ h0 h1 h2 h3)).uConj bellBasisUnitary

/-- Explicit X-state matrix entries of `bellDiagState c₁ c₂ c₃`. -/
theorem bellDiagState_m (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3).m =
      xStateMat ((1 + c₃) / 4) ((1 - c₃) / 4) ((1 - c₃) / 4) ((1 + c₃) / 4)
        ((c₁ - c₂) / 4) ((c₁ + c₂) / 4) := by
  let d0 : ℂ := (((1 + c₁ - c₂ + c₃) / 4 : ℝ) : ℂ)
  let d1 : ℂ := (((1 - c₁ + c₂ + c₃) / 4 : ℝ) : ℂ)
  let d2 : ℂ := (((1 + c₁ + c₂ - c₃) / 4 : ℝ) : ℂ)
  let d3 : ℂ := (((1 - c₁ - c₂ - c₃) / 4 : ℝ) : ℂ)
  have hdiag : ∀ p q : Fin 2 × Fin 2,
      (MState.ofClassical (bellDiagProb c₁ c₂ c₃ h0 h1 h2 h3)).m p q =
        if p = q then
          match p with | (0, 0) => d0 | (0, 1) => d1 | (1, 0) => d2 | (1, 1) => d3
        else 0 := by
    intro ⟨a, b⟩ ⟨a', b'⟩
    rw [ofClassical_m_apply]
    fin_cases a <;> fin_cases b <;> fin_cases a' <;> fin_cases b' <;> rfl
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  change (bellBasisMat * (MState.ofClassical (bellDiagProb c₁ c₂ c₃ h0 h1 h2 h3)).m *
    bellBasisMatᴴ) (a₁, b₁) (a₂, b₂) = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type, Fin.sum_univ_two,
    hdiag]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    simp only [bellBasisMat, xStateMat, Complex.star_def,
      map_zero, mul_zero, zero_mul, add_zero, zero_add, ↓reduceIte, Prod.mk.injEq, Fin.reduceEq,
      and_self, and_false, false_and] <;>
    · dsimp only [d0, d1, d2, d3]
      apply Complex.ext <;>
        simp [mul_assoc]
      nlinarith [invSqrt2_mul_self]

/-- Both single-qubit reduced states of any Bell-diagonal state are maximally mixed. -/
theorem bellDiagState_marginals (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3).traceRight = MState.uniform ∧
      (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3).traceLeft = MState.uniform := by
  have hm := bellDiagState_m c₁ c₂ c₃ h0 h1 h2 h3
  constructor
  · apply MState.ext_m
    ext a₁ a₂
    change ∑ b : Fin 2, (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3).m (a₁, b) (a₂, b) =
      (MState.uniform : MState (Fin 2)).m a₁ a₂
    rw [hm, uniform_fin2_m_apply]
    fin_cases a₁ <;> fin_cases a₂ <;> apply Complex.ext <;>
      simp [xStateMat, Fin.sum_univ_two] <;> ring
  · apply MState.ext_m
    ext b₁ b₂
    change ∑ a : Fin 2, (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3).m (a, b₁) (a, b₂) =
      (MState.uniform : MState (Fin 2)).m b₁ b₂
    rw [hm, uniform_fin2_m_apply]
    fin_cases b₁ <;> fin_cases b₂ <;> apply Complex.ext <;>
      simp [xStateMat, Fin.sum_univ_two] <;> ring

/-- Exact von Neumann entropy and mutual information of a Bell-diagonal state. -/
theorem bellDiagState_entropy_and_mutualInfo (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    Sᵥₙ (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) =
        Real.negMulLog ((1 + c₁ - c₂ + c₃) / 4) +
        Real.negMulLog ((1 - c₁ + c₂ + c₃) / 4) +
        Real.negMulLog ((1 + c₁ + c₂ - c₃) / 4) +
        Real.negMulLog ((1 - c₁ - c₂ - c₃) / 4) ∧
      qMutualInfo (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) =
        2 * Real.log 2 -
          (Real.negMulLog ((1 + c₁ - c₂ + c₃) / 4) +
            Real.negMulLog ((1 - c₁ + c₂ + c₃) / 4) +
            Real.negMulLog ((1 + c₁ + c₂ - c₃) / 4) +
            Real.negMulLog ((1 - c₁ - c₂ - c₃) / 4)) := by
  have hS : Sᵥₙ (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) =
      Real.negMulLog ((1 + c₁ - c₂ + c₃) / 4) +
      Real.negMulLog ((1 - c₁ + c₂ + c₃) / 4) +
      Real.negMulLog ((1 + c₁ + c₂ - c₃) / 4) +
      Real.negMulLog ((1 - c₁ - c₂ - c₃) / 4) := by
    unfold bellDiagState
    rw [Sᵥₙ_uConj_eq, Sᵥₙ_ofClassical]
    simp only [Hₛ, H₁, Fintype.sum_prod_type, Fin.sum_univ_two]
    change Real.negMulLog ((1 + c₁ - c₂ + c₃) / 4) + Real.negMulLog ((1 - c₁ + c₂ + c₃) / 4) +
      (Real.negMulLog ((1 + c₁ + c₂ - c₃) / 4) + Real.negMulLog ((1 - c₁ - c₂ - c₃) / 4)) = _
    ring
  refine ⟨hS, ?_⟩
  obtain ⟨hR, hL⟩ := bellDiagState_marginals c₁ c₂ c₃ h0 h1 h2 h3
  unfold qMutualInfo
  rw [hR, hL, Sᵥₙ_uniform_fin2, hS]
  ring

/-! ## Section 3: Exact Luo (2008) classical correlation and quantum discord -/

private def hadamardU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨![![(invSqrt2 : ℂ), (invSqrt2 : ℂ)], ![(invSqrt2 : ℂ), -(invSqrt2 : ℂ)]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hs := invSqrt2_mul_self
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      linarith [hs]⟩

private def yBasisU : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨![![(invSqrt2 : ℂ), (invSqrt2 : ℂ)], ![(invSqrt2 : ℂ) * Complex.I, -(invSqrt2 : ℂ) * Complex.I]], by
    rw [Matrix.mem_unitaryGroup_iff, Matrix.star_eq_conjTranspose]
    have hs := invSqrt2_mul_self
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two] <;>
      linarith [hs]⟩

private lemma bellDiag_postState_det_ge (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4)
    {n : ℕ+} (Λ : POVM (Fin n) (Fin 2)) (x : Fin n)
    (hpx : (povmOutcomeProb (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) Λ x : ℝ) ≠ 0) :
    let c := max |c₁| (max |c₂| |c₃|)
    (1 - c ^ 2) / 4 ≤ ((postState (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) Λ x).m.det).re := by
  dsimp only
  set ρ := bellDiagState c₁ c₂ c₃ h0 h1 h2 h3
  set E := Λ.mats x
  set p := (povmOutcomeProb ρ Λ x : ℝ)
  have hE_psd : E.mat.PosSemidef := HermitianMat.zero_le_iff.mp (Λ.nonneg x)
  have hE_H : E.mat.IsHermitian := hE_psd.1
  -- Extract Bloch coordinates of the 2x2 PSD effect E
  have h00_im : (E.mat 0 0).im = 0 := by
    have h := congrFun (congrFun hE_H 0) 0
    have him := congrArg Complex.im h
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
    linarith
  have h11_im : (E.mat 1 1).im = 0 := by
    have h := congrFun (congrFun hE_H 1) 1
    have him := congrArg Complex.im h
    simp only [Matrix.conjTranspose_apply, Complex.star_def, Complex.conj_im] at him
    linarith
  have h10_eq : E.mat 1 0 = star (E.mat 0 1) := by
    have h := congrFun (congrFun hE_H 1) 0
    simpa only [Matrix.conjTranspose_apply] using h.symm
  have hdetE_nn : 0 ≤ (E.mat 0 0).re * (E.mat 1 1).re -
      ((E.mat 0 1).re ^ 2 + (E.mat 0 1).im ^ 2) := by
    have hdet_nn : 0 ≤ (E.mat.det).re := by
      have hprod := hE_psd.1.det_eq_prod_eigenvalues
      rw [hprod, Fin.prod_univ_two]
      have h0 := hE_psd.eigenvalues_nonneg 0
      have h1 := hE_psd.eigenvalues_nonneg 1
      simpa using mul_nonneg h0 h1
    have hdet_val : (E.mat.det).re =
        (E.mat 0 0).re * (E.mat 1 1).re - ((E.mat 0 1).re ^ 2 + (E.mat 0 1).im ^ 2) := by
      simp only [Matrix.det_fin_two, h10_eq, Complex.sub_re, Complex.mul_re,
        h00_im, h11_im, mul_zero, sub_zero, Complex.star_def, Complex.conj_re, Complex.conj_im]
      ring
    linarith
  let e00 := (E.mat 0 0).re
  let e11 := (E.mat 1 1).re
  let u := (E.mat 0 1).re
  let v := (E.mat 0 1).im
  let t := e00 + e11
  let x1 := 2 * u
  let x2 := -2 * v
  let x3 := e00 - e11
  have hbloch : x1 ^ 2 + x2 ^ 2 + x3 ^ 2 ≤ t ^ 2 := by
    dsimp only [t, x1, x2, x3, e00, e11, u, v]
    nlinarith [hdetE_nn]
  have hp_eq : p = t / 2 := by
    have htrL : ρ.traceLeft = MState.uniform := (bellDiagState_marginals c₁ c₂ c₃ h0 h1 h2 h3).2
    change (⟪E, ρ.traceLeft.M⟫ : ℝ) = t / 2
    rw [htrL, HermitianMat.inner_eq_re_trace]
    change (E.mat * (MState.uniform : MState (Fin 2)).m).trace.re = t / 2
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two, uniform_fin2_m_apply]
    simp [t, e00, e11]
    ring
  have hp_pos : 0 < p := lt_of_le_of_ne (povmOutcomeProb ρ Λ x).zero_le (Ne.symm hpx)
  have ht_pos : 0 < t := by linarith
  -- Compute entries of unnormPostMat ρ E directly
  have hunnorm : ∀ a₁ a₂ : Fin 2,
      unnormPostMat ρ E a₁ a₂ =
        ∑ b₁ : Fin 2, ∑ b₂ : Fin 2, (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3).m (a₁, b₁) (a₂, b₂) * E.mat b₂ b₁ :=
    fun a₁ a₂ => unnormPostMat_apply ρ E a₁ a₂
  have hm := bellDiagState_m c₁ c₂ c₃ h0 h1 h2 h3
  have hpost_m : (postState ρ Λ x).m = (p⁻¹ : ℝ) • unnormPostMat ρ E := by
    unfold postState
    split_ifs with h0'
    · exact absurd h0' hpx
    · rfl
  have h00_post : (unnormPostMat ρ E 0 0).re = (t + c₃ * x3) / 4 ∧
      (unnormPostMat ρ E 0 0).im = 0 := by
    rw [hunnorm, hm]
    simp [Fin.sum_univ_two, xStateMat, t, x3, e00, e11]
    ring
  have h11_post : (unnormPostMat ρ E 1 1).re = (t - c₃ * x3) / 4 ∧
      (unnormPostMat ρ E 1 1).im = 0 := by
    rw [hunnorm, hm]
    simp [Fin.sum_univ_two, xStateMat, t, x3, e00, e11]
    ring
  have h01_post : (unnormPostMat ρ E 0 1).re = (c₁ * x1) / 4 ∧
      (unnormPostMat ρ E 0 1).im = -(c₂ * x2) / 4 := by
    rw [hunnorm, hm]
    simp only [Fin.sum_univ_two, xStateMat, h10_eq, zero_mul, add_zero, zero_add,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    dsimp only [x1, x2, u, v]
    constructor <;> ring
  have h10_post : (unnormPostMat ρ E 1 0).re = (c₁ * x1) / 4 ∧
      (unnormPostMat ρ E 1 0).im = (c₂ * x2) / 4 := by
    rw [hunnorm, hm]
    simp only [Fin.sum_univ_two, xStateMat, h10_eq, zero_mul, add_zero, zero_add,
      Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im]
    dsimp only [x1, x2, u, v]
    constructor <;> ring
  -- Now evaluate det((postState ρ Λ x).m).re = (t² - (c₁² x₁² + c₂² x₂² + c₃² x₃²)) / (4 t²)
  have hdet_post : ((postState ρ Λ x).m.det).re =
      (t ^ 2 - (c₁ ^ 2 * x1 ^ 2 + c₂ ^ 2 * x2 ^ 2 + c₃ ^ 2 * x3 ^ 2)) / (4 * t ^ 2) := by
    rw [hpost_m, Matrix.det_fin_two]
    simp only [Matrix.smul_apply, Complex.real_smul, Complex.sub_re, Complex.mul_re, Complex.mul_im,
      Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
    rw [h00_post.1, h00_post.2, h11_post.1, h11_post.2,
      h01_post.1, h01_post.2, h10_post.1, h10_post.2, hp_eq]
    field_simp [ht_pos.ne']
    ring
  rw [hdet_post]
  set c := max |c₁| (max |c₂| |c₃|)
  have hc1_le : c₁ ^ 2 ≤ c ^ 2 := by
    have h : |c₁| ≤ c := le_max_left _ _
    have h2 : |c₁| ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs] using h2
  have hc2_le : c₂ ^ 2 ≤ c ^ 2 := by
    have h : |c₂| ≤ c := le_trans (le_max_left _ _) (le_max_right _ _)
    have h2 : |c₂| ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs] using h2
  have hc3_le : c₃ ^ 2 ≤ c ^ 2 := by
    have h : |c₃| ≤ c := le_trans (le_max_right _ _) (le_max_right _ _)
    have h2 : |c₃| ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ (abs_nonneg _) h 2
    simpa [sq_abs] using h2
  have hbound : c₁ ^ 2 * x1 ^ 2 + c₂ ^ 2 * x2 ^ 2 + c₃ ^ 2 * x3 ^ 2 ≤ c ^ 2 * t ^ 2 := by
    calc c₁ ^ 2 * x1 ^ 2 + c₂ ^ 2 * x2 ^ 2 + c₃ ^ 2 * x3 ^ 2
        ≤ c ^ 2 * x1 ^ 2 + c ^ 2 * x2 ^ 2 + c ^ 2 * x3 ^ 2 := by
          nlinarith [sq_nonneg x1, sq_nonneg x2, sq_nonneg x3]
      _ = c ^ 2 * (x1 ^ 2 + x2 ^ 2 + x3 ^ 2) := by ring
      _ ≤ c ^ 2 * t ^ 2 := mul_le_mul_of_nonneg_left hbloch (sq_nonneg c)
  have ht2_pos : 0 < 4 * t ^ 2 := by positivity
  rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 4) ht2_pos]
  nlinarith

private lemma bellDiag_pauli_basis_holevo (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    qMutualInfo (qcState (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) (basisPOVM (1 : Matrix.unitaryGroup (Fin 2) ℂ))) =
        Real.log 2 - binEntNat ((1 + |c₃|) / 2) ∧
      qMutualInfo (qcState (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) (basisPOVM hadamardU)) =
        Real.log 2 - binEntNat ((1 + |c₁|) / 2) ∧
      qMutualInfo (qcState (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) (basisPOVM yBasisU)) =
        Real.log 2 - binEntNat ((1 + |c₂|) / 2) := by
  set ρ := bellDiagState c₁ c₂ c₃ h0 h1 h2 h3
  have hm : ρ.m =
      xStateMat ((1 + c₃) / 4) ((1 - c₃) / 4) ((1 - c₃) / 4) ((1 + c₃) / 4)
        ((c₁ - c₂) / 4) ((c₁ + c₂) / 4) := bellDiagState_m c₁ c₂ c₃ h0 h1 h2 h3
  have hmarg := bellDiagState_marginals c₁ c₂ c₃ h0 h1 h2 h3
  have hs := invSqrt2_mul_self
  have hprob_half : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (x : Fin 2),
      (povmOutcomeProb ρ (basisPOVM U) x : ℝ) = 1 / 2 := by
    intro U x
    change (⟪basisEffect U x, ρ.traceLeft.M⟫ : ℝ) = 1 / 2
    rw [hmarg.2, HermitianMat.inner_eq_re_trace]
    change ((basisEffect U x).mat * (MState.uniform : MState (Fin 2)).m).trace.re = 1 / 2
    have htrE : (basisEffect U x).mat.trace = 1 := by
      change (U.val * Matrix.single x x (1 : ℂ) * U.valᴴ).trace = 1
      rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
      have hU : U.valᴴ * U.val = 1 := by
        simpa [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.property
      rw [← Matrix.mul_assoc U.valᴴ, hU, Matrix.one_mul]
      simp [Matrix.trace, Matrix.diag, Matrix.single_apply]
    have hunif : (MState.uniform : MState (Fin 2)).m = ((1 / 2 : ℝ) : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
      ext i j; rw [uniform_fin2_m_apply]; fin_cases i <;> fin_cases j <;> simp
    rw [hunif, Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul, htrE]
    simp
  have hpost_two : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (x : Fin 2),
      (postState ρ (basisPOVM U) x).m = (2 : ℝ) • unnormPostMat ρ (basisEffect U x) := by
    intro U x
    have hpx : (povmOutcomeProb ρ (basisPOVM U) x : ℝ) ≠ 0 := by
      rw [hprob_half]; norm_num
    have hinv : ((povmOutcomeProb ρ (basisPOVM U) x : ℝ)⁻¹ : ℝ) = 2 := by
      rw [hprob_half]; norm_num
    unfold postState
    split_ifs with h0'
    · exact absurd h0' hpx
    · change ((povmOutcomeProb ρ (basisPOVM U) x : ℝ)⁻¹ : ℝ) • unnormPostMat ρ (basisEffect U x) = _
      rw [hinv]
  have hgoal : ∀ (U : Matrix.unitaryGroup (Fin 2) ℂ) (r : ℝ),
      (∀ x : Fin 2, ((postState ρ (basisPOVM U) x).m.det).re = (1 - r ^ 2) / 4) →
      qMutualInfo (qcState ρ (basisPOVM U)) = Real.log 2 - binEntNat ((1 + r) / 2) := by
    intro U r hdet
    rw [qMutualInfo_qcState_eq_povmHolevo]
    unfold povmHolevo
    rw [hmarg.1, Sᵥₙ_uniform_fin2, Fin.sum_univ_two, hprob_half U 0, hprob_half U 1,
      Sᵥₙ_fin2_eq_binEntNat _ (hdet 0), Sᵥₙ_fin2_eq_binEntNat _ (hdet 1)]
    ring
  refine ⟨hgoal 1 |c₃| ?_,
    hgoal hadamardU |c₁| ?_,
    hgoal yBasisU |c₂| ?_⟩
  · intro x
    have hE : ∀ i j : Fin 2,
        (basisEffect (1 : Matrix.unitaryGroup (Fin 2) ℂ) x).mat i j =
          if i = x ∧ j = x then 1 else 0 := by
      intro i j
      change (((1 : Matrix (Fin 2) (Fin 2) ℂ) * Matrix.single x x (1 : ℂ) *
        (1 : Matrix (Fin 2) (Fin 2) ℂ)ᴴ) : Matrix (Fin 2) (Fin 2) ℂ) i j = _
      rw [Matrix.conjTranspose_one, Matrix.one_mul, Matrix.mul_one, Matrix.single_apply]
      fin_cases x <;> fin_cases i <;> fin_cases j <;> simp
    rw [hpost_two, Matrix.det_fin_two]
    simp_rw [Matrix.smul_apply, unnormPostMat_apply, hm, hE]
    fin_cases x <;>
      · simp [xStateMat, Fin.sum_univ_two, sq_abs]
        ring
  · intro x
    have hE : ∀ i j : Fin 2,
        (basisEffect hadamardU x).mat i j =
          (![![((1 / 2 : ℝ) : ℂ), (if x = 0 then ((1 / 2 : ℝ) : ℂ) else -((1 / 2 : ℝ) : ℂ))],
            ![(if x = 0 then ((1 / 2 : ℝ) : ℂ) else -((1 / 2 : ℝ) : ℂ)), ((1 / 2 : ℝ) : ℂ)]] :
            Matrix (Fin 2) (Fin 2) ℂ) i j := by
      intro i j
      change (hadamardU.val * Matrix.single x x (1 : ℂ) * hadamardU.valᴴ) i j = _
      fin_cases x <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [hadamardU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
          Fin.sum_univ_two] <;>
        linarith [hs]
    rw [hpost_two, Matrix.det_fin_two]
    simp_rw [Matrix.smul_apply, unnormPostMat_apply, hm, hE]
    fin_cases x <;>
      · simp [xStateMat, Fin.sum_univ_two, sq_abs]
        ring
  · intro x
    have hE : ∀ i j : Fin 2,
        (basisEffect yBasisU x).mat i j =
          (![![((1 / 2 : ℝ) : ℂ), (if x = 0 then -((1 / 2 : ℝ) : ℂ) * Complex.I else ((1 / 2 : ℝ) : ℂ) * Complex.I)],
            ![(if x = 0 then ((1 / 2 : ℝ) : ℂ) * Complex.I else -((1 / 2 : ℝ) : ℂ) * Complex.I), ((1 / 2 : ℝ) : ℂ)]] :
            Matrix (Fin 2) (Fin 2) ℂ) i j := by
      intro i j
      change (yBasisU.val * Matrix.single x x (1 : ℂ) * yBasisU.valᴴ) i j = _
      fin_cases x <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
        simp [yBasisU, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply,
          Fin.sum_univ_two] <;>
        linarith [hs]
    rw [hpost_two, Matrix.det_fin_two]
    simp_rw [Matrix.smul_apply, unnormPostMat_apply, hm, hE]
    fin_cases x <;>
      · simp [xStateMat, Fin.sum_univ_two, sq_abs]
        ring

/-- Exact Luo (2008) classical correlation for every two-qubit Bell-diagonal state:
`J(ρ) = log 2 - h₂((1 + c) / 2)` where `c = max(|c₁|, |c₂|, |c₃|)`. -/
theorem bellDiag_classicalCorr (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    classicalCorr (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) =
      Real.log 2 - binEntNat ((1 + max |c₁| (max |c₂| |c₃|)) / 2) := by
  set ρ := bellDiagState c₁ c₂ c₃ h0 h1 h2 h3
  set c := max |c₁| (max |c₂| |c₃|)
  have hc0 : 0 ≤ c := le_trans (abs_nonneg c₁) (le_max_left _ _)
  have hc1 : c ≤ 1 := by
    have h1' : |c₁| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h2' : |c₂| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h3' : |c₃| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    exact max_le h1' (max_le h2' h3')
  have hmarg := bellDiagState_marginals c₁ c₂ c₃ h0 h1 h2 h3
  apply le_antisymm
  · -- Upper bound over every finite-outcome POVM
    unfold classicalCorr
    refine ciSup_le fun n => ?_
    have : Nonempty (POVM (Fin n) (Fin 2)) :=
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
    refine ciSup_le fun Λ => ?_
    rw [qMutualInfo_qcState_eq_povmHolevo]
    unfold povmHolevo
    rw [hmarg.1, Sᵥₙ_uniform_fin2]
    have hsum_ge :
        binEntNat ((1 + c) / 2) ≤
          ∑ x : Fin n, (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x) := by
      have hterm : ∀ x : Fin n,
          (povmOutcomeProb ρ Λ x : ℝ) * binEntNat ((1 + c) / 2) ≤
            (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x) := by
        intro x
        by_cases hpx : (povmOutcomeProb ρ Λ x : ℝ) = 0
        · simp [hpx]
        · exact mul_le_mul_of_nonneg_left
            (Sᵥₙ_fin2_ge_of_det_ge _ hc0 hc1
              (bellDiag_postState_det_ge c₁ c₂ c₃ h0 h1 h2 h3 Λ x hpx))
            (povmOutcomeProb ρ Λ x).zero_le
      calc binEntNat ((1 + c) / 2)
          = (∑ x : Fin n, (povmOutcomeProb ρ Λ x : ℝ)) * binEntNat ((1 + c) / 2) := by
            rw [(povmOutcomeProb ρ Λ).normalized, one_mul]
        _ = ∑ x : Fin n, (povmOutcomeProb ρ Λ x : ℝ) * binEntNat ((1 + c) / 2) :=
            Finset.sum_mul _ _ _
        _ ≤ ∑ x : Fin n, (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x) :=
            Finset.sum_le_sum fun x _ => hterm x
    linarith
  · -- Lower bound attained by one of the three Pauli eigenbases
    obtain ⟨hZ, hX, hY⟩ := bellDiag_pauli_basis_holevo c₁ c₂ c₃ h0 h1 h2 h3
    have hleZ := qMutualInfo_qcState_le_classicalCorr ρ (basisPOVM (1 : Matrix.unitaryGroup (Fin 2) ℂ))
    have hleX := qMutualInfo_qcState_le_classicalCorr ρ (basisPOVM hadamardU)
    have hleY := qMutualInfo_qcState_le_classicalCorr ρ (basisPOVM yBasisU)
    rw [hZ] at hleZ
    rw [hX] at hleX
    rw [hY] at hleY
    rcases max_choice |c₁| (max |c₂| |c₃|) with h1eq | h23eq
    · rwa [show c = |c₁| from h1eq]
    · rcases max_choice |c₂| |c₃| with h2eq | h3eq
      · rwa [show c = |c₂| from h23eq.trans h2eq]
      · rwa [show c = |c₃| from h23eq.trans h3eq]

/-- Exact Luo (2008) quantum discord for every two-qubit Bell-diagonal state (in nats). -/
theorem bellDiag_quantumDiscord (c₁ c₂ c₃ : ℝ)
    (h0 : 0 ≤ (1 + c₁ - c₂ + c₃) / 4) (h1 : 0 ≤ (1 - c₁ + c₂ + c₃) / 4)
    (h2 : 0 ≤ (1 + c₁ + c₂ - c₃) / 4) (h3 : 0 ≤ (1 - c₁ - c₂ - c₃) / 4) :
    quantumDiscord (bellDiagState c₁ c₂ c₃ h0 h1 h2 h3) =
      Real.log 2 + binEntNat ((1 + max |c₁| (max |c₂| |c₃|)) / 2) -
        (Real.negMulLog ((1 + c₁ - c₂ + c₃) / 4) +
          Real.negMulLog ((1 - c₁ + c₂ + c₃) / 4) +
          Real.negMulLog ((1 + c₁ + c₂ - c₃) / 4) +
          Real.negMulLog ((1 - c₁ - c₂ - c₃) / 4)) := by
  unfold quantumDiscord
  rw [(bellDiagState_entropy_and_mutualInfo c₁ c₂ c₃ h0 h1 h2 h3).2,
    bellDiag_classicalCorr c₁ c₂ c₃ h0 h1 h2 h3]
  ring

/-! ## Section 4: Repaired dephasing Werner-state discord (`c001`, repair `s003`) -/

/-- The dephased Werner state `ℰ_deph(γ)(ρ_W(α))` realized as a Bell-diagonal `MState`
with `c₁ = c₂ = -α(1 - γ)` and `c₃ = -α`. -/
def dephasedWernerState (α γ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : MState (Fin 2 × Fin 2) :=
  bellDiagState (-α * (1 - γ)) (-α * (1 - γ)) (-α)
    (by linarith) (by linarith) (by nlinarith) (by nlinarith)

/-- The matrix of `dephasedWernerState α γ` coincides with `indepChannel (dephK γ) (wernerXMat α)`. -/
theorem dephasedWernerState_m_eq_channel {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    (dephasedWernerState α γ hα₀ hα₁ hγ₀ hγ₁).m =
      indepChannel (dephK γ) (wernerXMat α) := by
  rw [dephasing_werner_evolution hγ₀ hγ₁, dephasedWernerState, bellDiagState_m]
  congr 1 <;> ring

/-- Repaired dephasing discord formula (`s003`, repairing erratum `e002`):
for every `0 ≤ α ≤ 1` and `0 ≤ γ ≤ 1`,
`D_bit(ρ) = [F(a + b) + F(a - b)] / 4 - F(a) / 2` with `F(x) = x log₂ x`,
**`a = 1 + α`** (fixing the paper's misprinted `a = 1 - α`), and `b = 2 α (1 - γ)`. -/
theorem dephasedWerner_D_bit_repaired {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    let a := 1 + α
    let b := 2 * α * (1 - γ)
    quantumDiscord (dephasedWernerState α γ hα₀ hα₁ hγ₀ hγ₁) =
        ((a + b) * Real.log (a + b) + (a - b) * Real.log (a - b)) / 4 -
          (a * Real.log a) / 2 ∧
      D_bit (dephasedWernerState α γ hα₀ hα₁ hγ₀ hγ₁) =
        (bitMulLog (a + b) + bitMulLog (a - b)) / 4 - bitMulLog a / 2 := by
  dsimp only
  have hmax : max |-α * (1 - γ)| (max |-α * (1 - γ)| |-α|) = α := by
    have h1 : |-α * (1 - γ)| = α * (1 - γ) := by
      rw [neg_mul, abs_neg, abs_of_nonneg (mul_nonneg hα₀ (by linarith))]
    have h2 : |-α| = α := by rw [abs_neg, abs_of_nonneg hα₀]
    have hle : α * (1 - γ) ≤ α := by nlinarith
    rw [h1, h2, max_eq_right hle, max_eq_right hle]
  have hD_nat :
      quantumDiscord (dephasedWernerState α γ hα₀ hα₁ hγ₀ hγ₁) =
        ((1 + α + 2 * α * (1 - γ)) * Real.log (1 + α + 2 * α * (1 - γ)) +
          (1 + α - 2 * α * (1 - γ)) * Real.log (1 + α - 2 * α * (1 - γ))) / 4 -
        ((1 + α) * Real.log (1 + α)) / 2 := by
    unfold dephasedWernerState
    rw [bellDiag_quantumDiscord, hmax]
    have hsimp1 : (1 + -α * (1 - γ) - -α * (1 - γ) + -α) / 4 = (1 - α) / 4 := by ring
    have hsimp2 : (1 - -α * (1 - γ) + -α * (1 - γ) + -α) / 4 = (1 - α) / 4 := by ring
    have hsimp3 : (1 + -α * (1 - γ) + -α * (1 - γ) - -α) / 4 =
        (1 + α - 2 * α * (1 - γ)) / 4 := by ring
    have hsimp4 : (1 - -α * (1 - γ) - -α * (1 - γ) - -α) / 4 =
        (1 + α + 2 * α * (1 - γ)) / 4 := by ring
    have hsimp5 : 1 - (1 + α) / 2 = (1 - α) / 2 := by ring
    rw [hsimp1, hsimp2, hsimp3, hsimp4]
    unfold binEntNat
    rw [hsimp5]
    -- Use scaling identity: negMulLog (x / k) = (negMulLog x + x log k) / k for k > 0
    have hscale : ∀ x k : ℝ, 0 ≤ x → 0 < k →
        Real.negMulLog (x / k) = -(x * Real.log x) / k + (x / k) * Real.log k := by
      intro x k hx hk
      unfold Real.negMulLog
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        rw [Real.log_div hxpos.ne' hk.ne']
        ring
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hscale (1 + α) 2 (by linarith) (by norm_num),
      hscale (1 - α) 2 (by linarith) (by norm_num),
      hscale (1 - α) 4 (by linarith) (by norm_num),
      hscale (1 + α - 2 * α * (1 - γ)) 4 (by nlinarith) (by norm_num),
      hscale (1 + α + 2 * α * (1 - γ)) 4 (by nlinarith) (by norm_num),
      hlog4]
    ring
  refine ⟨hD_nat, ?_⟩
  unfold D_bit bitMulLog Real.negMulLog
  rw [hD_nat]
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  field_simp [hlog2]

/-- Complete positivity characterization for the dephased Werner state (repairing `e001`):
quantum discord is strictly positive if and only if `0 < α` and `γ < 1`.
In particular, it vanishes identically at `α = 0` (`e001`), and for every `0 < α ≤ 1`
it remains strictly positive at all finite times `γ < 1` and vanishes only at `γ = 1`. -/
theorem dephasedWerner_quantumDiscord_pos_iff {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    0 < quantumDiscord (dephasedWernerState α γ hα₀ hα₁ hγ₀ hγ₁) ↔ 0 < α ∧ γ < 1 := by
  have hform := (dephasedWerner_D_bit_repaired hα₀ hα₁ hγ₀ hγ₁).1
  rw [hform]
  set a := 1 + α
  set b := 2 * α * (1 - γ)
  constructor
  · intro hpos
    by_contra hnot
    have hb0 : b = 0 := by
      dsimp only [b]
      by_cases hα : α = 0
      · simp [hα]
      · have hαp : 0 < α := lt_of_le_of_ne hα₀ (Ne.symm hα)
        have hγ : γ = 1 := le_antisymm hγ₁ (not_lt.mp (fun hlt => hnot ⟨hαp, hlt⟩))
        simp [hγ]
    rw [hb0] at hpos
    simp only [add_zero, sub_zero] at hpos
    linarith
  · rintro ⟨hαp, hγlt⟩
    have hbpos : 0 < b := by dsimp only [b]; nlinarith
    have hmem1 : a + b ∈ Set.Ici (0 : ℝ) := by simp; dsimp only [a, b]; nlinarith
    have hmem2 : a - b ∈ Set.Ici (0 : ℝ) := by simp; dsimp only [a, b]; nlinarith
    have hne : a + b ≠ a - b := by linarith
    have hstrict := Real.strictConvexOn_mul_log.2 hmem1 hmem2 hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict
    have hmid : (1 / 2 : ℝ) * (a + b) + (1 / 2 : ℝ) * (a - b) = a := by ring
    rw [hmid] at hstrict
    linarith

/-- Asymptotic vanishing of quantum discord under independent dephasing as `γ → 1⁻` (`c001`). -/
theorem dephasedWerner_quantumDiscord_tendsto_zero (α : ℝ) :
    Filter.Tendsto
      (fun γ : ℝ =>
        (((1 + α) + 2 * α * (1 - γ)) * Real.log ((1 + α) + 2 * α * (1 - γ)) +
          ((1 + α) - 2 * α * (1 - γ)) * Real.log ((1 + α) - 2 * α * (1 - γ))) / 4 -
        ((1 + α) * Real.log (1 + α)) / 2)
      (nhds 1) (nhds 0) := by
  have hcont : Continuous fun γ : ℝ =>
      (((1 + α) + 2 * α * (1 - γ)) * Real.log ((1 + α) + 2 * α * (1 - γ)) +
        ((1 + α) - 2 * α * (1 - γ)) * Real.log ((1 + α) - 2 * α * (1 - γ))) / 4 -
      ((1 + α) * Real.log (1 + α)) / 2 := by
    fun_prop
  have hat1 :
      (((1 + α) + 2 * α * (1 - 1)) * Real.log ((1 + α) + 2 * α * (1 - 1)) +
        ((1 + α) - 2 * α * (1 - 1)) * Real.log ((1 + α) - 2 * α * (1 - 1))) / 4 -
      ((1 + α) * Real.log (1 + α)) / 2 = 0 := by
    simp only [sub_self, mul_zero, add_zero, sub_zero]
    ring
  have ht := hcont.tendsto 1
  rwa [hat1] at ht

/-! ## Section 5: `MState` evolutions for GAD, Depolarizing, and Combined channels -/

/-- Exact `MState (Fin 2 × Fin 2)` evolution of `|Φ⟩` under independent GAD (`c002`). -/
def gadPhiState (q α γ : ℝ) (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    MState (Fin 2 × Fin 2) :=
  let a := gadRho11 q α γ
  let b := gadRho22 q α γ
  let d := gadRho44 q α γ
  let r := Real.sqrt (α * (1 - α)) * (1 - γ)
  have htr : a + b + b + d = 1 := by dsimp only [a, b, d, gadRho44]; ring
  have ha : 0 ≤ a := by
    have h2 : a = (1 - α) * (1 - (1 - q) * γ) ^ 2 + α * (q * γ) ^ 2 := by
      dsimp only [a, gadRho11]; ring
    rw [h2]
    positivity
  have hb : 0 ≤ b := by
    have h2 : b = (1 - α) * (1 - (1 - q) * γ) * ((1 - q) * γ) +
        α * (q * γ) * (1 - q * γ) := by
      dsimp only [b, gadRho22]; ring
    rw [h2]
    have h1q : 0 ≤ 1 - (1 - q) * γ := by nlinarith
    have hq' : 0 ≤ 1 - q * γ := by nlinarith
    have h1qg : 0 ≤ (1 - q) * γ := by nlinarith
    have hqg : 0 ≤ q * γ := by nlinarith
    exact add_nonneg (mul_nonneg (mul_nonneg (by linarith) h1q) h1qg)
      (mul_nonneg (mul_nonneg hα₀ hqg) hq')
  have hd : 0 ≤ d := by
    have h2 : d = (1 - α) * ((1 - q) * γ) ^ 2 + α * (1 - q * γ) ^ 2 := by
      dsimp only [d, gadRho44, gadRho11, gadRho22]; ring
    rw [h2]
    positivity
  have hr : r ^ 2 ≤ a * d := by
    have hsq : r ^ 2 = α * (1 - α) * (1 - γ) ^ 2 := by
      dsimp only [r]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hα₀ (by linarith))]
    have ha_eq : a = (1 - α) * (1 - (1 - q) * γ) ^ 2 + α * (q * γ) ^ 2 := by
      dsimp only [a, gadRho11]; ring
    have hd_eq : d = (1 - α) * ((1 - q) * γ) ^ 2 + α * (1 - q * γ) ^ 2 := by
      dsimp only [d, gadRho44, gadRho11, gadRho22]; ring
    rw [hsq, ha_eq, hd_eq]
    have h1 : 1 - γ ≤ (1 - (1 - q) * γ) * (1 - q * γ) := by nlinarith
    have h2 : 0 ≤ 1 - γ := by linarith
    have hsq_le : (1 - γ) ^ 2 ≤ ((1 - (1 - q) * γ) * (1 - q * γ)) ^ 2 :=
      pow_le_pow_left₀ h2 h1 2
    have hnonneg : 0 ≤ α * (1 - α) := mul_nonneg hα₀ (by linarith)
    nlinarith [sq_nonneg ((1 - α) * (1 - (1 - q) * γ) * ((1 - q) * γ)),
      sq_nonneg (α * (q * γ) * (1 - q * γ)),
      mul_nonneg (sq_nonneg (1 - α)) (mul_nonneg (sq_nonneg (1 - (1 - q) * γ)) (sq_nonneg ((1 - q) * γ))),
      mul_nonneg (sq_nonneg α) (mul_nonneg (sq_nonneg (q * γ)) (sq_nonneg (1 - q * γ))),
      mul_nonneg hnonneg (mul_nonneg (sq_nonneg (q * γ)) (sq_nonneg ((1 - q) * γ))),
      mul_le_mul_of_nonneg_left hsq_le hnonneg]
  xStateMState a b b d r 0 ha hb hb hd htr hr (by nlinarith)

theorem gadPhiState_m_eq_channel {q α γ : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    (gadPhiState q α γ hq₀ hq₁ hα₀ hα₁ hγ₀ hγ₁).m =
      indepChannel (gadK q γ) (phiInitMat α) := by
  rw [gad_phi_evolution hq₀ hq₁ hγ₀ hγ₁]
  rfl

/-- Exact `MState (Fin 2 × Fin 2)` evolution of `|Φ⟩` under independent depolarizing (`c003`). -/
def depolPhiState (α γ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : MState (Fin 2 × Fin 2) :=
  let a := (1 - α) * (1 - γ) + γ ^ 2 / 4
  let b := γ / 2 * (1 - γ / 2)
  let d := 1 - a - 2 * b
  let r := Real.sqrt (α * (1 - α)) * (1 - γ) ^ 2
  have htr : a + b + b + d = 1 := by dsimp only [a, b, d]; ring
  have ha : 0 ≤ a := by
    have h : a = (1 - α) * (1 - γ / 2) ^ 2 + α * (γ / 2) ^ 2 := by dsimp only [a]; ring
    rw [h]; positivity
  have hb : 0 ≤ b := by dsimp only [b]; nlinarith
  have hd : 0 ≤ d := by
    have h : d = (1 - α) * (γ / 2) ^ 2 + α * (1 - γ / 2) ^ 2 := by dsimp only [d, a, b]; ring
    rw [h]; positivity
  have hr : r ^ 2 ≤ a * d := by
    have hsq : r ^ 2 = α * (1 - α) * (1 - γ) ^ 4 := by
      dsimp only [r]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hα₀ (by linarith))]
      ring
    have ha_eq : a = (1 - α) * (1 - γ / 2) ^ 2 + α * (γ / 2) ^ 2 := by dsimp only [a]; ring
    have hd_eq : d = (1 - α) * (γ / 2) ^ 2 + α * (1 - γ / 2) ^ 2 := by dsimp only [d, a, b]; ring
    rw [hsq, ha_eq, hd_eq]
    have h1 : 1 - γ ≤ (1 - γ / 2) ^ 2 := by nlinarith [sq_nonneg γ]
    have h2 : (1 - γ) ^ 4 ≤ (1 - γ / 2) ^ 4 := by
      have h1' : 1 - γ ≤ 1 - γ / 2 := by linarith
      exact pow_le_pow_left₀ (by linarith) h1' 4
    have hnonneg : 0 ≤ α * (1 - α) := mul_nonneg hα₀ (by linarith)
    have hterm : α * (1 - α) * (1 - γ) ^ 4 ≤ α * (1 - α) * (1 - γ / 2) ^ 4 :=
      mul_le_mul_of_nonneg_left h2 hnonneg
    have hrest :
        ((1 - α) * (1 - γ / 2) ^ 2 + α * (γ / 2) ^ 2) *
          ((1 - α) * (γ / 2) ^ 2 + α * (1 - γ / 2) ^ 2) -
        α * (1 - α) * (1 - γ / 2) ^ 4 =
          (1 - α) ^ 2 * (1 - γ / 2) ^ 2 * (γ / 2) ^ 2 +
          α ^ 2 * (γ / 2) ^ 2 * (1 - γ / 2) ^ 2 +
          α * (1 - α) * (γ / 2) ^ 4 := by ring
    have hr_nn : 0 ≤ (1 - α) ^ 2 * (1 - γ / 2) ^ 2 * (γ / 2) ^ 2 +
        α ^ 2 * (γ / 2) ^ 2 * (1 - γ / 2) ^ 2 +
        α * (1 - α) * (γ / 2) ^ 4 := by positivity
    linarith
  xStateMState a b b d r 0 ha hb hb hd htr hr (by nlinarith)

theorem depolPhiState_m_eq_channel {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    (depolPhiState α γ hα₀ hα₁ hγ₀ hγ₁).m =
      indepChannel (depolK γ) (phiInitMat α) := by
  rw [depolarizing_phi_evolution hγ₀ hγ₁]
  rfl

/-- Exact `MState (Fin 2 × Fin 2)` evolution of `|Φ⟩` under equal-rate combined dephasing and
amplitude damping (`q = 1`, `c004`). -/
def combinedPhiState (α γ : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) : MState (Fin 2 × Fin 2) :=
  let a := 1 - α + α * γ ^ 2
  let b := α * γ * (1 - γ)
  let d := α * (1 - γ) ^ 2
  let r := Real.sqrt (α * (1 - α)) * (1 - γ) ^ 2
  have htr : a + b + b + d = 1 := by dsimp only [a, b, d]; ring
  have ha : 0 ≤ a := by dsimp only [a]; nlinarith [sq_nonneg γ]
  have hb : 0 ≤ b := mul_nonneg (mul_nonneg hα₀ hγ₀) (by linarith)
  have hd : 0 ≤ d := mul_nonneg hα₀ (sq_nonneg _)
  have hr : r ^ 2 ≤ a * d := by
    have hsq : r ^ 2 = α * (1 - α) * (1 - γ) ^ 4 := by
      dsimp only [r]
      rw [mul_pow, Real.sq_sqrt (mul_nonneg hα₀ (by linarith))]
      ring
    rw [hsq]
    dsimp only [a, d]
    have h1 : (1 - γ) ^ 2 ≤ 1 := by nlinarith [sq_nonneg γ]
    have h2 : (1 - γ) ^ 4 ≤ (1 - γ) ^ 2 := by
      calc (1 - γ) ^ 4 = (1 - γ) ^ 2 * (1 - γ) ^ 2 := by ring
        _ ≤ (1 - γ) ^ 2 * 1 := mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
        _ = (1 - γ) ^ 2 := mul_one _
    have hnonneg : 0 ≤ α * (1 - α) := mul_nonneg hα₀ (by linarith)
    have h3 : α * (1 - α) * (1 - γ) ^ 4 ≤ α * (1 - α) * (1 - γ) ^ 2 :=
      mul_le_mul_of_nonneg_left h2 hnonneg
    have h4 : 0 ≤ α ^ 2 * γ ^ 2 * (1 - γ) ^ 2 := by positivity
    linarith
  xStateMState a b b d r 0 ha hb hb hd htr hr (by nlinarith)

theorem combinedPhiState_m_eq_channel {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    (combinedPhiState α γ hα₀ hα₁ hγ₀ hγ₁).m =
      indepChannel (dephK γ) (indepChannel (gadK 1 γ) (phiInitMat α)) := by
  rw [combined_ad_dephasing_evolution hγ₀ hγ₁]
  rfl

/-! ## Section 6: Exact depolarizing Bell-state (`α = 1/2`) quantum discord (`c003`) -/

/-- At `α = 1/2`, the independent depolarizing output `depolPhiState (1/2) γ` is the
Bell-diagonal state with `c₁ = c₃ = (1 - γ)²`, `c₂ = -(1 - γ)²`. -/
theorem depolPhiState_half_eq_bellDiag {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    depolPhiState (1 / 2) γ (by norm_num) (by norm_num) hγ₀ hγ₁ =
      bellDiagState ((1 - γ) ^ 2) (-((1 - γ) ^ 2)) ((1 - γ) ^ 2)
        (by nlinarith [sq_nonneg (1 - γ)]) (by nlinarith [sq_nonneg (1 - γ)])
        (by nlinarith [sq_nonneg (1 - γ)]) (by nlinarith [sq_nonneg (1 - γ)]) := by
  apply MState.ext_m
  rw [depolPhiState_m_eq_channel, depolarizing_phi_evolution hγ₀ hγ₁, bellDiagState_m]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [hsq]
  congr 1 <;> ring

/-- Exact closed-form quantum discord of the depolarized Bell state `|Φ⁺⟩` (`α = 1/2`, `c003`):
with `p = (1 - γ)²`,
`D(ρ) = log 2 + h₂((1 + p)/2) - [3 negMulLog((1 - p)/4) + negMulLog((1 + 3p)/4)]`,
which is strictly positive for EVERY `0 ≤ γ < 1` (despite ESD occurring by `γ ≤ 1/2`),
and vanishes at `γ = 1`. -/
theorem depolPhiState_half_quantumDiscord_pos_iff {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    let p := (1 - γ) ^ 2
    quantumDiscord (depolPhiState (1 / 2) γ (by norm_num) (by norm_num) hγ₀ hγ₁) =
        Real.log 2 + binEntNat ((1 + p) / 2) -
          (Real.negMulLog ((1 + 3 * p) / 4) + 3 * Real.negMulLog ((1 - p) / 4)) ∧
      (0 < quantumDiscord (depolPhiState (1 / 2) γ (by norm_num) (by norm_num) hγ₀ hγ₁) ↔ γ < 1) := by
  dsimp only
  set p := (1 - γ) ^ 2
  have hp0 : 0 ≤ p := sq_nonneg _
  have hp1 : p ≤ 1 := by dsimp only [p]; nlinarith [sq_nonneg γ]
  have hform :
      quantumDiscord (depolPhiState (1 / 2) γ (by norm_num) (by norm_num) hγ₀ hγ₁) =
        Real.log 2 + binEntNat ((1 + p) / 2) -
          (Real.negMulLog ((1 + 3 * p) / 4) + 3 * Real.negMulLog ((1 - p) / 4)) := by
    rw [depolPhiState_half_eq_bellDiag hγ₀ hγ₁, bellDiag_quantumDiscord]
    have hmax : max |p| (max |-p| |p|) = p := by
      rw [abs_neg, abs_of_nonneg hp0, max_self, max_self]
    rw [hmax]
    have h1 : (1 + p - -p + p) / 4 = (1 + 3 * p) / 4 := by ring
    have h2 : (1 - p + -p + p) / 4 = (1 - p) / 4 := by ring
    have h3 : (1 + p + -p - p) / 4 = (1 - p) / 4 := by ring
    have h4 : (1 - p - -p - p) / 4 = (1 - p) / 4 := by ring
    rw [h1, h2, h3, h4]
    ring
  refine ⟨hform, ?_⟩
  rw [hform]
  -- Simplify to [(1 + 3p) log(1 + 3p) + (1 - p) log(1 - p)]/4 - [(1 + p) log(1 + p)]/2!
  have hsimp :
      Real.log 2 + binEntNat ((1 + p) / 2) -
          (Real.negMulLog ((1 + 3 * p) / 4) + 3 * Real.negMulLog ((1 - p) / 4)) =
        ((1 + 3 * p) * Real.log (1 + 3 * p) + (1 - p) * Real.log (1 - p)) / 4 -
          ((1 + p) * Real.log (1 + p)) / 2 := by
    unfold binEntNat
    rw [show 1 - (1 + p) / 2 = (1 - p) / 2 by ring]
    have hscale : ∀ x k : ℝ, 0 ≤ x → 0 < k →
        Real.negMulLog (x / k) = -(x * Real.log x) / k + (x / k) * Real.log k := by
      intro x k hx hk
      unfold Real.negMulLog
      by_cases hx0 : x = 0
      · subst hx0; simp
      · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
        rw [Real.log_div hxpos.ne' hk.ne']
        ring
    have hlog4 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hscale (1 + p) 2 (by linarith) (by norm_num),
      hscale (1 - p) 2 (by linarith) (by norm_num),
      hscale (1 + 3 * p) 4 (by linarith) (by norm_num),
      hscale (1 - p) 4 (by linarith) (by norm_num),
      hlog4]
    ring
  rw [hsimp]
  constructor
  · intro hpos
    by_contra hnot
    have hγ1' : γ = 1 := le_antisymm hγ₁ (not_lt.mp hnot)
    have hp_zero : p = 0 := by dsimp only [p]; rw [hγ1']; norm_num
    rw [hp_zero] at hpos
    norm_num at hpos
  · intro hγlt
    have hppos : 0 < p := sq_pos_of_pos (sub_pos.mpr hγlt)
    have hmem1 : 1 + 3 * p ∈ Set.Ici (0 : ℝ) := by simp; linarith
    have hmem2 : 1 - p ∈ Set.Ici (0 : ℝ) := by simp; linarith
    have hne : 1 + 3 * p ≠ 1 - p := by linarith
    have hstrict := Real.strictConvexOn_mul_log.2 hmem1 hmem2 hne
      (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at hstrict
    have hmid : (1 / 2 : ℝ) * (1 + 3 * p) + (1 / 2 : ℝ) * (1 - p) = 1 + p := by ring
    rw [hmid] at hstrict
    linarith

/-! ## Section 7: Zero-discord endpoints and strict finite-time non-classicality -/

private lemma quantumDiscord_eq_zero_of_prod (ρ : MState (Fin 2 × Fin 2))
    (hprod : ρ = ρ.traceRight ⊗ᴹ ρ.traceLeft) : quantumDiscord ρ = 0 := by
  have hI := (qMutualInfo_eq_zero_iff_prod ρ).2.1.mpr hprod
  have hJ := (classicalCorr_eq_zero_iff_prod ρ).mpr hprod
  unfold quantumDiscord
  rw [hI, hJ, sub_self]

private lemma xState_is_prod_of_rank1_diag {a b c d : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (htr : a + b + c + d = 1) (hdet : a * d = b * c) :
    let ρ := xStateMState a b c d 0 0 ha hb hc hd htr (by nlinarith) (by nlinarith)
    ρ = ρ.traceRight ⊗ᴹ ρ.traceLeft := by
  dsimp only
  apply MState.ext_m
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  change xStateMat a b c d 0 0 (a₁, b₁) (a₂, b₂) =
    (∑ b' : Fin 2, xStateMat a b c d 0 0 (a₁, b') (a₂, b')) *
      (∑ a' : Fin 2, xStateMat a b c d 0 0 (a', b₁) (a', b₂))
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> apply Complex.ext <;>
    simp [xStateMat, Fin.sum_univ_two] <;>
    nlinarith [htr, hdet]

/-- For GAD, depolarizing, and combined AD+dephasing, quantum discord vanishes identically at
the separable endpoints `α = 0`, `α = 1`, and at the asymptotic limit `γ = 1`.
This proves the `α ∈ {0, 1}` assertion in `c002`, verifies asymptotic vanishing at `γ = 1`,
and records the separable-endpoint caveat for `c003` and `c004`. -/
theorem channels_zero_discord_at_endpoints :
    (∀ q γ : ℝ, ∀ (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1),
      quantumDiscord (gadPhiState q 0 γ hq₀ hq₁ (by norm_num) (by norm_num) hγ₀ hγ₁) = 0 ∧
      quantumDiscord (gadPhiState q 1 γ hq₀ hq₁ (by norm_num) (by norm_num) hγ₀ hγ₁) = 0) ∧
    (∀ q α : ℝ, ∀ (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
      quantumDiscord (gadPhiState q α 1 hq₀ hq₁ hα₀ hα₁ (by norm_num) (by norm_num)) = 0) ∧
    (∀ γ : ℝ, ∀ (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1),
      quantumDiscord (depolPhiState 0 γ (by norm_num) (by norm_num) hγ₀ hγ₁) = 0 ∧
      quantumDiscord (depolPhiState 1 γ (by norm_num) (by norm_num) hγ₀ hγ₁) = 0) ∧
    (∀ α : ℝ, ∀ (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
      quantumDiscord (depolPhiState α 1 hα₀ hα₁ (by norm_num) (by norm_num)) = 0) ∧
    (∀ γ : ℝ, ∀ (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1),
      quantumDiscord (combinedPhiState 0 γ (by norm_num) (by norm_num) hγ₀ hγ₁) = 0 ∧
      quantumDiscord (combinedPhiState 1 γ (by norm_num) (by norm_num) hγ₀ hγ₁) = 0) ∧
    (∀ α : ℝ, ∀ (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1),
      quantumDiscord (combinedPhiState α 1 hα₀ hα₁ (by norm_num) (by norm_num)) = 0) := by
  have hzero : ∀ (ρ : MState (Fin 2 × Fin 2)) (a b c d : ℝ)
      (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d)
      (htr : a + b + c + d = 1) (hdet : a * d = b * c),
      ρ.m = xStateMat a b c d 0 0 → quantumDiscord ρ = 0 := by
    intro ρ a b c d ha hb hc hd htr hdet hm
    have heq : ρ = xStateMState a b c d 0 0 ha hb hc hd htr (by nlinarith) (by nlinarith) :=
      MState.ext_m hm
    rw [heq]
    exact quantumDiscord_eq_zero_of_prod _ (xState_is_prod_of_rank1_diag ha hb hc hd htr hdet)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro q γ hq₀ hq₁ hγ₀ hγ₁
    refine ⟨?_, ?_⟩
    · refine hzero _ ((1 - (1 - q) * γ) ^ 2) ((1 - (1 - q) * γ) * ((1 - q) * γ))
        ((1 - (1 - q) * γ) * ((1 - q) * γ)) (((1 - q) * γ) ^ 2)
        (sq_nonneg _) (mul_nonneg (by nlinarith) (by nlinarith))
        (mul_nonneg (by nlinarith) (by nlinarith)) (sq_nonneg _) (by ring) (by ring) ?_
      rw [gadPhiState_m_eq_channel, gad_phi_evolution hq₀ hq₁ hγ₀ hγ₁]
      simp only [zero_mul, Real.sqrt_zero]
      congr 1
      · unfold gadRho11; ring
      · unfold gadRho22; ring
      · unfold gadRho22; ring
      · unfold gadRho44 gadRho11 gadRho22; ring
    · refine hzero _ ((q * γ) ^ 2) ((q * γ) * (1 - q * γ))
        ((q * γ) * (1 - q * γ)) ((1 - q * γ) ^ 2)
        (sq_nonneg _) (mul_nonneg (by nlinarith) (by nlinarith))
        (mul_nonneg (by nlinarith) (by nlinarith)) (sq_nonneg _) (by ring) (by ring) ?_
      rw [gadPhiState_m_eq_channel, gad_phi_evolution hq₀ hq₁ hγ₀ hγ₁]
      simp only [sub_self, mul_zero, Real.sqrt_zero, zero_mul]
      congr 1
      · unfold gadRho11; ring
      · unfold gadRho22; ring
      · unfold gadRho22; ring
      · unfold gadRho44 gadRho11 gadRho22; ring
  · intro q α hq₀ hq₁ hα₀ hα₁
    refine hzero _ (q ^ 2) (q * (1 - q)) (q * (1 - q)) ((1 - q) ^ 2)
      (sq_nonneg _) (mul_nonneg hq₀ (by linarith)) (mul_nonneg hq₀ (by linarith))
      (sq_nonneg _) (by ring) (by ring) ?_
    rw [gadPhiState_m_eq_channel, gad_phi_evolution hq₀ hq₁ (by norm_num) (by norm_num)]
    congr 1
    · unfold gadRho11; ring
    · unfold gadRho22; ring
    · unfold gadRho22; ring
    · unfold gadRho44 gadRho11 gadRho22; ring
    · ring
  · intro γ hγ₀ hγ₁
    refine ⟨?_, ?_⟩
    · refine hzero _ ((1 - γ / 2) ^ 2) (γ / 2 * (1 - γ / 2)) (γ / 2 * (1 - γ / 2)) ((γ / 2) ^ 2)
        (sq_nonneg _) (by nlinarith) (by nlinarith) (sq_nonneg _) (by ring) (by ring) ?_
      rw [depolPhiState_m_eq_channel, depolarizing_phi_evolution hγ₀ hγ₁]
      simp only [zero_mul, Real.sqrt_zero]
      congr 1 <;> ring
    · refine hzero _ ((γ / 2) ^ 2) (γ / 2 * (1 - γ / 2)) (γ / 2 * (1 - γ / 2)) ((1 - γ / 2) ^ 2)
        (sq_nonneg _) (by nlinarith) (by nlinarith) (sq_nonneg _) (by ring) (by ring) ?_
      rw [depolPhiState_m_eq_channel, depolarizing_phi_evolution hγ₀ hγ₁]
      simp only [sub_self, mul_zero, Real.sqrt_zero, zero_mul]
      congr 1 <;> ring
  · intro α hα₀ hα₁
    refine hzero _ (1 / 4) (1 / 4) (1 / 4) (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) ?_
    rw [depolPhiState_m_eq_channel, depolarizing_phi_evolution (by norm_num) (by norm_num)]
    congr 1 <;> ring
  · intro γ hγ₀ hγ₁
    refine ⟨?_, ?_⟩
    · refine hzero _ 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) ?_
      rw [combinedPhiState_m_eq_channel, combined_ad_dephasing_evolution hγ₀ hγ₁]
      simp
    · refine hzero _ (γ ^ 2) (γ * (1 - γ)) (γ * (1 - γ)) ((1 - γ) ^ 2)
        (sq_nonneg _) (by nlinarith) (by nlinarith) (sq_nonneg _) (by ring) (by ring) ?_
      rw [combinedPhiState_m_eq_channel, combined_ad_dephasing_evolution hγ₀ hγ₁]
      simp only [sub_self, mul_zero, Real.sqrt_zero, zero_mul]
      congr 1 <;> ring
  · intro α hα₀ hα₁
    refine hzero _ 1 0 0 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) ?_
    rw [combinedPhiState_m_eq_channel, combined_ad_dephasing_evolution (by norm_num) (by norm_num)]
    congr 1 <;> ring

private lemma qRelativeEnt_pos_of_ne {d : Type} [Fintype d] [DecidableEq d]
    {ρ σ : MState d} (hne : ρ ≠ σ) : 0 < qRelativeEnt ρ σ := by
  refine pos_iff_ne_zero.mpr fun h0 => hne ?_
  have hbridge := Qatlib.Concepts.QuantumEntropy.EntropyCalculus.relative_entropy_density_bridge.1
    d (Qatlib.Concepts.QuantumEntropy.EntropyCalculus.localState ρ)
    (Qatlib.Concepts.QuantumEntropy.EntropyCalculus.localState σ)
  have hiff := hbridge.2.2.2
  simp only [Qatlib.Concepts.QuantumEntropy.EntropyCalculus.relative,
    Qatlib.Concepts.QuantumEntropy.EntropyCalculus.state_localState] at hiff
  exact MState.ext_m (by simpa using congrArg Subtype.val (hiff.mp h0))

/-- Any two-qubit state whose off-diagonal B-block satisfies `ρ (0,0) (1,1) ≠ 0` and
`ρ (1,0) (0,1) = 0` is strictly non-classical-quantum: no local rank-one projective basis
measurement on subsystem B leaves `ρ` invariant, every such measurement incurs strictly
positive relative-entropy disturbance `0 < D(ρ ‖ Π_U(ρ))`, and `0 < I(A:B)`. -/
theorem nonclassical_of_asymmetric_coherence (ρ : MState (Fin 2 × Fin 2))
    (h14 : ρ.m (0, 0) (1, 1) ≠ 0) (h23 : ρ.m (1, 0) (0, 1) = 0)
    (hprod_diag : ρ.m (0, 0) (0, 1) = 0 ∧ ρ.m (0, 1) (1, 1) = 0 ∧
      ρ.m (1, 0) (1, 1) = 0 ∧ ρ.m (0, 0) (1, 0) = 0) :
    (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, dephaseRightBasis ρ U ≠ ρ) ∧
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, 0 < qRelativeEnt ρ (dephaseRightBasis ρ U)) ∧
      0 < qMutualInfo ρ := by
  have hne : ∀ U : Matrix.unitaryGroup (Fin 2) ℂ, dephaseRightBasis ρ U ≠ ρ := by
    intro U heq
    let A : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ :=
      fun x => unnormPostMat ρ ((basisPOVM U).mats x)
    have hA_H : ∀ x : Fin 2, (A x) 1 0 = star ((A x) 0 1) := by
      intro x
      have hH : (A x).IsHermitian := by
        -- unnormPostMat of a Hermitian state and Hermitian effect is Hermitian
        ext a₁ a₂
        simp only [A, Matrix.conjTranspose_apply, unnormPostMat_apply, star_sum, star_mul']
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ => ?_
        have hρH : star (ρ.m (a₂, b₂) (a₁, b₁)) = ρ.m (a₁, b₁) (a₂, b₂) := by
          have h := congrFun (congrFun ρ.M.H (a₁, b₁)) (a₂, b₂)
          change ((ρ.m)ᴴ (a₁, b₁) (a₂, b₂)) = ρ.m (a₁, b₁) (a₂, b₂) at h
          simpa [Matrix.conjTranspose_apply] using h
        have hEH : star (((basisPOVM U).mats x).mat b₁ b₂) =
            ((basisPOVM U).mats x).mat b₂ b₁ := by
          have h := congrFun (congrFun ((basisPOVM U).mats x).H b₂) b₁
          simpa [Matrix.conjTranspose_apply] using h
        rw [hρH, hEH, mul_comm]
      have h := congrFun (congrFun hH 1) 0
      simpa [Matrix.conjTranspose_apply] using h.symm
    have hUorth : U.val 0 0 * star (U.val 1 0) + U.val 0 1 * star (U.val 1 1) = 0 := by
      have hU := Matrix.mem_unitaryGroup_iff.mp U.property
      have h01 := congrFun (congrFun hU 0) 1
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.star_eq_conjTranspose,
        Fin.sum_univ_two] using h01
    let z : ℂ := U.val 0 0 * star (U.val 1 0)
    have hU1 : U.val 0 1 * star (U.val 1 1) = -z := by
      dsimp only [z]; linear_combination hUorth
    have h01_entry : ρ.m (0, 0) (1, 1) = z * (A 0 0 1 - A 1 0 1) := by
      have h := congrFun (congrFun (congrArg MState.m heq) (0, 0)) (1, 1)
      rw [dephaseRightBasis_apply, Fin.sum_univ_two] at h
      change U.val 0 0 * A 0 0 1 * star (U.val 1 0) +
          U.val 0 1 * A 1 0 1 * star (U.val 1 1) = ρ.m (0, 0) (1, 1) at h
      calc ρ.m (0, 0) (1, 1)
          = (U.val 0 0 * star (U.val 1 0)) * A 0 0 1 +
              (U.val 0 1 * star (U.val 1 1)) * A 1 0 1 := by rw [← h]; ring
        _ = z * (A 0 0 1 - A 1 0 1) := by rw [hU1]; dsimp only [z]; ring
    have h10_entry : ρ.m (1, 0) (0, 1) = z * star (A 0 0 1 - A 1 0 1) := by
      have h := congrFun (congrFun (congrArg MState.m heq) (1, 0)) (0, 1)
      rw [dephaseRightBasis_apply, Fin.sum_univ_two] at h
      change U.val 0 0 * A 0 1 0 * star (U.val 1 0) +
          U.val 0 1 * A 1 1 0 * star (U.val 1 1) = ρ.m (1, 0) (0, 1) at h
      calc ρ.m (1, 0) (0, 1)
          = (U.val 0 0 * star (U.val 1 0)) * A 0 1 0 +
              (U.val 0 1 * star (U.val 1 1)) * A 1 1 0 := by rw [← h]; ring
        _ = z * (A 0 1 0 - A 1 1 0) := by rw [hU1]; dsimp only [z]; ring
        _ = z * star (A 0 0 1 - A 1 0 1) := by rw [hA_H 0, hA_H 1, star_sub]
    rw [h23] at h10_entry
    have hmul0 : z = 0 ∨ star (A 0 0 1 - A 1 0 1) = 0 := mul_eq_zero.mp h10_entry.symm
    rcases hmul0 with hz0 | hd0
    · rw [hz0, zero_mul] at h01_entry
      exact h14 h01_entry
    · have hd0' : A 0 0 1 - A 1 0 1 = 0 := by simpa using congrArg star hd0
      rw [hd0', mul_zero] at h01_entry
      exact h14 h01_entry
  refine ⟨hne, fun U => qRelativeEnt_pos_of_ne (Ne.symm (hne U)), ?_⟩
  have hnn := (qMutualInfo_eq_zero_iff_prod ρ).1
  refine lt_of_le_of_ne hnn (Ne.symm fun h0 => ?_)
  have hprod := (qMutualInfo_eq_zero_iff_prod ρ).2.1.mp h0
  have h14' := congrFun (congrFun (congrArg MState.m hprod) (0, 0)) (1, 1)
  change ρ.m (0, 0) (1, 1) =
    (∑ b : Fin 2, ρ.m (0, b) (1, b)) * (∑ a : Fin 2, ρ.m (a, 0) (a, 1)) at h14'
  simp only [Fin.sum_univ_two, hprod_diag.1, hprod_diag.2.1, hprod_diag.2.2.1,
    hprod_diag.2.2.2, add_zero, mul_zero] at h14'
  exact h14 h14'

/-- Strict finite-time non-classicality across GAD (`c002`), depolarizing (`c003`), and
combined AD+dephasing (`c004`): for EVERY `0 < α < 1` and EVERY finite time `0 ≤ γ < 1`
(and every `0 ≤ q ≤ 1` for GAD), no local rank-one projective basis leaves the state
invariant, every local projective measurement incurs strictly positive relative-entropy
disturbance, and quantum mutual information remains strictly positive. -/
theorem channels_finite_time_nonclassical :
    (∀ q α γ : ℝ, ∀ (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
      (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1),
      let ρ := gadPhiState q α γ hq₀ hq₁ hα₀.le hα₁.le hγ₀ hγ₁.le
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, dephaseRightBasis ρ U ≠ ρ) ∧
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, 0 < qRelativeEnt ρ (dephaseRightBasis ρ U)) ∧
      0 < qMutualInfo ρ) ∧
    (∀ α γ : ℝ, ∀ (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1),
      let ρ := depolPhiState α γ hα₀.le hα₁.le hγ₀ hγ₁.le
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, dephaseRightBasis ρ U ≠ ρ) ∧
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, 0 < qRelativeEnt ρ (dephaseRightBasis ρ U)) ∧
      0 < qMutualInfo ρ) ∧
    (∀ α γ : ℝ, ∀ (hα₀ : 0 < α) (hα₁ : α < 1) (hγ₀ : 0 ≤ γ) (hγ₁ : γ < 1),
      let ρ := combinedPhiState α γ hα₀.le hα₁.le hγ₀ hγ₁.le
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, dephaseRightBasis ρ U ≠ ρ) ∧
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, 0 < qRelativeEnt ρ (dephaseRightBasis ρ U)) ∧
      0 < qMutualInfo ρ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro q α γ hq₀ hq₁ hα₀ hα₁ hγ₀ hγ₁
    have hr : Real.sqrt (α * (1 - α)) * (1 - γ) ≠ 0 :=
      (mul_pos (Real.sqrt_pos.mpr (mul_pos hα₀ (by linarith))) (by linarith)).ne'
    refine nonclassical_of_asymmetric_coherence _ ?_ ?_ ⟨?_, ?_, ?_, ?_⟩
    · change ((Real.sqrt (α * (1 - α)) * (1 - γ) : ℝ) : ℂ) ≠ 0
      exact Complex.ofReal_ne_zero.mpr hr
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · intro α γ hα₀ hα₁ hγ₀ hγ₁
    have hr : Real.sqrt (α * (1 - α)) * (1 - γ) ^ 2 ≠ 0 :=
      (mul_pos (Real.sqrt_pos.mpr (mul_pos hα₀ (by linarith))) (sq_pos_of_pos (by linarith))).ne'
    refine nonclassical_of_asymmetric_coherence _ ?_ ?_ ⟨?_, ?_, ?_, ?_⟩
    · change ((Real.sqrt (α * (1 - α)) * (1 - γ) ^ 2 : ℝ) : ℂ) ≠ 0
      exact Complex.ofReal_ne_zero.mpr hr
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl
  · intro α γ hα₀ hα₁ hγ₀ hγ₁
    have hr : Real.sqrt (α * (1 - α)) * (1 - γ) ^ 2 ≠ 0 :=
      (mul_pos (Real.sqrt_pos.mpr (mul_pos hα₀ (by linarith))) (sq_pos_of_pos (by linarith))).ne'
    refine nonclassical_of_asymmetric_coherence _ ?_ ?_ ⟨?_, ?_, ?_, ?_⟩
    · change ((Real.sqrt (α * (1 - α)) * (1 - γ) ^ 2 : ℝ) : ℂ) ≠ 0
      exact Complex.ofReal_ne_zero.mpr hr
    · rfl
    · rfl
    · rfl
    · rfl
    · rfl

end

end QatlibQuantumInformation.Papers.DiscordRobust09
