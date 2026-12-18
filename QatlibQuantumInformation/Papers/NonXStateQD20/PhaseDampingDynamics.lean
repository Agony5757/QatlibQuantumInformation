module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import QatlibQuantumInformation.Papers.NonXStateQD20.ExactNonXDiscord

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Phase-damping dynamics of quantum discord for non-X two-qubit states (Section 3)

Formalization of Section 3 (Eqs. (3.1)–(3.20)) of:
Jianming Zhou, Xiaoli Hu, and Naihuan Jing,
*Quantum Discord of Certain Two-Qubit States*,
Int. J. Theor. Phys. **59**, 1037–1048 (2020), `arXiv:2004.11668v1`.

Main results proved unconditionally on Qatlib's `MState`, `Sᵥₙ`, and `DiscordUpper12.D_bit`:
1. **Bilateral phase-damping channel Eq. (3.1)** with Kraus operators
   `K₁ = |0⟩⟨0| + √(1 - γ) |1⟩⟨1|`, `K₂ = √γ |1⟩⟨1|` (`γ ∈ [0, 1]`), exact Bloch evolution
   Eq. (3.2), marginals Eqs. (3.3)–(3.4), mutual information Eq. (3.5), and conditional entropy
   Eqs. (3.6)–(3.9).
2. **Confirmed Erratum `e002` (Sec. 3, Eq. (3.10), p. 9) & Repair `s001`**:
   Eq. (3.10) omits `- H_{ε=0}(√(|s|² - γ s₁² - γ s₂²))` from `I(ρt) - C(ρt)` and fails strictly
   whenever `s̃ ≠ 0` (witnessed on product state `r = 0, s = (0, 0, 1/2), c = 0`). The corrected
   general formula is proved separately in `repair_s001_eq310_exact`.
3. **Werner state under bilateral phase damping (Eqs. (3.11)–(3.15))**:
   Exact eigenvalues, exact general-POVM classical correlation `J_bit ρt = H_{ε=0}(c)` (Eq. (3.12)),
   exact general-POVM quantum discord `D_bit ρt` (Eq. (3.13)), exact decay difference
   `T(c, γ) = D_bit ρ - D_bit ρt` (Eq. (3.14)), exact derivative
   `∂T/∂γ = (c/2) log₂((1 + 3c - 2cγ)/(1 - c + 2cγ))` (Eq. (3.15)), and strict monotonic decay
   `D_bit ρt < D_bit ρ` for every `c ∈ [-1/3, 1] \ {0}` and `γ ∈ (0, 1]`.
4. **Invariance under phase damping for `c₁ = c₂ = 0, s = 0` (Eqs. (3.16)–(3.17))**,
   **Confirmed Erratum `e003` & Repair `s002`**:
   Exact `D_bit ρt = D_bit ρ = 0`; refutes Eq. (3.17)'s spurious `1 +` outside the square root in
   `ϱ_± = 1 + √((r₁² + r₂²)(1 - γ) + (r₃ ± c₃)²) ≥ 1` and proves the exact repaired `max G̃(z)`.
5. **Phase-damping discord difference for `s = 0, c₃ = 0, c₁ = c₂ = c` (Eqs. (3.18)–(3.20))**,
   **Confirmed Erratum `e004` & Repair `s003`**:
   Exact evolved eigenvalues, repaired `μ̃_±` and `σ̃_±`, and exact difference `D_bit ρ - D_bit ρt`;
   refutes both printed defects on p. 11 (`μ_±` missing the square on `(1 - γ)` and `σ_±` omitting
   the factor `c`, pushing `σ_+ > 1` on Example 2 at `γ = 0.2`).
-/

namespace QatlibQuantumInformation.Papers.NonXStateQD20

open Matrix Complex ComplexOrder
open scoped Kronecker
open QatlibQuantumInformation.Papers.DiscordUpper12

/-! ### Section 1: Bilateral Phase-Damping Channel Eqs. (3.1)–(3.10), Erratum `e002`, Repair `s001` -/

/-- Local phase-damping Kraus operator `K_k` (`k = 0`: `|0⟩⟨0| + √(1 - γ)|1⟩⟨1|`;
`k = 1`: `√γ |1⟩⟨1|`) from Sec. 3, Eq. (3.1). -/
noncomputable def phaseDampKraus (γ : ℝ) (k : Fin 2) : Matrix (Fin 2) (Fin 2) ℂ :=
  if k = 0 then
    ![![1, 0], ![0, ((Real.sqrt (1 - γ) : ℝ) : ℂ)]]
  else
    ![![0, 0], ![0, ((Real.sqrt γ : ℝ) : ℂ)]]

lemma phaseDampKraus_completeness (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∑ k : Fin 2, (phaseDampKraus γ k)ᴴ * phaseDampKraus γ k = 1 := by
  ext i j
  rw [Fin.sum_univ_two]
  fin_cases i <;> fin_cases j <;>
    (simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
      phaseDampKraus, Matrix.one_apply]
     apply Complex.ext
     · simp; try (rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hγ0]; ring)
     · simp)

/-- Bilateral phase-damping channel Eq. (3.1) `ρ̃ = ∑_{i,j} (K_i ⊗ K_j) ρ (K_i ⊗ K_j)†`
acting on any two-qubit `MState (Fin 2 × Fin 2)`. -/
noncomputable def phaseDampBilateralMat (γ : ℝ) (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ i : Fin 2, ∑ j : Fin 2,
    (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j) * M * (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j)ᴴ

lemma phaseDampBilateralMat_posSemidef (γ : ℝ) (ρ : MState (Fin 2 × Fin 2)) :
    (phaseDampBilateralMat γ ρ.m).PosSemidef := by
  unfold phaseDampBilateralMat
  simp only [Fin.sum_univ_two]
  exact ((ρ.psd.mul_mul_conjTranspose_same _).add (ρ.psd.mul_mul_conjTranspose_same _)).add
    ((ρ.psd.mul_mul_conjTranspose_same _).add (ρ.psd.mul_mul_conjTranspose_same _))

lemma phaseDampBilateralMat_trace (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ρ : MState (Fin 2 × Fin 2)) :
    (phaseDampBilateralMat γ ρ.m).trace = 1 := by
  unfold phaseDampBilateralMat
  have hsum_tr : (∑ i : Fin 2, ∑ j : Fin 2,
      (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j) * ρ.m *
        (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j)ᴴ).trace =
      ((∑ i : Fin 2, ∑ j : Fin 2,
        (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j)ᴴ *
          (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j)) * ρ.m).trace := by
    simp only [Matrix.trace_sum, Matrix.sum_mul]
    apply Finset.sum_congr rfl; intro i _
    apply Finset.sum_congr rfl; intro j _
    rw [Matrix.trace_mul_cycle, Matrix.mul_assoc]
  have hcomp : (∑ i : Fin 2, ∑ j : Fin 2,
      (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j)ᴴ *
        (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j)) = 1 := by
    have h1 : ∀ i j : Fin 2,
        (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j)ᴴ *
          (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j) =
        ((phaseDampKraus γ i)ᴴ * phaseDampKraus γ i) ⊗ₖ
          ((phaseDampKraus γ j)ᴴ * phaseDampKraus γ j) := by
      intro i j
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
    simp only [h1]
    have h2 : ∑ i : Fin 2, ∑ j : Fin 2,
        ((phaseDampKraus γ i)ᴴ * phaseDampKraus γ i) ⊗ₖ
          ((phaseDampKraus γ j)ᴴ * phaseDampKraus γ j) =
        (∑ i : Fin 2, (phaseDampKraus γ i)ᴴ * phaseDampKraus γ i) ⊗ₖ
          (∑ j : Fin 2, (phaseDampKraus γ j)ᴴ * phaseDampKraus γ j) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro i _
      rw [Finset.mul_sum]
    rw [h2, phaseDampKraus_completeness γ hγ0 hγ1, Matrix.one_kronecker_one]
  rw [hsum_tr, hcomp, Matrix.one_mul]
  have htr : ρ.m.trace.re = 1 := by
    simp
  have him : ρ.m.trace.im = 0 := by
    simp only [Matrix.trace, Matrix.diag, Complex.im_sum]
    apply Finset.sum_eq_zero
    intro x _
    have h := congrArg Complex.im (congrFun (congrFun ρ.M.H x) x)
    simp [Matrix.conjTranspose_apply] at h; linarith
  exact Complex.ext htr him

/-- The phase-damped two-qubit state `ρ̃` of Eq. (3.1) as a Qatlib `MState (Fin 2 × Fin 2)`. -/
noncomputable def phaseDampBilateral (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ρ : MState (Fin 2 × Fin 2)) : MState (Fin 2 × Fin 2) where
  M := ⟨phaseDampBilateralMat γ ρ.m, by
    rw [selfAdjoint.mem_iff, Matrix.star_eq_conjTranspose]
    exact (phaseDampBilateralMat_posSemidef γ ρ).isHermitian⟩
  nonneg := by
    rw [HermitianMat.zero_le_iff]
    exact phaseDampBilateralMat_posSemidef γ ρ
  tr := by
    rw [HermitianMat.trace_eq_re_trace]
    change (phaseDampBilateralMat γ ρ.m).trace.re = 1
    rw [phaseDampBilateralMat_trace γ hγ0 hγ1 ρ]
    simp

/-- Phase-damped Bloch vectors `(r̃, s̃, c̃)` from Eq. (3.2). -/
noncomputable def dampR (γ : ℝ) (r : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![r 0 * Real.sqrt (1 - γ), r 1 * Real.sqrt (1 - γ), r 2]

/-- Phase-damped correlation vector `c̃ = ((1 - γ) c₁, (1 - γ) c₂, c₃)` from Eq. (3.2). -/
noncomputable def dampC (γ : ℝ) (c : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![(1 - γ) * c 0, (1 - γ) * c 1, c 2]

private lemma phaseDampKraus_offdiag (γ : ℝ) (k : Fin 2) {a b : Fin 2} (hab : a ≠ b) :
    phaseDampKraus γ k a b = 0 := by
  fin_cases k <;> fin_cases a <;> fin_cases b <;> simp_all [phaseDampKraus]

private lemma phaseDampBilateralMat_apply (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (M : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (a₁ b₁ a₂ b₂ : Fin 2) :
    phaseDampBilateralMat γ M (a₁, b₁) (a₂, b₂) =
      (if a₁ = a₂ then (1 : ℂ) else ((Real.sqrt (1 - γ) : ℝ) : ℂ)) *
      (if b₁ = b₂ then (1 : ℂ) else ((Real.sqrt (1 - γ) : ℝ) : ℂ)) *
      M (a₁, b₁) (a₂, b₂) := by
  unfold phaseDampBilateralMat
  have hterm : ∀ i j : Fin 2,
      ((phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j) * M *
        (phaseDampKraus γ i ⊗ₖ phaseDampKraus γ j)ᴴ) (a₁, b₁) (a₂, b₂) =
      (phaseDampKraus γ i a₁ a₁ * star (phaseDampKraus γ i a₂ a₂)) *
      (phaseDampKraus γ j b₁ b₁ * star (phaseDampKraus γ j b₂ b₂)) *
      M (a₁, b₁) (a₂, b₂) := by
    intro i j
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.kroneckerMap_apply,
      Fintype.sum_prod_type]
    rw [Finset.sum_eq_single a₂]
    · rw [Finset.sum_eq_single b₂]
      · rw [Finset.sum_eq_single a₁]
        · rw [Finset.sum_eq_single b₁]
          · simp [star_mul]; ring
          · intro b' _ hb'; simp [phaseDampKraus_offdiag γ j (Ne.symm hb')]
          · simp
        · intro a' _ ha'
          apply Finset.sum_eq_zero; intro b' _
          simp [phaseDampKraus_offdiag γ i (Ne.symm ha')]
        · simp
      · intro b' _ hb'; simp [phaseDampKraus_offdiag γ j (Ne.symm hb')]
      · simp
    · intro a' _ ha'
      apply Finset.sum_eq_zero; intro b' _
      simp [phaseDampKraus_offdiag γ i (Ne.symm ha')]
    · simp
  simp only [Matrix.sum_apply, hterm, ← Finset.sum_mul, ← Finset.mul_sum]
  have h1d : ∀ x y : Fin 2,
      ∑ i : Fin 2, phaseDampKraus γ i x x * star (phaseDampKraus γ i y y) =
        if x = y then (1 : ℂ) else ((Real.sqrt (1 - γ) : ℝ) : ℂ) := by
    intro x y
    rw [Fin.sum_univ_two]
    fin_cases x <;> fin_cases y
    · simp [phaseDampKraus]
    · simp [phaseDampKraus]
    · simp [phaseDampKraus]
    · simp [phaseDampKraus]
      apply Complex.ext
      · simp; rw [Real.mul_self_sqrt (by linarith), Real.mul_self_sqrt hγ0]; ring
      · simp
  rw [h1d a₁ a₂, h1d b₁ b₂]

/-- **Eq. (3.2) (p. 8)**: Under bilateral phase damping Eq. (3.1) with rate `γ ∈ [0, 1]`,
`nonXState r s c` evolves exactly into `nonXState (dampR γ r) (dampR γ s) (dampC γ c)`. -/
theorem phaseDamp_nonXState_eq (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (r s c : Fin 3 → ℝ) (hpsd : (nonXMat r s c).PosSemidef) :
    (phaseDampBilateral γ hγ0 hγ1 (nonXState r s c hpsd)).m =
      nonXMat (dampR γ r) (dampR γ s) (dampC γ c) := by
  have hsq1 : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ := Real.mul_self_sqrt (by linarith)
  have hsqC : ((Real.sqrt (1 - γ) : ℝ) : ℂ) * ((Real.sqrt (1 - γ) : ℝ) : ℂ) =
      ((1 - γ : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul, hsq1]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  change phaseDampBilateralMat γ (nonXMat r s c) (a₁, b₁) (a₂, b₂) = _
  rw [phaseDampBilateralMat_apply γ hγ0 hγ1]
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
    (simp [nonXMat, dampR, dampC, hsqC]; first | done | (ring; done) | (apply Complex.ext <;> (simp; ring)))

/-- **Eqs. (3.3)–(3.5) (p. 8)**: Exact marginal entropies and quantum mutual information of a
phase-damped two-qubit state `ρ̃ = phaseDampBilateral γ ρ`. -/
theorem phaseDamp_marginals_and_mutualInfo (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (r s c : Fin 3 → ℝ) (hpsd : (nonXMat r s c).PosSemidef) :
    let ρt := phaseDampBilateral γ hγ0 hγ1 (nonXState r s c hpsd)
    let rt_norm := Real.sqrt (vecNormSq r - γ * r 0 ^ 2 - γ * r 1 ^ 2)
    let st_norm := Real.sqrt (vecNormSq s - γ * s 0 ^ 2 - γ * s 1 ^ 2)
    S_bit ρt.traceRight = 1 - HEps 0 rt_norm ∧
    S_bit ρt.traceLeft = 1 - HEps 0 st_norm ∧
    I_bit ρt = 2 - HEps 0 rt_norm - HEps 0 st_norm - S_bit ρt := by
  intro ρt rt_norm st_norm
  have hpsd_t : (nonXMat (dampR γ r) (dampR γ s) (dampC γ c)).PosSemidef := by
    rw [← phaseDamp_nonXState_eq γ hγ0 hγ1 r s c hpsd]
    exact ρt.psd
  have hEq : ρt = nonXState (dampR γ r) (dampR γ s) (dampC γ c) hpsd_t := by
    apply MState.ext; apply Subtype.ext
    exact phaseDamp_nonXState_eq γ hγ0 hγ1 r s c hpsd
  have hr_eq : vecNorm (dampR γ r) = rt_norm := by
    unfold vecNorm vecNormSq dampR
    dsimp only [rt_norm]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - γ)]
    unfold vecNormSq; ring
  have hs_eq : vecNorm (dampR γ s) = st_norm := by
    unfold vecNorm vecNormSq dampR
    dsimp only [st_norm]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - γ)]
    unfold vecNormSq; ring
  obtain ⟨_, _, _, _, hSR, hSL, hI⟩ :=
    nonXState_marginals_and_mutualInfo (dampR γ r) (dampR γ s) (dampC γ c) hpsd_t
  rw [← hEq, hr_eq] at hSR
  rw [← hEq, hs_eq] at hSL
  rw [← hEq, hr_eq, hs_eq] at hI
  exact ⟨hSR, hSL, hI⟩

/-- **Repair `s001` for Sec. 3, Eq. (3.10) (p. 9)**:
Repaired general phase-damped quantum discord identity restoring the missing
`- H_{ε=0}(√(|s|² - γ s₁² - γ s₂²))` term omitted from printed Eq. (3.10). -/
theorem repair_s001_eq310_exact (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (r s c : Fin 3 → ℝ) (hpsd : (nonXMat r s c).PosSemidef) :
    let ρt := phaseDampBilateral γ hγ0 hγ1 (nonXState r s c hpsd)
    let rt_norm := Real.sqrt (vecNormSq r - γ * r 0 ^ 2 - γ * r 1 ^ 2)
    let st_norm := Real.sqrt (vecNormSq s - γ * s 0 ^ 2 - γ * s 1 ^ 2)
    D_bit ρt = 2 - HEps 0 st_norm - S_bit ρt - (J_bit ρt + HEps 0 rt_norm) := by
  intro ρt rt_norm st_norm
  obtain ⟨_, _, hI⟩ := phaseDamp_marginals_and_mutualInfo γ hγ0 hγ1 r s c hpsd
  have hD : D_bit ρt = I_bit ρt - J_bit ρt := by unfold D_bit I_bit J_bit quantumDiscord; ring
  linarith

/-- **Confirmed Erratum `e002` (Sec. 3, Eq. (3.10), p. 9)**:
Printed Eq. (3.10) `Q(ρ̃) = 2 + ∑ λ̃_i log₂ λ̃_i - max G̃(z)` omits `- H_{ε=0}(|s̃|)` from
`I(ρ̃) - C(ρ̃)` (Eq. (3.5) minus Eq. (3.8)). For the product state `r = 0, s = (0, 0, 1/2), c = 0`
at any decoherence rate `γ ∈ [0, 1]`, true `D_bit ρ̃ = 0` and `max G̃ = 0`, whereas printed
Eq. (3.10) evaluates to `2 - S_bit ρ̃ - max G̃ = H_{ε=0}(1/2) > 0 ≠ 0`. -/
theorem erratum_eq310_missing_s_entropy (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∃ hpsd : (nonXMat 0 ![0, 0, 1 / 2] 0).PosSemidef,
      let ρt := phaseDampBilateral γ hγ0 hγ1 (nonXState 0 ![0, 0, 1 / 2] 0 hpsd)
      let maxGt := J_bit ρt + HEps 0 (vecNorm (dampR γ 0))
      D_bit ρt = 0 ∧
      2 - S_bit ρt - maxGt = HEps 0 (1 / 2) ∧
      0 < HEps 0 (1 / 2) ∧
      D_bit ρt ≠ 2 - S_bit ρt - maxGt := by
  obtain ⟨⟨hpsd0, hD0, _, _⟩, _⟩ := erratum_theorem2_3_partB_refuted
  have hc0 : (![0, 0, 0] : Fin 3 → ℝ) = 0 := by ext i; fin_cases i <;> rfl
  have hpsd : (nonXMat 0 ![0, 0, 1 / 2] 0).PosSemidef := by rwa [← hc0]
  refine ⟨hpsd, ?_⟩
  intro ρt maxGt
  have hfixed : ρt = nonXState 0 ![0, 0, 1 / 2] ![0, 0, 0] hpsd0 := by
    apply MState.ext; apply Subtype.ext
    change (phaseDampBilateral γ hγ0 hγ1 (nonXState 0 ![0, 0, 1 / 2] 0 hpsd)).m = _
    rw [phaseDamp_nonXState_eq γ hγ0 hγ1]
    have hr : dampR γ 0 = 0 := by ext i; fin_cases i <;> simp [dampR]
    have hs : dampR γ ![0, 0, 1 / 2] = ![0, 0, 1 / 2] := by ext i; fin_cases i <;> simp [dampR]
    have hc : dampC γ 0 = ![0, 0, 0] := by ext i; fin_cases i <;> simp [dampC]
    rw [hr, hs, hc]
    rfl
  have hD : D_bit ρt = 0 := by rw [hfixed]; exact hD0
  have hrep := repair_s001_eq310_exact γ hγ0 hγ1 0 ![0, 0, 1 / 2] 0 hpsd
  have hrn : vecNorm (dampR γ 0) = Real.sqrt (vecNormSq (0 : Fin 3 → ℝ) - γ * (0 : Fin 3 → ℝ) 0 ^ 2 -
      γ * (0 : Fin 3 → ℝ) 1 ^ 2) := by
    unfold vecNorm vecNormSq dampR; simp
  have hsn : Real.sqrt (vecNormSq ![0, 0, 1 / 2] - γ * (![0, 0, 1 / 2] : Fin 3 → ℝ) 0 ^ 2 -
      γ * (![0, 0, 1 / 2] : Fin 3 → ℝ) 1 ^ 2) = 1 / 2 := by
    unfold vecNormSq
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]
    rw [show (0 : ℝ) ^ 2 + 0 ^ 2 + (1 / 2 : ℝ) ^ 2 - γ * 0 ^ 2 - γ * 0 ^ 2 = (1 / 2) ^ 2 by ring,
      Real.sqrt_sq (by norm_num)]
  have hH_pos : 0 < HEps 0 (1 / 2) := by
    have hhalf : (1 / 2 : ℝ) = Real.sqrt (1 / 4) := by
      rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hhalf]
    have hlt : HEps 0 (Real.sqrt 0) < HEps 0 (Real.sqrt (1 / 4)) :=
      HEps0_sqrt_strictMono_and_convex.1
        (show (0 : ℝ) ∈ Set.Icc 0 1 by norm_num)
        (show (1 / 4 : ℝ) ∈ Set.Icc 0 1 by norm_num) (by norm_num)
    rwa [Real.sqrt_zero, HEps_zero_zero] at hlt
  have hdiff : 2 - S_bit ρt - maxGt = HEps 0 (1 / 2) := by
    dsimp only [maxGt]
    rw [hrn]
    rw [hsn] at hrep
    linarith
  exact ⟨hD, hdiff, hH_pos, by linarith⟩

/-! ### Section 2: Werner State under Phase Damping (Eqs. (3.11)–(3.15)) -/

/-- Exact characteristic polynomial of the phase-damped Werner state Eq. (3.11):
`ρ̃ = (1/4)(I ⊗ I - c σ₃ ⊗ σ₃ - c(1 - γ)(σ₁ ⊗ σ₁ + σ₂ ⊗ σ₂))`. -/
private lemma werner_phaseDamp_charpoly (c γ : ℝ) :
    (nonXMat 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c]).charpoly =
      (Polynomial.X - Polynomial.C (((1 - c) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - c) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 + 3 * c - 2 * c * γ) / 4 : ℝ) : ℂ)) *
      (Polynomial.X - Polynomial.C (((1 - c + 2 * c * γ) / 4 : ℝ) : ℂ)) := by
  have hdiag_blk : nonXMat 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c] =
      Matrix.of fun a b =>
        match a, b with
        | (0, 0), (0, 0) => (((1 - c) / 4 : ℝ) : ℂ)
        | (0, 1), (0, 1) => (((1 + c) / 4 : ℝ) : ℂ)
        | (0, 1), (1, 0) => (((-(1 - γ) * c / 2 : ℝ)) : ℂ)
        | (1, 0), (0, 1) => (((-(1 - γ) * c / 2 : ℝ)) : ℂ)
        | (1, 0), (1, 0) => (((1 + c) / 4 : ℝ) : ℂ)
        | (1, 1), (1, 1) => (((1 - c) / 4 : ℝ) : ℂ)
        | _, _ => 0 := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      (simp only [nonXMat, Matrix.of_apply, Pi.zero_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons];
       apply Complex.ext
       · first | (simp; done) | (simp; ring)
       · simp)
  rw [(Matrix.charpoly_reindex finProdFinEquiv _).symm]
  -- Expand 4x4 charpoly directly!
  rw [hdiag_blk]
  have hexp := charpoly_fin4_expand
    (Matrix.reindex finProdFinEquiv finProdFinEquiv (Matrix.of fun a b : Fin 2 × Fin 2 =>
      match a, b with
      | (0, 0), (0, 0) => (((1 - c) / 4 : ℝ) : ℂ)
      | (0, 1), (0, 1) => (((1 + c) / 4 : ℝ) : ℂ)
      | (0, 1), (1, 0) => (((-(1 - γ) * c / 2 : ℝ)) : ℂ)
      | (1, 0), (0, 1) => (((-(1 - γ) * c / 2 : ℝ)) : ℂ)
      | (1, 0), (1, 0) => (((1 + c) / 4 : ℝ) : ℂ)
      | (1, 1), (1, 1) => (((1 - c) / 4 : ℝ) : ℂ)
      | _, _ => 0))
  rw [hexp]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, finProdFinEquiv_symm_vals.1,
    finProdFinEquiv_symm_vals.2.1, finProdFinEquiv_symm_vals.2.2.1, finProdFinEquiv_symm_vals.2.2.2,
    Matrix.of_apply]
  have hdiv4 : ∀ x : ℝ, ((x / 4 : ℝ) : ℂ) = (x : ℂ) * (4⁻¹ : ℂ) := fun x => by push_cast; ring
  have hdiv2 : ∀ x : ℝ, ((x / 2 : ℝ) : ℂ) = (2 * x : ℂ) * (4⁻¹ : ℂ) := fun x => by push_cast; ring
  simp only [hdiv4, hdiv2, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_neg, Complex.ofReal_one, Complex.ofReal_ofNat, map_add, map_sub, map_mul,
    map_neg, map_one, map_ofNat, map_zero, zero_mul, mul_zero, add_zero, sub_zero, neg_zero]
  ring

/-- The Werner-state discord decay function `T(c, γ) = Q(ρ) - Q(ρ̃)` of Eq. (3.14). -/
noncomputable def wernerDecayT (c γ : ℝ) : ℝ :=
  ((1 - c) / 4) * Real.logb 2 (1 - c) +
  ((1 + 3 * c) / 4) * Real.logb 2 (1 + 3 * c) -
  ((1 + 3 * c - 2 * c * γ) / 4) * Real.logb 2 (1 + 3 * c - 2 * c * γ) -
  ((1 - c + 2 * c * γ) / 4) * Real.logb 2 (1 - c + 2 * c * γ)

/-- Helper: exact general-POVM classical correlation `J_bit ρ̃ = H_0(c)` (Eq. (3.12)) for the
phase-damped Werner state `nonXState 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c]`. -/
private lemma werner_phaseDamp_J_bit (c γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hc_le1 : |c| ≤ 1)
    (hpsd_t : (nonXMat 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c]).PosSemidef) :
    J_bit (nonXState 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c] hpsd_t) = HEps 0 c := by
  let ρt := nonXState 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c] hpsd_t
  obtain ⟨_, _, _, _, hSR, _, _⟩ :=
    nonXState_marginals_and_mutualInfo 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c] hpsd_t
  have hr0 : vecNorm (0 : Fin 3 → ℝ) = 0 := by unfold vecNorm vecNormSq; simp
  rw [hr0, HEps_zero_zero, sub_zero] at hSR
  apply le_antisymm
  · unfold J_bit
    rw [div_le_iff₀ (Real.log_pos (by norm_num))]
    apply classicalCorr_le_of_forall_povmHolevo_le
    intro n Λ
    rw [← div_le_iff₀ (Real.log_pos (by norm_num))]
    have hdecomp : ∀ x : Fin n, ∃ α : ℝ, ∃ w : Fin 3 → ℝ,
        0 ≤ α ∧ vecNormSq w ≤ 1 ∧ (Λ.mats x).mat = (α : ℂ) • blochQubitMat w :=
      fun x => qubit_psd_bloch_decomp (Λ.mats x) (Λ.nonneg x)
    choose α w hα hw hE using hdecomp
    obtain ⟨hsum_α, _⟩ := povm_bloch_sum_eq Λ α w hE
    have hterm_eq : ∀ x : Fin n,
        ((povmOutcomeProb ρt Λ x : ℝ) * Sᵥₙ (postState ρt Λ x)) / Real.log 2 =
          (α x / 2) * (1 - HEps 0 (vecNorm (fun i =>
            (![-(1 - γ) * c, -(1 - γ) * c, -c] : Fin 3 → ℝ) i * w x i))) := by
      intro x
      have h := (nonXState_effect_condEnt_exact 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c] hpsd_t
        Λ x (α x) (w x) (hα x) (hE x)).2.2
      have hu0 : vecDot 0 (w x) = 0 := by unfold vecDot; simp
      rw [hu0] at h
      simp only [Pi.zero_apply, zero_add, add_zero, Real.logb_one, mul_zero] at h
      exact h
    have hhol : povmHolevo ρt Λ / Real.log 2 =
        ∑ x : Fin n, (α x / 2) * HEps 0 (vecNorm (fun i =>
          (![-(1 - γ) * c, -(1 - γ) * c, -c] : Fin 3 → ℝ) i * w x i)) := by
      unfold povmHolevo
      rw [sub_div, Finset.sum_div]
      change S_bit ρt.traceRight - _ = _
      rw [hSR]
      simp only [hterm_eq, mul_sub, mul_one, Finset.sum_sub_distrib, hsum_α]
      ring
    rw [hhol]
    have hpt : ∀ x : Fin n,
        HEps 0 (vecNorm (fun i => (![-(1 - γ) * c, -(1 - γ) * c, -c] : Fin 3 → ℝ) i * w x i)) ≤
          HEps 0 c := by
      intro x
      have hsq_le : vecNormSq (fun i =>
          (![-(1 - γ) * c, -(1 - γ) * c, -c] : Fin 3 → ℝ) i * w x i) ≤ c ^ 2 := by
        unfold vecNormSq
        simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
          Matrix.head_cons, Matrix.tail_cons]
        have h1g : (1 - γ) ^ 2 ≤ 1 := by nlinarith
        have hwx := hw x; unfold vecNormSq at hwx
        have hrew : (-(1 - γ) * c * w x 0) ^ 2 + (-(1 - γ) * c * w x 1) ^ 2 + (-c * w x 2) ^ 2 =
            c ^ 2 * ((1 - γ) ^ 2 * (w x 0 ^ 2 + w x 1 ^ 2) + w x 2 ^ 2) := by ring
        rw [hrew]
        have hinner : (1 - γ) ^ 2 * (w x 0 ^ 2 + w x 1 ^ 2) + w x 2 ^ 2 ≤ 1 := by
          nlinarith [sq_nonneg (w x 0), sq_nonneg (w x 1), h1g, hwx]
        nlinarith [sq_nonneg c, hinner]
      have hc2_le1 : c ^ 2 ≤ 1 := by nlinarith [abs_le.mp hc_le1]
      have hmono := HEps0_sqrt_strictMono_and_convex.1.monotoneOn
      have hstep := hmono ⟨by unfold vecNormSq; positivity, hsq_le.trans hc2_le1⟩
        ⟨sq_nonneg c, hc2_le1⟩ hsq_le
      dsimp only at hstep
      rw [Real.sqrt_sq_eq_abs, HEps_abs] at hstep
      exact hstep
    calc ∑ x : Fin n, (α x / 2) * HEps 0 (vecNorm (fun i =>
            (![-(1 - γ) * c, -(1 - γ) * c, -c] : Fin 3 → ℝ) i * w x i))
        ≤ ∑ x : Fin n, (α x / 2) * HEps 0 c :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hpt x) (by linarith [hα x])
      _ = HEps 0 c := by rw [← Finset.sum_mul, hsum_α, one_mul]
  · let ez : Fin 3 → ℝ := ![0, 0, 1]
    have hez : vecNormSq ez = 1 := by unfold vecNormSq; norm_num [ez]
    have hge := classicalCorr_ge_povmHolevo ρt (blochProjPOVM ez hez)
    have hproj := nonXState_projMeas_exact 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c] ez hpsd_t hez
    have hGz : GFunc 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c] ez = HEps 0 c := by
      unfold GFunc
      have hsz : vecDot 0 ez = 0 := by unfold vecDot; simp
      have hvp : vecNorm (fun i => (0 : Fin 3 → ℝ) i +
          (![-(1 - γ) * c, -(1 - γ) * c, -c] : Fin 3 → ℝ) i * ez i) = |c| := by
        unfold vecNorm vecNormSq; simp [ez, Real.sqrt_sq_eq_abs]
      have hvm : vecNorm (fun i => (0 : Fin 3 → ℝ) i -
          (![-(1 - γ) * c, -(1 - γ) * c, -c] : Fin 3 → ℝ) i * ez i) = |c| := by
        unfold vecNorm vecNormSq; simp [ez, Real.sqrt_sq_eq_abs]
      rw [hsz, neg_zero, HEps_zero_zero, hvp, hvm, HEps_abs]
      ring
    rw [hr0, HEps_zero_zero, hGz] at hproj
    unfold J_bit
    have : HEps 0 c = povmHolevo ρt (blochProjPOVM ez hez) / Real.log 2 := by linarith
    rw [this]
    exact div_le_div_of_nonneg_right hge (Real.log_pos (by norm_num)).le

/-- **Eqs. (3.11)–(3.14) (p. 9)**: For the Werner state `ρ = (1/4)(I - c ∑ σ_i ⊗ σ_i)`
under bilateral phase damping `γ ∈ [0, 1]`:
1. `J_bit ρ̃ = H_{ε=0}(c)` (Eq. (3.12), over ALL finite-outcome POVMs);
2. `D_bit ρ̃ = ((1 + 3c - 2cγ)/4) log₂(1 + 3c - 2cγ) + ((1 - c + 2cγ)/4) log₂(1 - c + 2cγ) - ((1 + c)/2) log₂(1 + c)` (Eq. (3.13));
3. `D_bit ρ - D_bit ρ̃ = wernerDecayT c γ` (Eq. (3.14)). -/
theorem werner_phaseDamp_exact (c γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hpsd : (nonXMat 0 0 (fun _ => -c)).PosSemidef) :
    let ρ := nonXState 0 0 (fun _ => -c) hpsd
    let ρt := phaseDampBilateral γ hγ0 hγ1 ρ
    J_bit ρt = HEps 0 c ∧
    D_bit ρt =
      ((1 + 3 * c - 2 * c * γ) / 4) * Real.logb 2 (1 + 3 * c - 2 * c * γ) +
      ((1 - c + 2 * c * γ) / 4) * Real.logb 2 (1 - c + 2 * c * γ) -
      ((1 + c) / 2) * Real.logb 2 (1 + c) ∧
    D_bit ρ - D_bit ρt = wernerDecayT c γ := by
  intro ρ ρt
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  have hc_vec : dampC γ (fun _ => -c) = ![-(1 - γ) * c, -(1 - γ) * c, -c] := by
    ext i; fin_cases i <;> (simp [dampC]; try ring)
  have hr_vec : dampR γ 0 = 0 := by ext i; fin_cases i <;> simp [dampR]
  have hpsd_t : (nonXMat 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c]).PosSemidef := by
    have hm := phaseDamp_nonXState_eq γ hγ0 hγ1 0 0 (fun _ => -c) hpsd
    rw [hr_vec, hc_vec] at hm
    rw [← hm]; exact ρt.psd
  have hEq : ρt = nonXState 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c] hpsd_t := by
    apply MState.ext; apply Subtype.ext
    have hm := phaseDamp_nonXState_eq γ hγ0 hγ1 0 0 (fun _ => -c) hpsd
    rwa [hr_vec, hc_vec] at hm
  have hspec := Sᵥₙ_fin2x2_eq_of_charpoly ρt _ _ _ _ (by rw [hEq]; exact werner_phaseDamp_charpoly c γ)
  obtain ⟨hl1, _, hl3, hl4, hS⟩ := hspec
  have hspec0 := Sᵥₙ_fin2x2_eq_of_charpoly ρ _ _ _ _ (by
    have h := werner_phaseDamp_charpoly c 0
    have h0 : (![-(1 - 0) * c, -(1 - 0) * c, -c] : Fin 3 → ℝ) = fun _ => -c := by
      ext i; fin_cases i <;> simp
    rw [h0] at h
    exact h)
  have hc_le1 : |c| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [hspec0.1, hspec0.2.2.1]
  have h2_sub_S : 2 - S_bit ρt =
      ((1 - c) / 2) * Real.logb 2 (1 - c) +
      ((1 + 3 * c - 2 * c * γ) / 4) * Real.logb 2 (1 + 3 * c - 2 * c * γ) +
      ((1 - c + 2 * c * γ) / 4) * Real.logb 2 (1 - c + 2 * c * γ) := by
    have hscale4 : ∀ a : ℝ, 0 ≤ a →
        Real.negMulLog (a / 4) = (1 / 4) * Real.negMulLog a + (a / 2) * Real.log 2 := by
      intro a ha
      by_cases ha0 : a = 0
      · simp [ha0, Real.negMulLog]
      · have hap : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
        unfold Real.negMulLog
        rw [Real.log_div hap.ne' (by norm_num : (4 : ℝ) ≠ 0),
          show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; ring
    unfold S_bit Real.logb
    rw [hS, hscale4 _ (by linarith), hscale4 _ (by linarith), hscale4 _ (by linarith)]
    unfold Real.negMulLog
    field_simp [hlog2]
    ring
  obtain ⟨_, _, _, _, _, _, hI⟩ :=
    nonXState_marginals_and_mutualInfo 0 0 ![-(1 - γ) * c, -(1 - γ) * c, -c] hpsd_t
  rw [← hEq] at hI
  have hr0 : vecNorm (0 : Fin 3 → ℝ) = 0 := by unfold vecNorm vecNormSq; simp
  have hJ_eq : J_bit ρt = HEps 0 c := by
    rw [hEq]
    exact werner_phaseDamp_J_bit c γ hγ0 hγ1 hc_le1 hpsd_t
  have hD_t : D_bit ρt =
      ((1 + 3 * c - 2 * c * γ) / 4) * Real.logb 2 (1 + 3 * c - 2 * c * γ) +
      ((1 - c + 2 * c * γ) / 4) * Real.logb 2 (1 - c + 2 * c * γ) -
      ((1 + c) / 2) * Real.logb 2 (1 + c) := by
    have hD_eq : D_bit ρt = I_bit ρt - J_bit ρt := by unfold D_bit I_bit J_bit quantumDiscord; ring
    rw [hD_eq, hI, hr0, HEps_zero_zero, hJ_eq]
    have hH : HEps 0 c = ((1 + c) / 2) * Real.logb 2 (1 + c) +
        ((1 - c) / 2) * Real.logb 2 (1 - c) := by
      rw [HEps_eq_logb]; simp only [add_zero]; ring
    rw [hH]
    linear_combination h2_sub_S
  have hD0 := theorem2_1_special_cases.2 (-c) hpsd
  have hD_diff : D_bit ρ - D_bit ρt = wernerDecayT c γ := by
    rw [hD0, hD_t]
    unfold wernerDecayT
    have h1 : 1 - 3 * -c = 1 + 3 * c := by ring
    have h2 : 1 - -c = 1 + c := by ring
    have h3 : 1 + -c = 1 - c := by ring
    rw [h1, h2, h3]
    ring
  exact ⟨hJ_eq, hD_t, hD_diff⟩

/-- **Eq. (3.15) (p. 9)**: For every Werner parameter `c ∈ [-1/3, 1]` and decoherence rate
`γ ∈ (0, 1)`:
1. `wernerDecayT c` has exact derivative `(c / 2) * log₂((1 + 3c - 2cγ) / (1 - c + 2cγ))`;
2. Whenever `c ≠ 0`, `∂T/∂γ > 0` on `(0, 1)`, so `wernerDecayT c` is strictly increasing on `[0, 1]`
   and `Q(ρ̃) < Q(ρ)` for every `γ ∈ (0, 1]` (while at `c = 0`, `T(0, γ) = 0` identically). -/
theorem werner_phaseDamp_deriv_and_decay (c : ℝ) (hc1 : -(1 / 3 : ℝ) ≤ c) (hc2 : c ≤ 1) :
    (∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (wernerDecayT c)
        ((c / 2) * Real.logb 2 ((1 + 3 * c - 2 * c * γ) / (1 - c + 2 * c * γ))) γ) ∧
    (c ≠ 0 → StrictMonoOn (wernerDecayT c) (Set.Icc 0 1) ∧
      ∀ γ ∈ Set.Ioc (0 : ℝ) 1, 0 < wernerDecayT c γ) ∧
    (c = 0 → ∀ γ, wernerDecayT c γ = 0) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hpos_args : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      0 < 1 + 3 * c - 2 * c * γ ∧ 0 < 1 - c + 2 * c * γ := by
    intro γ hγ
    constructor <;> nlinarith [hγ.1, hγ.2]
  have hderiv : ∀ γ ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt (wernerDecayT c)
        ((c / 2) * Real.logb 2 ((1 + 3 * c - 2 * c * γ) / (1 - c + 2 * c * γ))) γ := by
    intro γ hγ
    obtain ⟨hA, hB⟩ := hpos_args γ hγ
    have hrew : wernerDecayT c = fun t =>
        ((1 - c) / 4) * Real.logb 2 (1 - c) + ((1 + 3 * c) / 4) * Real.logb 2 (1 + 3 * c) +
        (1 / (4 * Real.log 2)) *
          (Real.negMulLog (1 + 3 * c - 2 * c * t) + Real.negMulLog (1 - c + 2 * c * t)) := by
      ext t; unfold wernerDecayT Real.logb Real.negMulLog; ring
    rw [hrew]
    have hdA : HasDerivAt (fun t => Real.negMulLog (1 + 3 * c - 2 * c * t))
        (-(Real.log (1 + 3 * c - 2 * c * γ) + 1) * (-2 * c)) γ := by
      have ha : HasDerivAt (fun t => 1 + 3 * c - 2 * c * t) (-2 * c) γ := by
        have := (hasDerivAt_const γ (1 + 3 * c)).fun_sub ((hasDerivAt_id' γ).const_mul (2 * c))
        convert this using 1; ring
      have hnl : HasDerivAt Real.negMulLog (-(Real.log (1 + 3 * c - 2 * c * γ) + 1))
          (1 + 3 * c - 2 * c * γ) := by
        have hd := ((hasDerivAt_id' (1 + 3 * c - 2 * c * γ)).fun_neg).fun_mul (Real.hasDerivAt_log hA.ne')
        convert hd using 1
        · ext x; simp [Real.negMulLog]
        · have hinv : (1 + 3 * c - 2 * c * γ) * (1 + 3 * c - 2 * c * γ)⁻¹ = 1 :=
            mul_inv_cancel₀ hA.ne'
          linarith
      exact hnl.comp γ ha
    have hdB : HasDerivAt (fun t => Real.negMulLog (1 - c + 2 * c * t))
        (-(Real.log (1 - c + 2 * c * γ) + 1) * (2 * c)) γ := by
      have hb : HasDerivAt (fun t => 1 - c + 2 * c * t) (2 * c) γ := by
        have := (hasDerivAt_const γ (1 - c)).fun_add ((hasDerivAt_id' γ).const_mul (2 * c))
        convert this using 1; ring
      have hnl : HasDerivAt Real.negMulLog (-(Real.log (1 - c + 2 * c * γ) + 1))
          (1 - c + 2 * c * γ) := by
        have hd := ((hasDerivAt_id' (1 - c + 2 * c * γ)).fun_neg).fun_mul (Real.hasDerivAt_log hB.ne')
        convert hd using 1
        · ext x; simp [Real.negMulLog]
        · have hinv : (1 - c + 2 * c * γ) * (1 - c + 2 * c * γ)⁻¹ = 1 :=
            mul_inv_cancel₀ hB.ne'
          linarith
      exact hnl.comp γ hb
    have hfull := (hasDerivAt_const γ
        (((1 - c) / 4) * Real.logb 2 (1 - c) + ((1 + 3 * c) / 4) * Real.logb 2 (1 + 3 * c))).fun_add
      ((hdA.fun_add hdB).const_mul (1 / (4 * Real.log 2)))
    convert hfull using 1
    unfold Real.logb
    rw [Real.log_div hA.ne' hB.ne']
    field_simp [hlog2.ne']
    ring
  refine ⟨hderiv, ?_, ?_⟩
  · intro hc0
    have hcont : ContinuousOn (wernerDecayT c) (Set.Icc 0 1) := by
      have hrew : wernerDecayT c = fun t =>
          ((1 - c) / 4) * Real.logb 2 (1 - c) + ((1 + 3 * c) / 4) * Real.logb 2 (1 + 3 * c) +
          (1 / (4 * Real.log 2)) *
            (Real.negMulLog (1 + 3 * c - 2 * c * t) + Real.negMulLog (1 - c + 2 * c * t)) := by
        ext t; unfold wernerDecayT Real.logb Real.negMulLog; ring
      rw [hrew]
      exact (continuous_const.add (continuous_const.mul
        ((Real.continuous_negMulLog.comp (continuous_const.sub (continuous_const.mul continuous_id))).add
          (Real.continuous_negMulLog.comp (continuous_const.add (continuous_const.mul continuous_id)))))).continuousOn
    have hmono : StrictMonoOn (wernerDecayT c) (Set.Icc 0 1) := by
      apply strictMonoOn_of_deriv_pos (convex_Icc 0 1) hcont
      intro γ hγ
      rw [interior_Icc] at hγ
      rw [(hderiv γ hγ).deriv]
      obtain ⟨hA, hB⟩ := hpos_args γ hγ
      unfold Real.logb
      rcases lt_or_gt_of_ne hc0 with hcn | hcp
      · -- `c < 0`: `A < B`, so `log(A/B) < 0` and `c/2 < 0`, product `> 0`!
        have hAB : (1 + 3 * c - 2 * c * γ) / (1 - c + 2 * c * γ) < 1 := by
          rw [div_lt_one hB]; nlinarith [hγ.2]
        have hlog_neg : Real.log ((1 + 3 * c - 2 * c * γ) / (1 - c + 2 * c * γ)) < 0 :=
          Real.log_neg (div_pos hA hB) hAB
        have hdiv_neg : Real.log ((1 + 3 * c - 2 * c * γ) / (1 - c + 2 * c * γ)) / Real.log 2 < 0 :=
          div_neg_of_neg_of_pos hlog_neg hlog2
        nlinarith
      · -- `c > 0`: `A > B`, so `log(A/B) > 0` and `c/2 > 0`, product `> 0`!
        have hAB : 1 < (1 + 3 * c - 2 * c * γ) / (1 - c + 2 * c * γ) := by
          rw [one_lt_div hB]; nlinarith [hγ.2]
        have hlog_pos : 0 < Real.log ((1 + 3 * c - 2 * c * γ) / (1 - c + 2 * c * γ)) :=
          Real.log_pos hAB
        have hdiv_pos : 0 < Real.log ((1 + 3 * c - 2 * c * γ) / (1 - c + 2 * c * γ)) / Real.log 2 :=
          div_pos hlog_pos hlog2
        nlinarith
    have hT0 : wernerDecayT c 0 = 0 := by
      unfold wernerDecayT; ring_nf
    refine ⟨hmono, fun γ hγ => ?_⟩
    rw [← hT0]
    exact hmono (by norm_num) ⟨hγ.1.le, hγ.2⟩ hγ.1
  · intro hc0 γ
    subst hc0
    unfold wernerDecayT
    norm_num

/-! ### Section 3: Invariance for `c₁ = c₂ = 0, s = 0` (Eqs. (3.16)–(3.17)), Erratum `e003`, Repair `s002` -/

/-- **Eq. (3.16) (p. 10)**:
When `c₁ = c₂ = 0` and `s = 0`, bilateral phase damping preserves zero quantum discord identically
(`D_bit ρ̃ = D_bit ρ = 0`). -/
theorem phaseDamp_c12_zero_invariant (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (r : Fin 3 → ℝ) (c₃ : ℝ) (hpsd : (nonXMat r 0 ![0, 0, c₃]).PosSemidef) :
    let ρ := nonXState r 0 ![0, 0, c₃] hpsd
    let ρt := phaseDampBilateral γ hγ0 hγ1 ρ
    D_bit ρt = 0 ∧ D_bit ρt = D_bit ρ := by
  intro ρ ρt
  have hs0 : dampR γ 0 = 0 := by ext i; fin_cases i <;> simp [dampR]
  have hc0 : dampC γ ![0, 0, c₃] = ![0, 0, c₃] := by ext i; fin_cases i <;> simp [dampC]
  have hpsd_t : (nonXMat (dampR γ r) 0 ![0, 0, c₃]).PosSemidef := by
    have hm := phaseDamp_nonXState_eq γ hγ0 hγ1 r 0 ![0, 0, c₃] hpsd
    rw [hs0, hc0] at hm
    rw [← hm]; exact ρt.psd
  have hEq : ρt = nonXState (dampR γ r) 0 ![0, 0, c₃] hpsd_t := by
    apply MState.ext; apply Subtype.ext
    have hm := phaseDamp_nonXState_eq γ hγ0 hγ1 r 0 ![0, 0, c₃] hpsd
    rwa [hs0, hc0] at hm
  obtain ⟨_, hD0⟩ := theorem2_3_partA_exact r c₃ hpsd
  obtain ⟨_, hDt⟩ := theorem2_3_partA_exact (dampR γ r) c₃ hpsd_t
  rw [← hEq] at hDt
  exact ⟨hDt, by rw [hDt, hD0]⟩

/-- **Repair `s002` for Sec. 3, Eq. (3.17) (p. 10)**:
Corrected formula `max G̃(z) = (1/2)(H_0(ϱ̃_+) + H_0(ϱ̃_-))` with
`ϱ̃_± = √((r₁² + r₂²)(1 - γ) + (r₃ ± c₃)²)` (removing the spurious `1 +` in printed Eq. (3.17)). -/
theorem repair_s002_eq317_exact (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (r : Fin 3 → ℝ) (c₃ : ℝ) (hpsd : (nonXMat r 0 ![0, 0, c₃]).PosSemidef) :
    let ρ := nonXState r 0 ![0, 0, c₃] hpsd
    let ρt := phaseDampBilateral γ hγ0 hγ1 ρ
    let ϱtp := Real.sqrt ((r 0 ^ 2 + r 1 ^ 2) * (1 - γ) + (r 2 + c₃) ^ 2)
    let ϱtm := Real.sqrt ((r 0 ^ 2 + r 1 ^ 2) * (1 - γ) + (r 2 - c₃) ^ 2)
    J_bit ρt + HEps 0 (vecNorm (dampR γ r)) = (1 / 2) * (HEps 0 ϱtp + HEps 0 ϱtm) := by
  intro ρ ρt ϱtp ϱtm
  have hs0 : dampR γ 0 = 0 := by ext i; fin_cases i <;> simp [dampR]
  have hc0 : dampC γ ![0, 0, c₃] = ![0, 0, c₃] := by ext i; fin_cases i <;> simp [dampC]
  have hpsd_t : (nonXMat (dampR γ r) 0 ![0, 0, c₃]).PosSemidef := by
    have hm := phaseDamp_nonXState_eq γ hγ0 hγ1 r 0 ![0, 0, c₃] hpsd
    rw [hs0, hc0] at hm
    rw [← hm]; exact ρt.psd
  have hEq : ρt = nonXState (dampR γ r) 0 ![0, 0, c₃] hpsd_t := by
    apply MState.ext; apply Subtype.ext
    have hm := phaseDamp_nonXState_eq γ hγ0 hγ1 r 0 ![0, 0, c₃] hpsd
    rwa [hs0, hc0] at hm
  obtain ⟨hJt, _⟩ := theorem2_3_partA_exact (dampR γ r) c₃ hpsd_t
  rw [← hEq] at hJt
  have hϱp : Real.sqrt (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2 + (dampR γ r 2 + c₃) ^ 2) = ϱtp := by
    dsimp only [ϱtp, dampR]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - γ)]
    ring
  have hϱm : Real.sqrt (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2 + (dampR γ r 2 - c₃) ^ 2) = ϱtm := by
    dsimp only [ϱtm, dampR]
    congr 1
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, mul_pow, Real.sq_sqrt (by linarith : 0 ≤ 1 - γ)]
    ring
  rw [hϱp, hϱm] at hJt
  linarith

/-- **Confirmed Erratum `e003` (Sec. 3, Eq. (3.17), p. 10)**:
Eq. (3.17) prints `ϱ_± = [1 + √((r₁² + r₂²)(1 - γ) + (r₃ ± c₃)²)]` with a spurious `1 +` outside
the square root. Consequently:
1. `ϱ_± ≥ 1` identically (strictly `> 1` whenever the radicand is positive), putting `1 - ϱ_± < 0`
   outside the real domain of `log₂(1 - x)` in `H_{ε=0}(x)`;
2. Even at the maximally mixed state `r = 0, c₃ = 0`, printed `(1/2)(H_0(1) + H_0(1)) = 1 ≠ 0`
   disagrees with true `max G̃(z) = 0`. -/
theorem erratum_eq317_spurious_one (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    (∀ (r : Fin 3 → ℝ) (c₃ : ℝ),
      1 ≤ 1 + Real.sqrt ((r 0 ^ 2 + r 1 ^ 2) * (1 - γ) + (r 2 + c₃) ^ 2) ∧
      1 ≤ 1 + Real.sqrt ((r 0 ^ 2 + r 1 ^ 2) * (1 - γ) + (r 2 - c₃) ^ 2)) ∧
    (∃ hpsd : (nonXMat 0 0 ![0, 0, 0]).PosSemidef,
      let ρt := phaseDampBilateral γ hγ0 hγ1 (nonXState 0 0 ![0, 0, 0] hpsd)
      let ϱ_print := 1 + Real.sqrt ((0 ^ 2 + 0 ^ 2) * (1 - γ) + (0 + 0) ^ 2)
      J_bit ρt + HEps 0 (vecNorm (dampR γ 0)) = 0 ∧
      (1 / 2) * (HEps 0 ϱ_print + HEps 0 ϱ_print) = 1 ∧
      J_bit ρt + HEps 0 (vecNorm (dampR γ 0)) ≠
        (1 / 2) * (HEps 0 ϱ_print + HEps 0 ϱ_print)) := by
  constructor
  · intro r c₃
    exact ⟨by linarith [Real.sqrt_nonneg ((r 0 ^ 2 + r 1 ^ 2) * (1 - γ) + (r 2 + c₃) ^ 2)],
      by linarith [Real.sqrt_nonneg ((r 0 ^ 2 + r 1 ^ 2) * (1 - γ) + (r 2 - c₃) ^ 2)]⟩
  · have hpsd : (nonXMat 0 0 ![0, 0, 0]).PosSemidef := by
      have hdiag : nonXMat 0 0 ![0, 0, 0] = Matrix.diagonal (fun _ : Fin 2 × Fin 2 =>
          ((1 / 4 : ℝ) : ℂ)) := by
        ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
        fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
          (apply Complex.ext
           · simp [nonXMat]
           · simp [nonXMat])
      rw [hdiag, Matrix.posSemidef_diagonal_iff]
      intro _; simp
    refine ⟨hpsd, ?_⟩
    intro ρt ϱ_print
    have hrep := repair_s002_eq317_exact γ hγ0 hγ1 0 0 hpsd
    have htrue0 : J_bit ρt + HEps 0 (vecNorm (dampR γ 0)) = 0 := by
      rw [hrep]
      simp [HEps_zero_zero]
    have hprint1 : (1 / 2) * (HEps 0 ϱ_print + HEps 0 ϱ_print) = 1 := by
      have h1 : ϱ_print = 1 := by dsimp only [ϱ_print]; norm_num
      rw [h1, HEps_zero_one]; ring
    exact ⟨htrue0, hprint1, by rw [htrue0, hprint1]; norm_num⟩

/-! ### Section 4: Dynamics for `s = 0, c₃ = 0, c₁ = c₂ = c` (Eqs. (3.18)–(3.20)), Erratum `e004`, Repair `s003` -/

/-- **Sec. 3, p. 10 (`s = 0, c₃ = 0, c₁ = c₂ = c`, Eq. (3.18) structural evolution)**:
Under bilateral phase damping `γ ∈ [0, 1]`, the state `(r, 0, (c, c, 0))` remains inside the
Theorem 2.4 family with `(r̃, 0, ((1 - γ) c, (1 - γ) c, 0))` and exact joint entropy determined by
p. 10's eigenvalues `λ̃_{1..4} = (1 ± μ̃_±) / 4`. -/
theorem phaseDamp_c3_zero_evolved_state (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (r : Fin 3 → ℝ) (c : ℝ) (hpsd : (nonXMat r 0 ![c, c, 0]).PosSemidef) :
    let ρ := nonXState r 0 ![c, c, 0] hpsd
    let ρt := phaseDampBilateral γ hγ0 hγ1 ρ
    let rp2 := r 0 ^ 2 + r 1 ^ 2
    let ς := Real.sqrt (c ^ 4 * (1 - γ) ^ 4 + c ^ 2 * rp2 * (1 - γ) ^ 3)
    let μtp := Real.sqrt (2 * c ^ 2 * (1 - γ) ^ 2 + rp2 * (1 - γ) + r 2 ^ 2 + 2 * ς)
    let μtm := Real.sqrt (2 * c ^ 2 * (1 - γ) ^ 2 + rp2 * (1 - γ) + r 2 ^ 2 - 2 * ς)
    ρt.m = nonXMat (dampR γ r) 0 ![(1 - γ) * c, (1 - γ) * c, 0] ∧
    S_bit ρt = 2 - (1 / 2) * (HEps 0 μtp + HEps 0 μtm) := by
  intro ρ ρt rp2 ς μtp μtm
  have hs0 : dampR γ 0 = 0 := by ext i; fin_cases i <;> simp [dampR]
  have hc_t : dampC γ ![c, c, 0] = ![(1 - γ) * c, (1 - γ) * c, 0] := by
    ext i; fin_cases i <;> simp [dampC]
  have hm : ρt.m = nonXMat (dampR γ r) 0 ![(1 - γ) * c, (1 - γ) * c, 0] := by
    have h0 := phaseDamp_nonXState_eq γ hγ0 hγ1 r 0 ![c, c, 0] hpsd
    rwa [hs0, hc_t] at h0
  have hpsd_t : (nonXMat (dampR γ r) 0 ![(1 - γ) * c, (1 - γ) * c, 0]).PosSemidef := by
    rw [← hm]; exact ρt.psd
  have hEq : ρt = nonXState (dampR γ r) 0 ![(1 - γ) * c, (1 - γ) * c, 0] hpsd_t := by
    apply MState.ext; apply Subtype.ext; exact hm
  obtain ⟨hJt, hDt, _⟩ := theorem2_4_exact_discord (dampR γ r) ((1 - γ) * c) hpsd_t
  rw [← hEq] at hJt hDt
  have h1g : 0 ≤ 1 - γ := by linarith
  have hrp2_t : dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2 = rp2 * (1 - γ) := by
    dsimp only [dampR, rp2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow, Real.sq_sqrt h1g]
    ring
  have hς_eq : Real.sqrt (((1 - γ) * c) ^ 4 + ((1 - γ) * c) ^ 2 *
      (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2)) = ς := by
    rw [hrp2_t]; dsimp only [ς]; congr 1; ring
  have hμp : Real.sqrt (2 * ((1 - γ) * c) ^ 2 + (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2) +
      dampR γ r 2 ^ 2 + 2 * Real.sqrt (((1 - γ) * c) ^ 4 + ((1 - γ) * c) ^ 2 *
      (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2))) = μtp := by
    rw [hς_eq, hrp2_t]
    dsimp only [μtp, dampR]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; ring
  have hμm : Real.sqrt (2 * ((1 - γ) * c) ^ 2 + (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2) +
      dampR γ r 2 ^ 2 - 2 * Real.sqrt (((1 - γ) * c) ^ 4 + ((1 - γ) * c) ^ 2 *
      (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2))) = μtm := by
    rw [hς_eq, hrp2_t]
    dsimp only [μtm, dampR]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; ring
  rw [hμp, hμm] at hDt
  obtain ⟨_, _, _, _, _, _, hI⟩ :=
    nonXState_marginals_and_mutualInfo (dampR γ r) 0 ![(1 - γ) * c, (1 - γ) * c, 0] hpsd_t
  rw [← hEq] at hI
  have hs0_norm : vecNorm (0 : Fin 3 → ℝ) = 0 := by unfold vecNorm vecNormSq; simp
  rw [hs0_norm, HEps_zero_zero] at hI
  have hD_def : D_bit ρt = I_bit ρt - J_bit ρt := by unfold D_bit I_bit J_bit quantumDiscord; ring
  exact ⟨hm, by linarith⟩

/-- **Repair `s003` for Sec. 3, Eqs. (3.19)–(3.20) (pp. 10–11)**:
When `s = 0, c₃ = 0, c₁ = c₂ = c`, under bilateral phase damping `γ ∈ [0, 1]`, the exact
repaired discord difference `D_bit ρ - D_bit ρ̃` is:
`(1/2){ [H_0(α_+) + H_0(α_-) - H_0(β_+) - H_0(β_-)] - [H_0(μ̃_+) + H_0(μ̃_-) - H_0(σ̃_+) - H_0(σ̃_-)] }`
where `μ̃_± = √(2 c² (1 - γ)² + (r₁² + r₂²)(1 - γ) + r₃² ± 2 ς)` with
`ς = √(c⁴ (1 - γ)⁴ + c² (r₁² + r₂²)(1 - γ)³)` (matching p. 10's `λ̃_{1..4}`) and
`σ̃_± = √((1 - γ)(√(r₁² + r₂²) ± √(1 - γ) c)² + r₃²)`. -/
theorem repair_s003_eq320_exact (γ : ℝ) (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (r : Fin 3 → ℝ) (c : ℝ) (hpsd : (nonXMat r 0 ![c, c, 0]).PosSemidef) :
    let ρ := nonXState r 0 ![c, c, 0] hpsd
    let ρt := phaseDampBilateral γ hγ0 hγ1 ρ
    let rp2 := r 0 ^ 2 + r 1 ^ 2
    let rp := Real.sqrt rp2
    let αp := Real.sqrt (2 * c ^ 2 + rp2 + r 2 ^ 2 + 2 * Real.sqrt (c ^ 4 + c ^ 2 * rp2))
    let αm := Real.sqrt (2 * c ^ 2 + rp2 + r 2 ^ 2 - 2 * Real.sqrt (c ^ 4 + c ^ 2 * rp2))
    let βp := Real.sqrt ((rp + c) ^ 2 + r 2 ^ 2)
    let βm := Real.sqrt ((rp - c) ^ 2 + r 2 ^ 2)
    let ς := Real.sqrt (c ^ 4 * (1 - γ) ^ 4 + c ^ 2 * rp2 * (1 - γ) ^ 3)
    let μtp := Real.sqrt (2 * c ^ 2 * (1 - γ) ^ 2 + rp2 * (1 - γ) + r 2 ^ 2 + 2 * ς)
    let μtm := Real.sqrt (2 * c ^ 2 * (1 - γ) ^ 2 + rp2 * (1 - γ) + r 2 ^ 2 - 2 * ς)
    let σtp := Real.sqrt ((1 - γ) * (rp + Real.sqrt (1 - γ) * c) ^ 2 + r 2 ^ 2)
    let σtm := Real.sqrt ((1 - γ) * (rp - Real.sqrt (1 - γ) * c) ^ 2 + r 2 ^ 2)
    J_bit ρt + HEps 0 (vecNorm (dampR γ r)) = (1 / 2) * (HEps 0 σtp + HEps 0 σtm) ∧
    D_bit ρt = (1 / 2) * (HEps 0 μtp + HEps 0 μtm - HEps 0 σtp - HEps 0 σtm) ∧
    D_bit ρ - D_bit ρt =
      (1 / 2) * ((HEps 0 αp + HEps 0 αm - HEps 0 βp - HEps 0 βm) -
        (HEps 0 μtp + HEps 0 μtm - HEps 0 σtp - HEps 0 σtm)) := by
  intro ρ ρt rp2 rp αp αm βp βm ς μtp μtm σtp σtm
  have hs0 : dampR γ 0 = 0 := by ext i; fin_cases i <;> simp [dampR]
  have hc_t : dampC γ ![c, c, 0] = ![(1 - γ) * c, (1 - γ) * c, 0] := by
    ext i; fin_cases i <;> simp [dampC]
  have hpsd_t : (nonXMat (dampR γ r) 0 ![(1 - γ) * c, (1 - γ) * c, 0]).PosSemidef := by
    have hm := phaseDamp_nonXState_eq γ hγ0 hγ1 r 0 ![c, c, 0] hpsd
    rw [hs0, hc_t] at hm
    rw [← hm]; exact ρt.psd
  have hEq : ρt = nonXState (dampR γ r) 0 ![(1 - γ) * c, (1 - γ) * c, 0] hpsd_t := by
    apply MState.ext; apply Subtype.ext
    have hm := phaseDamp_nonXState_eq γ hγ0 hγ1 r 0 ![c, c, 0] hpsd
    rwa [hs0, hc_t] at hm
  obtain ⟨_, hD0, _⟩ := theorem2_4_exact_discord r c hpsd
  obtain ⟨hJt, hDt, _⟩ := theorem2_4_exact_discord (dampR γ r) ((1 - γ) * c) hpsd_t
  rw [← hEq] at hJt hDt
  have h1g : 0 ≤ 1 - γ := by linarith
  have hrp2_t : dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2 = rp2 * (1 - γ) := by
    dsimp only [dampR, rp2]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, mul_pow,
      Real.sq_sqrt h1g]
    ring
  have hrp_t : Real.sqrt (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2) = rp * Real.sqrt (1 - γ) := by
    rw [hrp2_t, Real.sqrt_mul (by dsimp only [rp2]; positivity)]
  have hς_eq : Real.sqrt (((1 - γ) * c) ^ 4 + ((1 - γ) * c) ^ 2 *
      (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2)) = ς := by
    rw [hrp2_t]; dsimp only [ς]; congr 1; ring
  have hμp : Real.sqrt (2 * ((1 - γ) * c) ^ 2 + (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2) +
      dampR γ r 2 ^ 2 + 2 * Real.sqrt (((1 - γ) * c) ^ 4 + ((1 - γ) * c) ^ 2 *
      (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2))) = μtp := by
    rw [hς_eq, hrp2_t]
    dsimp only [μtp, dampR]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; ring
  have hμm : Real.sqrt (2 * ((1 - γ) * c) ^ 2 + (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2) +
      dampR γ r 2 ^ 2 - 2 * Real.sqrt (((1 - γ) * c) ^ 4 + ((1 - γ) * c) ^ 2 *
      (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2))) = μtm := by
    rw [hς_eq, hrp2_t]
    dsimp only [μtm, dampR]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1; ring
  have hσp : Real.sqrt ((Real.sqrt (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2) + (1 - γ) * c) ^ 2 +
      dampR γ r 2 ^ 2) = σtp := by
    rw [hrp_t]
    dsimp only [σtp, dampR]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1
    have hsq : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt h1g
    have hfac : rp * Real.sqrt (1 - γ) + (1 - γ) * c =
        Real.sqrt (1 - γ) * (rp + Real.sqrt (1 - γ) * c) := by
      have hmul : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ := Real.mul_self_sqrt h1g
      linear_combination -c * hmul
    rw [hfac, mul_pow, hsq]
  have hσm : Real.sqrt ((Real.sqrt (dampR γ r 0 ^ 2 + dampR γ r 1 ^ 2) - (1 - γ) * c) ^ 2 +
      dampR γ r 2 ^ 2) = σtm := by
    rw [hrp_t]
    dsimp only [σtm, dampR]
    simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
    congr 1
    have hsq : Real.sqrt (1 - γ) ^ 2 = 1 - γ := Real.sq_sqrt h1g
    have hfac : rp * Real.sqrt (1 - γ) - (1 - γ) * c =
        Real.sqrt (1 - γ) * (rp - Real.sqrt (1 - γ) * c) := by
      have hmul : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ := Real.mul_self_sqrt h1g
      linear_combination c * hmul
    rw [hfac, mul_pow, hsq]
  rw [hσp, hσm] at hJt
  rw [hμp, hμm, hσp, hσm] at hDt
  refine ⟨by linarith, hDt, by rw [hD0, hDt]; ring⟩

/-- **Confirmed Erratum `e004` (Sec. 3, Eq. (3.20), p. 11)**:
On p. 11, Eq. (3.20) prints two algebraic errors for `s = 0, c₃ = 0, c₁ = c₂ = c` under phase
damping:
1. `μ_± = √(2 c² (1 - γ) + (r₁² + r₂²)(1 - γ) + r₃² ± 2 ς)` drops the square on `(1 - γ)` in
   the `2 c² (1 - γ)²` term (contradicting p. 10's own eigenvalues `λ̃_{1..4}` immediately above);
   for every `c ≠ 0` and `0 < γ < 1`, `μ_+` strictly exceeds the true `μ̃_+`.
2. `σ_± = √((1 - γ)((r₁ ± √(1 - γ) r₁ / rp)² + (r₂ ± √(1 - γ) r₂ / rp)²) + r₃²)` omits the factor
   `c` before `√(1 - γ)`; at Example 2's parameters `r = (1/10, 2/10, 1/4), c = 3/10, γ = 1/5`,
   printed `σ_+ > 1` (falling outside the `[-1, 1]` domain of `H_{ε=0}`) while true `σ̃_+ < 1`. -/
theorem erratum_eq320_mu_and_sigma :
    (∀ (r : Fin 3 → ℝ) (c γ : ℝ), c ≠ 0 → 0 < γ → γ < 1 →
      let rp2 := r 0 ^ 2 + r 1 ^ 2
      let ς := Real.sqrt (c ^ 4 * (1 - γ) ^ 4 + c ^ 2 * rp2 * (1 - γ) ^ 3)
      let μtp := Real.sqrt (2 * c ^ 2 * (1 - γ) ^ 2 + rp2 * (1 - γ) + r 2 ^ 2 + 2 * ς)
      let μ_print := Real.sqrt (2 * c ^ 2 * (1 - γ) + rp2 * (1 - γ) + r 2 ^ 2 + 2 * ς)
      μtp < μ_print) ∧
    (let r : Fin 3 → ℝ := ![1 / 10, 2 / 10, 1 / 4]
     let c : ℝ := 3 / 10
     let γ : ℝ := 1 / 5
     let rp := Real.sqrt (r 0 ^ 2 + r 1 ^ 2)
     let σtp := Real.sqrt ((1 - γ) * (rp + Real.sqrt (1 - γ) * c) ^ 2 + r 2 ^ 2)
     let σ_print := Real.sqrt ((1 - γ) * ((r 0 + Real.sqrt (1 - γ) * r 0 / rp) ^ 2 +
       (r 1 + Real.sqrt (1 - γ) * r 1 / rp) ^ 2) + r 2 ^ 2)
     σtp < 1 ∧ 1 < σ_print) := by
  constructor
  · intro r c γ hc hγ0 hγ1 rp2 ς μtp μ_print
    dsimp only [μtp, μ_print]
    apply Real.sqrt_lt_sqrt (by dsimp only [rp2]; nlinarith [sq_nonneg c, Real.sqrt_nonneg (c ^ 4 * (1 - γ) ^ 4 + c ^ 2 * rp2 * (1 - γ) ^ 3)])
    have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
    have hgt : (1 - γ) ^ 2 < 1 - γ := by nlinarith
    nlinarith [hc2, hgt]
  · intro r c γ rp σtp σ_print
    have hrp2 : r 0 ^ 2 + r 1 ^ 2 = 1 / 20 := by dsimp only [r]; norm_num
    have hrp_pos : 0 < rp := by dsimp only [rp]; rw [hrp2]; positivity
    have hsimp_print : (r 0 + Real.sqrt (1 - γ) * r 0 / rp) ^ 2 +
        (r 1 + Real.sqrt (1 - γ) * r 1 / rp) ^ 2 = (rp + Real.sqrt (1 - γ)) ^ 2 := by
      have h1 : (r 0 + Real.sqrt (1 - γ) * r 0 / rp) ^ 2 +
          (r 1 + Real.sqrt (1 - γ) * r 1 / rp) ^ 2 =
          (r 0 ^ 2 + r 1 ^ 2) * (1 + Real.sqrt (1 - γ) / rp) ^ 2 := by ring
      have hrp_sq : rp ^ 2 = r 0 ^ 2 + r 1 ^ 2 := Real.sq_sqrt (by rw [hrp2]; norm_num)
      rw [h1, ← hrp_sq]
      field_simp [hrp_pos.ne']
    have hrp_lo : (22 / 100 : ℝ) < rp := by
      dsimp only [rp]; rw [hrp2, Real.lt_sqrt (by norm_num)]; norm_num
    have hrp_hi : rp < (23 / 100 : ℝ) := by
      dsimp only [rp]; rw [hrp2, Real.sqrt_lt' (by norm_num)]; norm_num
    have hrtg_lo : (89 / 100 : ℝ) < Real.sqrt (1 - γ) := by
      dsimp only [γ]; rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hrtg_hi : Real.sqrt (1 - γ) < (90 / 100 : ℝ) := by
      dsimp only [γ]; rw [Real.sqrt_lt' (by norm_num)]; norm_num
    constructor
    · dsimp only [σtp]
      rw [Real.sqrt_lt' (by norm_num)]
      dsimp only [r, c, γ]
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [hrp_lo, hrp_hi, hrtg_lo, hrtg_hi]
    · dsimp only [σ_print]
      rw [hsimp_print, Real.lt_sqrt (by norm_num)]
      dsimp only [r, γ]
      simp only [Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      nlinarith [hrp_lo, hrtg_lo]

end QatlibQuantumInformation.Papers.NonXStateQD20
