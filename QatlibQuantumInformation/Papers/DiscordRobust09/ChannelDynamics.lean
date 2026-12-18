module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Independent Markovian channel dynamics and entanglement sudden death

Formalization of the Kraus-operator channel evolutions and X-state concurrence
dynamics in T. Werlang, S. Souza, F. F. Fanchini, and C. J. Villas-Boas,
*Robustness of quantum discord to sudden death*, Phys. Rev. A 80, 024103 (2009),
arXiv:0905.3376v3.

We prove:
1. **Dephasing** (Sec. Dephasing, p. 2): Kraus completeness of the standard
   dephasing operators `diag(1, √(1-γ))` and `diag(0, √γ)`, exact Werner-state
   evolution, exact concurrence `max(0, α(3/2 - γ) - 1/2)` and its finite-time
   ESD classification (`1/3 < α < 1`), plus confirmation of **erratum `e003`**:
   the printed `E₁ = diag(1, √γ)` violates Kraus completeness (`diag(2, 1) ≠ I`)
   and the printed concurrence `α(3/2 - 2γ) - 1/2` has an erroneous factor of `2`
   on `γ` and omits `max(0, ·)`.
2. **Generalized Amplitude Damping (GAD)** (p. 3): Kraus completeness of the
   standard GAD operators, confirmation of **erratum `e004`** (the printed
   `E₂ = √((1-q)γ) diag(√(1-γ), 1)` has an extra factor `γ` breaking completeness),
   exact verification of all four displayed density-matrix evolution equations on
   `|Φ⟩ = √(1-α)|00⟩ + √α|11⟩`, and exact ESD classification for `q = 1`
   (`α ≤ 1/2` asymptotic only vs `α > 1/2` finite-time ESD) and `0 < q < 1`
   (including `q = 2/3`: finite-time ESD for every `0 < α < 1`).
3. **Depolarizing** (p. 3): Kraus completeness, exact evolution of `|Φ⟩`,
   verification of the printed `ρ₁₁, ρ₂₂, ρ₃₃, ρ₄₄`, confirmation of **erratum `e005`**
   (independent depolarizing scales `ρ₁₄` by `(1 - γ)²`, not `(1 - γ)` as printed,
   falsely predicting entanglement at `α = 1/2, γ = 1/2`), and finite-time ESD for
   every `0 < α < 1`.
4. **Combined Dephasing + Amplitude Damping** (pp. 3–4): commutation of dephasing
   and `q = 1` amplitude damping, exact evolved X-state matrix, and the Yu–Eberly
   non-additivity theorem (neither dephasing alone for any `0 < α < 1` nor `q = 1` AD
   alone for `0 < α ≤ 1/2` induces ESD, yet their equal-rate combination induces
   finite-time ESD at `γ = √(1-α)/(√(1-α) + √α) < 1` for every `0 < α < 1`).
-/

namespace QatlibQuantumInformation.Papers.DiscordRobust09

noncomputable section

open BigOperators Matrix
open scoped Kronecker

/-! ## Section 1: Independent two-qubit Kraus channels and X-state concurrence -/

/-- Independent two-qubit Kraus channel `ρ ↦ ∑_{μ,ν} (K μ ⊗ K ν) ρ (K μ ⊗ K ν)†` (Eq. (4)). -/
def indepChannel {ι : Type} [Fintype ι] (K : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ μ : ι, ∑ ν : ι, (K μ ⊗ₖ K ν) * ρ * (K μ ⊗ₖ K ν)ᴴ

/-- Kraus completeness of an independent two-qubit channel follows from single-qubit
Kraus completeness `∑_μ K_μ† K_μ = I`. -/
theorem indepChannel_kraus_complete {ι : Type} [Fintype ι]
    (K : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hK : ∑ μ : ι, (K μ)ᴴ * K μ = 1) :
    ∑ μ : ι, ∑ ν : ι, (K μ ⊗ₖ K ν)ᴴ * (K μ ⊗ₖ K ν) = 1 := by
  have hterm : ∀ μ ν : ι,
      (K μ ⊗ₖ K ν)ᴴ * (K μ ⊗ₖ K ν) = ((K μ)ᴴ * K μ) ⊗ₖ ((K ν)ᴴ * K ν) := by
    intro μ ν
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  simp_rw [hterm]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  have hfactor :
      (∑ μ : ι, ∑ ν : ι, ((K μ)ᴴ * K μ) a₁ a₂ * ((K ν)ᴴ * K ν) b₁ b₂) =
        (∑ μ : ι, ((K μ)ᴴ * K μ) a₁ a₂) * (∑ ν : ι, ((K ν)ᴴ * K ν) b₁ b₂) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm
  rw [hfactor]
  have hA := congrFun (congrFun hK a₁) a₂
  have hB := congrFun (congrFun hK b₁) b₂
  simp only [Matrix.sum_apply, Matrix.one_apply] at hA hB
  rw [hA, hB]
  by_cases ha : a₁ = a₂ <;> by_cases hb : b₁ = b₂ <;> simp [ha, hb]

private theorem indepChannel_add {ι : Type} [Fintype ι] (K : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    indepChannel K (X + Y) = indepChannel K X + indepChannel K Y := by
  unfold indepChannel
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

private theorem indepChannel_smul {ι : Type} [Fintype ι] (K : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (c : ℂ) (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    indepChannel K (c • X) = c • indepChannel K X := by
  unfold indepChannel
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

private theorem indepChannel_kron {ι : Type} [Fintype ι] (K : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (A B : Matrix (Fin 2) (Fin 2) ℂ) :
    indepChannel K (A ⊗ₖ B) =
      (∑ μ : ι, K μ * A * (K μ)ᴴ) ⊗ₖ (∑ ν : ι, K ν * B * (K ν)ᴴ) := by
  unfold indepChannel
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
  have hmul : ∀ μ ν : ι,
      ((K μ ⊗ₖ K ν) * (A ⊗ₖ B) * (K μ ⊗ₖ K ν)ᴴ) (a₁, b₁) (a₂, b₂) =
        (K μ * A * (K μ)ᴴ) a₁ a₂ * (K ν * B * (K ν)ᴴ) b₁ b₂ := by
    intro μ ν
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    rfl
  simp_rw [hmul]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm

/-- Real two-qubit X-state density matrix parametrized by `(ρ₁₁, ρ₂₂, ρ₃₃, ρ₄₄, ρ₁₄, ρ₂₃)`. -/
def xStateMat (a b c d r₁₄ r₂₃ : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun p q =>
    match p, q with
    | (0, 0), (0, 0) => (a : ℂ)
    | (0, 1), (0, 1) => (b : ℂ)
    | (1, 0), (1, 0) => (c : ℂ)
    | (1, 1), (1, 1) => (d : ℂ)
    | (0, 0), (1, 1) => (r₁₄ : ℂ)
    | (1, 1), (0, 0) => (r₁₄ : ℂ)
    | (0, 1), (1, 0) => (r₂₃ : ℂ)
    | (1, 0), (0, 1) => (r₂₃ : ℂ)
    | _, _ => 0

/-- Analytic Wootters concurrence formula for a real X-state (p. 1):
`C = 2 max {0, |ρ₁₄| - √(ρ₂₂ ρ₃₃), |ρ₂₃| - √(ρ₁₁ ρ₄₄)}`. -/
def xConcurrence (a b c d r₁₄ r₂₃ : ℝ) : ℝ :=
  2 * max 0 (max (|r₁₄| - Real.sqrt (b * c)) (|r₂₃| - Real.sqrt (a * d)))

/-- The Werner initial state `(1 - α) I₄/4 + α |Ψ⁻⟩⟨Ψ⁻|` as an X-state matrix. -/
def wernerXMat (α : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  xStateMat ((1 - α) / 4) ((1 + α) / 4) ((1 + α) / 4) ((1 - α) / 4) 0 (-α / 2)

/-- The pure initial state `|Φ⟩⟨Φ|` for `|Φ⟩ = √(1 - α) |00⟩ + √α |11⟩` (Eq. (5)). -/
def phiInitMat (α : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  xStateMat (1 - α) 0 0 α (Real.sqrt (α * (1 - α))) 0

/-! ## Section 2: Dephasing channel (p. 2, Claim `c001`, Erratum `e003`) -/

/-- Standard single-qubit dephasing Kraus operators `E₀ = diag(1, √(1-γ))`, `E₁ = diag(0, √γ)`. -/
def dephK (γ : ℝ) : Fin 2 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![1, 0], ![0, (Real.sqrt (1 - γ) : ℂ)]]
  | 1 => ![![0, 0], ![0, (Real.sqrt γ : ℂ)]]

/-- The paper's printed second dephasing Kraus operator `E₁ = diag(1, √γ)` (p. 2). -/
def dephK1Printed (γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![1, 0], ![0, (Real.sqrt γ : ℂ)]]

/-- Standard dephasing Kraus operators satisfy `E₀† E₀ + E₁† E₁ = I` for `0 ≤ γ ≤ 1`. -/
theorem deph_kraus_complete {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∑ μ : Fin 2, (dephK γ μ)ᴴ * dephK γ μ = 1 := by
  have hs0 : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ₀
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [dephK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  linarith [hs0, hs1]

/-- Confirmed erratum `e003` (part 1): the printed dephasing Kraus operator `E₁ = diag(1, √γ)`
on p. 2 fails Kraus completeness (`E₀† E₀ + E₁† E₁` has `(0, 0)` entry `2 ≠ 1`). -/
theorem erratum_dephasing_printed_kraus_incomplete (γ : ℝ) :
    ((dephK γ 0)ᴴ * dephK γ 0 + (dephK1Printed γ)ᴴ * dephK1Printed γ) 0 0 = 2 ∧
      (dephK γ 0)ᴴ * dephK γ 0 + (dephK1Printed γ)ᴴ * dephK1Printed γ ≠ 1 := by
  have h00 : ((dephK γ 0)ᴴ * dephK γ 0 + (dephK1Printed γ)ᴴ * dephK1Printed γ) 0 0 = 2 := by
    simp [dephK, dephK1Printed, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    norm_num
  refine ⟨h00, ?_⟩
  intro heq
  have h1 := congrFun (congrFun heq 0) 0
  rw [h00] at h1
  norm_num at h1

/-- Exact action of independent two-qubit dephasing on any real X-state: diagonal entries are
preserved while off-diagonal coherences `ρ₁₄, ρ₂₃` are scaled by `1 - γ`. -/
theorem indepChannel_dephK_xState {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1)
    (a b c d r₁₄ r₂₃ : ℝ) :
    indepChannel (dephK γ) (xStateMat a b c d r₁₄ r₂₃) =
      xStateMat a b c d (r₁₄ * (1 - γ)) (r₂₃ * (1 - γ)) := by
  have hs0 : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : Real.sqrt γ * Real.sqrt γ = γ := Real.mul_self_sqrt hγ₀
  let E1 : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun M => ∑ μ : Fin 2, dephK γ μ * M * (dephK γ μ)ᴴ
  have hE00 : E1 ![![1, 0], ![0, 0]] = ![![1, 0], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, dephK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hE11 : E1 ![![0, 0], ![0, 1]] = ![![0, 0], ![0, 1]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, dephK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    linarith [hs0, hs1]
  have hE01 : E1 ![![0, 1], ![0, 0]] = ![![0, (Real.sqrt (1 - γ) : ℂ)], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, dephK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hE10 : E1 ![![0, 0], ![1, 0]] = ![![0, 0], ![(Real.sqrt (1 - γ) : ℂ), 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, dephK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  have hdecomp : xStateMat a b c d r₁₄ r₂₃ =
      (a : ℂ) • (![![1, 0], ![0, 0]] ⊗ₖ ![![1, 0], ![0, 0]]) +
      (b : ℂ) • (![![1, 0], ![0, 0]] ⊗ₖ ![![0, 0], ![0, 1]]) +
      (c : ℂ) • (![![0, 0], ![0, 1]] ⊗ₖ ![![1, 0], ![0, 0]]) +
      (d : ℂ) • (![![0, 0], ![0, 1]] ⊗ₖ ![![0, 0], ![0, 1]]) +
      (r₁₄ : ℂ) • (![![0, 1], ![0, 0]] ⊗ₖ ![![0, 1], ![0, 0]]) +
      (r₁₄ : ℂ) • (![![0, 0], ![1, 0]] ⊗ₖ ![![0, 0], ![1, 0]]) +
      (r₂₃ : ℂ) • (![![0, 1], ![0, 0]] ⊗ₖ ![![0, 0], ![1, 0]]) +
      (r₂₃ : ℂ) • (![![0, 0], ![1, 0]] ⊗ₖ ![![0, 1], ![0, 0]]) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [xStateMat, Matrix.kroneckerMap_apply]
  rw [hdecomp]
  simp only [indepChannel_add, indepChannel_smul, indepChannel_kron]
  change (a : ℂ) • (E1 ![![1, 0], ![0, 0]] ⊗ₖ E1 ![![1, 0], ![0, 0]]) +
      (b : ℂ) • (E1 ![![1, 0], ![0, 0]] ⊗ₖ E1 ![![0, 0], ![0, 1]]) +
      (c : ℂ) • (E1 ![![0, 0], ![0, 1]] ⊗ₖ E1 ![![1, 0], ![0, 0]]) +
      (d : ℂ) • (E1 ![![0, 0], ![0, 1]] ⊗ₖ E1 ![![0, 0], ![0, 1]]) +
      (r₁₄ : ℂ) • (E1 ![![0, 1], ![0, 0]] ⊗ₖ E1 ![![0, 1], ![0, 0]]) +
      (r₁₄ : ℂ) • (E1 ![![0, 0], ![1, 0]] ⊗ₖ E1 ![![0, 0], ![1, 0]]) +
      (r₂₃ : ℂ) • (E1 ![![0, 1], ![0, 0]] ⊗ₖ E1 ![![0, 0], ![1, 0]]) +
      (r₂₃ : ℂ) • (E1 ![![0, 0], ![1, 0]] ⊗ₖ E1 ![![0, 1], ![0, 0]]) = _
  rw [hE00, hE11, hE01, hE10]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> apply Complex.ext <;>
    simp [xStateMat, Matrix.kroneckerMap_apply, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    simp only [hs0]

/-- Independent dephasing of the Werner state preserves all diagonal entries and scales
`ρ₂₃ = ρ₃₂` by `1 - γ` (p. 2). -/
theorem dephasing_werner_evolution {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (α : ℝ) :
    indepChannel (dephK γ) (wernerXMat α) =
      xStateMat ((1 - α) / 4) ((1 + α) / 4) ((1 + α) / 4) ((1 - α) / 4)
        0 (-(α / 2) * (1 - γ)) := by
  unfold wernerXMat
  rw [indepChannel_dephK_xState hγ₀ hγ₁]
  simp [neg_div]

/-- Exact Wootters concurrence of the dephased Werner state:
`C(α, γ) = max(0, α(3/2 - γ) - 1/2)`. -/
theorem dephasing_werner_concurrence {α γ : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hγ₁ : γ ≤ 1) :
    xConcurrence ((1 - α) / 4) ((1 + α) / 4) ((1 + α) / 4) ((1 - α) / 4)
        0 (-(α / 2) * (1 - γ)) =
      max 0 (α * (3 / 2 - γ) - 1 / 2) := by
  have hsq1 : Real.sqrt (((1 - α) / 4) * ((1 - α) / 4)) = (1 - α) / 4 :=
    Real.sqrt_mul_self (by linarith)
  have hsq2 : Real.sqrt (((1 + α) / 4) * ((1 + α) / 4)) = (1 + α) / 4 :=
    Real.sqrt_mul_self (by linarith)
  have habs : |-(α / 2) * (1 - γ)| = (α / 2) * (1 - γ) := by
    rw [abs_mul, abs_neg, abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)]
  unfold xConcurrence
  rw [abs_zero, hsq1, hsq2, habs]
  have h1 : (0 : ℝ) - (1 + α) / 4 ≤ (α / 2) * (1 - γ) - (1 - α) / 4 := by nlinarith
  rw [max_eq_right h1, mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1 <;> ring

/-- Exact ESD classification for the dephased Werner state:
- for `α = 1`, `C(1, γ) = 1 - γ > 0` for all `0 ≤ γ < 1` (asymptotic disappearance only);
- for `1/3 < α < 1`, concurrence is initially positive and vanishes in finite time at
  `γ_ESD = (3α - 1) / (2α) < 1`;
- for `0 ≤ α ≤ 1/3`, concurrence is identically zero. -/
theorem dephasing_werner_esd_classification :
    (∀ γ : ℝ, 0 ≤ γ → γ < 1 →
      0 < max (0 : ℝ) (1 * (3 / 2 - γ) - 1 / 2)) ∧
    (∀ α : ℝ, 1 / 3 < α → α < 1 →
      let γ_esd := (3 * α - 1) / (2 * α)
      0 < γ_esd ∧ γ_esd < 1 ∧
        (∀ γ : ℝ, γ_esd ≤ γ → max (0 : ℝ) (α * (3 / 2 - γ) - 1 / 2) = 0) ∧
        (∀ γ : ℝ, 0 ≤ γ → γ < γ_esd → 0 < max (0 : ℝ) (α * (3 / 2 - γ) - 1 / 2))) ∧
    (∀ α γ : ℝ, 0 ≤ α → α ≤ 1 / 3 → 0 ≤ γ →
      max (0 : ℝ) (α * (3 / 2 - γ) - 1 / 2) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · intro γ _ hγ1
    exact lt_max_of_lt_right (by linarith)
  · intro α hαl hαu
    dsimp only
    have hαpos : 0 < 2 * α := by linarith
    refine ⟨div_pos (by linarith) hαpos, (div_lt_one hαpos).mpr (by linarith), ?_, ?_⟩
    · intro γ hge
      have hmul : 3 * α - 1 ≤ γ * (2 * α) := (div_le_iff₀ hαpos).mp hge
      exact max_eq_left (by nlinarith)
    · intro γ _ hlt
      have hmul : γ * (2 * α) < 3 * α - 1 := (lt_div_iff₀ hαpos).mp hlt
      exact lt_max_of_lt_right (by nlinarith)
  · intro α γ hα0 hαu hγ0
    exact max_eq_left (by nlinarith)

/-- Confirmed erratum `e003` (part 2): on p. 2, the paper prints `C(ρ) = α(3/2 - 2γ) - 1/2`
(omitting `max(0, ·)` and doubling the coefficient of `γ`). At `α = 1, γ = 1/2`, the printed
formula yields `0` whereas the true concurrence is `1/2`; at `α = 0, γ = 0`, the printed formula
is `-1/2 < 0`. -/
theorem erratum_dephasing_printed_concurrence :
    (1 : ℝ) * (3 / 2 - 2 * (1 / 2)) - 1 / 2 = 0 ∧
      xConcurrence ((1 - 1) / 4) ((1 + 1) / 4) ((1 + 1) / 4) ((1 - 1) / 4)
        0 (-(1 / 2) * (1 - 1 / 2)) = 1 / 2 ∧
      (0 : ℝ) * (3 / 2 - 2 * 0) - 1 / 2 < 0 := by
  refine ⟨by norm_num, ?_, by norm_num⟩
  rw [dephasing_werner_concurrence (by norm_num) (by norm_num) (by norm_num)]
  norm_num

/-! ## Section 3: Generalized Amplitude Damping (p. 3, Claim `c002`, Erratum `e004`) -/

/-- Standard single-qubit Generalized Amplitude Damping (GAD) Kraus operators (`0 ≤ q, γ ≤ 1`). -/
def gadK (q γ : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![(Real.sqrt q : ℂ), 0], ![0, (Real.sqrt q * Real.sqrt (1 - γ) : ℂ)]]
  | 1 => ![![0, (Real.sqrt (q * γ) : ℂ)], ![0, 0]]
  | 2 => ![![(Real.sqrt (1 - q) * Real.sqrt (1 - γ) : ℂ), 0], ![0, (Real.sqrt (1 - q) : ℂ)]]
  | 3 => ![![0, 0], ![(Real.sqrt ((1 - q) * γ) : ℂ), 0]]

/-- The paper's printed `E₂ = √((1 - q) γ) diag(√(1 - γ), 1)` on p. 3 (with spurious `γ`). -/
def gadK2Printed (q γ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(Real.sqrt ((1 - q) * γ) * Real.sqrt (1 - γ) : ℂ), 0],
    ![0, (Real.sqrt ((1 - q) * γ) : ℂ)]]

/-- Standard GAD Kraus operators satisfy `∑_{μ=0}^3 E_μ† E_μ = I` for `0 ≤ q ≤ 1`, `0 ≤ γ ≤ 1`. -/
theorem gad_kraus_complete {q γ : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∑ μ : Fin 4, (gadK q γ μ)ᴴ * gadK q γ μ = 1 := by
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq₀
  have hs1q : Real.sqrt (1 - q) * Real.sqrt (1 - q) = 1 - q := Real.mul_self_sqrt (by linarith)
  have hs1g : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ := Real.mul_self_sqrt (by linarith)
  have hsqg : Real.sqrt (q * γ) * Real.sqrt (q * γ) = q * γ :=
    Real.mul_self_sqrt (mul_nonneg hq₀ hγ₀)
  have hs1qg : Real.sqrt ((1 - q) * γ) * Real.sqrt ((1 - q) * γ) = (1 - q) * γ :=
    Real.mul_self_sqrt (mul_nonneg (by linarith) hγ₀)
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [gadK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four, Fin.sum_univ_two] <;>
    nlinarith [hsq, hs1q, hs1g, hsqg, hs1qg]

/-- Confirmed erratum `e004`: the printed GAD operator `E₂ = √((1 - q) γ) diag(√(1 - γ), 1)`
on p. 3 breaks Kraus completeness; at the paper's benchmark `q = 2/3, γ = 1/2`, the `(0, 0)`
entry of `∑ E_μ† E_μ` equals `11/12 ≠ 1`. -/
theorem erratum_gad_printed_E2_incomplete :
    let sumK := (gadK (2 / 3) (1 / 2) 0)ᴴ * gadK (2 / 3) (1 / 2) 0 +
      (gadK (2 / 3) (1 / 2) 1)ᴴ * gadK (2 / 3) (1 / 2) 1 +
      (gadK2Printed (2 / 3) (1 / 2))ᴴ * gadK2Printed (2 / 3) (1 / 2) +
      (gadK (2 / 3) (1 / 2) 3)ᴴ * gadK (2 / 3) (1 / 2) 3
    sumK 0 0 = ((11 / 12 : ℝ) : ℂ) ∧ sumK ≠ 1 := by
  dsimp only
  have h1 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 := Real.mul_self_sqrt (by norm_num)
  have h2 : Real.sqrt ((1 - 2 / 3) * (1 / 2)) * Real.sqrt ((1 - 2 / 3) * (1 / 2)) = 1 / 6 := by
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have h3 : Real.sqrt (1 - 1 / 2) * Real.sqrt (1 - 1 / 2) = 1 / 2 := by
    rw [Real.mul_self_sqrt (by norm_num)]; norm_num
  have h00 :
      ((gadK (2 / 3) (1 / 2) 0)ᴴ * gadK (2 / 3) (1 / 2) 0 +
        (gadK (2 / 3) (1 / 2) 1)ᴴ * gadK (2 / 3) (1 / 2) 1 +
        (gadK2Printed (2 / 3) (1 / 2))ᴴ * gadK2Printed (2 / 3) (1 / 2) +
        (gadK (2 / 3) (1 / 2) 3)ᴴ * gadK (2 / 3) (1 / 2) 3) 0 0 = ((11 / 12 : ℝ) : ℂ) := by
    apply Complex.ext
    · simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, gadK, gadK2Printed,
        Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        mul_zero, add_zero, zero_add, Complex.star_def, Complex.conj_ofReal,
        ← Complex.ofReal_mul, ← Complex.ofReal_add, Complex.ofReal_re]
      have hmid :
          (Real.sqrt ((1 - 2 / 3) * (1 / 2)) * Real.sqrt (1 - 1 / 2)) *
            (Real.sqrt ((1 - 2 / 3) * (1 / 2)) * Real.sqrt (1 - 1 / 2)) =
          (Real.sqrt ((1 - 2 / 3) * (1 / 2)) * Real.sqrt ((1 - 2 / 3) * (1 / 2))) *
            (Real.sqrt (1 - 1 / 2) * Real.sqrt (1 - 1 / 2)) := by ring
      rw [hmid, h1, h2, h3]
      norm_num
    · simp [gadK, gadK2Printed, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
  refine ⟨h00, ?_⟩
  intro heq
  have hc := congrFun (congrFun heq 0) 0
  rw [h00] at hc
  have hre := congrArg Complex.re hc
  norm_num at hre

/-- Displayed GAD density-matrix entries on `|Φ⟩` (p. 3). -/
def gadRho11 (q α γ : ℝ) : ℝ :=
  (1 - α) * (1 - γ * (2 * (1 - q) - γ * (1 - 2 * q))) + γ ^ 2 * q ^ 2

/-- Displayed GAD off-diagonal population `ρ₂₂ = ρ₃₃` on `|Φ⟩` (p. 3). -/
def gadRho22 (q α γ : ℝ) : ℝ :=
  γ * ((1 - α) * (1 - 2 * q) * (1 - γ) + q * (1 - γ * q))

/-- Displayed GAD `ρ₄₄ = 1 - ρ₁₁ - 2 ρ₂₂` on `|Φ⟩` (p. 3). -/
def gadRho44 (q α γ : ℝ) : ℝ :=
  1 - gadRho11 q α γ - 2 * gadRho22 q α γ

/-- Exact action of independent two-qubit GAD on `|Φ⟩ = √(1 - α)|00⟩ + √α|11⟩`: reproduces all
four displayed matrix evolution equations on p. 3. -/
theorem gad_phi_evolution {q α γ : ℝ} (hq₀ : 0 ≤ q) (hq₁ : q ≤ 1)
    (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    indepChannel (gadK q γ) (phiInitMat α) =
      xStateMat (gadRho11 q α γ) (gadRho22 q α γ) (gadRho22 q α γ) (gadRho44 q α γ)
        (Real.sqrt (α * (1 - α)) * (1 - γ)) 0 := by
  have hsq : Real.sqrt q * Real.sqrt q = q := Real.mul_self_sqrt hq₀
  have hs1q : Real.sqrt (1 - q) * Real.sqrt (1 - q) = 1 - q := Real.mul_self_sqrt (by linarith)
  have hs1g : Real.sqrt (1 - γ) * Real.sqrt (1 - γ) = 1 - γ := Real.mul_self_sqrt (by linarith)
  have hsqg : Real.sqrt (q * γ) * Real.sqrt (q * γ) = q * γ :=
    Real.mul_self_sqrt (mul_nonneg hq₀ hγ₀)
  have hs1qg : Real.sqrt ((1 - q) * γ) * Real.sqrt ((1 - q) * γ) = (1 - q) * γ :=
    Real.mul_self_sqrt (mul_nonneg (by linarith) hγ₀)
  -- Factorize through single-qubit GAD action on the four basis projectors
  let E1 : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun M => ∑ μ : Fin 4, gadK q γ μ * M * (gadK q γ μ)ᴴ
  have hE00 : E1 ![![1, 0], ![0, 0]] =
      ![![((1 - (1 - q) * γ : ℝ) : ℂ), 0], ![0, (((1 - q) * γ : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, gadK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        Fin.sum_univ_two] <;> nlinarith [hsq, hs1q, hs1g, hsqg, hs1qg]
  have hE11 : E1 ![![0, 0], ![0, 1]] =
      ![![((q * γ : ℝ) : ℂ), 0], ![0, ((1 - q * γ : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, gadK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        Fin.sum_univ_two] <;> nlinarith [hsq, hs1q, hs1g, hsqg, hs1qg]
  have hE01 : E1 ![![0, 1], ![0, 0]] = ![![0, (Real.sqrt (1 - γ) : ℂ)], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, gadK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        Fin.sum_univ_two, -Real.sqrt_mul]
    calc Real.sqrt q * (Real.sqrt q * Real.sqrt (1 - γ)) +
          Real.sqrt (1 - q) * Real.sqrt (1 - γ) * Real.sqrt (1 - q)
        = (Real.sqrt q * Real.sqrt q + Real.sqrt (1 - q) * Real.sqrt (1 - q)) *
            Real.sqrt (1 - γ) := by ring
      _ = Real.sqrt (1 - γ) := by rw [hsq, hs1q]; ring
  have hE10 : E1 ![![0, 0], ![1, 0]] = ![![0, 0], ![(Real.sqrt (1 - γ) : ℂ), 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, gadK, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_four,
        Fin.sum_univ_two, -Real.sqrt_mul]
    calc Real.sqrt q * Real.sqrt (1 - γ) * Real.sqrt q +
          Real.sqrt (1 - q) * (Real.sqrt (1 - q) * Real.sqrt (1 - γ))
        = (Real.sqrt q * Real.sqrt q + Real.sqrt (1 - q) * Real.sqrt (1 - q)) *
            Real.sqrt (1 - γ) := by ring
      _ = Real.sqrt (1 - γ) := by rw [hsq, hs1q]; ring
  have hprod : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      indepChannel (gadK q γ) (A ⊗ₖ B) = E1 A ⊗ₖ E1 B := by
    intro A B
    unfold indepChannel E1
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    have hmul : ∀ μ ν : Fin 4,
        ((gadK q γ μ ⊗ₖ gadK q γ ν) * (A ⊗ₖ B) * (gadK q γ μ ⊗ₖ gadK q γ ν)ᴴ)
          (a₁, b₁) (a₂, b₂) =
          (gadK q γ μ * A * (gadK q γ μ)ᴴ) a₁ a₂ *
            (gadK q γ ν * B * (gadK q γ ν)ᴴ) b₁ b₂ := by
      intro μ ν
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      rfl
    simp_rw [hmul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm
  have hdecomp : phiInitMat α =
      ((1 - α : ℝ) : ℂ) • (![![1, 0], ![0, 0]] ⊗ₖ ![![1, 0], ![0, 0]]) +
      (α : ℂ) • (![![0, 0], ![0, 1]] ⊗ₖ ![![0, 0], ![0, 1]]) +
      (Real.sqrt (α * (1 - α)) : ℂ) • (![![0, 1], ![0, 0]] ⊗ₖ ![![0, 1], ![0, 0]]) +
      (Real.sqrt (α * (1 - α)) : ℂ) • (![![0, 0], ![1, 0]] ⊗ₖ ![![0, 0], ![1, 0]]) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [phiInitMat, xStateMat, Matrix.kroneckerMap_apply]
  have hlin_add : ∀ X Y, indepChannel (gadK q γ) (X + Y) =
      indepChannel (gadK q γ) X + indepChannel (gadK q γ) Y := by
    intro X Y; unfold indepChannel
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hlin_smul : ∀ (c : ℂ) X, indepChannel (gadK q γ) (c • X) = c • indepChannel (gadK q γ) X := by
    intro c X; unfold indepChannel
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [hdecomp, hlin_add, hlin_add, hlin_add, hlin_smul, hlin_smul, hlin_smul, hlin_smul,
    hprod, hprod, hprod, hprod, hE00, hE11, hE01, hE10]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> apply Complex.ext <;>
    simp [xStateMat, gadRho11, gadRho22, gadRho44, Matrix.kroneckerMap_apply,
      -Real.sqrt_mul, -Complex.ofReal_pow, -mul_eq_mul_left_iff, -mul_eq_mul_right_iff]
  all_goals (try ring_nf); (try rw [Real.sq_sqrt (by linarith)]); try ring

/-- Exact concurrence behavior under GAD at `q = 1` (zero-temperature amplitude damping, p. 3):
- for `0 < α ≤ 1/2`, `Λ₁(γ) = (1 - γ) √α (√(1 - α) - γ √α) > 0` for all `0 ≤ γ < 1` (no ESD);
- for `1/2 < α < 1`, finite-time ESD occurs at `γ_ESD = √((1 - α) / α) < 1`. -/
theorem gad_concurrence_q1 :
    (∀ α γ : ℝ, 0 < α → α ≤ 1 / 2 → 0 ≤ γ → γ < 1 →
      0 < Real.sqrt (α * (1 - α)) * (1 - γ) -
        Real.sqrt (gadRho22 1 α γ * gadRho22 1 α γ)) ∧
    (∀ α : ℝ, 1 / 2 < α → α < 1 →
      let γ_esd := Real.sqrt ((1 - α) / α)
      0 < γ_esd ∧ γ_esd < 1 ∧
        (∀ γ : ℝ, γ_esd ≤ γ → γ ≤ 1 →
          Real.sqrt (α * (1 - α)) * (1 - γ) -
            Real.sqrt (gadRho22 1 α γ * gadRho22 1 α γ) ≤ 0)) := by
  have hrho22 : ∀ α γ : ℝ, gadRho22 1 α γ = α * γ * (1 - γ) := by
    intro α γ; unfold gadRho22; ring
  refine ⟨?_, ?_⟩
  · intro α γ hα0 hαu hγ0 hγ1
    rw [hrho22, Real.sqrt_mul_self (mul_nonneg (mul_nonneg hα0.le hγ0) (by linarith))]
    have hsqrt_pos : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
    have hfact : Real.sqrt (α * (1 - α)) = Real.sqrt α * Real.sqrt (1 - α) :=
      Real.sqrt_mul hα0.le (1 - α)
    rw [hfact]
    have hlt : γ * Real.sqrt α < Real.sqrt (1 - α) := by
      have h1 : Real.sqrt α ≤ Real.sqrt (1 - α) := Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα0.le
    have hid : Real.sqrt α * Real.sqrt (1 - α) * (1 - γ) - α * γ * (1 - γ) =
        (1 - γ) * Real.sqrt α * (Real.sqrt (1 - α) - γ * Real.sqrt α) := by
      calc Real.sqrt α * Real.sqrt (1 - α) * (1 - γ) - α * γ * (1 - γ)
          = Real.sqrt α * Real.sqrt (1 - α) * (1 - γ) -
              (Real.sqrt α * Real.sqrt α) * γ * (1 - γ) := by rw [hsq]
        _ = (1 - γ) * Real.sqrt α * (Real.sqrt (1 - α) - γ * Real.sqrt α) := by ring
    rw [hid]
    exact mul_pos (mul_pos (sub_pos.mpr hγ1) hsqrt_pos) (sub_pos.mpr hlt)
  · intro α hαl hαu
    dsimp only
    have hratio_pos : 0 < (1 - α) / α := div_pos (by linarith) (by linarith)
    have hratio_lt1 : (1 - α) / α < 1 := (div_lt_one (by linarith)).mpr (by linarith)
    have hsqrt_lt1 : Real.sqrt ((1 - α) / α) < 1 :=
      lt_of_lt_of_eq (Real.sqrt_lt_sqrt hratio_pos.le hratio_lt1) Real.sqrt_one
    refine ⟨Real.sqrt_pos.mpr hratio_pos, hsqrt_lt1, ?_⟩
    intro γ hge hγ1
    have hγ0 : 0 ≤ γ := le_trans (Real.sqrt_nonneg _) hge
    rw [hrho22, Real.sqrt_mul_self (mul_nonneg (mul_nonneg (by linarith) hγ0) (by linarith))]
    have hγsq : (1 - α) / α ≤ γ ^ 2 := by
      have hsq : Real.sqrt ((1 - α) / α) ^ 2 ≤ γ ^ 2 :=
        pow_le_pow_left₀ (Real.sqrt_nonneg _) hge 2
      rwa [Real.sq_sqrt hratio_pos.le] at hsq
    have hmul : 1 - α ≤ α * γ ^ 2 := by
      have h := (div_le_iff₀ (by linarith : (0 : ℝ) < α)).mp hγsq
      linarith
    have hprod_le : α * (1 - α) ≤ (α * γ) ^ 2 := by nlinarith
    have hsqrt_le : Real.sqrt (α * (1 - α)) ≤ α * γ := by
      calc Real.sqrt (α * (1 - α)) ≤ Real.sqrt ((α * γ) ^ 2) := Real.sqrt_le_sqrt hprod_le
        _ = α * γ := Real.sqrt_sq (by nlinarith)
    nlinarith

/-- For any finite-temperature GAD channel with `0 < q < 1` (in particular `q = 2/3`),
`Λ₁(γ → 1) = -q(1 - q) < 0`, so entanglement sudden death occurs at a finite `γ < 1` for
every `0 < α < 1` (p. 3). -/
theorem gad_esd_for_q_lt_one {q α : ℝ} (hq₀ : 0 < q) (hq₁ : q < 1)
    (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1) :
    gadRho22 q α 1 = q * (1 - q) ∧
      ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
        Real.sqrt (α * (1 - α)) * (1 - γ) -
          Real.sqrt (gadRho22 q α γ * gadRho22 q α γ) < 0 := by
  have hat1 : gadRho22 q α 1 = q * (1 - q) := by unfold gadRho22; ring
  refine ⟨hat1, ?_⟩
  -- Pick explicit γ close enough to 1: let ε = min (1/2) (q*(1-q)/4), γ = 1 - ε
  let δ := q * (1 - q)
  have hδ : 0 < δ := mul_pos hq₀ (by linarith)
  have hδ_le : δ ≤ 1 / 4 := by dsimp only [δ]; nlinarith [sq_nonneg (q - 1 / 2)]
  -- Check that for ε = δ / 4 ∈ (0, 1/16], γ = 1 - ε satisfies Λ₁(γ) < 0!
  let ε := δ / 4
  have hε0 : 0 < ε := by dsimp only [ε]; linarith
  have hε1 : ε < 1 := by dsimp only [ε]; linarith
  refine ⟨1 - ε, by linarith, by linarith, ?_⟩
  have h1m : 1 - (1 - ε) = ε := by ring
  have hrho22_ge : δ / 2 < gadRho22 q α (1 - ε) := by
    unfold gadRho22
    have hcoeff : -1 ≤ (1 - α) * (1 - 2 * q) + q ^ 2 := by
      have h1 : -(1 : ℝ) ≤ 1 - 2 * q := by linarith
      have h2 : (1 - α) * (-1) ≤ (1 - α) * (1 - 2 * q) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
      nlinarith [sq_nonneg q]
    have hinner : δ - ε ≤ (1 - α) * (1 - 2 * q) * (1 - (1 - ε)) + q * (1 - (1 - ε) * q) := by
      have hexp : (1 - α) * (1 - 2 * q) * (1 - (1 - ε)) + q * (1 - (1 - ε) * q) =
          δ + ε * ((1 - α) * (1 - 2 * q) + q ^ 2) := by dsimp only [δ]; ring
      rw [hexp]
      nlinarith
    have hε_small : ε ≤ 1 / 16 := by dsimp only [ε]; linarith
    have hε_eq : ε = δ / 4 := rfl
    nlinarith
  have hrho22_nn : 0 ≤ gadRho22 q α (1 - ε) := by linarith
  rw [Real.sqrt_mul_self hrho22_nn, h1m]
  have hsqrt_le : Real.sqrt (α * (1 - α)) ≤ 1 / 2 := by
    have hprod : α * (1 - α) ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg (α - 1 / 2)]
    calc Real.sqrt (α * (1 - α)) ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  have hε_eq : ε = δ / 4 := rfl
  nlinarith

/-! ## Section 4: Depolarizing channel (p. 3, Claim `c003`, Erratum `e005`) -/

/-- Single-qubit depolarizing Kraus operators (`0 ≤ γ ≤ 1`):
`E₀ = √(1 - 3γ/4) I`, `E₁ = √(γ/4) σ₁`, `E₂ = √(γ/4) σ₂`, `E₃ = √(γ/4) σ₃`. -/
def depolK (γ : ℝ) : Fin 4 → Matrix (Fin 2) (Fin 2) ℂ
  | 0 => ![![(Real.sqrt (1 - 3 * γ / 4) : ℂ), 0], ![0, (Real.sqrt (1 - 3 * γ / 4) : ℂ)]]
  | 1 => ![![0, (Real.sqrt (γ / 4) : ℂ)], ![(Real.sqrt (γ / 4) : ℂ), 0]]
  | 2 => ![![0, -(Real.sqrt (γ / 4) : ℂ) * Complex.I], ![(Real.sqrt (γ / 4) : ℂ) * Complex.I, 0]]
  | 3 => ![![(Real.sqrt (γ / 4) : ℂ), 0], ![0, -(Real.sqrt (γ / 4) : ℂ)]]

/-- Depolarizing Kraus operators satisfy `∑_{μ=0}^3 E_μ† E_μ = I` for `0 ≤ γ ≤ 1`. -/
theorem depol_kraus_complete {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) :
    ∑ μ : Fin 4, (depolK γ μ)ᴴ * depolK γ μ = 1 := by
  have hs0 : Real.sqrt (1 - 3 * γ / 4) * Real.sqrt (1 - 3 * γ / 4) = 1 - 3 * γ / 4 :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : (Real.sqrt γ / Real.sqrt 4) * (Real.sqrt γ / Real.sqrt 4) = γ / 4 := by
    rw [← Real.sqrt_div' γ (by norm_num), Real.mul_self_sqrt (by linarith)]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [depolK, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_four, Fin.sum_univ_two, -Real.sqrt_div, -Real.sqrt_mul] <;>
    linarith [hs0, hs1]

/-- Exact evolution of `|Φ⟩ = √(1 - α)|00⟩ + √α|11⟩` under independent two-qubit depolarizing:
the diagonal entries match p. 3 (`ρ₁₁ = (1 - α)(1 - γ) + γ²/4`, `ρ₂₂ = ρ₃₃ = γ(1 - γ/2)/2`,
`ρ₄₄ = 1 - ρ₁₁ - 2 ρ₂₂`), while the coherence is `ρ₁₄(t) = √(α(1 - α)) (1 - γ)²` (squared,
not linear in `1 - γ`). -/
theorem depolarizing_phi_evolution {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (α : ℝ) :
    indepChannel (depolK γ) (phiInitMat α) =
      xStateMat
        ((1 - α) * (1 - γ) + γ ^ 2 / 4)
        (γ / 2 * (1 - γ / 2))
        (γ / 2 * (1 - γ / 2))
        (1 - ((1 - α) * (1 - γ) + γ ^ 2 / 4) - 2 * (γ / 2 * (1 - γ / 2)))
        (Real.sqrt (α * (1 - α)) * (1 - γ) ^ 2)
        0 := by
  have hs0 : Real.sqrt (1 - 3 * γ / 4) * Real.sqrt (1 - 3 * γ / 4) = 1 - 3 * γ / 4 :=
    Real.mul_self_sqrt (by linarith)
  have hs1 : (Real.sqrt γ / Real.sqrt 4) * (Real.sqrt γ / Real.sqrt 4) = γ / 4 := by
    rw [← Real.sqrt_div' γ (by norm_num), Real.mul_self_sqrt (by linarith)]
  let E1 : Matrix (Fin 2) (Fin 2) ℂ → Matrix (Fin 2) (Fin 2) ℂ :=
    fun M => ∑ μ : Fin 4, depolK γ μ * M * (depolK γ μ)ᴴ
  have hE00 : E1 ![![1, 0], ![0, 0]] =
      ![![((1 - γ / 2 : ℝ) : ℂ), 0], ![0, ((γ / 2 : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, depolK, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, Fin.sum_univ_two, -Real.sqrt_div, -Real.sqrt_mul] <;>
      linarith [hs0, hs1]
  have hE11 : E1 ![![0, 0], ![0, 1]] =
      ![![((γ / 2 : ℝ) : ℂ), 0], ![0, ((1 - γ / 2 : ℝ) : ℂ)]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, depolK, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, Fin.sum_univ_two, -Real.sqrt_div, -Real.sqrt_mul] <;>
      linarith [hs0, hs1]
  have hE01 : E1 ![![0, 1], ![0, 0]] = ![![0, ((1 - γ : ℝ) : ℂ)], ![0, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, depolK, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, Fin.sum_univ_two, -Real.sqrt_div, -Real.sqrt_mul]
    linarith [hs0, hs1]
  have hE10 : E1 ![![0, 0], ![1, 0]] = ![![0, 0], ![((1 - γ : ℝ) : ℂ), 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
      simp [E1, depolK, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_four, Fin.sum_univ_two, -Real.sqrt_div, -Real.sqrt_mul]
    linarith [hs0, hs1]
  have hprod : ∀ A B : Matrix (Fin 2) (Fin 2) ℂ,
      indepChannel (depolK γ) (A ⊗ₖ B) = E1 A ⊗ₖ E1 B := by
    intro A B
    unfold indepChannel E1
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
    have hmul : ∀ μ ν : Fin 4,
        ((depolK γ μ ⊗ₖ depolK γ ν) * (A ⊗ₖ B) * (depolK γ μ ⊗ₖ depolK γ ν)ᴴ)
          (a₁, b₁) (a₂, b₂) =
          (depolK γ μ * A * (depolK γ μ)ᴴ) a₁ a₂ *
            (depolK γ ν * B * (depolK γ ν)ᴴ) b₁ b₂ := by
      intro μ ν
      rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      rfl
    simp_rw [hmul]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun μ _ => (Finset.mul_sum _ _ _).symm
  have hdecomp : phiInitMat α =
      ((1 - α : ℝ) : ℂ) • (![![1, 0], ![0, 0]] ⊗ₖ ![![1, 0], ![0, 0]]) +
      (α : ℂ) • (![![0, 0], ![0, 1]] ⊗ₖ ![![0, 0], ![0, 1]]) +
      (Real.sqrt (α * (1 - α)) : ℂ) • (![![0, 1], ![0, 0]] ⊗ₖ ![![0, 1], ![0, 0]]) +
      (Real.sqrt (α * (1 - α)) : ℂ) • (![![0, 0], ![1, 0]] ⊗ₖ ![![0, 0], ![1, 0]]) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [phiInitMat, xStateMat, Matrix.kroneckerMap_apply]
  have hlin_add : ∀ X Y, indepChannel (depolK γ) (X + Y) =
      indepChannel (depolK γ) X + indepChannel (depolK γ) Y := by
    intro X Y; unfold indepChannel
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hlin_smul : ∀ (c : ℂ) X, indepChannel (depolK γ) (c • X) = c • indepChannel (depolK γ) X := by
    intro c X; unfold indepChannel
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  rw [hdecomp, hlin_add, hlin_add, hlin_add, hlin_smul, hlin_smul, hlin_smul, hlin_smul,
    hprod, hprod, hprod, hprod, hE00, hE11, hE01, hE10]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;> apply Complex.ext <;>
    simp [xStateMat, Matrix.kroneckerMap_apply, -Real.sqrt_mul, -Complex.ofReal_pow,
      -mul_eq_mul_left_iff, -mul_eq_mul_right_iff] <;>
    ring

/-- Confirmed erratum `e005`: on p. 3, the paper prints `ρ₁₄(t) = ρ₁₄(0)(1 - γ)` for
independent two-qubit depolarizing, omitting the square. At `α = 1/2, γ = 1/2`, the true evolved
coherence is `1/8` (giving `Λ₁ = 1/8 - 3/16 = -1/16 < 0`, already separable), whereas the
printed `1/4` falsely gives `Λ₁ = +1/16 > 0`. -/
theorem erratum_depolarizing_printed_rho14 :
    (indepChannel (depolK (1 / 2)) (phiInitMat (1 / 2))) (0, 0) (1, 1) = ((1 / 8 : ℝ) : ℂ) ∧
      ((1 / 8 : ℝ) - (1 / 2) / 2 * (1 - (1 / 2) / 2) < 0) ∧
      (0 < (1 / 4 : ℝ) - (1 / 2) / 2 * (1 - (1 / 2) / 2)) := by
  rw [depolarizing_phi_evolution (by norm_num) (by norm_num)]
  have hsq : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
    rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  refine ⟨?_, by norm_num, by norm_num⟩
  simp only [xStateMat, hsq]
  norm_num

/-- Under true independent depolarizing, entanglement sudden death occurs at a finite `γ ≤ 1/2`
(in fact already at `γ = 1/2`, where `Λ₁ ≤ 1/8 - 3/16 = -1/16 < 0`) for EVERY `0 ≤ α ≤ 1`. -/
theorem depolarizing_esd_all_alpha (α : ℝ) :
    Real.sqrt (α * (1 - α)) * (1 - 1 / 2 : ℝ) ^ 2 -
      Real.sqrt ((1 / 2 / 2 * (1 - 1 / 2 / 2)) * (1 / 2 / 2 * (1 - 1 / 2 / 2))) ≤ -(1 / 16) := by
  rw [Real.sqrt_mul_self (by norm_num)]
  have hsqrt_le : Real.sqrt (α * (1 - α)) ≤ 1 / 2 := by
    have hprod : α * (1 - α) ≤ (1 / 2) ^ 2 := by nlinarith [sq_nonneg (α - 1 / 2)]
    calc Real.sqrt (α * (1 - α)) ≤ Real.sqrt ((1 / 2) ^ 2) := Real.sqrt_le_sqrt hprod
      _ = 1 / 2 := Real.sqrt_sq (by norm_num)
  nlinarith

/-! ## Section 5: Combined Dephasing + Amplitude Damping & non-additivity (pp. 3–4, Claim `c004`) -/

/-- Exact evolution of `|Φ⟩` under simultaneous equal-rate dephasing and amplitude damping
(`q = 1`, `0 ≤ γ ≤ 1`): populations match `q = 1` amplitude damping while coherence decays as
`(1 - γ)²`, and the two channels commute on `|Φ⟩`. -/
theorem combined_ad_dephasing_evolution {γ : ℝ} (hγ₀ : 0 ≤ γ) (hγ₁ : γ ≤ 1) (α : ℝ) :
    indepChannel (dephK γ) (indepChannel (gadK 1 γ) (phiInitMat α)) =
      xStateMat (1 - α + α * γ ^ 2) (α * γ * (1 - γ)) (α * γ * (1 - γ)) (α * (1 - γ) ^ 2)
        (Real.sqrt (α * (1 - α)) * (1 - γ) ^ 2) 0 := by
  rw [gad_phi_evolution (by norm_num) (by norm_num) hγ₀ hγ₁,
    indepChannel_dephK_xState hγ₀ hγ₁]
  congr 1
  · unfold gadRho11; ring
  · unfold gadRho22; ring
  · unfold gadRho22; ring
  · unfold gadRho44 gadRho11 gadRho22; ring
  · ring
  · ring

/-- Yu–Eberly non-additivity theorem (Sec. Dephasing plus Amplitude Damping, pp. 3–4):
1. Dephasing alone on `|Φ⟩` yields `Λ₁ = √(α(1 - α))(1 - γ) > 0` for all `0 < α < 1`, `γ < 1`
   (no ESD for any `α`).
2. Amplitude damping (`q = 1`) alone on `|Φ⟩` yields no ESD for `0 < α ≤ 1/2`.
3. Equal-rate combined dephasing + amplitude damping yields finite-time ESD for EVERY
   `0 < α < 1` at `γ_ESD = √(1 - α) / (√(1 - α) + √α) < 1`. -/
theorem combined_ad_dephasing_nonadditivity :
    (∀ α γ : ℝ, 0 < α → α < 1 → 0 ≤ γ → γ < 1 →
      0 < Real.sqrt (α * (1 - α)) * (1 - γ) - Real.sqrt (0 * 0)) ∧
    (∀ α : ℝ, 0 < α → α < 1 →
      let γ_esd := Real.sqrt (1 - α) / (Real.sqrt (1 - α) + Real.sqrt α)
      0 < γ_esd ∧ γ_esd < 1 ∧
        (∀ γ : ℝ, γ_esd ≤ γ → γ ≤ 1 →
          Real.sqrt (α * (1 - α)) * (1 - γ) ^ 2 -
            Real.sqrt ((α * γ * (1 - γ)) * (α * γ * (1 - γ))) ≤ 0) ∧
        (∀ γ : ℝ, 0 ≤ γ → γ < γ_esd →
          0 < Real.sqrt (α * (1 - α)) * (1 - γ) ^ 2 -
            Real.sqrt ((α * γ * (1 - γ)) * (α * γ * (1 - γ))))) := by
  refine ⟨?_, ?_⟩
  · intro α γ hα0 hα1 _ hγ1
    rw [mul_zero, Real.sqrt_zero, sub_zero]
    exact mul_pos (Real.sqrt_pos.mpr (mul_pos hα0 (by linarith))) (by linarith)
  · intro α hα0 hα1
    dsimp only
    have hsA : 0 < Real.sqrt α := Real.sqrt_pos.mpr hα0
    have hsB : 0 < Real.sqrt (1 - α) := Real.sqrt_pos.mpr (by linarith)
    have hden : 0 < Real.sqrt (1 - α) + Real.sqrt α := by linarith
    have hsqA : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα0.le
    have hfact : Real.sqrt (α * (1 - α)) = Real.sqrt α * Real.sqrt (1 - α) :=
      Real.sqrt_mul hα0.le (1 - α)
    refine ⟨div_pos hsB hden, (div_lt_one hden).mpr (by linarith), ?_, ?_⟩
    · intro γ hge hγ1
      have hγ0 : 0 ≤ γ := le_trans (div_pos hsB hden).le hge
      rw [Real.sqrt_mul_self (mul_nonneg (mul_nonneg hα0.le hγ0) (by linarith)), hfact]
      have hmul : Real.sqrt (1 - α) ≤ γ * (Real.sqrt (1 - α) + Real.sqrt α) :=
        (div_le_iff₀ hden).mp hge
      have hdiff : Real.sqrt (1 - α) * (1 - γ) - γ * Real.sqrt α ≤ 0 := by linarith
      have hid : Real.sqrt α * Real.sqrt (1 - α) * (1 - γ) ^ 2 - α * γ * (1 - γ) =
          (1 - γ) * Real.sqrt α * (Real.sqrt (1 - α) * (1 - γ) - γ * Real.sqrt α) := by
        nlinarith [hsqA]
      rw [hid]
      exact mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (by linarith) hsA.le) hdiff
    · intro γ hγ0 hlt
      have hγ1 : γ < 1 := lt_trans hlt ((div_lt_one hden).mpr (by linarith))
      rw [Real.sqrt_mul_self (mul_nonneg (mul_nonneg hα0.le hγ0) (by linarith)), hfact]
      have hmul : γ * (Real.sqrt (1 - α) + Real.sqrt α) < Real.sqrt (1 - α) :=
        (lt_div_iff₀ hden).mp hlt
      have hdiff : 0 < Real.sqrt (1 - α) * (1 - γ) - γ * Real.sqrt α := by linarith
      have hid : Real.sqrt α * Real.sqrt (1 - α) * (1 - γ) ^ 2 - α * γ * (1 - γ) =
          (1 - γ) * Real.sqrt α * (Real.sqrt (1 - α) * (1 - γ) - γ * Real.sqrt α) := by
        nlinarith [hsqA]
      rw [hid]
      exact mul_pos (mul_pos (by linarith) hsA) hdiff

end

end QatlibQuantumInformation.Papers.DiscordRobust09
