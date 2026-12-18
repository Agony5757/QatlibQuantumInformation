module

public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import QatlibQuantumInformation.Papers.MultiQubitQD21.MultipartiteQuantumDiscord

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Local phase-flip dynamics, odd-`N` non-freezing, even-`N` frozen discord, and errata `e001`/`e002`

Formalization of Section III (Eqs. (27)–(29) and Fig. 2 analysis) of:
Bo Li, Chen-Lu Zhu, Xiao-Bin Liang, Biao-Liang Ye, and Shao-Ming Fei,
*Quantum discord for multi-qubit systems*, Phys. Rev. A 104, 012428 (2021),
arXiv:2104.11378v2.

Main results:
1. **Local `N`-qubit phase-flip channel** `localPhaseFlipChannel N p` (Sec. III, p. 6):
   Kraus completeness `∑_α K_α† K_α = I` for `p ∈ [0, 2]`, preservation of positivity,
   and exact Pauli-correlation action `(c₁, c₂, c₃) ↦ ((1 - p)^N c₁, (1 - p)^N c₂, c₃)`
   for every `N ≥ 1` (generalizing Eqs. (27) and (29)).
2. **Confirmed erratum `e001`** (Sec. III, p. 7 bottom-right & Fig. 2, p. 8):
   The paper's three-qubit benchmark `(c₁, c₂, c₃) = (4/5, 2/5, 1/2)` satisfies
   `c₁² + c₂² + c₃² = 21/20 > 1`, so `pauliCorrOp 3 ![4/5, 2/5, 1/2]` is **not**
   positive semidefinite (half its eigenvalues `(1 - √(21/20)) / 8 < 0` are negative),
   whereas `pauliCorrOp 4 ![4/5, 2/5, 1/2]` is strictly positive definite. We also prove
   the exact threshold `p ≥ 1 - (15/16)^(1/6)` at which the evolved 3-qubit operator enters
   the physical state space.
3. **Confirmed erratum `e002`** (Sec. III, pp. 6–7):
   The paper asserts unconditionally that `D'_{A_1;A_2;A_3}(ε(ρ)) < 0` for all `p` and
   leaves the core inequality `(c₁² + c₂²)(1 - p)⁶ log₂((1 - δ)/(1 + δ)) < δ θ log₂((1 - θ)/(1 + θ))`
   unproved. We refute unconditional `D'(p) < 0` on valid single-axis states (e.g.
   `(0, 0, 1/2)` and `(1/2, 0, 0)`), where `D(ε_p(ρ)) ≡ 0` and `D'(p) = 0`.
4. **Repaired odd-`N` strict decay & absence of frozen discord** (`repaired_odd_phaseFlip_strictAnti`,
   `odd_no_frozen_discord`):
   We prove the missing core analytic inequality via strict monotonicity of
   `u ↦ (1 / u) log((1 + u) / (1 - u))` on `(0, 1)`, and establish for every odd `N = 2v + 1 ≥ 3`
   and valid initial state (`c₁² + c₂² + c₃² ≤ 1`):
   - if at least two of `(c₁, c₂, c₃)` are nonzero, `p ↦ D(ε_p(ρ))` is strictly decreasing
     (`StrictAntiOn`) on `[0, 1]`, ruling out any frozen-discord plateau of positive length;
   - if at most one of `(c₁, c₂, c₃)` is nonzero, `D(ε_p(ρ)) = 0` identically on `[0, 1]`.
5. **Even-`N` frozen discord** (`even_mod4_eq0_frozen_discord`, `even_mod4_eq2_frozen_discord`,
   `four_qubit_fig2_frozen_transition`):
   For all `N = 4v` with `c₂ = c₁ c₃` and all `N = 4v - 2` with `c₂ = -c₁ c₃` (`0 < |c₃| < |c₁| ≤ 1`),
   `D(ε_p(ρ))` is strictly constant (`= (1/2) paperH c₃ > 0`) on `[0, p₀]` with
   `p₀ = 1 - (|c₃| / |c₁|)^{1/N}` and strictly decreasing to `0` on `[p₀, 1]`, and stays
   strictly positive for all finite time `t ≥ 0` under `p(t) = 1 - exp(-γ t)`. For the `N = 4`
   Fig. 2 benchmark `(4/5, 2/5, 1/2)`, we certify `0.11085 < p₀ < 0.11087`.
-/

namespace QatlibQuantumInformation.Papers.MultiQubitQD21

noncomputable section

open BigOperators ComplexOrder Matrix Filter Topology
open scoped RealInnerProductSpace InnerProductSpace ENNReal NNReal
open QatlibQuantumInformation.Papers.MultiGD21

/-! ## Section 1: Local `N`-qubit phase-flip channel (Sec. III, Eqs. (27) & (29)) -/

/-- Single-qubit local phase-flip Kraus operator `Γ₀(p) = √(1 - p/2) I` (Sec. III, p. 6). -/
def localPhaseFlipK0 (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(Real.sqrt (1 - p / 2) : ℂ), 0], ![0, (Real.sqrt (1 - p / 2) : ℂ)]]

/-- Single-qubit local phase-flip Kraus operator `Γ₁(p) = √(p/2) σ₃` (Sec. III, p. 6). -/
def localPhaseFlipK1 (p : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![(Real.sqrt (p / 2) : ℂ), 0], ![0, -(Real.sqrt (p / 2) : ℂ)]]

/-- Single-qubit local phase-flip Kraus completeness `Γ₀† Γ₀ + Γ₁† Γ₁ = I` for `0 ≤ p ≤ 2`. -/
theorem localPhaseFlip_single_kraus_complete {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    (localPhaseFlipK0 p)ᴴ * localPhaseFlipK0 p +
      (localPhaseFlipK1 p)ᴴ * localPhaseFlipK1 p = 1 := by
  have hs0 : Real.sqrt (1 - p / 2) * Real.sqrt (1 - p / 2) = 1 - p / 2 :=
    Real.mul_self_sqrt (by linarith)
  have hs1' : Real.sqrt p / Real.sqrt 2 * (Real.sqrt p / Real.sqrt 2) = p / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hp0, Real.mul_self_sqrt (by norm_num)]
  ext i j
  fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [localPhaseFlipK0, localPhaseFlipK1, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    nlinarith [hs0, hs1']

/-- Single-qubit local phase-flip action on Pauli matrices:
`I ↦ I`, `σ₁ ↦ (1 - p) σ₁`, `σ₂ ↦ (1 - p) σ₂`, `σ₃ ↦ σ₃`. -/
theorem localPhaseFlip_single_pauli {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (a : Fin 4) :
    localPhaseFlipK0 p * pauli a * (localPhaseFlipK0 p)ᴴ +
      localPhaseFlipK1 p * pauli a * (localPhaseFlipK1 p)ᴴ =
      (if a = 1 ∨ a = 2 then ((1 - p : ℝ) : ℂ) else 1) • pauli a := by
  have hs0 : Real.sqrt (1 - p / 2) * Real.sqrt (1 - p / 2) = 1 - p / 2 :=
    Real.mul_self_sqrt (by linarith)
  have hs1' : Real.sqrt p / Real.sqrt 2 * (Real.sqrt p / Real.sqrt 2) = p / 2 := by
    rw [div_mul_div_comm, Real.mul_self_sqrt hp0, Real.mul_self_sqrt (by norm_num)]
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> apply Complex.ext <;>
    simp [localPhaseFlipK0, localPhaseFlipK1, pauli, Matrix.mul_apply, Matrix.conjTranspose_apply,
      Fin.sum_univ_two] <;>
    nlinarith [hs0, hs1']

/-- `N`-qubit local phase-flip Kraus operator `⊗_k Γ_{α_k}(p)` indexed by `α : Fin N → Fin 2`. -/
def localPhaseFlipKraus (N : ℕ) (p : ℝ) (α : Fin N → Fin 2) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  kronN N (fun k => if α k = 0 then localPhaseFlipK0 p else localPhaseFlipK1 p)

/-- Local `N`-qubit phase-flip channel `ε_p(ρ) = ∑_α K_α ρ K_α†` (Sec. III, p. 6). -/
def localPhaseFlipChannel (N : ℕ) (p : ℝ)
    (ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ) :
    Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ :=
  ∑ α : Fin N → Fin 2,
    localPhaseFlipKraus N p α * ρ * (localPhaseFlipKraus N p α)ᴴ

/-- `N`-qubit local phase-flip Kraus completeness `∑_α K_α† K_α = I` for `0 ≤ p ≤ 2`. -/
theorem localPhaseFlipChannel_kraus_complete (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) :
    ∑ α : Fin N → Fin 2,
      (localPhaseFlipKraus N p α)ᴴ * localPhaseFlipKraus N p α = 1 := by
  rw [← kronN_pauli_zero N]
  ext x y
  simp only [Matrix.sum_apply, localPhaseFlipKraus, kronN_conjTranspose, kronN_mul, kronN]
  rw [← Fintype.prod_sum (fun (k : Fin N) (b : Fin 2) =>
    ((if b = 0 then localPhaseFlipK0 p else localPhaseFlipK1 p)ᴴ *
      (if b = 0 then localPhaseFlipK0 p else localPhaseFlipK1 p)) (x k) (y k))]
  refine Finset.prod_congr rfl fun k _ => ?_
  rw [Fin.sum_univ_two]
  simp only [↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
  have hc := congrFun (congrFun (localPhaseFlip_single_kraus_complete hp0 hp2) (x k)) (y k)
  have hp0' : pauli 0 = (1 : Matrix (Fin 2) (Fin 2) ℂ) := by
    ext a b; fin_cases a <;> fin_cases b <;> simp [pauli]
  rw [hp0']
  simpa using hc

/-- The local `N`-qubit phase-flip channel preserves positive semidefiniteness. -/
theorem localPhaseFlipChannel_posSemidef (N : ℕ) (p : ℝ)
    {ρ : Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ} (hρ : ρ.PosSemidef) :
    (localPhaseFlipChannel N p ρ).PosSemidef := by
  unfold localPhaseFlipChannel
  refine Matrix.posSemidef_sum Finset.univ fun α _ => ?_
  exact hρ.mul_mul_conjTranspose_same (localPhaseFlipKraus N p α)

/-- Exact action of the local `N`-qubit phase-flip channel on uniform Pauli strings `σ_a^{⊗N}`:
`σ₁^{⊗N} ↦ (1 - p)^N σ₁^{⊗N}`, `σ₂^{⊗N} ↦ (1 - p)^N σ₂^{⊗N}`, `I^{⊗N} ↦ I^{⊗N}`, `σ₃^{⊗N} ↦ σ₃^{⊗N}`. -/
theorem localPhaseFlipChannel_pauliTensor (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2) (a : Fin 4) :
    localPhaseFlipChannel N p (pauliTensor N (fun _ => a)) =
      (((if a = 1 ∨ a = 2 then (1 - p) ^ N else 1 : ℝ) : ℂ)) • pauliTensor N (fun _ => a) := by
  unfold localPhaseFlipChannel localPhaseFlipKraus pauliTensor
  ext x y
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, kronN_conjTranspose, kronN_mul, kronN]
  rw [← Fintype.prod_sum (fun (k : Fin N) (b : Fin 2) =>
    ((if b = 0 then localPhaseFlipK0 p else localPhaseFlipK1 p) * pauli a *
      (if b = 0 then localPhaseFlipK0 p else localPhaseFlipK1 p)ᴴ) (x k) (y k))]
  have hfac : ∀ k : Fin N,
      (∑ b : Fin 2,
          ((if b = 0 then localPhaseFlipK0 p else localPhaseFlipK1 p) * pauli a *
            (if b = 0 then localPhaseFlipK0 p else localPhaseFlipK1 p)ᴴ) (x k) (y k)) =
        (if a = 1 ∨ a = 2 then ((1 - p : ℝ) : ℂ) else 1) * pauli a (x k) (y k) := by
    intro k
    rw [Fin.sum_univ_two]
    simp only [↓reduceIte, Fin.isValue, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one]
    have hact := congrFun (congrFun (localPhaseFlip_single_pauli hp0 hp2 a) (x k)) (y k)
    simpa only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul] using hact
  simp_rw [hfac]
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  split_ifs <;> simp

/-- Exact action of the local `N`-qubit phase-flip channel on any `N`-qubit Pauli-correlation
state (generalizing Eqs. (27) and (29) to arbitrary `N ≥ 1`):
`ε_p(pauliCorrOp N ![c₁, c₂, c₃]) = pauliCorrOp N ![(1 - p)^N c₁, (1 - p)^N c₂, c₃]`. -/
theorem localPhaseFlipChannel_pauliCorrOp (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2)
    (c₁ c₂ c₃ : ℝ) :
    localPhaseFlipChannel N p (pauliCorrOp N ![c₁, c₂, c₃]) =
      pauliCorrOp N ![(1 - p) ^ N * c₁, (1 - p) ^ N * c₂, c₃] := by
  have hlin_add : ∀ X Y,
      localPhaseFlipChannel N p (X + Y) =
        localPhaseFlipChannel N p X + localPhaseFlipChannel N p Y := by
    intro X Y; unfold localPhaseFlipChannel
    simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]
  have hlin_sum : ∀ f : Fin 3 → Matrix (Fin N → Fin 2) (Fin N → Fin 2) ℂ,
      localPhaseFlipChannel N p (∑ j : Fin 3, f j) =
        ∑ j : Fin 3, localPhaseFlipChannel N p (f j) := by
    intro f; unfold localPhaseFlipChannel
    simp only [Matrix.mul_sum, Matrix.sum_mul]
    rw [Finset.sum_comm]
  have hlin_smul : ∀ (α : ℂ) X,
      localPhaseFlipChannel N p (α • X) = α • localPhaseFlipChannel N p X := by
    intro α X; unfold localPhaseFlipChannel
    simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]
  unfold pauliCorrOp
  rw [hlin_smul, hlin_add, hlin_sum]
  have h0 : localPhaseFlipChannel N p (pauliTensor N 0) = pauliTensor N 0 := by
    change localPhaseFlipChannel N p (pauliTensor N (fun _ => 0)) = pauliTensor N (fun _ => 0)
    simpa using localPhaseFlipChannel_pauliTensor N hp0 hp2 0
  rw [h0]
  congr 2
  rw [Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons, hlin_smul]
  have h1 : localPhaseFlipChannel N p (pauliTensor N (fun _ => (1 : Fin 4))) =
      (((1 - p) ^ N : ℝ) : ℂ) • pauliTensor N (fun _ => (1 : Fin 4)) := by
    simpa using localPhaseFlipChannel_pauliTensor N hp0 hp2 1
  have h2 : localPhaseFlipChannel N p (pauliTensor N (fun _ => (2 : Fin 4))) =
      (((1 - p) ^ N : ℝ) : ℂ) • pauliTensor N (fun _ => (2 : Fin 4)) := by
    simpa using localPhaseFlipChannel_pauliTensor N hp0 hp2 2
  have h3 : localPhaseFlipChannel N p (pauliTensor N (fun _ => (3 : Fin 4))) =
      pauliTensor N (fun _ => (3 : Fin 4)) := by
    simpa using localPhaseFlipChannel_pauliTensor N hp0 hp2 3
  change (c₁ : ℂ) • localPhaseFlipChannel N p (pauliTensor N (fun _ => 1)) +
      (c₂ : ℂ) • localPhaseFlipChannel N p (pauliTensor N (fun _ => 2)) +
      (c₃ : ℂ) • localPhaseFlipChannel N p (pauliTensor N (fun _ => 3)) =
    (((1 - p) ^ N * c₁ : ℝ) : ℂ) • pauliTensor N (fun _ => 1) +
      (((1 - p) ^ N * c₂ : ℝ) : ℂ) • pauliTensor N (fun _ => 2) +
      (c₃ : ℂ) • pauliTensor N (fun _ => 3)
  rw [h1, h2, h3, smul_smul, smul_smul]
  simp only [Complex.ofReal_mul, mul_comm]

/-- Positivity of the phase-flip evolved state `pauliCorrOp N ![(1 - p)^N c₁, (1 - p)^N c₂, c₃]`
whenever the initial state `pauliCorrOp N ![c₁, c₂, c₃]` is positive semidefinite and `p ∈ [0, 2]`. -/
theorem localPhaseFlipChannel_pauliCorrOp_posSemidef (N : ℕ) {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2)
    {c₁ c₂ c₃ : ℝ} (hpsd : (pauliCorrOp N ![c₁, c₂, c₃]).PosSemidef) :
    (pauliCorrOp N ![(1 - p) ^ N * c₁, (1 - p) ^ N * c₂, c₃]).PosSemidef := by
  rw [← localPhaseFlipChannel_pauliCorrOp N hp0 hp2 c₁ c₂ c₃]
  exact localPhaseFlipChannel_posSemidef N p hpsd

/-! ## Section 2: Confirmed erratum `e001` (unphysical 3-qubit Fig. 2 initial state) -/

/-- **Confirmed erratum `e001`** (Sec. III, p. 7 bottom-right & Fig. 2, p. 8):
the paper's three-qubit benchmark `(c₁, c₂, c₃) = (4/5, 2/5, 1/2)` violates positivity because
`(4/5)² + (2/5)² + (1/2)² = 21/20 > 1`, so `pauliCorrOp 3 ![4/5, 2/5, 1/2]` is NOT positive
semidefinite (whereas `pauliCorrOp 4 ![4/5, 2/5, 1/2]` IS a valid positive-definite 4-qubit state). -/
theorem erratum_three_qubit_fig2_not_posSemidef :
    (4 / 5 : ℝ) ^ 2 + (2 / 5 : ℝ) ^ 2 + (1 / 2 : ℝ) ^ 2 = 21 / 20 ∧
      ¬ (pauliCorrOp 3 ![4 / 5, 2 / 5, 1 / 2]).PosSemidef ∧
      (pauliCorrOp 4 ![4 / 5, 2 / 5, 1 / 2]).PosSemidef := by
  refine ⟨by norm_num, ?_, ?_⟩
  · rw [pauliCorrOp_odd_posSemidef_iff 1 ![4 / 5, 2 / 5, 1 / 2]]
    norm_num
  · rw [pauliCorrOp_mod4_eq0_posSemidef_iff 0 ![4 / 5, 2 / 5, 1 / 2]]
    norm_num

/-- Exact physicality threshold for the evolved 3-qubit Fig. 2 matrix:
`pauliCorrOp 3 ![(1 - p)³ (4/5), (1 - p)³ (2/5), 1/2]` becomes positive semidefinite for `p ∈ [0, 1]`
iff `(1 - p)⁶ ≤ 15 / 16` (i.e., `p ≥ 1 - (15 / 16)^(1/6) ≈ 0.01070`, matching the visible gap
near `p = 0` on the dashed curve of Fig. 2). -/
theorem erratum_three_qubit_fig2_evolved_posSemidef_iff (p : ℝ) :
    (pauliCorrOp 3 ![(1 - p) ^ 3 * (4 / 5), (1 - p) ^ 3 * (2 / 5), 1 / 2]).PosSemidef ↔
      (1 - p) ^ 6 ≤ 15 / 16 := by
  rw [pauliCorrOp_odd_posSemidef_iff 1]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  have halg :
      ((1 - p) ^ 3 * (4 / 5 : ℝ)) ^ 2 + ((1 - p) ^ 3 * (2 / 5 : ℝ)) ^ 2 + (1 / 2 : ℝ) ^ 2 =
        (4 / 5 : ℝ) * (1 - p) ^ 6 + 1 / 4 := by ring
  rw [halg]
  constructor <;> intro h <;> linarith

/-! ## Section 3: Core p. 7 analytic inequality, erratum `e002`, and repaired odd-`N` strict decay -/

/-- The odd-`N` phase-flip evolved discord function (Eq. (28) for `N = 3`, generalized to all odd
`N = 2v + 1`):
`D_odd(N, c₁, c₂, c₃, p) = (1/2) paperH (δ(p)) - (1/2) paperH (θ(p))`. -/
def oddEvolvedDiscord (N : ℕ) (c₁ c₂ c₃ p : ℝ) : ℝ :=
  let δ := Real.sqrt (((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2)
  let θ := max |(1 - p) ^ N * c₁| (max |(1 - p) ^ N * c₂| |c₃|)
  (1 / 2) * paperH δ - (1 / 2) * paperH θ

/-- Exact coincidence of `multipartiteQuantumDiscord` on the phase-flip evolved odd-`N` state with
`oddEvolvedDiscord (2v + 1)` (Eq. (28) for `N = 3`, and every odd `N = 2v + 1 ≥ 3`). -/
theorem odd_phaseFlip_discord_eq (v : ℕ) (hv : 1 ≤ v) {p : ℝ} (hp0 : 0 ≤ p) (hp2 : p ≤ 2)
    {c₁ c₂ c₃ : ℝ} (hpsd : (pauliCorrOp (2 * v + 1) ![c₁, c₂, c₃]).PosSemidef) :
    let hpsd' := localPhaseFlipChannel_pauliCorrOp_posSemidef (2 * v + 1) hp0 hp2 hpsd
    multipartiteQuantumDiscord (2 * v) (pauliCorrMState (2 * v + 1) (by omega) _ hpsd') =
      oddEvolvedDiscord (2 * v + 1) c₁ c₂ c₃ p := by
  dsimp only
  rw [theorem1_odd v hv]
  rfl

/-- **Confirmed erratum `e002`** (Sec. III, pp. 6–7):
the paper's unconditional assertion that `D'_{A_1;A_2;A_3}(ε(ρ)) < 0` for all `p` fails on valid
single-axis three-qubit states such as `(c₁, c₂, c₃) = (0, 0, 1/2)` and `(1/2, 0, 0)`, where
`D(ε_p(ρ)) = 0` identically on `[0, 1]` and its derivative with respect to `p` is `0` (not `< 0`). -/
theorem erratum_odd_deriv_zero_on_single_axis :
    (pauliCorrOp 3 ![0, 0, 1 / 2]).PosSemidef ∧
    (pauliCorrOp 3 ![1 / 2, 0, 0]).PosSemidef ∧
    (∀ p : ℝ, oddEvolvedDiscord 3 0 0 (1 / 2) p = 0) ∧
    (∀ p : ℝ, oddEvolvedDiscord 3 (1 / 2) 0 0 p = 0) ∧
    (∀ p : ℝ, HasDerivAt (oddEvolvedDiscord 3 0 0 (1 / 2)) 0 p) ∧
    (∀ p : ℝ, HasDerivAt (oddEvolvedDiscord 3 (1 / 2) 0 0) 0 p) := by
  have hzero1 : ∀ p : ℝ, oddEvolvedDiscord 3 0 0 (1 / 2) p = 0 := by
    intro p
    unfold oddEvolvedDiscord
    have hsq : Real.sqrt (((1 - p) ^ 3 * 0) ^ 2 + ((1 - p) ^ 3 * 0) ^ 2 + (1 / 2 : ℝ) ^ 2) = 1 / 2 := by
      simp
    have hmax : max |(1 - p) ^ 3 * (0 : ℝ)| (max |(1 - p) ^ 3 * (0 : ℝ)| |(1 / 2 : ℝ)|) = 1 / 2 := by
      norm_num
    rw [hsq, hmax, sub_self]
  have hzero2 : ∀ p : ℝ, oddEvolvedDiscord 3 (1 / 2) 0 0 p = 0 := by
    intro p
    unfold oddEvolvedDiscord
    have hsq : Real.sqrt (((1 - p) ^ 3 * (1 / 2 : ℝ)) ^ 2 + ((1 - p) ^ 3 * 0) ^ 2 + 0 ^ 2) =
        |(1 - p) ^ 3 * (1 / 2 : ℝ)| := by
      simp [Real.sqrt_sq_eq_abs]
    have hmax : max |(1 - p) ^ 3 * (1 / 2 : ℝ)| (max |(1 - p) ^ 3 * (0 : ℝ)| |(0 : ℝ)|) =
        |(1 - p) ^ 3 * (1 / 2 : ℝ)| := by
      simp [abs_nonneg]
    rw [hsq, hmax, sub_self]
  refine ⟨?_, ?_, hzero1, hzero2, ?_, ?_⟩
  · rw [pauliCorrOp_odd_posSemidef_iff 1]; norm_num
  · rw [pauliCorrOp_odd_posSemidef_iff 1]; norm_num
  · intro p
    have heq : oddEvolvedDiscord 3 0 0 (1 / 2) = fun _ => (0 : ℝ) := funext hzero1
    rw [heq]; exact hasDerivAt_const p 0
  · intro p
    have heq : oddEvolvedDiscord 3 (1 / 2) 0 0 = fun _ => (0 : ℝ) := funext hzero2
    rw [heq]; exact hasDerivAt_const p 0

/-- Helper lemma: `2 u / (1 - u²) > log((1 + u) / (1 - u))` for all `u ∈ (0, 1)`. -/
private theorem two_mul_div_sub_sq_gt_log {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    Real.log ((1 + u) / (1 - u)) < 2 * u / (1 - u ^ 2) := by
  let h : ℝ → ℝ := fun t => 2 * t / (1 - t ^ 2) - Real.log ((1 + t) / (1 - t))
  have hderiv : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt h (4 * t ^ 2 / (1 - t ^ 2) ^ 2) t := by
    intro t ht
    have ht1 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2]
    have hp : 0 < 1 + t := by linarith [ht.1]
    have hm : 0 < 1 - t := by linarith [ht.2]
    have hnum : HasDerivAt (fun x : ℝ => 2 * x) 2 t := by
      simpa using (hasDerivAt_id' t).const_mul 2
    have hden : HasDerivAt (fun x : ℝ => 1 - x ^ 2) (-(2 * t)) t := by
      have hsq : HasDerivAt (fun x : ℝ => x ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t)
      simpa using hsq.const_sub 1
    have hfrac : HasDerivAt (fun x : ℝ => 2 * x / (1 - x ^ 2))
        ((2 * (1 - t ^ 2) - 2 * t * (-(2 * t))) / (1 - t ^ 2) ^ 2) t :=
      hnum.div hden ht1
    have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + t)) t := by
      simpa using ((hasDerivAt_id' t).const_add 1).log hp.ne'
    have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - t)) t := by
      simpa using ((hasDerivAt_id' t).const_sub 1).log hm.ne'
    have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
        (1 / (1 + t) - (-1 / (1 - t))) t := by
      have hev : (fun x : ℝ => Real.log ((1 + x) / (1 - x))) =ᶠ[𝓝 t]
          fun x => Real.log (1 + x) - Real.log (1 - x) := by
        have hopen : IsOpen (Set.Ioo (0 : ℝ) 1) := isOpen_Ioo
        filter_upwards [hopen.mem_nhds ht] with x hx
        exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
      exact (hlog1.sub hlog2).congr_of_eventuallyEq hev
    convert hfrac.sub hlog using 1
    field_simp [ht1, hp.ne', hm.ne']
    ring
  have hcont : ContinuousOn h (Set.Icc 0 u) := by
    intro t ht
    have ht1 : 1 - t ^ 2 ≠ 0 := by nlinarith [ht.1, ht.2, hu1]
    have hp : 1 + t ≠ 0 := by linarith [ht.1]
    have hm : 1 - t ≠ 0 := by linarith [ht.2, hu1]
    have h1 : ContinuousAt (fun x : ℝ => 2 * x / (1 - x ^ 2)) t :=
      (continuousAt_const.mul continuousAt_id).div
        (continuousAt_const.sub (continuousAt_id.pow 2)) ht1
    have h2 : ContinuousAt (fun x : ℝ => Real.log ((1 + x) / (1 - x))) t :=
      ((continuousAt_const.add continuousAt_id).div
        (continuousAt_const.sub continuousAt_id) hm).log (div_ne_zero hp hm)
    exact (h1.sub h2).continuousWithinAt
  have hmono : StrictMonoOn h (Set.Icc 0 u) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 u) hcont ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht_in : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_trans ht.2 hu1⟩
    rw [(hderiv t ht_in).deriv]
    have ht1 : 0 < (1 - t ^ 2) ^ 2 := pow_pos (by nlinarith [ht_in.1, ht_in.2]) 2
    exact div_pos (mul_pos (by norm_num) (pow_pos ht_in.1 2)) ht1
  have hpos : h 0 < h u := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
  have h0 : h 0 = 0 := by simp [h]
  rw [h0] at hpos
  dsimp only [h] at hpos
  linarith

/-- Key monotonicity lemma underlying p. 7's unproved inequality:
`u ↦ log((1 + u) / (1 - u)) / u` is strictly increasing on `(0, 1)`. -/
theorem strictMonoOn_logRatio_div :
    StrictMonoOn (fun u : ℝ => Real.log ((1 + u) / (1 - u)) / u) (Set.Ioo 0 1) := by
  let g : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) / u
  have hderiv : ∀ u ∈ Set.Ioo (0 : ℝ) 1,
      HasDerivAt g ((2 * u / (1 - u ^ 2) - Real.log ((1 + u) / (1 - u))) / u ^ 2) u := by
    intro u hu
    have hp : 0 < 1 + u := by linarith [hu.1]
    have hm : 0 < 1 - u := by linarith [hu.2]
    have hlog1 : HasDerivAt (fun x : ℝ => Real.log (1 + x)) (1 / (1 + u)) u := by
      simpa using ((hasDerivAt_id' u).const_add 1).log hp.ne'
    have hlog2 : HasDerivAt (fun x : ℝ => Real.log (1 - x)) (-1 / (1 - u)) u := by
      simpa using ((hasDerivAt_id' u).const_sub 1).log hm.ne'
    have hlog : HasDerivAt (fun x : ℝ => Real.log ((1 + x) / (1 - x)))
        (2 / (1 - u ^ 2)) u := by
      have hev : (fun x : ℝ => Real.log ((1 + x) / (1 - x))) =ᶠ[𝓝 u]
          fun x => Real.log (1 + x) - Real.log (1 - x) := by
        filter_upwards [isOpen_Ioo.mem_nhds hu] with x hx
        exact Real.log_div (by linarith [hx.1]) (by linarith [hx.2])
      convert (hlog1.sub hlog2).congr_of_eventuallyEq hev using 1
      have hu1 : 1 - u ^ 2 ≠ 0 := by nlinarith [hu.1, hu.2]
      field_simp [hu1, hp.ne', hm.ne']
      ring
    convert hlog.div (hasDerivAt_id' u) hu.1.ne' using 1
    ring
  refine strictMonoOn_of_deriv_pos (convex_Ioo 0 1) ?_ ?_
  · intro u hu
    exact (hderiv u hu).continuousAt.continuousWithinAt
  · intro u hu
    rw [interior_Ioo] at hu
    rw [(hderiv u hu).deriv]
    have hnum : 0 < 2 * u / (1 - u ^ 2) - Real.log ((1 + u) / (1 - u)) := by
      linarith [two_mul_div_sub_sq_gt_log hu.1 hu.2]
    exact div_pos hnum (pow_pos hu.1 2)

/-- **Proof of the paper's unproved p. 7 core inequality** (for arbitrary odd `N` and `A ≥ θ²`):
for every `0 < θ < δ < 1` and `θ² ≤ A`,
`A * log₂((1 - δ) / (1 + δ)) < δ * θ * log₂((1 - θ) / (1 + θ))`. -/
theorem core_odd_deriv_ineq {θ δ A : ℝ} (hθ : 0 < θ) (hθδ : θ < δ) (hδ1 : δ < 1)
    (hA : θ ^ 2 ≤ A) :
    A * Real.logb 2 ((1 - δ) / (1 + δ)) < δ * θ * Real.logb 2 ((1 - θ) / (1 + θ)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hδpos : 0 < δ := lt_trans hθ hθδ
  have hθ1 : θ < 1 := lt_trans hθδ hδ1
  have hg : Real.log ((1 + θ) / (1 - θ)) / θ < Real.log ((1 + δ) / (1 - δ)) / δ :=
    strictMonoOn_logRatio_div ⟨hθ, hθ1⟩ ⟨hδpos, hδ1⟩ hθδ
  have hgθ_pos : 0 < Real.log ((1 + θ) / (1 - θ)) / θ := by
    refine div_pos (Real.log_pos ?_) hθ
    rw [one_lt_div (by linarith)]
    linarith
  have hgδ_pos : 0 < Real.log ((1 + δ) / (1 - δ)) / δ := lt_trans hgθ_pos hg
  have hstep1 : θ ^ 2 * δ * (Real.log ((1 + θ) / (1 - θ)) / θ) <
      A * δ * (Real.log ((1 + δ) / (1 - δ)) / δ) := by
    calc θ ^ 2 * δ * (Real.log ((1 + θ) / (1 - θ)) / θ)
        < θ ^ 2 * δ * (Real.log ((1 + δ) / (1 - δ)) / δ) :=
          mul_lt_mul_of_pos_left hg (by positivity)
      _ ≤ A * δ * (Real.log ((1 + δ) / (1 - δ)) / δ) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hA hδpos.le) hgδ_pos.le
  have hsimpL : θ ^ 2 * δ * (Real.log ((1 + θ) / (1 - θ)) / θ) =
      δ * θ * Real.log ((1 + θ) / (1 - θ)) := by
    field_simp [hθ.ne']
  have hsimpR : A * δ * (Real.log ((1 + δ) / (1 - δ)) / δ) =
      A * Real.log ((1 + δ) / (1 - δ)) := by
    field_simp [hδpos.ne']
  rw [hsimpL, hsimpR] at hstep1
  have hflip : ∀ u : ℝ, 0 < u → u < 1 →
      Real.logb 2 ((1 - u) / (1 + u)) = -Real.log ((1 + u) / (1 - u)) / Real.log 2 := by
    intro u _ _
    unfold Real.logb
    rw [show (1 - u) / (1 + u) = ((1 + u) / (1 - u))⁻¹ by rw [inv_div], Real.log_inv]
  rw [hflip δ hδpos hδ1, hflip θ hθ hθ1]
  have hdiv := div_lt_div_of_pos_right hstep1 hlog2
  have h1 : A * (-Real.log ((1 + δ) / (1 - δ)) / Real.log 2) =
      -(A * Real.log ((1 + δ) / (1 - δ)) / Real.log 2) := by ring
  have h2 : δ * θ * (-Real.log ((1 + θ) / (1 - θ)) / Real.log 2) =
      -(δ * θ * Real.log ((1 + θ) / (1 - θ)) / Real.log 2) := by ring
  linarith

/-- Helper: when `θ(p) = (1 - p)^N * M` on an open interval `(a, b) ⊆ (0, 1)` where
`0 < θ(p) < δ(p) < 1`, the function `p ↦ (1/2) paperH (δ(p)) - (1/2) paperH ((1 - p)^N * M)`
has strictly negative derivative. -/
private theorem hasDerivAt_odd_active_neg (N : ℕ) (hN : 1 ≤ N) {c₁ c₂ c₃ M p : ℝ}
    (_hp0 : 0 < p) (hp1 : p < 1) (hM : 0 < M) (hMle : M ^ 2 ≤ c₁ ^ 2 + c₂ ^ 2)
    (hstrict : ((1 - p) ^ N * M) ^ 2 < ((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2)
    (hle1 : ((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2 < 1) :
    ∃ d : ℝ, d < 0 ∧
      HasDerivAt
        (fun x : ℝ =>
          (1 / 2) * paperH (Real.sqrt (((1 - x) ^ N * c₁) ^ 2 + ((1 - x) ^ N * c₂) ^ 2 + c₃ ^ 2)) -
            (1 / 2) * paperH ((1 - x) ^ N * M))
        d p := by
  have h1mp : 0 < 1 - p := by linarith
  set q := (1 - p) ^ N
  have hq : 0 < q := pow_pos h1mp N
  set θ := q * M
  have hθ : 0 < θ := mul_pos hq hM
  set S := (q * c₁) ^ 2 + (q * c₂) ^ 2 + c₃ ^ 2
  set δ := Real.sqrt S
  have hθδ : θ < δ := by
    have := Real.sqrt_lt_sqrt (sq_nonneg θ) hstrict
    rwa [Real.sqrt_sq hθ.le] at this
  have hδpos : 0 < δ := lt_trans hθ hθδ
  have hSpos : 0 < S := by nlinarith [hθ]
  have hδ1 : δ < 1 := by
    calc δ = Real.sqrt S := rfl
      _ < Real.sqrt 1 := Real.sqrt_lt_sqrt hSpos.le hle1
      _ = 1 := Real.sqrt_one
  have hθ1 : θ < 1 := lt_trans hθδ hδ1
  have hq_deriv : HasDerivAt (fun x : ℝ => (1 - x) ^ N) (-(N : ℝ) * (1 - p) ^ (N - 1)) p := by
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_id' p).const_sub 1
    convert h1.pow N using 1
    ring
  have hθ_deriv : HasDerivAt (fun x : ℝ => (1 - x) ^ N * M)
      (-(N : ℝ) * (1 - p) ^ (N - 1) * M) p := hq_deriv.mul_const M
  have hS_deriv : HasDerivAt (fun x : ℝ => ((1 - x) ^ N * c₁) ^ 2 + ((1 - x) ^ N * c₂) ^ 2 + c₃ ^ 2)
      (-2 * (N : ℝ) * (1 - p) ^ (2 * N - 1) * (c₁ ^ 2 + c₂ ^ 2)) p := by
    have hpow2 : ∀ x : ℝ, ((1 - x) ^ N * c₁) ^ 2 + ((1 - x) ^ N * c₂) ^ 2 + c₃ ^ 2 =
        (c₁ ^ 2 + c₂ ^ 2) * (1 - x) ^ (2 * N) + c₃ ^ 2 := by
      intro x; rw [mul_pow, mul_pow, ← pow_mul, mul_comm N 2]; ring
    simp_rw [hpow2]
    have h1 : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := by
      simpa using (hasDerivAt_id' p).const_sub 1
    have h2N : HasDerivAt (fun x : ℝ => (1 - x) ^ (2 * N))
        (-(2 * (N : ℝ)) * (1 - p) ^ (2 * N - 1)) p := by
      convert h1.pow (2 * N) using 1
      push_cast; ring
    convert (h2N.const_mul (c₁ ^ 2 + c₂ ^ 2)).add_const (c₃ ^ 2) using 1
    ring
  have hδ_deriv : HasDerivAt
      (fun x : ℝ => Real.sqrt (((1 - x) ^ N * c₁) ^ 2 + ((1 - x) ^ N * c₂) ^ 2 + c₃ ^ 2))
      ((-(N : ℝ) * (1 - p) ^ (2 * N - 1) * (c₁ ^ 2 + c₂ ^ 2)) / δ) p := by
    have hsqrt_eq : ∀ x : ℝ,
        Real.sqrt (((1 - x) ^ N * c₁) ^ 2 + ((1 - x) ^ N * c₂) ^ 2 + c₃ ^ 2) =
          (((1 - x) ^ N * c₁) ^ 2 + ((1 - x) ^ N * c₂) ^ 2 + c₃ ^ 2) ^ (1 / 2 : ℝ) :=
      fun x => Real.sqrt_eq_rpow _
    simp_rw [hsqrt_eq]
    convert hS_deriv.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hSpos.ne') using 1
    rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hSpos.le,
      ← Real.sqrt_eq_rpow]
    dsimp only [δ, S]
    ring
  have hHδ := (hasDerivAt_paperH (by linarith) hδ1).comp p hδ_deriv
  have hHθ := (hasDerivAt_paperH (by linarith) hθ1).comp p hθ_deriv
  have hcomb := (hHδ.const_mul (1 / 2)).sub (hHθ.const_mul (1 / 2))
  refine ⟨_, ?_, hcomb⟩
  have hA : θ ^ 2 ≤ q ^ 2 * (c₁ ^ 2 + c₂ ^ 2) := by
    dsimp only [θ]; rw [mul_pow]
    exact mul_le_mul_of_nonneg_left hMle (sq_nonneg q)
  have hineq := core_odd_deriv_ineq hθ hθδ hδ1 hA
  have hflip : ∀ u : ℝ, 0 < u → u < 1 →
      Real.logb 2 ((1 + u) / (1 - u)) = -Real.logb 2 ((1 - u) / (1 + u)) := by
    intro u hu0 hu1
    unfold Real.logb
    rw [show (1 - u) / (1 + u) = ((1 + u) / (1 - u))⁻¹ by rw [inv_div], Real.log_inv]
    ring
  rw [hflip δ hδpos hδ1, hflip θ hθ hθ1]
  have hpow_rel1 : (1 - p) ^ (2 * N - 1) * (1 - p) = q ^ 2 := by
    dsimp only [q]
    rw [← pow_succ, show 2 * N - 1 + 1 = 2 * N by omega, pow_mul', sq]
  have hpow_rel2 : (1 - p) ^ (N - 1) * (1 - p) = q := by
    dsimp only [q]
    rw [← pow_succ, show N - 1 + 1 = N by omega]
  have hfactor :
      1 / 2 * (-Real.logb 2 ((1 - δ) / (1 + δ)) * (-(N : ℝ) * (1 - p) ^ (2 * N - 1) * (c₁ ^ 2 + c₂ ^ 2) / δ)) -
      1 / 2 * (-Real.logb 2 ((1 - θ) / (1 + θ)) * (-(N : ℝ) * (1 - p) ^ (N - 1) * M)) =
      ((N : ℝ) / (2 * δ * (1 - p))) *
        (q ^ 2 * (c₁ ^ 2 + c₂ ^ 2) * Real.logb 2 ((1 - δ) / (1 + δ)) -
          δ * θ * Real.logb 2 ((1 - θ) / (1 + θ))) := by
    have hδne : δ ≠ 0 := hδpos.ne'
    have h1mpne : 1 - p ≠ 0 := h1mp.ne'
    field_simp [hδne, h1mpne]
    calc (1 - p) * (Real.logb 2 ((1 - δ) / (1 + δ)) * (1 - p) ^ (2 * N - 1) * (c₁ ^ 2 + c₂ ^ 2) -
            δ * Real.logb 2 ((1 - θ) / (1 + θ)) * (1 - p) ^ (N - 1) * M)
        = ((1 - p) ^ (2 * N - 1) * (1 - p)) * (c₁ ^ 2 + c₂ ^ 2) * Real.logb 2 ((1 - δ) / (1 + δ)) -
            δ * (((1 - p) ^ (N - 1) * (1 - p)) * M) * Real.logb 2 ((1 - θ) / (1 + θ)) := by ring
      _ = q ^ 2 * (c₁ ^ 2 + c₂ ^ 2) * Real.logb 2 ((1 - δ) / (1 + δ)) -
            δ * θ * Real.logb 2 ((1 - θ) / (1 + θ)) := by rw [hpow_rel1, hpow_rel2]
      _ = Real.logb 2 ((1 - δ) / (1 + δ)) * (c₁ ^ 2 + c₂ ^ 2) * q ^ 2 -
            δ * θ * Real.logb 2 ((1 - θ) / (1 + θ)) := by ring
  rw [hfactor]
  have hpos_pref : 0 < (N : ℝ) / (2 * δ * (1 - p)) := by
    have hNpos : (0 : ℝ) < N := by exact_mod_cast (by omega : 0 < N)
    positivity
  exact mul_neg_of_pos_of_neg hpos_pref (by linarith)

/-- Helper: when `at least two` of `(c₁, c₂, c₃)` are nonzero (expressed cleanly as
`max |c₁| (max |c₂| |c₃|) < √(c₁² + c₂² + c₃²)` or equivalently `(c₁ ≠ 0 ∧ c₂ ≠ 0) ∨ (c₁ ≠ 0 ∧ c₃ ≠ 0) ∨ (c₂ ≠ 0 ∧ c₃ ≠ 0)`),
`oddEvolvedDiscord N c₁ c₂ c₃` is strictly decreasing on `[0, 1]` for every `N ≥ 1` and valid
`c₁² + c₂² + c₃² ≤ 1`. -/
theorem repaired_odd_phaseFlip_strictAnti (N : ℕ) (hN : 1 ≤ N) {c₁ c₂ c₃ : ℝ}
    (hvalid : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 ≤ 1)
    (htwo : (c₁ ≠ 0 ∧ c₂ ≠ 0) ∨ (c₁ ≠ 0 ∧ c₃ ≠ 0) ∨ (c₂ ≠ 0 ∧ c₃ ≠ 0)) :
    StrictAntiOn (oddEvolvedDiscord N c₁ c₂ c₃) (Set.Icc 0 1) := by
  set M := max |c₁| |c₂|
  have hM_pos : 0 < M := by
    rcases htwo with ⟨h1, _⟩ | ⟨h1, _⟩ | ⟨h2, _⟩
    · exact lt_of_lt_of_le (abs_pos.mpr h1) (le_max_left _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr h1) (le_max_left _ _)
    · exact lt_of_lt_of_le (abs_pos.mpr h2) (le_max_right _ _)
  have hMsq_le : M ^ 2 ≤ c₁ ^ 2 + c₂ ^ 2 := by
    dsimp only [M]
    rcases le_total |c₁| |c₂| with h12 | h21
    · rw [max_eq_right h12, sq_abs]; linarith [sq_nonneg c₁]
    · rw [max_eq_left h21, sq_abs]; linarith [sq_nonneg c₂]
  have hc12_pos : 0 < c₁ ^ 2 + c₂ ^ 2 := lt_of_lt_of_le (pow_pos hM_pos 2) hMsq_le
  have hθ_eq : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      max |(1 - p) ^ N * c₁| (max |(1 - p) ^ N * c₂| |c₃|) = max ((1 - p) ^ N * M) |c₃| := by
    intro p hp
    have hq_nn : 0 ≤ (1 - p) ^ N := pow_nonneg (by linarith [hp.2]) N
    rw [abs_mul, abs_mul, abs_of_nonneg hq_nn, ← max_assoc,
      ← mul_max_of_nonneg |c₁| |c₂| hq_nn]
  have hδ_strictAnti : StrictAntiOn
      (fun p : ℝ => Real.sqrt (((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2))
      (Set.Icc 0 1) := by
    intro p₁ hp₁ p₂ hp₂ hlt
    have h1 : 0 ≤ 1 - p₂ := by linarith [hp₂.2]
    have h2 : 1 - p₂ < 1 - p₁ := by linarith
    have hpow : (1 - p₂) ^ N < (1 - p₁) ^ N := pow_lt_pow_left₀ h2 h1 (by omega)
    have hsq : ((1 - p₂) ^ N) ^ 2 < ((1 - p₁) ^ N) ^ 2 :=
      pow_lt_pow_left₀ hpow (pow_nonneg h1 N) two_ne_zero
    refine Real.sqrt_lt_sqrt (by positivity) ?_
    have ha : ((1 - p₂) ^ N * c₁) ^ 2 + ((1 - p₂) ^ N * c₂) ^ 2 + c₃ ^ 2 =
        ((1 - p₂) ^ N) ^ 2 * (c₁ ^ 2 + c₂ ^ 2) + c₃ ^ 2 := by ring
    have hb : ((1 - p₁) ^ N * c₁) ^ 2 + ((1 - p₁) ^ N * c₂) ^ 2 + c₃ ^ 2 =
        ((1 - p₁) ^ N) ^ 2 * (c₁ ^ 2 + c₂ ^ 2) + c₃ ^ 2 := by ring
    rw [ha, hb]
    nlinarith [hc12_pos]
  have hδ_le1 : ∀ p ∈ Set.Icc (0 : ℝ) 1,
      Real.sqrt (((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2) ≤ 1 := by
    intro p hp
    have hq_le1 : (1 - p) ^ N ≤ 1 := pow_le_one₀ (by linarith [hp.2]) (by linarith [hp.1])
    have hq_nn : 0 ≤ (1 - p) ^ N := pow_nonneg (by linarith [hp.2]) N
    have hsum : ((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2 ≤ 1 := by
      have : ((1 - p) ^ N) ^ 2 ≤ 1 := by nlinarith
      have halg : ((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2 =
          ((1 - p) ^ N) ^ 2 * (c₁ ^ 2 + c₂ ^ 2) + c₃ ^ 2 := by ring
      rw [halg]; nlinarith [hc12_pos, hvalid]
    exact le_trans (Real.sqrt_le_sqrt hsum) (by norm_num)
  have hcont_δ : ContinuousOn
      (fun p : ℝ => Real.sqrt (((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2))
      (Set.Icc 0 1) := by
    refine Continuous.continuousOn ?_
    exact (((((continuous_const.sub continuous_id).pow N).mul continuous_const).pow 2).add
      ((((continuous_const.sub continuous_id).pow N).mul continuous_const).pow 2) |>.add
      continuous_const).sqrt
  have hactive_anti : ∀ a : ℝ, 0 < a → a ≤ 1 →
      (∀ p ∈ Set.Icc 0 a, |c₃| ≤ (1 - p) ^ N * M) →
      StrictAntiOn (oddEvolvedDiscord N c₁ c₂ c₃) (Set.Icc 0 a) := by
    intro a ha0 ha1 hdom
    let f : ℝ → ℝ := fun p =>
      (1 / 2) * paperH (Real.sqrt (((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2)) -
        (1 / 2) * paperH ((1 - p) ^ N * M)
    have hfeq : Set.EqOn (oddEvolvedDiscord N c₁ c₂ c₃) f (Set.Icc 0 a) := by
      intro p hp
      have hp01 : p ∈ Set.Icc (0 : ℝ) 1 := ⟨hp.1, le_trans hp.2 ha1⟩
      unfold oddEvolvedDiscord
      rw [hθ_eq p hp01, max_eq_left (hdom p hp)]
    have hfcont : ContinuousOn f (Set.Icc 0 a) := by
      have h1 : ContinuousOn
          (fun p => paperH (Real.sqrt (((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2)))
          (Set.Icc 0 a) :=
        continuousOn_paperH.comp (hcont_δ.mono (Set.Icc_subset_Icc_right ha1)) fun p hp =>
          ⟨Real.sqrt_nonneg _, hδ_le1 p ⟨hp.1, le_trans hp.2 ha1⟩⟩
      have hMle1 : M ≤ 1 := by
        have hMsq1 : M ^ 2 ≤ 1 := by linarith [hMsq_le, hvalid, sq_nonneg c₃]
        nlinarith [hM_pos]
      have h2 : ContinuousOn (fun p => paperH ((1 - p) ^ N * M)) (Set.Icc 0 a) :=
        continuousOn_paperH.comp
          ((((continuous_const.sub continuous_id).pow N).mul continuous_const).continuousOn)
          fun p hp => by
            have hq_nn : 0 ≤ (1 - p) ^ N := pow_nonneg (by linarith [hp.2, ha1]) N
            have hq_le1 : (1 - p) ^ N ≤ 1 := pow_le_one₀ (by linarith [hp.2, ha1]) (by linarith [hp.1])
            exact ⟨mul_nonneg hq_nn hM_pos.le, by nlinarith⟩
      exact (continuousOn_const.mul h1).sub (continuousOn_const.mul h2)
    have hfanti : StrictAntiOn f (Set.Icc 0 a) := by
      refine strictAntiOn_of_deriv_neg (convex_Icc 0 a) hfcont ?_
      intro p hp
      rw [interior_Icc] at hp
      have hp1 : p < 1 := lt_of_lt_of_le hp.2 ha1
      have h1mp : 0 < 1 - p := by linarith
      have hq_pos : 0 < (1 - p) ^ N := pow_pos h1mp N
      have hq_lt1 : (1 - p) ^ N < 1 := pow_lt_one₀ h1mp.le (by linarith [hp.1]) (by omega)
      have hle1 : ((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2 < 1 := by
        have hq2 : ((1 - p) ^ N) ^ 2 < 1 := by nlinarith
        have halg : ((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2 =
            ((1 - p) ^ N) ^ 2 * (c₁ ^ 2 + c₂ ^ 2) + c₃ ^ 2 := by ring
        rw [halg]; nlinarith [hc12_pos, hvalid]
      have hstrict : ((1 - p) ^ N * M) ^ 2 <
          ((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2 := by
        have hsum_strict : M ^ 2 < c₁ ^ 2 + c₂ ^ 2 ∨ 0 < c₃ ^ 2 := by
          rcases htwo with ⟨h1, h2⟩ | ⟨_, h3⟩ | ⟨_, h3⟩
          · left
            dsimp only [M]
            rcases le_total |c₁| |c₂| with h12 | h21
            · rw [max_eq_right h12, sq_abs]; nlinarith [sq_pos_of_ne_zero h1]
            · rw [max_eq_left h21, sq_abs]; nlinarith [sq_pos_of_ne_zero h2]
          · right; exact sq_pos_of_ne_zero h3
          · right; exact sq_pos_of_ne_zero h3
        have halg : ((1 - p) ^ N * c₁) ^ 2 + ((1 - p) ^ N * c₂) ^ 2 + c₃ ^ 2 =
            ((1 - p) ^ N) ^ 2 * (c₁ ^ 2 + c₂ ^ 2) + c₃ ^ 2 := by ring
        rw [halg, mul_pow]
        rcases hsum_strict with hs | hs
        · nlinarith [sq_pos_of_pos hq_pos, sq_nonneg c₃]
        · nlinarith [sq_pos_of_pos hq_pos, hMsq_le]
      obtain ⟨d, hd, hderiv⟩ := hasDerivAt_odd_active_neg N hN hp.1 hp1 hM_pos hMsq_le hstrict hle1
      rwa [hderiv.deriv]
    intro x hx y hy hxy
    rw [hfeq hx, hfeq hy]
    exact hfanti hx hy hxy
  have hconst_anti : ∀ a : ℝ, 0 ≤ a → a ≤ 1 →
      (∀ p ∈ Set.Icc a 1, (1 - p) ^ N * M ≤ |c₃|) →
      StrictAntiOn (oddEvolvedDiscord N c₁ c₂ c₃) (Set.Icc a 1) := by
    intro a ha0 ha1 hdom x hx y hy hxy
    have hx01 : x ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 hx.1, hx.2⟩
    have hy01 : y ∈ Set.Icc (0 : ℝ) 1 := ⟨le_trans ha0 hy.1, hy.2⟩
    unfold oddEvolvedDiscord
    rw [hθ_eq x hx01, hθ_eq y hy01, max_eq_right (hdom x hx), max_eq_right (hdom y hy)]
    have hδlt := hδ_strictAnti hx01 hy01 hxy
    have hHlt := strictMonoOn_paperH
      ⟨Real.sqrt_nonneg _, hδ_le1 y hy01⟩
      ⟨Real.sqrt_nonneg _, hδ_le1 x hx01⟩ hδlt
    linarith
  by_cases hdom3 : M ≤ |c₃|
  · exact hconst_anti 0 le_rfl (by norm_num) fun p hp => by
      have hq_le1 : (1 - p) ^ N ≤ 1 := pow_le_one₀ (by linarith [hp.2]) (by linarith [hp.1])
      nlinarith [hM_pos]
  · push Not at hdom3
    by_cases hc3 : c₃ = 0
    · exact hactive_anti 1 one_pos le_rfl fun p hp => by
        rw [hc3, abs_zero]
        exact mul_nonneg (pow_nonneg (by linarith [hp.2]) N) hM_pos.le
    · have hc3_pos : 0 < |c₃| := abs_pos.mpr hc3
      have hratio_pos : 0 < |c₃| / M := div_pos hc3_pos hM_pos
      have hratio_lt1 : |c₃| / M < 1 := (div_lt_one hM_pos).mpr hdom3
      set p_star := 1 - (|c₃| / M) ^ ((N : ℝ)⁻¹)
      have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < N))
      have hrpow_pos : 0 < (|c₃| / M) ^ ((N : ℝ)⁻¹) := Real.rpow_pos_of_pos hratio_pos _
      have hrpow_lt1 : (|c₃| / M) ^ ((N : ℝ)⁻¹) < 1 := Real.rpow_lt_one hratio_pos.le hratio_lt1 hNpos
      have hp_pos : 0 < p_star := by dsimp [p_star]; linarith
      have hp_lt1 : p_star < 1 := by dsimp [p_star]; linarith
      have h1mp_pow : (1 - p_star) ^ N = |c₃| / M := by
        have h1 : 1 - p_star = (|c₃| / M) ^ ((N : ℝ)⁻¹) := by dsimp [p_star]; ring
        rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul hratio_pos.le,
          inv_mul_cancel₀ (by exact_mod_cast (by omega : N ≠ 0)), Real.rpow_one]
      have hleft := hactive_anti p_star hp_pos hp_lt1.le fun p hp => by
        have hle : 1 - p_star ≤ 1 - p := by linarith [hp.2]
        have hpow : (1 - p_star) ^ N ≤ (1 - p) ^ N :=
          pow_le_pow_left₀ (by linarith) hle N
        rw [h1mp_pow] at hpow
        have := mul_le_mul_of_nonneg_right hpow hM_pos.le
        rwa [div_mul_cancel₀ _ hM_pos.ne'] at this
      have hright := hconst_anti p_star hp_pos.le hp_lt1.le fun p hp => by
        have hle : 1 - p ≤ 1 - p_star := by linarith [hp.1]
        have hpow : (1 - p) ^ N ≤ (1 - p_star) ^ N :=
          pow_le_pow_left₀ (by linarith [hp.2]) hle N
        rw [h1mp_pow] at hpow
        have := mul_le_mul_of_nonneg_right hpow hM_pos.le
        rwa [div_mul_cancel₀ _ hM_pos.ne'] at this
      intro x hx y hy hxy
      rcases le_total y p_star with hyp | hpy
      · exact hleft ⟨hx.1, le_trans hxy.le hyp⟩ ⟨hy.1, hyp⟩ hxy
      · rcases le_total p_star x with hpx | hxp
        · exact hright ⟨hpx, hx.2⟩ ⟨hpy, hy.2⟩ hxy
        · rcases eq_or_lt_of_le hxp with rfl | hxlt
          · exact hright ⟨le_rfl, hx.2⟩ ⟨hpy, hy.2⟩ hxy
          · rcases eq_or_lt_of_le hpy with rfl | hylt
            · exact hleft ⟨hx.1, hxy.le⟩ ⟨hy.1, le_rfl⟩ hxy
            · exact lt_trans (hright ⟨le_rfl, hp_lt1.le⟩ ⟨hpy, hy.2⟩ hylt)
                (hleft ⟨hx.1, hxp⟩ ⟨hp_pos.le, le_rfl⟩ hxlt)

/-- **Absence of frozen quantum discord for all odd `N = 2v + 1 ≥ 3`** (Sec. III, pp. 6–8):
for every valid initial odd-`N` Pauli-correlation state, if at least two of `(c₁, c₂, c₃)` are
nonzero then `D(ε_p(ρ))` takes strictly distinct values at every `0 ≤ p₁ < p₂ ≤ 1` (no nontrivial
frozen plateau exists); otherwise `D(ε_p(ρ)) = 0` identically on `[0, 1]`. -/
theorem odd_no_frozen_discord (v : ℕ) (hv : 1 ≤ v) {c₁ c₂ c₃ : ℝ}
    (hpsd : (pauliCorrOp (2 * v + 1) ![c₁, c₂, c₃]).PosSemidef) :
    (((c₁ ≠ 0 ∧ c₂ ≠ 0) ∨ (c₁ ≠ 0 ∧ c₃ ≠ 0) ∨ (c₂ ≠ 0 ∧ c₃ ≠ 0)) →
      ∀ p₁ p₂ : ℝ, 0 ≤ p₁ → p₁ < p₂ → p₂ ≤ 1 →
        oddEvolvedDiscord (2 * v + 1) c₁ c₂ c₃ p₂ <
          oddEvolvedDiscord (2 * v + 1) c₁ c₂ c₃ p₁) ∧
    (¬((c₁ ≠ 0 ∧ c₂ ≠ 0) ∨ (c₁ ≠ 0 ∧ c₃ ≠ 0) ∨ (c₂ ≠ 0 ∧ c₃ ≠ 0)) →
      ∀ p : ℝ, oddEvolvedDiscord (2 * v + 1) c₁ c₂ c₃ p = 0) := by
  have hvalid : c₁ ^ 2 + c₂ ^ 2 + c₃ ^ 2 ≤ 1 := by
    have h := (pauliCorrOp_odd_posSemidef_iff v ![c₁, c₂, c₃]).mp hpsd
    simpa [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two] using h
  refine ⟨fun htwo p₁ p₂ hp₁ hlt hp₂ =>
    repaired_odd_phaseFlip_strictAnti (2 * v + 1) (by omega) hvalid htwo
      ⟨hp₁, le_trans hlt.le hp₂⟩ ⟨le_trans hp₁ hlt.le, hp₂⟩ hlt, ?_⟩
  intro hnot p
  have hcases : (c₁ = 0 ∧ c₂ = 0) ∨ (c₁ = 0 ∧ c₃ = 0) ∨ (c₂ = 0 ∧ c₃ = 0) := by
    by_cases h1 : c₁ = 0
    · by_cases h2 : c₂ = 0
      · exact Or.inl ⟨h1, h2⟩
      · by_cases h3 : c₃ = 0
        · exact Or.inr (Or.inl ⟨h1, h3⟩)
        · exact absurd (Or.inr (Or.inr ⟨h2, h3⟩)) hnot
    · by_cases h2 : c₂ = 0
      · by_cases h3 : c₃ = 0
        · exact Or.inr (Or.inr ⟨h2, h3⟩)
        · exact absurd (Or.inr (Or.inl ⟨h1, h3⟩)) hnot
      · exact absurd (Or.inl ⟨h1, h2⟩) hnot
  unfold oddEvolvedDiscord
  rcases hcases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · simp [Real.sqrt_sq_eq_abs, abs_nonneg]
  · simp only [zero_pow two_ne_zero, mul_zero, zero_add, add_zero, abs_zero, Real.sqrt_sq_eq_abs]
    rw [max_eq_left (by positivity : (0 : ℝ) ≤ |(1 - p) ^ (2 * v + 1) * c₂|),
      max_eq_right (by positivity : (0 : ℝ) ≤ |(1 - p) ^ (2 * v + 1) * c₂|), sub_self]
  · simp only [zero_pow two_ne_zero, mul_zero, add_zero, abs_zero, Real.sqrt_sq_eq_abs, max_self]
    rw [max_eq_left (by positivity : (0 : ℝ) ≤ |(1 - p) ^ (2 * v + 1) * c₁|), sub_self]

/-! ## Section 4: Even-`N` frozen discord (`N = 4v` and `N = 4v - 2`) and Fig. 2 benchmark -/

/-- Fundamental logarithmic factorization identity for frozen-discord states (`a, b ∈ [-1, 1]`):
`(1/4) [qlog((1+a)(1-b)) + qlog((1-a)(1-b)) + qlog((1-a)(1+b)) + qlog((1+a)(1+b))] = (1/2) (paperH a + paperH b)`. -/
theorem qlog_product_four_sum {a b : ℝ} (ha0 : -1 ≤ a) (ha1 : a ≤ 1) (hb0 : -1 ≤ b) (hb1 : b ≤ 1) :
    (1 / 4) * (qlog ((1 + a) * (1 - b)) + qlog ((1 - a) * (1 - b)) +
        qlog ((1 - a) * (1 + b)) + qlog ((1 + a) * (1 + b))) =
      (1 / 2) * paperH a + (1 / 2) * paperH b := by
  have hmul : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → qlog (x * y) = y * qlog x + x * qlog y := by
    intro x y hx hy
    unfold qlog
    by_cases hx0 : x = 0
    · subst hx0; simp
    · by_cases hy0 : y = 0
      · subst hy0; simp
      · rw [Real.logb_mul hx0 hy0]; ring
  rw [hmul (1 + a) (1 - b) (by linarith) (by linarith),
    hmul (1 - a) (1 - b) (by linarith) (by linarith),
    hmul (1 - a) (1 + b) (by linarith) (by linarith),
    hmul (1 + a) (1 + b) (by linarith) (by linarith)]
  unfold paperH
  ring

/-- Positivity of frozen-discord initial states for `N = 4(v + 1)` (`c₂ = c₁ c₃`) and
`N = 4v + 2` (`c₂ = -c₁ c₃`) whenever `|c₁| ≤ 1` and `|c₃| ≤ 1`. -/
theorem even_frozen_posSemidef (v : ℕ) {c₁ c₃ : ℝ} (hc₁ : |c₁| ≤ 1) (hc₃ : |c₃| ≤ 1) :
    (pauliCorrOp (4 * v + 4) ![c₁, c₁ * c₃, c₃]).PosSemidef ∧
      (pauliCorrOp (4 * v + 2) ![c₁, -(c₁ * c₃), c₃]).PosSemidef := by
  rcases abs_le.mp hc₁ with ⟨ha0, ha1⟩
  rcases abs_le.mp hc₃ with ⟨hb0, hb1⟩
  constructor
  · rw [pauliCorrOp_mod4_eq0_posSemidef_iff v]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩
  · rw [pauliCorrOp_mod4_eq2_posSemidef_iff v]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]
    exact ⟨by nlinarith, by nlinarith, by nlinarith, by nlinarith⟩

/-- Exact factored discord for `N = 4(v + 1)` (`c₂ = c₁ c₃`, Sec. III p. 8) under the local
phase-flip channel:
`D(ε_p(ρ)) = (1/2) paperH c₃ + (1/2) paperH ((1 - p)^N c₁) - (1/2) paperH (max |(1 - p)^N c₁| |c₃|)`. -/
theorem even_mod4_eq0_factored_discord (v : ℕ) {c₁ c₃ p : ℝ}
    (hc₁ : |c₁| ≤ 1) (hc₃ : |c₃| ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let N := 4 * v + 4
    let hpsd := (even_frozen_posSemidef v hc₁ hc₃).1
    let hpsd' := localPhaseFlipChannel_pauliCorrOp_posSemidef N hp0 (by linarith) hpsd
    multipartiteQuantumDiscord (4 * v + 3) (pauliCorrMState N (by omega) _ hpsd') =
      (1 / 2) * paperH c₃ + (1 / 2) * paperH ((1 - p) ^ N * c₁) -
        (1 / 2) * paperH (max |(1 - p) ^ N * c₁| |c₃|) := by
  dsimp only
  set N := 4 * v + 4
  rw [theorem1_mod4_eq0 v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set a := (1 - p) ^ N * c₁
  have hq_nn : 0 ≤ (1 - p) ^ N := pow_nonneg (by linarith) N
  have hq_le1 : (1 - p) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have ha_abs : |a| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hq_nn]
    nlinarith [abs_nonneg c₁]
  have hmax_eq : max |a| (max |(1 - p) ^ N * (c₁ * c₃)| |c₃|) = max |a| |c₃| := by
    have h2le : |(1 - p) ^ N * (c₁ * c₃)| ≤ |a| := by
      have : (1 - p) ^ N * (c₁ * c₃) = a * c₃ := by dsimp [a]; ring
      rw [this, abs_mul]
      nlinarith [abs_nonneg a]
    rw [← max_assoc, max_eq_left h2le]
  rw [hmax_eq]
  have h1 : 1 + a - (1 - p) ^ N * (c₁ * c₃) - c₃ = (1 + a) * (1 - c₃) := by dsimp [a]; ring
  have h2 : 1 - a + (1 - p) ^ N * (c₁ * c₃) - c₃ = (1 - a) * (1 - c₃) := by dsimp [a]; ring
  have h3 : 1 - a - (1 - p) ^ N * (c₁ * c₃) + c₃ = (1 - a) * (1 + c₃) := by dsimp [a]; ring
  have h4 : 1 + a + (1 - p) ^ N * (c₁ * c₃) + c₃ = (1 + a) * (1 + c₃) := by dsimp [a]; ring
  rw [h1, h2, h3, h4, qlog_product_four_sum (abs_le.mp ha_abs).1 (abs_le.mp ha_abs).2
    (abs_le.mp hc₃).1 (abs_le.mp hc₃).2]
  ring

/-- Exact factored discord for `N = 4v + 2` (`c₂ = -c₁ c₃`, Sec. III p. 8) under the local
phase-flip channel:
`D(ε_p(ρ)) = (1/2) paperH c₃ + (1/2) paperH ((1 - p)^N c₁) - (1/2) paperH (max |(1 - p)^N c₁| |c₃|)`. -/
theorem even_mod4_eq2_factored_discord (v : ℕ) {c₁ c₃ p : ℝ}
    (hc₁ : |c₁| ≤ 1) (hc₃ : |c₃| ≤ 1) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    let N := 4 * v + 2
    let hpsd := (even_frozen_posSemidef v hc₁ hc₃).2
    let hpsd' := localPhaseFlipChannel_pauliCorrOp_posSemidef N hp0 (by linarith) hpsd
    multipartiteQuantumDiscord (4 * v + 1) (pauliCorrMState N (by omega) _ hpsd') =
      (1 / 2) * paperH c₃ + (1 / 2) * paperH ((1 - p) ^ N * c₁) -
        (1 / 2) * paperH (max |(1 - p) ^ N * c₁| |c₃|) := by
  dsimp only
  set N := 4 * v + 2
  rw [theorem1_mod4_eq2 v]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  set a := (1 - p) ^ N * c₁
  have hq_nn : 0 ≤ (1 - p) ^ N := pow_nonneg (by linarith) N
  have hq_le1 : (1 - p) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
  have ha_abs : |a| ≤ 1 := by
    rw [abs_mul, abs_of_nonneg hq_nn]
    nlinarith [abs_nonneg c₁]
  have hmax_eq : max |a| (max |(1 - p) ^ N * -(c₁ * c₃)| |c₃|) = max |a| |c₃| := by
    have h2le : |(1 - p) ^ N * -(c₁ * c₃)| ≤ |a| := by
      have : (1 - p) ^ N * -(c₁ * c₃) = -(a * c₃) := by dsimp [a]; ring
      rw [this, abs_neg, abs_mul]
      nlinarith [abs_nonneg a]
    rw [← max_assoc, max_eq_left h2le]
  rw [hmax_eq]
  have h1 : 1 - a - (1 - p) ^ N * -(c₁ * c₃) - c₃ = (1 - a) * (1 - c₃) := by dsimp [a]; ring
  have h2 : 1 - a + (1 - p) ^ N * -(c₁ * c₃) + c₃ = (1 - a) * (1 + c₃) := by dsimp [a]; ring
  have h3 : 1 + a - (1 - p) ^ N * -(c₁ * c₃) + c₃ = (1 + a) * (1 + c₃) := by dsimp [a]; ring
  have h4 : 1 + a + (1 - p) ^ N * -(c₁ * c₃) - c₃ = (1 + a) * (1 - c₃) := by dsimp [a]; ring
  rw [h1, h2, h3, h4]
  have hreord : qlog ((1 - a) * (1 - c₃)) + qlog ((1 - a) * (1 + c₃)) +
      qlog ((1 + a) * (1 + c₃)) + qlog ((1 + a) * (1 - c₃)) =
      qlog ((1 + a) * (1 - c₃)) + qlog ((1 - a) * (1 - c₃)) +
      qlog ((1 - a) * (1 + c₃)) + qlog ((1 + a) * (1 + c₃)) := by ring
  rw [hreord, qlog_product_four_sum (abs_le.mp ha_abs).1 (abs_le.mp ha_abs).2
    (abs_le.mp hc₃).1 (abs_le.mp hc₃).2]
  ring

/-- The even-`N` frozen-discord transition point `p₀(N, c₁, c₃) = 1 - (|c₃| / |c₁|)^{1/N}`
(Sec. III, p. 8). -/
def frozenTransitionP (N : ℕ) (c₁ c₃ : ℝ) : ℝ :=
  1 - (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹)

/-- **Frozen quantum discord for all even `N = 4(v + 1)`** (Sec. III, p. 8):
whenever `0 < |c₃| < |c₁| ≤ 1` and `c₂ = c₁ c₃`, with `p₀ = 1 - (|c₃| / |c₁|)^{1/N} ∈ (0, 1)`:
1. For every `p ∈ [0, p₀]`, `D(ε_p(ρ)) = (1/2) paperH c₃ > 0` is strictly constant (frozen).
2. For every `p ∈ [p₀, 1]`, `D(ε_p(ρ)) = (1/2) paperH ((1 - p)^N c₁)`, strictly decreasing from
   `(1/2) paperH c₃` to `0` at `p = 1`, and strictly positive for all `p < 1` (hence nonzero for
   all finite time `t ≥ 0` under `p(t) = 1 - exp(-γ t)`). -/
theorem even_mod4_eq0_frozen_discord (v : ℕ) {c₁ c₃ : ℝ}
    (hc₃_pos : 0 < |c₃|) (hstrict : |c₃| < |c₁|) (hc₁_le : |c₁| ≤ 1) :
    let N := 4 * v + 4
    let p₀ := frozenTransitionP N c₁ c₃
    let hpsd := (even_frozen_posSemidef v hc₁_le (le_trans hstrict.le hc₁_le)).1
    0 < p₀ ∧ p₀ < 1 ∧ 0 < (1 / 2) * paperH c₃ ∧
    (∀ (p : ℝ) (hp0 : 0 ≤ p) (hple : p ≤ p₀),
      multipartiteQuantumDiscord (4 * v + 3)
          (pauliCorrMState N (by omega) _
            (localPhaseFlipChannel_pauliCorrOp_posSemidef (p := p) N hp0 (by
              have : p₀ < 1 := by
                dsimp only [p₀, frozenTransitionP]
                have hpos : 0 < (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹) :=
                  Real.rpow_pos_of_pos (div_pos hc₃_pos (lt_trans hc₃_pos hstrict)) _
                linarith
              linarith) hpsd)) =
        (1 / 2) * paperH c₃) ∧
    (∀ (p : ℝ) (hpge : p₀ ≤ p) (hp1 : p ≤ 1),
      multipartiteQuantumDiscord (4 * v + 3)
          (pauliCorrMState N (by omega) _
            (localPhaseFlipChannel_pauliCorrOp_posSemidef (p := p) N (by
              have : 0 < p₀ := by
                dsimp only [p₀, frozenTransitionP]
                have hlt : (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹) < 1 :=
                  Real.rpow_lt_one (div_nonneg hc₃_pos.le (lt_trans hc₃_pos hstrict).le)
                    ((div_lt_one (lt_trans hc₃_pos hstrict)).mpr hstrict)
                    (inv_pos.mpr (by exact_mod_cast (by omega : 0 < N)))
                linarith
              linarith) (by linarith) hpsd)) =
        (1 / 2) * paperH ((1 - p) ^ N * c₁)) ∧
    StrictAntiOn (fun p => (1 / 2) * paperH ((1 - p) ^ N * c₁)) (Set.Icc p₀ 1) ∧
    (∀ p : ℝ, p₀ ≤ p → p < 1 → 0 < (1 / 2) * paperH ((1 - p) ^ N * c₁)) ∧
    (1 / 2) * paperH ((1 - (1 : ℝ)) ^ N * c₁) = 0 := by
  dsimp only
  set N := 4 * v + 4
  set p₀ := frozenTransitionP N c₁ c₃
  have hc₁_pos : 0 < |c₁| := lt_trans hc₃_pos hstrict
  have hc₃_le : |c₃| ≤ 1 := le_trans hstrict.le hc₁_le
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hr_pos : 0 < (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (div_pos hc₃_pos hc₁_pos) _
  have hr_lt1 : (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one (div_nonneg hc₃_pos.le hc₁_pos.le) ((div_lt_one hc₁_pos).mpr hstrict) hNpos
  have hp₀_pos : 0 < p₀ := by dsimp [p₀, frozenTransitionP]; linarith
  have hp₀_lt1 : p₀ < 1 := by dsimp [p₀, frozenTransitionP]; linarith
  have h1mp₀_pow : (1 - p₀) ^ N = |c₃| / |c₁| := by
    have h1 : 1 - p₀ = (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹) := by dsimp [p₀, frozenTransitionP]; ring
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hc₃_pos.le hc₁_pos.le),
      inv_mul_cancel₀ (by exact_mod_cast (by omega : N ≠ 0)), Real.rpow_one]
  refine ⟨hp₀_pos, hp₀_lt1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hne : c₃ ≠ 0 := abs_pos.mp hc₃_pos
    exact mul_pos (by norm_num) (paperH_pos (abs_le.mp hc₃_le).1 (abs_le.mp hc₃_le).2 hne)
  · intro p hp0 hple
    change p ≤ p₀ at hple
    have hp1 : p ≤ 1 := le_trans hple hp₀_lt1.le
    rw [even_mod4_eq0_factored_discord v hc₁_le hc₃_le hp0 hp1]
    have hge : |c₃| ≤ |(1 - p) ^ N * c₁| := by
      rw [abs_mul, abs_of_nonneg (a := (1 - p) ^ N) (pow_nonneg (by linarith) N)]
      have hpow : (1 - p₀) ^ N ≤ (1 - p) ^ N :=
        pow_le_pow_left₀ (by linarith [hp₀_lt1]) (by linarith) N
      rw [h1mp₀_pow] at hpow
      have := mul_le_mul_of_nonneg_right hpow hc₁_pos.le
      rwa [div_mul_cancel₀ _ hc₁_pos.ne'] at this
    rw [max_eq_left hge, paperH_abs]
    ring
  · intro p hpge hp1
    change p₀ ≤ p at hpge
    have hp0 : 0 ≤ p := le_trans hp₀_pos.le hpge
    rw [even_mod4_eq0_factored_discord v hc₁_le hc₃_le hp0 hp1]
    have hle : |(1 - p) ^ N * c₁| ≤ |c₃| := by
      rw [abs_mul, abs_of_nonneg (a := (1 - p) ^ N) (pow_nonneg (by linarith) N)]
      have hpow : (1 - p) ^ N ≤ (1 - p₀) ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith) N
      rw [h1mp₀_pow] at hpow
      have := mul_le_mul_of_nonneg_right hpow hc₁_pos.le
      rwa [div_mul_cancel₀ _ hc₁_pos.ne'] at this
    rw [max_eq_right hle, paperH_abs]
    ring
  · intro x hx y hy hxy
    change x ∈ Set.Icc p₀ 1 at hx
    change y ∈ Set.Icc p₀ 1 at hy
    dsimp only
    rw [← paperH_abs ((1 - x) ^ N * c₁), ← paperH_abs ((1 - y) ^ N * c₁),
      abs_mul, abs_mul, abs_of_nonneg (a := (1 - y) ^ N) (pow_nonneg (by linarith [hy.2]) N),
      abs_of_nonneg (a := (1 - x) ^ N) (pow_nonneg (by linarith [hx.2]) N)]
    have hpow : (1 - y) ^ N < (1 - x) ^ N :=
      pow_lt_pow_left₀ (by linarith) (by linarith [hy.2]) (by omega)
    have hlt : (1 - y) ^ N * |c₁| < (1 - x) ^ N * |c₁| :=
      mul_lt_mul_of_pos_right hpow hc₁_pos
    have hx_le1 : (1 - x) ^ N * |c₁| ≤ 1 := by
      have : (1 - x) ^ N ≤ 1 := pow_le_one₀ (by linarith [hx.2]) (by linarith [hx.1, hp₀_pos])
      nlinarith
    have hy_nn : 0 ≤ (1 - y) ^ N * |c₁| := mul_nonneg (pow_nonneg (by linarith [hy.2]) N) hc₁_pos.le
    have hH := strictMonoOn_paperH ⟨hy_nn, le_trans hlt.le hx_le1⟩
      ⟨le_trans hy_nn hlt.le, hx_le1⟩ hlt
    linarith
  · intro p hpge hp1
    change p₀ ≤ p at hpge
    have hq_pos : 0 < (1 - p) ^ N := pow_pos (by linarith) N
    have hq_le1 : (1 - p) ^ N ≤ 1 := pow_le_one₀ (by linarith) (by linarith [hp₀_pos])
    have habs : |(1 - p) ^ N * c₁| ≤ 1 := by
      rw [abs_mul, abs_of_nonneg hq_pos.le]; nlinarith [abs_nonneg c₁]
    have hne : (1 - p) ^ N * c₁ ≠ 0 := mul_ne_zero hq_pos.ne' (abs_pos.mp hc₁_pos)
    exact mul_pos (by norm_num) (paperH_pos (abs_le.mp habs).1 (abs_le.mp habs).2 hne)
  · simp [paperH_zero]

/-- **Frozen quantum discord for all even `N = 4v + 2`** (Sec. III, p. 8):
whenever `0 < |c₃| < |c₁| ≤ 1` and `c₂ = -c₁ c₃`, with `p₀ = 1 - (|c₃| / |c₁|)^{1/N} ∈ (0, 1)`,
`D(ε_p(ρ))` is constant at `(1/2) paperH c₃ > 0` on `[0, p₀]` and equals `(1/2) paperH ((1 - p)^N c₁)`
on `[p₀, 1]`. -/
theorem even_mod4_eq2_frozen_discord (v : ℕ) {c₁ c₃ : ℝ}
    (hc₃_pos : 0 < |c₃|) (hstrict : |c₃| < |c₁|) (hc₁_le : |c₁| ≤ 1) :
    let N := 4 * v + 2
    let p₀ := frozenTransitionP N c₁ c₃
    let hpsd := (even_frozen_posSemidef v hc₁_le (le_trans hstrict.le hc₁_le)).2
    0 < p₀ ∧ p₀ < 1 ∧ 0 < (1 / 2) * paperH c₃ ∧
    (∀ (p : ℝ) (hp0 : 0 ≤ p) (hple : p ≤ p₀),
      multipartiteQuantumDiscord (4 * v + 1)
          (pauliCorrMState N (by omega) _
            (localPhaseFlipChannel_pauliCorrOp_posSemidef (p := p) N hp0 (by
              have : p₀ < 1 := by
                dsimp only [p₀, frozenTransitionP]
                have hpos : 0 < (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹) :=
                  Real.rpow_pos_of_pos (div_pos hc₃_pos (lt_trans hc₃_pos hstrict)) _
                linarith
              linarith) hpsd)) =
        (1 / 2) * paperH c₃) ∧
    (∀ (p : ℝ) (hpge : p₀ ≤ p) (hp1 : p ≤ 1),
      multipartiteQuantumDiscord (4 * v + 1)
          (pauliCorrMState N (by omega) _
            (localPhaseFlipChannel_pauliCorrOp_posSemidef (p := p) N (by
              have : 0 < p₀ := by
                dsimp only [p₀, frozenTransitionP]
                have hlt : (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹) < 1 :=
                  Real.rpow_lt_one (div_nonneg hc₃_pos.le (lt_trans hc₃_pos hstrict).le)
                    ((div_lt_one (lt_trans hc₃_pos hstrict)).mpr hstrict)
                    (inv_pos.mpr (by exact_mod_cast (by omega : 0 < N)))
                linarith
              linarith) (by linarith) hpsd)) =
        (1 / 2) * paperH ((1 - p) ^ N * c₁)) := by
  dsimp only
  set N := 4 * v + 2
  set p₀ := frozenTransitionP N c₁ c₃
  have hc₁_pos : 0 < |c₁| := lt_trans hc₃_pos hstrict
  have hc₃_le : |c₃| ≤ 1 := le_trans hstrict.le hc₁_le
  have hNpos : (0 : ℝ) < (N : ℝ)⁻¹ := inv_pos.mpr (by exact_mod_cast (by omega : 0 < N))
  have hr_pos : 0 < (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹) :=
    Real.rpow_pos_of_pos (div_pos hc₃_pos hc₁_pos) _
  have hr_lt1 : (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹) < 1 :=
    Real.rpow_lt_one (div_nonneg hc₃_pos.le hc₁_pos.le) ((div_lt_one hc₁_pos).mpr hstrict) hNpos
  have hp₀_pos : 0 < p₀ := by dsimp [p₀, frozenTransitionP]; linarith
  have hp₀_lt1 : p₀ < 1 := by dsimp [p₀, frozenTransitionP]; linarith
  have h1mp₀_pow : (1 - p₀) ^ N = |c₃| / |c₁| := by
    have h1 : 1 - p₀ = (|c₃| / |c₁|) ^ ((N : ℝ)⁻¹) := by dsimp [p₀, frozenTransitionP]; ring
    rw [h1, ← Real.rpow_natCast, ← Real.rpow_mul (div_nonneg hc₃_pos.le hc₁_pos.le),
      inv_mul_cancel₀ (by exact_mod_cast (by omega : N ≠ 0)), Real.rpow_one]
  refine ⟨hp₀_pos, hp₀_lt1, ?_, ?_, ?_⟩
  · have hne : c₃ ≠ 0 := abs_pos.mp hc₃_pos
    exact mul_pos (by norm_num) (paperH_pos (abs_le.mp hc₃_le).1 (abs_le.mp hc₃_le).2 hne)
  · intro p hp0 hple
    change p ≤ p₀ at hple
    have hp1 : p ≤ 1 := le_trans hple hp₀_lt1.le
    rw [even_mod4_eq2_factored_discord v hc₁_le hc₃_le hp0 hp1]
    have hge : |c₃| ≤ |(1 - p) ^ N * c₁| := by
      rw [abs_mul, abs_of_nonneg (a := (1 - p) ^ N) (pow_nonneg (by linarith) N)]
      have hpow : (1 - p₀) ^ N ≤ (1 - p) ^ N :=
        pow_le_pow_left₀ (by linarith [hp₀_lt1]) (by linarith) N
      rw [h1mp₀_pow] at hpow
      have := mul_le_mul_of_nonneg_right hpow hc₁_pos.le
      rwa [div_mul_cancel₀ _ hc₁_pos.ne'] at this
    rw [max_eq_left hge, paperH_abs]
    ring
  · intro p hpge hp1
    change p₀ ≤ p at hpge
    have hp0 : 0 ≤ p := le_trans hp₀_pos.le hpge
    rw [even_mod4_eq2_factored_discord v hc₁_le hc₃_le hp0 hp1]
    have hle : |(1 - p) ^ N * c₁| ≤ |c₃| := by
      rw [abs_mul, abs_of_nonneg (a := (1 - p) ^ N) (pow_nonneg (by linarith) N)]
      have hpow : (1 - p) ^ N ≤ (1 - p₀) ^ N :=
        pow_le_pow_left₀ (by linarith) (by linarith) N
      rw [h1mp₀_pow] at hpow
      have := mul_le_mul_of_nonneg_right hpow hc₁_pos.le
      rwa [div_mul_cancel₀ _ hc₁_pos.ne'] at this
    rw [max_eq_right hle, paperH_abs]
    ring

/-- Certified four-qubit Fig. 2 benchmark (`c₁ = 4/5, c₂ = 2/5, c₃ = 1/2`, Sec. III p. 8):
the exact sudden-transition parameter `p₀ = 1 - (5/8)^(1/4)` satisfies `0.11085 < p₀ < 0.11087`
(certifying the printed `p = 0.11086`), with constant positive frozen discord `(1/2) paperH (1/2)`
on `[0, p₀]` and no finite-time disappearance under `p(t) = 1 - exp(-γ t)`. -/
theorem four_qubit_fig2_frozen_transition :
    frozenTransitionP 4 (4 / 5) (1 / 2) = 1 - (5 / 8 : ℝ) ^ ((4 : ℝ)⁻¹) ∧
      (11085 / 100000 : ℝ) < frozenTransitionP 4 (4 / 5) (1 / 2) ∧
      frozenTransitionP 4 (4 / 5) (1 / 2) < (11087 / 100000 : ℝ) ∧
      (∀ γ t : ℝ, 0 < γ → 0 ≤ t →
        0 < (1 / 2) * paperH ((1 - (1 - Real.exp (-(γ * t)))) ^ 4 * (4 / 5))) := by
  have hval : frozenTransitionP 4 (4 / 5) (1 / 2) = 1 - (5 / 8 : ℝ) ^ ((4 : ℝ)⁻¹) := by
    unfold frozenTransitionP; norm_num
  have h4pos : (0 : ℝ) < 4 := by norm_num
  have h58 : (0 : ℝ) ≤ 5 / 8 := by norm_num
  have hpow4 : ((5 / 8 : ℝ) ^ ((4 : ℝ)⁻¹)) ^ (4 : ℕ) = 5 / 8 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul h58]; norm_num
  have hrt_nn : 0 ≤ (5 / 8 : ℝ) ^ ((4 : ℝ)⁻¹) := Real.rpow_nonneg h58 _
  have hlo : (88913 / 100000 : ℝ) < (5 / 8 : ℝ) ^ ((4 : ℝ)⁻¹) := by
    by_contra h
    push Not at h
    have h4 := pow_le_pow_left₀ hrt_nn h 4
    rw [hpow4] at h4
    norm_num at h4
  have hhi : (5 / 8 : ℝ) ^ ((4 : ℝ)⁻¹) < (88915 / 100000 : ℝ) := by
    by_contra h
    push Not at h
    have h4 := pow_le_pow_left₀ (by norm_num) h 4
    rw [hpow4] at h4
    norm_num at h4
  refine ⟨hval, by rw [hval]; linarith, by rw [hval]; linarith, ?_⟩
  intro γ t hγ ht
  have he : 1 - (1 - Real.exp (-(γ * t))) = Real.exp (-(γ * t)) := by ring
  rw [he]
  have hexp_pos : 0 < Real.exp (-(γ * t)) := Real.exp_pos _
  have hexp_le1 : Real.exp (-(γ * t)) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpow_pos : 0 < Real.exp (-(γ * t)) ^ 4 := pow_pos hexp_pos 4
  have hpow_le1 : Real.exp (-(γ * t)) ^ 4 ≤ 1 := pow_le_one₀ hexp_pos.le hexp_le1
  have hu0 : -1 ≤ Real.exp (-(γ * t)) ^ 4 * (4 / 5 : ℝ) := by linarith
  have hu1 : Real.exp (-(γ * t)) ^ 4 * (4 / 5 : ℝ) ≤ 1 := by linarith
  have hne : Real.exp (-(γ * t)) ^ 4 * (4 / 5 : ℝ) ≠ 0 := by positivity
  exact mul_pos (by norm_num) (paperH_pos hu0 hu1 hne)

end
end QatlibQuantumInformation.Papers.MultiQubitQD21
