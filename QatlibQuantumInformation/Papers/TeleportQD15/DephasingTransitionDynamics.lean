module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import QatlibQuantumInformation.Papers.TeleportQD15.BellDiagonalTeleportation

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Physical realization: GAD plus low-frequency Gaussian pure dephasing (Sec. IV)

Formalization of Section IV of Katarzyna Roszak and Łukasz Cywiński,
*The relation between the quantum discord and quantum teleportation: the physical
interpretation of the transition point between different quantum discord decay regimes*,
Europhys. Lett. **112**, 10002 (2015), `arXiv:1505.05741v2`.

Main results:
1. **Infinite-temperature Generalized Amplitude Damping (`q = 1/2`) Kraus channel** with
   independent rates `Γ_A, Γ_B` (`Γ = Γ_A + Γ_B`): proved via `DiscordRobust09.gadK (1/2)` to
   map `|Φ⁺⟩⟨Φ⁺|` exactly to the Bell-diagonal state with `Δ(t) = (1/2) e^{-Γ t}`,
   `σ_Φ(t) = (1/2) e^{-Γ t / 2}`, `σ_Ψ(t) = 0`, which remains strictly in the classical
   decoherence regime for all `t > 0`.
2. **Combined GAD + Gaussian pure dephasing** (`σ_Φ(t) = (1/2) e^{-Γ t / 2 - (γ t)²}`):
   - Valid Bell-diagonal `MState` for all `Γ, γ, t ≥ 0`;
   - Exact finite-time transition from classical (`0 < t < t_c`) to quantum (`t > t_c`)
     decoherence at `t_c = Γ / (2 γ²)`, matching the worst-case teleportation switch between
     poles and equator;
   - Exact worst-case fidelity `F_min²(t_c) = (1/2)[1 + exp(-(1/2)(Γ/γ)²)]` and exact
     entanglement-enhanced threshold `F_min²(t_c) > 2/3 ↔ Γ/γ < √(2 ln 3)`.
3. **Exact first-derivative discontinuity of `D(t)` at `t_c` (`s004`) and Confirmed Erratum
   `e004` (p. 4 right col middle)**:
   - Proves two-sided differentiability of `I(t)` and exact left/right derivatives of `C(t)`
     and `D(t)` at `t_c`, yielding the exact discontinuity modulus
     `|D'_+(t_c) - D'_-(t_c)| = (1/2) Γ Δ_c log₂((1 + 2 Δ_c)/(1 - 2 Δ_c))` with
     `Δ_c = (1/2) exp(-(1/2)(Γ/γ)²)`.
   - Refutes p. 4's printed formula `(1/2) Γ Δ_c ln((1 + 2 Δ_c)/(1 - 2 Δ_c))` with
     `Δ_c = (1/2) exp(-Γ/γ)` on both counts: wrong exponent in `Δ_c` (missing square and
     factor `1/2`, contradicting `F_min²(t_c)` one sentence earlier) and `ln` instead of `log₂`
     (inconsistent with Eqs. (1), (5), (6) in bits).
-/

namespace QatlibQuantumInformation.Papers.TeleportQD15

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker

open QatlibQuantumInformation.Papers.DiscordUpper12
open QatlibQuantumInformation.Papers.DiscordRobust09

/-! ## Section 1: Independent infinite-temperature GAD Kraus channel (`q = 1/2`) -/

/-- Independent two-qubit Kraus channel with possibly distinct single-qubit channels `K_A, K_B`. -/
def asymIndepChannel {ι : Type} [Fintype ι]
    (K_A K_B : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (ρ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  ∑ μ : ι, ∑ ν : ι, (K_A μ ⊗ₖ K_B ν) * ρ * (K_A μ ⊗ₖ K_B ν)ᴴ

/-- Kraus completeness of `asymIndepChannel` from single-qubit Kraus completeness. -/
theorem asymIndepChannel_kraus_complete {ι : Type} [Fintype ι]
    (K_A K_B : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (hA : ∑ μ : ι, (K_A μ)ᴴ * K_A μ = 1)
    (hB : ∑ ν : ι, (K_B ν)ᴴ * K_B ν = 1) :
    ∑ μ : ι, ∑ ν : ι, (K_A μ ⊗ₖ K_B ν)ᴴ * (K_A μ ⊗ₖ K_B ν) = 1 := by
  have hterm : ∀ μ ν : ι,
      (K_A μ ⊗ₖ K_B ν)ᴴ * (K_A μ ⊗ₖ K_B ν) =
        ((K_A μ)ᴴ * K_A μ) ⊗ₖ ((K_B ν)ᴴ * K_B ν) := by
    intro μ ν
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul]
  simp_rw [hterm]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply, Matrix.one_apply, Prod.mk.injEq]
  calc
    ∑ μ : ι, ∑ ν : ι, ((K_A μ)ᴴ * K_A μ) a₁ a₂ * ((K_B ν)ᴴ * K_B ν) b₁ b₂
        = (∑ μ : ι, ((K_A μ)ᴴ * K_A μ) a₁ a₂) * (∑ ν : ι, ((K_B ν)ᴴ * K_B ν) b₁ b₂) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun μ _ => ?_
          rw [← Finset.mul_sum]
    _ = (∑ μ : ι, (K_A μ)ᴴ * K_A μ) a₁ a₂ * (∑ ν : ι, (K_B ν)ᴴ * K_B ν) b₁ b₂ := by
          simp only [Matrix.sum_apply]
    _ = (1 : Matrix (Fin 2) (Fin 2) ℂ) a₁ a₂ * (1 : Matrix (Fin 2) (Fin 2) ℂ) b₁ b₂ := by
          rw [hA, hB]
    _ = if a₁ = a₂ ∧ b₁ = b₂ then 1 else 0 := by
          simp only [Matrix.one_apply]
          split_ifs <;> simp_all

/-- Single-qubit Kraus channel `M ↦ ∑_μ K_μ M K_μ†`. -/
def singleQubitChannel {ι : Type} [Fintype ι]
    (K : ι → Matrix (Fin 2) (Fin 2) ℂ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ μ : ι, K μ * M * (K μ)ᴴ

/-- Factorization of an independent two-qubit Kraus channel on tensor products:
`(E_A ⊗ E_B)(M ⊗ N) = E_A(M) ⊗ E_B(N)`. -/
theorem asymIndepChannel_kronecker {ι : Type} [Fintype ι]
    (K_A K_B : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (M N : Matrix (Fin 2) (Fin 2) ℂ) :
    asymIndepChannel K_A K_B (M ⊗ₖ N) =
      singleQubitChannel K_A M ⊗ₖ singleQubitChannel K_B N := by
  unfold asymIndepChannel singleQubitChannel
  have hterm : ∀ μ ν : ι,
      (K_A μ ⊗ₖ K_B ν) * (M ⊗ₖ N) * (K_A μ ⊗ₖ K_B ν)ᴴ =
        (K_A μ * M * (K_A μ)ᴴ) ⊗ₖ (K_B ν * N * (K_B ν)ᴴ) := by
    intro μ ν
    rw [Matrix.conjTranspose_kronecker, Matrix.mul_kronecker_mul, Matrix.mul_kronecker_mul]
  simp_rw [hterm]
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp only [Matrix.sum_apply, Matrix.kroneckerMap_apply]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun μ _ => ?_
  rw [← Finset.mul_sum]

/-- Linearity of `asymIndepChannel` with respect to sums and scalar multiples. -/
private lemma asymIndepChannel_add {ι : Type} [Fintype ι]
    (K_A K_B : ι → Matrix (Fin 2) (Fin 2) ℂ)
    (X Y : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    asymIndepChannel K_A K_B (X + Y) =
      asymIndepChannel K_A K_B X + asymIndepChannel K_A K_B Y := by
  unfold asymIndepChannel
  simp only [Matrix.mul_add, Matrix.add_mul, Finset.sum_add_distrib]

private lemma asymIndepChannel_smul {ι : Type} [Fintype ι]
    (K_A K_B : ι → Matrix (Fin 2) (Fin 2) ℂ) (c : ℂ)
    (X : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) :
    asymIndepChannel K_A K_B (c • X) = c • asymIndepChannel K_A K_B X := by
  unfold asymIndepChannel
  simp only [Matrix.mul_smul, Matrix.smul_mul, Finset.smul_sum]

/-- Single-qubit action of infinite-temperature GAD (`q = 1/2`) on the four matrix units. -/
private lemma singleQubitChannel_gad_infTemp {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) :
    singleQubitChannel (gadK (1 / 2) p) ![![1, 0], ![0, 0]] =
      ![![((1 - p / 2 : ℝ) : ℂ), 0], ![0, ((p / 2 : ℝ) : ℂ)]] ∧
    singleQubitChannel (gadK (1 / 2) p) ![![0, 0], ![0, 1]] =
      ![![((p / 2 : ℝ) : ℂ), 0], ![0, ((1 - p / 2 : ℝ) : ℂ)]] ∧
    singleQubitChannel (gadK (1 / 2) p) ![![0, 1], ![0, 0]] =
      ![![0, ((Real.sqrt (1 - p) : ℝ) : ℂ)], ![0, 0]] ∧
    singleQubitChannel (gadK (1 / 2) p) ![![0, 0], ![1, 0]] =
      ![![0, 0], ![((Real.sqrt (1 - p) : ℝ) : ℂ), 0]] := by
  have hsq_half_inv : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
    rw [inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hsq_half : (Real.sqrt (1 / 2 : ℝ) : ℂ) ^ 2 = 1 / 2 := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 / 2)]; norm_num
  have hsq_p2 : (Real.sqrt (p * (1 / 2 : ℝ)) : ℂ) ^ 2 = (p : ℂ) * (1 / 2) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]; push_cast; ring
  have hsq_p : (Real.sqrt p : ℂ) ^ 2 = (p : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt hp0]
  have hsq_1p : (Real.sqrt (1 - p) : ℂ) ^ 2 = ((1 - p : ℝ) : ℂ) := by
    rw [← Complex.ofReal_pow, Real.sq_sqrt (by linarith)]
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [singleQubitChannel, gadK, Fin.sum_univ_four, Fin.sum_univ_two, Matrix.mul_apply]
      try (
        ring_nf
        (try rw [hsq_half_inv])
        (try rw [hsq_half])
        (try rw [hsq_p2])
        (try rw [hsq_p])
        (try rw [hsq_1p])
        (try push_cast)
        try ring)

/-- **Sec. IV Infinite-temperature GAD evolution of `|Φ⁺⟩`**:
Applying `DiscordRobust09.gadK (1/2)` independently to qubits `A` and `B` with damping
probabilities `p_A = 1 - e^{-Γ_A t}` and `p_B = 1 - e^{-Γ_B t}` (`Γ = Γ_A + Γ_B`) maps
`|Φ⁺⟩⟨Φ⁺|` to the exact Bell-diagonal state Eq. (4) with
`Δ(t) = (1/2) e^{-Γ t}`, `σ_Φ(t) = (1/2) e^{-Γ t / 2}`, `σ_Ψ(t) = 0`. -/
theorem gad_infTemp_bellPhiPlus_evolution {Γ_A Γ_B t : ℝ}
    (hA : 0 ≤ Γ_A) (hB : 0 ≤ Γ_B) (ht : 0 ≤ t) :
    let p_A := 1 - Real.exp (-Γ_A * t)
    let p_B := 1 - Real.exp (-Γ_B * t)
    let Γ := Γ_A + Γ_B
    asymIndepChannel (gadK (1 / 2) p_A) (gadK (1 / 2) p_B) bellPhiPlusState.m =
      xStateMat ((1 + Real.exp (-Γ * t)) / 4) ((1 - Real.exp (-Γ * t)) / 4)
        ((1 - Real.exp (-Γ * t)) / 4) ((1 + Real.exp (-Γ * t)) / 4)
        ((1 / 2) * Real.exp (-Γ * t / 2)) 0 := by
  intro p_A p_B Γ
  have heA_le : Real.exp (-Γ_A * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have heB_le : Real.exp (-Γ_B * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have hpA0 : 0 ≤ p_A := by dsimp [p_A]; linarith
  have hpB0 : 0 ≤ p_B := by dsimp [p_B]; linarith
  have hpA1 : p_A ≤ 1 := by dsimp [p_A]; linarith [Real.exp_pos (-Γ_A * t)]
  have hpB1 : p_B ≤ 1 := by dsimp [p_B]; linarith [Real.exp_pos (-Γ_B * t)]
  have h1pA : 1 - p_A = Real.exp (-Γ_A * t) := by dsimp [p_A]; ring
  have h1pB : 1 - p_B = Real.exp (-Γ_B * t) := by dsimp [p_B]; ring
  have hmul_exp : (1 - p_A) * (1 - p_B) = Real.exp (-Γ * t) := by
    rw [h1pA, h1pB, ← Real.exp_add]
    congr 1; dsimp [Γ]; ring
  have hsqrt_exp : Real.sqrt (1 - p_A) * Real.sqrt (1 - p_B) = Real.exp (-Γ * t / 2) := by
    rw [← Real.sqrt_mul (by linarith), hmul_exp]
    have hsplit : -Γ * t = (-Γ * t / 2) + (-Γ * t / 2) := by ring
    conv_lhs => rw [hsplit, Real.exp_add]
    exact Real.sqrt_mul_self (Real.exp_nonneg _)
  -- Decompose `|Φ⁺⟩⟨Φ⁺| = (1/2) • (E00 ⊗ E00 + E01 ⊗ E01 + E10 ⊗ E10 + E11 ⊗ E11)`
  have hdecomp : bellPhiPlusState.m =
      (1 / 2 : ℂ) •
        ((![![(1 : ℂ), 0], ![0, 0]] ⊗ₖ ![![(1 : ℂ), 0], ![0, 0]] +
          ![![(0 : ℂ), 1], ![0, 0]] ⊗ₖ ![![(0 : ℂ), 1], ![0, 0]]) +
         (![![(0 : ℂ), 0], ![1, 0]] ⊗ₖ ![![(0 : ℂ), 0], ![1, 0]] +
          ![![(0 : ℂ), 0], ![0, 1]] ⊗ₖ ![![(0 : ℂ), 0], ![0, 1]])) := by
    rw [bellPhiPlusState, bellDiagEq4_m]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [xStateMat]
  rw [hdecomp, asymIndepChannel_smul, asymIndepChannel_add, asymIndepChannel_add,
    asymIndepChannel_add, asymIndepChannel_kronecker, asymIndepChannel_kronecker,
    asymIndepChannel_kronecker, asymIndepChannel_kronecker]
  rcases singleQubitChannel_gad_infTemp hpA0 hpA1 with ⟨hA00, hA11, hA01, hA10⟩
  rcases singleQubitChannel_gad_infTemp hpB0 hpB1 with ⟨hB00, hB11, hB01, hB10⟩
  rw [hA00, hA11, hA01, hA10, hB00, hB11, hB01, hB10]
  have hmul_c : ((1 - p_A : ℝ) : ℂ) * ((1 - p_B : ℝ) : ℂ) =
      Complex.exp (-((Γ : ℂ) * (t : ℂ))) := by
    simpa [Complex.ofReal_exp] using congrArg Complex.ofReal hmul_exp
  have hsqrt_c : (Real.sqrt (1 - p_A) : ℂ) * (Real.sqrt (1 - p_B) : ℂ) =
      Complex.exp (-((Γ : ℂ) * (t : ℂ)) / 2) := by
    simpa [Complex.ofReal_exp] using congrArg Complex.ofReal hsqrt_exp
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
  · simp [xStateMat]
    try exact hsqrt_c
    try (rw [← hmul_c]; push_cast; ring)

/-! ## Section 2: Combined GAD + low-frequency Gaussian pure dephasing model -/

/-- Population difference `Δ(t) = (1/2) e^{-Γ t}` under infinite-temperature GAD. -/
def gadDelta (Γ t : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-Γ * t)

/-- Diagonal entry `ρ_Φ(t) = (1 + e^{-Γ t}) / 4`. -/
def gadRhoPhi (Γ t : ℝ) : ℝ :=
  (1 + Real.exp (-Γ * t)) / 4

/-- Diagonal entry `ρ_Ψ(t) = (1 - e^{-Γ t}) / 4`. -/
def gadRhoPsi (Γ t : ℝ) : ℝ :=
  (1 - Real.exp (-Γ * t)) / 4

/-- Off-diagonal coherence `σ_Φ(t) = (1/2) e^{-Γ t / 2 - (γ t)²}` under GAD plus
low-frequency Gaussian pure dephasing. -/
def gadGaussSigma (Γ γ t : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-Γ * t / 2 - (γ * t) ^ 2)

/-- Validity of the evolved Bell-diagonal state `(ρ_Φ(t), ρ_Ψ(t), σ_Φ(t), 0)` for all
`Γ ≥ 0, γ ≥ 0, t ≥ 0`. -/
lemma gadGauss_valid_params {Γ γ t : ℝ} (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    2 * (gadRhoPhi Γ t + gadRhoPsi Γ t) = 1 ∧
    0 ≤ gadRhoPhi Γ t + gadGaussSigma Γ γ t ∧
    0 ≤ gadRhoPhi Γ t - gadGaussSigma Γ γ t ∧
    0 ≤ gadRhoPsi Γ t := by
  unfold gadRhoPhi gadRhoPsi gadGaussSigma
  have he1 : Real.exp (-Γ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
  have he_gauss : Real.exp (-((γ * t) ^ 2)) ≤ 1 :=
    Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg _))
  have hsplit : Real.exp (-Γ * t / 2 - (γ * t) ^ 2) =
      Real.exp (-Γ * t / 2) * Real.exp (-((γ * t) ^ 2)) := by
    rw [← Real.exp_add, sub_eq_add_neg]
  have hsq : Real.exp (-Γ * t) = Real.exp (-Γ * t / 2) ^ 2 := by
    rw [sq, ← Real.exp_add]; congr 1; ring
  have hle_half : Real.exp (-Γ * t / 2 - (γ * t) ^ 2) ≤ Real.exp (-Γ * t / 2) := by
    rw [hsplit]
    exact mul_le_of_le_one_right (by positivity) he_gauss
  have hamgm : 2 * Real.exp (-Γ * t / 2) ≤ 1 + Real.exp (-Γ * t) := by
    rw [hsq]
    nlinarith [sq_nonneg (1 - Real.exp (-Γ * t / 2))]
  refine ⟨by ring, by positivity, by linarith, by linarith⟩

/-- The evolved `MState (Fin 2 × Fin 2)` under GAD + Gaussian pure dephasing. -/
def gadGaussState (Γ γ t : ℝ) (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) : MState (Fin 2 × Fin 2) :=
  let hv := gadGauss_valid_params (γ := γ) hΓ ht
  bellDiagEq4 (gadRhoPhi Γ t) (gadRhoPsi Γ t) (gadGaussSigma Γ γ t) 0
    hv.1 hv.2.1 hv.2.2.1 (by linarith [hv.2.2.2]) (by linarith [hv.2.2.2])

/-- **Pure GAD stays in the classical regime (p. 4 bottom-left)**:
When `γ = 0` and `Γ > 0`, `Δ(t) < σ_Φ(t)` for every `t > 0`. -/
theorem pure_gad_stays_classical {Γ t : ℝ} (hΓ : 0 < Γ) (ht : 0 < t) :
    gadDelta Γ t < gadGaussSigma Γ 0 t := by
  unfold gadDelta gadGaussSigma
  have hexp : Real.exp (-Γ * t) < Real.exp (-Γ * t / 2 - (0 * t) ^ 2) := by
    apply Real.exp_lt_exp.mpr
    nlinarith
  linarith

/-- **Sec. IV Transition Time `t_c = Γ / (2 γ²)` (p. 4 right col)**:
For `Γ > 0, γ > 0`, setting `t_c = Γ / (2 γ²) > 0`:
- `0 < t < t_c`: classical decoherence regime `Δ(t) < σ_Φ(t)` (poles hardest to teleport);
- `t = t_c`: exact transition `Δ(t_c) = σ_Φ(t_c) = (1/2) exp(-(1/2)(Γ/γ)²)`;
- `t > t_c`: quantum decoherence regime `σ_Φ(t) < Δ(t)` (equator hardest to teleport). -/
theorem gadGauss_transition_regimes {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) :
    let t_c := Γ / (2 * γ ^ 2)
    0 < t_c ∧
    (∀ t : ℝ, 0 < t → t < t_c → gadDelta Γ t < gadGaussSigma Γ γ t) ∧
    (gadDelta Γ t_c = (1 / 2) * Real.exp (-(1 / 2) * (Γ / γ) ^ 2) ∧
      gadGaussSigma Γ γ t_c = (1 / 2) * Real.exp (-(1 / 2) * (Γ / γ) ^ 2)) ∧
    (∀ t : ℝ, t_c < t → gadGaussSigma Γ γ t < gadDelta Γ t) := by
  intro t_c
  have htc_pos : 0 < t_c := by dsimp [t_c]; positivity
  have hγ_ne : γ ≠ 0 := ne_of_gt hγ
  have h2γ_pos : 0 < 2 * γ ^ 2 := by positivity
  refine ⟨htc_pos, ?_, ?_, ?_⟩
  · intro t ht0 httc
    unfold gadDelta gadGaussSigma
    have hlt : t * (2 * γ ^ 2) < Γ := (lt_div_iff₀ h2γ_pos).mp httc
    have hexp : Real.exp (-Γ * t) < Real.exp (-Γ * t / 2 - (γ * t) ^ 2) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    linarith
  · unfold gadDelta gadGaussSigma
    have h1 : -Γ * t_c = -(1 / 2) * (Γ / γ) ^ 2 := by
      dsimp [t_c]; field_simp [hγ_ne]
    have h2 : -Γ * t_c / 2 - (γ * t_c) ^ 2 = -(1 / 2) * (Γ / γ) ^ 2 := by
      dsimp [t_c]; field_simp [hγ_ne]; ring
    exact ⟨by rw [h1], by rw [h2]⟩
  · intro t httc
    unfold gadDelta gadGaussSigma
    have hgt : Γ < t * (2 * γ ^ 2) := (div_lt_iff₀ h2γ_pos).mp httc
    have ht0 : 0 < t := lt_trans htc_pos httc
    have hexp : Real.exp (-Γ * t / 2 - (γ * t) ^ 2) < Real.exp (-Γ * t) := by
      apply Real.exp_lt_exp.mpr
      nlinarith
    linarith

/-- **Sec. IV Fidelity at Transition and Entanglement-Enhanced Threshold (p. 4 right col)**:
At `t_c = Γ / (2 γ²)`, the teleportation fidelity is state-independent and equals
`F_min²(t_c) = (1/2)[1 + exp(-(1/2)(Γ/γ)²)]`, which exceeds the classical limit `2/3`
if and only if `Γ / γ < √(2 ln 3)`. -/
theorem gadGauss_fidelity_at_tc_and_threshold {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) :
    let t_c := Γ / (2 * γ ^ 2)
    let ρ_tc := gadGaussState Γ γ t_c (le_of_lt hΓ) (by dsimp [t_c]; positivity)
    (∀ α β : ℂ, Complex.normSq α + Complex.normSq β = 1 →
      teleportFidelity ρ_tc.m α β = (1 / 2) * (1 + Real.exp (-(1 / 2) * (Γ / γ) ^ 2))) ∧
    ((1 / 2) * (1 + Real.exp (-(1 / 2) * (Γ / γ) ^ 2)) > 2 / 3 ↔
      Γ / γ < Real.sqrt (2 * Real.log 3)) := by
  intro t_c ρ_tc
  rcases gadGauss_transition_regimes hΓ hγ with ⟨_, _, ⟨hDtc, hStc⟩, _⟩
  have hDiff : gadRhoPhi Γ t_c - gadRhoPsi Γ t_c = gadDelta Γ t_c := by
    unfold gadRhoPhi gadRhoPsi gadDelta; ring
  have htr : 2 * (gadRhoPhi Γ t_c + gadRhoPsi Γ t_c) = 1 := by
    unfold gadRhoPhi gadRhoPsi; ring
  refine ⟨?_, ?_⟩
  · intro α β hnorm
    have hm : ρ_tc.m = xStateMat (gadRhoPhi Γ t_c) (gadRhoPsi Γ t_c)
        (gadRhoPsi Γ t_c) (gadRhoPhi Γ t_c) (gadGaussSigma Γ γ t_c) 0 := by
      dsimp only [ρ_tc, gadGaussState]
      exact bellDiagEq4_m _ _ _ _ _ _ _ _ _
    rw [hm, teleportFidelity_bellDiagEq4_eq9 _ _ _ htr hnorm, hDiff, hDtc, hStc, sub_self]
    unfold gadRhoPhi
    have h1 : -Γ * t_c = -(1 / 2) * (Γ / γ) ^ 2 := by
      have hγ_ne : γ ≠ 0 := ne_of_gt hγ
      dsimp [t_c]; field_simp [hγ_ne]
    rw [h1]
    ring
  · have hratio_pos : 0 < Γ / γ := div_pos hΓ hγ
    have hlog3_pos : 0 < Real.log 3 := Real.log_pos (by norm_num)
    constructor
    · intro hgt
      have hexp : (1 / 3 : ℝ) < Real.exp (-(1 / 2) * (Γ / γ) ^ 2) := by linarith
      have hlog : Real.log (1 / 3 : ℝ) < -(1 / 2) * (Γ / γ) ^ 2 := by
        have := Real.log_lt_log (by norm_num) hexp
        rwa [Real.log_exp] at this
      rw [one_div, Real.log_inv] at hlog
      have hsq : (Γ / γ) ^ 2 < 2 * Real.log 3 := by linarith
      rw [← Real.sqrt_sq (le_of_lt hratio_pos)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq
    · intro hlt
      have hsq : (Γ / γ) ^ 2 < 2 * Real.log 3 := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * Real.log 3 by linarith)
        nlinarith [Real.sqrt_nonneg (2 * Real.log 3)]
      have hlog : -Real.log 3 < -(1 / 2) * (Γ / γ) ^ 2 := by linarith
      have hexp : Real.exp (-Real.log 3) < Real.exp (-(1 / 2) * (Γ / γ) ^ 2) :=
        Real.exp_lt_exp.mpr hlog
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 3)] at hexp
      linarith

/-! ## Section 3: Exact First-Derivative Discontinuity (`s004`) and Confirmed Erratum `e004` -/

/-- Closed-form mutual information (in bits) of `gadGaussState Γ γ t`. -/
def gadGaussI (Γ γ t : ℝ) : ℝ :=
  2 + xLog2 (gadRhoPhi Γ t + gadGaussSigma Γ γ t) +
    xLog2 (gadRhoPhi Γ t - gadGaussSigma Γ γ t) +
    2 * xLog2 (gadRhoPsi Γ t)

/-- Closed-form classical correlations (in bits) of `gadGaussState Γ γ t`. -/
def gadGaussC (Γ γ t : ℝ) : ℝ :=
  let χ := max (gadDelta Γ t) (gadGaussSigma Γ γ t)
  (1 / 2) * (xLog2 (1 + 2 * χ) + xLog2 (1 - 2 * χ))

/-- Closed-form quantum discord (in bits) `D(t) = I(t) - C(t)` of `gadGaussState Γ γ t`. -/
def gadGaussD (Γ γ t : ℝ) : ℝ :=
  gadGaussI Γ γ t - gadGaussC Γ γ t

/-- Agreement of `gadGaussI`, `gadGaussC`, `gadGaussD` with Qatlib's `qMutualInfo`,
`classicalCorr`, `quantumDiscord` (in bits) for all `Γ ≥ 0, t ≥ 0`. -/
theorem gadGauss_entropies_eq_qatlib {Γ γ t : ℝ} (hΓ : 0 ≤ Γ) (ht : 0 ≤ t) :
    qMutualInfo (gadGaussState Γ γ t hΓ ht) / Real.log 2 = gadGaussI Γ γ t ∧
    classicalCorr (gadGaussState Γ γ t hΓ ht) / Real.log 2 = gadGaussC Γ γ t ∧
    quantumDiscord (gadGaussState Γ γ t hΓ ht) / Real.log 2 = gadGaussD Γ γ t := by
  have hDpos : 0 ≤ gadDelta Γ t := by unfold gadDelta; positivity
  have hSpos : 0 ≤ gadGaussSigma Γ γ t := by unfold gadGaussSigma; positivity
  have hDiff : gadRhoPhi Γ t - gadRhoPsi Γ t = gadDelta Γ t := by
    unfold gadRhoPhi gadRhoPsi gadDelta; ring
  have hI : qMutualInfo (gadGaussState Γ γ t hΓ ht) / Real.log 2 = gadGaussI Γ γ t := by
    unfold gadGaussState gadGaussI
    rw [bellDiagEq4_mutualInfo_bits]
    simp only [add_zero, sub_zero]
    ring
  have hC : classicalCorr (gadGaussState Γ γ t hΓ ht) / Real.log 2 = gadGaussC Γ γ t := by
    unfold gadGaussState gadGaussC
    rw [bellDiagEq4_classicalCorr_bits]
    simp only [abs_zero, zero_add, hDiff, abs_of_nonneg hDpos, abs_of_nonneg hSpos]
  have hD : quantumDiscord (gadGaussState Γ γ t hΓ ht) / Real.log 2 = gadGaussD Γ γ t := by
    unfold gadGaussState gadGaussD gadGaussI gadGaussC
    rw [bellDiagEq4_quantumDiscord_bits]
    simp only [add_zero, sub_zero, abs_zero, zero_add, hDiff, abs_of_nonneg hDpos,
      abs_of_nonneg hSpos]
    ring
  exact ⟨hI, hC, hD⟩

/-- Derivative of `xLog2` on `(0, ∞)`: `(xLog2)'(x) = (log x + 1) / log 2`. -/
private lemma hasDerivAt_xLog2 {x : ℝ} (hx : 0 < x) :
    HasDerivAt xLog2 ((Real.log x + 1) / Real.log 2) x := by
  have hfun : xLog2 = fun u => (u * Real.log u) / Real.log 2 := by
    ext u; rw [xLog2_eq_mul_bitLog2]; unfold bitLog2; ring
  rw [hfun]
  have hmul : HasDerivAt (fun u => u * Real.log u) (1 * Real.log x + x * x⁻¹) x :=
    (hasDerivAt_id x).mul (Real.hasDerivAt_log (ne_of_gt hx))
  have hsimpl : 1 * Real.log x + x * x⁻¹ = Real.log x + 1 := by
    rw [one_mul, mul_inv_cancel₀ (ne_of_gt hx)]
  rw [hsimpl] at hmul
  exact hmul.div_const (Real.log 2)

/-- Derivative of `u ↦ (1/2) * (xLog2 (1 + 2u) + xLog2 (1 - 2u))` for `|2u| < 1`:
equals `bitLog2 ((1 + 2u) / (1 - 2u))`. -/
private lemma hasDerivAt_classicalCorr_branch {u : ℝ} (hu1 : 0 < 1 + 2 * u) (hu2 : 0 < 1 - 2 * u) :
    HasDerivAt (fun v => (1 / 2) * (xLog2 (1 + 2 * v) + xLog2 (1 - 2 * v)))
      (bitLog2 ((1 + 2 * u) / (1 - 2 * u))) u := by
  have h1 : HasDerivAt (fun v : ℝ => 1 + 2 * v) 2 u := by
    have h := (hasDerivAt_const u (1 : ℝ)).add ((hasDerivAt_id u).const_mul (2 : ℝ))
    have hfn : ((fun _ : ℝ => (1 : ℝ)) + fun y : ℝ => 2 * id y) = (fun v : ℝ => 1 + 2 * v) := rfl
    rw [hfn] at h
    convert h using 1; ring
  have h2 : HasDerivAt (fun v : ℝ => 1 - 2 * v) (-2) u := by
    have h := (hasDerivAt_const u (1 : ℝ)).sub ((hasDerivAt_id u).const_mul (2 : ℝ))
    have hfn : ((fun _ : ℝ => (1 : ℝ)) - fun y : ℝ => 2 * id y) = (fun v : ℝ => 1 - 2 * v) := rfl
    rw [hfn] at h
    convert h using 1; ring
  have hc1 : HasDerivAt (fun v : ℝ => xLog2 (1 + 2 * v))
      ((Real.log (1 + 2 * u) + 1) / Real.log 2 * 2) u :=
    (hasDerivAt_xLog2 hu1).comp u h1
  have hc2 : HasDerivAt (fun v : ℝ => xLog2 (1 - 2 * v))
      ((Real.log (1 - 2 * u) + 1) / Real.log 2 * (-2)) u :=
    (hasDerivAt_xLog2 hu2).comp u h2
  have hsum : HasDerivAt (fun v => (1 / 2) * (xLog2 (1 + 2 * v) + xLog2 (1 - 2 * v)))
      ((1 / 2) * ((Real.log (1 + 2 * u) + 1) / Real.log 2 * 2 +
        (Real.log (1 - 2 * u) + 1) / Real.log 2 * (-2))) u :=
    (hc1.add hc2).const_mul (1 / 2)
  convert hsum using 1
  unfold bitLog2
  rw [Real.log_div (ne_of_gt hu1) (ne_of_gt hu2)]
  ring

/-- `gadGaussI` is two-sided differentiable at `t_c = Γ / (2 γ²)` (all four eigenvalues are
strictly positive at `t_c > 0`). -/
theorem gadGaussI_differentiableAt_tc {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) :
    DifferentiableAt ℝ (gadGaussI Γ γ) (Γ / (2 * γ ^ 2)) := by
  set t_c := Γ / (2 * γ ^ 2)
  have htc_pos : 0 < t_c := by positivity
  have h1 : 0 < gadRhoPhi Γ t_c + gadGaussSigma Γ γ t_c := by
    unfold gadRhoPhi gadGaussSigma; positivity
  have h2 : 0 < gadRhoPhi Γ t_c - gadGaussSigma Γ γ t_c := by
    unfold gadRhoPhi gadGaussSigma
    have he_lt : Real.exp (-Γ * t_c / 2) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    have hgauss_lt : Real.exp (-((γ * t_c) ^ 2)) < 1 :=
      Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr (sq_pos_of_pos (mul_pos hγ htc_pos)))
    have hsplit : Real.exp (-Γ * t_c / 2 - (γ * t_c) ^ 2) =
        Real.exp (-Γ * t_c / 2) * Real.exp (-((γ * t_c) ^ 2)) := by
      rw [← Real.exp_add, sub_eq_add_neg]
    have hsq : Real.exp (-Γ * t_c) = Real.exp (-Γ * t_c / 2) ^ 2 := by
      rw [sq, ← Real.exp_add]; congr 1; ring
    have hlt_half : Real.exp (-Γ * t_c / 2 - (γ * t_c) ^ 2) < Real.exp (-Γ * t_c / 2) := by
      rw [hsplit]
      exact mul_lt_of_lt_one_right (by positivity) hgauss_lt
    have hamgm : 2 * Real.exp (-Γ * t_c / 2) < 1 + Real.exp (-Γ * t_c) := by
      rw [hsq]
      nlinarith [sq_pos_of_pos (show 0 < 1 - Real.exp (-Γ * t_c / 2) by linarith)]
    linarith
  have h3 : 0 < gadRhoPsi Γ t_c := by
    unfold gadRhoPsi
    have : Real.exp (-Γ * t_c) < 1 := Real.exp_lt_one_iff.mpr (by nlinarith)
    linarith
  have hd_phi : DifferentiableAt ℝ (gadRhoPhi Γ) t_c := by
    unfold gadRhoPhi; fun_prop
  have hd_psi : DifferentiableAt ℝ (gadRhoPsi Γ) t_c := by
    unfold gadRhoPsi; fun_prop
  have hd_sig : DifferentiableAt ℝ (gadGaussSigma Γ γ) t_c := by
    unfold gadGaussSigma; fun_prop
  have hx1 : DifferentiableAt ℝ (fun t => xLog2 (gadRhoPhi Γ t + gadGaussSigma Γ γ t)) t_c :=
    (hasDerivAt_xLog2 h1).differentiableAt.comp t_c (hd_phi.add hd_sig)
  have hx2 : DifferentiableAt ℝ (fun t => xLog2 (gadRhoPhi Γ t - gadGaussSigma Γ γ t)) t_c :=
    (hasDerivAt_xLog2 h2).differentiableAt.comp t_c (hd_phi.sub hd_sig)
  have hx3 : DifferentiableAt ℝ (fun t => 2 * xLog2 (gadRhoPsi Γ t)) t_c :=
    ((hasDerivAt_xLog2 h3).differentiableAt.comp t_c hd_psi).const_mul 2
  unfold gadGaussI
  exact (((differentiableAt_const (2 : ℝ)).add hx1).add hx2).add hx3

/-- **Repaired First-Derivative Discontinuity of `D(t)` at `t_c = Γ / (2 γ²)` (`s004`)**:
For every `Γ > 0, γ > 0`, letting `t_c = Γ / (2 γ²)` and `Δ_c = (1/2) exp(-(1/2)(Γ/γ)²)`:
- `gadGaussD Γ γ` has exact left derivative `dL` on `Set.Icc 0 t_c` and exact right derivative
  `dR` on `Set.Ici t_c` at `t_c`;
- Their discontinuity modulus equals
  `|dR - dL| = (1/2) * Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))`
  `= (1 / (2 * Real.log 2)) * Γ * Δ_c * Real.log ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))`. -/
theorem gadGauss_discord_deriv_discontinuity_repaired {Γ γ : ℝ} (hΓ : 0 < Γ) (hγ : 0 < γ) :
    let t_c := Γ / (2 * γ ^ 2)
    let Δ_c := (1 / 2) * Real.exp (-(1 / 2) * (Γ / γ) ^ 2)
    let dI := deriv (gadGaussI Γ γ) t_c
    let dL := dI + (3 / 2) * Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))
    let dR := dI + Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))
    HasDerivWithinAt (gadGaussD Γ γ) dL (Set.Icc 0 t_c) t_c ∧
    HasDerivWithinAt (gadGaussD Γ γ) dR (Set.Ici t_c) t_c ∧
    |dR - dL| = (1 / 2) * Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c)) ∧
    |dR - dL| =
      (1 / (2 * Real.log 2)) * Γ * Δ_c * Real.log ((1 + 2 * Δ_c) / (1 - 2 * Δ_c)) := by
  intro t_c Δ_c dI dL dR
  rcases gadGauss_transition_regimes hΓ hγ with ⟨htc_pos, hleft, ⟨hDtc, hStc⟩, hright⟩
  have hΔc_pos : 0 < Δ_c := by dsimp [Δ_c]; positivity
  have h2Δc_lt1 : 2 * Δ_c < 1 := by
    dsimp [Δ_c]
    have hexp : Real.exp (-(1 / 2) * (Γ / γ) ^ 2) < 1 :=
      Real.exp_lt_one_iff.mpr (by
        have hpos : 0 < (Γ / γ) ^ 2 := sq_pos_of_pos (div_pos hΓ hγ)
        linarith)
    linarith
  have h1p : 0 < 1 + 2 * Δ_c := by linarith
  have h1m : 0 < 1 - 2 * Δ_c := by linarith
  have hI_deriv : HasDerivAt (gadGaussI Γ γ) dI t_c :=
    (gadGaussI_differentiableAt_tc hΓ hγ).hasDerivAt
  -- Derivative of `gadDelta Γ` at `t_c`: `-Γ * Δ_c`
  have hd_Delta : HasDerivAt (gadDelta Γ) (-Γ * Δ_c) t_c := by
    unfold gadDelta
    have h1 : HasDerivAt (fun t => -Γ * t) (-Γ) t_c := by
      simpa using (hasDerivAt_id t_c).const_mul (-Γ)
    have h2 : HasDerivAt (fun t => (1 / 2) * Real.exp (-Γ * t))
        ((1 / 2) * (Real.exp (-Γ * t_c) * (-Γ))) t_c :=
      (h1.exp).const_mul (1 / 2)
    convert h2 using 1
    have hDeq : (1 / 2) * Real.exp (-Γ * t_c) = Δ_c := hDtc
    rw [← hDeq]; ring
  -- Derivative of `gadGaussSigma Γ γ` at `t_c`: `-(3/2) * Γ * Δ_c`
  have hd_Sigma : HasDerivAt (gadGaussSigma Γ γ) (-(3 / 2) * Γ * Δ_c) t_c := by
    unfold gadGaussSigma
    have hlin : HasDerivAt (fun t => -Γ * t / 2) (-Γ / 2) t_c := by
      simpa using ((hasDerivAt_id t_c).const_mul (-Γ)).div_const 2
    have hquad : HasDerivAt (fun t => (γ * t) ^ 2) (2 * (γ * t_c) * γ) t_c := by
      have hg : HasDerivAt (fun t => γ * t) γ t_c := by
        simpa using (hasDerivAt_id t_c).const_mul γ
      have hsq := hg.pow 2
      convert hsq using 1; ring
    have hexp_arg : HasDerivAt (fun t => -Γ * t / 2 - (γ * t) ^ 2)
        (-Γ / 2 - 2 * (γ * t_c) * γ) t_c := hlin.sub hquad
    have h2 : HasDerivAt (fun t => (1 / 2) * Real.exp (-Γ * t / 2 - (γ * t) ^ 2))
        ((1 / 2) * (Real.exp (-Γ * t_c / 2 - (γ * t_c) ^ 2) *
          (-Γ / 2 - 2 * (γ * t_c) * γ))) t_c :=
      (hexp_arg.exp).const_mul (1 / 2)
    convert h2 using 1
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ
    have h2γtc : 2 * (γ * t_c) * γ = Γ := by
      dsimp [t_c]; field_simp [hγ_ne]
    have hS : (1 / 2) * Real.exp (-Γ * t_c / 2 - (γ * t_c) ^ 2) = Δ_c := hStc
    rw [← hS, ← h2γtc]; ring
  -- Left branch of `gadGaussC` on `Set.Icc 0 t_c` agrees with `branch ∘ gadGaussSigma`
  have hC_left : HasDerivWithinAt (gadGaussC Γ γ)
      (-(3 / 2) * Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c)))
      (Set.Icc 0 t_c) t_c := by
    have hbranch : HasDerivAt
        (fun t => (1 / 2) * (xLog2 (1 + 2 * gadGaussSigma Γ γ t) +
          xLog2 (1 - 2 * gadGaussSigma Γ γ t)))
        (-(3 / 2) * Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))) t_c := by
      have hc := (hasDerivAt_classicalCorr_branch (u := gadGaussSigma Γ γ t_c)
        (by rw [hStc]; exact h1p) (by rw [hStc]; exact h1m)).comp t_c hd_Sigma
      rw [hStc] at hc
      have hfun_eq : ((fun v => (1 / 2) * (xLog2 (1 + 2 * v) + xLog2 (1 - 2 * v))) ∘
          gadGaussSigma Γ γ) =
          (fun t => (1 / 2) * (xLog2 (1 + 2 * gadGaussSigma Γ γ t) +
            xLog2 (1 - 2 * gadGaussSigma Γ γ t))) := rfl
      rw [hfun_eq] at hc
      convert hc using 1
      dsimp only [Δ_c]
      ring
    refine hbranch.hasDerivWithinAt.congr (fun t ht => ?_) ?_
    · unfold gadGaussC
      have hle : gadDelta Γ t ≤ gadGaussSigma Γ γ t := by
        rcases eq_or_lt_of_le ht.1 with rfl | ht0
        · unfold gadDelta gadGaussSigma; simp
        · rcases eq_or_lt_of_le ht.2 with rfl | httc
          · rw [hDtc, hStc]
          · exact le_of_lt (hleft t ht0 httc)
      simp only [max_eq_right hle]
    · unfold gadGaussC
      rw [hDtc, hStc, max_self]
  -- Right branch of `gadGaussC` on `Set.Ici t_c` agrees with `branch ∘ gadDelta`
  have hC_right : HasDerivWithinAt (gadGaussC Γ γ)
      (-Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c)))
      (Set.Ici t_c) t_c := by
    have hbranch : HasDerivAt
        (fun t => (1 / 2) * (xLog2 (1 + 2 * gadDelta Γ t) +
          xLog2 (1 - 2 * gadDelta Γ t)))
        (-Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))) t_c := by
      have hc := (hasDerivAt_classicalCorr_branch (u := gadDelta Γ t_c)
        (by rw [hDtc]; exact h1p) (by rw [hDtc]; exact h1m)).comp t_c hd_Delta
      rw [hDtc] at hc
      have hfun_eq : ((fun v => (1 / 2) * (xLog2 (1 + 2 * v) + xLog2 (1 - 2 * v))) ∘
          gadDelta Γ) =
          (fun t => (1 / 2) * (xLog2 (1 + 2 * gadDelta Γ t) +
            xLog2 (1 - 2 * gadDelta Γ t))) := rfl
      rw [hfun_eq] at hc
      convert hc using 1
      dsimp only [Δ_c]
      ring
    refine hbranch.hasDerivWithinAt.congr (fun t ht => ?_) ?_
    · unfold gadGaussC
      have hle : gadGaussSigma Γ γ t ≤ gadDelta Γ t := by
        rcases eq_or_lt_of_le ht with rfl | httc
        · rw [hDtc, hStc]
        · exact le_of_lt (hright t httc)
      simp only [max_eq_left hle]
    · unfold gadGaussC
      rw [hDtc, hStc, max_self]
  have hdL : HasDerivWithinAt (gadGaussD Γ γ) dL (Set.Icc 0 t_c) t_c := by
    unfold gadGaussD
    convert hI_deriv.hasDerivWithinAt.sub hC_left using 1
    dsimp [dL]; ring
  have hdR : HasDerivWithinAt (gadGaussD Γ γ) dR (Set.Ici t_c) t_c := by
    unfold gadGaussD
    convert hI_deriv.hasDerivWithinAt.sub hC_right using 1
    dsimp [dR]; ring
  have hlog_pos : 0 < bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c)) := by
    unfold bitLog2
    apply div_pos
    · apply Real.log_pos
      rw [one_lt_div h1m]
      linarith
    · exact Real.log_pos (by norm_num)
  have hdiff : dR - dL = -((1 / 2) * Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))) := by
    dsimp [dL, dR]; ring
  have habs : |dR - dL| = (1 / 2) * Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c)) := by
    rw [hdiff, abs_neg, abs_of_pos (by positivity)]
  refine ⟨hdL, hdR, habs, ?_⟩
  rw [habs]
  unfold bitLog2
  ring

/-- Printed `Δ_c = (1/2) exp(-Γ/γ)` from p. 4 right col middle of Roszak–Cywiński (2015). -/
def printedDeltaC (Γ γ : ℝ) : ℝ :=
  (1 / 2) * Real.exp (-(Γ / γ))

/-- Printed derivative discontinuity modulus `(1/2) Γ Δ_c ln((1 + 2 Δ_c)/(1 - 2 Δ_c))` from
p. 4 right col middle of Roszak–Cywiński (2015). -/
def printedDerivJump (Γ Δ_c : ℝ) : ℝ :=
  (1 / 2) * Γ * Δ_c * Real.log ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))

/-- **Confirmed Erratum `e004` (Sec. IV, p. 4 right col middle)**:
The printed first-derivative discontinuity formula contains two distinct errors:
1. `Δ_c` is printed as `(1/2) exp(-Γ/γ)` instead of `(1/2) exp(-(1/2)(Γ/γ)²)`, disagreeing
   for every `Γ, γ > 0` with `Γ ≠ 2 γ` (e.g., at `Γ = γ = 1`, `printedDeltaC 1 1 < Δ_c`);
2. Even with corrected `Δ_c`, the printed `ln` formula omits `1 / ln 2` (inconsistent with
   the paper's bit-valued Eqs. (1), (5), (6)), strictly underestimating the true discontinuity
   for **every** `Γ > 0, γ > 0`;
3. Combined at `Γ = γ = 1`, the printed formula strictly underestimates the true jump. -/
theorem erratum_sec4_delta_c_and_log_base :
    (∀ Γ γ : ℝ, 0 < Γ → 0 < γ → Γ ≠ 2 * γ →
      printedDeltaC Γ γ ≠ gadDelta Γ (Γ / (2 * γ ^ 2))) ∧
    (∀ Γ γ : ℝ, 0 < Γ → 0 < γ →
      let Δ_c := (1 / 2) * Real.exp (-(1 / 2) * (Γ / γ) ^ 2)
      printedDerivJump Γ Δ_c <
        (1 / 2) * Γ * Δ_c * bitLog2 ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))) ∧
    printedDerivJump 1 (printedDeltaC 1 1) <
      (1 / 2) * 1 * ((1 / 2) * Real.exp (-(1 / 2) * (1 / 1 : ℝ) ^ 2)) *
        bitLog2 ((1 + 2 * ((1 / 2) * Real.exp (-(1 / 2) * (1 / 1 : ℝ) ^ 2))) /
          (1 - 2 * ((1 / 2) * Real.exp (-(1 / 2) * (1 / 1 : ℝ) ^ 2)))) := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_lt1 : Real.log 2 < 1 := by
    have h : (2 : ℝ) < Real.exp 1 := by
      have := Real.add_one_lt_exp (by norm_num : (1 : ℝ) ≠ 0)
      linarith
    have := Real.log_lt_log (by norm_num) h
    rwa [Real.log_exp] at this
  refine ⟨?_, ?_, ?_⟩
  · intro Γ γ hΓ hγ hne heq
    have htrue := (gadGauss_transition_regimes hΓ hγ).2.2.1.1
    rw [htrue] at heq
    unfold printedDeltaC at heq
    have hexp_eq : Real.exp (-(Γ / γ)) = Real.exp (-(1 / 2) * (Γ / γ) ^ 2) := by linarith
    have harg := Real.exp_injective hexp_eq
    have hγ_ne : γ ≠ 0 := ne_of_gt hγ
    have hratio : Γ / γ = 2 := by
      have hrpos : 0 < Γ / γ := div_pos hΓ hγ
      nlinarith
    apply hne
    have := (div_eq_iff hγ_ne).mp hratio
    linarith
  · intro Γ γ hΓ hγ
    dsimp only
    set Δ_c := (1 / 2) * Real.exp (-(1 / 2) * (Γ / γ) ^ 2)
    have hΔc_pos : 0 < Δ_c := by positivity
    have h2Δc_lt1 : 2 * Δ_c < 1 := by
      dsimp [Δ_c]
      have : Real.exp (-(1 / 2) * (Γ / γ) ^ 2) < 1 :=
        Real.exp_lt_one_iff.mpr (by
          have : 0 < (Γ / γ) ^ 2 := sq_pos_of_pos (div_pos hΓ hγ)
          linarith)
      linarith
    have hlog_pos : 0 < Real.log ((1 + 2 * Δ_c) / (1 - 2 * Δ_c)) := by
      apply Real.log_pos
      rw [one_lt_div (by linarith)]
      linarith
    unfold printedDerivJump bitLog2
    have hpos : 0 < (1 / 2) * Γ * Δ_c * Real.log ((1 + 2 * Δ_c) / (1 - 2 * Δ_c)) := by
      positivity
    calc
      (1 / 2) * Γ * Δ_c * Real.log ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))
          < ((1 / 2) * Γ * Δ_c * Real.log ((1 + 2 * Δ_c) / (1 - 2 * Δ_c))) / Real.log 2 := by
            exact (lt_div_iff₀ hlog2_pos).mpr (by nlinarith)
      _ = (1 / 2) * Γ * Δ_c * (Real.log ((1 + 2 * Δ_c) / (1 - 2 * Δ_c)) / Real.log 2) := by
            ring
  · set d_p := printedDeltaC 1 1
    set d_t := (1 / 2) * Real.exp (-(1 / 2) * (1 / 1 : ℝ) ^ 2)
    have hdp_pos : 0 < d_p := by dsimp [d_p, printedDeltaC]; positivity
    have hdt_pos : 0 < d_t := by dsimp [d_t]; positivity
    have hdp_lt_dt : d_p < d_t := by
      dsimp [d_p, d_t, printedDeltaC]
      have : Real.exp (-(1 / 1 : ℝ)) < Real.exp (-(1 / 2) * (1 / 1 : ℝ) ^ 2) :=
        Real.exp_lt_exp.mpr (by norm_num)
      linarith
    have h2dt_lt1 : 2 * d_t < 1 := by
      dsimp [d_t]
      have : Real.exp (-(1 / 2) * (1 / 1 : ℝ) ^ 2) < 1 :=
        Real.exp_lt_one_iff.mpr (by norm_num)
      linarith
    have h2dp_lt1 : 2 * d_p < 1 := by linarith
    have hratio_lt : (1 + 2 * d_p) / (1 - 2 * d_p) < (1 + 2 * d_t) / (1 - 2 * d_t) := by
      rw [div_lt_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    have hlog_dp_pos : 0 < Real.log ((1 + 2 * d_p) / (1 - 2 * d_p)) := by
      apply Real.log_pos; rw [one_lt_div (by linarith)]; linarith
    have hlog_lt : Real.log ((1 + 2 * d_p) / (1 - 2 * d_p)) <
        Real.log ((1 + 2 * d_t) / (1 - 2 * d_t)) :=
      Real.log_lt_log (div_pos (by linarith) (by linarith)) hratio_lt
    have hstep1 : printedDerivJump 1 d_p < printedDerivJump 1 d_t := by
      unfold printedDerivJump
      nlinarith
    have hstep2 : printedDerivJump 1 d_t <
        (1 / 2) * 1 * d_t * bitLog2 ((1 + 2 * d_t) / (1 - 2 * d_t)) := by
      unfold printedDerivJump bitLog2
      have hpos : 0 < (1 / 2) * 1 * d_t * Real.log ((1 + 2 * d_t) / (1 - 2 * d_t)) := by
        have : 0 < Real.log ((1 + 2 * d_t) / (1 - 2 * d_t)) := lt_trans hlog_dp_pos hlog_lt
        positivity
      calc
        (1 / 2) * 1 * d_t * Real.log ((1 + 2 * d_t) / (1 - 2 * d_t))
            < ((1 / 2) * 1 * d_t * Real.log ((1 + 2 * d_t) / (1 - 2 * d_t))) / Real.log 2 :=
              (lt_div_iff₀ hlog2_pos).mpr (by nlinarith)
        _ = (1 / 2) * 1 * d_t * (Real.log ((1 + 2 * d_t) / (1 - 2 * d_t)) / Real.log 2) := by
              ring
    exact lt_trans hstep1 hstep2

end

end QatlibQuantumInformation.Papers.TeleportQD15
