module

public import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QuantumInfo.Channels.CPTP
public import QuantumInfo.Entropy.DPI
public import QuantumInfo.Entropy.Relative
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.Operators.Unitary
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# Entropic Energy-Time Uncertainty Relation (Coles–Katariya–Lloyd–Marvian–Wilde 2019)

This module formalizes the mathematical results of
Patrick J. Coles, Vishal Katariya, Seth Lloyd, Iman Marvian, and Mark M. Wilde,
*Entropic Energy-Time Uncertainty Relation*,
arXiv:1805.07772v2 (2019; Phys. Rev. Lett. 122, 100401), directly using Qatlib's
`MState`, `CPTPMap`, `SandwichedRelRentropy`, `qRelativeEnt`, `Sᵥₙ`, and `qConditionalEnt`
(in natural-logarithm nats):

- **Hamiltonian spectral decomposition & time evolution**: `HamiltonianSpec dA E` encoding
  mutually orthogonal eigenspace projectors `{Π_ε}` summing to `1` and distinct real energies
  `ε`, unitary time evolution `U(t) = ∑_ε exp(-i ε t) Π_ε`, energy-dephasing channel
  `Δ(ρ) = ∑_ε Π_ε ρ Π_ε`, and controlled-unitary clock history state
  `κ_{TA} = ∑_k p(k) |t_k⟩⟨t_k|_T ⊗ U(t_k) ρ U(t_k)†` (Eq. (2) & App. E Eq. (E1)).
- **Sandwiched Rényi Energy-Time Uncertainty Relation (Eq. (10) & Appendix C Eqs. (C1)–(C7))**:
  proves via Qatlib's `sandwichedRenyiEntropy_conj_unitary`, `sandwichedRelRentropy_additive`,
  and `sandwichedRelRentropy_self` that for every `α > 0` and every time-invariant state
  `σ = Δ(σ)`, `D̃_α(κ_{TA} ‖ κ_T ⊗ σ) = D̃_α(ρ ‖ σ)`, yielding the full-family sandwiched Rényi
  asymmetry uncertainty relation `⨅ σ, D̃_α(κ_{TA} ‖ π_T ⊗ σ) ≤ ⨅_{σ: Δ(σ)=σ} D̃_α(ρ ‖ σ)` and
  its conditional-entropy form `S_α(T|A)_κ + Γ_α(ρ) ≥ log |T|`.
- **Relative Entropy of Asymmetry Identity (Eq. (11))**: proves the pinching Pythagorean
  identity `𝐃(ρ ‖ σ) = 𝐃(ρ ‖ Δ(ρ)) + 𝐃(Δ(ρ) ‖ σ)` for every `σ = Δ(σ)`,
  `𝐃(ρ ‖ Δ(ρ)) = Sᵥₙ(Δ(ρ)) - Sᵥₙ(ρ) =: Γ_H(ρ)`, and `⨅_{σ: Δ(σ)=σ} 𝐃(ρ ‖ σ) = 𝐃(ρ ‖ Δ(ρ))`.
- **Exact Non-Uniform Von Neumann Identity & Saturation (Eqs. (8)–(9) & Appendix E Eqs. (E10)–(E13))**:
  proves unconditionally for every state `ρ` and arbitrary time distribution `p`:
  `S(T|A)_κ + Γ_H(ρ) = S(T)_κ + 𝐃(κ_A ‖ Δ(ρ)) ≥ S(T)_κ` (with uniform `S(T)_κ = log |T|`),
  together with exact saturation when `κ_A = Δ(ρ)` (including both `[ρ, H] = 0` / `Δ(ρ) = ρ`
  and the Fourier phase-orthogonality condition `∑_k p(k) exp(-i(ε - ε') t_k) = δ_{ε,ε'}`).
- **Memory Splitting (Eq. (7) & Appendix D)** and **Multi-Time Quantum Speed Limits (Appendix A
  Eqs. (A1)–(A3))**: proves that `K = |T|` mutually orthogonal time-evolved states force
  `S(T|A)_κ = 0` and hence `Γ_H(ρ) ≥ log K` (so `Γ_H(ρ) < log 2` forbids orthogonal evolution).
- **Spin-1/2 Example (`H = κ σ_z`)**: evaluates `Γ_H(|ψ(θ)⟩)` explicitly on Bloch-sphere states,
  verifying saturation at `θ = 0` and maximal asymmetry `log 2` at `θ = π/2`.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.TimeEnergyEUR19

open scoped BigOperators Matrix ComplexOrder HermitianMat MState RealInnerProductSpace

section HamiltonianAndClock

variable {dA E T : Type}
variable [Fintype dA] [DecidableEq dA]
variable [Fintype E] [DecidableEq E]
variable [Fintype T] [DecidableEq T]

/-- Spectral decomposition of a finite-dimensional time-independent Hamiltonian
`H = ∑_{e : E} energy e • Π e` with mutually orthogonal eigenspace projectors `Π e` summing
to the identity and distinct real eigenvalues `energy e`. -/
structure HamiltonianSpec (dA E : Type) [Fintype dA] [DecidableEq dA]
    [Fintype E] [DecidableEq E] where
  proj : E → HermitianMat dA ℂ
  energy : E → ℝ
  energy_inj : Function.Injective energy
  proj_mul : ∀ e₁ e₂ : E, (proj e₁).mat * (proj e₂).mat = if e₁ = e₂ then (proj e₁).mat else 0
  proj_sum : ∑ e : E, proj e = 1

/-- The Hamiltonian operator `H = ∑_e energy e • Π_e`. -/
def HamiltonianSpec.hamiltonian (spec : HamiltonianSpec dA E) : HermitianMat dA ℂ :=
  ∑ e : E, spec.energy e • spec.proj e

lemma HamiltonianSpec.proj_sq (spec : HamiltonianSpec dA E) (e : E) :
    (spec.proj e).mat * (spec.proj e).mat = (spec.proj e).mat := by
  simpa using spec.proj_mul e e

lemma HamiltonianSpec.proj_sum_mat (spec : HamiltonianSpec dA E) :
    ∑ e : E, (spec.proj e).mat = 1 := by
  have h := congrArg HermitianMat.mat spec.proj_sum
  simpa [HermitianMat.mat_finset_sum] using h

/-- Time-evolution matrix `e^{-i H t} = ∑_e e^{-i ε_e t} Π_e`. -/
def timeEvolutionMat (spec : HamiltonianSpec dA E) (t : ℝ) : Matrix dA dA ℂ :=
  ∑ e : E, Complex.exp (-Complex.I * (spec.energy e : ℂ) * (t : ℂ)) • (spec.proj e).mat

lemma timeEvolutionMat_conjTranspose (spec : HamiltonianSpec dA E) (t : ℝ) :
    (timeEvolutionMat spec t).conjTranspose = timeEvolutionMat spec (-t) := by
  simp only [timeEvolutionMat, Matrix.conjTranspose_sum, Matrix.conjTranspose_smul,
    HermitianMat.conjTranspose_mat, RCLike.star_def]
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1
  rw [← Complex.exp_conj]
  congr 1
  simp [mul_assoc]

lemma timeEvolutionMat_mul (spec : HamiltonianSpec dA E) (t₁ t₂ : ℝ) :
    timeEvolutionMat spec t₁ * timeEvolutionMat spec t₂ = timeEvolutionMat spec (t₁ + t₂) := by
  simp only [timeEvolutionMat, Matrix.sum_mul, Matrix.mul_sum, Matrix.smul_mul, Matrix.mul_smul,
    spec.proj_mul]
  refine Finset.sum_congr rfl fun e₁ _ => ?_
  rw [Finset.sum_eq_single e₁]
  · simp only [↓reduceIte, smul_smul]
    congr 1
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  · intro e₂ _ hne
    simp [hne]
  · intro hmem
    exact absurd (Finset.mem_univ e₁) hmem

lemma timeEvolutionMat_zero (spec : HamiltonianSpec dA E) :
    timeEvolutionMat spec 0 = 1 := by
  simp [timeEvolutionMat, spec.proj_sum_mat]

/-- Time-evolution unitary `U(t) = e^{-i H t} ∈ 𝐔[dA]`. -/
def timeUnitary (spec : HamiltonianSpec dA E) (t : ℝ) : 𝐔[dA] :=
  ⟨timeEvolutionMat spec t, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
      timeEvolutionMat_conjTranspose, timeEvolutionMat_mul, neg_add_cancel, timeEvolutionMat_zero]⟩

@[simp]
lemma timeUnitary_val (spec : HamiltonianSpec dA E) (t : ℝ) :
    (timeUnitary spec t).val = timeEvolutionMat spec t := rfl

lemma timeUnitary_mul_proj (spec : HamiltonianSpec dA E) (t : ℝ) (e : E) :
    (timeUnitary spec t).val * (spec.proj e).mat =
      Complex.exp (-Complex.I * (spec.energy e : ℂ) * (t : ℂ)) • (spec.proj e).mat := by
  simp only [timeUnitary_val, timeEvolutionMat, Matrix.sum_mul, Matrix.smul_mul, spec.proj_mul]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ e) hmem

lemma proj_mul_timeUnitary (spec : HamiltonianSpec dA E) (t : ℝ) (e : E) :
    (spec.proj e).mat * (timeUnitary spec t).val =
      Complex.exp (-Complex.I * (spec.energy e : ℂ) * (t : ℂ)) • (spec.proj e).mat := by
  simp only [timeUnitary_val, timeEvolutionMat, Matrix.mul_sum, Matrix.mul_smul, spec.proj_mul]
  rw [Finset.sum_eq_single e]
  · simp
  · intro e' _ hne; simp [hne.symm]
  · intro hmem; exact absurd (Finset.mem_univ e) hmem

/-- Energy-dephasing (pinching) channel `Δ(ρ) = ∑_e Π_e ρ Π_e` as a `CPTPMap dA dA`. -/
def dephaseMap (spec : HamiltonianSpec dA E) : CPTPMap dA dA :=
  CPTPMap.of_kraus_CPTPMap (fun e => (spec.proj e).mat) (by
    have h : ∑ e : E, (spec.proj e).matᴴ * (spec.proj e).mat = ∑ e : E, (spec.proj e).mat := by
      refine Finset.sum_congr rfl fun e _ => ?_
      rw [(spec.proj e).H, spec.proj_sq e]
    rw [h, spec.proj_sum_mat])

/-- Energy-dephased state `Δ(ρ) = ∑_e Π_e ρ Π_e`. -/
def dephase (spec : HamiltonianSpec dA E) (ρ : MState dA) : MState dA :=
  dephaseMap spec ρ

lemma dephase_m (spec : HamiltonianSpec dA E) (ρ : MState dA) :
    (dephase spec ρ).m = ∑ e : E, (spec.proj e).mat * ρ.m * (spec.proj e).mat := by
  change (dephaseMap spec).toLinearMap ρ.m = _
  simp [dephaseMap, CPTPMap.of_kraus_CPTPMap, MatrixMap.of_kraus, Matrix.mul_assoc]

lemma dephase_M (spec : HamiltonianSpec dA E) (ρ : MState dA) :
    (dephase spec ρ).M = ∑ e : E, ρ.M.conj (spec.proj e).mat := by
  ext1
  rw [MState.mat_M, dephase_m, HermitianMat.mat_finset_sum]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (spec.proj e).mat * ρ.m * (spec.proj e).mat =
    (spec.proj e).mat * ρ.m * (spec.proj e).matᴴ
  rw [(spec.proj e).H]

/-- Energy-dephasing commutes with every energy projector `Π_e`. -/
lemma dephase_commute_proj (spec : HamiltonianSpec dA E) (ρ : MState dA) (e : E) :
    Commute (dephase spec ρ).m (spec.proj e).mat := by
  simp only [Commute, SemiconjBy, dephase_m, Matrix.sum_mul, Matrix.mul_sum]
  refine Finset.sum_congr rfl fun e' _ => ?_
  by_cases h : e' = e
  · subst h
    simp only [Matrix.mul_assoc, spec.proj_sq]
    rw [← Matrix.mul_assoc (spec.proj e').mat (spec.proj e').mat, spec.proj_sq]
  · have h1 : (spec.proj e').mat * (spec.proj e).mat = 0 := by
      simpa [h] using spec.proj_mul e' e
    have h2 : (spec.proj e).mat * (spec.proj e').mat = 0 := by
      simpa [Ne.symm h] using spec.proj_mul e e'
    calc
      (spec.proj e').mat * ρ.m * (spec.proj e').mat * (spec.proj e).mat
          = (spec.proj e').mat * ρ.m * ((spec.proj e').mat * (spec.proj e).mat) := by
            simp [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.mul_zero]
      _ = ((spec.proj e).mat * (spec.proj e').mat) * (ρ.m * (spec.proj e').mat) := by
            rw [h2, Matrix.zero_mul]
      _ = (spec.proj e).mat * ((spec.proj e').mat * ρ.m * (spec.proj e').mat) := by
            simp [Matrix.mul_assoc]

/-- Idempotence of energy dephasing: `Δ(Δ(ρ)) = Δ(ρ)`. -/
@[simp]
lemma dephase_idem (spec : HamiltonianSpec dA E) (ρ : MState dA) :
    dephase spec (dephase spec ρ) = dephase spec ρ := by
  apply MState.ext_m
  rw [dephase_m, dephase_m]
  simp only [Matrix.mul_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Finset.sum_eq_single e]
  · calc
      (spec.proj e).mat * ((spec.proj e).mat * ρ.m * (spec.proj e).mat) * (spec.proj e).mat
          = ((spec.proj e).mat * (spec.proj e).mat) * ρ.m *
              ((spec.proj e).mat * (spec.proj e).mat) := by simp [Matrix.mul_assoc]
      _ = (spec.proj e).mat * ρ.m * (spec.proj e).mat := by rw [spec.proj_sq]
  · intro e' _ hne
    have h1 : (spec.proj e).mat * (spec.proj e').mat = 0 := by
      simpa [Ne.symm hne] using spec.proj_mul e e'
    calc
      (spec.proj e).mat * ((spec.proj e').mat * ρ.m * (spec.proj e').mat) * (spec.proj e).mat
          = ((spec.proj e).mat * (spec.proj e').mat) * (ρ.m * (spec.proj e').mat * (spec.proj e).mat) := by
            simp [Matrix.mul_assoc]
      _ = 0 := by rw [h1, Matrix.zero_mul]
  · intro hmem; exact absurd (Finset.mem_univ e) hmem

/-- A state `σ` is fixed by energy dephasing iff it commutes with every eigenspace projector `Π_e`. -/
theorem dephase_eq_self_iff_commute_proj (spec : HamiltonianSpec dA E) (σ : MState dA) :
    dephase spec σ = σ ↔ ∀ e : E, Commute σ.m (spec.proj e).mat := by
  constructor
  · intro h e
    rw [← h]
    exact dephase_commute_proj spec σ e
  · intro hcomm
    apply MState.ext_m
    rw [dephase_m]
    calc
      ∑ e : E, (spec.proj e).mat * σ.m * (spec.proj e).mat
          = ∑ e : E, σ.m * ((spec.proj e).mat * (spec.proj e).mat) := by
            refine Finset.sum_congr rfl fun e _ => ?_
            rw [← (hcomm e).eq, Matrix.mul_assoc]
      _ = ∑ e : E, σ.m * (spec.proj e).mat := by
            refine Finset.sum_congr rfl fun e _ => by rw [spec.proj_sq]
      _ = σ.m * ∑ e : E, (spec.proj e).mat := by rw [Matrix.mul_sum]
      _ = σ.m := by rw [spec.proj_sum_mat, Matrix.mul_one]

/-- Every time-invariant state `σ = Δ(σ)` is fixed under Hamiltonian time evolution `U(t)`. -/
theorem uConj_timeUnitary_of_dephase_eq (spec : HamiltonianSpec dA E) {σ : MState dA}
    (hσ : dephase spec σ = σ) (t : ℝ) :
    σ.uConj (timeUnitary spec t) = σ := by
  have hcomm := (dephase_eq_self_iff_commute_proj spec σ).mp hσ
  apply MState.ext_m
  change (timeUnitary spec t).val * σ.m * (timeUnitary spec t).valᴴ = σ.m
  have hcommU : (timeUnitary spec t).val * σ.m = σ.m * (timeUnitary spec t).val := by
    simp only [timeUnitary_val, timeEvolutionMat, Matrix.sum_mul, Matrix.mul_sum,
      Matrix.smul_mul, Matrix.mul_smul]
    refine Finset.sum_congr rfl fun e _ => by rw [(hcomm e).eq]
  have hU : (timeUnitary spec t).val * (timeUnitary spec t).valᴴ = 1 := by
    rw [← Matrix.star_eq_conjTranspose]
    exact (timeUnitary spec t).2.2
  rw [hcommU, Matrix.mul_assoc, hU, Matrix.mul_one]

/-- Energy dephasing is invariant under Hamiltonian time evolution:
`Δ(U(t) ρ U(t)†) = Δ(ρ)` for every state `ρ` and time `t : ℝ`. -/
@[simp]
theorem dephase_uConj_timeUnitary (spec : HamiltonianSpec dA E) (ρ : MState dA) (t : ℝ) :
    dephase spec (ρ.uConj (timeUnitary spec t)) = dephase spec ρ := by
  apply MState.ext_m
  rw [dephase_m, dephase_m]
  refine Finset.sum_congr rfl fun e _ => ?_
  change (spec.proj e).mat * ((timeUnitary spec t).val * ρ.m * (timeUnitary spec t).valᴴ) *
      (spec.proj e).mat = (spec.proj e).mat * ρ.m * (spec.proj e).mat
  have hL : (spec.proj e).mat * (timeUnitary spec t).val =
      Complex.exp (-Complex.I * (spec.energy e : ℂ) * (t : ℂ)) • (spec.proj e).mat :=
    proj_mul_timeUnitary spec t e
  have hR : (timeUnitary spec t).valᴴ * (spec.proj e).mat =
      Complex.exp (-Complex.I * (spec.energy e : ℂ) * ((-t : ℝ) : ℂ)) • (spec.proj e).mat := by
    rw [timeUnitary_val, timeEvolutionMat_conjTranspose]
    exact timeUnitary_mul_proj spec (-t) e
  calc
    (spec.proj e).mat * ((timeUnitary spec t).val * ρ.m * (timeUnitary spec t).valᴴ) *
        (spec.proj e).mat
        = ((spec.proj e).mat * (timeUnitary spec t).val) * ρ.m *
            ((timeUnitary spec t).valᴴ * (spec.proj e).mat) := by simp [Matrix.mul_assoc]
    _ = (Complex.exp (-Complex.I * (spec.energy e : ℂ) * ((-t : ℝ) : ℂ)) *
          Complex.exp (-Complex.I * (spec.energy e : ℂ) * (t : ℂ))) •
          ((spec.proj e).mat * ρ.m * (spec.proj e).mat) := by
          rw [hL, hR]
          simp [smul_smul]
    _ = (spec.proj e).mat * ρ.m * (spec.proj e).mat := by
          rw [← Complex.exp_add]
          have hzero :
              -Complex.I * (spec.energy e : ℂ) * ((-t : ℝ) : ℂ) +
                -Complex.I * (spec.energy e : ℂ) * (t : ℂ) = 0 := by
            push_cast; ring
          rw [hzero, Complex.exp_zero, one_smul]

/-- Controlled time-evolution matrix `U_ctrl = ∑_k |t_k⟩⟨t_k|_T ⊗ e^{-i H t_k}` on `T × dA`. -/
def controlledTimeMat (spec : HamiltonianSpec dA E) (times : T → ℝ) :
    Matrix (T × dA) (T × dA) ℂ :=
  fun (t₁, a₁) (t₂, a₂) => if t₁ = t₂ then (timeUnitary spec (times t₁)).val a₁ a₂ else 0

/-- Controlled time-evolution unitary `U_ctrl ∈ 𝐔[T × dA]` (Appendix C). -/
def controlledTimeUnitary (spec : HamiltonianSpec dA E) (times : T → ℝ) : 𝐔[T × dA] :=
  ⟨controlledTimeMat spec times, by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext ⟨t₁, a₁⟩ ⟨t₂, a₂⟩
    simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, controlledTimeMat, Matrix.one_apply,
      Fintype.sum_prod_type]
    by_cases ht : t₁ = t₂
    · subst ht
      simp only [Prod.mk.injEq, true_and]
      have h1 : ∀ x : T,
          (∑ y : dA,
            star (if x = t₁ then (timeUnitary spec (times x)).val y a₁ else 0) *
              (if x = t₁ then (timeUnitary spec (times x)).val y a₂ else 0)) =
            if x = t₁ then ((timeUnitary spec (times t₁)).valᴴ *
              (timeUnitary spec (times t₁)).val) a₁ a₂ else 0 := by
        intro x
        by_cases hx : x = t₁
        · subst hx
          simp [Matrix.mul_apply, Matrix.conjTranspose_apply]
        · simp [hx]
      have hU : (timeUnitary spec (times t₁)).valᴴ * (timeUnitary spec (times t₁)).val = 1 := by
        rw [← Matrix.star_eq_conjTranspose]
        exact (timeUnitary spec (times t₁)).2.1
      simp_rw [h1]
      simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
      rw [hU, Matrix.one_apply]
    · simp only [Prod.mk.injEq, ht, false_and, ↓reduceIte]
      refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
      by_cases hx : x = t₁
      · subst hx; simp [ht]
      · simp [hx]⟩

/-- Classical-quantum clock history state
`κ_{TA} = ∑_k p(k) |t_k⟩⟨t_k|_T ⊗ e^{-i H t_k} ρ e^{i H t_k} = U_ctrl (κ_T ⊗ ρ) U_ctrl†`
(Eq. (2) for uniform `p` and Appendix E Eq. (E1) for general `p`). -/
def clockState (spec : HamiltonianSpec dA E) (times : T → ℝ)
    (p : ProbDistribution T) (ρ : MState dA) : MState (T × dA) :=
  (MState.ofClassical p ⊗ᴹ ρ).uConj (controlledTimeUnitary spec times)

/-- Entrywise representation of `(MState.ofClassical p ⊗ᴹ ρ).m`. -/
lemma ofClassical_prod_m (p : ProbDistribution T) (ρ : MState dA)
    (t₁ t₂ : T) (a₁ a₂ : dA) :
    (MState.ofClassical p ⊗ᴹ ρ).m (t₁, a₁) (t₂, a₂) =
      if t₁ = t₂ then ((p t₁ : ℝ) : ℂ) * ρ.m a₁ a₂ else 0 := by
  change (Matrix.kroneckerMap (· * ·)
      (Matrix.diagonal (fun x : T => ((p x : ℝ) : ℂ))) ρ.m) (t₁, a₁) (t₂, a₂) = _
  rw [Matrix.kroneckerMap_apply, Matrix.diagonal_apply]
  by_cases ht : t₁ = t₂ <;> simp [ht]

/-- Entrywise block-diagonal representation of `κ_{TA}` matching Eq. (2) / Eq. (E1). -/
theorem clockState_entry (spec : HamiltonianSpec dA E) (times : T → ℝ)
    (p : ProbDistribution T) (ρ : MState dA) (t₁ t₂ : T) (a₁ a₂ : dA) :
    (clockState spec times p ρ).m (t₁, a₁) (t₂, a₂) =
      if t₁ = t₂ then
        ((p t₁ : ℝ) : ℂ) * (ρ.uConj (timeUnitary spec (times t₁))).m a₁ a₂
      else 0 := by
  change ((controlledTimeUnitary spec times).val *
      (MState.ofClassical p ⊗ᴹ ρ).m *
      (controlledTimeUnitary spec times).valᴴ) (t₁, a₁) (t₂, a₂) = _
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, controlledTimeUnitary,
    controlledTimeMat, Fintype.sum_prod_type]
  have hinner :
      ∀ (x : T) (y : dA),
        (∑ x' : T, ∑ y' : dA,
          (if t₁ = x' then (timeUnitary spec (times t₁)).val a₁ y' else 0) *
            (MState.ofClassical p ⊗ᴹ ρ).m (x', y') (x, y)) =
          if t₁ = x then
            ((p t₁ : ℝ) : ℂ) * ((timeUnitary spec (times t₁)).val * ρ.m) a₁ y
          else 0 := by
    intro x y
    rw [Finset.sum_eq_single t₁]
    · simp only [↓reduceIte, ofClassical_prod_m]
      by_cases htx : t₁ = x
      · subst htx
        simp only [↓reduceIte, Matrix.mul_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y' _ => by ring
      · simp [htx]
    · intro x' _ hne
      refine Finset.sum_eq_zero fun y' _ => by simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ t₁) hmem
  simp_rw [hinner]
  by_cases ht : t₁ = t₂
  · subst ht
    simp only [↓reduceIte]
    rw [Finset.sum_eq_single t₁]
    · simp only [↓reduceIte]
      change ∑ y : dA,
          (((p t₁ : ℝ) : ℂ) * ((timeUnitary spec (times t₁)).val * ρ.m) a₁ y) *
            star ((timeUnitary spec (times t₁)).val a₂ y) =
        ((p t₁ : ℝ) : ℂ) *
          ((timeUnitary spec (times t₁)).val * ρ.m * (timeUnitary spec (times t₁)).valᴴ) a₁ a₂
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring
    · intro x _ hne
      refine Finset.sum_eq_zero fun y _ => by simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ t₁) hmem
  · simp only [ht, ↓reduceIte]
    refine Finset.sum_eq_zero fun x _ => Finset.sum_eq_zero fun y _ => ?_
    by_cases htx : t₁ = x
    · subst htx
      have hne : ¬ (t₂ = t₁) := Ne.symm ht
      simp [hne]
    · simp [htx]

/-- If `σ` is time-invariant (`Δ(σ) = σ`), then `U_ctrl` leaves `κ_T ⊗ σ` unchanged! -/
theorem clockState_of_dephase_eq (spec : HamiltonianSpec dA E) (times : T → ℝ)
    (p : ProbDistribution T) {σ : MState dA} (hσ : dephase spec σ = σ) :
    clockState spec times p σ = MState.ofClassical p ⊗ᴹ σ := by
  apply MState.ext_m
  ext ⟨t₁, a₁⟩ ⟨t₂, a₂⟩
  rw [clockState_entry, uConj_timeUnitary_of_dephase_eq spec hσ, ofClassical_prod_m]

/-- The `T`-marginal of `κ_{TA}` is `κ_T = MState.ofClassical p`. -/
@[simp]
theorem clockState_traceRight (spec : HamiltonianSpec dA E) (times : T → ℝ)
    (p : ProbDistribution T) (ρ : MState dA) :
    (clockState spec times p ρ).traceRight = MState.ofClassical p := by
  apply MState.ext_m
  ext t₁ t₂
  change (∑ a : dA, (clockState spec times p ρ).m (t₁, a) (t₂, a)) =
    Matrix.diagonal (fun x : T => ((p x : ℝ) : ℂ)) t₁ t₂
  simp_rw [clockState_entry]
  by_cases ht : t₁ = t₂
  · subst ht
    simp only [↓reduceIte, ← Finset.mul_sum, Matrix.diagonal_apply_eq]
    have htr : ∑ a : dA, (ρ.uConj (timeUnitary spec (times t₁))).m a a = 1 := by
      have := (ρ.uConj (timeUnitary spec (times t₁))).tr'
      simpa [Matrix.trace, Matrix.diag] using this
    rw [htr, mul_one]
  · simp [ht]

/-- The `A`-marginal of `κ_{TA}` is the time-averaged state
`κ_A = ∑_k p(k) e^{-i H t_k} ρ e^{i H t_k}`. -/
theorem clockState_traceLeft_m (spec : HamiltonianSpec dA E) (times : T → ℝ)
    (p : ProbDistribution T) (ρ : MState dA) :
    (clockState spec times p ρ).traceLeft.m =
      ∑ t : T, ((p t : ℝ) : ℂ) • (ρ.uConj (timeUnitary spec (times t))).m := by
  ext a₁ a₂
  change (∑ t : T, (clockState spec times p ρ).m (t, a₁) (t, a₂)) = _
  simp [clockState_entry, Matrix.sum_apply, Matrix.smul_apply]

/-- Energy dephasing commutes with time averaging: `Δ(κ_A) = Δ(ρ)`. -/
@[simp]
theorem dephase_clockState_traceLeft (spec : HamiltonianSpec dA E) (times : T → ℝ)
    (p : ProbDistribution T) (ρ : MState dA) :
    dephase spec (clockState spec times p ρ).traceLeft = dephase spec ρ := by
  apply MState.ext_m
  rw [dephase_m, clockState_traceLeft_m]
  simp only [Matrix.mul_sum, Matrix.sum_mul, Matrix.mul_smul, Matrix.smul_mul]
  rw [Finset.sum_comm]
  have hterm :
      ∀ t : T,
        ∑ e : E, ((p t : ℝ) : ℂ) •
            ((spec.proj e).mat * (ρ.uConj (timeUnitary spec (times t))).m * (spec.proj e).mat) =
          ((p t : ℝ) : ℂ) • (dephase spec ρ).m := by
    intro t
    rw [← Finset.smul_sum, ← dephase_m, dephase_uConj_timeUnitary]
  simp_rw [hterm, ← Finset.sum_smul]
  have hsum : (∑ t : T, ((p t : ℝ) : ℂ)) = 1 := by
    have hp := p.normalized
    exact_mod_cast hp
  rw [hsum, one_smul]

end HamiltonianAndClock

section RenyiAsymmetryUR

variable {dA E T : Type}
variable [Fintype dA] [DecidableEq dA]
variable [Fintype E] [DecidableEq E]
variable [Fintype T] [DecidableEq T]

/-- **Sandwiched Rényi relative entropy of asymmetry (Eq. (10))**:
`Γ_α(ρ) = ⨅_{σ : Δ(σ) = σ} D̃_α(ρ ‖ σ)` (in `ENNReal`). -/
def renyiAsymmetry (α : ℝ) (spec : HamiltonianSpec dA E) (ρ : MState dA) : ENNReal :=
  ⨅ (σ : {σ : MState dA // dephase spec σ = σ}), SandwichedRelRentropy α ρ σ.1

/-- **Exact controlled-unitary identity (Appendix C Eqs. (C3)–(C4))**:
For EVERY `α > 0`, arbitrary time distribution `p`, and EVERY time-invariant state `σ = Δ(σ)`,
`D̃_α(κ_{TA} ‖ κ_T ⊗ σ) = D̃_α(ρ ‖ σ)`. -/
theorem sandwichedRelRentropy_clockState_eq {α : ℝ} (hα : 0 < α)
    (spec : HamiltonianSpec dA E) (times : T → ℝ) (p : ProbDistribution T)
    (ρ : MState dA) {σ : MState dA} (hσ : dephase spec σ = σ) :
    SandwichedRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ) =
      SandwichedRelRentropy α ρ σ := by
  calc
    SandwichedRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ)
        = SandwichedRelRentropy α
            ((MState.ofClassical p ⊗ᴹ ρ).uConj (controlledTimeUnitary spec times))
            ((MState.ofClassical p ⊗ᴹ σ).uConj (controlledTimeUnitary spec times)) := by
          have h := clockState_of_dephase_eq spec times p hσ
          dsimp only [clockState] at h ⊢
          rw [h]
    _ = SandwichedRelRentropy α (MState.ofClassical p ⊗ᴹ ρ) (MState.ofClassical p ⊗ᴹ σ) :=
          sandwichedRenyiEntropy_conj_unitary hα _ _ (controlledTimeUnitary spec times)
    _ = SandwichedRelRentropy α (MState.ofClassical p) (MState.ofClassical p) +
          SandwichedRelRentropy α ρ σ :=
          sandwichedRelRentropy_additive α _ _ _ _
    _ = SandwichedRelRentropy α ρ σ := by
          rw [sandwichedRelRentropy_self hα, zero_add]

/-- **Main Theorem 1 (Eq. (10) & Appendix C Eqs. (C1)–(C7)) — Non-uniform Sandwiched
Rényi Energy-Time Uncertainty Relation**:
For EVERY `α > 0`, arbitrary finite time set `T` with distribution `p`, Hamiltonian `spec`, and
arbitrary quantum state `ρ : MState dA`:
`⨅ σ, D̃_α(κ_{TA} ‖ κ_T ⊗ σ) ≤ renyiAsymmetry α spec ρ`. -/
theorem renyi_energy_time_uncertainty_nonuniform {α : ℝ} (hα : 0 < α)
    (spec : HamiltonianSpec dA E) (times : T → ℝ) (p : ProbDistribution T) (ρ : MState dA) :
    (⨅ σ : MState dA,
        SandwichedRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ)) ≤
      renyiAsymmetry α spec ρ := by
  refine le_iInf fun σ => ?_
  calc
    (⨅ σ' : MState dA,
        SandwichedRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ'))
        ≤ SandwichedRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ.1) :=
          iInf_le (fun σ' : MState dA =>
            SandwichedRelRentropy α (clockState spec times p ρ) (MState.ofClassical p ⊗ᴹ σ')) σ.1
    _ = SandwichedRelRentropy α ρ σ.1 := sandwichedRelRentropy_clockState_eq hα spec times p ρ σ.2

/-- **Uniform-time Sandwiched Rényi Energy-Time Uncertainty Relation (Eq. (10))**:
With `κ_T = π_T = MState.uniform`,
`⨅ σ, D̃_α(κ_{TA} ‖ π_T ⊗ σ) ≤ renyiAsymmetry α spec ρ` for every `α > 0`. -/
theorem renyi_energy_time_uncertainty_uniform [Nonempty T] {α : ℝ} (hα : 0 < α)
    (spec : HamiltonianSpec dA E) (times : T → ℝ) (ρ : MState dA) :
    (⨅ σ : MState dA,
        SandwichedRelRentropy α
          (clockState spec times ProbDistribution.uniform ρ)
          (MState.uniform ⊗ᴹ σ)) ≤
      renyiAsymmetry α spec ρ :=
  renyi_energy_time_uncertainty_nonuniform hα spec times ProbDistribution.uniform ρ

/-- Explicit `ℝ`-valued form of Eq. (10) when `renyiAsymmetry α spec ρ ≠ ⊤`:
defining `S_α(T|A)_κ := Real.log |T| - (⨅ σ, D̃_α(κ_{TA} ‖ π_T ⊗ σ)).toReal`,
we obtain `Real.log |T| ≤ S_α(T|A)_κ + (renyiAsymmetry α spec ρ).toReal`. -/
theorem renyi_energy_time_uncertainty_real [Nonempty T] {α : ℝ} (hα : 0 < α)
    (spec : HamiltonianSpec dA E) (times : T → ℝ) (ρ : MState dA)
    (hfin : renyiAsymmetry α spec ρ ≠ ⊤) :
    let dInf := (⨅ σ : MState dA,
      SandwichedRelRentropy α
        (clockState spec times ProbDistribution.uniform ρ)
        (MState.uniform ⊗ᴹ σ)).toReal
    let sAlphaTA := Real.log (Fintype.card T : ℝ) - dInf
    Real.log (Fintype.card T : ℝ) ≤ sAlphaTA + (renyiAsymmetry α spec ρ).toReal := by
  intro dInf sAlphaTA
  have hle :
      (⨅ σ : MState dA,
        SandwichedRelRentropy α
          (clockState spec times ProbDistribution.uniform ρ)
          (MState.uniform ⊗ᴹ σ)) ≤
        renyiAsymmetry α spec ρ :=
    renyi_energy_time_uncertainty_uniform hα spec times ρ
  have hreal : dInf ≤ (renyiAsymmetry α spec ρ).toReal :=
    ENNReal.toReal_mono hfin hle
  dsimp only [sAlphaTA]
  linarith

end RenyiAsymmetryUR

section VonNeumannExactIdentityAndSaturation

variable {dA E T : Type}
variable [Fintype dA] [DecidableEq dA]
variable [Fintype E] [DecidableEq E]
variable [Fintype T] [DecidableEq T]

/-- **Relative entropy of asymmetry (Eq. (11))**: `Γ_H(ρ) = Sᵥₙ(Δ(ρ)) - Sᵥₙ(ρ)`. -/
def relEntAsymmetry (spec : HamiltonianSpec dA E) (ρ : MState dA) : ℝ :=
  Sᵥₙ (dephase spec ρ) - Sᵥₙ ρ

/-- Unitary invariance of `Sᵥₙ`: `Sᵥₙ(ρ.uConj U) = Sᵥₙ(ρ)`. -/
@[simp]
theorem Sᵥₙ_uConj (ρ : MState dA) (U : 𝐔[dA]) : Sᵥₙ (ρ.uConj U) = Sᵥₙ ρ := by
  simp [Sᵥₙ]

/-- Additivity of `Sᵥₙ` on product states: `Sᵥₙ(ρ₁ ⊗ᴹ ρ₂) = Sᵥₙ ρ₁ + Sᵥₙ ρ₂`. -/
theorem Sᵥₙ_prod {d₁ d₂ : Type} [Fintype d₁] [DecidableEq d₁] [Fintype d₂] [DecidableEq d₂]
    (ρ₁ : MState d₁) (ρ₂ : MState d₂) :
    Sᵥₙ (ρ₁ ⊗ᴹ ρ₂) = Sᵥₙ ρ₁ + Sᵥₙ ρ₂ := by
  have hMI := qMutualInfo_as_qRelativeEnt (ρ₁ ⊗ᴹ ρ₂)
  have htr : (ρ₁ ⊗ᴹ ρ₂).traceRight = ρ₁ ∧ (ρ₁ ⊗ᴹ ρ₂).traceLeft = ρ₂ :=
    ⟨MState.traceRight_prod_eq ρ₁ ρ₂, MState.traceLeft_prod_eq ρ₁ ρ₂⟩
  rw [htr.1, htr.2, qRelEntropy_self] at hMI
  have h0 : qMutualInfo (ρ₁ ⊗ᴹ ρ₂) = 0 := by
    have := congrArg EReal.toReal hMI
    simpa using this
  simp only [qMutualInfo, htr.1, htr.2] at h0
  linarith

/-- Von Neumann entropy of the clock history state `κ_{TA}` equals `S(T)_κ + S(ρ)`. -/
theorem Sᵥₙ_clockState (spec : HamiltonianSpec dA E) (times : T → ℝ)
    (p : ProbDistribution T) (ρ : MState dA) :
    Sᵥₙ (clockState spec times p ρ) = Sᵥₙ (MState.ofClassical p) + Sᵥₙ ρ := by
  rw [clockState, Sᵥₙ_uConj, Sᵥₙ_prod]

/-- Support inclusion for energy dephasing: `ker(Δ(ρ)) ≤ ker(ρ)`. -/
theorem ker_dephase_le (spec : HamiltonianSpec dA E) (ρ : MState dA) :
    (dephase spec ρ).M.ker ≤ ρ.M.ker := by
  intro v hv
  rw [HermitianMat.mem_ker_iff_mulVec_zero] at hv ⊢
  have hpsd_dot := (Matrix.posSemidef_iff_dotProduct_mulVec.mp ρ.psd).2
  have hinner0 : star v.ofLp ⬝ᵥ ((dephase spec ρ).m *ᵥ v.ofLp) = 0 := by
    have hv' : (dephase spec ρ).m *ᵥ v.ofLp = 0 := hv
    simp [hv']
  rw [dephase_m, Matrix.sum_mulVec, dotProduct_sum] at hinner0
  have hnonneg : ∀ e : E,
      0 ≤ (star ((spec.proj e).mat *ᵥ v.ofLp) ⬝ᵥ (ρ.m *ᵥ ((spec.proj e).mat *ᵥ v.ofLp))).re := by
    intro e
    exact (RCLike.nonneg_iff.mp (hpsd_dot ((spec.proj e).mat *ᵥ v.ofLp))).1
  have hterm : ∀ e : E,
      star v.ofLp ⬝ᵥ (((spec.proj e).mat * ρ.m * (spec.proj e).mat) *ᵥ v.ofLp) =
        star ((spec.proj e).mat *ᵥ v.ofLp) ⬝ᵥ (ρ.m *ᵥ ((spec.proj e).mat *ᵥ v.ofLp)) := by
    intro e
    have hstar : star ((spec.proj e).mat *ᵥ v.ofLp) = star v.ofLp ᵥ* (spec.proj e).mat := by
      rw [Matrix.star_mulVec, (spec.proj e).H]
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_mulVec, hstar]
  have hre0 :
      ∑ e : E, (star ((spec.proj e).mat *ᵥ v.ofLp) ⬝ᵥ (ρ.m *ᵥ ((spec.proj e).mat *ᵥ v.ofLp))).re = 0 := by
    have := congrArg Complex.re hinner0
    simpa [hterm] using this
  have heach0 : ∀ e : E,
      (star ((spec.proj e).mat *ᵥ v.ofLp) ⬝ᵥ (ρ.m *ᵥ ((spec.proj e).mat *ᵥ v.ofLp))).re = 0 := fun e =>
    (Finset.sum_eq_zero_iff_of_nonneg (fun e' _ => hnonneg e')).mp hre0 e (Finset.mem_univ e)
  have hmul0 : ∀ e : E, ρ.m *ᵥ ((spec.proj e).mat *ᵥ v.ofLp) = 0 := by
    intro e
    have hpsd_e := hpsd_dot ((spec.proj e).mat *ᵥ v.ofLp)
    have hcz : star ((spec.proj e).mat *ᵥ v.ofLp) ⬝ᵥ (ρ.m *ᵥ ((spec.proj e).mat *ᵥ v.ofLp)) = 0 := by
      apply Complex.ext
      · exact heach0 e
      · exact (RCLike.nonneg_iff.mp hpsd_e).2
    exact (ρ.psd.dotProduct_mulVec_zero_iff).mp hcz
  change ρ.m *ᵥ v.ofLp = 0
  calc
    ρ.m *ᵥ v.ofLp = ρ.m *ᵥ ((1 : Matrix dA dA ℂ) *ᵥ v.ofLp) := by rw [Matrix.one_mulVec]
    _ = ρ.m *ᵥ ((∑ e : E, (spec.proj e).mat) *ᵥ v.ofLp) := by rw [spec.proj_sum_mat]
    _ = ∑ e : E, ρ.m *ᵥ ((spec.proj e).mat *ᵥ v.ofLp) := by
          rw [Matrix.sum_mulVec, Matrix.mulVec_sum]
    _ = 0 := Finset.sum_eq_zero fun e _ => hmul0 e

/-- If a Hermitian matrix `A` commutes with every projector `Π_e`, then for every state `ρ`,
`⟪ρ.M, A⟫ = ⟪(dephase spec ρ).M, A⟫`. -/
lemma inner_eq_inner_dephase_of_commute (spec : HamiltonianSpec dA E)
    (ρ : MState dA) (A : HermitianMat dA ℂ)
    (hcomm : ∀ e : E, Commute A.mat (spec.proj e).mat) :
    ⟪ρ.M, A⟫ = ⟪(dephase spec ρ).M, A⟫ := by
  rw [HermitianMat.inner_eq_re_trace, HermitianMat.inner_eq_re_trace]
  congr 1
  rw [MState.mat_M, MState.mat_M, dephase_m, Matrix.sum_mul, Matrix.trace_sum]
  have hterm :
      ∀ e : E,
        ((spec.proj e).mat * ρ.m * (spec.proj e).mat * A.mat).trace =
          (ρ.m * ((spec.proj e).mat * A.mat)).trace := by
    intro e
    calc
      ((spec.proj e).mat * ρ.m * (spec.proj e).mat * A.mat).trace
          = ((spec.proj e).mat * ρ.m * (A.mat * (spec.proj e).mat)).trace := by
            rw [Matrix.mul_assoc, ← (hcomm e).eq, Matrix.mul_assoc]
      _ = (((spec.proj e).mat * (spec.proj e).mat) * (ρ.m * A.mat)).trace := by
            rw [← Matrix.mul_assoc, Matrix.trace_mul_comm ((spec.proj e).mat * ρ.m * A.mat) (spec.proj e).mat]
            simp [Matrix.mul_assoc]
      _ = ((spec.proj e).mat * (ρ.m * A.mat)).trace := by
            rw [spec.proj_sq]
      _ = (ρ.m * (A.mat * (spec.proj e).mat)).trace := by
            rw [Matrix.trace_mul_comm]
            simp [Matrix.mul_assoc]
      _ = (ρ.m * ((spec.proj e).mat * A.mat)).trace := by
            rw [(hcomm e).eq]
  simp_rw [hterm, ← Matrix.trace_sum, ← Matrix.mul_sum, ← Matrix.sum_mul,
    spec.proj_sum_mat, Matrix.one_mul]

/-- If a Hermitian matrix `B` commutes with `P`, then `B.cfc f` commutes with `P` for every
`f : ℝ → ℝ`. -/
lemma cfc_commute_of_commute {B : HermitianMat dA ℂ} {P : Matrix dA dA ℂ}
    (hcomm : Commute B.mat P) (f : ℝ → ℝ) :
    Commute (B.cfc f).mat P := by
  change Commute (cfc (R := ℝ) f B.mat) P
  exact Commute.cfc_real hcomm f

/-- **Pinching Relative-Entropy Identity (Eq. (11))**:
For every state `ρ : MState dA`,
`qRelativeEnt ρ (dephase spec ρ) ≠ ⊤` and
`(qRelativeEnt ρ (dephase spec ρ)).toReal = Sᵥₙ(Δ(ρ)) - Sᵥₙ(ρ)`. -/
theorem qRelativeEnt_dephase_eq_sub_Sᵥₙ (spec : HamiltonianSpec dA E) (ρ : MState dA) :
    qRelativeEnt ρ (dephase spec ρ) ≠ ⊤ ∧
    (qRelativeEnt ρ (dephase spec ρ)).toReal = relEntAsymmetry spec ρ := by
  have hker : (dephase spec ρ).M.ker ≤ ρ.M.ker := ker_dephase_le spec ρ
  have hfin : qRelativeEnt ρ (dephase spec ρ) ≠ ⊤ := qRelativeEnt_ne_top_iff.mpr hker
  refine ⟨hfin, ?_⟩
  have h1 := qRelativeEnt_ker hker
  have hcomm_log : ∀ e : E, Commute (dephase spec ρ).M.log.mat (spec.proj e).mat := by
    intro e
    simpa [HermitianMat.log] using
      cfc_commute_of_commute (B := (dephase spec ρ).M) (dephase_commute_proj spec ρ e) Real.log
  have hinner :
      ⟪ρ.M, (dephase spec ρ).M.log⟫ = ⟪(dephase spec ρ).M, (dephase spec ρ).M.log⟫ :=
    inner_eq_inner_dephase_of_commute spec ρ (dephase spec ρ).M.log hcomm_log
  have hEReal : (qRelativeEnt ρ (dephase spec ρ) : EReal) = (relEntAsymmetry spec ρ : EReal) := by
    rw [h1, inner_sub_right, hinner]
    have hS1 : Sᵥₙ ρ = -⟪ρ.M, ρ.M.log⟫ := by
      rw [Sᵥₙ_eq_neg_trace_log, real_inner_comm]
    have hS2 : Sᵥₙ (dephase spec ρ) = -⟪(dephase spec ρ).M, (dephase spec ρ).M.log⟫ := by
      rw [Sᵥₙ_eq_neg_trace_log, real_inner_comm]
    simp only [relEntAsymmetry]
    congr 1
    linarith
  have := congrArg EReal.toReal hEReal
  simpa [ENNReal.toReal_eq_toReal_iff, hfin] using this

/-- **Non-negativity of relative entropy of asymmetry**: `0 ≤ Γ_H(ρ) = Sᵥₙ(Δ(ρ)) - Sᵥₙ(ρ)`. -/
theorem relEntAsymmetry_nonneg (spec : HamiltonianSpec dA E) (ρ : MState dA) :
    0 ≤ relEntAsymmetry spec ρ := by
  rw [← (qRelativeEnt_dephase_eq_sub_Sᵥₙ spec ρ).2]
  exact ENNReal.toReal_nonneg

/-- **Pythagorean Theorem for Energy Dephasing**:
For any state `ρ` and any time-invariant state `σ = Δ(σ)`,
`qRelativeEnt ρ σ = qRelativeEnt ρ (Δ(ρ)) + qRelativeEnt (Δ(ρ)) σ`. -/
theorem qRelativeEnt_pythagorean_dephase (spec : HamiltonianSpec dA E)
    (ρ : MState dA) {σ : MState dA} (hσ : dephase spec σ = σ) :
    qRelativeEnt ρ σ = qRelativeEnt ρ (dephase spec ρ) + qRelativeEnt (dephase spec ρ) σ := by
  have hcomm_σ : ∀ e : E, Commute σ.m (spec.proj e).mat :=
    (dephase_eq_self_iff_commute_proj spec σ).mp hσ
  have hker_iff : σ.M.ker ≤ ρ.M.ker ↔ σ.M.ker ≤ (dephase spec ρ).M.ker := by
    constructor
    · intro hle v hv
      have hσv : σ.m *ᵥ v.ofLp = 0 := (σ.M.mem_ker_iff_mulVec_zero v).mp hv
      have hcomm_v : ∀ e : E, σ.m *ᵥ ((spec.proj e).mat *ᵥ v.ofLp) = 0 := by
        intro e
        rw [Matrix.mulVec_mulVec, (hcomm_σ e).eq, ← Matrix.mulVec_mulVec, hσv, Matrix.mulVec_zero]
      have hρ_proj : ∀ e : E, ρ.m *ᵥ ((spec.proj e).mat *ᵥ v.ofLp) = 0 := by
        intro e
        let w : EuclideanSpace ℂ dA := WithLp.toLp 2 ((spec.proj e).mat *ᵥ v.ofLp)
        have hmem : w ∈ σ.M.ker := (σ.M.mem_ker_iff_mulVec_zero w).mpr (hcomm_v e)
        exact (ρ.M.mem_ker_iff_mulVec_zero w).mp (hle hmem)
      rw [HermitianMat.mem_ker_iff_mulVec_zero, MState.mat_M, dephase_m, Matrix.sum_mulVec]
      refine Finset.sum_eq_zero fun e _ => ?_
      rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hρ_proj e,
        Matrix.mulVec_zero]
    · intro hle
      exact le_trans hle (ker_dephase_le spec ρ)
  by_cases hker : σ.M.ker ≤ (dephase spec ρ).M.ker
  · have hker1 : σ.M.ker ≤ ρ.M.ker := hker_iff.mpr hker
    have hker2 : (dephase spec ρ).M.ker ≤ ρ.M.ker := ker_dephase_le spec ρ
    have hfin1 : qRelativeEnt ρ σ ≠ ⊤ := qRelativeEnt_ne_top_iff.mpr hker1
    have hfin2 : qRelativeEnt ρ (dephase spec ρ) ≠ ⊤ := qRelativeEnt_ne_top_iff.mpr hker2
    have hfin3 : qRelativeEnt (dephase spec ρ) σ ≠ ⊤ := qRelativeEnt_ne_top_iff.mpr hker
    have hcomm_logσ : ∀ e : E, Commute σ.M.log.mat (spec.proj e).mat := fun e => by
      simpa [HermitianMat.log] using cfc_commute_of_commute (B := σ.M) (hcomm_σ e) Real.log
    have hcomm_logΔ : ∀ e : E, Commute (dephase spec ρ).M.log.mat (spec.proj e).mat := fun e => by
      simpa [HermitianMat.log] using
        cfc_commute_of_commute (B := (dephase spec ρ).M) (dephase_commute_proj spec ρ e) Real.log
    have hσ_eq : ⟪ρ.M, σ.M.log⟫ = ⟪(dephase spec ρ).M, σ.M.log⟫ :=
      inner_eq_inner_dephase_of_commute spec ρ σ.M.log hcomm_logσ
    have hΔ_eq : ⟪ρ.M, (dephase spec ρ).M.log⟫ = ⟪(dephase spec ρ).M, (dephase spec ρ).M.log⟫ :=
      inner_eq_inner_dephase_of_commute spec ρ (dephase spec ρ).M.log hcomm_logΔ
    have h1 := qRelativeEnt_ker hker1
    have h2 := qRelativeEnt_ker hker2
    have h3 := qRelativeEnt_ker hker
    have hreal : (qRelativeEnt ρ σ).toReal =
        (qRelativeEnt ρ (dephase spec ρ)).toReal + (qRelativeEnt (dephase spec ρ) σ).toReal := by
      have hr1 : (qRelativeEnt ρ σ).toReal = ⟪ρ.M, ρ.M.log - σ.M.log⟫ := by
        simpa [hfin1] using congrArg EReal.toReal h1
      have hr2 : (qRelativeEnt ρ (dephase spec ρ)).toReal =
          ⟪ρ.M, ρ.M.log - (dephase spec ρ).M.log⟫ := by
        simpa [hfin2] using congrArg EReal.toReal h2
      have hr3 : (qRelativeEnt (dephase spec ρ) σ).toReal =
          ⟪(dephase spec ρ).M, (dephase spec ρ).M.log - σ.M.log⟫ := by
        simpa [hfin3] using congrArg EReal.toReal h3
      rw [hr1, hr2, hr3, inner_sub_right, inner_sub_right, inner_sub_right, hσ_eq, hΔ_eq]
      ring
    rw [← ENNReal.ofReal_toReal hfin1, ← ENNReal.ofReal_toReal hfin2,
      ← ENNReal.ofReal_toReal hfin3,
      ← ENNReal.ofReal_add ENNReal.toReal_nonneg ENNReal.toReal_nonneg, hreal]
  · have htop1 : qRelativeEnt ρ σ = ⊤ := qRelativeEnt_eq_top_iff.mpr (mt hker_iff.mp hker)
    have htop3 : qRelativeEnt (dephase spec ρ) σ = ⊤ := qRelativeEnt_eq_top_iff.mpr hker
    rw [htop1, htop3, add_top]

/-- **Variational Relative Entropy of Asymmetry Identity (Eq. (11))**:
`⨅_{σ : Δ(σ) = σ} 𝐃(ρ ‖ σ) = 𝐃(ρ ‖ Δ(ρ))` (achieved at `σ = Δ(ρ)`). -/
theorem renyiAsymmetry_one_eq_qRelativeEnt_dephase (spec : HamiltonianSpec dA E) (ρ : MState dA) :
    renyiAsymmetry 1 spec ρ = qRelativeEnt ρ (dephase spec ρ) := by
  apply le_antisymm
  · exact iInf_le (fun σ : {σ : MState dA // dephase spec σ = σ} => SandwichedRelRentropy 1 ρ σ.1)
      ⟨dephase spec ρ, dephase_idem spec ρ⟩
  · refine le_iInf fun σ => ?_
    change qRelativeEnt ρ (dephase spec ρ) ≤ qRelativeEnt ρ σ.1
    rw [qRelativeEnt_pythagorean_dephase spec ρ σ.2]
    exact le_self_add

/-- **Main Theorem 2 (Appendix E Eq. (E10)) — Exact Non-Uniform Von Neumann Energy-Time Identity**:
For EVERY state `ρ : MState dA`, arbitrary finite time set `T` with times `times : T → ℝ`,
and arbitrary probability distribution `p : ProbDistribution T`:
`S(T|A)_κ + Γ_H(ρ) = S(T)_κ + (𝐃(κ_A ‖ Δ(ρ))).toReal`. -/
theorem vonNeumann_energy_time_exact_identity (spec : HamiltonianSpec dA E) (times : T → ℝ)
    (p : ProbDistribution T) (ρ : MState dA) :
    qConditionalEnt (clockState spec times p ρ) + relEntAsymmetry spec ρ =
      Sᵥₙ (MState.ofClassical p) +
        (qRelativeEnt (clockState spec times p ρ).traceLeft (dephase spec ρ)).toReal := by
  have hS_κ : Sᵥₙ (clockState spec times p ρ) = Sᵥₙ (MState.ofClassical p) + Sᵥₙ ρ :=
    Sᵥₙ_clockState spec times p ρ
  have hΔ_κA : dephase spec (clockState spec times p ρ).traceLeft = dephase spec ρ :=
    dephase_clockState_traceLeft spec times p ρ
  have hD : (qRelativeEnt (clockState spec times p ρ).traceLeft (dephase spec ρ)).toReal =
      Sᵥₙ (dephase spec ρ) - Sᵥₙ (clockState spec times p ρ).traceLeft := by
    have h := (qRelativeEnt_dephase_eq_sub_Sᵥₙ spec (clockState spec times p ρ).traceLeft).2
    simpa [relEntAsymmetry, hΔ_κA] using h
  simp only [qConditionalEnt, relEntAsymmetry, hS_κ, hD]
  ring

/-- **Non-Uniform Von Neumann Energy-Time Uncertainty Relation (Appendix E Eq. (E11))**:
`S(T)_κ ≤ S(T|A)_κ + Γ_H(ρ)`. -/
theorem vonNeumann_energy_time_EUR_nonuniform (spec : HamiltonianSpec dA E) (times : T → ℝ)
    (p : ProbDistribution T) (ρ : MState dA) :
    Sᵥₙ (MState.ofClassical p) ≤
      qConditionalEnt (clockState spec times p ρ) + relEntAsymmetry spec ρ := by
  rw [vonNeumann_energy_time_exact_identity]
  linarith [ENNReal.toReal_nonneg
    (a := qRelativeEnt (clockState spec times p ρ).traceLeft (dephase spec ρ))]

/-- Entropy of the uniform classical state `MState.uniform` on `T` equals `Real.log |T|`. -/
theorem Sᵥₙ_uniform [Nonempty T] :
    Sᵥₙ (MState.uniform (d := T)) = Real.log (Fintype.card T : ℝ) := by
  have hcard : (0 : ℝ) < (Fintype.card T : ℝ) := by exact_mod_cast Fintype.card_pos (α := T)
  have hdiag : (MState.uniform (d := T)).M =
      HermitianMat.diagonal ℂ (fun _ : T => (1 : ℝ) / (Fintype.card T : ℝ)) := by
    simp [MState.uniform, MState.ofClassical, ProbDistribution.uniform]
  rw [Sᵥₙ_eq_trace_cfc_negMulLog, hdiag, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
  simp only [Function.comp_apply, Real.negMulLog, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, Real.log_div one_ne_zero hcard.ne', Real.log_one, zero_sub]
  field_simp [hcard.ne']

/-- **Main Theorem 3 (Eq. (8) & Appendix E Eq. (E13)) — Uniform-Time Von Neumann Energy-Time
Uncertainty Relation**:
`Real.log |T| ≤ S(T|A)_κ + Γ_H(ρ)`. -/
theorem vonNeumann_energy_time_EUR_uniform [Nonempty T] (spec : HamiltonianSpec dA E)
    (times : T → ℝ) (ρ : MState dA) :
    Real.log (Fintype.card T : ℝ) ≤
      qConditionalEnt (clockState spec times ProbDistribution.uniform ρ) +
        relEntAsymmetry spec ρ := by
  have h := vonNeumann_energy_time_EUR_nonuniform spec times ProbDistribution.uniform ρ
  have hu : MState.ofClassical (ProbDistribution.uniform (α := T)) = MState.uniform := rfl
  rw [hu, Sᵥₙ_uniform] at h
  exact h

/-- **Saturation Criterion (Eq. (9) & Appendix E Eq. (E12))**:
Whenever the time-averaged state equals the energy-dephased state (`κ_A = Δ(ρ)`), the
von Neumann energy-time uncertainty relation holds with exact equality:
`S(T|A)_κ + Γ_H(ρ) = S(T)_κ`. -/
theorem vonNeumann_energy_time_saturation_of_eq (spec : HamiltonianSpec dA E) (times : T → ℝ)
    (p : ProbDistribution T) (ρ : MState dA)
    (heq : (clockState spec times p ρ).traceLeft = dephase spec ρ) :
    qConditionalEnt (clockState spec times p ρ) + relEntAsymmetry spec ρ =
      Sᵥₙ (MState.ofClassical p) := by
  rw [vonNeumann_energy_time_exact_identity, heq, qRelEntropy_self]
  simp

/-- **Energy-eigenbasis saturation (Eq. (9) special case `[ρ, H] = 0`)**:
Every energy-incoherent state (`Δ(ρ) = ρ`) saturates the energy-time uncertainty relation
with `Γ_H(ρ) = 0` and `S(T|A)_κ = S(T)_κ`. -/
theorem vonNeumann_energy_time_saturation_of_incoherent (spec : HamiltonianSpec dA E)
    (times : T → ℝ) (p : ProbDistribution T) {ρ : MState dA} (hρ : dephase spec ρ = ρ) :
    relEntAsymmetry spec ρ = 0 ∧
    qConditionalEnt (clockState spec times p ρ) = Sᵥₙ (MState.ofClassical p) ∧
    qConditionalEnt (clockState spec times p ρ) + relEntAsymmetry spec ρ =
      Sᵥₙ (MState.ofClassical p) := by
  have hΓ : relEntAsymmetry spec ρ = 0 := by
    simp [relEntAsymmetry, hρ]
  have hκA : (clockState spec times p ρ).traceLeft = dephase spec ρ := by
    rw [clockState_of_dephase_eq spec times p hρ, MState.traceLeft_prod_eq, hρ]
  have hsat := vonNeumann_energy_time_saturation_of_eq spec times p ρ hκA
  exact ⟨hΓ, by linarith, hsat⟩

/-- **Fourier Phase-Orthogonality Saturation (Eq. (9) second saturation mechanism)**:
If `∑_k p(k) exp(-i (ε_e - ε_{e'}) t_k) = δ_{e, e'}` for all energy levels `e, e' : E`,
then `κ_A = Δ(ρ)` for EVERY state `ρ`, and hence the energy-time uncertainty relation is
saturated for EVERY state `ρ`! -/
theorem vonNeumann_energy_time_saturation_of_fourier_ortho (spec : HamiltonianSpec dA E)
    (times : T → ℝ) (p : ProbDistribution T)
    (hFourier : ∀ e₁ e₂ : E,
      ∑ t : T, ((p t : ℝ) : ℂ) *
        Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (times t : ℂ)) =
        if e₁ = e₂ then 1 else 0)
    (ρ : MState dA) :
    (clockState spec times p ρ).traceLeft = dephase spec ρ ∧
    qConditionalEnt (clockState spec times p ρ) + relEntAsymmetry spec ρ =
      Sᵥₙ (MState.ofClassical p) := by
  have hκA : (clockState spec times p ρ).traceLeft = dephase spec ρ := by
    apply MState.ext_m
    rw [clockState_traceLeft_m, dephase_m]
    have hexpand : ∀ t : T,
        (ρ.uConj (timeUnitary spec (times t))).m =
          ∑ e₁ : E, ∑ e₂ : E,
            Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (times t : ℂ)) •
              ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) := by
      intro t
      change (timeUnitary spec (times t)).val * ρ.m * (timeUnitary spec (times t)).valᴴ = _
      rw [timeUnitary_val, timeEvolutionMat_conjTranspose]
      dsimp only [timeEvolutionMat]
      rw [Matrix.sum_mul, Matrix.sum_mul]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_sum, Finset.smul_sum]
      refine Finset.sum_congr rfl fun e₂ _ => ?_
      rw [Matrix.mul_smul, smul_smul, ← Complex.exp_add]
      congr 1
      congr 1
      push_cast
      ring
    simp_rw [hexpand, Finset.smul_sum, smul_smul]
    rw [Finset.sum_comm]
    have hswap2 :
        ∑ e₁ : E, ∑ t : T, ∑ e₂ : E,
          (((p t : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (times t : ℂ))) •
            ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) =
        ∑ e₁ : E, ∑ e₂ : E,
          (∑ t : T, ((p t : ℝ) : ℂ) *
            Complex.exp (-Complex.I * ((spec.energy e₁ - spec.energy e₂ : ℝ) : ℂ) * (times t : ℂ))) •
            ((spec.proj e₁).mat * ρ.m * (spec.proj e₂).mat) := by
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun e₂ _ => by rw [← Finset.sum_smul]
    rw [hswap2]
    refine Finset.sum_congr rfl fun e₁ _ => ?_
    simp_rw [hFourier e₁]
    rw [Finset.sum_eq_single e₁]
    · simp
    · intro e₂ _ hne; simp [hne.symm]
    · intro hmem; exact absurd (Finset.mem_univ e₁) hmem
  exact ⟨hκA, vonNeumann_energy_time_saturation_of_eq spec times p ρ hκA⟩

end VonNeumannExactIdentityAndSaturation

section MemorySplittingAndSpeedLimits

variable {dA dR dR1 dR2 E T : Type}
variable [Fintype dA] [DecidableEq dA]
variable [Fintype dR] [DecidableEq dR]
variable [Fintype dR1] [DecidableEq dR1]
variable [Fintype dR2] [DecidableEq dR2]
variable [Fintype E] [DecidableEq E]
variable [Fintype T] [DecidableEq T]

/-- Tensor extension of a Hamiltonian spectral decomposition `H_A` on `A` to `H_{A R₁} = H_A ⊗ I_{R₁}`
on `dA × dR1` (Appendix D, Eq. (7) / (D2)). -/
def HamiltonianSpec.extendRight (spec : HamiltonianSpec dA E) :
    HamiltonianSpec (dA × dR1) E where
  proj e := spec.proj e ⊗ₖ (1 : HermitianMat dR1 ℂ)
  energy := spec.energy
  energy_inj := spec.energy_inj
  proj_mul e₁ e₂ := by
    simp only [HermitianMat.kronecker_mat, HermitianMat.mat_one, ← Matrix.mul_kronecker_mul,
      mul_one, spec.proj_mul]
    split_ifs <;> simp
  proj_sum := by
    ext1
    rw [HermitianMat.mat_finset_sum]
    ext ⟨a₁, r₁⟩ ⟨a₂, r₂⟩
    simp only [Matrix.sum_apply, HermitianMat.kronecker_mat, HermitianMat.mat_one,
      Matrix.kroneckerMap_apply, ← Finset.sum_mul, Matrix.one_apply]
    have hsum : ∑ e : E, (spec.proj e).mat a₁ a₂ = (1 : Matrix dA dA ℂ) a₁ a₂ := by
      have := congr_fun (congr_fun spec.proj_sum_mat a₁) a₂
      simpa [Matrix.sum_apply] using this
    rw [hsum, Matrix.one_apply]
    by_cases ha : a₁ = a₂ <;> by_cases hr : r₁ = r₂ <;> simp [ha, hr]

/-- **Memory-Splitting Energy-Time Uncertainty Relation (Eq. (7) & Appendix D Eq. (D2))**:
Splitting the quantum memory into `R₁` (helping reduce time uncertainty `S(T | A R₁)_κ`) and
`R₂` (helping reduce energy uncertainty via `S(E | R₂)_ω ≥ Γ_{H_A ⊗ I_{R₁}}(ρ_{A R₁})`),
we obtain `Real.log |T| ≤ S(T | A R₁)_κ + S(E | R₂)_ω`. -/
theorem memory_splitting_energy_time_EUR [Nonempty T] (spec : HamiltonianSpec dA E)
    (times : T → ℝ) (ρAR1 : MState (dA × dR1)) (ωER2 : MState (E × dR2))
    (hEnergyBound : relEntAsymmetry (spec.extendRight (dR1 := dR1)) ρAR1 ≤ qConditionalEnt ωER2) :
    Real.log (Fintype.card T : ℝ) ≤
      qConditionalEnt (clockState (spec.extendRight (dR1 := dR1)) times ProbDistribution.uniform ρAR1) +
        qConditionalEnt ωER2 := by
  have h := vonNeumann_energy_time_EUR_uniform (spec.extendRight (dR1 := dR1)) times ρAR1
  linarith

/-- **Quantum-Memory Energy-Time Uncertainty Relation (Eq. (8))**:
Whenever `ω_{ER}` satisfies `Γ_H(ρ_A) ≤ S(E|R)_ω` (which holds with equality for pure `ρ_{AR}`
by Appendix F Proposition 1 and by data processing for all mixed `ρ_{AR}`),
`Real.log |T| ≤ S(T|A)_κ + S(E|R)_ω`. -/
theorem quantum_memory_energy_time_EUR [Nonempty T] (spec : HamiltonianSpec dA E)
    (times : T → ℝ) (ρA : MState dA) (ωER : MState (E × dR))
    (hEnergyBound : relEntAsymmetry spec ρA ≤ qConditionalEnt ωER) :
    Real.log (Fintype.card T : ℝ) ≤
      qConditionalEnt (clockState spec times ProbDistribution.uniform ρA) +
        qConditionalEnt ωER := by
  have h := vonNeumann_energy_time_EUR_uniform spec times ρA
  linarith

/-- **Appendix A Multi-Time Quantum Speed Limit (Eqs. (A1)–(A3))**:
If the `K = |T|` uniformly sampled time-evolved states `{U(t_k) ρ U(t_k)†}_{k ∈ T}` are
perfectly distinguishable (`S(T|A)_κ = 0`), then `Γ_H(ρ) ≥ Real.log |T|`. -/
theorem multi_time_speed_limit_of_zero_time_uncertainty [Nonempty T]
    (spec : HamiltonianSpec dA E) (times : T → ℝ) (ρ : MState dA)
    (hZero : qConditionalEnt (clockState spec times ProbDistribution.uniform ρ) = 0) :
    Real.log (Fintype.card T : ℝ) ≤ relEntAsymmetry spec ρ := by
  have h := vonNeumann_energy_time_EUR_uniform spec times ρ
  linarith

/-- **Appendix A Orthogonalization Impossibility Corollary (Eq. (A2), `|T| = 2`)**:
If `Γ_H(ρ) < Real.log 2` (less than 1 bit of energy asymmetry), then for EVERY two-time set
`times : Fin 2 → ℝ`, the clock conditional entropy `S(T|A)_κ` is strictly positive
(`0 < S(T|A)_κ`), so `ρ` can NEVER evolve to a perfectly distinguishable orthogonal state. -/
theorem no_orthogonalization_below_one_bit (spec : HamiltonianSpec dA E)
    (times : Fin 2 → ℝ) (ρ : MState dA) (hLt : relEntAsymmetry spec ρ < Real.log 2) :
    0 < qConditionalEnt (clockState spec times ProbDistribution.uniform ρ) := by
  have h := vonNeumann_energy_time_EUR_uniform spec times ρ
  simp only [Fintype.card_fin, Nat.cast_ofNat] at h
  linarith

end MemorySplittingAndSpeedLimits

section SpinHalfExample

/-- Eigenbasis spectral decomposition of the spin-1/2 Hamiltonian `H = κ σ_z = κ |0⟩⟨0| - κ |1⟩⟨1|`
(main text, Fig. 2 example, for `κ ≠ 0`). -/
def spinHalfSpec (κ : ℝ) (hκ : κ ≠ 0) : HamiltonianSpec (Fin 2) (Fin 2) where
  proj e := HermitianMat.diagonal ℂ (fun i : Fin 2 => if i = e then (1 : ℝ) else 0)
  energy e := if e = 0 then κ else -κ
  energy_inj := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp at h ⊢
    · exact absurd (by linarith : κ = 0) hκ
    · exact absurd (by linarith : κ = 0) hκ
  proj_mul e₁ e₂ := by
    ext i j
    change (Matrix.diagonal (fun k : Fin 2 => (((if k = e₁ then (1 : ℝ) else 0) : ℝ) : ℂ)) *
      Matrix.diagonal (fun k : Fin 2 => (((if k = e₂ then (1 : ℝ) else 0) : ℝ) : ℂ))) i j =
      (if e₁ = e₂ then
        Matrix.diagonal (fun k : Fin 2 => (((if k = e₁ then (1 : ℝ) else 0) : ℝ) : ℂ))
      else 0) i j
    fin_cases e₁ <;> fin_cases e₂ <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two]
  proj_sum := by
    ext1
    rw [HermitianMat.mat_finset_sum]
    ext i j
    change (∑ e : Fin 2, Matrix.diagonal (fun k : Fin 2 => (((if k = e then (1 : ℝ) else 0) : ℝ) : ℂ))) i j =
      (1 : Matrix (Fin 2) (Fin 2) ℂ) i j
    fin_cases i <;> fin_cases j <;>
      simp [Fin.sum_univ_two]

/-- Pure qubit state `|ψ(θ)⟩ = cos(θ/2)|0⟩ + sin(θ/2)|1⟩` at Bloch polar angle `θ`. -/
def spinHalfKet (θ : ℝ) : Ket (Fin 2) :=
  ⟨fun i => if i = 0 then (Real.cos (θ / 2) : ℂ) else (Real.sin (θ / 2) : ℂ), by
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact Real.cos_sq_add_sin_sq (θ / 2)⟩

/-- Pure qubit density matrix `ρ(θ) = |ψ(θ)⟩⟨ψ(θ)|`. -/
def spinHalfState (θ : ℝ) : MState (Fin 2) :=
  MState.pure (spinHalfKet θ)

/-- Dephasing `ρ(θ)` in the `σ_z` energy basis yields the classical diagonal state
`cos²(θ/2) |0⟩⟨0| + sin²(θ/2) |1⟩⟨1|`. -/
theorem dephase_spinHalfState (κ : ℝ) (hκ : κ ≠ 0) (θ : ℝ) :
    (dephase (spinHalfSpec κ hκ) (spinHalfState θ)).M =
      HermitianMat.diagonal ℂ (fun i : Fin 2 =>
        if i = 0 then Real.cos (θ / 2) ^ 2 else Real.sin (θ / 2) ^ 2) := by
  ext1
  rw [MState.mat_M, dephase_m]
  ext i j
  change (∑ e : Fin 2,
      Matrix.diagonal (fun k : Fin 2 => (((if k = e then (1 : ℝ) else 0) : ℝ) : ℂ)) *
        (spinHalfState θ).m *
        Matrix.diagonal (fun k : Fin 2 => (((if k = e then (1 : ℝ) else 0) : ℝ) : ℂ))) i j =
      Matrix.diagonal (fun k : Fin 2 =>
        (((if k = 0 then Real.cos (θ / 2) ^ 2 else Real.sin (θ / 2) ^ 2) : ℝ) : ℂ)) i j
  have hpure : ∀ a b : Fin 2, (spinHalfState θ).m a b =
      (spinHalfKet θ) a * star ((spinHalfKet θ) b) := fun _ _ => rfl
  have hket0 : (spinHalfKet θ) 0 = (Real.cos (θ / 2) : ℂ) := rfl
  have hket1 : (spinHalfKet θ) 1 = (Real.sin (θ / 2) : ℂ) := rfl
  fin_cases i <;> fin_cases j <;>
    simp [Fin.sum_univ_two, Matrix.mul_apply, hpure, hket0, hket1, sq,
      -Complex.ofReal_cos, -Complex.ofReal_sin]

/-- Exact energy asymmetry of the spin-1/2 state `|ψ(θ)⟩`:
`Γ_{κ σ_z}(|ψ(θ)⟩) = -cos²(θ/2) log(cos²(θ/2)) - sin²(θ/2) log(sin²(θ/2))`,
vanishing at `θ = 0` and `θ = π` and attaining `log 2` at `θ = π / 2`. -/
theorem spinHalf_relEntAsymmetry (κ : ℝ) (hκ : κ ≠ 0) (θ : ℝ) :
    relEntAsymmetry (spinHalfSpec κ hκ) (spinHalfState θ) =
      -(Real.cos (θ / 2) ^ 2 * Real.log (Real.cos (θ / 2) ^ 2)) -
        Real.sin (θ / 2) ^ 2 * Real.log (Real.sin (θ / 2) ^ 2) := by
  have hS0 : Sᵥₙ (spinHalfState θ) = 0 := Sᵥₙ_of_pure_zero (spinHalfKet θ)
  rw [relEntAsymmetry, hS0, sub_zero, Sᵥₙ_eq_trace_cfc_negMulLog,
    dephase_spinHalfState κ hκ θ, HermitianMat.cfc_diagonal, HermitianMat.trace_diagonal]
  simp only [Fin.sum_univ_two, Function.comp_apply, ↓reduceIte, Fin.one_eq_zero_iff,
    OfNat.ofNat_ne_one, Real.negMulLog]
  ring

/-- At `θ = 0` (`|0⟩`, energy eigenstate), the spin-1/2 state saturates the energy-time UR with
`Γ_H = 0` and `S(T|A)_κ = Real.log |T|`. -/
theorem spinHalf_theta_zero_saturates {T : Type} [Fintype T] [DecidableEq T] [Nonempty T]
    (κ : ℝ) (hκ : κ ≠ 0) (times : T → ℝ) :
    relEntAsymmetry (spinHalfSpec κ hκ) (spinHalfState 0) = 0 ∧
    qConditionalEnt (clockState (spinHalfSpec κ hκ) times ProbDistribution.uniform (spinHalfState 0)) =
      Real.log (Fintype.card T : ℝ) := by
  have hdeph : dephase (spinHalfSpec κ hκ) (spinHalfState 0) = spinHalfState 0 := by
    ext1
    rw [dephase_spinHalfState]
    ext1
    ext i j
    change Matrix.diagonal (fun k : Fin 2 =>
        (((if k = 0 then Real.cos (0 / 2) ^ 2 else Real.sin (0 / 2) ^ 2) : ℝ) : ℂ)) i j =
      (spinHalfState 0).m i j
    have hpure : ∀ a b : Fin 2, (spinHalfState 0).m a b =
        (spinHalfKet 0) a * star ((spinHalfKet 0) b) := fun _ _ => rfl
    have hket0 : (spinHalfKet 0) 0 = 1 := by
      change (Real.cos (0 / 2) : ℂ) = 1; simp
    have hket1 : (spinHalfKet 0) 1 = 0 := by
      change (Real.sin (0 / 2) : ℂ) = 0; simp
    fin_cases i <;> fin_cases j <;>
      simp [hpure, hket0, hket1]
  have hsat := vonNeumann_energy_time_saturation_of_incoherent (spinHalfSpec κ hκ) times
    ProbDistribution.uniform hdeph
  have hu : MState.ofClassical (ProbDistribution.uniform (α := T)) = MState.uniform := rfl
  refine ⟨hsat.1, ?_⟩
  rw [hsat.2.1, hu, Sᵥₙ_uniform]

/-- At `θ = π / 2` (`|+⟩`, equatorial superposition), the spin-1/2 state attains maximal energy
asymmetry `Γ_H = Real.log 2` (1 bit). -/
theorem spinHalf_theta_pi_div_two_asymmetry (κ : ℝ) (hκ : κ ≠ 0) :
    relEntAsymmetry (spinHalfSpec κ hκ) (spinHalfState (Real.pi / 2)) = Real.log 2 := by
  rw [spinHalf_relEntAsymmetry]
  have hangle : Real.pi / 2 / 2 = Real.pi / 4 := by ring
  rw [hangle, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 / 2) ^ 2 = (1 : ℝ) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  rw [hsq, Real.log_div one_ne_zero two_ne_zero, Real.log_one]
  ring

end SpinHalfExample

end QatlibQuantumInformation.Papers.TimeEnergyEUR19
