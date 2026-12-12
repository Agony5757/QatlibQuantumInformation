module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Arsinh
public import Mathlib.LinearAlgebra.Matrix.Trace

@[expose] public section

/-!
# Coherent–incoherent correspondence for thermodynamic uncertainty relations (Nishiyama–Hasegawa 2025)

This module formalizes the core mathematical results of
T. Nishiyama and Y. Hasegawa,
*Coherent-incoherent correspondence for thermodynamic uncertainty relations in open quantum systems*,
arXiv:2505.09973v3 (2025):

- **Algebraic consequences of the jump–Hamiltonian commutation condition Eq. (2)**:
  if `H` is Hermitian and `[L_m, H] = ω_m L_m` with `ω_m ∈ ℝ`, then `[H, L_m† L_m] = 0` for every
  jump channel `m`, and `[H, Γ] = 0` for the total decay operator `Γ = (1/2) ∑_m L_m† L_m`.
- **Exact matrix-exponential identities (Appendix A Eq. (7) & Appendix C Eq. (C1))**:
  with `U(t) = exp(-i H t)`, `L_op(t) = exp(-Γ t)`, and `V(t) = exp(-i (H - i Γ) t)`:
  - `U(t)` is unitary (`U(t)† U(t) = 1 = U(t) U(t)†`) and commutes with `L_op(t)`;
  - `V(t) = U(t) L_op(t) = L_op(t) U(t)` (Eq. (C1));
  - `L_m U(t) = e^{-i ω_m t} U(t) L_m` (Eq. (7)).
- **Coherent–incoherent correspondence (CIC) on quantum jump trajectories (Eqs. (8)–(11), (17),
  Appendix C Eqs. (C2)–(C5))**:
  for every finite jump trajectory `ζ = (Δt_0, m_1, Δt_1, …, m_K, Δt_K)`, the coherent Kraus
  operator `K_coh(ζ)` equals `e^{i Φ(ζ)} U(τ) K_inc(ζ)` for an explicit real phase `Φ(ζ)`,
  yielding exact equality of trajectory probabilities `Tr(K_coh ρ₀ K_coh†) = Tr(K_inc ρ₀ K_inc†)`,
  all trajectory observable moments `E[N^r] = E_∅[N^r]`, dynamical activity `A(τ) = A_∅(τ)`,
  jump-channel entropy fluxes `Tr(L_m ρ(t) L_m†) = Tr(L_m ρ_∅(t) L_m†)` under
  `ρ(t) = U(t) ρ_∅(t) U(t)†`, and total entropy production `Σ(τ) = Σ_∅(τ)` (Eq. (17)).
- **Transfer of quantum-correction-free TURs and hyperbolic entropy-production inference bound
  (Eqs. (12)–(14), (24), (26)–(27))**:
  rigorous proof of the hyperbolic implication `Eq. (24) ⇒ Eq. (27)`:
  if `y > 0`, `Σ / 2 = y tanh y`, and `R ≥ 1 / sinh² y` (`R > 0`), then
  `Σ ≥ (2 / √(R + 1)) · arcsinh(1 / √R)`.
- **Three-level degenerate excited-state coherent model (Eqs. (28)–(29))**:
  verification of Eq. (2) for all four jump operators `L₁, L₂, L₃, L₄` with
  `H = ω_E (|e₁⟩⟨e₁| + |e₂⟩⟨e₂|)` and exact decomposition `a = a_d + a_nd` of the steady-state
  dynamical activity (Eq. (29)) into diagonal and coherence-dependent off-diagonal contributions.
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.CoherentTUR25

open scoped BigOperators Matrix
open Complex NormedSpace

section CommutationAndExponentials

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Coherent unitary propagator `U(t) = exp((-i t) • H)` (Sec. Results, p. 2). -/
def unitaryProp (H : Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • H)

/-- Total jump decay operator `Γ = (1/2) ∑_m L_m† L_m`. -/
def decayOp {N : ℕ} (L : Fin N → Matrix d d ℂ) : Matrix d d ℂ :=
  ((1 / 2 : ℂ)) • ∑ m : Fin N, (L m)ᴴ * L m

/-- Incoherent no-jump propagator `L(t) = exp(-t • Γ)` (Appendix B). -/
def noJumpProp {N : ℕ} (L : Fin N → Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  NormedSpace.exp ((-(t : ℂ)) • decayOp L)

/-- Effective non-Hermitian no-jump propagator `V(t) = exp((-i t) • (H - i Γ))` (Appendix C). -/
def effNoJumpProp {N : ℕ} (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) (t : ℝ) : Matrix d d ℂ :=
  NormedSpace.exp ((-Complex.I * (t : ℂ)) • (H - Complex.I • decayOp L))

omit [DecidableEq d] in
/-- **Algebraic consequence of Eq. (2)**:
if `H` is Hermitian and `[L_m, H] = ω_m L_m` (`ω_m ∈ ℝ`), then `[H, L_m† L_m] = 0`. -/
theorem commute_H_LdagL {H Lm : Matrix d d ℂ} (hH : H.IsHermitian) {ω : ℝ}
    (hcomm : Lm * H - H * Lm = (ω : ℂ) • Lm) :
    Commute H (Lmᴴ * Lm) := by
  have hLH : Lm * H = H * Lm + (ω : ℂ) • Lm := eq_add_of_sub_eq' hcomm
  have hLdagH : H * Lmᴴ - Lmᴴ * H = (ω : ℂ) • Lmᴴ := by
    have hconj := congrArg Matrix.conjTranspose hcomm
    rw [Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_smul, hH.eq] at hconj
    simpa [Complex.star_def] using hconj
  have hHLdag : H * Lmᴴ = Lmᴴ * H + (ω : ℂ) • Lmᴴ := eq_add_of_sub_eq' hLdagH
  unfold Commute SemiconjBy
  calc
    H * (Lmᴴ * Lm)
      = (H * Lmᴴ) * Lm := (Matrix.mul_assoc _ _ _).symm
    _ = (Lmᴴ * H + (ω : ℂ) • Lmᴴ) * Lm := by rw [hHLdag]
    _ = Lmᴴ * (H * Lm + (ω : ℂ) • Lm) := by
          rw [Matrix.add_mul, Matrix.mul_add, Matrix.mul_assoc, Matrix.smul_mul, Matrix.mul_smul]
    _ = Lmᴴ * (Lm * H) := by rw [← hLH]
    _ = (Lmᴴ * Lm) * H := (Matrix.mul_assoc _ _ _).symm

omit [DecidableEq d] in
/-- `H` commutes with the total decay operator `Γ = (1/2) ∑_m L_m† L_m` under Eq. (2). -/
theorem commute_H_decayOp {N : ℕ} {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m) :
    Commute H (decayOp L) := by
  unfold decayOp Commute SemiconjBy
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sum, Matrix.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun m _ => commute_H_LdagL hH (hcond m)

/-- Unitarity of `U(t) = exp(-i H t)` for any Hermitian Hamiltonian `H`. -/
theorem unitaryProp_isUnitary {H : Matrix d d ℂ} (hH : H.IsHermitian) (t : ℝ) :
    (unitaryProp H t)ᴴ * unitaryProp H t = 1 ∧ unitaryProp H t * (unitaryProp H t)ᴴ = 1 := by
  unfold unitaryProp
  have hconj : (NormedSpace.exp ((-Complex.I * (t : ℂ)) • H))ᴴ =
      NormedSpace.exp (-((-Complex.I * (t : ℂ)) • H)) := by
    rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, hH.eq]
    congr 1
    ext i j
    simp only [Matrix.smul_apply, Matrix.neg_apply, smul_eq_mul, star_mul', star_neg,
      Complex.star_def, Complex.conj_I, Complex.conj_ofReal]
    ring
  rw [hconj]
  have hcomm : Commute (-((-Complex.I * (t : ℂ)) • H)) ((-Complex.I * (t : ℂ)) • H) :=
    (Commute.refl _).neg_left
  constructor
  · rw [← Matrix.exp_add_of_commute _ _ hcomm, neg_add_cancel, NormedSpace.exp_zero]
  · rw [← Matrix.exp_add_of_commute _ _ hcomm.symm, add_neg_cancel, NormedSpace.exp_zero]

/-- Group law `U(t₁) * U(t₂) = U(t₁ + t₂)` for the coherent propagator. -/
theorem unitaryProp_mul (H : Matrix d d ℂ) (t₁ t₂ : ℝ) :
    unitaryProp H t₁ * unitaryProp H t₂ = unitaryProp H (t₁ + t₂) := by
  unfold unitaryProp
  have hcomm : Commute ((-Complex.I * (t₁ : ℂ)) • H) ((-Complex.I * (t₂ : ℂ)) • H) :=
    ((Commute.refl H).smul_left _).smul_right _
  rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul]
  congr 1
  push_cast
  ring_nf

/-- **Appendix C Eq. (C1)**:
under Eq. (2), `V(t) = U(t) L(t) = L(t) U(t)` and `U(t)` commutes with `L(s)` for all `t, s`. -/
theorem eqC1_effNoJumpProp_factor {N : ℕ} {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m) :
    (∀ t s : ℝ, unitaryProp H t * noJumpProp L s = noJumpProp L s * unitaryProp H t) ∧
      (∀ t : ℝ, effNoJumpProp H L t = unitaryProp H t * noJumpProp L t ∧
        effNoJumpProp H L t = noJumpProp L t * unitaryProp H t) := by
  have hHΓ : Commute H (decayOp L) := commute_H_decayOp hH hcond
  have hcomm_ts : ∀ t s : ℝ,
      Commute ((-Complex.I * (t : ℂ)) • H) ((-(s : ℂ)) • decayOp L) := fun t s =>
    (hHΓ.smul_left _).smul_right _
  have hU_L : ∀ t s : ℝ, unitaryProp H t * noJumpProp L s = noJumpProp L s * unitaryProp H t := by
    intro t s
    unfold unitaryProp noJumpProp
    rw [← Matrix.exp_add_of_commute _ _ (hcomm_ts t s),
      ← Matrix.exp_add_of_commute _ _ (hcomm_ts t s).symm, add_comm]
  refine ⟨hU_L, fun t => ?_⟩
  have hsplit : (-Complex.I * (t : ℂ)) • (H - Complex.I • decayOp L) =
      (-Complex.I * (t : ℂ)) • H + (-(t : ℂ)) • decayOp L := by
    rw [smul_sub, smul_smul]
    have hcoeff : (-Complex.I * (t : ℂ)) * Complex.I = (t : ℂ) := by
      ring_nf; simp [Complex.I_sq]
    rw [hcoeff, sub_eq_add_neg, ← neg_smul]
  unfold effNoJumpProp unitaryProp noJumpProp
  rw [hsplit, Matrix.exp_add_of_commute _ _ (hcomm_ts t t)]
  exact ⟨rfl, hU_L t t⟩

private lemma matrix_exp_smul_one (c : ℂ) :
    (NormedSpace.exp (c • (1 : Matrix d d ℂ)) : Matrix d d ℂ) = (Complex.exp c) • (1 : Matrix d d ℂ) := by
  have hdiag : c • (1 : Matrix d d ℂ) = Matrix.diagonal (fun _ : d => c) := by
    ext i j; by_cases hij : i = j <;> simp [hij]
  rw [hdiag, Matrix.exp_diagonal]
  ext i j
  by_cases hij : i = j
  · subst hij; simp [Complex.exp_eq_exp_ℂ]
  · simp [hij]

/-- **Appendix A Eq. (7) of arXiv:2505.09973v3**:
if `[L_m, H] = ω_m L_m`, then for every `t : ℝ`,
`L_m U(t) = e^{-i ω_m t} U(t) L_m`. -/
theorem eq7_jump_unitary_comm {H Lm : Matrix d d ℂ} {ω : ℝ}
    (hcomm : Lm * H - H * Lm = (ω : ℂ) • Lm) (t : ℝ) :
    Lm * unitaryProp H t = Complex.exp (-Complex.I * (ω : ℂ) * (t : ℂ)) • (unitaryProp H t * Lm) := by
  let A : Matrix d d ℂ := (-Complex.I * (t : ℂ)) • H
  let c : ℂ := -Complex.I * (ω : ℂ) * (t : ℂ)
  have hLH : Lm * H = H * Lm + (ω : ℂ) • Lm := eq_add_of_sub_eq' hcomm
  have hLA : Lm * A = (A + c • (1 : Matrix d d ℂ)) * Lm := by
    simp only [A, c, Matrix.mul_smul, Matrix.add_mul, Matrix.smul_mul, Matrix.one_mul, hLH,
      smul_add, smul_smul]
    congr 1
    congr 1
    ring
  have hpow : ∀ k : ℕ, Lm * A ^ k = (A + c • (1 : Matrix d d ℂ)) ^ k * Lm := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, pow_succ, ← Matrix.mul_assoc, ih, Matrix.mul_assoc, hLA, ← Matrix.mul_assoc]
  have hmul_exp : Lm * NormedSpace.exp A = NormedSpace.exp (A + c • (1 : Matrix d d ℂ)) * Lm := by
    open scoped Matrix.Norms.Operator in
    have h1 : HasSum (fun k : ℕ => Lm * ((k.factorial : ℚ)⁻¹ • A ^ k)) (Lm * NormedSpace.exp A) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) A).mul_left Lm
    open scoped Matrix.Norms.Operator in
    have h2 : HasSum (fun k : ℕ => ((k.factorial : ℚ)⁻¹ • (A + c • (1 : Matrix d d ℂ)) ^ k) * Lm)
        (NormedSpace.exp (A + c • (1 : Matrix d d ℂ)) * Lm) :=
      (NormedSpace.exp_series_hasSum_exp' (𝕂 := ℚ) (A + c • (1 : Matrix d d ℂ))).mul_right Lm
    have hterm : (fun k : ℕ => Lm * ((k.factorial : ℚ)⁻¹ • A ^ k)) =
        (fun k : ℕ => ((k.factorial : ℚ)⁻¹ • (A + c • (1 : Matrix d d ℂ)) ^ k) * Lm) := by
      funext k
      rw [Matrix.mul_smul, Matrix.smul_mul, hpow k]
    rw [hterm] at h1
    exact h1.unique h2
  have hcomm_c : Commute A (c • (1 : Matrix d d ℂ)) :=
    (Commute.one_right A).smul_right c
  unfold unitaryProp
  change Lm * NormedSpace.exp A = Complex.exp c • (NormedSpace.exp A * Lm)
  rw [hmul_exp, Matrix.exp_add_of_commute _ _ hcomm_c, matrix_exp_smul_one, Matrix.mul_smul,
    Matrix.mul_one, Matrix.smul_mul]

end CommutationAndExponentials

section TrajectoryCorrespondence

variable {d : Type} [Fintype d] [DecidableEq d]

/-- Coherent quantum jump trajectory Kraus operator for a finite sequence of `(jumpChannel, dtBefore)`
pairs followed by a final no-jump interval `dtLast` (Appendix C Eq. (C2)). -/
def cohTrajOp {N : ℕ} (H : Matrix d d ℂ) (L : Fin N → Matrix d d ℂ) :
    List (Fin N × ℝ) → ℝ → Matrix d d ℂ
  | [], dtLast => effNoJumpProp H L dtLast
  | (m, dt) :: rest, dtLast =>
      cohTrajOp H L rest dtLast * L m * effNoJumpProp H L dt

/-- Incoherent quantum jump trajectory Kraus operator (`H = 0`, Appendix C Eq. (C3)). -/
def incTrajOp {N : ℕ} (L : Fin N → Matrix d d ℂ) :
    List (Fin N × ℝ) → ℝ → Matrix d d ℂ
  | [], dtLast => noJumpProp L dtLast
  | (m, dt) :: rest, dtLast =>
      incTrajOp L rest dtLast * L m * noJumpProp L dt

/-- Total duration `τ` of a trajectory `(jumps, dtLast)`. -/
def trajDuration {N : ℕ} : List (Fin N × ℝ) → ℝ → ℝ
  | [], dtLast => dtLast
  | (_, dt) :: rest, dtLast => dt + trajDuration rest dtLast

private lemma incTrajOp_mul_unitaryProp {N : ℕ} {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (jumps : List (Fin N × ℝ)) (dtLast s : ℝ) :
    ∃ ψ : ℝ,
      incTrajOp L jumps dtLast * unitaryProp H s =
        Complex.exp (Complex.I * (ψ : ℂ)) • (unitaryProp H s * incTrajOp L jumps dtLast) := by
  have hC1 := eqC1_effNoJumpProp_factor hH hcond
  induction jumps with
  | nil =>
    refine ⟨0, ?_⟩
    simp only [incTrajOp, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_smul]
    exact (hC1.1 s dtLast).symm
  | cons hd tl ihtl =>
    rcases hd with ⟨m', dt'⟩
    rcases ihtl with ⟨ψ', hψ'⟩
    refine ⟨ψ' - ω m' * s, ?_⟩
    simp only [incTrajOp]
    have h7' := eq7_jump_unitary_comm (hcond m') s
    calc
      incTrajOp L tl dtLast * L m' * noJumpProp L dt' * unitaryProp H s
        = incTrajOp L tl dtLast * L m' * (noJumpProp L dt' * unitaryProp H s) := by
            simp only [Matrix.mul_assoc]
      _ = incTrajOp L tl dtLast * L m' * (unitaryProp H s * noJumpProp L dt') := by
            rw [(hC1.1 s dt').symm]
      _ = incTrajOp L tl dtLast * (L m' * unitaryProp H s) * noJumpProp L dt' := by
            simp only [Matrix.mul_assoc]
      _ = incTrajOp L tl dtLast *
            (Complex.exp (-Complex.I * (ω m' : ℂ) * (s : ℂ)) • (unitaryProp H s * L m')) *
            noJumpProp L dt' := by rw [h7']
      _ = Complex.exp (-Complex.I * (ω m' : ℂ) * (s : ℂ)) •
            ((incTrajOp L tl dtLast * unitaryProp H s) * L m' * noJumpProp L dt') := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
      _ = Complex.exp (-Complex.I * (ω m' : ℂ) * (s : ℂ)) •
            ((Complex.exp (Complex.I * (ψ' : ℂ)) • (unitaryProp H s * incTrajOp L tl dtLast)) *
              L m' * noJumpProp L dt') := by rw [hψ']
      _ = Complex.exp (Complex.I * ((ψ' - ω m' * s : ℝ) : ℂ)) •
            (unitaryProp H s * (incTrajOp L tl dtLast * L m' * noJumpProp L dt')) := by
            simp only [Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
            congr 1
            rw [← Complex.exp_add]
            congr 1
            push_cast
            ring

/-- **Core CIC trajectory theorem (Appendix C Eqs. (C2)–(C4))**:
under Eq. (2), for every finite jump trajectory `(jumps, dtLast)`, there exists a real phase `Φ`
such that
`K_coh(jumps, dtLast) = e^{i Φ} U(τ) K_inc(jumps, dtLast)`,
where `τ = trajDuration jumps dtLast`. -/
theorem cic_trajOp_phase_relation {N : ℕ} {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (jumps : List (Fin N × ℝ)) (dtLast : ℝ) :
    ∃ Φ : ℝ,
      cohTrajOp H L jumps dtLast =
        Complex.exp (Complex.I * (Φ : ℂ)) •
          (unitaryProp H (trajDuration jumps dtLast) * incTrajOp L jumps dtLast) := by
  have hC1 := eqC1_effNoJumpProp_factor hH hcond
  induction jumps with
  | nil =>
    refine ⟨0, ?_⟩
    simp only [cohTrajOp, incTrajOp, trajDuration, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
      one_smul]
    exact (hC1.2 dtLast).1
  | cons head tail ih =>
    rcases head with ⟨m, dt⟩
    rcases ih with ⟨Φ, hΦ⟩
    rcases incTrajOp_mul_unitaryProp hH hcond tail dtLast dt with ⟨ψ, hψ⟩
    refine ⟨Φ + ψ - ω m * dt, ?_⟩
    simp only [cohTrajOp, incTrajOp, trajDuration]
    rw [hΦ, (hC1.2 dt).1]
    have h7 := eq7_jump_unitary_comm (hcond m) dt
    calc
      (Complex.exp (Complex.I * (Φ : ℂ)) •
          (unitaryProp H (trajDuration tail dtLast) * incTrajOp L tail dtLast)) * L m *
          (unitaryProp H dt * noJumpProp L dt)
        = Complex.exp (Complex.I * (Φ : ℂ)) •
            (unitaryProp H (trajDuration tail dtLast) *
              (incTrajOp L tail dtLast * (L m * unitaryProp H dt) * noJumpProp L dt)) := by
            simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = Complex.exp (Complex.I * (Φ : ℂ)) •
            (unitaryProp H (trajDuration tail dtLast) *
              (incTrajOp L tail dtLast *
                (Complex.exp (-Complex.I * (ω m : ℂ) * (dt : ℂ)) • (unitaryProp H dt * L m)) *
                noJumpProp L dt)) := by rw [h7]
      _ = (Complex.exp (Complex.I * (Φ : ℂ)) * Complex.exp (-Complex.I * (ω m : ℂ) * (dt : ℂ))) •
            (unitaryProp H (trajDuration tail dtLast) *
              ((incTrajOp L tail dtLast * unitaryProp H dt) * L m * noJumpProp L dt)) := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, Matrix.mul_assoc]
      _ = (Complex.exp (Complex.I * (Φ : ℂ)) * Complex.exp (-Complex.I * (ω m : ℂ) * (dt : ℂ))) •
            (unitaryProp H (trajDuration tail dtLast) *
              ((Complex.exp (Complex.I * (ψ : ℂ)) • (unitaryProp H dt * incTrajOp L tail dtLast)) *
                L m * noJumpProp L dt)) := by rw [hψ]
      _ = Complex.exp (Complex.I * ((Φ + ψ - ω m * dt : ℝ) : ℂ)) •
            ((unitaryProp H (trajDuration tail dtLast) * unitaryProp H dt) *
              (incTrajOp L tail dtLast * L m * noJumpProp L dt)) := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.mul_assoc]
            congr 1
            rw [← Complex.exp_add, ← Complex.exp_add]
            congr 1
            push_cast
            ring
      _ = Complex.exp (Complex.I * ((Φ + ψ - ω m * dt : ℝ) : ℂ)) •
            (unitaryProp H (dt + trajDuration tail dtLast) *
              (incTrajOp L tail dtLast * L m * noJumpProp L dt)) := by
            rw [unitaryProp_mul, add_comm (trajDuration tail dtLast) dt]

/-- **CIC for trajectory probabilities, moments, and dynamical activity (Eqs. (8)–(11), (C4)–(C5))**:
under Eq. (2), every trajectory has identical probability weight in the coherent system `S` and
in the incoherent system `S_∅`:
`Tr(K_coh ρ₀ K_coh†) = Tr(K_inc ρ₀ K_inc†)`.
Consequently, for any finite ensemble of trajectories and any observable `f`, all moments
`∑_ζ P_coh(ζ) f(ζ)` and `∑_ζ P_inc(ζ) f(ζ)` coincide identically. -/
theorem cic_trajectory_probability_and_moments {N : ℕ} {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ₀ : Matrix d d ℂ) :
    (∀ jumps dtLast,
      (cohTrajOp H L jumps dtLast * ρ₀ * (cohTrajOp H L jumps dtLast)ᴴ).trace =
        (incTrajOp L jumps dtLast * ρ₀ * (incTrajOp L jumps dtLast)ᴴ).trace) ∧
    (∀ {ι : Type*} (s : Finset ι) (traj : ι → List (Fin N × ℝ) × ℝ) (obs : ι → ℂ),
      ∑ i ∈ s, obs i *
          (cohTrajOp H L (traj i).1 (traj i).2 * ρ₀ * (cohTrajOp H L (traj i).1 (traj i).2)ᴴ).trace =
        ∑ i ∈ s, obs i *
          (incTrajOp L (traj i).1 (traj i).2 * ρ₀ * (incTrajOp L (traj i).1 (traj i).2)ᴴ).trace) := by
  have hprob : ∀ jumps dtLast,
      (cohTrajOp H L jumps dtLast * ρ₀ * (cohTrajOp H L jumps dtLast)ᴴ).trace =
        (incTrajOp L jumps dtLast * ρ₀ * (incTrajOp L jumps dtLast)ᴴ).trace := by
    intro jumps dtLast
    rcases cic_trajOp_phase_relation hH hcond jumps dtLast with ⟨Φ, hΦ⟩
    set U := unitaryProp H (trajDuration jumps dtLast)
    set K := incTrajOp L jumps dtLast
    have hU := (unitaryProp_isUnitary hH (trajDuration jumps dtLast)).1
    have hphase : star (Complex.exp (Complex.I * (Φ : ℂ))) * Complex.exp (Complex.I * (Φ : ℂ)) = 1 := by
      rw [Complex.star_def, ← Complex.exp_conj, map_mul, Complex.conj_I, Complex.conj_ofReal,
        ← Complex.exp_add]
      have h0 : -Complex.I * (Φ : ℂ) + Complex.I * (Φ : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    rw [hΦ, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul, Matrix.smul_mul, Matrix.mul_smul,
      Matrix.smul_mul, smul_smul, hphase, one_smul, Matrix.trace_mul_comm]
    calc
      (Kᴴ * Uᴴ * (U * K * ρ₀)).trace
        = (Kᴴ * (Uᴴ * U) * K * ρ₀).trace := by simp only [Matrix.mul_assoc]
      _ = (Kᴴ * K * ρ₀).trace := by rw [hU, Matrix.mul_one]
      _ = (K * ρ₀ * Kᴴ).trace := by
            rw [Matrix.mul_assoc, Matrix.trace_mul_comm Kᴴ]
  refine ⟨hprob, fun s traj obs => Finset.sum_congr rfl fun i _ => by rw [hprob]⟩

/-- **CIC for jump-channel entropy flux and instantaneous dynamical activity rate (Eqs. (11), (16)–(17))**:
if `ρ(t) = U(t) ρ_∅(t) U(t)†` and `[L_m, H] = ω_m L_m`, then for every jump channel `m`:
`Tr(L_m ρ(t) L_m†) = Tr(L_m ρ_∅(t) L_m†)`.
Hence both the instantaneous dynamical activity `a(t) = ∑_m Tr(L_m ρ(t) L_m†)` and the
environmental entropy flux `∑_m Δs_m Tr(L_m ρ(t) L_m†)` match identically between `S` and `S_∅`. -/
theorem cic_jump_rate_and_entropy_flux {N : ℕ} {H : Matrix d d ℂ} (hH : H.IsHermitian)
    {L : Fin N → Matrix d d ℂ} {ω : Fin N → ℝ}
    (hcond : ∀ m, L m * H - H * L m = (ω m : ℂ) • L m)
    (ρ_inc : Matrix d d ℂ) (t : ℝ) :
    let U := unitaryProp H t
    let ρ_coh := U * ρ_inc * Uᴴ
    (∀ m : Fin N, (L m * ρ_coh * (L m)ᴴ).trace = (L m * ρ_inc * (L m)ᴴ).trace) ∧
      (∀ w : Fin N → ℝ,
        ∑ m : Fin N, (w m : ℂ) * (L m * ρ_coh * (L m)ᴴ).trace =
          ∑ m : Fin N, (w m : ℂ) * (L m * ρ_inc * (L m)ᴴ).trace) := by
  intro U ρ_coh
  have hU_left := (unitaryProp_isUnitary hH t).1
  have hrate : ∀ m : Fin N, (L m * ρ_coh * (L m)ᴴ).trace = (L m * ρ_inc * (L m)ᴴ).trace := by
    intro m
    have h7 := eq7_jump_unitary_comm (hcond m) t
    have h7dag : Uᴴ * (L m)ᴴ = Complex.exp (Complex.I * (ω m : ℂ) * (t : ℂ)) • ((L m)ᴴ * Uᴴ) := by
      have hconj := congrArg Matrix.conjTranspose h7
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_smul, Matrix.conjTranspose_mul] at hconj
      have hsc : star (Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ))) =
          Complex.exp (Complex.I * (ω m : ℂ) * (t : ℂ)) := by
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1
        simp [Complex.conj_I, Complex.conj_ofReal]
      rw [hsc] at hconj
      exact hconj
    have hphase :
        Complex.exp (Complex.I * (ω m : ℂ) * (t : ℂ)) *
          Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ)) = 1 := by
      rw [← Complex.exp_add]
      have h0 : Complex.I * (ω m : ℂ) * (t : ℂ) + -Complex.I * (ω m : ℂ) * (t : ℂ) = 0 := by ring
      rw [h0, Complex.exp_zero]
    calc
      (L m * (U * ρ_inc * Uᴴ) * (L m)ᴴ).trace
        = ((L m * U) * ρ_inc * (Uᴴ * (L m)ᴴ)).trace := by simp only [Matrix.mul_assoc]
      _ = ((Complex.exp (-Complex.I * (ω m : ℂ) * (t : ℂ)) • (U * L m)) * ρ_inc *
            (Complex.exp (Complex.I * (ω m : ℂ) * (t : ℂ)) • ((L m)ᴴ * Uᴴ))).trace := by
            rw [h7, h7dag]
      _ = (U * (L m * ρ_inc * (L m)ᴴ) * Uᴴ).trace := by
            simp only [Matrix.smul_mul, Matrix.mul_smul, smul_smul, hphase, one_smul,
              Matrix.mul_assoc]
      _ = (Uᴴ * U * (L m * ρ_inc * (L m)ᴴ)).trace := by
            rw [Matrix.trace_mul_comm]
            simp only [Matrix.mul_assoc]
      _ = (L m * ρ_inc * (L m)ᴴ).trace := by rw [hU_left, Matrix.one_mul]
  exact ⟨hrate, fun w => Finset.sum_congr rfl fun m _ => by rw [hrate m]⟩

end TrajectoryCorrespondence

section HyperbolicEntropyBound

/-- **Hyperbolic entropy-production inference bound (`Eq. (24) ⇒ Eq. (27)` of arXiv:2505.09973v3)**:
if `y > 0`, `Σ / 2 = y * tanh y` (i.e. `y = h(Σ / 2)`), and `R ≥ 1 / sinh² y` (`R > 0`), then
`Σ ≥ (2 / √(R + 1)) * arcsinh(1 / √R)`. -/
theorem eq27_entropy_production_lower_bound {R S_ep y : ℝ} (hR : 0 < R) (hy : 0 < y)
    (hS : S_ep / 2 = y * Real.tanh y) (hEq24 : 1 / (Real.sinh y) ^ 2 ≤ R) :
    (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) ≤ S_ep := by
  have hsinh_pos : 0 < Real.sinh y := Real.sinh_pos_iff.mpr hy
  have hcosh_pos : 0 < Real.cosh y := Real.cosh_pos y
  have hsqrtR_pos : 0 < Real.sqrt R := Real.sqrt_pos.mpr hR
  have hsinh_ge : 1 / Real.sqrt R ≤ Real.sinh y := by
    have hsq : (1 / Real.sqrt R) ^ 2 ≤ (Real.sinh y) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt hR.le]
      rw [div_le_iff₀ (sq_pos_of_pos hsinh_pos)] at hEq24
      rw [div_le_iff₀ hR]
      linarith
    nlinarith [hsinh_pos, div_nonneg zero_le_one hsqrtR_pos.le]
  have hy_ge : Real.arsinh (1 / Real.sqrt R) ≤ y := by
    rw [← Real.arsinh_sinh y]
    exact Real.arsinh_le_arsinh.mpr hsinh_ge
  have htanh_ge : 1 / Real.sqrt (R + 1) ≤ Real.tanh y := by
    rw [Real.tanh_eq_sinh_div_cosh]
    have hcosh_sq : (Real.cosh y) ^ 2 = (Real.sinh y) ^ 2 + 1 := by
      linarith [Real.cosh_sq_sub_sinh_sq y]
    have hinv_le : 1 / (Real.sinh y) ^ 2 ≤ R := hEq24
    have hratio_sq : 1 / (R + 1) ≤ (Real.sinh y / Real.cosh y) ^ 2 := by
      rw [div_pow, hcosh_sq, div_le_div_iff₀ (by linarith) (by positivity)]
      have h1 : 1 ≤ R * (Real.sinh y) ^ 2 := (div_le_iff₀ (sq_pos_of_pos hsinh_pos)).mp hinv_le
      nlinarith
    have hratio_nn : 0 ≤ Real.sinh y / Real.cosh y := div_nonneg hsinh_pos.le hcosh_pos.le
    have hsq_lhs : (1 / Real.sqrt (R + 1)) ^ 2 = 1 / (R + 1) := by
      rw [div_pow, one_pow, Real.sq_sqrt (by linarith)]
    nlinarith [div_nonneg zero_le_one (Real.sqrt_nonneg (R + 1)), hsq_lhs, hratio_sq, hratio_nn]
  have harsinh_nn : 0 ≤ Real.arsinh (1 / Real.sqrt R) :=
    Real.arsinh_nonneg_iff.mpr (by positivity)
  have htanh_nn : 0 ≤ Real.tanh y := by
    rw [Real.tanh_eq_sinh_div_cosh]; positivity
  have hprod : (1 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) ≤ y * Real.tanh y := by
    have := mul_le_mul htanh_ge hy_ge harsinh_nn htanh_nn
    linarith
  have h2 : (2 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R) =
      2 * ((1 / Real.sqrt (R + 1)) * Real.arsinh (1 / Real.sqrt R)) := by ring
  linarith

end HyperbolicEntropyBound

section ThreeLevelCoherentModel

/-- Three-level degenerate excited-state Hamiltonian `H = ω_E (|e₁⟩⟨e₁| + |e₂⟩⟨e₂|)` (Eq. (28)). -/
def threeLevelH (ωE : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  Matrix.diagonal ![0, (ωE : ℂ), (ωE : ℂ)]

/-- Jump operators `L₁, L₂, L₃, L₄` of the three-level coherent model (Sec. Example, p. 4). -/
def threeLevelL1 (γ1 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt γ1 : ℝ) : ℂ) • !![0, 1, 1; 0, 0, 0; 0, 0, 0]

def threeLevelL2 (γ2 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt γ2 : ℝ) : ℂ) • !![0, 0, 0; 1, 0, 0; 1, 0, 0]

def threeLevelL3 (γ3 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt γ3 : ℝ) : ℂ) • !![0, 1, 0; 0, 0, 0; 0, 0, 0]

def threeLevelL4 (γ4 : ℝ) : Matrix (Fin 3) (Fin 3) ℂ :=
  ((Real.sqrt γ4 : ℝ) : ℂ) • !![0, 0, 1; 0, 0, 0; 0, 0, 0]

/-- **Verification of the three-level coherent model (Eqs. (28)–(29) of arXiv:2505.09973v3)**:
1. `H = threeLevelH ωE` is Hermitian and all four jump operators satisfy Eq. (2)
   (`[L_m, H] = ω_m L_m`) with frequencies `(ωE, -ωE, ωE, ωE)`, so the CIC applies verbatim;
2. For any Hermitian density matrix `ρ` and nonnegative rates `γ₁, γ₂, γ₃, γ₄ ≥ 0`,
   the dynamical activity `a = ∑_m Tr(L_m ρ L_m†)` decomposes exactly as `a = a_d + a_nd`
   (Eq. (29)), where `a_nd = 2 γ₁ Re(ρ 1 2)` arises purely from excited-state coherence. -/
theorem threeLevel_coherent_model_cic_and_eq29 (ωE γ1 γ2 γ3 γ4 : ℝ)
    (hγ1 : 0 ≤ γ1) (hγ2 : 0 ≤ γ2) (hγ3 : 0 ≤ γ3) (hγ4 : 0 ≤ γ4)
    (ρ : Matrix (Fin 3) (Fin 3) ℂ) (hρ : ρ.IsHermitian) :
    (threeLevelH ωE).IsHermitian ∧
      threeLevelL1 γ1 * threeLevelH ωE - threeLevelH ωE * threeLevelL1 γ1 =
        (ωE : ℂ) • threeLevelL1 γ1 ∧
      threeLevelL2 γ2 * threeLevelH ωE - threeLevelH ωE * threeLevelL2 γ2 =
        ((-ωE : ℝ) : ℂ) • threeLevelL2 γ2 ∧
      threeLevelL3 γ3 * threeLevelH ωE - threeLevelH ωE * threeLevelL3 γ3 =
        (ωE : ℂ) • threeLevelL3 γ3 ∧
      threeLevelL4 γ4 * threeLevelH ωE - threeLevelH ωE * threeLevelL4 γ4 =
        (ωE : ℂ) • threeLevelL4 γ4 ∧
      (((threeLevelL1 γ1 * ρ * (threeLevelL1 γ1)ᴴ).trace +
        (threeLevelL2 γ2 * ρ * (threeLevelL2 γ2)ᴴ).trace +
        (threeLevelL3 γ3 * ρ * (threeLevelL3 γ3)ᴴ).trace +
        (threeLevelL4 γ4 * ρ * (threeLevelL4 γ4)ᴴ).trace).re) =
        (2 * γ2 * (ρ 0 0).re + (γ1 + γ3) * (ρ 1 1).re + (γ1 + γ4) * (ρ 2 2).re) +
          (2 * γ1 * (ρ 1 2).re) := by
  have hH : (threeLevelH ωE).IsHermitian := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [threeLevelH, Matrix.conjTranspose_apply]
  have hL1 : threeLevelL1 γ1 * threeLevelH ωE - threeLevelH ωE * threeLevelL1 γ1 =
      (ωE : ℂ) • threeLevelL1 γ1 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [threeLevelL1, threeLevelH, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.diagonal_apply]
       try ring)
  have hL2 : threeLevelL2 γ2 * threeLevelH ωE - threeLevelH ωE * threeLevelL2 γ2 =
      ((-ωE : ℝ) : ℂ) • threeLevelL2 γ2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [threeLevelL2, threeLevelH, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.diagonal_apply]
  have hL3 : threeLevelL3 γ3 * threeLevelH ωE - threeLevelH ωE * threeLevelL3 γ3 =
      (ωE : ℂ) • threeLevelL3 γ3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [threeLevelL3, threeLevelH, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.diagonal_apply]
       try ring)
  have hL4 : threeLevelL4 γ4 * threeLevelH ωE - threeLevelH ωE * threeLevelL4 γ4 =
      (ωE : ℂ) • threeLevelL4 γ4 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [threeLevelL4, threeLevelH, Matrix.mul_apply, Matrix.vecMul, dotProduct,
        Matrix.diagonal_apply]
       try ring)
  refine ⟨hH, hL1, hL2, hL3, hL4, ?_⟩
  have hsq1 : Real.sqrt γ1 * Real.sqrt γ1 = γ1 := Real.mul_self_sqrt hγ1
  have hsq2 : Real.sqrt γ2 * Real.sqrt γ2 = γ2 := Real.mul_self_sqrt hγ2
  have hsq3 : Real.sqrt γ3 * Real.sqrt γ3 = γ3 := Real.mul_self_sqrt hγ3
  have hsq4 : Real.sqrt γ4 * Real.sqrt γ4 = γ4 := Real.mul_self_sqrt hγ4
  have hρ21 : (ρ 2 1).re = (ρ 1 2).re := by
    have h21 : ρ 2 1 = star (ρ 1 2) := by
      have := congrFun (congrFun hρ.eq 2) 1
      simpa [Matrix.conjTranspose_apply] using this.symm
    rw [h21, Complex.star_def, Complex.conj_re]
  have ht1 : ((threeLevelL1 γ1 * ρ * (threeLevelL1 γ1)ᴴ).trace).re =
      γ1 * ((ρ 1 1).re + (ρ 2 2).re + 2 * (ρ 1 2).re) := by
    simp [threeLevelL1, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three]
    linear_combination ((ρ 1 1).re + (ρ 2 2).re + (ρ 1 2).re + (ρ 2 1).re) * hsq1 + γ1 * hρ21
  have ht2 : ((threeLevelL2 γ2 * ρ * (threeLevelL2 γ2)ᴴ).trace).re =
      2 * γ2 * (ρ 0 0).re := by
    simp [threeLevelL2, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three]
    linear_combination (2 * (ρ 0 0).re) * hsq2
  have ht3 : ((threeLevelL3 γ3 * ρ * (threeLevelL3 γ3)ᴴ).trace).re =
      γ3 * (ρ 1 1).re := by
    simp [threeLevelL3, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three]
    linear_combination (ρ 1 1).re * hsq3
  have ht4 : ((threeLevelL4 γ4 * ρ * (threeLevelL4 γ4)ᴴ).trace).re =
      γ4 * (ρ 2 2).re := by
    simp [threeLevelL4, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Matrix.conjTranspose_apply, Fin.sum_univ_three]
    linear_combination (ρ 2 2).re * hsq4
  simp only [Complex.add_re]
  linarith [ht1, ht2, ht3, ht4]

end ThreeLevelCoherentModel

end QatlibQuantumInformation.Papers.CoherentTUR25
