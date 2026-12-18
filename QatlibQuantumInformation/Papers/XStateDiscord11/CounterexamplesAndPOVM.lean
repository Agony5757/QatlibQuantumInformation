module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import Mathlib.Topology.Order.IntermediateValue
public import QatlibQuantumInformation.Papers.XStateDiscord11.RealXStateTheorem

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Counterexamples to the Ali–Rau–Alber Algorithm and Strict POVM Separation

Formalization of Sections II–III (Eqs. (11)–(16), two-parameter family `X_3(m, ε)`,
boundaries `B_X` and `B_Z`, maximally discordant curve `X_m`, failure of the
Ali–Rau–Alber (ARA) algorithm, p. 4 concrete counterexample with gap `> 0.0029`,
and strict POVM-vs-von-Neumann separation `D̃_A < D_A` via the 3-outcome POVM Eq. (16))
of Q. Chen, C. Zhang, S. Yu, X. X. Yi, and C. H. Oh,
*Quantum discord of two-qubit X-states*, Phys. Rev. A **84**, 042313 (2011),
`arXiv:1102.0181v2`.
-/

namespace QatlibQuantumInformation.Papers.XStateDiscord11

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker

open QatlibQuantumInformation.Papers.DiscordUpper12
open QatlibQuantumInformation.Papers.DiscordRobust09
open QatlibQuantumInformation.Papers.QWalkMIDQD11

/-! ## Section 1: Two-Parameter Family `X_3(m, ε)` (Eqs. (11)–(14)) -/

/-- The two-parameter family `X_3(m, ε)` of Eq. (11) (`0 ≤ ε ≤ 1`, `0 ≤ m ≤ 1/2`):
`ρ₀₀ = ρ₃₃ = ρ₀₃ = ε / 2`, `ρ₁₁ = (1 - ε) m`, `ρ₂₂ = (1 - ε)(1 - m)`, `ρ₁₂ = 0`. -/
def x3State (m ε : ℝ) (hm0 : 0 ≤ m) (hm1 : 2 * m ≤ 1) (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    MState (Fin 2 × Fin 2) :=
  xStateMState (ε / 2) ((1 - ε) * m) ((1 - ε) * (1 - m)) (ε / 2) (ε / 2) 0
    (by linarith) (by nlinarith) (by nlinarith) (by linarith)
    (by ring) (by nlinarith) (by
      have h1e : 0 ≤ 1 - ε := by linarith
      have h1m : 0 ≤ 1 - m := by linarith
      rw [zero_pow (by norm_num)]; positivity)

/-- Boundary function `B_X(m, ε) = √(m(1 - m)) - ε / (1 - ε)` (Eq. (12)). -/
def bX (m ε : ℝ) : ℝ :=
  Real.sqrt (m * (1 - m)) - ε / (1 - ε)

/-- Boundary function `B_Z(m, ε) = ε / (1 - ε) - 2 m (1 - m)` (Eq. (13)). -/
def bZ (m ε : ℝ) : ℝ :=
  ε / (1 - ε) - 2 * m * (1 - m)

/-- Exact angle-dependent discord `D_θ(X_3(m, ε))` in bits (Eq. (14)):
`D_θ = S_{X_3}(cos θ) + h(x) - h(t) - (1 - ε) h(2 m - 1)`. -/
def x3AngleDiscord (m ε θ : ℝ) : ℝ :=
  let x := (1 - ε) * (2 * m - 1)
  let t := 2 * ε - 1
  (gNat x (-x) t ε (Real.cos θ) + gNat x (-x) t ε (-Real.cos θ)) / (2 * Real.log 2) +
    binEntH x - binEntH t - (1 - ε) * binEntH (2 * m - 1)

/-- Pauli parameters of `X_3(m, ε)`: `x = -y = (1 - ε)(2m - 1)`, `t = 2ε - 1`, `s = -u = ε`. -/
theorem x3State_pauli_params (m ε : ℝ) :
    xParam (ε / 2) ((1 - ε) * m) ((1 - ε) * (1 - m)) (ε / 2) = (1 - ε) * (2 * m - 1) ∧
    yParam (ε / 2) ((1 - ε) * m) ((1 - ε) * (1 - m)) (ε / 2) = -((1 - ε) * (2 * m - 1)) ∧
    tParam (ε / 2) ((1 - ε) * m) ((1 - ε) * (1 - m)) (ε / 2) = 2 * ε - 1 ∧
    sParam (ε / 2) 0 = ε ∧
    uParam (ε / 2) 0 = -ε ∧
    |uParam (ε / 2) 0| ≤ |sParam (ε / 2) 0| := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · unfold xParam; ring
  · unfold yParam; ring
  · unfold tParam; ring
  · unfold sParam; ring
  · unfold uParam; ring
  · unfold uParam sParam
    rw [show 2 * (0 - ε / 2) = -(2 * (0 + ε / 2)) by ring, abs_neg]

/-- Equivalence of the boundary conditions `B_X(m, ε) ≤ 0` and `B_Z(m, ε) ≤ 0` (Eqs. (12)–(13))
with Main Theorem conditions (ii) and (i), together with `ε ≥ 1/3 → B_X(m, ε) ≤ 0`. -/
theorem x3State_cond_equiv {m ε : ℝ} (_hm0 : 0 ≤ m) (hm1 : 2 * m ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    (bX m ε ≤ 0 ↔
      |Real.sqrt (ε / 2 * (ε / 2)) - Real.sqrt ((1 - ε) * m * ((1 - ε) * (1 - m)))| ≤
        |(0 : ℝ)| + |ε / 2|) ∧
    (bZ m ε ≤ 0 ↔
      (|(0 : ℝ)| + |ε / 2|) ^ 2 ≤ (ε / 2 - (1 - ε) * m) * (ε / 2 - (1 - ε) * (1 - m))) ∧
    (1 / 3 ≤ ε → bX m ε ≤ 0) := by
  have h1e : 0 < 1 - ε := by linarith
  have hm1_nn : 0 ≤ 1 - m := by linarith
  have hsq1 : Real.sqrt (ε / 2 * (ε / 2)) = ε / 2 := Real.sqrt_mul_self (by linarith)
  have hsq2 : Real.sqrt ((1 - ε) * m * ((1 - ε) * (1 - m))) =
      (1 - ε) * Real.sqrt (m * (1 - m)) := by
    rw [show (1 - ε) * m * ((1 - ε) * (1 - m)) = ((1 - ε) * (1 - ε)) * (m * (1 - m)) by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_mul_self h1e.le]
  have habs_rhs : |(0 : ℝ)| + |ε / 2| = ε / 2 := by
    rw [abs_zero, zero_add, abs_of_nonneg (by linarith)]
  refine ⟨?_, ?_, ?_⟩
  · rw [hsq1, hsq2, habs_rhs]
    unfold bX
    have hsq_nn : 0 ≤ (1 - ε) * Real.sqrt (m * (1 - m)) := by positivity
    rw [abs_le, sub_nonpos, le_div_iff₀ h1e]
    constructor
    · intro h
      constructor <;> linarith
    · intro ⟨h1, _⟩
      linarith
  · rw [habs_rhs]
    unfold bZ
    rw [sub_nonpos, div_le_iff₀ h1e]
    have halg : (ε / 2 - (1 - ε) * m) * (ε / 2 - (1 - ε) * (1 - m)) - (ε / 2) ^ 2 =
        (1 - ε) * (2 * m * (1 - m) * (1 - ε) - ε) / 2 := by ring
    constructor
    · intro h
      have hpos : 0 ≤ (1 - ε) * (2 * m * (1 - m) * (1 - ε) - ε) / 2 := by nlinarith
      linarith
    · intro h
      have hpos : 0 ≤ (1 - ε) * (2 * m * (1 - m) * (1 - ε) - ε) / 2 := by linarith
      nlinarith
  · intro h13
    unfold bX
    rw [sub_nonpos, le_div_iff₀ h1e]
    have h4 : m * (1 - m) ≤ 1 / 4 := by nlinarith
    have hrt : Real.sqrt (m * (1 - m)) ≤ 1 / 2 := by
      rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt (by linarith)
    nlinarith

/-- Optimality of `σ_x^A` for `X_3(m, ε)` whenever `B_X(m, ε) ≤ 0` (Fig. 1 red region,
for ALL finite-outcome POVMs and all von Neumann measurements). -/
theorem x3State_sigmaX_optimal_of_bX_nonpos {m ε : ℝ} (hm0 : 0 ≤ m) (hm1 : 2 * m ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hBX : bX m ε ≤ 0) :
    let X := x3State m ε hm0 hm1 hε0 hε1.le
    let x := (1 - ε) * (2 * m - 1)
    let t := 2 * ε - 1
    povmDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + gNat x (-x) t ε 0) / Real.log 2 ∧
    projDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + gNat x (-x) t ε 0) / Real.log 2 := by
  intro X x t
  obtain ⟨hx, hy, ht, hs, _, hsu⟩ := x3State_pauli_params m ε
  have hcond2 := (x3State_cond_equiv hm0 hm1 hε0 hε1).1.mp hBX
  have hthm := realXState_theorem_part2 (ε / 2) ((1 - ε) * m) ((1 - ε) * (1 - m)) (ε / 2)
    (ε / 2) 0 (by linarith) (by nlinarith) (by nlinarith) (by linarith) (by ring)
    (by nlinarith) (by
      have h1e : 0 ≤ 1 - ε := by linarith
      have h1m : 0 ≤ 1 - m := by linarith
      rw [zero_pow (by norm_num)]; positivity) hsu hcond2
  simpa only [X, x3State, hx, hy, ht, hs, x, t] using hthm

/-- Optimality of `σ_z^A` for `X_3(m, ε)` whenever `B_Z(m, ε) ≤ 0` (Fig. 1 blue region,
for ALL finite-outcome POVMs and all von Neumann measurements). -/
theorem x3State_sigmaZ_optimal_of_bZ_nonpos {m ε : ℝ} (hm0 : 0 ≤ m) (hm1 : 2 * m ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε < 1) (hBZ : bZ m ε ≤ 0) :
    let X := x3State m ε hm0 hm1 hε0 hε1.le
    let x := (1 - ε) * (2 * m - 1)
    let t := 2 * ε - 1
    let Sopt := (gNat x (-x) t ε 1 + gNat x (-x) t ε (-1)) / 2
    povmDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + Sopt) / Real.log 2 ∧
    projDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + Sopt) / Real.log 2 := by
  intro X x t Sopt
  obtain ⟨hx, hy, ht, hs, _, hsu⟩ := x3State_pauli_params m ε
  have hcond1 := (x3State_cond_equiv hm0 hm1 hε0 hε1).2.1.mp hBZ
  have hthm := realXState_theorem_part1 (ε / 2) ((1 - ε) * m) ((1 - ε) * (1 - m)) (ε / 2)
    (ε / 2) 0 (by linarith) (by nlinarith) (by nlinarith) (by linarith) (by ring)
    (by nlinarith) (by
      have h1e : 0 ≤ 1 - ε := by linarith
      have h1m : 0 ≤ 1 - m := by linarith
      rw [zero_pow (by norm_num)]; positivity) hsu hcond1
  simpa only [X, x3State, hx, hy, ht, hs, x, t, Sopt] using hthm

/-- Unitary matrix diagonalizing `X_3(m, ε)`: Hadamard on `{|00⟩, |11⟩}`, identity on `{|01⟩, |10⟩}`. -/
private def x3DiagMat : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  fun i j =>
    match i, j with
    | (0, 0), (0, 0) => (invSqrt2 : ℂ)
    | (0, 0), (1, 1) => (invSqrt2 : ℂ)
    | (1, 1), (0, 0) => (invSqrt2 : ℂ)
    | (1, 1), (1, 1) => -(invSqrt2 : ℂ)
    | (0, 1), (0, 1) => 1
    | (1, 0), (1, 0) => 1
    | _, _ => 0

private lemma invSqrt2_sq_half : invSqrt2 * invSqrt2 = 1 / 2 := by
  unfold invSqrt2
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  norm_num

private def x3DiagUnitary : Matrix.unitaryGroup (Fin 2 × Fin 2) ℂ :=
  ⟨x3DiagMat, by
    have hsq : (invSqrt2 : ℂ) * (invSqrt2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
      exact_mod_cast invSqrt2_sq_half
    rw [Matrix.mem_unitaryGroup_iff]
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, x3DiagMat]
    · rw [hsq]; norm_num
    · rw [hsq]; norm_num⟩

/-- Exact von Neumann entropies `Sᵥₙ(Tr_B X_3)` and `Sᵥₙ(X_3)` (p. 3 right col, above Eq. (14)):
eigenvalues of `X_3` are `{ε, (1 - ε) m, (1 - ε)(1 - m), 0}` and of `Tr_B X_3` are `{(1 ± x)/2}`. -/
theorem x3State_entropy_and_marginal {m ε : ℝ} (hm0 : 0 ≤ m) (hm1 : 2 * m ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let X := x3State m ε hm0 hm1 hε0 hε1
    let x := (1 - ε) * (2 * m - 1)
    let t := 2 * ε - 1
    Sᵥₙ X.traceRight = binEntH x * Real.log 2 ∧
    Sᵥₙ X = (binEntH t + (1 - ε) * binEntH (2 * m - 1)) * Real.log 2 := by
  intro X x t
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  have hmX : X.m = xStateMat (ε / 2) ((1 - ε) * m) ((1 - ε) * (1 - m)) (ε / 2) (ε / 2) 0 :=
    xStateMState_m _ _ _ _ _ _ _ _ _ _ _ _ _
  have htrR : Sᵥₙ X.traceRight = binEntH x * Real.log 2 := by
    have hdet : (X.traceRight.m.det).re = (1 - x ^ 2) / 4 := by
      have hmR : X.traceRight.m =
          ![![(((1 + x) / 2 : ℝ) : ℂ), 0], ![0, (((1 - x) / 2 : ℝ) : ℂ)]] := by
        ext i j
        change ∑ b : Fin 2, X.m (i, b) (j, b) = _
        rw [hmX]
        fin_cases i <;> fin_cases j <;>
          simp [xStateMat, Fin.sum_univ_two, x] <;> ring
      rw [hmR, Matrix.det_fin_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        mul_zero, sub_zero, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    rw [Sᵥₙ_fin2_eq_binEntNat_of_det X.traceRight hdet]
    unfold binEntH binEntNat
    rw [show 1 - (1 + x) / 2 = (1 - x) / 2 by ring]
    field_simp [hlog2_ne]
  have hSX : Sᵥₙ X = (binEntH t + (1 - ε) * binEntH (2 * m - 1)) * Real.log 2 := by
    let p : ProbDistribution (Fin 2 × Fin 2) :=
      ProbDistribution.mk'
        (fun q => match q with
          | (0, 0) => ε
          | (0, 1) => (1 - ε) * m
          | (1, 0) => (1 - ε) * (1 - m)
          | (1, 1) => 0)
        (fun q => by
          rcases q with ⟨a, b⟩
          fin_cases a <;> fin_cases b
          · exact hε0
          · nlinarith
          · nlinarith
          · exact le_rfl)
        (by simp [Fintype.sum_prod_type, Fin.sum_univ_two]; ring)
    have hconj : (MState.ofClassical p).uConj x3DiagUnitary = X := by
      apply MState.ext_m
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      rw [hmX]
      change (x3DiagMat * (MState.ofClassical p).m * x3DiagMatᴴ) (a₁, b₁) (a₂, b₂) = _
      have hdiag : ∀ q₁ q₂ : Fin 2 × Fin 2,
          (MState.ofClassical p).m q₁ q₂ = if q₁ = q₂ then ((p q₁ : ℝ) : ℂ) else 0 := fun _ _ => rfl
      have hp00 : (p (0, 0) : ℝ) = ε := rfl
      have hp01 : (p (0, 1) : ℝ) = (1 - ε) * m := rfl
      have hp10 : (p (1, 0) : ℝ) = (1 - ε) * (1 - m) := rfl
      have hp11 : (p (1, 1) : ℝ) = 0 := rfl
      simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type,
        Fin.sum_univ_two, hdiag]
      have hsq : (invSqrt2 : ℂ) * (invSqrt2 : ℂ) = ((1 / 2 : ℝ) : ℂ) := by
        exact_mod_cast invSqrt2_sq_half
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [x3DiagMat, xStateMat, hp00, hp01, hp10, hp11] <;>
        · rw [mul_comm (invSqrt2 : ℂ) _, mul_assoc, hsq]; push_cast; ring
    have hSX_raw : Sᵥₙ X = Real.negMulLog ε + Real.negMulLog ((1 - ε) * m) +
        Real.negMulLog ((1 - ε) * (1 - m)) := by
      rw [← hconj]
      have hu : Sᵥₙ ((MState.ofClassical p).uConj x3DiagUnitary) = Sᵥₙ (MState.ofClassical p) :=
        congrArg Hₛ (MState.uConj_spectrum_eq _ _)
      rw [hu, Sᵥₙ_ofClassical]
      have hp00 : (p (0, 0) : ℝ) = ε := rfl
      have hp01 : (p (0, 1) : ℝ) = (1 - ε) * m := rfl
      have hp10 : (p (1, 0) : ℝ) = (1 - ε) * (1 - m) := rfl
      have hp11 : (p (1, 1) : ℝ) = 0 := rfl
      simp only [Hₛ, H₁, Fintype.sum_prod_type, Fin.sum_univ_two, hp00, hp01, hp10, hp11,
        Real.negMulLog_zero, add_zero]
    rw [hSX_raw]
    have hsplit : Real.negMulLog ((1 - ε) * m) + Real.negMulLog ((1 - ε) * (1 - m)) =
        Real.negMulLog (1 - ε) + (1 - ε) * (Real.negMulLog m + Real.negMulLog (1 - m)) := by
      by_cases h1e : 1 - ε = 0
      · simp [h1e]
      · have h1e_pos : 0 < 1 - ε := lt_of_le_of_ne (by linarith) (Ne.symm h1e)
        have hmul1 : Real.negMulLog ((1 - ε) * m) =
            m * Real.negMulLog (1 - ε) + (1 - ε) * Real.negMulLog m := by
          by_cases hm : m = 0
          · simp [hm]
          · have hm_pos : 0 < m := lt_of_le_of_ne hm0 (Ne.symm hm)
            simp only [Real.negMulLog, Real.log_mul h1e_pos.ne' hm_pos.ne']
            ring
        have hmul2 : Real.negMulLog ((1 - ε) * (1 - m)) =
            (1 - m) * Real.negMulLog (1 - ε) + (1 - ε) * Real.negMulLog (1 - m) := by
          have h1m_pos : 0 < 1 - m := by linarith
          simp only [Real.negMulLog, Real.log_mul h1e_pos.ne' h1m_pos.ne']
          ring
        rw [hmul1, hmul2]; ring
    rw [add_assoc, hsplit]
    unfold binEntH binEntNat
    have ht1 : (1 + t) / 2 = ε := by dsimp [t]; ring
    have hm_1 : (1 + (2 * m - 1)) / 2 = m := by ring
    rw [ht1, hm_1]
    field_simp [hlog2_ne]
    ring
  exact ⟨htrR, hSX⟩

/-- Helper: exact `D_0(X_3(m, ε)) = ε` (p. 3 right col, below Eq. (14)). -/
private lemma x3AngleDiscord_zero {m ε : ℝ} (hm0 : 0 ≤ m) (hm1 : 2 * m ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) : x3AngleDiscord m ε 0 = ε := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  unfold x3AngleDiscord
  rw [Real.cos_zero]
  set x := (1 - ε) * (2 * m - 1)
  set t := 2 * ε - 1
  have hg1 : gNat x (-x) t ε 1 =
      (ε + 2 * (1 - ε) * m) * Real.log (ε + 2 * (1 - ε) * m) -
      ε * Real.log ε - (2 * (1 - ε) * m) * Real.log (2 * (1 - ε) * m) := by
    unfold gNat deltaSq
    dsimp only
    have h1x : 1 + x * 1 = ε + 2 * (1 - ε) * m := by dsimp [x]; ring
    have hd : (1 - (1 : ℝ) ^ 2) * ε ^ 2 + (-x + 1 * t) ^ 2 = (ε - 2 * (1 - ε) * m) ^ 2 := by
      dsimp [x, t]; ring
    rw [h1x, hd, Real.sqrt_sq_eq_abs]
    simp only [Real.negMulLog]
    rcases le_total 0 (ε - 2 * (1 - ε) * m) with h | h
    · rw [abs_of_nonneg h]
      have hgp : (ε + 2 * (1 - ε) * m + (ε - 2 * (1 - ε) * m)) / 2 = ε := by ring
      have hgm : (ε + 2 * (1 - ε) * m - (ε - 2 * (1 - ε) * m)) / 2 = 2 * (1 - ε) * m := by ring
      rw [hgp, hgm]; ring
    · rw [abs_of_nonpos h]
      have hgp : (ε + 2 * (1 - ε) * m + -(ε - 2 * (1 - ε) * m)) / 2 = 2 * (1 - ε) * m := by ring
      have hgm : (ε + 2 * (1 - ε) * m - -(ε - 2 * (1 - ε) * m)) / 2 = ε := by ring
      rw [hgp, hgm]; ring
  have hgm1 : gNat x (-x) t ε (-1) =
      (ε + 2 * (1 - ε) * (1 - m)) * Real.log (ε + 2 * (1 - ε) * (1 - m)) -
      ε * Real.log ε - (2 * (1 - ε) * (1 - m)) * Real.log (2 * (1 - ε) * (1 - m)) := by
    unfold gNat deltaSq
    dsimp only
    have h1x : 1 + x * -1 = ε + 2 * (1 - ε) * (1 - m) := by dsimp [x]; ring
    have hd : (1 - (-1 : ℝ) ^ 2) * ε ^ 2 + (-x + -1 * t) ^ 2 =
        (ε - 2 * (1 - ε) * (1 - m)) ^ 2 := by dsimp [x, t]; ring
    rw [h1x, hd, Real.sqrt_sq_eq_abs]
    simp only [Real.negMulLog]
    rcases le_total 0 (ε - 2 * (1 - ε) * (1 - m)) with h | h
    · rw [abs_of_nonneg h]
      have hgp : (ε + 2 * (1 - ε) * (1 - m) + (ε - 2 * (1 - ε) * (1 - m))) / 2 = ε := by ring
      have hgm : (ε + 2 * (1 - ε) * (1 - m) - (ε - 2 * (1 - ε) * (1 - m))) / 2 =
          2 * (1 - ε) * (1 - m) := by ring
      rw [hgp, hgm]; ring
    · rw [abs_of_nonpos h]
      have hgp : (ε + 2 * (1 - ε) * (1 - m) + -(ε - 2 * (1 - ε) * (1 - m))) / 2 =
          2 * (1 - ε) * (1 - m) := by ring
      have hgm : (ε + 2 * (1 - ε) * (1 - m) - -(ε - 2 * (1 - ε) * (1 - m))) / 2 = ε := by ring
      rw [hgp, hgm]; ring
  have hmul2_log : ∀ a : ℝ, 0 ≤ a → (2 * a) * Real.log (2 * a) =
      2 * a * Real.log 2 + 2 * a * Real.log a := by
    intro a ha
    by_cases ha0 : a = 0
    · simp [ha0]
    · have ha_pos : 0 < a := lt_of_le_of_ne ha (Ne.symm ha0)
      rw [Real.log_mul (by norm_num) ha_pos.ne']; ring
  have hsum_nat : (gNat x (-x) t ε 1 + gNat x (-x) t ε (-1)) / 2 =
      ε * Real.log 2 - binEntH x * Real.log 2 +
      (binEntH t + (1 - ε) * binEntH (2 * m - 1)) * Real.log 2 := by
    rw [hg1, hgm1]
    have ha1 : ε + 2 * (1 - ε) * m = 2 * ((1 + x) / 2) := by dsimp [x]; ring
    have ha2 : ε + 2 * (1 - ε) * (1 - m) = 2 * ((1 - x) / 2) := by dsimp [x]; ring
    have ha3 : 2 * (1 - ε) * m = 2 * ((1 - ε) * m) := by ring
    have ha4 : 2 * (1 - ε) * (1 - m) = 2 * ((1 - ε) * (1 - m)) := by ring
    rw [ha1, ha2, ha3, ha4,
      hmul2_log ((1 + x) / 2) (by dsimp [x]; nlinarith),
      hmul2_log ((1 - x) / 2) (by dsimp [x]; nlinarith),
      hmul2_log ((1 - ε) * m) (by nlinarith),
      hmul2_log ((1 - ε) * (1 - m)) (by nlinarith)]
    have hsplit : ((1 - ε) * m) * Real.log ((1 - ε) * m) +
        ((1 - ε) * (1 - m)) * Real.log ((1 - ε) * (1 - m)) =
        (1 - ε) * Real.log (1 - ε) +
        (1 - ε) * (m * Real.log m + (1 - m) * Real.log (1 - m)) := by
      by_cases h1e : 1 - ε = 0
      · simp [h1e]
      · have h1e_pos : 0 < 1 - ε := lt_of_le_of_ne (by linarith) (Ne.symm h1e)
        have h1 : ((1 - ε) * m) * Real.log ((1 - ε) * m) =
            m * ((1 - ε) * Real.log (1 - ε)) + (1 - ε) * (m * Real.log m) := by
          by_cases hm : m = 0
          · simp [hm]
          · rw [Real.log_mul h1e_pos.ne' (lt_of_le_of_ne hm0 (Ne.symm hm)).ne']; ring
        have h2 : ((1 - ε) * (1 - m)) * Real.log ((1 - ε) * (1 - m)) =
            (1 - m) * ((1 - ε) * Real.log (1 - ε)) + (1 - ε) * ((1 - m) * Real.log (1 - m)) := by
          rw [Real.log_mul h1e_pos.ne' (by linarith : 0 < 1 - m).ne']; ring
        rw [h1, h2]; ring
    unfold binEntH binEntNat
    have ht1 : (1 + t) / 2 = ε := by dsimp [t]; ring
    have hm_1 : (1 + (2 * m - 1)) / 2 = m := by ring
    have hx_1 : 1 - (1 + x) / 2 = (1 - x) / 2 := by ring
    rw [ht1, hm_1, hx_1]
    simp only [Real.negMulLog]
    field_simp [hlog2_ne]
    linarith only [hsplit]
  have hdiv : (gNat x (-x) t ε 1 + gNat x (-x) t ε (-1)) / (2 * Real.log 2) =
      ((gNat x (-x) t ε 1 + gNat x (-x) t ε (-1)) / 2) / Real.log 2 := by ring
  dsimp only
  rw [hdiv, hsum_nat]
  field_simp [hlog2_ne]
  ring

/-- **Eq. (14)** plus exact boundary formulas `D_0(X_3) = ε` and
`D_{π/2}(X_3) = h(√(x² + ε²)) + h(x) - h(t) - (1 - ε) h(2 m - 1)`. -/
theorem x3State_eq14_and_boundaries {m ε : ℝ} (hm0 : 0 ≤ m) (hm1 : 2 * m ≤ 1)
    (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1) :
    let X := x3State m ε hm0 hm1 hε0 hε1
    projDiscordA_bit X = ⨅ θ : ℝ, x3AngleDiscord m ε θ ∧
    x3AngleDiscord m ε 0 = ε ∧
    x3AngleDiscord m ε (Real.pi / 2) =
      binEntH (Real.sqrt (((1 - ε) * (2 * m - 1)) ^ 2 + ε ^ 2)) +
        binEntH ((1 - ε) * (2 * m - 1)) - binEntH (2 * ε - 1) -
        (1 - ε) * binEntH (2 * m - 1) := by
  intro X
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := hlog2_pos.ne'
  obtain ⟨hx, hy, ht, hs, _, hsu⟩ := x3State_pauli_params m ε
  obtain ⟨htrR, hSX⟩ := x3State_entropy_and_marginal hm0 hm1 hε0 hε1
  have h12_nn : (0 : ℝ) ^ 2 ≤ ((1 - ε) * m) * ((1 - ε) * (1 - m)) := by
    have h1e : 0 ≤ 1 - ε := by linarith
    have h1m : 0 ≤ 1 - m := by linarith
    rw [zero_pow (by norm_num)]; positivity
  have hinf := (realXState_projDiscordA_eq_inf (ε / 2) ((1 - ε) * m) ((1 - ε) * (1 - m)) (ε / 2)
    (ε / 2) 0 (by linarith) (by nlinarith) (by nlinarith) (by linarith) (by ring)
    (by nlinarith) h12_nn hsu).2
  have hinf_eq : projDiscordA_bit X = ⨅ θ : ℝ, x3AngleDiscord m ε θ := by
    change projDiscordA_bit (xStateMState _ _ _ _ _ _ _ _ _ _ _ _ _) = _
    rw [hinf]
    simp only [hx, hy, ht, hs]
    change (Sᵥₙ X.traceRight - Sᵥₙ X + ⨅ θ : ℝ, _) / Real.log 2 = _
    rw [htrR, hSX]
    set C : ℝ := binEntH ((1 - ε) * (2 * m - 1)) - binEntH (2 * ε - 1) -
        (1 - ε) * binEntH (2 * m - 1)
    have hnonneg_g : ∀ θ : ℝ, 0 ≤
        (gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (Real.cos θ) +
         gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (-Real.cos θ)) / 2 := by
      intro θ
      have h := realXState_projMeas_xz_exact (ε / 2) ((1 - ε) * m) ((1 - ε) * (1 - m)) (ε / 2)
        (ε / 2) 0 (by linarith) (by nlinarith) (by nlinarith) (by linarith) (by ring)
        (by nlinarith) h12_nn hsu θ
      simp only [hx, hy, ht, hs] at h
      rw [← h]
      exact Finset.sum_nonneg fun k _ => mul_nonneg (povmOutcomeProb _ _ k).zero_le (Sᵥₙ_nonneg _)
    have hbdd : BddBelow (Set.range fun θ : ℝ =>
        (gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (Real.cos θ) +
         gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (-Real.cos θ)) / 2) :=
      ⟨0, by rintro _ ⟨θ, rfl⟩; exact hnonneg_g θ⟩
    have hbdd_D : BddBelow (Set.range fun θ : ℝ => x3AngleDiscord m ε θ) := by
      refine ⟨C, ?_⟩
      rintro _ ⟨θ, rfl⟩
      have h0 := hnonneg_g θ
      unfold x3AngleDiscord
      have : 0 ≤ (gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (Real.cos θ) +
          gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (-Real.cos θ)) /
          (2 * Real.log 2) := by
        rw [show (gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (Real.cos θ) +
          gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (-Real.cos θ)) /
          (2 * Real.log 2) =
          ((gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (Real.cos θ) +
          gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (-Real.cos θ)) / 2) /
          Real.log 2 by ring]
        exact div_nonneg h0 hlog2_pos.le
      dsimp only [C]; linarith
    have hshift : ((C * Real.log 2) + ⨅ θ : ℝ,
        (gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (Real.cos θ) +
         gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (-Real.cos θ)) / 2) /
        Real.log 2 = ⨅ θ : ℝ, x3AngleDiscord m ε θ := by
      apply le_antisymm
      · refine le_ciInf fun θ => ?_
        have hle := ciInf_le hbdd θ
        have hdiv : ((C * Real.log 2) +
            (gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (Real.cos θ) +
             gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (-Real.cos θ)) / 2) /
            Real.log 2 = x3AngleDiscord m ε θ := by
          unfold x3AngleDiscord; dsimp only [C]; field_simp [hlog2_ne]; ring
        rw [← hdiv]
        exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le
      · rw [le_div_iff₀ hlog2_pos]
        have hle_inf : (⨅ θ : ℝ, x3AngleDiscord m ε θ) * Real.log 2 - C * Real.log 2 ≤
            ⨅ θ : ℝ, (gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (Real.cos θ) +
             gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (-Real.cos θ)) / 2 := by
          refine le_ciInf fun θ => ?_
          have hle := ciInf_le hbdd_D θ
          have hmul : x3AngleDiscord m ε θ * Real.log 2 - C * Real.log 2 =
              (gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (Real.cos θ) +
               gNat ((1 - ε) * (2 * m - 1)) (-((1 - ε) * (2 * m - 1))) (2 * ε - 1) ε (-Real.cos θ)) / 2 := by
            unfold x3AngleDiscord; dsimp only [C]; field_simp [hlog2_ne]; ring
          have hstep := mul_le_mul_of_nonneg_right hle hlog2_pos.le
          linarith
        linarith
    convert hshift using 2
    dsimp [C]; ring
  have hDpi2 : x3AngleDiscord m ε (Real.pi / 2) =
      binEntH (Real.sqrt (((1 - ε) * (2 * m - 1)) ^ 2 + ε ^ 2)) +
        binEntH ((1 - ε) * (2 * m - 1)) - binEntH (2 * ε - 1) -
        (1 - ε) * binEntH (2 * m - 1) := by
    unfold x3AngleDiscord
    rw [Real.cos_pi_div_two, neg_zero]
    set x := (1 - ε) * (2 * m - 1)
    set t := 2 * ε - 1
    have hg0 : gNat x (-x) t ε 0 = binEntH (Real.sqrt (x ^ 2 + ε ^ 2)) * Real.log 2 := by
      unfold gNat deltaSq binEntH binEntNat
      dsimp only
      have hsq : (1 - (0 : ℝ) ^ 2) * ε ^ 2 + (-x + 0 * t) ^ 2 = x ^ 2 + ε ^ 2 := by ring
      have h10 : 1 + x * 0 = 1 := by ring
      have h1m : 1 - (1 + Real.sqrt (x ^ 2 + ε ^ 2)) / 2 = (1 - Real.sqrt (x ^ 2 + ε ^ 2)) / 2 := by
        ring
      rw [hsq, h10, h1m, Real.negMulLog_one, sub_zero]
      field_simp [hlog2_ne]
    dsimp only
    rw [hg0]
    field_simp [hlog2_ne]
    ring
  exact ⟨hinf_eq, x3AngleDiscord_zero hm0 hm1 hε0 hε1, hDpi2⟩

/-! ## Section 2: Universal Existence of the `X_m` Curve in the White Region (Eq. (15)) -/

/-- If `g` is concave on `[-1, 1]` and satisfies `g(0) = (g(1) + g(-1)) / 2`, then `g` is
affine on `[-1, 1]`, so any second derivative at `0` must be `0`. -/
private lemma concave_midpoint_eq_implies_deriv2_zero {g g' : ℝ → ℝ} {g''0 : ℝ}
    (hconc : ConcaveOn ℝ (Set.Icc (-1) 1) g)
    (hmid : g 0 = (g 1 + g (-1)) / 2)
    (hdiff : ∀ n ∈ Set.Ioo (-1 : ℝ) 1, HasDerivAt g (g' n) n)
    (hdiff2 : HasDerivAt g' g''0 0) : g''0 = 0 := by
  let h : ℝ → ℝ := fun n => g n - ((g 1 + g (-1)) / 2 + ((g 1 - g (-1)) / 2) * n)
  have hh0 : h 0 = 0 := by dsimp [h]; linarith
  have hh1 : h 1 = 0 := by dsimp [h]; ring
  have hhm1 : h (-1) = 0 := by dsimp [h]; ring
  have hh_nonneg : ∀ n ∈ Set.Icc (-1 : ℝ) 1, 0 ≤ h n := by
    intro n ⟨hn1, hn2⟩
    have hc := hconc.2 (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
      (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
      (show (0 : ℝ) ≤ (1 + n) / 2 by linarith) (show (0 : ℝ) ≤ (1 - n) / 2 by linarith) (by ring)
    simp only [smul_eq_mul] at hc
    rw [show (1 + n) / 2 * 1 + (1 - n) / 2 * -1 = n by ring] at hc
    dsimp [h]; linarith
  have hh_zero : ∀ n ∈ Set.Ioo (-1 : ℝ) 1, h n = 0 := by
    intro n ⟨hn1, hn2⟩
    apply le_antisymm _ (hh_nonneg n ⟨hn1.le, hn2.le⟩)
    rcases le_total 0 n with hn0 | hn0
    · by_cases h0 : n = 0
      · rw [h0, hh0]
      · have hn_pos : 0 < n := lt_of_le_of_ne hn0 (Ne.symm h0)
        have hden : 0 < 1 + n := by linarith
        have hc := hconc.2 (show n ∈ Set.Icc (-1) 1 from ⟨hn1.le, hn2.le⟩)
          (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
          (show (0 : ℝ) ≤ 1 / (1 + n) by positivity)
          (show (0 : ℝ) ≤ n / (1 + n) by positivity)
          (by field_simp [hden.ne'])
        simp only [smul_eq_mul] at hc
        rw [show 1 / (1 + n) * n + n / (1 + n) * -1 = 0 by field_simp [hden.ne']; ring] at hc
        have hlin : (1 / (1 + n)) * h n ≤ h 0 := by
          dsimp [h]
          have hlin_id : 1 / (1 + n) * ((g 1 + g (-1)) / 2 + (g 1 - g (-1)) / 2 * n) +
              n / (1 + n) * ((g 1 + g (-1)) / 2 + (g 1 - g (-1)) / 2 * -1) =
              (g 1 + g (-1)) / 2 + (g 1 - g (-1)) / 2 * 0 := by field_simp [hden.ne']; ring
          have hm1_eq : g (-1) = (g 1 + g (-1)) / 2 + (g 1 - g (-1)) / 2 * -1 := by ring
          linarith [hc, hlin_id, hm1_eq]
        rw [hh0] at hlin
        nlinarith [div_pos one_pos hden]
    · have hn_neg : n < 0 ∨ n = 0 := lt_or_eq_of_le hn0
      rcases hn_neg with hn_neg | rfl
      · have hden : 0 < 1 - n := by linarith
        have hc := hconc.2 (show n ∈ Set.Icc (-1) 1 from ⟨hn1.le, hn2.le⟩)
          (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
          (show (0 : ℝ) ≤ 1 / (1 - n) by positivity)
          (show (0 : ℝ) ≤ (-n) / (1 - n) by exact div_nonneg (by linarith) hden.le)
          (by field_simp [hden.ne']; ring)
        simp only [smul_eq_mul] at hc
        rw [show 1 / (1 - n) * n + (-n) / (1 - n) * 1 = 0 by field_simp [hden.ne']; ring] at hc
        have hlin : (1 / (1 - n)) * h n ≤ h 0 := by
          dsimp [h]
          have hlin_id : 1 / (1 - n) * ((g 1 + g (-1)) / 2 + (g 1 - g (-1)) / 2 * n) +
              (-n) / (1 - n) * ((g 1 + g (-1)) / 2 + (g 1 - g (-1)) / 2 * 1) =
              (g 1 + g (-1)) / 2 + (g 1 - g (-1)) / 2 * 0 := by field_simp [hden.ne']; ring
          have h1_eq : g 1 = (g 1 + g (-1)) / 2 + (g 1 - g (-1)) / 2 * 1 := by ring
          linarith [hc, hlin_id, h1_eq]
        rw [hh0] at hlin
        nlinarith [div_pos one_pos hden]
      · rw [hh0]
  have hg'_const : g' =ᶠ[nhds 0] fun _ => (g 1 - g (-1)) / 2 := by
    filter_upwards [IsOpen.mem_nhds isOpen_Ioo (show (0 : ℝ) ∈ Set.Ioo (-1) 1 by norm_num)] with n hn
    have hdh : HasDerivAt h (g' n - (g 1 - g (-1)) / 2) n := by
      have hlin : HasDerivAt (fun z => (g 1 + g (-1)) / 2 + ((g 1 - g (-1)) / 2) * z)
          ((g 1 - g (-1)) / 2) n := by
        have h1 : HasDerivAt (fun z => (g 1 + g (-1)) / 2 + ((g 1 - g (-1)) / 2) * z)
            (0 + ((g 1 - g (-1)) / 2) * 1) n :=
          (hasDerivAt_const n ((g 1 + g (-1)) / 2)).fun_add
            ((hasDerivAt_id' n).const_mul ((g 1 - g (-1)) / 2))
        simpa only [zero_add, mul_one] using h1
      exact (hdiff n hn).sub hlin
    have hh_ev : h =ᶠ[nhds n] fun _ => (0 : ℝ) := by
      filter_upwards [IsOpen.mem_nhds isOpen_Ioo hn] with q hq using hh_zero q hq
    have h0 : g' n - (g 1 - g (-1)) / 2 = 0 :=
      hdh.unique (hh_ev.hasDerivAt_iff.mpr (hasDerivAt_const n (0 : ℝ)))
    linarith
  exact hdiff2.unique (hg'_const.hasDerivAt_iff.mpr (hasDerivAt_const 0 ((g 1 - g (-1)) / 2)))

/-- Helper: for any interior `X_3(m, ε)` (`0 < m < 1/2`, `0 < ε < 1`), the smooth-domain
conditions `1 + x n > 0`, `Δ(n) > 0`, `(1 + x n - √Δ(n))/2 > 0` hold on `(-1, 1)`. -/
private lemma x3State_interior_dom {m ε : ℝ} (hm0 : 0 < m) (hm1 : 2 * m < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let x := (1 - ε) * (2 * m - 1)
    let t := 2 * ε - 1
    ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
      0 < 1 + x * n ∧ 0 < deltaSq (-x) t ε n ∧
      0 < (1 + x * n - Real.sqrt (deltaSq (-x) t ε n)) / 2 := by
  intro x t n ⟨hn1, hn2⟩
  obtain ⟨hx, hy, ht, _, _, _⟩ := x3State_pauli_params m ε
  have h1mn2 : 0 < 1 - n ^ 2 := by nlinarith only [hn1, hn2]
  have h1m : 0 < 1 - m := by linarith
  have h1e : 0 < 1 - ε := by linarith
  have hx_lt1 : |x| < 1 := by
    rw [abs_lt]; dsimp only [x]; constructor <;> nlinarith only [hm0, hm1, hε0, hε1]
  have hp : 0 < 1 + x * n := by
    have hab : |x * n| < 1 := by
      rw [abs_mul]
      calc |x| * |n| ≤ |x| * 1 := mul_le_mul_of_nonneg_left (abs_le.mpr ⟨hn1.le, hn2.le⟩) (abs_nonneg _)
        _ < 1 := by linarith
    linarith [(abs_lt.mp hab).1]
  have hD : 0 < deltaSq (-x) t ε n := by
    unfold deltaSq; linarith only [mul_pos h1mn2 (sq_pos_of_pos hε0), sq_nonneg (-x + n * t)]
  have hD_lt : deltaSq (-x) t ε n < (1 + x * n) ^ 2 := by
    have hprod_pos : 0 < ((1 - ε) * m) * ((1 - ε) * (1 - m)) := by positivity
    have hbounds := realXState_p_and_delta_bounds (ε / 2) ((1 - ε) * m) ((1 - ε) * (1 - m))
      (ε / 2) (ε / 2) (Real.sqrt (((1 - ε) * m) * ((1 - ε) * (1 - m))))
      (by linarith) (by positivity) (by positivity) (by linarith) (by ring) (by nlinarith)
      (by rw [Real.sq_sqrt hprod_pos.le]) hn1.le hn2.le
    simp only [hx, hy, ht] at hbounds
    have hs_ext : sParam (ε / 2) (Real.sqrt (((1 - ε) * m) * ((1 - ε) * (1 - m)))) =
        ε + 2 * Real.sqrt (((1 - ε) * m) * ((1 - ε) * (1 - m))) := by
      unfold sParam; ring
    have hrt_ext : 0 < Real.sqrt (((1 - ε) * m) * ((1 - ε) * (1 - m))) :=
      Real.sqrt_pos.mpr hprod_pos
    rw [hs_ext] at hbounds
    have hdiff : deltaSq (-x) t (ε + 2 * Real.sqrt (((1 - ε) * m) * ((1 - ε) * (1 - m)))) n -
        deltaSq (-x) t ε n =
        (1 - n ^ 2) * ((ε + 2 * Real.sqrt (((1 - ε) * m) * ((1 - ε) * (1 - m)))) ^ 2 - ε ^ 2) := by
      unfold deltaSq; ring
    have hpos : 0 < (1 - n ^ 2) *
        ((ε + 2 * Real.sqrt (((1 - ε) * m) * ((1 - ε) * (1 - m)))) ^ 2 - ε ^ 2) :=
      mul_pos h1mn2 (by nlinarith only [hε0, hrt_ext])
    linarith only [hbounds.2.2, hdiff, hpos]
  have hsq : Real.sqrt (deltaSq (-x) t ε n) < 1 + x * n := by
    rw [← Real.sqrt_sq hp.le]; exact Real.sqrt_lt_sqrt hD.le hD_lt
  exact ⟨hp, hD, by linarith only [hsq]⟩

/-- Helper: at the `B_Z = 0` boundary `ε_Z(m) = 2m(1 - m) / (1 + 2m(1 - m))`, `D_{π/2} > D_0`. -/
private lemma x3State_eq15_pos_at_εZ {m : ℝ} (hm0 : 0 < m) (hm1 : 2 * m < 1) :
    let εZ := 2 * m * (1 - m) / (1 + 2 * m * (1 - m))
    0 < x3AngleDiscord m εZ (Real.pi / 2) - εZ := by
  intro εZ
  have h1m : 0 < 1 - m := by linarith
  have hprod_pos : 0 < m * (1 - m) := mul_pos hm0 h1m
  have hprod_lt : m * (1 - m) < 1 / 4 := by nlinarith
  have hεZ_pos : 0 < εZ := div_pos (by positivity) (by positivity)
  have hεZ_lt1 : εZ < 1 := by
    dsimp only [εZ]; rw [div_lt_one (by positivity)]; linarith
  have h1e : 0 < 1 - εZ := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBZ0 : bZ m εZ = 0 := by
    unfold bZ; dsimp only [εZ]
    have hden : 1 + 2 * m * (1 - m) ≠ 0 := by positivity
    have h1e_eq : 1 - 2 * m * (1 - m) / (1 + 2 * m * (1 - m)) = 1 / (1 + 2 * m * (1 - m)) := by
      field_simp [hden]; ring
    rw [h1e_eq]; field_simp [hden]; ring
  obtain ⟨hx, hy, ht, hs, _, hsu⟩ := x3State_pauli_params m εZ
  set xZ := (1 - εZ) * (2 * m - 1)
  set tZ := 2 * εZ - 1
  have hcond1 := (x3State_cond_equiv hm0.le hm1.le hεZ_pos.le hεZ_lt1).2.1.mp hBZ0.le
  have hty : (-xZ) ^ 2 + εZ ^ 2 ≤ tZ ^ 2 := by
    have h := ((realXState_cond1_iff (εZ / 2) ((1 - εZ) * m) ((1 - εZ) * (1 - m)) (εZ / 2)
      (εZ / 2) 0).2 hsu).mp hcond1
    simpa only [hy, ht, hs, xZ, tZ] using h
  have hty_eq : (-xZ) ^ 2 + εZ ^ 2 = tZ ^ 2 := by
    have heq : εZ / (1 - εZ) = 2 * m * (1 - m) := by unfold bZ at hBZ0; linarith
    have hε_eq : εZ = 2 * m * (1 - m) * (1 - εZ) := by
      rw [div_eq_iff h1e.ne'] at heq; exact heq
    dsimp only [xZ, tZ]; nlinarith only [hε_eq]
  have h12_nn : (0 : ℝ) ^ 2 ≤ ((1 - εZ) * m) * ((1 - εZ) * (1 - m)) := by
    rw [zero_pow (by norm_num)]; positivity
  have hconc := realXState_gNat_concave_of_cond1 (εZ / 2) ((1 - εZ) * m) ((1 - εZ) * (1 - m))
    (εZ / 2) (εZ / 2) 0 (by linarith) (by positivity) (by positivity) (by linarith) (by ring)
    (by nlinarith) h12_nn (by simpa only [hy, ht, hs, xZ, tZ] using hty)
  simp only [hx, hy, ht, hs] at hconc
  have hge : (gNat xZ (-xZ) tZ εZ 1 + gNat xZ (-xZ) tZ εZ (-1)) / 2 ≤ gNat xZ (-xZ) tZ εZ 0 := by
    have h := hconc.2 (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
      (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * -1 = 0 by norm_num] at h
    linarith
  have hdiff_eq : x3AngleDiscord m εZ (Real.pi / 2) - εZ =
      (gNat xZ (-xZ) tZ εZ 0 -
        (gNat xZ (-xZ) tZ εZ 1 + gNat xZ (-xZ) tZ εZ (-1)) / 2) / Real.log 2 := by
    have h0 := x3AngleDiscord_zero hm0.le hm1.le hεZ_pos.le hεZ_lt1.le
    conv_lhs => arg 2; rw [← h0]
    unfold x3AngleDiscord
    rw [Real.cos_pi_div_two, Real.cos_zero, neg_zero]
    dsimp only [xZ, tZ]; ring
  rw [hdiff_eq]
  apply div_pos _ hlog2_pos
  apply lt_of_le_of_ne (by linarith)
  intro heq0
  have hmid : gNat xZ (-xZ) tZ εZ 0 = (gNat xZ (-xZ) tZ εZ 1 + gNat xZ (-xZ) tZ εZ (-1)) / 2 := by
    linarith
  have hdomZ := x3State_interior_dom hm0 hm1 hεZ_pos hεZ_lt1
  have hdiff : ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (gNat xZ (-xZ) tZ εZ) (gNatDeriv xZ (-xZ) tZ εZ n) n := fun n hn => by
    obtain ⟨hp, hD, hgm⟩ := hdomZ n hn
    exact (gNat_hasDerivAt_first_and_second hp hD hgm).1
  obtain ⟨hp0, hD0, hgm0⟩ := hdomZ 0 (by norm_num)
  have hdiff2 := (gNat_hasDerivAt_first_and_second hp0 hD0 hgm0).2
  have hg2_zero : gNatSecond xZ (-xZ) tZ εZ 0 = 0 :=
    concave_midpoint_eq_implies_deriv2_zero hconc hmid hdiff hdiff2
  have hg2_neg : gNatSecond xZ (-xZ) tZ εZ 0 < 0 := by
    have hεZ_lt13 : εZ < 1 / 3 := by
      dsimp only [εZ]; rw [div_lt_iff₀ (by positivity)]; linarith only [hprod_lt]
    have htZ_neg : tZ < 0 := by dsimp only [tZ]; linarith only [hεZ_lt13]
    have hxZ_neg : xZ < 0 := by dsimp only [xZ]; nlinarith only [hm1, h1e]
    have h1t_pos : 0 < 1 + tZ := by dsimp only [tZ]; linarith only [hεZ_pos]
    have hD0_eq : deltaSq (-xZ) tZ εZ 0 = (-tZ) ^ 2 := by unfold deltaSq; linarith only [hty_eq]
    have hsq_eq : Real.sqrt (deltaSq (-xZ) tZ εZ 0) = -tZ := by
      rw [hD0_eq, Real.sqrt_sq (by linarith only [htZ_neg])]
    unfold gNatSecond
    dsimp only
    rw [hsq_eq]
    have hsub0 : tZ ^ 2 - (-xZ) ^ 2 - εZ ^ 2 = 0 := by linarith only [hty_eq]
    have htZ_ne : tZ ≠ 0 := htZ_neg.ne
    have hterm2 : εZ ^ 2 * (tZ ^ 2 - (-xZ) ^ 2 - εZ ^ 2) / (2 * (-tZ) ^ 3) *
        Real.log ((1 + xZ * 0 + -tZ) / 2 / ((1 + xZ * 0 - -tZ) / 2)) = 0 := by
      rw [hsub0]; ring
    rw [hterm2, sub_zero]
    have hnum_eq : ((1 + xZ * 0 - -tZ) / 2 * ((xZ + (-0 * εZ ^ 2 + tZ * (-xZ + 0 * tZ)) / -tZ) / 2) -
        (1 + xZ * 0 + -tZ) / 2 * ((xZ - (-0 * εZ ^ 2 + tZ * (-xZ + 0 * tZ)) / -tZ) / 2)) =
        (1 + tZ) / 2 * xZ := by field_simp [htZ_ne]; ring
    rw [hnum_eq]
    have hnum_pos : 0 < ((1 + tZ) / 2 * xZ) ^ 2 := by
      have hne : (1 + tZ) / 2 * xZ ≠ 0 := by nlinarith only [h1t_pos, hxZ_neg]
      exact sq_pos_of_ne_zero hne
    have hden_pos : 0 < (1 + xZ * 0) * ((1 + xZ * 0 + -tZ) / 2) * ((1 + xZ * 0 - -tZ) / 2) := by
      have ha : 1 + xZ * 0 = 1 := by ring
      rw [ha]; nlinarith only [htZ_neg, h1t_pos]
    exact neg_lt_zero.mpr (div_pos hnum_pos hden_pos)
  linarith only [hg2_zero, hg2_neg]

/-- Helper: at the `B_X = 0` boundary `ε_X(m) = √(m(1 - m)) / (1 + √(m(1 - m)))`, `D_{π/2} < D_0`. -/
private lemma x3State_eq15_neg_at_εX {m : ℝ} (hm0 : 0 < m) (hm1 : 2 * m < 1) :
    let εX := Real.sqrt (m * (1 - m)) / (1 + Real.sqrt (m * (1 - m)))
    x3AngleDiscord m εX (Real.pi / 2) - εX < 0 := by
  intro εX
  have h1m : 0 < 1 - m := by linarith
  have hprod_pos : 0 < m * (1 - m) := mul_pos hm0 h1m
  have hprod_lt : m * (1 - m) < 1 / 4 := by nlinarith
  have hrt_pos : 0 < Real.sqrt (m * (1 - m)) := Real.sqrt_pos.mpr hprod_pos
  have hrt_lt : Real.sqrt (m * (1 - m)) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt hprod_pos.le (by linarith)
  have h2p_lt_rt : 2 * m * (1 - m) < Real.sqrt (m * (1 - m)) := by
    have hsq : Real.sqrt (m * (1 - m)) ^ 2 = m * (1 - m) := Real.sq_sqrt hprod_pos.le
    nlinarith only [hsq, hrt_pos, hrt_lt]
  have hεX_pos : 0 < εX := div_pos hrt_pos (by positivity)
  have hεX_lt1 : εX < 1 := by dsimp only [εX]; rw [div_lt_one (by positivity)]; linarith
  have h1e : 0 < 1 - εX := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hBX0 : bX m εX = 0 := by
    unfold bX; dsimp only [εX]
    have hden : 1 + Real.sqrt (m * (1 - m)) ≠ 0 := by positivity
    have h1e_eq : 1 - Real.sqrt (m * (1 - m)) / (1 + Real.sqrt (m * (1 - m))) =
        1 / (1 + Real.sqrt (m * (1 - m))) := by field_simp [hden]; ring
    rw [h1e_eq]; field_simp [hden]; ring
  obtain ⟨hx, hy, ht, hs, _, hsu⟩ := x3State_pauli_params m εX
  set xX := (1 - εX) * (2 * m - 1)
  set tX := 2 * εX - 1
  have hcond2 := (x3State_cond_equiv hm0.le hm1.le hεX_pos.le hεX_lt1).1.mp hBX0.le
  have h12_nn : (0 : ℝ) ^ 2 ≤ ((1 - εX) * m) * ((1 - εX) * (1 - m)) := by
    rw [zero_pow (by norm_num)]; positivity
  have hconv := realXState_gNat_convex_of_cond2 (εX / 2) ((1 - εX) * m) ((1 - εX) * (1 - m))
    (εX / 2) (εX / 2) 0 (by linarith) (by positivity) (by positivity) (by linarith) (by ring)
    (by nlinarith) h12_nn hsu hcond2
  simp only [hx, hy, ht, hs] at hconv
  have hle : gNat xX (-xX) tX εX 0 ≤ (gNat xX (-xX) tX εX 1 + gNat xX (-xX) tX εX (-1)) / 2 := by
    have h := hconv.2 (by norm_num : (1 : ℝ) ∈ Set.Icc (-1) 1)
      (by norm_num : (-1 : ℝ) ∈ Set.Icc (-1) 1)
      (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
    simp only [smul_eq_mul] at h
    rw [show (1 / 2 : ℝ) * 1 + 1 / 2 * -1 = 0 by norm_num] at h
    linarith
  have hdiff_eq : x3AngleDiscord m εX (Real.pi / 2) - εX =
      (gNat xX (-xX) tX εX 0 -
        (gNat xX (-xX) tX εX 1 + gNat xX (-xX) tX εX (-1)) / 2) / Real.log 2 := by
    have h0 := x3AngleDiscord_zero hm0.le hm1.le hεX_pos.le hεX_lt1.le
    conv_lhs => arg 2; rw [← h0]
    unfold x3AngleDiscord
    rw [Real.cos_pi_div_two, Real.cos_zero, neg_zero]
    dsimp only [xX, tX]; ring
  rw [hdiff_eq]
  apply div_neg_of_neg_of_pos _ hlog2_pos
  apply lt_of_le_of_ne (by linarith)
  intro heq0
  have hmid : (-gNat xX (-xX) tX εX 0) =
      ((-gNat xX (-xX) tX εX 1) + (-gNat xX (-xX) tX εX (-1))) / 2 := by linarith
  have hdomX := x3State_interior_dom hm0 hm1 hεX_pos hεX_lt1
  have hdiff : ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
      HasDerivAt (fun z => -gNat xX (-xX) tX εX z) (-gNatDeriv xX (-xX) tX εX n) n := fun n hn => by
    obtain ⟨hp, hD, hgm⟩ := hdomX n hn
    exact (gNat_hasDerivAt_first_and_second hp hD hgm).1.neg
  obtain ⟨hp0, hD0, hgm0⟩ := hdomX 0 (by norm_num)
  have hdiff2 := (gNat_hasDerivAt_first_and_second hp0 hD0 hgm0).2.neg
  have hg2_zero : -gNatSecond xX (-xX) tX εX 0 = 0 :=
    concave_midpoint_eq_implies_deriv2_zero hconv.neg hmid hdiff hdiff2
  have heq_rt : εX = (1 - εX) * Real.sqrt (m * (1 - m)) := by
    unfold bX at hBX0
    have h := sub_eq_zero.mp hBX0
    rw [eq_div_iff h1e.ne'] at h; linarith
  have hyt_pos : 0 < (-xX) ^ 2 + εX ^ 2 - tX ^ 2 := by
    have h2m_lt : 2 * m * (1 - m) * (1 - εX) < εX := by
      conv_rhs => rw [heq_rt, mul_comm (1 - εX)]
      exact mul_lt_mul_of_pos_right h2p_lt_rt h1e
    have hBZ_pos : 0 < bZ m εX := by
      unfold bZ; rw [sub_pos, lt_div_iff₀ h1e]; exact h2m_lt
    have hnot1 : ¬ ((|(0 : ℝ)| + |εX / 2|) ^ 2 ≤
        (εX / 2 - (1 - εX) * m) * (εX / 2 - (1 - εX) * (1 - m))) := by
      intro hc
      have := (x3State_cond_equiv hm0.le hm1.le hεX_pos.le hεX_lt1).2.1.mpr hc
      linarith
    have hnot_ty : ¬ ((-xX) ^ 2 + εX ^ 2 ≤ tX ^ 2) := by
      intro hle_ty
      apply hnot1
      exact ((realXState_cond1_iff (εX / 2) ((1 - εX) * m) ((1 - εX) * (1 - m)) (εX / 2)
        (εX / 2) 0).2 hsu).mpr (by simpa only [hy, ht, hs, xX, tX] using hle_ty)
    linarith
  have hg2_fac := gNat_second_eq_phi_sub_K0 (εX / 2) ((1 - εX) * m) ((1 - εX) * (1 - m))
    (εX / 2) (εX / 2) 0 0 (by linarith) (by positivity) (by positivity) (by linarith) (by ring)
    (by simpa only [hx, xX] using hp0)
    (by simpa only [hy, ht, hs, xX, tX] using hD0)
    (by simpa only [hx, hy, ht, hs, xX, tX] using hgm0)
    (by rw [hs]; exact hεX_pos.ne')
    (by simpa only [hy, ht, hs, xX, tX] using hyt_pos)
  simp only [hx, hy, ht, hs] at hg2_fac
  have hk0_zero : k0Const (εX / 2) ((1 - εX) * m) ((1 - εX) * (1 - m)) (εX / 2) (εX / 2) 0 = 0 := by
    unfold k0Const sMinus
    rw [hs]
    have hsq1 : Real.sqrt (εX / 2 * (εX / 2)) = εX / 2 := Real.sqrt_mul_self (by linarith)
    have hsq2 : Real.sqrt ((1 - εX) * m * ((1 - εX) * (1 - m))) = εX := by
      rw [show (1 - εX) * m * ((1 - εX) * (1 - m)) = ((1 - εX) * (1 - εX)) * (m * (1 - m)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul_self h1e.le, ← heq_rt]
    rw [hsq1, hsq2]
    have hab : |εX / 2 - εX| = εX / 2 := by
      rw [show εX / 2 - εX = -(εX / 2) by ring, abs_neg, abs_of_nonneg (by linarith)]
    rw [hab]; ring
  rw [hk0_zero, sub_zero] at hg2_fac
  have hu0_pos : 0 < Real.sqrt (deltaSq (-xX) tX εX 0) / (1 + xX * 0) :=
    div_pos (Real.sqrt_pos.mpr hD0) hp0
  have hu0_lt1 : Real.sqrt (deltaSq (-xX) tX εX 0) / (1 + xX * 0) < 1 :=
    (div_lt_one hp0).mpr (by linarith only [hgm0])
  have hphi_pos := phiFunc_pos hu0_pos hu0_lt1
  have hp2D_pos : 0 < (1 + xX * 0) ^ 2 - deltaSq (-xX) tX εX 0 := by
    have hsq2 : Real.sqrt (deltaSq (-xX) tX εX 0) ^ 2 = deltaSq (-xX) tX εX 0 := Real.sq_sqrt hD0.le
    nlinarith only [hsq2, hgm0, Real.sqrt_pos.mpr hD0]
  have hg2_pos : 0 < gNatSecond xX (-xX) tX εX 0 := by
    change 0 < gNatSecond ((1 - εX) * (2 * m - 1)) (-((1 - εX) * (2 * m - 1))) (2 * εX - 1) εX 0
    rw [hg2_fac]
    exact mul_pos (div_pos (mul_pos (sq_pos_of_pos hεX_pos) hyt_pos) (mul_pos hp0 hp2D_pos)) hphi_pos
  linarith only [hg2_zero, hg2_pos]

/-- **Universal White-Region Existence of `X_m` (Eq. (15) & Fig. 1)**:
For EVERY `m ∈ (0, 1/2)`, let `ε_Z(m) = 2m(1 - m) / (1 + 2m(1 - m))` and
`ε_X(m) = √(m(1 - m)) / (1 + √(m(1 - m)))`. Then `0 < ε_Z(m) < ε_X(m) < 1/3`, and there exists
`ε ∈ (ε_Z(m), ε_X(m))` strictly inside the white region (`B_X(m, ε) > 0 ∧ B_Z(m, ε) > 0`)
solving Eq. (15) `D_{π/2}(X_3(m, ε)) = D_0(X_3(m, ε)) = ε`. -/
theorem x3State_xm_exists_in_white_region {m : ℝ} (hm0 : 0 < m) (hm1 : 2 * m < 1) :
    let εZ := 2 * m * (1 - m) / (1 + 2 * m * (1 - m))
    let εX := Real.sqrt (m * (1 - m)) / (1 + Real.sqrt (m * (1 - m)))
    0 < εZ ∧ εZ < εX ∧ εX < 1 / 3 ∧
    ∃ ε ∈ Set.Ioo εZ εX,
      0 < ε ∧ ε < 1 / 3 ∧ 0 < bX m ε ∧ 0 < bZ m ε ∧
      x3AngleDiscord m ε (Real.pi / 2) = ε := by
  intro εZ εX
  have h1m : 0 < 1 - m := by linarith
  have hprod_pos : 0 < m * (1 - m) := mul_pos hm0 h1m
  have hprod_lt : m * (1 - m) < 1 / 4 := by nlinarith
  have hrt_pos : 0 < Real.sqrt (m * (1 - m)) := Real.sqrt_pos.mpr hprod_pos
  have hrt_lt : Real.sqrt (m * (1 - m)) < 1 / 2 := by
    rw [show (1 / 2 : ℝ) = Real.sqrt ((1 / 2) ^ 2) by rw [Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_lt_sqrt hprod_pos.le (by linarith)
  have h2p_lt_rt : 2 * m * (1 - m) < Real.sqrt (m * (1 - m)) := by
    have hsq : Real.sqrt (m * (1 - m)) ^ 2 = m * (1 - m) := Real.sq_sqrt hprod_pos.le
    nlinarith only [hsq, hrt_pos, hrt_lt]
  have hεZ_pos : 0 < εZ := div_pos (by positivity) (by positivity)
  have hεZ_lt_εX : εZ < εX := by
    dsimp only [εZ, εX]
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith only [h2p_lt_rt]
  have hεX_lt : εX < 1 / 3 := by
    dsimp only [εX]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith only [hrt_lt]
  let φ : ℝ → ℝ := fun ε =>
    binEntH (Real.sqrt (((1 - ε) * (2 * m - 1)) ^ 2 + ε ^ 2)) +
      binEntH ((1 - ε) * (2 * m - 1)) - binEntH (2 * ε - 1) -
      (1 - ε) * binEntH (2 * m - 1) - ε
  have hφ_eq : ∀ ε ∈ Set.Icc εZ εX, φ ε = x3AngleDiscord m ε (Real.pi / 2) - ε := by
    intro ε ⟨hε_lo, hε_hi⟩
    rw [(x3State_eq14_and_boundaries hm0.le hm1.le (le_trans hεZ_pos.le hε_lo)
      (by linarith [hε_hi, hεX_lt])).2.2]
  have hcont_binEntH : Continuous binEntH := by
    unfold binEntH binEntNat
    refine Continuous.div_const ?_ _
    refine (Real.continuous_negMulLog.comp ?_).add (Real.continuous_negMulLog.comp ?_)
    · fun_prop
    · fun_prop
  have hφ_cont : ContinuousOn φ (Set.Icc εZ εX) := by
    refine Continuous.continuousOn ?_
    dsimp only [φ]
    refine ((((hcont_binEntH.comp (Real.continuous_sqrt.comp (by fun_prop))).add
      (hcont_binEntH.comp (by fun_prop))).sub
      (hcont_binEntH.comp (by fun_prop))).sub
      ((by fun_prop : Continuous fun ε : ℝ => 1 - ε).mul continuous_const)).sub continuous_id
  have hφ_εZ_pos : 0 < φ εZ := by
    rw [hφ_eq εZ ⟨le_rfl, hεZ_lt_εX.le⟩]
    exact x3State_eq15_pos_at_εZ hm0 hm1
  have hφ_εX_neg : φ εX < 0 := by
    rw [hφ_eq εX ⟨hεZ_lt_εX.le, le_rfl⟩]
    exact x3State_eq15_neg_at_εX hm0 hm1
  have hzero_mem : (0 : ℝ) ∈ Set.Ioo (φ εX) (φ εZ) := ⟨hφ_εX_neg, hφ_εZ_pos⟩
  obtain ⟨ε, hε_mem, hφε⟩ := intermediate_value_Ioo' hεZ_lt_εX.le hφ_cont hzero_mem
  have hε_pos : 0 < ε := lt_trans hεZ_pos hε_mem.1
  have hε_lt13 : ε < 1 / 3 := lt_trans hε_mem.2 hεX_lt
  have h1e_pos : 0 < 1 - ε := by linarith
  have hBX_pos : 0 < bX m ε := by
    unfold bX
    rw [sub_pos, div_lt_iff₀ h1e_pos]
    have hε_lt : ε < Real.sqrt (m * (1 - m)) / (1 + Real.sqrt (m * (1 - m))) := hε_mem.2
    rw [lt_div_iff₀ (by positivity)] at hε_lt
    linarith
  have hBZ_pos : 0 < bZ m ε := by
    unfold bZ
    rw [sub_pos, lt_div_iff₀ h1e_pos]
    have hε_gt : 2 * m * (1 - m) / (1 + 2 * m * (1 - m)) < ε := hε_mem.1
    rw [div_lt_iff₀ (by positivity)] at hε_gt
    linarith
  have heq15 : x3AngleDiscord m ε (Real.pi / 2) = ε := by
    have h := hφ_eq ε ⟨hε_mem.1.le, hε_mem.2.le⟩
    linarith
  exact ⟨hεZ_pos, hεZ_lt_εX, hεX_lt, ε, hε_mem, hε_pos, hε_lt13, hBX_pos, hBZ_pos, heq15⟩

/-! ## Section 3: Explicit 3-Outcome POVM (Eq. (16)) and Strict Analytical Separation Theorem -/

/-- Helper: any rank-1 real matrix `α • ![![a^2, a*b], ![a*b, b^2]]` (`α ≥ 0`) is positive
semidefinite (`M = vᴴ v`). -/
private lemma rank1_real_posSemidef {α a b : ℝ} (hα : 0 ≤ α) :
    Matrix.PosSemidef (![![((α * a ^ 2 : ℝ) : ℂ), ((α * (a * b) : ℝ) : ℂ)],
       ![((α * (a * b) : ℝ) : ℂ), ((α * b ^ 2 : ℝ) : ℂ)]] :
      Matrix (Fin 2) (Fin 2) ℂ) := by
  let sα : ℝ := Real.sqrt α
  let A : Matrix (Fin 2) (Fin 2) ℂ := ![![((sα * a : ℝ) : ℂ), ((sα * b : ℝ) : ℂ)], ![0, 0]]
  have hEq : Aᴴ * A = ![![((α * a ^ 2 : ℝ) : ℂ), ((α * (a * b) : ℝ) : ℂ)],
       ![((α * (a * b) : ℝ) : ℂ), ((α * b ^ 2 : ℝ) : ℂ)]] := by
    have hs2 : sα * sα = α := Real.mul_self_sqrt hα
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two]
    · norm_cast; calc sα * a * (sα * a) = (sα * sα) * a ^ 2 := by ring
        _ = α * a ^ 2 := by rw [hs2]
    · norm_cast; calc sα * a * (sα * b) = (sα * sα) * (a * b) := by ring
        _ = α * (a * b) := by rw [hs2]
    · norm_cast; calc sα * b * (sα * a) = (sα * sα) * (a * b) := by ring
        _ = α * (a * b) := by rw [hs2]
    · norm_cast; calc sα * b * (sα * b) = (sα * sα) * b ^ 2 := by ring
        _ = α * b ^ 2 := by rw [hs2]
  rw [← hEq]
  exact Matrix.posSemidef_conjTranspose_mul_self A

/-- Explicit 3-outcome rank-1 qubit POVM of **Eq. (16)** (`cos θ > 0`):
- `E₀ = (cos θ / (1 + cos θ)) (I - σ_z)` (`μ₀ = cos θ / (1 + cos θ)`, `n₀ = (0, 0, -1)`),
- `E₁ = (1 / (2(1 + cos θ))) (I + sin θ σ_x + cos θ σ_z)` (`μ₁ = 1 / (2(1 + cos θ))`),
- `E₂ = (1 / (2(1 + cos θ))) (I - sin θ σ_x + cos θ σ_z)` (`μ₂ = 1 / (2(1 + cos θ))`). -/
def threeOutcomePOVM (θ : ℝ) (hcos : 0 < Real.cos θ) : POVM (Fin 3) (Fin 2) :=
  let c := Real.cos θ
  let s := Real.sin θ
  let μ0 := c / (1 + c)
  let μ1 := 1 / (2 * (1 + c))
  let M0 : Matrix (Fin 2) (Fin 2) ℂ :=
    ![![0, 0], ![0, ((2 * μ0 : ℝ) : ℂ)]]
  let M1 : Matrix (Fin 2) (Fin 2) ℂ :=
    ![![((μ1 * (1 + c) : ℝ) : ℂ), ((μ1 * s : ℝ) : ℂ)],
      ![((μ1 * s : ℝ) : ℂ), ((μ1 * (1 - c) : ℝ) : ℂ)]]
  let M2 : Matrix (Fin 2) (Fin 2) ℂ :=
    ![![((μ1 * (1 + c) : ℝ) : ℂ), ((μ1 * (-s) : ℝ) : ℂ)],
      ![((μ1 * (-s) : ℝ) : ℂ), ((μ1 * (1 - c) : ℝ) : ℂ)]]
  have h1c : 0 < 1 + c := by linarith
  have hM0_psd : M0.PosSemidef := by
    have hEq : M0 = ![![(((2 * μ0) * 0 ^ 2 : ℝ) : ℂ), (((2 * μ0) * (0 * 1) : ℝ) : ℂ)],
        ![(((2 * μ0) * (0 * 1) : ℝ) : ℂ), (((2 * μ0) * 1 ^ 2 : ℝ) : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [M0]
    rw [hEq]
    exact rank1_real_posSemidef (by dsimp [μ0]; positivity)
  have hcs2 : Real.cos (θ / 2) ^ 2 = (1 + c) / 2 := by
    have hc2 := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hc2
    dsimp [c]; linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hsn2 : Real.sin (θ / 2) ^ 2 = (1 - c) / 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ / 2), hcs2]
  have hsin2 : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = s := by
    have hs2 := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at hs2
    dsimp [s]; linarith
  have hM1_psd : M1.PosSemidef := by
    have hEq : M1 = ![![(((2 * μ1) * Real.cos (θ / 2) ^ 2 : ℝ) : ℂ),
          (((2 * μ1) * (Real.cos (θ / 2) * Real.sin (θ / 2)) : ℝ) : ℂ)],
        ![(((2 * μ1) * (Real.cos (θ / 2) * Real.sin (θ / 2)) : ℝ) : ℂ),
          (((2 * μ1) * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j
      · change ((μ1 * (1 + c) : ℝ) : ℂ) = ((2 * μ1 * Real.cos (θ / 2) ^ 2 : ℝ) : ℂ)
        exact_mod_cast (by rw [hcs2]; ring : μ1 * (1 + c) = 2 * μ1 * Real.cos (θ / 2) ^ 2)
      · change ((μ1 * s : ℝ) : ℂ) = ((2 * μ1 * (Real.cos (θ / 2) * Real.sin (θ / 2)) : ℝ) : ℂ)
        exact_mod_cast (by rw [← hsin2]; ring : μ1 * s = 2 * μ1 * (Real.cos (θ / 2) * Real.sin (θ / 2)))
      · change ((μ1 * s : ℝ) : ℂ) = ((2 * μ1 * (Real.cos (θ / 2) * Real.sin (θ / 2)) : ℝ) : ℂ)
        exact_mod_cast (by rw [← hsin2]; ring : μ1 * s = 2 * μ1 * (Real.cos (θ / 2) * Real.sin (θ / 2)))
      · change ((μ1 * (1 - c) : ℝ) : ℂ) = ((2 * μ1 * Real.sin (θ / 2) ^ 2 : ℝ) : ℂ)
        exact_mod_cast (by rw [hsn2]; ring : μ1 * (1 - c) = 2 * μ1 * Real.sin (θ / 2) ^ 2)
    rw [hEq]
    exact rank1_real_posSemidef (by dsimp [μ1]; positivity)
  have hM2_psd : M2.PosSemidef := by
    have hEq : M2 = ![![(((2 * μ1) * Real.cos (θ / 2) ^ 2 : ℝ) : ℂ),
          (((2 * μ1) * (Real.cos (θ / 2) * (-Real.sin (θ / 2))) : ℝ) : ℂ)],
        ![(((2 * μ1) * (Real.cos (θ / 2) * (-Real.sin (θ / 2))) : ℝ) : ℂ),
          (((2 * μ1) * (-Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ)]] := by
      ext i j; fin_cases i <;> fin_cases j
      · change ((μ1 * (1 + c) : ℝ) : ℂ) = ((2 * μ1 * Real.cos (θ / 2) ^ 2 : ℝ) : ℂ)
        exact_mod_cast (by rw [hcs2]; ring : μ1 * (1 + c) = 2 * μ1 * Real.cos (θ / 2) ^ 2)
      · change ((μ1 * (-s) : ℝ) : ℂ) = ((2 * μ1 * (Real.cos (θ / 2) * (-Real.sin (θ / 2))) : ℝ) : ℂ)
        exact_mod_cast (by rw [← hsin2]; ring : μ1 * (-s) = 2 * μ1 * (Real.cos (θ / 2) * (-Real.sin (θ / 2))))
      · change ((μ1 * (-s) : ℝ) : ℂ) = ((2 * μ1 * (Real.cos (θ / 2) * (-Real.sin (θ / 2))) : ℝ) : ℂ)
        exact_mod_cast (by rw [← hsin2]; ring : μ1 * (-s) = 2 * μ1 * (Real.cos (θ / 2) * (-Real.sin (θ / 2))))
      · change ((μ1 * (1 - c) : ℝ) : ℂ) = ((2 * μ1 * (-Real.sin (θ / 2)) ^ 2 : ℝ) : ℂ)
        exact_mod_cast (by rw [neg_sq, hsn2]; ring : μ1 * (1 - c) = 2 * μ1 * (-Real.sin (θ / 2)) ^ 2)
    rw [hEq]
    exact rank1_real_posSemidef (by dsimp [μ1]; positivity)
  { mats := fun k =>
      match k with
      | ⟨0, _⟩ => ⟨M0, hM0_psd.isHermitian⟩
      | ⟨1, _⟩ => ⟨M1, hM1_psd.isHermitian⟩
      | ⟨2, _⟩ => ⟨M2, hM2_psd.isHermitian⟩
    nonneg := fun k => by
      fin_cases k
      · exact HermitianMat.zero_le_iff.mpr hM0_psd
      · exact HermitianMat.zero_le_iff.mpr hM1_psd
      · exact HermitianMat.zero_le_iff.mpr hM2_psd
    normalized := by
      apply HermitianMat.ext
      rw [HermitianMat.mat_finset_sum]
      ext i j
      simp only [Fin.sum_univ_three, Matrix.sum_apply]
      fin_cases i <;> fin_cases j
      · change (0 : ℂ) + ((μ1 * (1 + c) : ℝ) : ℂ) + ((μ1 * (1 + c) : ℝ) : ℂ) = (1 : ℂ)
        rw [zero_add]
        exact_mod_cast (by dsimp [μ1]; field_simp [h1c.ne']; ring :
          μ1 * (1 + c) + μ1 * (1 + c) = 1)
      · change (0 : ℂ) + ((μ1 * s : ℝ) : ℂ) + ((μ1 * (-s) : ℝ) : ℂ) = (0 : ℂ)
        rw [zero_add]
        exact_mod_cast (by ring : μ1 * s + μ1 * (-s) = 0)
      · change (0 : ℂ) + ((μ1 * s : ℝ) : ℂ) + ((μ1 * (-s) : ℝ) : ℂ) = (0 : ℂ)
        rw [zero_add]
        exact_mod_cast (by ring : μ1 * s + μ1 * (-s) = 0)
      · change ((2 * μ0 : ℝ) : ℂ) + ((μ1 * (1 - c) : ℝ) : ℂ) + ((μ1 * (1 - c) : ℝ) : ℂ) = (1 : ℂ)
        exact_mod_cast (by dsimp [μ0, μ1]; field_simp [h1c.ne']; ring :
          2 * μ0 + μ1 * (1 - c) + μ1 * (1 - c) = 1) }

/-- Exact conditional entropy (in nats) and POVM discord upper bound `D̃_A(X) ≤ D̃_A^{upper}`
achieved by the 3-outcome POVM **Eq. (16)** on any real X-state (`cos θ > 0`):
`∑_{k=0}^2 p_k Sᵥₙ(X_{B|k}) = (cos θ / (1 + cos θ)) gNat(-1) + (1 / (1 + cos θ)) gNat(cos θ)`. -/
theorem realXState_threeOutcomePOVM_exact (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (θ : ℝ) (hcos : 0 < Real.cos θ) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let c := Real.cos θ
    let P := (c / (1 + c)) * gNat x y t s (-1) + (1 / (1 + c)) * gNat x y t s c
    ∑ k : Fin 3, (povmOutcomeProb X.SWAP (threeOutcomePOVM θ hcos) k : ℝ) *
        Sᵥₙ (postState X.SWAP (threeOutcomePOVM θ hcos) k) = P ∧
    povmDiscordA_bit X ≤ (Sᵥₙ X.traceRight - Sᵥₙ X + P) / Real.log 2 := by
  intro X x y t s c P
  set Λ := threeOutcomePOVM θ hcos
  have h1c : 0 < 1 + c := by dsimp [c]; linarith
  have ht0 := realXState_rank1_xz_povm_term_exact r00 r11 r22 r33 r03 r12
    h00 h11 h22 h33 htr h03 h12 Λ 0 (μ := c / (1 + c)) (nx := 0) (nz := -1)
    (by dsimp [c]; positivity) (by norm_num)
    (by change (0 : ℂ) = _; push_cast; ring)
    (by change (((2 * (c / (1 + c)) : ℝ) : ℂ)) = _; push_cast; ring)
    (by change (0 : ℂ) = _; push_cast; ring)
    (by change (0 : ℂ) = _; push_cast; ring)
  have ht1 := realXState_rank1_xz_povm_term_exact r00 r11 r22 r33 r03 r12
    h00 h11 h22 h33 htr h03 h12 Λ 1 (μ := 1 / (2 * (1 + c))) (nx := Real.sin θ) (nz := c)
    (by positivity) (Real.sin_sq_add_cos_sq θ) rfl rfl rfl rfl
  have ht2 := realXState_rank1_xz_povm_term_exact r00 r11 r22 r33 r03 r12
    h00 h11 h22 h33 htr h03 h12 Λ 2 (μ := 1 / (2 * (1 + c))) (nx := -Real.sin θ) (nz := c)
    (by positivity) (by rw [neg_sq]; exact Real.sin_sq_add_cos_sq θ) rfl rfl rfl rfl
  dsimp only at ht0 ht1 ht2
  have hsum : ∑ k : Fin 3, (povmOutcomeProb X.SWAP Λ k : ℝ) * Sᵥₙ (postState X.SWAP Λ k) = P := by
    rw [Fin.sum_univ_three, ht0, ht1, ht2]
    dsimp [P, x, y, t, s]; field_simp [h1c.ne']; ring
  refine ⟨hsum, ?_⟩
  have hJ_ge : Sᵥₙ X.SWAP.traceRight - P ≤ classicalCorr X.SWAP := by
    have hholevo : qMutualInfo (qcState X.SWAP Λ) = Sᵥₙ X.SWAP.traceRight - P := by
      rw [qMutualInfo_qcState_eq_povmHolevo]
      unfold povmHolevo
      rw [hsum]
    rw [← hholevo]
    exact qMutualInfo_qcState_le_classicalCorr X.SWAP Λ
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hS_swap : Sᵥₙ X.SWAP = Sᵥₙ X := by
    unfold MState.SWAP; exact Sᵥₙ_relabel X (Equiv.prodComm (Fin 2) (Fin 2))
  have htrL_swap : X.SWAP.traceLeft = X.traceRight := by
    apply MState.ext_m; ext i j
    change Matrix.traceLeft X.SWAP.m i j = Matrix.traceRight X.m i j
    simp [Matrix.traceLeft, Matrix.traceRight, MState.SWAP, MState.relabel_m]
  unfold povmDiscordA_bit D_bit quantumDiscord qMutualInfo
  rw [htrL_swap, hS_swap]
  exact div_le_div_of_nonneg_right (by linarith) hlog2_pos.le

/-- `phiFunc` is continuous at every `u ∈ (0, 1)`. -/
private lemma phiFunc_continuousAt {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    ContinuousAt phiFunc u := by
  have h1mu : 0 < 1 - u := by linarith
  have h1pu : 0 < 1 + u := by linarith
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have hratio : HasDerivAt (fun z => (1 + z) / (1 - z)) (2 / (1 - u) ^ 2) u := by
    have hd := ((hasDerivAt_id' u).const_add 1).fun_div ((hasDerivAt_id' u).const_sub 1) h1mu.ne'
    convert hd using 1; field_simp [h1mu.ne']; ring
  have hlog : ContinuousAt (fun z => Real.log ((1 + z) / (1 - z))) u :=
    (hratio.log (div_pos h1pu h1mu).ne').continuousAt
  have h1 : ContinuousAt (fun z : ℝ => (1 - z ^ 2) / z ^ 2) u := by
    have hd := ((hasDerivAt_pow 2 u).const_sub 1).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0.ne')
    exact hd.continuousAt
  have h2 : ContinuousAt (fun z : ℝ => Real.log ((1 + z) / (1 - z)) / (2 * z) - 1) u := by
    have hmul : ContinuousAt (fun z : ℝ => 2 * z) u := by fun_prop
    exact (hlog.div hmul (by linarith)).sub continuousAt_const
  unfold phiFunc
  exact h1.mul h2

/-- `phiFunc` is strictly decreasing on `(0, 1)`:
`Φ'(u) = (3 u - (3 - u²) artanh(u)) / u⁴ < 0`. -/
theorem phiFunc_strictAntiOn : StrictAntiOn phiFunc (Set.Ioo 0 1) := by
  let η : ℝ → ℝ := fun u => u / (1 - u ^ 2) - Real.log ((1 + u) / (1 - u)) / 2
  let ψ : ℝ → ℝ := fun u => (3 - u ^ 2) * Real.log ((1 + u) / (1 - u)) / 2 - 3 * u
  have hlog_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun z => Real.log ((1 + z) / (1 - z))) (2 / (1 - u ^ 2)) u := by
    intro u ⟨hu0, hu1⟩
    have h1mu : 0 < 1 - u := by linarith
    have h1pu : 0 < 1 + u := by linarith
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    have hratio : HasDerivAt (fun z => (1 + z) / (1 - z)) (2 / (1 - u) ^ 2) u := by
      have hd := ((hasDerivAt_id' u).const_add 1).fun_div ((hasDerivAt_id' u).const_sub 1) h1mu.ne'
      convert hd using 1; field_simp [h1mu.ne']; ring
    have hlog := hratio.log (div_pos h1pu h1mu).ne'
    convert hlog using 1; field_simp [h1pu.ne', h1mu.ne', h1u2.ne']; ring
  have hη_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt η (2 * u ^ 2 / (1 - u ^ 2) ^ 2) u := by
    intro u ⟨hu0, hu1⟩
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun z => z / (1 - z ^ 2)) ((1 + u ^ 2) / (1 - u ^ 2) ^ 2) u := by
      have hd := (hasDerivAt_id' u).fun_div ((hasDerivAt_pow 2 u).const_sub 1) h1u2.ne'
      convert hd using 1; field_simp [h1u2.ne']; ring
    convert hd1.fun_sub ((hlog_deriv u ⟨hu0, hu1⟩).div_const 2) using 1
    field_simp [h1u2.ne']; ring
  have hη_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < η u := by
    have hη_mono : StrictMonoOn η (Set.Ico 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
        (fun u hu => (hη_deriv u hu).continuousAt.continuousWithinAt) ?_
      intro u hu
      rw [interior_Ico] at hu
      rw [(hη_deriv u ⟨hu.1.le, hu.2⟩).deriv]
      have h1u2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
      exact div_pos (mul_pos (by norm_num) (sq_pos_of_pos hu.1)) (sq_pos_of_pos h1u2)
    intro u ⟨hu0, hu1⟩
    have hη0 : η 0 = 0 := by dsimp [η]; norm_num
    rw [← hη0]
    exact hη_mono (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1) ⟨hu0.le, hu1⟩ hu0
  have hψ_deriv : ∀ u ∈ Set.Ico (0 : ℝ) 1, HasDerivAt ψ (2 * u * η u) u := by
    intro u ⟨hu0, hu1⟩
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    have hdp : HasDerivAt (fun z => (3 - z ^ 2) * Real.log ((1 + z) / (1 - z)) / 2)
        ((-2 * u * Real.log ((1 + u) / (1 - u)) + (3 - u ^ 2) * (2 / (1 - u ^ 2))) / 2) u := by
      have hd := (((hasDerivAt_pow 2 u).const_sub 3).fun_mul (hlog_deriv u ⟨hu0, hu1⟩)).div_const 2
      convert hd using 1; ring
    convert hdp.fun_sub ((hasDerivAt_id' u).const_mul 3) using 1
    dsimp [η]; field_simp [h1u2.ne']; ring
  have hψ_pos : ∀ u ∈ Set.Ioo (0 : ℝ) 1, 0 < ψ u := by
    have hψ_mono : StrictMonoOn ψ (Set.Ico 0 1) := by
      refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
        (fun u hu => (hψ_deriv u hu).continuousAt.continuousWithinAt) ?_
      intro u hu
      rw [interior_Ico] at hu
      rw [(hψ_deriv u ⟨hu.1.le, hu.2⟩).deriv]
      exact mul_pos (by linarith [hu.1]) (hη_pos u hu)
    intro u ⟨hu0, hu1⟩
    have hψ0 : ψ 0 = 0 := by dsimp [ψ]; norm_num
    rw [← hψ0]
    exact hψ_mono (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1) ⟨hu0.le, hu1⟩ hu0
  have hphi_deriv : ∀ u ∈ Set.Ioo (0 : ℝ) 1, HasDerivAt phiFunc (-ψ u / u ^ 4) u := by
    intro u ⟨hu0, hu1⟩
    have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
    have hd1 : HasDerivAt (fun z => (1 - z ^ 2) / z ^ 2) (-2 / u ^ 3) u := by
      have hd := ((hasDerivAt_pow 2 u).const_sub 1).fun_div (hasDerivAt_pow 2 u) (pow_ne_zero 2 hu0.ne')
      convert hd using 1; field_simp [hu0.ne']; ring
    have hd2 : HasDerivAt (fun z => Real.log ((1 + z) / (1 - z)) / (2 * z) - 1)
        ((2 * u / (1 - u ^ 2) - Real.log ((1 + u) / (1 - u))) / (2 * u ^ 2)) u := by
      have h2u : 2 * u ≠ 0 := by linarith
      have hd := ((hlog_deriv u ⟨hu0.le, hu1⟩).fun_div ((hasDerivAt_id' u).const_mul 2) h2u).sub_const 1
      convert hd using 1; field_simp [hu0.ne', h1u2.ne']
    unfold phiFunc
    convert hd1.fun_mul hd2 using 1
    dsimp [ψ]; field_simp [hu0.ne', h1u2.ne']; ring
  refine strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
    (fun u hu => (hphi_deriv u hu).continuousAt.continuousWithinAt) ?_
  intro u hu
  rw [interior_Ioo] at hu
  rw [(hphi_deriv u hu).deriv]
  exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (hψ_pos u hu)) (pow_pos hu.1 4)

/-- Derivative of `u(n)² = Δ(n) / (1 + x n)²` equals `2 L(n) / (1 + x n)³`. -/
theorem uSq_hasDerivAt {x y t s n : ℝ} (hp : 1 + x * n ≠ 0) :
    HasDerivAt (fun z => deltaSq y t s z / (1 + x * z) ^ 2)
      (2 * linearL x y t s n / (1 + x * n) ^ 3) n := by
  have hdD : HasDerivAt (fun z => deltaSq y t s z) (2 * t * (y + n * t) - 2 * n * s ^ 2) n := by
    unfold deltaSq
    have h1 : HasDerivAt (fun z => (1 - z ^ 2) * s ^ 2) (-(2 * n) * s ^ 2) n := by
      convert (((hasDerivAt_pow 2 n).const_sub 1).mul_const (s ^ 2)) using 1; ring
    have h2 : HasDerivAt (fun z => (y + z * t) ^ 2) (2 * (y + n * t) * t) n := by
      convert ((((hasDerivAt_id' n).mul_const t).const_add y).fun_pow 2) using 1; ring
    convert h1.fun_add h2 using 1; ring
  have hdp2 : HasDerivAt (fun z => (1 + x * z) ^ 2) (2 * x * (1 + x * n)) n := by
    convert ((((hasDerivAt_id' n).const_mul x).const_add 1).fun_pow 2) using 1; ring
  have hd := hdD.fun_div hdp2 (pow_ne_zero 2 hp)
  convert hd using 1
  unfold deltaSq linearL
  field_simp [hp]
  ring

/-- **General Analytical Separation Theorem (ARA Failure & Strict POVM-vs-von-Neumann Separation)**:
Suppose a valid real X-state (`|u| ≤ |s|`, `0 < s`, `0 < y² + s² - t²`) has:
1. Smooth `gNat` on `(-1, 1)` (`1 + x n > 0`, `Δ(n) > 0`, `g_-(n) > 0`), plus `1 + x > 0`,
   `0 < Δ(1)`, `√Δ(1) < 1 + x` so `u(1) ∈ (0, 1)`;
2. `linearL(-1) < 0` and `linearL(1) < 0` (so `u(n)` is strictly decreasing on `(-1, 1)` and
   `Φ(u(n))` is strictly increasing);
3. `phiFunc (u 0) < k0Const < phiFunc (u 1)` (guaranteeing a unique inflection point `n_* ∈ (0, 1)`
   with `g'' < 0` on `(-1, n_*)` and `g'' > 0` on `(n_*, 1)`);
4. Either `F(0) = F(1)` (Eq. (15) curve `X_m`) OR an explicit witness `c₀ ∈ (0, 1)` with
   `F(c₀) < min (F 0) (F 1)`.

Then BOTH:
- **ARA fails strictly**: `projDiscordA_bit X < min D_0 D_{π/2}`, AND
- **Strict POVM separation holds**: `povmDiscordA_bit X < projDiscordA_bit X` (witnessed by
  `threeOutcomePOVM (Real.arccos z_opt)`). -/
theorem strict_povm_lt_proj_of_inflection (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (hsu : |uParam r03 r12| ≤ |sParam r03 r12|)
    (hs_pos : 0 < sParam r03 r12)
    (hyt_pos : 0 < yParam r00 r11 r22 r33 ^ 2 + sParam r03 r12 ^ 2 - tParam r00 r11 r22 r33 ^ 2)
    (hdom : ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
      0 < 1 + xParam r00 r11 r22 r33 * n ∧
      0 < deltaSq (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33) (sParam r03 r12) n ∧
      0 < (1 + xParam r00 r11 r22 r33 * n -
        Real.sqrt (deltaSq (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33) (sParam r03 r12) n)) / 2)
    (hp1 : 0 < 1 + xParam r00 r11 r22 r33)
    (hD1_pos : 0 < deltaSq (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33) (sParam r03 r12) 1)
    (hD1_lt : Real.sqrt (deltaSq (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33) (sParam r03 r12) 1) <
      1 + xParam r00 r11 r22 r33)
    (hLm1 : linearL (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33)
      (tParam r00 r11 r22 r33) (sParam r03 r12) (-1) < 0)
    (hLp1 : linearL (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33)
      (tParam r00 r11 r22 r33) (sParam r03 r12) 1 < 0)
    (hphi0 : phiFunc (Real.sqrt (deltaSq (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33)
        (sParam r03 r12) 0)) < k0Const r00 r11 r22 r33 r03 r12)
    (hphi1 : k0Const r00 r11 r22 r33 r03 r12 <
      phiFunc (Real.sqrt (deltaSq (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33)
        (sParam r03 r12) 1) / (1 + xParam r00 r11 r22 r33)))
    (hint :
      (gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33)
          (sParam r03 r12) 0 =
        (gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33)
            (sParam r03 r12) 1 +
         gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33)
            (sParam r03 r12) (-1)) / 2) ∨
      ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1,
        (gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33)
            (sParam r03 r12) c₀ +
         gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33)
            (sParam r03 r12) (-c₀)) / 2 <
        min (gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33)
            (sParam r03 r12) 0)
          ((gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33)
              (sParam r03 r12) 1 +
            gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33)
              (sParam r03 r12) (-1)) / 2)) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let D0 := (Sᵥₙ X.traceRight - Sᵥₙ X + (gNat x y t s 1 + gNat x y t s (-1)) / 2) / Real.log 2
    let Dpi2 := (Sᵥₙ X.traceRight - Sᵥₙ X + gNat x y t s 0) / Real.log 2
    projDiscordA_bit X < min D0 Dpi2 ∧ povmDiscordA_bit X < projDiscordA_bit X := by
  intro X x y t s D0 Dpi2
  set g : ℝ → ℝ := gNat x y t s
  set g' : ℝ → ℝ := gNatDeriv x y t s
  set g'' : ℝ → ℝ := gNatSecond x y t s
  set F : ℝ → ℝ := fun z => (g z + g (-z)) / 2
  set u : ℝ → ℝ := fun n => Real.sqrt (deltaSq y t s n) / (1 + x * n)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hL_neg : ∀ n ∈ Set.Icc (-1 : ℝ) 1, linearL x y t s n < 0 := by
    intro n ⟨hn1, hn2⟩
    have haff : linearL x y t s n =
        ((1 - n) / 2) * linearL x y t s (-1) + ((1 + n) / 2) * linearL x y t s 1 := by
      unfold linearL; ring
    have h1 : linearL x y t s (-1) < 0 := hLm1
    have h2 : linearL x y t s 1 < 0 := hLp1
    rw [haff]
    rcases le_or_gt n 0 with hn | hn <;> nlinarith only [hn1, hn2, hn, h1, h2]
  -- u(n) ∈ (0, 1) and strictly decreasing on (-1, 1]
  have hp_pos_Ioc : ∀ n ∈ Set.Ioc (-1 : ℝ) 1, 0 < 1 + x * n := by
    intro n ⟨hn1, hn2⟩
    rcases lt_or_eq_of_le hn2 with hlt | rfl
    · exact (hdom n ⟨hn1, hlt⟩).1
    · simpa using hp1
  have hu_mem : ∀ n ∈ Set.Ioc (-1 : ℝ) 1, u n ∈ Set.Ioo (0 : ℝ) 1 := by
    intro n ⟨hn1, hn2⟩
    rcases lt_or_eq_of_le hn2 with hlt | rfl
    · obtain ⟨hp, hD, hgm⟩ := hdom n ⟨hn1, hlt⟩
      exact ⟨div_pos (Real.sqrt_pos.mpr hD) hp, (div_lt_one hp).mpr (by linarith)⟩
    · refine ⟨div_pos (Real.sqrt_pos.mpr hD1_pos) (by simpa using hp1), ?_⟩
      exact (div_lt_one (by simpa using hp1)).mpr (by simpa using hD1_lt)
  have huSq_anti : StrictAntiOn (fun n => deltaSq y t s n / (1 + x * n) ^ 2) (Set.Ioc (-1) 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc (-1) 1)
      (fun n hn => (uSq_hasDerivAt (hp_pos_Ioc n hn).ne').continuousAt.continuousWithinAt) ?_
    intro n hn
    rw [interior_Ioc] at hn
    have hp := (hdom n hn).1
    rw [(uSq_hasDerivAt hp.ne').deriv]
    exact div_neg_of_neg_of_pos (by linarith [hL_neg n ⟨hn.1.le, hn.2.le⟩]) (pow_pos hp 3)
  have hu_anti : StrictAntiOn u (Set.Ioc (-1) 1) := by
    intro a ha b hb hab
    have hsq_a : u a ^ 2 = deltaSq y t s a / (1 + x * a) ^ 2 := by
      dsimp only [u]; rw [div_pow, Real.sq_sqrt]
      rcases lt_or_eq_of_le ha.2 with hlt | rfl
      · exact (hdom a ⟨ha.1, hlt⟩).2.1.le
      · exact hD1_pos.le
    have hsq_b : u b ^ 2 = deltaSq y t s b / (1 + x * b) ^ 2 := by
      dsimp only [u]; rw [div_pow, Real.sq_sqrt]
      rcases lt_or_eq_of_le hb.2 with hlt | rfl
      · exact (hdom b ⟨hb.1, hlt⟩).2.1.le
      · exact hD1_pos.le
    have hlt := huSq_anti ha hb hab
    dsimp only at hlt
    rw [← hsq_a, ← hsq_b] at hlt
    have hua : 0 < u a := (hu_mem a ha).1
    have hub : 0 < u b := (hu_mem b hb).1
    nlinarith only [hlt, hua, hub]
  -- Existence of unique inflection point n_* ∈ (0, 1) where Φ(u(n_*)) = K₀
  have hphi_u_cont : ContinuousOn (fun n => phiFunc (u n)) (Set.Icc 0 1) := by
    intro n ⟨hn0, hn1⟩
    have hun := hu_mem n ⟨by linarith, hn1⟩
    have hcont_phi : ContinuousAt phiFunc (u n) := phiFunc_continuousAt hun.1 hun.2
    have hcont_u : ContinuousAt u n := by
      dsimp only [u]; unfold deltaSq
      have hp := hp_pos_Ioc n ⟨by linarith, hn1⟩
      have hnum : ContinuousAt (fun z => Real.sqrt ((1 - z ^ 2) * s ^ 2 + (y + z * t) ^ 2)) n :=
        Real.continuous_sqrt.continuousAt.comp (by fun_prop)
      exact hnum.div (by fun_prop) hp.ne'
    exact (hcont_phi.comp hcont_u).continuousWithinAt
  have hu0_eq : u 0 = Real.sqrt (deltaSq y t s 0) := by dsimp [u]; simp
  have hu1_eq : u 1 = Real.sqrt (deltaSq y t s 1) / (1 + x) := by dsimp [u]; simp
  obtain ⟨n_star, hn_star_mem, hn_star_eq⟩ := intermediate_value_Ioo (by norm_num : (0 : ℝ) ≤ 1)
    hphi_u_cont (show k0Const r00 r11 r22 r33 r03 r12 ∈ Set.Ioo (phiFunc (u 0)) (phiFunc (u 1)) by
      rw [hu0_eq, hu1_eq]; exact ⟨hphi0, hphi1⟩)
  -- Sign of g'' on (-1, n_*) and (n_*, 1)
  have hg2_sign : ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
      (n < n_star → g'' n < 0) ∧ (n_star < n → 0 < g'' n) := by
    intro n hn
    obtain ⟨hp, hD, hgm⟩ := hdom n hn
    have hfac := gNat_second_eq_phi_sub_K0 r00 r11 r22 r33 r03 r12 n
      h00 h11 h22 h33 htr hp hD hgm hs_pos.ne' hyt_pos
    have hp2D : 0 < (1 + x * n) ^ 2 - deltaSq y t s n := by
      have hsq2 : Real.sqrt (deltaSq y t s n) ^ 2 = deltaSq y t s n := Real.sq_sqrt hD.le
      nlinarith only [hsq2, hgm, Real.sqrt_pos.mpr hD]
    have hpref : 0 < s ^ 2 * (y ^ 2 + s ^ 2 - t ^ 2) /
        ((1 + x * n) * ((1 + x * n) ^ 2 - deltaSq y t s n)) := by positivity
    constructor
    · intro hlt
      have hu_gt : u n_star < u n := hu_anti ⟨hn.1, hn.2.le⟩ ⟨by linarith [hn_star_mem.1], hn_star_mem.2.le⟩ hlt
      have hphi_lt : phiFunc (u n) < k0Const r00 r11 r22 r33 r03 r12 := by
        rw [← hn_star_eq]
        exact phiFunc_strictAntiOn (hu_mem n_star ⟨by linarith [hn_star_mem.1], hn_star_mem.2.le⟩)
          (hu_mem n ⟨hn.1, hn.2.le⟩) hu_gt
      change gNatSecond x y t s n < 0
      rw [hfac]
      exact mul_neg_of_pos_of_neg hpref (by linarith)
    · intro hgt
      have hu_lt : u n < u n_star := hu_anti ⟨by linarith [hn_star_mem.1], hn_star_mem.2.le⟩ ⟨hn.1, hn.2.le⟩ hgt
      have hphi_gt : k0Const r00 r11 r22 r33 r03 r12 < phiFunc (u n) := by
        rw [← hn_star_eq]
        exact phiFunc_strictAntiOn (hu_mem n ⟨hn.1, hn.2.le⟩)
          (hu_mem n_star ⟨by linarith [hn_star_mem.1], hn_star_mem.2.le⟩) hu_lt
      change 0 < gNatSecond x y t s n
      rw [hfac]
      exact mul_pos hpref (by linarith)
  -- g' is strictly decreasing on (-1, n_*] and strictly increasing on [n_*, 1)
  have hg'_cont : ContinuousOn g' (Set.Ioo (-1) 1) := fun n hn => by
    obtain ⟨hp, hD, hgm⟩ := hdom n hn
    exact (gNat_hasDerivAt_first_and_second hp hD hgm).2.continuousAt.continuousWithinAt
  have hg'_anti : StrictAntiOn g' (Set.Ioc (-1) n_star) := by
    refine strictAntiOn_of_deriv_neg (convex_Ioc (-1) n_star)
      (hg'_cont.mono fun n hn => ⟨hn.1, lt_of_le_of_lt hn.2 hn_star_mem.2⟩) ?_
    intro n hn
    rw [interior_Ioc] at hn
    obtain ⟨hp, hD, hgm⟩ := hdom n ⟨hn.1, lt_trans hn.2 hn_star_mem.2⟩
    rw [(gNat_hasDerivAt_first_and_second hp hD hgm).2.deriv]
    exact (hg2_sign n ⟨hn.1, lt_trans hn.2 hn_star_mem.2⟩).1 hn.2
  have hg'_mono : StrictMonoOn g' (Set.Ico n_star 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico n_star 1)
      (hg'_cont.mono fun n hn => ⟨by linarith [hn.1, hn_star_mem.1], hn.2⟩) ?_
    intro n hn
    rw [interior_Ico] at hn
    obtain ⟨hp, hD, hgm⟩ := hdom n ⟨by linarith [hn.1, hn_star_mem.1], hn.2⟩
    rw [(gNat_hasDerivAt_first_and_second hp hD hgm).2.deriv]
    exact (hg2_sign n ⟨by linarith [hn.1, hn_star_mem.1], hn.2⟩).2 hn.1
  -- Strict interior minimum of F on [0, 1]
  have hF_cont : Continuous F :=
    ((continuous_gNat x y t s).add ((continuous_gNat x y t s).comp continuous_neg)).div_const 2
  have hF_interior_lt : ∃ c₀ ∈ Set.Ioo (0 : ℝ) 1, F c₀ < min (F 0) (F 1) := by
    rcases hint with hEq01 | hWit
    · -- On X_m (F 0 = F 1), F'(z) = (g'(z) - g'(-z))/2 < 0 on (0, n_*), so F(n_*/2) < F(0) = F(1)!
      have hF_anti : StrictAntiOn F (Set.Icc 0 n_star) := by
        refine strictAntiOn_of_deriv_neg (convex_Icc 0 n_star) hF_cont.continuousOn ?_
        intro z hz
        rw [interior_Icc] at hz
        obtain ⟨hp1z, hD1z, hgm1z⟩ := hdom z ⟨by linarith [hz.1], lt_trans hz.2 hn_star_mem.2⟩
        obtain ⟨hp2z, hD2z, hgm2z⟩ := hdom (-z) ⟨by linarith [hz.2, hn_star_mem.2], by linarith [hz.1]⟩
        have hd1 := (gNat_hasDerivAt_first_and_second hp1z hD1z hgm1z).1
        have hd2 : HasDerivAt (fun w => g (-w)) (-g' (-z)) z := by
          have h := (gNat_hasDerivAt_first_and_second hp2z hD2z hgm2z).1.comp z (hasDerivAt_neg z)
          simpa only [Function.comp_def, mul_neg, mul_one] using h
        have hdF : HasDerivAt F ((g' z - g' (-z)) / 2) z := by
          convert (hd1.fun_add hd2).div_const 2 using 1
        rw [hdF.deriv]
        have hlt : g' z < g' (-z) :=
          hg'_anti ⟨by linarith [hz.2, hn_star_mem.2], by linarith [hz.1, hn_star_mem.1]⟩
            ⟨by linarith [hz.1], hz.2.le⟩ (by linarith [hz.1])
        linarith
      refine ⟨n_star / 2, ⟨by linarith [hn_star_mem.1], by linarith [hn_star_mem.2]⟩, ?_⟩
      have hlt0 : F (n_star / 2) < F 0 :=
        hF_anti ⟨le_rfl, hn_star_mem.1.le⟩ ⟨by linarith [hn_star_mem.1], by linarith [hn_star_mem.1]⟩
          (by linarith [hn_star_mem.1])
      have hF01 : F 0 = F 1 := by dsimp only [F, g]; rw [neg_zero]; linarith [hEq01]
      rw [hF01, min_self]
      linarith
    · rcases hWit with ⟨c₀, hc₀_m, hc₀_h⟩
      refine ⟨c₀, hc₀_m, ?_⟩
      have hF0 : F 0 = g 0 := by dsimp only [F, g]; rw [neg_zero]; ring
      rw [hF0]; exact hc₀_h
  obtain ⟨c₀, hc₀_mem, hc₀_lt⟩ := hF_interior_lt
  obtain ⟨z_opt, hz_mem, hz_min⟩ := isCompact_Icc.exists_isMinOn
    (Set.nonempty_Icc.mpr (by norm_num : (0 : ℝ) ≤ 1)) hF_cont.continuousOn
  have hz_le_c0 : F z_opt ≤ F c₀ := hz_min ⟨hc₀_mem.1.le, hc₀_mem.2.le⟩
  have hz_lt_01 : F z_opt < min (F 0) (F 1) := lt_of_le_of_lt hz_le_c0 hc₀_lt
  have hz_pos : 0 < z_opt := by
    apply lt_of_le_of_ne hz_mem.1
    intro h0; rw [← h0] at hz_lt_01; linarith [min_le_left (F 0) (F 1)]
  have hz_lt1 : z_opt < 1 := by
    apply lt_of_le_of_ne hz_mem.2
    intro h1; rw [h1] at hz_lt_01; linarith [min_le_right (F 0) (F 1)]
  -- Global infimum of θ ↦ F (cos θ) equals F z_opt!
  have hinf_eq : (⨅ θ : ℝ, F (Real.cos θ)) = F z_opt := by
    have hFeven_all : ∀ θ : ℝ, F |Real.cos θ| = F (Real.cos θ) := by
      intro θ
      rcases le_total 0 (Real.cos θ) with hc | hc
      · rw [abs_of_nonneg hc]
      · rw [abs_of_nonpos hc]; dsimp only [F]; rw [neg_neg]; ring
    have hbdd : BddBelow (Set.range fun θ : ℝ => F (Real.cos θ)) := by
      refine ⟨F z_opt, ?_⟩
      rintro _ ⟨θ, rfl⟩
      dsimp only
      rw [← hFeven_all θ]
      exact hz_min ⟨abs_nonneg _, Real.abs_cos_le_one θ⟩
    apply le_antisymm
    · have hcos_arccos : Real.cos (Real.arccos z_opt) = z_opt :=
        Real.cos_arccos (by linarith) hz_lt1.le
      calc (⨅ θ : ℝ, F (Real.cos θ)) ≤ F (Real.cos (Real.arccos z_opt)) :=
            ciInf_le hbdd (Real.arccos z_opt)
        _ = F z_opt := by rw [hcos_arccos]
    · refine le_ciInf fun θ => ?_
      rw [← hFeven_all θ]
      exact hz_min ⟨abs_nonneg _, Real.abs_cos_le_one θ⟩
  have hD_proj : projDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + F z_opt) / Real.log 2 := by
    rw [(realXState_projDiscordA_eq_inf r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12 hsu).2]
    exact congrArg (fun v => (Sᵥₙ X.traceRight - Sᵥₙ X + v) / Real.log 2) hinf_eq
  -- 1. ARA fails strictly!
  have hARA : projDiscordA_bit X < min D0 Dpi2 := by
    rw [hD_proj, lt_min_iff]
    have hF0 : F 0 = g 0 := by dsimp [F]; rw [neg_zero]; ring
    have hF1 : F 1 = (g 1 + g (-1)) / 2 := rfl
    constructor
    · exact div_lt_div_of_pos_right (by linarith [min_le_right (F 0) (F 1), hF1]) hlog2_pos
    · exact div_lt_div_of_pos_right (by linarith [min_le_left (F 0) (F 1), hF0]) hlog2_pos
  -- 2. Strict POVM separation: 5-line MVT proof that P(z_opt) < F(z_opt)!
  have hloc : IsLocalMin F z_opt :=
    hz_min.isLocalMin (Icc_mem_nhds hz_pos hz_lt1)
  obtain ⟨hp_p, hD_p, hgm_p⟩ := hdom z_opt ⟨by linarith, hz_lt1⟩
  obtain ⟨hp_m, hD_m, hgm_m⟩ := hdom (-z_opt) ⟨by linarith, by linarith⟩
  have hdF_opt : HasDerivAt F ((g' z_opt - g' (-z_opt)) / 2) z_opt := by
    have hd1 := (gNat_hasDerivAt_first_and_second hp_p hD_p hgm_p).1
    have hd2 : HasDerivAt (fun w => g (-w)) (-g' (-z_opt)) z_opt := by
      have h := (gNat_hasDerivAt_first_and_second hp_m hD_m hgm_m).1.comp z_opt (hasDerivAt_neg z_opt)
      simpa only [Function.comp_def, mul_neg, mul_one] using h
    convert (hd1.fun_add hd2).div_const 2 using 1
  have hg'_eq : g' z_opt = g' (-z_opt) := by
    have := hloc.hasDerivAt_eq_zero hdF_opt; linarith
  have hn_star_lt_z : n_star < z_opt := by
    by_contra hle; push Not at hle
    have hlt : g' z_opt < g' (-z_opt) :=
      hg'_anti ⟨by linarith [hz_lt1], by linarith [hz_pos, hn_star_mem.1]⟩
        ⟨by linarith [hz_pos], hle⟩ (by linarith [hz_pos])
    linarith only [hlt, hg'_eq]
  have hg_cont : Continuous g := continuous_gNat x y t s
  -- MVT on [-1, -z_opt]
  obtain ⟨ξ1, hξ1_mem, hξ1_eq⟩ := exists_hasDerivAt_eq_slope g g'
    (by linarith : (-1 : ℝ) < -z_opt) hg_cont.continuousOn
    (fun w hw => by
      obtain ⟨hpw, hDw, hgmw⟩ := hdom w ⟨hw.1, by linarith [hw.2]⟩
      exact (gNat_hasDerivAt_first_and_second hpw hDw hgmw).1)
  have hslope1 : g' (-z_opt) < (g (-z_opt) - g (-1)) / (-z_opt - -1) := by
    rw [← hξ1_eq]
    exact hg'_anti ⟨hξ1_mem.1, by linarith [hξ1_mem.2, hn_star_mem.1]⟩
      ⟨by linarith, by linarith [hn_star_mem.1]⟩ hξ1_mem.2
  -- MVT on [-z_opt, n_*]
  obtain ⟨ξ2, hξ2_mem, hξ2_eq⟩ := exists_hasDerivAt_eq_slope g g'
    (by linarith [hn_star_mem.1] : -z_opt < n_star) hg_cont.continuousOn
    (fun w hw => by
      obtain ⟨hpw, hDw, hgmw⟩ := hdom w ⟨by linarith [hw.1], lt_trans hw.2 hn_star_mem.2⟩
      exact (gNat_hasDerivAt_first_and_second hpw hDw hgmw).1)
  have hslope2 : (g n_star - g (-z_opt)) / (n_star - -z_opt) < g' (-z_opt) := by
    rw [← hξ2_eq]
    exact hg'_anti ⟨by linarith, by linarith [hn_star_mem.1]⟩
      ⟨by linarith [hξ2_mem.1], hξ2_mem.2.le⟩ hξ2_mem.1
  -- MVT on [n_*, z_opt]
  obtain ⟨ξ3, hξ3_mem, hξ3_eq⟩ := exists_hasDerivAt_eq_slope g g'
    hn_star_lt_z hg_cont.continuousOn
    (fun w hw => by
      obtain ⟨hpw, hDw, hgmw⟩ := hdom w ⟨by linarith [hw.1, hn_star_mem.1], lt_trans hw.2 hz_lt1⟩
      exact (gNat_hasDerivAt_first_and_second hpw hDw hgmw).1)
  have hslope3 : (g z_opt - g n_star) / (z_opt - n_star) < g' (-z_opt) := by
    rw [← hξ3_eq, ← hg'_eq]
    exact hg'_mono ⟨hξ3_mem.1.le, lt_trans hξ3_mem.2 hz_lt1⟩ ⟨hn_star_lt_z.le, hz_lt1⟩ hξ3_mem.2
  have h1mz : 0 < 1 - z_opt := by linarith
  have h1pz : 0 < 1 + z_opt := by linarith
  have hineq1 : (1 - z_opt) * g' (-z_opt) < g (-z_opt) - g (-1) := by
    rw [show (-z_opt - -1 : ℝ) = 1 - z_opt by ring] at hslope1
    exact (lt_div_iff₀ h1mz).mp hslope1 |> fun h => by linarith
  have hineq2 : g n_star - g (-z_opt) < (n_star + z_opt) * g' (-z_opt) := by
    rw [show (n_star - -z_opt : ℝ) = n_star + z_opt by ring] at hslope2
    exact (div_lt_iff₀ (by linarith [hn_star_mem.1])).mp hslope2 |> fun h => by linarith
  have hineq3 : g z_opt - g n_star < (z_opt - n_star) * g' (-z_opt) :=
    (div_lt_iff₀ (by linarith)).mp hslope3 |> fun h => by linarith
  have hineq23 : g z_opt - g (-z_opt) < (2 * z_opt) * g' (-z_opt) := by linarith
  have hP_lt_F : (z_opt / (1 + z_opt)) * g (-1) + (1 / (1 + z_opt)) * g z_opt < F z_opt := by
    have hmul : (1 - z_opt) * (g z_opt - g (-z_opt)) < 2 * z_opt * (g (-z_opt) - g (-1)) := by
      have ha : (1 - z_opt) * (g z_opt - g (-z_opt)) < (1 - z_opt) * ((2 * z_opt) * g' (-z_opt)) :=
        mul_lt_mul_of_pos_left hineq23 h1mz
      have hb : (2 * z_opt) * ((1 - z_opt) * g' (-z_opt)) < (2 * z_opt) * (g (-z_opt) - g (-1)) :=
        mul_lt_mul_of_pos_left hineq1 (by linarith)
      linarith
    have hnum : z_opt * g (-1) + g z_opt < (1 + z_opt) * F z_opt := by
      dsimp only [F]; linarith
    have hdiv := (div_lt_iff₀ h1pz).mpr (by linarith : z_opt * g (-1) + g z_opt < F z_opt * (1 + z_opt))
    calc (z_opt / (1 + z_opt)) * g (-1) + (1 / (1 + z_opt)) * g z_opt
        = (z_opt * g (-1) + g z_opt) / (1 + z_opt) := by field_simp [h1pz.ne']
      _ < F z_opt := hdiv
  -- Instantiate Eq. (16) 3-outcome POVM at θ_opt = arccos z_opt!
  have hcos_opt : Real.cos (Real.arccos z_opt) = z_opt := Real.cos_arccos (by linarith) hz_lt1.le
  have hcos_pos : 0 < Real.cos (Real.arccos z_opt) := by rw [hcos_opt]; exact hz_pos
  have hpovm_le := (realXState_threeOutcomePOVM_exact r00 r11 r22 r33 r03 r12
    h00 h11 h22 h33 htr h03 h12 (Real.arccos z_opt) hcos_pos).2
  rw [hcos_opt] at hpovm_le
  have hsep : povmDiscordA_bit X < projDiscordA_bit X := by
    rw [hD_proj]
    exact lt_of_le_of_lt hpovm_le (div_lt_div_of_pos_right (by linarith) hlog2_pos)
  exact ⟨hARA, hsep⟩

/-! ## Section 4: Certified `Real.log` and `binEntNat` Rational-Interval Bounds -/

/-- Certified 7th-order Taylor bracket for `ln((1 + t) / (1 - t))` on `[0, 1)` (pure calculus,
zero axioms beyond standard Mathlib):
`2 (t + t³/3 + t⁵/5 + t⁷/7) ≤ ln((1 + t)/(1 - t)) ≤ 2 (t + t³/3 + t⁵/5 + t⁷/7) + 2 t⁹ / (9 (1 - t²))`. -/
theorem log_one_add_div_one_sub_bounds {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) ≤ Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) ≤
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / 7) + 2 * t ^ 9 / (9 * (1 - t ^ 2)) := by
  let P : ℝ → ℝ := fun z => 2 * (z + z ^ 3 / 3 + z ^ 5 / 5 + z ^ 7 / 7)
  let R : ℝ → ℝ := fun z => 2 * z ^ 9 / (9 * (1 - z ^ 2))
  have hlog_d : ∀ z ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt (fun w => Real.log ((1 + w) / (1 - w))) (2 / (1 - z ^ 2)) z := by
    intro z ⟨hz0, hz1⟩
    have h1mz : 0 < 1 - z := by linarith
    have h1pz : 0 < 1 + z := by linarith
    have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
    have hr : HasDerivAt (fun w => (1 + w) / (1 - w)) (2 / (1 - z) ^ 2) z := by
      have hd := ((hasDerivAt_id' z).const_add 1).fun_div ((hasDerivAt_id' z).const_sub 1) h1mz.ne'
      convert hd using 1; field_simp [h1mz.ne']; ring
    have hl := hr.log (div_pos h1pz h1mz).ne'
    convert hl using 1; field_simp [h1pz.ne', h1mz.ne', h1z2.ne']; ring
  have hP_d : ∀ z : ℝ, HasDerivAt P (2 * (1 + z ^ 2 + z ^ 4 + z ^ 6)) z := by
    intro z
    dsimp only [P]
    have h := ((((hasDerivAt_id' z).fun_add ((hasDerivAt_pow 3 z).div_const 3)).fun_add
      ((hasDerivAt_pow 5 z).div_const 5)).fun_add ((hasDerivAt_pow 7 z).div_const 7)).const_mul 2
    convert h using 1; ring
  have hR_d : ∀ z ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt R (2 * z ^ 8 * (9 - 7 * z ^ 2) / (9 * (1 - z ^ 2) ^ 2)) z := by
    intro z ⟨hz0, hz1⟩
    have h1z2 : 0 < 1 - z ^ 2 := by nlinarith
    dsimp only [R]
    have hd := ((hasDerivAt_pow 9 z).const_mul 2).fun_div
      (((hasDerivAt_pow 2 z).const_sub 1).const_mul 9) (by positivity)
    convert hd using 1; field_simp [h1z2.ne']; ring
  have hlo : P t ≤ Real.log ((1 + t) / (1 - t)) := by
    let f : ℝ → ℝ := fun z => Real.log ((1 + z) / (1 - z)) - P z
    have hf_d : ∀ z ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (2 * z ^ 8 / (1 - z ^ 2)) z := by
      intro z hz
      have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      convert (hlog_d z hz).fun_sub (hP_d z) using 1; field_simp [h1z2.ne']; ring
    have hf_mono : MonotoneOn f (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun z hz => (hf_d z hz).continuousAt.continuousWithinAt)
        (fun z hz => by rw [interior_Ico] at hz; exact (hf_d z ⟨hz.1.le, hz.2⟩).differentiableAt.differentiableWithinAt) ?_
      intro z hz; rw [interior_Ico] at hz
      have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      rw [(hf_d z ⟨hz.1.le, hz.2⟩).deriv]
      exact div_nonneg (by positivity) h1z2.le
    have hf0 : f 0 = 0 := by dsimp [f, P]; norm_num
    have hle := hf_mono (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1) ⟨ht0, ht1⟩ ht0
    rw [hf0] at hle; dsimp [f] at hle; linarith
  have hhi : Real.log ((1 + t) / (1 - t)) ≤ P t + R t := by
    let f : ℝ → ℝ := fun z => P z + R z - Real.log ((1 + z) / (1 - z))
    have hf_d : ∀ z ∈ Set.Ico (0 : ℝ) 1, HasDerivAt f (4 * z ^ 10 / (9 * (1 - z ^ 2) ^ 2)) z := by
      intro z hz
      have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      convert ((hP_d z).fun_add (hR_d z hz)).fun_sub (hlog_d z hz) using 1
      field_simp [h1z2.ne']; ring
    have hf_mono : MonotoneOn f (Set.Ico 0 1) := by
      refine monotoneOn_of_deriv_nonneg (convex_Ico 0 1)
        (fun z hz => (hf_d z hz).continuousAt.continuousWithinAt)
        (fun z hz => by rw [interior_Ico] at hz; exact (hf_d z ⟨hz.1.le, hz.2⟩).differentiableAt.differentiableWithinAt) ?_
      intro z hz; rw [interior_Ico] at hz
      have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
      rw [(hf_d z ⟨hz.1.le, hz.2⟩).deriv]
      exact div_nonneg (by positivity) (by positivity)
    have hf0 : f 0 = 0 := by dsimp [f, P, R]; norm_num
    have hle := hf_mono (by norm_num : (0 : ℝ) ∈ Set.Ico 0 1) ⟨ht0, ht1⟩ ht0
    rw [hf0] at hle; dsimp [f] at hle; linarith
  exact ⟨hlo, hhi⟩

/-- Dyadic rational-interval bound for `Real.log q` given `q = 2^k * ((1 + t)/(1 - t))` (`|t| < 1`). -/
private lemma log_bounds_of_dyadic {q t : ℝ} {k : ℤ} (_hq : 0 < q) (ht : |t| < 1)
    (heq : q = (2 : ℝ) ^ k * ((1 + t) / (1 - t))) :
    let a := |t|
    let poly := 2 * (a + a ^ 3 / 3 + a ^ 5 / 5 + a ^ 7 / 7)
    let rem := 2 * a ^ 9 / (9 * (1 - a ^ 2))
    let r_lo := if 0 ≤ t then poly else -(poly + rem)
    let r_hi := if 0 ≤ t then poly + rem else -poly
    (if 0 ≤ k then (k : ℝ) * 0.6931471803 else (k : ℝ) * 0.6931471808) + r_lo ≤ Real.log q ∧
    Real.log q ≤ (if 0 ≤ k then (k : ℝ) * 0.6931471808 else (k : ℝ) * 0.6931471803) + r_hi := by
  intro a poly rem r_lo r_hi
  have h1mt : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
  have h1pt : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
  have hlog_eq : Real.log q = (k : ℝ) * Real.log 2 + Real.log ((1 + t) / (1 - t)) := by
    rw [heq, Real.log_mul (zpow_pos (by norm_num) k).ne' (div_pos h1pt h1mt).ne', Real.log_zpow]
  have hr_bounds : r_lo ≤ Real.log ((1 + t) / (1 - t)) ∧ Real.log ((1 + t) / (1 - t)) ≤ r_hi := by
    rcases le_or_gt 0 t with ht0 | ht0
    · have ha : a = t := abs_of_nonneg ht0
      have hb := log_one_add_div_one_sub_bounds ht0 (abs_lt.mp ht).2
      dsimp only [r_lo, r_hi, poly, rem]
      simp only [ht0, ↓reduceIte, ha]
      exact hb
    · have hnt : 0 ≤ -t := by linarith
      have ha : a = -t := abs_of_neg ht0
      have hb := log_one_add_div_one_sub_bounds hnt (by linarith [(abs_lt.mp ht).1])
      have hinv : Real.log ((1 + t) / (1 - t)) = -Real.log ((1 + -t) / (1 - -t)) := by
        rw [← Real.log_inv, inv_div]; congr 1; ring
      dsimp only [r_lo, r_hi, poly, rem]
      simp only [not_le.mpr ht0, ↓reduceIte, ha, hinv]
      exact ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hk_bounds :
      (if 0 ≤ k then (k : ℝ) * 0.6931471803 else (k : ℝ) * 0.6931471808) ≤ (k : ℝ) * Real.log 2 ∧
      (k : ℝ) * Real.log 2 ≤ (if 0 ≤ k then (k : ℝ) * 0.6931471808 else (k : ℝ) * 0.6931471803) := by
    have hlo := Real.log_two_gt_d9
    have hhi := Real.log_two_lt_d9
    split_ifs with hk
    · have hk' : (0 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      exact ⟨mul_le_mul_of_nonneg_left hlo.le hk', mul_le_mul_of_nonneg_left hhi.le hk'⟩
    · have hk' : (k : ℝ) ≤ 0 := by exact_mod_cast (not_le.mp hk).le
      exact ⟨mul_le_mul_of_nonpos_left hhi.le hk', mul_le_mul_of_nonpos_left hlo.le hk'⟩
  rw [hlog_eq]
  exact ⟨by linarith [hk_bounds.1, hr_bounds.1], by linarith [hk_bounds.2, hr_bounds.2]⟩

/-- Monotonicity of `w ↦ binEntNat ((1 + w) / 2)` on `[0, 1]`: decreasing in `w`. -/
private lemma binEntNat_half_anti {w₁ w₂ : ℝ} (h0 : 0 ≤ w₁) (hle : w₁ ≤ w₂) (h1 : w₂ ≤ 1) :
    binEntNat ((1 + w₂) / 2) ≤ binEntNat ((1 + w₁) / 2) := by
  have h1' : (1 + w₁) / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have h2' : (1 + w₂) / 2 ∈ Set.Icc (1 / 2 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hbin_d : ∀ p ∈ Set.Ioo (1 / 2 : ℝ) 1, HasDerivAt binEntNat (Real.log (1 - p) - Real.log p) p := by
    intro p ⟨hp1, hp2⟩
    have hp0 : p ≠ 0 := by linarith
    have h1mp : 1 - p ≠ 0 := by linarith
    have hd1 : HasDerivAt (fun x => Real.negMulLog x) (-(Real.log p + 1)) p := by
      have h : HasDerivAt (fun x => -x * Real.log x) ((-1) * Real.log p + (-p) * p⁻¹) p :=
        ((hasDerivAt_id' p).neg).fun_mul (Real.hasDerivAt_log hp0)
      have hval : (-1) * Real.log p + (-p) * p⁻¹ = -(Real.log p + 1) := by field_simp [hp0]; ring
      rwa [hval] at h
    have hd2 : HasDerivAt (fun q => Real.negMulLog (1 - q)) (Real.log (1 - p) + 1) p := by
      have h1 : HasDerivAt (fun q => 1 - q) (-1) p := by
        simpa using (hasDerivAt_id' p).const_sub 1
      have h2 : HasDerivAt (fun x => Real.negMulLog x) (-(Real.log (1 - p) + 1)) (1 - p) := by
        have h : HasDerivAt (fun x => -x * Real.log x)
            ((-1) * Real.log (1 - p) + (-(1 - p)) * (1 - p)⁻¹) (1 - p) :=
          ((hasDerivAt_id' (1 - p)).neg).fun_mul (Real.hasDerivAt_log h1mp)
        have hval : (-1) * Real.log (1 - p) + (-(1 - p)) * (1 - p)⁻¹ = -(Real.log (1 - p) + 1) := by
          field_simp [h1mp]; ring
        rwa [hval] at h
      have hc := h2.comp p h1
      have hval : -(Real.log (1 - p) + 1) * -1 = Real.log (1 - p) + 1 := by ring
      simpa only [Function.comp_def, hval] using hc
    have hsum := hd1.fun_add hd2
    have hval : -(Real.log p + 1) + (Real.log (1 - p) + 1) = Real.log (1 - p) - Real.log p := by ring
    rwa [hval] at hsum
  have hanti : AntitoneOn binEntNat (Set.Icc (1 / 2 : ℝ) 1) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc (1 / 2) 1) ?_ ?_ ?_
    · exact (Real.continuous_negMulLog.add
        (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousOn
    · intro p hp; rw [interior_Icc] at hp
      exact (hbin_d p hp).differentiableAt.differentiableWithinAt
    · intro p hp; rw [interior_Icc] at hp
      rw [(hbin_d p hp).deriv]
      have h1mp : 0 < 1 - p := by linarith [hp.2]
      linarith [Real.log_le_log h1mp (by linarith [hp.1] : 1 - p ≤ p)]
  exact hanti h1' h2' (by linarith)

/-- Helper: evaluate certified lower & upper bounds on `binEntNat ((1 + w) / 2)` from dyadic
decompositions of `(1 + w)/2` and `(1 - w)/2`. -/
private lemma binEntNat_half_bounds {w lo hi : ℝ} {kp kq : ℤ} {tp tq : ℝ}
    (hw0 : 0 ≤ w) (hw1 : w < 1)
    (htp : |tp| < 1) (htq : |tq| < 1)
    (hp_eq : (1 + w) / 2 = (2 : ℝ) ^ kp * ((1 + tp) / (1 - tp)))
    (hq_eq : (1 - w) / 2 = (2 : ℝ) ^ kq * ((1 + tq) / (1 - tq)))
    (hlo : lo ≤ -((1 + w) / 2 *
      ((if 0 ≤ kp then (kp : ℝ) * 0.6931471808 else (kp : ℝ) * 0.6931471803) +
        (if 0 ≤ tp then 2 * (|tp| + |tp| ^ 3 / 3 + |tp| ^ 5 / 5 + |tp| ^ 7 / 7) +
            2 * |tp| ^ 9 / (9 * (1 - |tp| ^ 2))
         else -(2 * (|tp| + |tp| ^ 3 / 3 + |tp| ^ 5 / 5 + |tp| ^ 7 / 7)))) +
      (1 - w) / 2 *
      ((if 0 ≤ kq then (kq : ℝ) * 0.6931471808 else (kq : ℝ) * 0.6931471803) +
        (if 0 ≤ tq then 2 * (|tq| + |tq| ^ 3 / 3 + |tq| ^ 5 / 5 + |tq| ^ 7 / 7) +
            2 * |tq| ^ 9 / (9 * (1 - |tq| ^ 2))
         else -(2 * (|tq| + |tq| ^ 3 / 3 + |tq| ^ 5 / 5 + |tq| ^ 7 / 7))))))
    (hhi : -((1 + w) / 2 *
      ((if 0 ≤ kp then (kp : ℝ) * 0.6931471803 else (kp : ℝ) * 0.6931471808) +
        (if 0 ≤ tp then 2 * (|tp| + |tp| ^ 3 / 3 + |tp| ^ 5 / 5 + |tp| ^ 7 / 7)
         else -(2 * (|tp| + |tp| ^ 3 / 3 + |tp| ^ 5 / 5 + |tp| ^ 7 / 7) +
            2 * |tp| ^ 9 / (9 * (1 - |tp| ^ 2))))) +
      (1 - w) / 2 *
      ((if 0 ≤ kq then (kq : ℝ) * 0.6931471803 else (kq : ℝ) * 0.6931471808) +
        (if 0 ≤ tq then 2 * (|tq| + |tq| ^ 3 / 3 + |tq| ^ 5 / 5 + |tq| ^ 7 / 7)
         else -(2 * (|tq| + |tq| ^ 3 / 3 + |tq| ^ 5 / 5 + |tq| ^ 7 / 7) +
            2 * |tq| ^ 9 / (9 * (1 - |tq| ^ 2)))))) ≤ hi) :
    lo ≤ binEntNat ((1 + w) / 2) ∧ binEntNat ((1 + w) / 2) ≤ hi := by
  have hp_pos : 0 < (1 + w) / 2 := by linarith
  have hq_pos : 0 < (1 - w) / 2 := by linarith
  obtain ⟨hlp_lo, hlp_hi⟩ := log_bounds_of_dyadic hp_pos htp hp_eq
  obtain ⟨hlq_lo, hlq_hi⟩ := log_bounds_of_dyadic hq_pos htq hq_eq
  have hbin : binEntNat ((1 + w) / 2) =
      -((1 + w) / 2 * Real.log ((1 + w) / 2) + (1 - w) / 2 * Real.log ((1 - w) / 2)) := by
    unfold binEntNat
    rw [show 1 - (1 + w) / 2 = (1 - w) / 2 by ring]
    simp only [Real.negMulLog]; ring
  rw [hbin]
  constructor
  · have h1 := mul_le_mul_of_nonneg_left hlp_hi hp_pos.le
    have h2 := mul_le_mul_of_nonneg_left hlq_hi hq_pos.le
    linarith
  · have h1 := mul_le_mul_of_nonneg_left hlp_lo hp_pos.le
    have h2 := mul_le_mul_of_nonneg_left hlq_lo hq_pos.le
    linarith

/-- Helper: evaluate certified lower & upper bounds on `phiFunc u` (`0 < u < 1`). -/
private lemma phiFunc_bounds_of_dyadic {u lo hi t : ℝ} {k : ℤ}
    (hu0 : 0 < u) (hu1 : u < 1) (ht : |t| < 1)
    (heq : (1 + u) / (1 - u) = (2 : ℝ) ^ k * ((1 + t) / (1 - t)))
    (hlo : lo ≤ ((1 - u ^ 2) / u ^ 2) *
      (((if 0 ≤ k then (k : ℝ) * 0.6931471803 else (k : ℝ) * 0.6931471808) +
        (if 0 ≤ t then 2 * (|t| + |t| ^ 3 / 3 + |t| ^ 5 / 5 + |t| ^ 7 / 7)
         else -(2 * (|t| + |t| ^ 3 / 3 + |t| ^ 5 / 5 + |t| ^ 7 / 7) +
            2 * |t| ^ 9 / (9 * (1 - |t| ^ 2))))) / (2 * u) - 1))
    (hhi : ((1 - u ^ 2) / u ^ 2) *
      (((if 0 ≤ k then (k : ℝ) * 0.6931471808 else (k : ℝ) * 0.6931471803) +
        (if 0 ≤ t then 2 * (|t| + |t| ^ 3 / 3 + |t| ^ 5 / 5 + |t| ^ 7 / 7) +
            2 * |t| ^ 9 / (9 * (1 - |t| ^ 2))
         else -(2 * (|t| + |t| ^ 3 / 3 + |t| ^ 5 / 5 + |t| ^ 7 / 7)))) / (2 * u) - 1) ≤ hi) :
    lo ≤ phiFunc u ∧ phiFunc u ≤ hi := by
  have hq : 0 < (1 + u) / (1 - u) := div_pos (by linarith) (by linarith)
  obtain ⟨hl_lo, hl_hi⟩ := log_bounds_of_dyadic hq ht heq
  have hc : 0 < (1 - u ^ 2) / u ^ 2 := div_pos (by nlinarith) (sq_pos_of_pos hu0)
  unfold phiFunc
  constructor
  · exact le_trans hlo (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (div_le_div_of_nonneg_right hl_lo (by positivity)) 1) hc.le)
  · exact le_trans (mul_le_mul_of_nonneg_left
      (sub_le_sub_right (div_le_div_of_nonneg_right hl_hi (by positivity)) 1) hc.le) hhi

/-! ## Section 5: Concrete Counterexamples (`X_{1/50}` and Paper p. 4 State) -/

/-- Helper: certified IVT localization of the Eq. (15) root at `m = 1/50` to `(116/1000, 117/1000)`. -/
private lemma xm_1_50_root_exists :
    ∃ ε ∈ Set.Ioo (116 / 1000 : ℝ) (117 / 1000), x3AngleDiscord (1 / 50) ε (Real.pi / 2) = ε := by
  have hm0 : (0 : ℝ) < 1 / 50 := by norm_num
  have hm1 : 2 * (1 / 50 : ℝ) < 1 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let ψ : ℝ → ℝ := fun ε =>
    binEntNat ((1 + Real.sqrt (((1 - ε) * (-(24 / 25))) ^ 2 + ε ^ 2)) / 2) +
    binEntNat ((1 + (1 - ε) * (24 / 25)) / 2) -
    binEntNat ((1 + (1 - 2 * ε)) / 2) -
    (1 - ε) * binEntNat ((1 + 24 / 25) / 2) - ε * Real.log 2
  have hψ_eq : ∀ ε ∈ Set.Icc (116 / 1000 : ℝ) (117 / 1000),
      ψ ε = (x3AngleDiscord (1 / 50) ε (Real.pi / 2) - ε) * Real.log 2 := by
    intro ε ⟨hlo, hhi⟩
    rw [(x3State_eq14_and_boundaries hm0.le hm1.le (by linarith) (by linarith)).2.2]
    have hneg1 : binEntH ((1 - ε) * (2 * (1 / 50 : ℝ) - 1)) = binEntH ((1 - ε) * (24 / 25)) := by
      rw [show (1 - ε) * (2 * (1 / 50 : ℝ) - 1) = -((1 - ε) * (24 / 25)) by ring, binEntH_neg]
    have hneg2 : binEntH (2 * ε - 1) = binEntH (1 - 2 * ε) := by
      rw [show 2 * ε - 1 = -(1 - 2 * ε) by ring, binEntH_neg]
    have hneg3 : binEntH (2 * (1 / 50 : ℝ) - 1) = binEntH (24 / 25) := by
      rw [show (2 * (1 / 50 : ℝ) - 1 : ℝ) = -(24 / 25) by norm_num, binEntH_neg]
    have hsq : ((1 - ε) * (2 * (1 / 50 : ℝ) - 1)) ^ 2 + ε ^ 2 =
        ((1 - ε) * (-(24 / 25))) ^ 2 + ε ^ 2 := by ring
    rw [hsq, hneg1, hneg2, hneg3]
    dsimp only [ψ]
    unfold binEntH binEntNat
    simp only [show ∀ w : ℝ, 1 - (1 + w) / 2 = (1 - w) / 2 by intro w; ring]
    field_simp [hlog2_pos.ne']
  have hHm : (0.098039 : ℝ) ≤ binEntNat ((1 + 24 / 25) / 2) ∧
      binEntNat ((1 + 24 / 25) / 2) ≤ 0.098040 :=
    binEntNat_half_bounds (w := 24 / 25) (kp := 0) (kq := -6) (tp := -1 / 99) (tq := 7 / 57)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hψ_116 : 0 < ψ (116 / 1000) := by
    have hu0_le : Real.sqrt (((1 - 116 / 1000 : ℝ) * (-(24 / 25))) ^ 2 + (116 / 1000) ^ 2) ≤
        85654 / 100000 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    have hHu0_ge : (0.258091 : ℝ) ≤ binEntNat ((1 + Real.sqrt (((1 - 116 / 1000 : ℝ) *
        (-(24 / 25))) ^ 2 + (116 / 1000) ^ 2)) / 2) := by
      have hb := (binEntNat_half_bounds (w := 85654 / 100000) (lo := 0.258091) (hi := 0.258092)
        (kp := 0) (kq := -4) (tp := -7173 / 192827) (tq := 923 / 13423)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
      exact le_trans hb (binEntNat_half_anti (Real.sqrt_nonneg _) hu0_le (by norm_num))
    have hHx : (0.268089 : ℝ) ≤ binEntNat ((1 + (1 - 116 / 1000 : ℝ) * (24 / 25)) / 2) := by
      have hval : (1 - 116 / 1000 : ℝ) * (24 / 25) = 2652 / 3125 := by norm_num
      rw [hval]
      exact (binEntNat_half_bounds (w := 2652 / 3125) (lo := 0.268089) (hi := 0.268090)
        (kp := 0) (kq := -4) (tp := -473 / 12027) (tq := 659 / 6909)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
    have hHt : binEntNat ((1 + (1 - 2 * (116 / 1000 : ℝ))) / 2) ≤ 0.358879 := by
      have hval : (1 - 2 * (116 / 1000 : ℝ)) = 96 / 125 := by norm_num
      rw [hval]
      exact (binEntNat_half_bounds (w := 96 / 125) (lo := 0.358878) (hi := 0.358879)
        (kp := 0) (kq := -3) (tp := -29 / 471) (tq := -9 / 241)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
    dsimp only [ψ]
    linarith [hHu0_ge, hHx, hHt, hHm.2, Real.log_two_lt_d9]
  have hψ_117 : ψ (117 / 1000) < 0 := by
    have hu0_ge : (85571 / 100000 : ℝ) ≤
        Real.sqrt (((1 - 117 / 1000 : ℝ) * (-(24 / 25))) ^ 2 + (117 / 1000) ^ 2) := by
      rw [Real.le_sqrt (by norm_num) (by positivity)]; norm_num
    have hu0_le1 : Real.sqrt (((1 - 117 / 1000 : ℝ) * (-(24 / 25))) ^ 2 + (117 / 1000) ^ 2) ≤ 1 := by
      rw [Real.sqrt_le_one]; norm_num
    have hHu0_le : binEntNat ((1 + Real.sqrt (((1 - 117 / 1000 : ℝ) *
        (-(24 / 25))) ^ 2 + (117 / 1000) ^ 2)) / 2) ≤ 0.259153 := by
      have hb := (binEntNat_half_bounds (w := 85571 / 100000) (lo := 0.259152) (hi := 0.259153)
        (kp := 0) (kq := -4) (tp := -14429 / 385571) (tq := 1929 / 26929)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
      exact le_trans (binEntNat_half_anti (by norm_num) hu0_ge hu0_le1) hb
    have hHx : binEntNat ((1 + (1 - 117 / 1000 : ℝ) * (24 / 25)) / 2) ≤ 0.269290 := by
      have hval : (1 - 117 / 1000 : ℝ) * (24 / 25) = 2649 / 3125 := by norm_num
      rw [hval]
      exact (binEntNat_half_bounds (w := 2649 / 3125) (lo := 0.269289) (hi := 0.269290)
        (kp := 0) (kq := -4) (tp := -119 / 3006) (tq := 683 / 6933)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).2
    have hHt : (0.360904 : ℝ) ≤ binEntNat ((1 + (1 - 2 * (117 / 1000 : ℝ))) / 2) := by
      have hval : (1 - 2 * (117 / 1000 : ℝ)) = 383 / 500 := by norm_num
      rw [hval]
      exact (binEntNat_half_bounds (w := 383 / 500) (lo := 0.360904) (hi := 0.360905)
        (kp := 0) (kq := -3) (tp := -117 / 1883) (tq := -4 / 121)
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)).1
    dsimp only [ψ]
    linarith [hHu0_le, hHx, hHt, hHm.1, Real.log_two_gt_d9]
  have hcont_bin : Continuous binEntNat :=
    Real.continuous_negMulLog.add (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))
  have hψ_cont : ContinuousOn ψ (Set.Icc (116 / 1000) (117 / 1000)) := by
    refine Continuous.continuousOn ?_
    dsimp only [ψ]
    have h1 : Continuous fun ε : ℝ =>
        binEntNat ((1 + Real.sqrt (((1 - ε) * -(24 / 25)) ^ 2 + ε ^ 2)) / 2) :=
      hcont_bin.comp (((continuous_const.add
        (Real.continuous_sqrt.comp (by fun_prop))).div_const 2))
    have h2 : Continuous fun ε : ℝ => binEntNat ((1 + (1 - ε) * (24 / 25)) / 2) :=
      hcont_bin.comp (by fun_prop)
    have h3 : Continuous fun ε : ℝ => binEntNat ((1 + (1 - 2 * ε)) / 2) :=
      hcont_bin.comp (by fun_prop)
    have h4 : Continuous fun ε : ℝ => (1 - ε) * binEntNat ((1 + 24 / 25) / 2) := by fun_prop
    have h5 : Continuous fun ε : ℝ => ε * Real.log 2 := by fun_prop
    exact (((h1.add h2).sub h3).sub h4).sub h5
  obtain ⟨ε, hε_mem, hψε⟩ := intermediate_value_Ioo' (by norm_num : (116 / 1000 : ℝ) ≤ 117 / 1000)
    hψ_cont ⟨hψ_117, hψ_116⟩
  refine ⟨ε, hε_mem, ?_⟩
  have h := hψ_eq ε ⟨hε_mem.1.le, hε_mem.2.le⟩
  rw [hψε] at h
  rcases mul_eq_zero.mp h.symm with h0 | h0
  · linarith
  · exact absurd h0 hlog2_pos.ne'

/-- Helper: uniform rational bracket `19/100 < K₀ < 24/100` for `X_3(1/50, ε)` on
`ε ∈ (116/1000, 117/1000)`. -/
private lemma xm_1_50_k0_bounds {ε : ℝ} (hε_mem : ε ∈ Set.Ioo (116 / 1000 : ℝ) (117 / 1000)) :
    (19 / 100 : ℝ) <
      k0Const (ε / 2) ((1 - ε) * (1 / 50)) ((1 - ε) * (1 - 1 / 50)) (ε / 2) (ε / 2) 0 ∧
    k0Const (ε / 2) ((1 - ε) * (1 / 50)) ((1 - ε) * (1 - 1 / 50)) (ε / 2) (ε / 2) 0 < 24 / 100 := by
  obtain ⟨_, hy, ht, hs, _, _⟩ := x3State_pauli_params (1 / 50) ε
  set x := (1 - ε) * (2 * (1 / 50 : ℝ) - 1)
  set t := 2 * ε - 1
  have hε0 : 0 < ε := by linarith only [hε_mem.1]
  have h1e : 0 < 1 - ε := by linarith only [hε_mem.2]
  have hyt_pos : 0 < (-x) ^ 2 + ε ^ 2 - t ^ 2 := by
    dsimp only [x, t]; nlinarith only [hε_mem.1, hε_mem.2]
  have hK0_eq : k0Const (ε / 2) ((1 - ε) * (1 / 50)) ((1 - ε) * (1 - 1 / 50)) (ε / 2) (ε / 2) 0 =
      (16 * (1 - ε) ^ 2 * ((1 / 50 : ℝ) * (49 / 50)) *
        ((1 - ε) ^ 2 * ((1 / 50 : ℝ) * (49 / 50)) - ε ^ 2)) /
      (ε ^ 2 * ((-x) ^ 2 + ε ^ 2 - t ^ 2)) := by
    unfold k0Const sMinus sPlus
    dsimp only
    rw [hy, ht, hs]
    have hsq1 : Real.sqrt (ε / 2 * (ε / 2)) = ε / 2 := Real.sqrt_mul_self (by linarith only [hε0])
    have hsq2 : Real.sqrt ((1 - ε) * (1 / 50) * ((1 - ε) * (1 - 1 / 50))) =
        (1 - ε) * Real.sqrt ((1 / 50 : ℝ) * (49 / 50)) := by
      rw [show (1 - ε) * (1 / 50 : ℝ) * ((1 - ε) * (1 - 1 / 50)) =
            ((1 - ε) * (1 - ε)) * ((1 / 50 : ℝ) * (49 / 50)) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_mul_self h1e.le]
    rw [hsq1, hsq2]
    have hab2 : (2 * |ε / 2 - (1 - ε) * Real.sqrt ((1 / 50 : ℝ) * (49 / 50))|) ^ 2 =
        (2 * (ε / 2 - (1 - ε) * Real.sqrt ((1 / 50 : ℝ) * (49 / 50)))) ^ 2 := by
      rw [mul_pow, sq_abs, ← mul_pow]
    rw [hab2]
    have hsq_rt : Real.sqrt ((1 / 50 : ℝ) * (49 / 50)) ^ 2 = (1 / 50 : ℝ) * (49 / 50) :=
      Real.sq_sqrt (by norm_num)
    congr 1
    calc ((2 * (ε / 2 - (1 - ε) * Real.sqrt ((1 / 50 : ℝ) * (49 / 50)))) ^ 2 - ε ^ 2) *
            ((2 * (ε / 2 + (1 - ε) * Real.sqrt ((1 / 50 : ℝ) * (49 / 50)))) ^ 2 - ε ^ 2)
        = 16 * (1 - ε) ^ 2 * Real.sqrt ((1 / 50 : ℝ) * (49 / 50)) ^ 2 *
            ((1 - ε) ^ 2 * Real.sqrt ((1 / 50 : ℝ) * (49 / 50)) ^ 2 - ε ^ 2) := by ring
      _ = 16 * (1 - ε) ^ 2 * ((1 / 50 : ℝ) * (49 / 50)) *
            ((1 - ε) ^ 2 * ((1 / 50 : ℝ) * (49 / 50)) - ε ^ 2) := by rw [hsq_rt]
  rw [hK0_eq]
  have hden_pos : 0 < ε ^ 2 * ((-x) ^ 2 + ε ^ 2 - t ^ 2) := mul_pos (sq_pos_of_pos hε0) hyt_pos
  have h1e_lo : (883 / 1000 : ℝ) < 1 - ε := by linarith only [hε_mem.2]
  have h1e_hi : 1 - ε < (884 / 1000 : ℝ) := by linarith only [hε_mem.1]
  have h1e2_lo : (77968 / 100000 : ℝ) < (1 - ε) ^ 2 := by nlinarith only [h1e_lo]
  have h1e2_hi : (1 - ε) ^ 2 < (78146 / 100000 : ℝ) := by nlinarith only [h1e_lo, h1e_hi]
  have hε2_lo : (13456 / 1000000 : ℝ) < ε ^ 2 := by nlinarith only [hε_mem.1]
  have hε2_hi : ε ^ 2 < (1369 / 100000 : ℝ) := by nlinarith only [hε_mem.1, hε_mem.2]
  have hnum_lo : (389 / 1000000 : ℝ) < 16 * (1 - ε) ^ 2 * ((1 / 50 : ℝ) * (49 / 50)) *
      ((1 - ε) ^ 2 * ((1 / 50 : ℝ) * (49 / 50)) - ε ^ 2) := by
    have ha : (1591 / 1000000 : ℝ) < (1 - ε) ^ 2 * ((1 / 50 : ℝ) * (49 / 50)) - ε ^ 2 := by
      linarith only [h1e2_lo, hε2_hi]
    nlinarith only [h1e2_lo, ha]
  have hnum_hi : 16 * (1 - ε) ^ 2 * ((1 / 50 : ℝ) * (49 / 50)) *
      ((1 - ε) ^ 2 * ((1 / 50 : ℝ) * (49 / 50)) - ε ^ 2) < (457 / 1000000 : ℝ) := by
    have ha : (1 - ε) ^ 2 * ((1 / 50 : ℝ) * (49 / 50)) - ε ^ 2 < (1861 / 1000000 : ℝ) := by
      linarith only [h1e2_hi, hε2_lo]
    nlinarith only [h1e2_lo, h1e2_hi, ha]
  have hyt_lo : (1433 / 10000 : ℝ) < (-x) ^ 2 + ε ^ 2 - t ^ 2 := by
    have h1 : (-x) ^ 2 + ε ^ 2 - t ^ 2 =
        -(49 / 625) + (1348 / 625) * ε - (1299 / 625) * ε ^ 2 := by
      dsimp only [x, t]; ring
    rw [h1]
    linarith only [hε_mem.1, hε2_hi]
  have hyt_hi : (-x) ^ 2 + ε ^ 2 - t ^ 2 < (1460 / 10000 : ℝ) := by
    have h1 : (-x) ^ 2 + ε ^ 2 - t ^ 2 =
        -(49 / 625) + (1348 / 625) * ε - (1299 / 625) * ε ^ 2 := by
      dsimp only [x, t]; ring
    rw [h1]
    linarith only [hε_mem.2, hε2_lo]
  have hden_lo : (192 / 100000 : ℝ) < ε ^ 2 * ((-x) ^ 2 + ε ^ 2 - t ^ 2) := by
    nlinarith only [hε2_lo, hyt_lo]
  have hden_hi : ε ^ 2 * ((-x) ^ 2 + ε ^ 2 - t ^ 2) < (200 / 100000 : ℝ) := by
    nlinarith only [hε2_lo, hε2_hi, hyt_lo, hyt_hi]
  constructor
  · rw [lt_div_iff₀ hden_pos]; linarith only [hnum_lo, hden_hi]
  · rw [div_lt_iff₀ hden_pos]; linarith only [hnum_hi, hden_lo]

/-- **Instantiation A (`X_m` at `m = 1/50`, Eq. (15) & Figs. 3–4)**:
1. There exists `ε* ∈ (116/1000, 117/1000)` solving Eq. (15) `D_{π/2}(X_3(1/50, ε*)) = D_0 = ε*`
   strictly inside the white region (`B_X > 0 ∧ B_Z > 0`);
2. The ARA algorithm fails strictly (`projDiscordA_bit (X_{1/50}) < ε* = D_0 = D_{π/2}`) AND the
   3-outcome POVM Eq. (16) strictly beats all von Neumann measurements
   (`povmDiscordA_bit (X_{1/50}) < projDiscordA_bit (X_{1/50})`). -/
theorem xm_1_50_ara_failure_and_povm_separation :
    ∃ (ε : ℝ) (hε : ε ∈ Set.Ioo (116 / 1000 : ℝ) (117 / 1000)),
      0 < bX (1 / 50) ε ∧ 0 < bZ (1 / 50) ε ∧
      x3AngleDiscord (1 / 50) ε (Real.pi / 2) = ε ∧
      let X := x3State (1 / 50) ε (by norm_num) (by norm_num)
        (by linarith [hε.1]) (by linarith [hε.2])
      projDiscordA_bit X < ε ∧ povmDiscordA_bit X < projDiscordA_bit X := by
  have hm0 : (0 : ℝ) < 1 / 50 := by norm_num
  have hm1 : 2 * (1 / 50 : ℝ) < 1 := by norm_num
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  obtain ⟨ε, hε_mem, heq15⟩ := xm_1_50_root_exists
  have hε0 : 0 < ε := by linarith [hε_mem.1]
  have h1e : 0 < 1 - ε := by linarith [hε_mem.2]
  have hBX_pos : 0 < bX (1 / 50) ε := by
    unfold bX
    rw [sub_pos, div_lt_iff₀ h1e]
    have hrt : (139 / 1000 : ℝ) < Real.sqrt ((1 / 50 : ℝ) * (1 - 1 / 50)) := by
      rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [hrt, hε_mem.1, hε_mem.2]
  have hBZ_pos : 0 < bZ (1 / 50) ε := by
    unfold bZ
    rw [sub_pos, lt_div_iff₀ h1e]
    nlinarith [hε_mem.1, hε_mem.2]
  -- Check inflection hypotheses uniformly for ε ∈ (116/1000, 117/1000)!
  obtain ⟨hx, hy, ht, hs, _, hsu⟩ := x3State_pauli_params (1 / 50) ε
  set x := (1 - ε) * (2 * (1 / 50 : ℝ) - 1)
  set t := 2 * ε - 1
  have hyt_pos : 0 < (-x) ^ 2 + ε ^ 2 - t ^ 2 := by
    dsimp only [x, t]; nlinarith [hε_mem.1, hε_mem.2]
  have hdom := x3State_interior_dom hm0 hm1 hε0 (by linarith [hε_mem.2])
  have hp1 : 0 < 1 + x := by dsimp only [x]; linarith [hε_mem.1, hε_mem.2]
  have hD1_eq : deltaSq (-x) t ε 1 = (-x + t) ^ 2 := by unfold deltaSq; ring
  have hyt1_pos : 0 < -x + t := by dsimp only [x, t]; linarith [hε_mem.1, hε_mem.2]
  have hD1_pos : 0 < deltaSq (-x) t ε 1 := by rw [hD1_eq]; exact sq_pos_of_pos hyt1_pos
  have hD1_lt : Real.sqrt (deltaSq (-x) t ε 1) < 1 + x := by
    rw [hD1_eq, Real.sqrt_sq hyt1_pos.le]; dsimp only [x, t]; linarith [hε_mem.1, hε_mem.2]
  have hLm1 : linearL x (-x) t ε (-1) < 0 := by
    unfold linearL; dsimp only [x, t]
    have h1 : (2 * ε - 1) * -((1 - ε) * (2 * (1 / 50 : ℝ) - 1)) -
        (1 - ε) * (2 * (1 / 50 : ℝ) - 1) * (ε ^ 2 + (-((1 - ε) * (2 * (1 / 50 : ℝ) - 1))) ^ 2) +
        -1 * ((2 * ε - 1) ^ 2 - ε ^ 2 -
          (1 - ε) * (2 * (1 / 50 : ℝ) - 1) * -((1 - ε) * (2 * (1 / 50 : ℝ) - 1)) * (2 * ε - 1)) =
        (-1 / 15625 : ℝ) * (2401 - 8428 * ε - 51597 * ε ^ 2 + 57624 * ε ^ 3) := by ring
    rw [h1]
    have hε2_hi : ε ^ 2 < (1369 / 100000 : ℝ) := by nlinarith only [hε_mem.1, hε_mem.2]
    have hε3_lo : (0 : ℝ) < ε ^ 3 := pow_pos hε0 3
    linarith only [hε_mem.1, hε_mem.2, hε2_hi, hε3_lo]
  have hLp1 : linearL x (-x) t ε 1 < 0 := by
    unfold linearL; dsimp only [x, t]
    have h1 : (2 * ε - 1) * -((1 - ε) * (2 * (1 / 50 : ℝ) - 1)) -
        (1 - ε) * (2 * (1 / 50 : ℝ) - 1) * (ε ^ 2 + (-((1 - ε) * (2 * (1 / 50 : ℝ) - 1))) ^ 2) +
        1 * ((2 * ε - 1) ^ 2 - ε ^ 2 -
          (1 - ε) * (2 * (1 / 50 : ℝ) - 1) * -((1 - ε) * (2 * (1 / 50 : ℝ) - 1)) * (2 * ε - 1)) =
        (-1 / 15625 : ℝ) * (-49 + 1372 * ε - 1347 * ε ^ 2 + 24 * ε ^ 3) := by ring
    rw [h1]
    have hε2_hi : ε ^ 2 < (1369 / 100000 : ℝ) := by nlinarith only [hε_mem.1, hε_mem.2]
    have hε3_lo : (0 : ℝ) < ε ^ 3 := pow_pos hε0 3
    linarith only [hε_mem.1, hε_mem.2, hε2_hi, hε3_lo]
  have hK0_bounds := xm_1_50_k0_bounds hε_mem
  -- Bound Φ(u(0)) < Φ(85/100) < 19/100 < K₀ < 24/100 < Φ(54/100) < Φ(u(1))!
  have hphi_85 : phiFunc (17 / 20) ≤ 19 / 100 :=
    (phiFunc_bounds_of_dyadic (u := 17 / 20) (lo := 0.1835) (hi := 19 / 100)
      (k := 4) (t := -11 / 85) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
  have hphi_54 : (24 / 100 : ℝ) ≤ phiFunc (27 / 50) :=
    (phiFunc_bounds_of_dyadic (u := 27 / 50) (lo := 24 / 100) (hi := 0.289)
      (k := 2) (t := -15 / 169) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
  have hu0_gt : (17 / 20 : ℝ) < Real.sqrt (deltaSq (-x) t ε 0) := by
    rw [Real.lt_sqrt (by norm_num)]
    unfold deltaSq; dsimp only [x]
    nlinarith only [hε_mem.1, hε_mem.2]
  have hu0_lt1 : Real.sqrt (deltaSq (-x) t ε 0) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]
    unfold deltaSq; dsimp only [x]
    nlinarith only [hε_mem.1, hε_mem.2]
  have hphi0_lt : phiFunc (Real.sqrt (deltaSq (-x) t ε 0)) <
      k0Const (ε / 2) ((1 - ε) * (1 / 50)) ((1 - ε) * (1 - 1 / 50)) (ε / 2) (ε / 2) 0 := by
    have hanti := phiFunc_strictAntiOn (by norm_num) ⟨by linarith only [hu0_gt], hu0_lt1⟩ hu0_gt
    linarith only [hanti, hphi_85, hK0_bounds.1]
  have hu1_lt : Real.sqrt (deltaSq (-x) t ε 1) / (1 + x) < 27 / 50 := by
    rw [hD1_eq, Real.sqrt_sq hyt1_pos.le, div_lt_iff₀ hp1]
    dsimp only [x, t]; linarith only [hε_mem.1, hε_mem.2]
  have hu1_pos : 0 < Real.sqrt (deltaSq (-x) t ε 1) / (1 + x) := div_pos (Real.sqrt_pos.mpr hD1_pos) hp1
  have hphi1_gt : k0Const (ε / 2) ((1 - ε) * (1 / 50)) ((1 - ε) * (1 - 1 / 50)) (ε / 2) (ε / 2) 0 <
      phiFunc (Real.sqrt (deltaSq (-x) t ε 1) / (1 + x)) := by
    have hanti := phiFunc_strictAntiOn ⟨hu1_pos, by linarith only [hu1_lt]⟩ (by norm_num) hu1_lt
    linarith only [hanti, hphi_54, hK0_bounds.2]
  -- Eq. (15) means F(0) = F(1), i.e., gNat(0) = (gNat(1) + gNat(-1)) / 2!
  have hEq01 : gNat x (-x) t ε 0 = (gNat x (-x) t ε 1 + gNat x (-x) t ε (-1)) / 2 := by
    have hD0 := (x3State_eq14_and_boundaries hm0.le hm1.le hε0.le (by linarith only [hε_mem.2])).2.1
    have hEq := heq15.trans hD0.symm
    unfold x3AngleDiscord at hEq
    rw [Real.cos_pi_div_two, Real.cos_zero, neg_zero] at hEq
    dsimp only at hEq
    have h2l : (2 * Real.log 2 : ℝ) ≠ 0 := by positivity
    dsimp only [x, t]
    have hmul : (gNat ((1 - ε) * (2 * (1 / 50 : ℝ) - 1)) (-((1 - ε) * (2 * (1 / 50 : ℝ) - 1)))
        (2 * ε - 1) ε 0 +
      gNat ((1 - ε) * (2 * (1 / 50 : ℝ) - 1)) (-((1 - ε) * (2 * (1 / 50 : ℝ) - 1)))
        (2 * ε - 1) ε 0) / (2 * Real.log 2) =
      (gNat ((1 - ε) * (2 * (1 / 50 : ℝ) - 1)) (-((1 - ε) * (2 * (1 / 50 : ℝ) - 1)))
        (2 * ε - 1) ε 1 +
      gNat ((1 - ε) * (2 * (1 / 50 : ℝ) - 1)) (-((1 - ε) * (2 * (1 / 50 : ℝ) - 1)))
        (2 * ε - 1) ε (-1)) / (2 * Real.log 2) := by linarith only [hEq]
    have hsum := (div_left_inj' h2l).mp hmul
    linarith only [hsum]
  have hsep := strict_povm_lt_proj_of_inflection (ε / 2) ((1 - ε) * (1 / 50))
    ((1 - ε) * (1 - 1 / 50)) (ε / 2) (ε / 2) 0
    (by linarith only [hε0]) (by positivity) (by positivity) (by linarith only [hε0]) (by ring)
    (by nlinarith only [hε0]) (by rw [zero_pow (by norm_num)]; positivity)
    hsu (by rw [hs]; exact hε0)
    (by rw [hy, ht, hs]; exact hyt_pos)
    (by rw [hx, hy, ht, hs]; exact hdom)
    (by rw [hx]; exact hp1)
    (by rw [hy, ht, hs]; exact hD1_pos)
    (by rw [hx, hy, ht, hs]; exact hD1_lt)
    (by rw [hx, hy, ht, hs]; exact hLm1)
    (by rw [hx, hy, ht, hs]; exact hLp1)
    (by rw [hy, ht, hs]; exact hphi0_lt)
    (by rw [hx, hy, ht, hs]; exact hphi1_gt)
    (Or.inl (by rw [hx, hy, ht, hs]; exact hEq01))
  rw [hx, hy, ht, hs] at hsep
  -- Identify D0 = ε!
  have hD0_eq : (Sᵥₙ (x3State (1 / 50) ε hm0.le hm1.le hε0.le (by linarith only [hε_mem.2])).traceRight -
      Sᵥₙ (x3State (1 / 50) ε hm0.le hm1.le hε0.le (by linarith only [hε_mem.2])) +
      (gNat x (-x) t ε 1 + gNat x (-x) t ε (-1)) / 2) / Real.log 2 = ε := by
    obtain ⟨htrR, hSX⟩ := x3State_entropy_and_marginal hm0.le hm1.le hε0.le (by linarith only [hε_mem.2])
    have h0 := (x3State_eq14_and_boundaries hm0.le hm1.le hε0.le (by linarith only [hε_mem.2])).2.1
    rw [htrR, hSX]
    conv_rhs => rw [← h0]
    unfold x3AngleDiscord
    rw [Real.cos_zero]
    dsimp only [x, t]
    field_simp [hlog2_pos.ne']
    ring
  dsimp only [x3State] at hD0_eq
  refine ⟨ε, hε_mem, hBX_pos, hBZ_pos, heq15, ?_, hsep.2⟩
  exact lt_of_lt_of_le hsep.1 ((min_le_left _ _).trans hD0_eq.le)

/-- Helper: certified nat-scale ARA gap `min(F(0), F(1)) - F(4/5) > 0.0029 ln 2` for the
p. 4 concrete state `(x, y, t, s) = (-0.8812, 0.9407, -0.9383, 0.2898)`. -/
private lemma p4_state_gap_nat :
    let x : ℝ := -8812 / 10000
    let y : ℝ := 9407 / 10000
    let t : ℝ := -9383 / 10000
    let s : ℝ := 2898 / 10000
    (29 / 10000 : ℝ) * Real.log 2 <
      min (gNat x y t s 0) ((gNat x y t s 1 + gNat x y t s (-1)) / 2) -
        (gNat x y t s (4 / 5) + gNat x y t s (-(4 / 5))) / 2 := by
  intro x y t s
  have hg0_lo : (0.045802 : ℝ) ≤ gNat x y t s 0 := by
    have hp : (0 : ℝ) < 1 + x * 0 := by dsimp [x]; norm_num
    rw [gNat_eq_mul_binEntNat hp]; dsimp only [x, y, t, s]
    have h1 : (1 + (-8812 / 10000 : ℝ) * 0) = 1 := by norm_num
    rw [h1, one_mul, div_one]
    have hsq_le : Real.sqrt (deltaSq (9407 / 10000) (-9383 / 10000) (2898 / 10000) 0) ≤
        123041 / 125000 := by
      rw [Real.sqrt_le_left (by norm_num)]; unfold deltaSq; norm_num
    have hb := (binEntNat_half_bounds (w := 123041 / 125000) (lo := 0.045802) (hi := 0.045803)
      (kp := 0) (kq := -7) (tp := -1959 / 498041) (tq := 47 / 31297)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    exact le_trans hb (binEntNat_half_anti (Real.sqrt_nonneg _) hsq_le (by norm_num))
  have hg1_lo : (0.082321 : ℝ) ≤ gNat x y t s 1 := by
    have hp : (0 : ℝ) < 1 + x * 1 := by dsimp [x]; norm_num
    rw [gNat_eq_mul_binEntNat hp]; dsimp only [x, y, t, s]
    have h1 : (1 + (-8812 / 10000 : ℝ) * 1) = 297 / 2500 := by norm_num
    have hd : Real.sqrt (deltaSq (9407 / 10000) (-9383 / 10000) (2898 / 10000) 1) / (297 / 2500) =
        2 / 99 := by
      have hds : deltaSq (9407 / 10000) (-9383 / 10000) (2898 / 10000) 1 = (24 / 10000) ^ 2 := by
        unfold deltaSq; norm_num
      rw [hds, Real.sqrt_sq (by norm_num)]; norm_num
    rw [h1, hd]
    have hb := (binEntNat_half_bounds (w := 2 / 99) (lo := 0.692943) (hi := 0.692944)
      (kp := -1) (kq := -1) (tp := 1 / 100) (tq := -1 / 98)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    nlinarith only [hb]
  have hgm1_lo : (0.009288 : ℝ) ≤ gNat x y t s (-1) := by
    have hp : (0 : ℝ) < 1 + x * (-1) := by dsimp [x]; norm_num
    rw [gNat_eq_mul_binEntNat hp]; dsimp only [x, y, t, s]
    have h1 : (1 + (-8812 / 10000 : ℝ) * (-1)) = 4703 / 2500 := by norm_num
    have hd : Real.sqrt (deltaSq (9407 / 10000) (-9383 / 10000) (2898 / 10000) (-1)) / (4703 / 2500) =
        9395 / 9406 := by
      have hds : deltaSq (9407 / 10000) (-9383 / 10000) (2898 / 10000) (-1) = (1879 / 1000) ^ 2 := by
        unfold deltaSq; norm_num
      rw [hds, Real.sqrt_sq (by norm_num)]; norm_num
    rw [h1, hd]
    have hb := (binEntNat_half_bounds (w := 9395 / 9406) (lo := 0.0049375) (hi := 0.004938)
      (kp := 0) (kq := -11) (tp := -11 / 37613) (tq := 929 / 10335)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
    nlinarith only [hb]
  have hg45_hi : gNat x y t s (4 / 5) ≤ 0.069736 := by
    have hp : (0 : ℝ) < 1 + x * (4 / 5) := by dsimp [x]; norm_num
    rw [gNat_eq_mul_binEntNat hp]; dsimp only [x, y, t, s]
    have h1 : (1 + (-8812 / 10000 : ℝ) * (4 / 5)) = 3688 / 12500 := by norm_num
    rw [h1]
    have hr_ge : (873097 / 1000000 : ℝ) ≤
        Real.sqrt (deltaSq (9407 / 10000) (-9383 / 10000) (2898 / 10000) (4 / 5)) / (3688 / 12500) := by
      rw [le_div_iff₀ (by norm_num), Real.le_sqrt (by norm_num) (by unfold deltaSq; positivity)]
      unfold deltaSq; norm_num
    have hr_le1 : Real.sqrt (deltaSq (9407 / 10000) (-9383 / 10000) (2898 / 10000) (4 / 5)) /
        (3688 / 12500) ≤ 1 := by
      rw [div_le_one (by norm_num), Real.sqrt_le_left (by norm_num)]
      unfold deltaSq; norm_num
    have hb := (binEntNat_half_bounds (w := 873097 / 1000000) (lo := 0.236360) (hi := 0.236361)
      (kp := 0) (kq := -4) (tp := -126903 / 3873097) (tq := 1903 / 251903)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    have hmono := binEntNat_half_anti (by norm_num) hr_ge hr_le1
    nlinarith only [hb, hmono]
  have hgm45_hi : gNat x y t s (-(4 / 5)) ≤ 0.017847 := by
    have hp : (0 : ℝ) < 1 + x * (-(4 / 5)) := by dsimp [x]; norm_num
    rw [gNat_eq_mul_binEntNat hp]; dsimp only [x, y, t, s]
    have h1 : (1 + (-8812 / 10000 : ℝ) * (-(4 / 5))) = 21312 / 12500 := by norm_num
    rw [h1]
    have hr_ge : (24931 / 25000 : ℝ) ≤
        Real.sqrt (deltaSq (9407 / 10000) (-9383 / 10000) (2898 / 10000) (-(4 / 5))) / (21312 / 12500) := by
      rw [le_div_iff₀ (by norm_num), Real.le_sqrt (by norm_num) (by unfold deltaSq; positivity)]
      unfold deltaSq; norm_num
    have hr_le1 : Real.sqrt (deltaSq (9407 / 10000) (-9383 / 10000) (2898 / 10000) (-(4 / 5))) /
        (21312 / 12500) ≤ 1 := by
      rw [div_le_one (by norm_num), Real.sqrt_le_left (by norm_num)]
      unfold deltaSq; norm_num
    have hb := (binEntNat_half_bounds (w := 24931 / 25000) (lo := 0.010467) (hi := 0.0104673)
      (kp := 0) (kq := -10) (tp := -69 / 99931) (tq := 1291 / 7541)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
    have hmono := binEntNat_half_anti (by norm_num) hr_ge hr_le1
    nlinarith only [hb, hmono]
  have hln2 := Real.log_two_lt_d9
  rw [lt_sub_iff_add_lt, lt_min_iff]
  constructor <;> linarith only [hg0_lo, hg1_lo, hgm1_lo, hg45_hi, hgm45_hi, hln2]

/-- Helper: certified bracket `8/100 < K₀ < 9/100` for the p. 4 concrete state. -/
private lemma p4_state_k0_bounds :
    (8 / 100 : ℝ) < k0Const (303 / 10000) (291 / 10000) (18801 / 20000) (11 / 20000) 0 (1449 / 10000) ∧
    k0Const (303 / 10000) (291 / 10000) (18801 / 20000) (11 / 20000) 0 (1449 / 10000) < 9 / 100 := by
  unfold k0Const sMinus sPlus
  dsimp only
  have hy' : yParam (303 / 10000) (291 / 10000) (18801 / 20000) (11 / 20000) = 9407 / 10000 := by
    unfold yParam; norm_num
  have ht' : tParam (303 / 10000) (291 / 10000) (18801 / 20000) (11 / 20000) = -9383 / 10000 := by
    unfold tParam; norm_num
  have hs' : sParam 0 (1449 / 10000) = 2898 / 10000 := by unfold sParam; norm_num
  rw [hy', ht', hs']
  set a := Real.sqrt ((303 / 10000 : ℝ) * (11 / 20000))
  set b := Real.sqrt ((291 / 10000 : ℝ) * (18801 / 20000))
  have ha_lo : (4082 / 1000000 : ℝ) < a := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have ha_hi : a < (4083 / 1000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hb_lo : (165394 / 1000000 : ℝ) < b := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hb_hi : b < (165395 / 1000000 : ℝ) := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hab : |a - b| = b - a := by rw [abs_of_neg (by linarith only [ha_hi, hb_lo])]; ring
  rw [hab]
  have hden_pos : (0 : ℝ) < (2898 / 10000) ^ 2 *
      ((9407 / 10000) ^ 2 + (2898 / 10000) ^ 2 - (-9383 / 10000) ^ 2) := by norm_num
  have hsm_lo : (32262 / 100000 : ℝ) < 2 * (b - a) := by linarith only [ha_hi, hb_lo]
  have hsm_hi : 2 * (b - a) < (32263 / 100000 : ℝ) := by linarith only [ha_lo, hb_hi]
  have hsp_lo : (33895 / 100000 : ℝ) < 2 * (a + b) := by linarith only [ha_lo, hb_lo]
  have hsp_hi : 2 * (a + b) < (33896 / 100000 : ℝ) := by linarith only [ha_hi, hb_hi]
  have hf1_lo : (2009 / 100000 : ℝ) < (2 * (b - a)) ^ 2 - (2898 / 10000) ^ 2 := by
    nlinarith only [hsm_lo]
  have hf1_hi : (2 * (b - a)) ^ 2 - (2898 / 10000) ^ 2 < (2011 / 100000 : ℝ) := by
    nlinarith only [hsm_lo, hsm_hi]
  have hf2_lo : (3090 / 100000 : ℝ) < (2 * (a + b)) ^ 2 - (2898 / 10000) ^ 2 := by
    nlinarith only [hsp_lo]
  have hf2_hi : (2 * (a + b)) ^ 2 - (2898 / 10000) ^ 2 < (3092 / 100000 : ℝ) := by
    nlinarith only [hsp_lo, hsp_hi]
  constructor
  · rw [lt_div_iff₀ hden_pos]; nlinarith only [hf1_lo, hf2_lo]
  · rw [div_lt_iff₀ hden_pos]; nlinarith only [hf1_lo, hf1_hi, hf2_lo, hf2_hi]

/-- **Instantiation B (Paper p. 4 Concrete Counterexample)**:
The explicit real X-state with `x = -0.8812`, `y = 0.9407`, `s = u = 0.2898`, `t = -0.9383`
(`ρ₀₀ = 0.0303`, `ρ₁₁ = 0.0291`, `ρ₂₂ = 0.94005`, `ρ₃₃ = 0.00055`, `ρ₀₃ = 0`, `ρ₁₂ = 0.1449`):
1. Is a valid real X-state with exact Pauli parameters `(x, y, t, s, u)`;
2. Violates the ARA algorithm by **more than `0.0029` bits**
   (`min D_0 D_{π/2} - projDiscordA_bit X > 29 / 10000`, matching p. 4 right col);
3. Exhibits **strict POVM vs von Neumann separation** (`povmDiscordA_bit X < projDiscordA_bit X`),
   witnessed by the 3-outcome POVM Eq. (16). -/
theorem p4_counterexample_ara_and_povm_separation :
    let r00 : ℝ := 303 / 10000
    let r11 : ℝ := 291 / 10000
    let r22 : ℝ := 18801 / 20000
    let r33 : ℝ := 11 / 20000
    let r03 : ℝ := 0
    let r12 : ℝ := 1449 / 10000
    let X := xStateMState r00 r11 r22 r33 r03 r12
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let u := uParam r03 r12
    let D0 := (Sᵥₙ X.traceRight - Sᵥₙ X + (gNat x y t s 1 + gNat x y t s (-1)) / 2) / Real.log 2
    let Dpi2 := (Sᵥₙ X.traceRight - Sᵥₙ X + gNat x y t s 0) / Real.log 2
    (x = -8812 / 10000 ∧ y = 9407 / 10000 ∧ t = -9383 / 10000 ∧
      s = 2898 / 10000 ∧ u = 2898 / 10000) ∧
    (29 / 10000 : ℝ) < min D0 Dpi2 - projDiscordA_bit X ∧
    povmDiscordA_bit X < projDiscordA_bit X := by
  intro r00 r11 r22 r33 r03 r12 X x y t s u D0 Dpi2
  have hx : x = -8812 / 10000 := by dsimp [x, xParam, r00, r11, r22, r33]; norm_num
  have hy : y = 9407 / 10000 := by dsimp [y, yParam, r00, r11, r22, r33]; norm_num
  have ht : t = -9383 / 10000 := by dsimp [t, tParam, r00, r11, r22, r33]; norm_num
  have hs : s = 2898 / 10000 := by dsimp [s, sParam, r03, r12]; norm_num
  have hu : u = 2898 / 10000 := by dsimp [u, uParam, r03, r12]; norm_num
  have hsu : |u| ≤ |s| := by rw [hu, hs]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hgap_nat : (29 / 10000 : ℝ) * Real.log 2 <
      min (gNat x y t s 0) ((gNat x y t s 1 + gNat x y t s (-1)) / 2) -
        (gNat x y t s (4 / 5) + gNat x y t s (-(4 / 5))) / 2 := by
    rw [hx, hy, ht, hs]; exact p4_state_gap_nat
  -- Quantitative gap > 0.0029 bits!
  have hgap_bit : (29 / 10000 : ℝ) < min D0 Dpi2 - projDiscordA_bit X := by
    have hproj_le : projDiscordA_bit X ≤
        (Sᵥₙ X.traceRight - Sᵥₙ X + (gNat x y t s (4 / 5) + gNat x y t s (-(4 / 5))) / 2) /
          Real.log 2 := by
      rw [(realXState_projDiscordA_eq_inf r00 r11 r22 r33 r03 r12
        (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num) hsu).2]
      apply div_le_div_of_nonneg_right _ hlog2_pos.le
      have hbdd : BddBelow (Set.range fun θ : ℝ =>
          (gNat x y t s (Real.cos θ) + gNat x y t s (-Real.cos θ)) / 2) := by
        refine ⟨0, ?_⟩
        rintro _ ⟨θ, rfl⟩
        dsimp only
        have h := realXState_projMeas_xz_exact r00 r11 r22 r33 r03 r12
          (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
          (by norm_num) (by norm_num) hsu θ
        change 0 ≤ (gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33)
          (tParam r00 r11 r22 r33) (sParam r03 r12) (Real.cos θ) +
          gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33)
          (tParam r00 r11 r22 r33) (sParam r03 r12) (-Real.cos θ)) / 2
        rw [← h]
        exact Finset.sum_nonneg fun k _ => mul_nonneg (povmOutcomeProb _ _ k).zero_le (Sᵥₙ_nonneg _)
      have hinf_le := ciInf_le hbdd (Real.arccos (4 / 5))
      rw [Real.cos_arccos (by norm_num) (by norm_num)] at hinf_le
      linarith
    have hmin_eq : min D0 Dpi2 =
        (Sᵥₙ X.traceRight - Sᵥₙ X +
          min (gNat x y t s 0) ((gNat x y t s 1 + gNat x y t s (-1)) / 2)) / Real.log 2 := by
      dsimp only [D0, Dpi2]
      rcases le_total (gNat x y t s 0) ((gNat x y t s 1 + gNat x y t s (-1)) / 2) with h | h
      · rw [min_eq_left h, min_eq_right (div_le_div_of_nonneg_right (by linarith) hlog2_pos.le)]
      · rw [min_eq_right h, min_eq_left (div_le_div_of_nonneg_right (by linarith) hlog2_pos.le)]
    rw [hmin_eq]
    have hsub : (min (gNat x y t s 0) ((gNat x y t s 1 + gNat x y t s (-1)) / 2) -
        (gNat x y t s (4 / 5) + gNat x y t s (-(4 / 5))) / 2) / Real.log 2 ≤
        (Sᵥₙ X.traceRight - Sᵥₙ X +
          min (gNat x y t s 0) ((gNat x y t s 1 + gNat x y t s (-1)) / 2)) / Real.log 2 -
          projDiscordA_bit X := by
      have : (Sᵥₙ X.traceRight - Sᵥₙ X +
          min (gNat x y t s 0) ((gNat x y t s 1 + gNat x y t s (-1)) / 2)) / Real.log 2 -
          (Sᵥₙ X.traceRight - Sᵥₙ X + (gNat x y t s (4 / 5) + gNat x y t s (-(4 / 5))) / 2) /
            Real.log 2 =
          (min (gNat x y t s 0) ((gNat x y t s 1 + gNat x y t s (-1)) / 2) -
            (gNat x y t s (4 / 5) + gNat x y t s (-(4 / 5))) / 2) / Real.log 2 := by ring
      linarith
    exact lt_of_lt_of_le ((lt_div_iff₀ hlog2_pos).mpr hgap_nat) hsub
  -- Step 2: Invoke strict_povm_lt_proj_of_inflection for strict POVM separation D̃_A < D_A!
  have hdom : ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
      0 < 1 + x * n ∧ 0 < deltaSq y t s n ∧
      0 < (1 + x * n - Real.sqrt (deltaSq y t s n)) / 2 := by
    intro n ⟨hn1, hn2⟩
    have h1mn2 : 0 < 1 - n ^ 2 := by nlinarith only [hn1, hn2]
    have hp : 0 < 1 + x * n := by rw [hx]; nlinarith only [hn1, hn2]
    have hD : 0 < deltaSq y t s n := by
      unfold deltaSq; rw [hy, ht, hs]
      linarith [mul_pos h1mn2 (by norm_num : (0 : ℝ) < (2898 / 10000) ^ 2),
        sq_nonneg ((9407 / 10000 : ℝ) + n * (-9383 / 10000))]
    have hD_lt : deltaSq y t s n < (1 + x * n) ^ 2 := by
      unfold deltaSq; rw [hx, hy, ht, hs]
      -- Quadratic (1 + x n)^2 - Δ(n) = (x^2 + s^2 - t^2) n^2 + 2(x - y t) n + (1 - y^2 - s^2)
      -- Complete the square: strictly positive everywhere on ℝ!
      have hcs : (1 + (-8812 / 10000 : ℝ) * n) ^ 2 -
          ((1 - n ^ 2) * (2898 / 10000) ^ 2 + (9407 / 10000 + n * (-9383 / 10000)) ^ 2) =
          (206811 / 100000000) * (1 - n) ^ 2 + (88173 / 25000000) * (1 + n) ^ 2 +
          (637611 / 25000000) * (1 - n ^ 2) := by ring
      rw [sub_pos.symm, hcs]
      nlinarith only [h1mn2, sq_nonneg (1 - n), sq_nonneg (1 + n)]
    have hsq : Real.sqrt (deltaSq y t s n) < 1 + x * n := by
      rw [← Real.sqrt_sq hp.le]; exact Real.sqrt_lt_sqrt hD.le hD_lt
    exact ⟨hp, hD, by linarith⟩
  have hK0_bounds := p4_state_k0_bounds
  have hphi_98 : phiFunc (49 / 50) ≤ 8 / 100 :=
    (phiFunc_bounds_of_dyadic (u := 49 / 50) (lo := 0.055) (hi := 8 / 100)
      (k := 7) (t := -29 / 227) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).2
  have hphi_05 : (9 / 100 : ℝ) ≤ phiFunc (1 / 20) :=
    (phiFunc_bounds_of_dyadic (u := 1 / 20) (lo := 9 / 100) (hi := 0.34)
      (k := 0) (t := 1 / 20) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)).1
  have hu0_gt : (49 / 50 : ℝ) < Real.sqrt (deltaSq y t s 0) := by
    rw [Real.lt_sqrt (by norm_num)]; unfold deltaSq; rw [hy, ht, hs]; norm_num
  have hu0_lt1 : Real.sqrt (deltaSq y t s 0) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; unfold deltaSq; rw [hy, ht, hs]; norm_num
  have hphi0_lt : phiFunc (Real.sqrt (deltaSq y t s 0)) < k0Const r00 r11 r22 r33 r03 r12 := by
    have hanti := phiFunc_strictAntiOn (by norm_num) ⟨by linarith, hu0_lt1⟩ hu0_gt
    linarith [hanti, hphi_98, hK0_bounds.1]
  have hu1_val : Real.sqrt (deltaSq y t s 1) / (1 + x) = 2 / 99 := by
    rw [hx, hy, ht, hs]
    have hds : deltaSq (9407 / 10000) (-9383 / 10000) (2898 / 10000) 1 = (24 / 10000) ^ 2 := by
      unfold deltaSq; norm_num
    rw [hds, Real.sqrt_sq (by norm_num)]; norm_num
  have hphi1_gt : k0Const r00 r11 r22 r33 r03 r12 <
      phiFunc (Real.sqrt (deltaSq y t s 1) / (1 + x)) := by
    rw [hu1_val]
    have hanti := phiFunc_strictAntiOn (by norm_num) (by norm_num) (by norm_num : (2 / 99 : ℝ) < 1 / 20)
    linarith [hanti, hphi_05, hK0_bounds.2]
  have hsep := strict_povm_lt_proj_of_inflection r00 r11 r22 r33 r03 r12
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    hsu
    (by change 0 < s; rw [hs]; norm_num)
    (by change 0 < y ^ 2 + s ^ 2 - t ^ 2; rw [hy, ht, hs]; norm_num)
    hdom
    (by change 0 < 1 + x; rw [hx]; norm_num)
    (by change 0 < deltaSq y t s 1; unfold deltaSq; rw [hy, ht, hs]; norm_num)
    (by change Real.sqrt (deltaSq y t s 1) < 1 + x; rw [hx, hy, ht, hs]; unfold deltaSq; rw [Real.sqrt_lt' (by norm_num)]; norm_num)
    (by change linearL x y t s (-1) < 0; unfold linearL; rw [hx, hy, ht, hs]; norm_num)
    (by change linearL x y t s 1 < 0; unfold linearL; rw [hx, hy, ht, hs]; norm_num)
    hphi0_lt hphi1_gt
    (Or.inr ⟨4 / 5, by norm_num, by linarith [hgap_nat, hlog2_pos]⟩)
  exact ⟨⟨hx, hy, ht, hs, hu⟩, hgap_bit, hsep.2⟩

end

end QatlibQuantumInformation.Papers.XStateDiscord11
