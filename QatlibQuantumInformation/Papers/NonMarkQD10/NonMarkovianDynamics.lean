module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import QatlibQuantumInformation.Papers.NonMarkQD10.SymmetricXStateDiscord

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Non-Markovian damped Jaynes–Cummings dynamics of quantum discord and entanglement

Formalization of Section III (pp. 3–5, Eqs. (12)–(13)) of F. F. Fanchini, T. Werlang,
C. A. Brasil, L. G. E. Arruda, and A. O. Caldeira,
*Non-Markovian dynamics of quantum discord*, Phys. Rev. A **81**, 052107 (2010),
`arXiv:0911.1096v4`.

Main results:
1. **Damped Jaynes–Cummings non-Markovian amplitude `c₁(t)`** (Sec. III, pp. 3–4):
   - Lyapunov energy bound `|c₁(t)| ≤ 1` (`0 ≤ |c₁(t)|² ≤ 1`) for all `t ≥ 0` in the
     strong-coupling non-Markovian regime `2 γ₀ > λ > 0` (`d = √(2 γ₀ λ - λ²) > 0`).
   - Exact characterization of the discrete zero times
     `t_n = (2 / d) (n π - arctan (d / λ))` (`n ∈ ℤ`, with `t_n > 0` for `n ≥ 1`):
     `c₁(t) = 0 ↔ ∃ n : ℤ, t = t_n`.
2. **Independent non-Markovian channel evolution of Eq. (12)** `|ψ⟩ = α |00⟩ + √(1 - α²) |11⟩`:
   - Exact correspondence between the time-local non-Markovian evolution and the independent
     two-qubit amplitude-damping Kraus channel `DiscordRobust09.indepChannel (gadK 1 (1 - p(t)))`
     with `p(t) = |c₁(t)|²`, producing the symmetric X-state
     `a(t) = α² + (1 - α²)(1 - p)²`, `b(t) = (1 - α²) p (1 - p)`, `d(t) = (1 - α²) p²`,
     `w(t) = α √(1 - α²) p`, `z(t) = 0`.
3. **Wootters concurrence, Entanglement of Formation Eq. (13), ESD classification, and
   Confirmed Erratum `e002` (Sec. III, p. 4 left col bottom)**:
   - Exact concurrence `C(t) = 2 max(0, p √(1 - α²) (α - √(1 - α²)(1 - p)))` and EoF Eq. (13)
     `E(C) = h₂((1 + √(1 - C²)) / 2)` (`0 < E(C) ↔ 0 < C` for `0 ≤ C ≤ 1`).
   - **No-ESD regime (`α² ≥ 1/2`, `α < 1`)**: `0 < C(t) ↔ c₁(t) ≠ 0` and
     `0 < E(t) ↔ c₁(t) ≠ 0` — entanglement vanishes ONLY at the discrete points `t_n`, with
     zero dark intervals.
   - **Confirmed Erratum `e002`**: On p. 4 left col bottom, the paper states that ESD occurs
     when `α² > 1/2` (inverting the inequality). We refute this for every `1/2 < α² < 1`
     (and concretely at `α² = 3/4`): entanglement remains strictly positive at every `t ≥ 0`
     with `c₁(t) ≠ 0`, so no ESD dark period occurs for `α² > 1/2`.
   - **Repaired ESD + revivals regime (`s002`, `0 < α² < 1/2`)**: around every discrete zero
     `t_n` (`n ≥ 1`), there is a non-empty open dark interval `(t_n - δ, t_n + δ)` on which
     `C(t) = 0` and `E(t) = 0`, followed by exact revival `0 < C(2π/d)` and `0 < E(2π/d)`
     whenever `1 - α / √(1 - α²) < exp(-2 π λ / d)`.
4. **Discord immunity to ESD and common-reservoir sudden birth (`c003`)**:
   - At every `t_n`, `ρ(t_n) = |00⟩⟨00|` has `qMutualInfo = 0`, `quantumDiscord = 0`, `C = 0`.
   - For every `0 < α < 1` and EVERY `t ≥ 0` with `c₁(t) ≠ 0` — **including every non-zero
     point inside every ESD dark interval `(t_n - δ, t_n + δ)` when `0 < α² < 1/2`!** —
     no local projective basis measurement leaves `ρ(t)` invariant, every local projective
     measurement incurs strictly positive relative-entropy disturbance, and `0 < I(A:B)`.
   - For the ground state `|00⟩` (`α = 1`), `quantumDiscord = 0` and `C = 0` for all `t ≥ 0`.
   - **Common-reservoir sudden birth of discord without entanglement** (Fig. 3(a), p. 5):
     for symmetric-subspace mixtures `a|00⟩⟨00| + 2b|+⟩⟨+| + d|11⟩⟨11|` (`w = 0, z = b`),
     at `a = b = d = z = 1/4, w = 0`, concurrence `C = 0` and `E = 0`, yet
     `D_bit ρ = (3 / 4) * log₂(4 / 3) > 0`.
-/

namespace QatlibQuantumInformation.Papers.NonMarkQD10

noncomputable section

open BigOperators Matrix
open scoped Kronecker

open QatlibQuantumInformation.Papers.DiscordUpper12
open QatlibQuantumInformation.Papers.DiscordRobust09
open QatlibQuantumInformation.Papers.QWalkMIDQD11

/-! ## Section 1: Damped Jaynes–Cummings non-Markovian amplitude `c₁(t)` -/

/-- Oscillation frequency `d = √(2 γ₀ λ - λ²)` of the damped Jaynes–Cummings model in the
strong-coupling non-Markovian regime `2 γ₀ > λ > 0` (Sec. III, p. 4). -/
def jcFreq (γ₀ lam : ℝ) : ℝ :=
  Real.sqrt (2 * γ₀ * lam - lam ^ 2)

/-- Single-qubit excited-state probability amplitude `c₁(t)` in a zero-temperature Lorentzian
cavity (Sec. III, pp. 3–4):
`c₁(t) = e^{-λ t / 2} [cos(d t / 2) + (λ / d) sin(d t / 2)]`. -/
def jcAmp (γ₀ lam t : ℝ) : ℝ :=
  Real.exp (-lam * t / 2) *
    (Real.cos (jcFreq γ₀ lam * t / 2) + (lam / jcFreq γ₀ lam) * Real.sin (jcFreq γ₀ lam * t / 2))

/-- Single-qubit excited-state survival probability `p(t) = |c₁(t)|²`. -/
def jcProb (γ₀ lam t : ℝ) : ℝ :=
  (jcAmp γ₀ lam t) ^ 2

/-- Discrete zero time `t_n = (2 / d) [n π - arctan(d / λ)]` (Sec. III, p. 4). -/
def jcZeroTime (γ₀ lam : ℝ) (n : ℤ) : ℝ :=
  (2 / jcFreq γ₀ lam) * ((n : ℝ) * Real.pi - Real.arctan (jcFreq γ₀ lam / lam))

theorem jcFreq_pos {γ₀ lam : ℝ} (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) :
    0 < jcFreq γ₀ lam := by
  unfold jcFreq
  apply Real.sqrt_pos.mpr
  nlinarith

theorem jcFreq_sq {γ₀ lam : ℝ} (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) :
    (jcFreq γ₀ lam) ^ 2 = 2 * γ₀ * lam - lam ^ 2 := by
  unfold jcFreq
  exact Real.sq_sqrt (by nlinarith)

theorem jcAmp_zero (γ₀ lam : ℝ) : jcAmp γ₀ lam 0 = 1 := by
  simp [jcAmp]

/-- Exact first derivative of `c₁(t)`:
`c₁'(t) = - (γ₀ λ / d) e^{-λ t / 2} sin(d t / 2)`. -/
theorem hasDerivAt_jcAmp {γ₀ lam : ℝ} (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (t : ℝ) :
    HasDerivAt (jcAmp γ₀ lam)
      (-(γ₀ * lam / jcFreq γ₀ lam) * Real.exp (-lam * t / 2) *
        Real.sin (jcFreq γ₀ lam * t / 2)) t := by
  set d := jcFreq γ₀ lam
  have hd_pos : 0 < d := jcFreq_pos hlam h2γ
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hd_sq : d ^ 2 = 2 * γ₀ * lam - lam ^ 2 := jcFreq_sq hlam h2γ
  have hlin1 : HasDerivAt (fun s : ℝ => -lam * s / 2) (-lam / 2) t := by
    have h := ((hasDerivAt_id' t).const_mul (-lam)).div_const 2
    convert h using 1; ring
  have hexp : HasDerivAt (fun s : ℝ => Real.exp (-lam * s / 2))
      (Real.exp (-lam * t / 2) * (-lam / 2)) t := hlin1.exp
  have hlin2 : HasDerivAt (fun s : ℝ => d * s / 2) (d / 2) t := by
    have h := ((hasDerivAt_id' t).const_mul d).div_const 2
    convert h using 1; ring
  have hcos : HasDerivAt (fun s : ℝ => Real.cos (d * s / 2))
      (-Real.sin (d * t / 2) * (d / 2)) t := hlin2.cos
  have hsin : HasDerivAt (fun s : ℝ => (lam / d) * Real.sin (d * s / 2))
      ((lam / d) * (Real.cos (d * t / 2) * (d / 2))) t :=
    (hlin2.sin).const_mul (lam / d)
  have hmul := hexp.fun_mul (hcos.fun_add hsin)
  have hfun : jcAmp γ₀ lam = fun s =>
      Real.exp (-lam * s / 2) * (Real.cos (d * s / 2) + (lam / d) * Real.sin (d * s / 2)) := rfl
  rw [hfun]
  convert hmul using 1
  field_simp [hd_ne]
  linear_combination Real.sin (d * t / 2) * hd_sq

/-- Lyapunov energy bound: in the non-Markovian strong-coupling regime `2 γ₀ > λ > 0`,
`0 ≤ |c₁(t)|² ≤ 1` for every `t ≥ 0`. -/
theorem jcProb_mem_Icc {γ₀ lam t : ℝ} (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (ht : 0 ≤ t) :
    0 ≤ jcProb γ₀ lam t ∧ jcProb γ₀ lam t ≤ 1 := by
  refine ⟨sq_nonneg _, ?_⟩
  set d := jcFreq γ₀ lam
  have hd_eq : jcFreq γ₀ lam = d := rfl
  have hd_pos : 0 < d := jcFreq_pos hlam h2γ
  have hd_ne : d ≠ 0 := ne_of_gt hd_pos
  have hd_sq : d ^ 2 = 2 * γ₀ * lam - lam ^ 2 := jcFreq_sq hlam h2γ
  have hγ_pos : 0 < γ₀ := by linarith
  -- Define `v(s) = c₁'(s)` and the Lyapunov functional `E(s) = c₁(s)² + (2 / (γ₀ λ)) v(s)²`.
  let v : ℝ → ℝ := fun s =>
    -(γ₀ * lam / d) * Real.exp (-lam * s / 2) * Real.sin (d * s / 2)
  let E : ℝ → ℝ := fun s => (jcAmp γ₀ lam s) ^ 2 + (2 / (γ₀ * lam)) * (v s) ^ 2
  have hv_deriv : ∀ s : ℝ,
      HasDerivAt v (-lam * v s - (γ₀ * lam / 2) * jcAmp γ₀ lam s) s := by
    intro s
    have hlin1 : HasDerivAt (fun u : ℝ => -lam * u / 2) (-lam / 2) s := by
      have h := ((hasDerivAt_id' s).const_mul (-lam)).div_const 2
      convert h using 1; ring
    have hexp : HasDerivAt (fun u : ℝ => Real.exp (-lam * u / 2))
        (Real.exp (-lam * s / 2) * (-lam / 2)) s := hlin1.exp
    have hlin2 : HasDerivAt (fun u : ℝ => d * u / 2) (d / 2) s := by
      have h := ((hasDerivAt_id' s).const_mul d).div_const 2
      convert h using 1; ring
    have hsin : HasDerivAt (fun u : ℝ => Real.sin (d * u / 2))
        (Real.cos (d * s / 2) * (d / 2)) s := hlin2.sin
    have hprod := (hexp.fun_mul hsin).const_mul (-(γ₀ * lam / d))
    have hfun : v = fun u => -(γ₀ * lam / d) * (Real.exp (-lam * u / 2) * Real.sin (d * u / 2)) := by
      ext u; dsimp [v]; ring
    rw [hfun]
    convert hprod using 1
    dsimp [v, jcAmp]
    rw [hd_eq]
    field_simp [hd_ne]
    ring
  have hE_deriv : ∀ s : ℝ, HasDerivAt E (-(4 / γ₀) * (v s) ^ 2) s := by
    intro s
    have hc1 := (hasDerivAt_jcAmp hlam h2γ s).fun_pow 2
    have hv1 := ((hv_deriv s).fun_pow 2).const_mul (2 / (γ₀ * lam))
    convert hc1.fun_add hv1 using 1
    dsimp [v]
    rw [hd_eq]
    field_simp [ne_of_gt hγ_pos, ne_of_gt hlam, hd_ne]
    ring
  have hE_anti : AntitoneOn E (Set.Ici 0) := by
    apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
    · exact fun s _ => (hE_deriv s).continuousAt.continuousWithinAt
    · exact fun s _ => (hE_deriv s).differentiableAt.differentiableWithinAt
    · intro s _
      rw [(hE_deriv s).deriv]
      have hnonneg : 0 ≤ (4 / γ₀) * (v s) ^ 2 := by positivity
      linarith
  have hE_le : E t ≤ E 0 := hE_anti (show (0 : ℝ) ∈ Set.Ici 0 from le_refl 0) ht ht
  have hE0 : E 0 = 1 := by
    dsimp [E, v]
    rw [jcAmp_zero]
    simp
  have hv_nn : 0 ≤ (2 / (γ₀ * lam)) * (v t) ^ 2 := by positivity
  unfold jcProb
  dsimp [E] at hE_le
  linarith

/-- Sine phase identity for `c₁(t)`:
`c₁(t) = e^{-λ t / 2} (λ / (d cos φ₀)) sin(d t / 2 + φ₀)` where `φ₀ = arctan(d / λ)`. -/
theorem jcAmp_eq_sin_phase {γ₀ lam : ℝ} (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (t : ℝ) :
    let d := jcFreq γ₀ lam
    let φ₀ := Real.arctan (d / lam)
    jcAmp γ₀ lam t =
      Real.exp (-lam * t / 2) * (lam / (d * Real.cos φ₀)) * Real.sin (d * t / 2 + φ₀) := by
  dsimp only
  set d := jcFreq γ₀ lam
  have hd_eq : jcFreq γ₀ lam = d := rfl
  set φ₀ := Real.arctan (d / lam)
  have hd_pos : 0 < d := jcFreq_pos hlam h2γ
  have hcos_pos : 0 < Real.cos φ₀ := Real.cos_arctan_pos (d / lam)
  have htan : Real.tan φ₀ = d / lam := Real.tan_arctan (d / lam)
  have hsin_eq : Real.sin φ₀ = (d / lam) * Real.cos φ₀ := by
    rw [Real.tan_eq_sin_div_cos] at htan
    exact (div_eq_iff (ne_of_gt hcos_pos)).mp htan
  rw [Real.sin_add, hsin_eq]
  unfold jcAmp
  rw [hd_eq]
  field_simp [ne_of_gt hd_pos, ne_of_gt hlam, ne_of_gt hcos_pos]
  ring

/-- Exact discrete-zero characterization (Sec. III, p. 4):
`c₁(t) = 0 ↔ ∃ n : ℤ, t = (2 / d) [n π - arctan(d / λ)]`. -/
theorem jcAmp_eq_zero_iff {γ₀ lam : ℝ} (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (t : ℝ) :
    jcAmp γ₀ lam t = 0 ↔ ∃ n : ℤ, t = jcZeroTime γ₀ lam n := by
  set d := jcFreq γ₀ lam
  have hd_eq : jcFreq γ₀ lam = d := rfl
  set φ₀ := Real.arctan (d / lam)
  have hd_pos : 0 < d := jcFreq_pos hlam h2γ
  have hcos_pos : 0 < Real.cos φ₀ := Real.cos_arctan_pos (d / lam)
  have hpref_pos : 0 < Real.exp (-lam * t / 2) * (lam / (d * Real.cos φ₀)) := by positivity
  rw [jcAmp_eq_sin_phase hlam h2γ t, mul_eq_zero, or_iff_right (ne_of_gt hpref_pos),
    Real.sin_eq_zero_iff]
  constructor
  · rintro ⟨n, hn⟩
    refine ⟨n, ?_⟩
    unfold jcZeroTime
    rw [hd_eq] at hn ⊢
    field_simp [ne_of_gt hd_pos]
    linarith
  · rintro ⟨n, rfl⟩
    refine ⟨n, ?_⟩
    unfold jcZeroTime
    rw [hd_eq]
    field_simp [ne_of_gt hd_pos]
    ring

/-- Every zero time `t_n` with `n ≥ 1` is strictly positive, and consecutive zero times
increase by the half-period `2 π / d`. -/
theorem jcZeroTime_pos_and_step {γ₀ lam : ℝ} (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) :
    (∀ n : ℤ, 1 ≤ n → 0 < jcZeroTime γ₀ lam n) ∧
    (∀ n : ℤ, jcZeroTime γ₀ lam (n + 1) = jcZeroTime γ₀ lam n + 2 * Real.pi / jcFreq γ₀ lam) := by
  set d := jcFreq γ₀ lam
  have hd_pos : 0 < d := jcFreq_pos hlam h2γ
  constructor
  · intro n hn
    unfold jcZeroTime
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    have harctan : Real.arctan (d / lam) < Real.pi / 2 := Real.arctan_lt_pi_div_two _
    have hpi : 0 < Real.pi := Real.pi_pos
    have hdiff : 0 < (n : ℝ) * Real.pi - Real.arctan (d / lam) := by nlinarith
    exact mul_pos (div_pos (by norm_num) hd_pos) hdiff
  · intro n
    unfold jcZeroTime
    push_cast
    ring

/-! ## Section 2: Independent non-Markovian evolution of Eq. (12) `|ψ⟩ = α|00⟩ + √(1-α²)|11⟩` -/

/-- Pure initial state `|ψ⟩⟨ψ|` for Eq. (12) `|ψ⟩ = α |00⟩ + √(1 - α²) |11⟩` (`0 ≤ α ≤ 1`). -/
def eq12InitMat (α : ℝ) : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ :=
  phiInitMat (1 - α ^ 2)

/-- Exact time-evolved two-qubit state `ρ(t)` of Eq. (12) under independent zero-temperature
damped Jaynes–Cummings reservoirs, built directly on `DiscordRobust09.gadPhiState` with
`q = 1`, `α_GAD = 1 - α²`, and damping parameter `γ(t) = 1 - |c₁(t)|²`. -/
def indepJCState (α γ₀ lam t : ℝ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (ht : 0 ≤ t) : MState (Fin 2 × Fin 2) :=
  gadPhiState 1 (1 - α ^ 2) (1 - jcProb γ₀ lam t)
    (by norm_num) (by norm_num)
    (by nlinarith) (by nlinarith)
    (by linarith [(jcProb_mem_Icc hlam h2γ ht).2])
    (by linarith [(jcProb_mem_Icc hlam h2γ ht).1])

/-- Exact Kraus-channel correspondence: `indepJCState` equals the independent two-qubit
amplitude-damping channel `indepChannel (gadK 1 (1 - |c₁(t)|²))` applied to `|ψ⟩⟨ψ|`. -/
theorem indepJCState_m_eq_channel {α γ₀ lam t : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (ht : 0 ≤ t) :
    (indepJCState α γ₀ lam t hα₀ hα₁ hlam h2γ ht).m =
      indepChannel (gadK 1 (1 - jcProb γ₀ lam t)) (eq12InitMat α) := by
  unfold indepJCState eq12InitMat
  exact gadPhiState_m_eq_channel _ _ _ _ _ _

/-- Explicit symmetric X-state matrix elements of `indepJCState` at time `t`:
`a(t) = α² + (1 - α²)(1 - p)²`, `b(t) = (1 - α²) p (1 - p)`, `d(t) = (1 - α²) p²`,
`w(t) = α √(1 - α²) p`, `z(t) = 0`, where `p = |c₁(t)|²`. -/
theorem indepJCState_m_eq_xState {α γ₀ lam t : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (ht : 0 ≤ t) :
    let p := jcProb γ₀ lam t
    (indepJCState α γ₀ lam t hα₀ hα₁ hlam h2γ ht).m =
      xStateMat
        (α ^ 2 + (1 - α ^ 2) * (1 - p) ^ 2)
        ((1 - α ^ 2) * p * (1 - p))
        ((1 - α ^ 2) * p * (1 - p))
        ((1 - α ^ 2) * p ^ 2)
        (α * Real.sqrt (1 - α ^ 2) * p)
        0 := by
  dsimp only
  set p := jcProb γ₀ lam t
  rw [indepJCState_m_eq_channel hα₀ hα₁ hlam h2γ ht]
  unfold eq12InitMat
  rw [gad_phi_evolution (by norm_num) (by norm_num)
    (by linarith [(jcProb_mem_Icc hlam h2γ ht).2])
    (by linarith [(jcProb_mem_Icc hlam h2γ ht).1])]
  have h1 : gadRho11 1 (1 - α ^ 2) (1 - p) = α ^ 2 + (1 - α ^ 2) * (1 - p) ^ 2 := by
    unfold gadRho11; ring
  have h2 : gadRho22 1 (1 - α ^ 2) (1 - p) = (1 - α ^ 2) * p * (1 - p) := by
    unfold gadRho22; ring
  have h4 : gadRho44 1 (1 - α ^ 2) (1 - p) = (1 - α ^ 2) * p ^ 2 := by
    unfold gadRho44 gadRho11 gadRho22; ring
  have hw : Real.sqrt ((1 - α ^ 2) * (1 - (1 - α ^ 2))) * (1 - (1 - p)) =
      α * Real.sqrt (1 - α ^ 2) * p := by
    rw [show 1 - (1 - α ^ 2) = α ^ 2 by ring, Real.sqrt_mul (by nlinarith),
      Real.sqrt_sq hα₀]
    ring
  rw [h1, h2, h4, hw]

/-! ## Section 3: Concurrence, EoF Eq. (13), ESD Classification, and Confirmed Erratum `e002` -/

/-- Wootters Entanglement of Formation (Eq. (13), in bits):
`E(C) = h₂((1 + √(1 - C²)) / 2)` where `h₂(x) = binEntNat x / ln 2`. -/
def eofBits (C : ℝ) : ℝ :=
  binEntNat ((1 + Real.sqrt (1 - C ^ 2)) / 2) / Real.log 2

/-- For any concurrence `0 ≤ C ≤ 1`, `eofBits C = 0` when `C = 0`, and `0 < eofBits C ↔ 0 < C`. -/
theorem eofBits_pos_iff {C : ℝ} (hC0 : 0 ≤ C) (hC1 : C ≤ 1) :
    (0 < eofBits C ↔ 0 < C) ∧ eofBits 0 = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h0 : eofBits 0 = 0 := by
    unfold eofBits binEntNat Real.negMulLog
    norm_num
  refine ⟨?_, h0⟩
  constructor
  · intro hpos
    by_contra hle
    have hCeq : C = 0 := le_antisymm (not_lt.mp hle) hC0
    rw [hCeq, h0] at hpos
    exact lt_irrefl 0 hpos
  · intro hCpos
    unfold eofBits
    apply div_pos _ hlog2
    have hrad_lt : Real.sqrt (1 - C ^ 2) < 1 :=
      calc
        Real.sqrt (1 - C ^ 2) < Real.sqrt 1 := Real.sqrt_lt_sqrt (by nlinarith) (by nlinarith)
        _ = 1 := Real.sqrt_one
    have hrad_nn : 0 ≤ Real.sqrt (1 - C ^ 2) := Real.sqrt_nonneg _
    set u := (1 + Real.sqrt (1 - C ^ 2)) / 2
    have hu0 : 0 < u := by dsimp [u]; linarith
    have hu1 : u < 1 := by dsimp [u]; linarith
    have h1mu0 : 0 < 1 - u := by linarith
    have h1mu1 : 1 - u < 1 := by linarith
    unfold binEntNat Real.negMulLog
    have hl1 : Real.log u < 0 := Real.log_neg hu0 hu1
    have hl2 : Real.log (1 - u) < 0 := Real.log_neg h1mu0 h1mu1
    nlinarith

/-- Closed-form Wootters concurrence of `indepJCState` at time `t`:
`C(t) = 2 max(0, p √(1 - α²) (α - √(1 - α²)(1 - p)))` where `p = |c₁(t)|²`. -/
def indepJCConcurrence (α γ₀ lam t : ℝ) : ℝ :=
  let p := jcProb γ₀ lam t
  xConcurrence
    (α ^ 2 + (1 - α ^ 2) * (1 - p) ^ 2)
    ((1 - α ^ 2) * p * (1 - p))
    ((1 - α ^ 2) * p * (1 - p))
    ((1 - α ^ 2) * p ^ 2)
    (α * Real.sqrt (1 - α ^ 2) * p)
    0

theorem indepJCConcurrence_eq {α γ₀ lam t : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (ht : 0 ≤ t) :
    let p := jcProb γ₀ lam t
    indepJCConcurrence α γ₀ lam t =
      2 * max 0 (p * Real.sqrt (1 - α ^ 2) * (α - Real.sqrt (1 - α ^ 2) * (1 - p))) := by
  dsimp only
  set p := jcProb γ₀ lam t
  have hp0 : 0 ≤ p := (jcProb_mem_Icc hlam h2γ ht).1
  have hp1 : p ≤ 1 := (jcProb_mem_Icc hlam h2γ ht).2
  have h1a : 0 ≤ 1 - α ^ 2 := by nlinarith
  have habs : |α * Real.sqrt (1 - α ^ 2) * p| = α * Real.sqrt (1 - α ^ 2) * p :=
    abs_of_nonneg (by positivity)
  have hsqb : Real.sqrt (((1 - α ^ 2) * p * (1 - p)) * ((1 - α ^ 2) * p * (1 - p))) =
      (1 - α ^ 2) * p * (1 - p) :=
    Real.sqrt_mul_self (mul_nonneg (mul_nonneg h1a hp0) (by linarith))
  have hsq_ad : 0 ≤ Real.sqrt ((α ^ 2 + (1 - α ^ 2) * (1 - p) ^ 2) * ((1 - α ^ 2) * p ^ 2)) :=
    Real.sqrt_nonneg _
  unfold indepJCConcurrence xConcurrence
  dsimp only
  rw [habs, abs_zero, hsqb]
  have h0 : max (0 : ℝ)
      (0 - Real.sqrt ((α ^ 2 + (1 - α ^ 2) * (1 - p) ^ 2) * ((1 - α ^ 2) * p ^ 2))) = 0 :=
    max_eq_left (by linarith)
  have hmax : max (0 : ℝ)
      (max (α * Real.sqrt (1 - α ^ 2) * p - (1 - α ^ 2) * p * (1 - p))
        (0 - Real.sqrt ((α ^ 2 + (1 - α ^ 2) * (1 - p) ^ 2) * ((1 - α ^ 2) * p ^ 2)))) =
      max 0 (α * Real.sqrt (1 - α ^ 2) * p - (1 - α ^ 2) * p * (1 - p)) := by
    rw [max_comm (α * Real.sqrt (1 - α ^ 2) * p - (1 - α ^ 2) * p * (1 - p)),
      ← max_assoc, h0]
  rw [hmax]
  congr 2
  have hsq : Real.sqrt (1 - α ^ 2) * Real.sqrt (1 - α ^ 2) = 1 - α ^ 2 :=
    Real.mul_self_sqrt h1a
  nlinarith [hsq]

theorem indepJCConcurrence_mem_Icc {α γ₀ lam t : ℝ} (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
    (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (ht : 0 ≤ t) :
    0 ≤ indepJCConcurrence α γ₀ lam t ∧ indepJCConcurrence α γ₀ lam t ≤ 1 := by
  rw [indepJCConcurrence_eq hα₀ hα₁ hlam h2γ ht]
  set p := jcProb γ₀ lam t
  have hp0 : 0 ≤ p := (jcProb_mem_Icc hlam h2γ ht).1
  have hp1 : p ≤ 1 := (jcProb_mem_Icc hlam h2γ ht).2
  have h1a : 0 ≤ 1 - α ^ 2 := by nlinarith
  have h2α : 2 * α * Real.sqrt (1 - α ^ 2) ≤ 1 := by
    have hsq : (α - Real.sqrt (1 - α ^ 2)) ^ 2 ≥ 0 := sq_nonneg _
    have hs : Real.sqrt (1 - α ^ 2) ^ 2 = 1 - α ^ 2 := Real.sq_sqrt h1a
    nlinarith
  refine ⟨by positivity, ?_⟩
  rw [mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  apply max_le (by norm_num)
  have hsub : α - Real.sqrt (1 - α ^ 2) * (1 - p) ≤ α := by
    have : 0 ≤ Real.sqrt (1 - α ^ 2) * (1 - p) := mul_nonneg (Real.sqrt_nonneg _) (by linarith)
    linarith
  have h1 : 2 * (p * Real.sqrt (1 - α ^ 2) * (α - Real.sqrt (1 - α ^ 2) * (1 - p))) ≤
      2 * (p * Real.sqrt (1 - α ^ 2) * α) := by
    have hnn : 0 ≤ p * Real.sqrt (1 - α ^ 2) := mul_nonneg hp0 (Real.sqrt_nonneg _)
    nlinarith
  nlinarith [mul_nonneg hα₀ (Real.sqrt_nonneg (1 - α ^ 2))]

/-- **No-ESD theorem for `α² ≥ 1/2`** (`α < 1`): whenever `α² ≥ 1/2` (which includes the entire
range `α² > 1/2`!), both concurrence `C(t)` and EoF `E(t)` are strictly positive at EVERY time
`t ≥ 0` where `c₁(t) ≠ 0`, and vanish ONLY at the isolated discrete zeros `t_n`. -/
theorem indepJC_no_esd_of_alpha_sq_ge_half {α γ₀ lam t : ℝ}
    (hα_ge : 1 / 2 ≤ α ^ 2) (hα₁ : α < 1) (hα₀ : 0 ≤ α)
    (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (ht : 0 ≤ t) :
    (0 < indepJCConcurrence α γ₀ lam t ↔ jcAmp γ₀ lam t ≠ 0) ∧
    (0 < eofBits (indepJCConcurrence α γ₀ lam t) ↔ jcAmp γ₀ lam t ≠ 0) := by
  have hC_icc := indepJCConcurrence_mem_Icc hα₀ (le_of_lt hα₁) hlam h2γ ht
  have hEoF_iff := (eofBits_pos_iff hC_icc.1 hC_icc.2).1
  suffices hC : 0 < indepJCConcurrence α γ₀ lam t ↔ jcAmp γ₀ lam t ≠ 0 by
    exact ⟨hC, hEoF_iff.trans hC⟩
  rw [indepJCConcurrence_eq hα₀ (le_of_lt hα₁) hlam h2γ ht]
  set p := jcProb γ₀ lam t
  have hp0 : 0 ≤ p := (jcProb_mem_Icc hlam h2γ ht).1
  have hp1 : p ≤ 1 := (jcProb_mem_Icc hlam h2γ ht).2
  have h1a_pos : 0 < 1 - α ^ 2 := by nlinarith
  have hsq_pos : 0 < Real.sqrt (1 - α ^ 2) := Real.sqrt_pos.mpr h1a_pos
  have hsq_le : Real.sqrt (1 - α ^ 2) ≤ α := by
    rw [Real.sqrt_le_left hα₀]
    linarith
  constructor
  · intro hpos hzero
    have hp_zero : p = 0 := by dsimp [p]; unfold jcProb; rw [hzero]; norm_num
    rw [hp_zero] at hpos
    norm_num at hpos
  · intro hne
    have hp_pos : 0 < p := by
      dsimp [p]; unfold jcProb; exact sq_pos_of_ne_zero hne
    have hinner : 0 < α - Real.sqrt (1 - α ^ 2) * (1 - p) := by nlinarith
    have hprod : 0 < p * Real.sqrt (1 - α ^ 2) * (α - Real.sqrt (1 - α ^ 2) * (1 - p)) :=
      mul_pos (mul_pos hp_pos hsq_pos) hinner
    have : max 0 (p * Real.sqrt (1 - α ^ 2) * (α - Real.sqrt (1 - α ^ 2) * (1 - p))) =
        p * Real.sqrt (1 - α ^ 2) * (α - Real.sqrt (1 - α ^ 2) * (1 - p)) :=
      max_eq_right (le_of_lt hprod)
    rw [this]; linarith

/-- **Confirmed Erratum `e002` (Sec. III, p. 4 left col bottom)**:
On p. 4 left col bottom, the paper writes: *"However, when `α² > 1/2` the behavior of the EoF
presents two different features: (i) there is ESD..."*, inverting the true ESD threshold
`0 < α² < 1/2`. In fact, for EVERY `α` with `1/2 < α² < 1` (and concretely at `α = √3 / 2`,
`α² = 3/4 > 1/2`), BOTH concurrence `C(t)` and EoF `E(t)` are strictly positive at every
`t ≥ 0` with `c₁(t) ≠ 0`, so NO finite-time ESD dark interval exists anywhere in `α² > 1/2`. -/
theorem erratum_p4_esd_condition_inverted :
    (∀ α γ₀ lam t : ℝ, 0 ≤ α → 1 / 2 < α ^ 2 → α < 1 →
      0 < lam → lam < 2 * γ₀ → 0 ≤ t → jcAmp γ₀ lam t ≠ 0 →
      0 < indepJCConcurrence α γ₀ lam t ∧
      0 < eofBits (indepJCConcurrence α γ₀ lam t)) ∧
    (∀ γ₀ lam t : ℝ, 0 < lam → lam < 2 * γ₀ → 0 ≤ t → jcAmp γ₀ lam t ≠ 0 →
      0 < indepJCConcurrence (Real.sqrt 3 / 2) γ₀ lam t ∧
      0 < eofBits (indepJCConcurrence (Real.sqrt 3 / 2) γ₀ lam t)) := by
  have hgen : ∀ α γ₀ lam t : ℝ, 0 ≤ α → 1 / 2 < α ^ 2 → α < 1 →
      0 < lam → lam < 2 * γ₀ → 0 ≤ t → jcAmp γ₀ lam t ≠ 0 →
      0 < indepJCConcurrence α γ₀ lam t ∧
      0 < eofBits (indepJCConcurrence α γ₀ lam t) := by
    intro α γ₀ lam t hα₀ hα_gt hα₁ hlam h2γ ht hne
    have h := indepJC_no_esd_of_alpha_sq_ge_half (le_of_lt hα_gt) hα₁ hα₀ hlam h2γ ht
    exact ⟨h.1.mpr hne, h.2.mpr hne⟩
  refine ⟨hgen, ?_⟩
  intro γ₀ lam t hlam h2γ ht hne
  have hsq3 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by
    rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hlt1 : Real.sqrt 3 / 2 < 1 := by
    have : Real.sqrt 3 < 2 := by
      rw [show (2 : ℝ) = Real.sqrt 4 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  exact hgen (Real.sqrt 3 / 2) γ₀ lam t (by positivity) (by linarith) hlt1 hlam h2γ ht hne

/-- **Repaired ESD + Revivals Theorem (`s002`, `0 < α² < 1/2`)**:
In the true ESD regime `0 < α` with `α² < 1/2` (matching Fig. 2(a) `α² = 1/10` and Fig. 2(b)
`α² = 1/3`), defining the threshold `p_crit = 1 - α / √(1 - α²) ∈ (0, 1)`:
1. For all `t ≥ 0`: `C(t) = 0 ∧ E(t) = 0 ↔ |c₁(t)|² ≤ p_crit`, and
   `0 < C(t) ∧ 0 < E(t) ↔ p_crit < |c₁(t)|²`.
2. Around EVERY discrete zero `t_n` (`n ≥ 1`), there exists `δ > 0` with `0 < t_n - δ` such
   that `C(t) = 0` and `E(t) = 0` on the entire non-empty open dark interval `(t_n - δ, t_n + δ)`
   (finite-time entanglement sudden death).
3. Whenever `p_crit < exp(-2 π λ / d)` (sufficiently strong non-Markovian coupling), at the
   first post-zero revival peak `t_rev = 2 π / d > t_1`, entanglement strictly revives:
   `0 < C(t_rev)` and `0 < E(t_rev)`. -/
theorem indepJC_esd_and_revival_of_alpha_sq_lt_half {α γ₀ lam : ℝ}
    (hα₀ : 0 < α) (hα_lt : α ^ 2 < 1 / 2)
    (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) :
    let p_crit := 1 - α / Real.sqrt (1 - α ^ 2)
    0 < p_crit ∧ p_crit < 1 ∧
    (∀ t : ℝ, 0 ≤ t →
      (indepJCConcurrence α γ₀ lam t = 0 ∧ eofBits (indepJCConcurrence α γ₀ lam t) = 0 ↔
        jcProb γ₀ lam t ≤ p_crit) ∧
      (0 < indepJCConcurrence α γ₀ lam t ∧ 0 < eofBits (indepJCConcurrence α γ₀ lam t) ↔
        p_crit < jcProb γ₀ lam t)) ∧
    (∀ n : ℤ, 1 ≤ n →
      ∃ δ : ℝ, 0 < δ ∧ 0 < jcZeroTime γ₀ lam n - δ ∧
        ∀ t : ℝ, jcZeroTime γ₀ lam n - δ < t → t < jcZeroTime γ₀ lam n + δ →
          indepJCConcurrence α γ₀ lam t = 0 ∧
          eofBits (indepJCConcurrence α γ₀ lam t) = 0) ∧
    (p_crit < Real.exp (-2 * Real.pi * lam / jcFreq γ₀ lam) →
      jcZeroTime γ₀ lam 1 < 2 * Real.pi / jcFreq γ₀ lam ∧
      0 < indepJCConcurrence α γ₀ lam (2 * Real.pi / jcFreq γ₀ lam) ∧
      0 < eofBits (indepJCConcurrence α γ₀ lam (2 * Real.pi / jcFreq γ₀ lam))) := by
  dsimp only
  set d := jcFreq γ₀ lam
  set s := Real.sqrt (1 - α ^ 2)
  set p_crit := 1 - α / s
  have hα₁ : α < 1 := by nlinarith
  have h1a_pos : 0 < 1 - α ^ 2 := by nlinarith
  have hs_pos : 0 < s := Real.sqrt_pos.mpr h1a_pos
  have hα_lt_s : α < s := by
    have hsq : α ^ 2 < s ^ 2 := by rw [Real.sq_sqrt (le_of_lt h1a_pos)]; linarith
    nlinarith
  have hp_crit_pos : 0 < p_crit := by
    dsimp [p_crit]
    have : α / s < 1 := (div_lt_one hs_pos).mpr hα_lt_s
    linarith
  have hp_crit_lt : p_crit < 1 := by
    dsimp [p_crit]
    have : 0 < α / s := div_pos hα₀ hs_pos
    linarith
  have hchar : ∀ t : ℝ, 0 ≤ t →
      (indepJCConcurrence α γ₀ lam t = 0 ∧ eofBits (indepJCConcurrence α γ₀ lam t) = 0 ↔
        jcProb γ₀ lam t ≤ p_crit) ∧
      (0 < indepJCConcurrence α γ₀ lam t ∧ 0 < eofBits (indepJCConcurrence α γ₀ lam t) ↔
        p_crit < jcProb γ₀ lam t) := by
    intro t ht
    have hC_icc := indepJCConcurrence_mem_Icc (le_of_lt hα₀) (le_of_lt hα₁) hlam h2γ ht
    have hEoF := eofBits_pos_iff hC_icc.1 hC_icc.2
    have hpos_iff : 0 < indepJCConcurrence α γ₀ lam t ↔ p_crit < jcProb γ₀ lam t := by
      rw [indepJCConcurrence_eq (le_of_lt hα₀) (le_of_lt hα₁) hlam h2γ ht]
      set p := jcProb γ₀ lam t
      have hp0 : 0 ≤ p := (jcProb_mem_Icc hlam h2γ ht).1
      have hiff_inner : 0 < α - s * (1 - p) ↔ p_crit < p := by
        dsimp [p_crit]
        constructor
        · intro h
          have : 1 - p < α / s := (lt_div_iff₀ hs_pos).mpr (by linarith)
          linarith
        · intro h
          have : 1 - p < α / s := by linarith
          have := (lt_div_iff₀ hs_pos).mp this
          linarith
      constructor
      · intro hpos
        have hm : 0 < p * s * (α - s * (1 - p)) := by
          by_contra hle
          have hmax : max 0 (p * s * (α - s * (1 - p))) = 0 := max_eq_left (not_lt.mp hle)
          rw [hmax] at hpos; norm_num at hpos
        have hp_pos : 0 < p := by
          by_contra hle
          have hpz : p = 0 := le_antisymm (not_lt.mp hle) hp0
          rw [hpz] at hm; norm_num at hm
        have hinner_pos : 0 < α - s * (1 - p) := by
          by_contra hle
          have : p * s * (α - s * (1 - p)) ≤ 0 :=
            mul_nonpos_of_nonneg_of_nonpos (mul_nonneg (le_of_lt hp_pos) (le_of_lt hs_pos))
              (not_lt.mp hle)
          linarith
        exact hiff_inner.mp hinner_pos
      · intro hgt
        have hp_pos : 0 < p := lt_trans hp_crit_pos hgt
        have hinner_pos : 0 < α - s * (1 - p) := hiff_inner.mpr hgt
        have hprod : 0 < p * s * (α - s * (1 - p)) :=
          mul_pos (mul_pos hp_pos hs_pos) hinner_pos
        have hmax : max 0 (p * s * (α - s * (1 - p))) = p * s * (α - s * (1 - p)) :=
          max_eq_right (le_of_lt hprod)
        rw [hmax]; linarith
    refine ⟨?_, ?_⟩
    · constructor
      · intro ⟨hC0, _⟩
        by_contra hgt
        have hpos := hpos_iff.mpr (not_le.mp hgt)
        linarith
      · intro hle
        have hC0 : indepJCConcurrence α γ₀ lam t = 0 := by
          apply le_antisymm _ hC_icc.1
          by_contra hgt
          have := hpos_iff.mp (not_le.mp hgt)
          linarith
        exact ⟨hC0, by rw [hC0, hEoF.2]⟩
    · constructor
      · intro ⟨hCpos, _⟩; exact hpos_iff.mp hCpos
      · intro hgt
        have hCpos := hpos_iff.mpr hgt
        exact ⟨hCpos, hEoF.1.mpr hCpos⟩
  refine ⟨hp_crit_pos, hp_crit_lt, hchar, ?_, ?_⟩
  · -- Open dark interval around every discrete zero `t_n` (`n ≥ 1`)
    intro n hn
    set tn := jcZeroTime γ₀ lam n
    have htn_pos : 0 < tn := (jcZeroTime_pos_and_step hlam h2γ).1 n hn
    have hp_cont : Continuous (jcProb γ₀ lam) := by
      unfold jcProb jcAmp
      fun_prop
    have hp_tn : jcProb γ₀ lam tn = 0 := by
      unfold jcProb
      rw [(jcAmp_eq_zero_iff hlam h2γ tn).mpr ⟨n, rfl⟩]
      norm_num
    have hmem : Set.Iio p_crit ∈ nhds (jcProb γ₀ lam tn) := by
      rw [hp_tn]; exact Iio_mem_nhds hp_crit_pos
    have hpre : jcProb γ₀ lam ⁻¹' Set.Iio p_crit ∈ nhds tn :=
      hp_cont.continuousAt.preimage_mem_nhds hmem
    rcases Metric.mem_nhds_iff.mp hpre with ⟨ε, hε_pos, hball⟩
    refine ⟨min ε (tn / 2), lt_min hε_pos (by linarith), ?_, ?_⟩
    · have : min ε (tn / 2) ≤ tn / 2 := min_le_right _ _
      linarith
    · intro t hlo hhi
      have ht_pos : 0 ≤ t := by
        have : min ε (tn / 2) ≤ tn / 2 := min_le_right _ _
        linarith
      have hdist : dist t tn < ε := by
        rw [Real.dist_eq, abs_lt]
        have : min ε (tn / 2) ≤ ε := min_le_left _ _
        constructor <;> linarith
      have hp_lt : jcProb γ₀ lam t < p_crit := hball hdist
      exact (hchar t ht_pos).1.mpr (le_of_lt hp_lt)
  · -- Exact revival at `t_rev = 2 π / d > t_1` whenever `p_crit < exp(-2 π λ / d)`
    intro hrev
    have hd_pos : 0 < d := jcFreq_pos hlam h2γ
    have hrev_pos : 0 ≤ 2 * Real.pi / d := le_of_lt (div_pos (by positivity) hd_pos)
    have ht1_lt : jcZeroTime γ₀ lam 1 < 2 * Real.pi / d := by
      unfold jcZeroTime
      have harctan_pos : 0 < Real.arctan (d / lam) := Real.arctan_pos.mpr (div_pos hd_pos hlam)
      have hrewrite : 2 * Real.pi / d = (2 / d) * Real.pi := by ring
      rw [hrewrite]
      simp only [Int.cast_one, one_mul]
      exact mul_lt_mul_of_pos_left (by linarith) (div_pos (by norm_num) hd_pos)
    have hp_rev : jcProb γ₀ lam (2 * Real.pi / d) = Real.exp (-2 * Real.pi * lam / d) := by
      unfold jcProb jcAmp
      have harg : d * (2 * Real.pi / d) / 2 = Real.pi := by
        field_simp [ne_of_gt hd_pos]
      have hearg : -lam * (2 * Real.pi / d) / 2 = -Real.pi * lam / d := by ring
      rw [harg, Real.cos_pi, Real.sin_pi, mul_zero, add_zero, mul_neg_one, neg_sq,
        hearg, ← Real.exp_nat_mul]
      congr 1; ring
    refine ⟨ht1_lt, ?_⟩
    exact (hchar (2 * Real.pi / d) hrev_pos).2.mpr (by rw [hp_rev]; exact hrev)

/-! ## Section 4: Discord Immunity to ESD and Common-Reservoir Sudden Birth (`c003`) -/

/-- Exact collapse to the pure ground state `|00⟩⟨00|` at every discrete zero `t_n` (`n ≥ 1`),
and for the ground initial state `α = 1` at all `t ≥ 0`: quantum mutual information, quantum
discord, concurrence, and EoF all vanish identically. -/
theorem indepJC_zero_discord_at_zeros_and_ground :
    (∀ α γ₀ lam : ℝ, ∀ (n : ℤ) (hα₀ : 0 ≤ α) (hα₁ : α ≤ 1)
      (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (hn : 1 ≤ n),
      let t := jcZeroTime γ₀ lam n
      let ht : 0 ≤ t := le_of_lt ((jcZeroTime_pos_and_step hlam h2γ).1 n hn)
      let ρ := indepJCState α γ₀ lam t hα₀ hα₁ hlam h2γ ht
      qMutualInfo ρ = 0 ∧ quantumDiscord ρ = 0 ∧
        indepJCConcurrence α γ₀ lam t = 0 ∧
        eofBits (indepJCConcurrence α γ₀ lam t) = 0) ∧
    (∀ γ₀ lam t : ℝ, ∀ (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (ht : 0 ≤ t),
      let ρ := indepJCState 1 γ₀ lam t (by norm_num) (by norm_num) hlam h2γ ht
      qMutualInfo ρ = 0 ∧ quantumDiscord ρ = 0 ∧
        indepJCConcurrence 1 γ₀ lam t = 0 ∧
        eofBits (indepJCConcurrence 1 γ₀ lam t) = 0) := by
  have h00_zero : ∀ ρ : MState (Fin 2 × Fin 2), ρ.m = xStateMat 1 0 0 0 0 0 →
      qMutualInfo ρ = 0 ∧ quantumDiscord ρ = 0 := by
    intro ρ hm
    have hprod : ρ = MState.prod ρ.traceRight ρ.traceLeft := by
      apply MState.ext_m
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      change ρ.m (a₁, b₁) (a₂, b₂) =
        (∑ b : Fin 2, ρ.m (a₁, b) (a₂, b)) * (∑ a : Fin 2, ρ.m (a, b₁) (a, b₂))
      rw [hm]
      fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
        simp [Fin.sum_univ_two, xStateMat]
    have hI : qMutualInfo ρ = 0 := (qMutualInfo_eq_zero_iff_prod ρ).2.1.mpr hprod
    have hD_nn : 0 ≤ quantumDiscord ρ := (quantumDiscord_nonneg ρ).2.2.2
    have hD_le : quantumDiscord ρ ≤ qMutualInfo ρ := by
      unfold quantumDiscord
      have := (quantumDiscord_nonneg ρ).1
      linarith
    exact ⟨hI, le_antisymm (by linarith) hD_nn⟩
  constructor
  · intro α γ₀ lam n hα₀ hα₁ hlam h2γ hn
    dsimp only
    set t := jcZeroTime γ₀ lam n
    have ht : 0 ≤ t := le_of_lt ((jcZeroTime_pos_and_step hlam h2γ).1 n hn)
    have hamp : jcAmp γ₀ lam t = 0 := (jcAmp_eq_zero_iff hlam h2γ t).mpr ⟨n, rfl⟩
    have hp : jcProb γ₀ lam t = 0 := by unfold jcProb; rw [hamp]; norm_num
    have hm : (indepJCState α γ₀ lam t hα₀ hα₁ hlam h2γ ht).m = xStateMat 1 0 0 0 0 0 := by
      rw [indepJCState_m_eq_xState hα₀ hα₁ hlam h2γ ht, hp]
      congr 1 <;> ring
    have hC : indepJCConcurrence α γ₀ lam t = 0 := by
      rw [indepJCConcurrence_eq hα₀ hα₁ hlam h2γ ht, hp]
      norm_num
    have hE : eofBits (indepJCConcurrence α γ₀ lam t) = 0 := by
      rw [hC]; exact (eofBits_pos_iff (le_refl 0) (by norm_num)).2
    rcases h00_zero _ hm with ⟨hI, hD⟩
    exact ⟨hI, hD, hC, hE⟩
  · intro γ₀ lam t hlam h2γ ht
    dsimp only
    have hm : (indepJCState 1 γ₀ lam t (by norm_num) (by norm_num) hlam h2γ ht).m =
        xStateMat 1 0 0 0 0 0 := by
      rw [indepJCState_m_eq_xState (by norm_num) (by norm_num) hlam h2γ ht]
      norm_num
    have hC : indepJCConcurrence 1 γ₀ lam t = 0 := by
      rw [indepJCConcurrence_eq (by norm_num) (by norm_num) hlam h2γ ht]
      norm_num
    have hE : eofBits (indepJCConcurrence 1 γ₀ lam t) = 0 := by
      rw [hC]; exact (eofBits_pos_iff (le_refl 0) (by norm_num)).2
    rcases h00_zero _ hm with ⟨hI, hD⟩
    exact ⟨hI, hD, hC, hE⟩

/-- **Discord immunity to entanglement sudden death (`c003`, Sec. III, Fig. 2)**:
For EVERY `0 < α < 1` and EVERY `t ≥ 0` with `c₁(t) ≠ 0` — **including EVERY point `t ≠ t_n`
strictly inside every finite-time ESD dark interval `(t_n - δ, t_n + δ)` when `0 < α² < 1/2`!** —
the evolved state `indepJCState α γ₀ lam t` remains strictly non-classical-quantum:
no local rank-one projective basis measurement on subsystem `B` leaves `ρ(t)` invariant, every
such measurement incurs strictly positive relative-entropy disturbance `0 < D(ρ ‖ Π_U(ρ))`,
and `0 < I(A:B)`. In particular, in the ESD regime `0 < α² < 1/2`, there exist finite times
`t > 0` where entanglement has undergone sudden death (`C(t) = 0, E(t) = 0`) while quantum
correlations remain strictly non-classical! -/
theorem indepJC_discord_immune_to_esd :
    (∀ α γ₀ lam t : ℝ, ∀ (hα₀ : 0 < α) (hα₁ : α < 1)
      (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (ht : 0 ≤ t),
      jcAmp γ₀ lam t ≠ 0 →
      let ρ := indepJCState α γ₀ lam t (le_of_lt hα₀) (le_of_lt hα₁) hlam h2γ ht
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, dephaseRightBasis ρ U ≠ ρ) ∧
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, 0 < qRelativeEnt ρ (dephaseRightBasis ρ U)) ∧
      0 < qMutualInfo ρ) ∧
    (∀ α γ₀ lam : ℝ, ∀ (n : ℤ) (hα₀ : 0 < α) (hα_lt : α ^ 2 < 1 / 2)
      (hlam : 0 < lam) (h2γ : lam < 2 * γ₀), 1 ≤ n →
      ∃ t : ℝ, ∃ ht : 0 ≤ t,
        indepJCConcurrence α γ₀ lam t = 0 ∧
        eofBits (indepJCConcurrence α γ₀ lam t) = 0 ∧
        let ρ := indepJCState α γ₀ lam t (le_of_lt hα₀) (by nlinarith) hlam h2γ ht
        (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, dephaseRightBasis ρ U ≠ ρ) ∧
        (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, 0 < qRelativeEnt ρ (dephaseRightBasis ρ U)) ∧
        0 < qMutualInfo ρ) := by
  have hnoncl : ∀ α γ₀ lam t : ℝ, ∀ (hα₀ : 0 < α) (hα₁ : α < 1)
      (hlam : 0 < lam) (h2γ : lam < 2 * γ₀) (ht : 0 ≤ t),
      jcAmp γ₀ lam t ≠ 0 →
      let ρ := indepJCState α γ₀ lam t (le_of_lt hα₀) (le_of_lt hα₁) hlam h2γ ht
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, dephaseRightBasis ρ U ≠ ρ) ∧
      (∀ U : Matrix.unitaryGroup (Fin 2) ℂ, 0 < qRelativeEnt ρ (dephaseRightBasis ρ U)) ∧
      0 < qMutualInfo ρ := by
    intro α γ₀ lam t hα₀ hα₁ hlam h2γ ht hne
    have hp_pos : 0 < jcProb γ₀ lam t := sq_pos_of_ne_zero hne
    exact channels_finite_time_nonclassical.1 1 (1 - α ^ 2) (1 - jcProb γ₀ lam t)
      (by norm_num) (by norm_num) (by nlinarith) (by nlinarith)
      (by linarith [(jcProb_mem_Icc hlam h2γ ht).2]) (by linarith)
  refine ⟨hnoncl, ?_⟩
  intro α γ₀ lam n hα₀ hα_lt hlam h2γ hn
  have hes := (indepJC_esd_and_revival_of_alpha_sq_lt_half hα₀ hα_lt hlam h2γ).2.2.2.1 n hn
  rcases hes with ⟨δ, hδ_pos, htn_sub_pos, hdark⟩
  -- Pick `t = t_n + min (δ / 2) (π / d)`: strictly inside `(t_n, t_n + δ)` and strictly between
  -- `t_n` and `t_{n+1} = t_n + 2π / d`, so `jcAmp γ₀ lam t ≠ 0` yet `C(t) = 0, E(t) = 0`!
  set d := jcFreq γ₀ lam
  have hd_pos : 0 < d := jcFreq_pos hlam h2γ
  set ε := min (δ / 2) (Real.pi / d)
  have hε_pos : 0 < ε := lt_min (by linarith) (div_pos Real.pi_pos hd_pos)
  have hε_lt_δ : ε < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
  have hε_le_half_period : ε ≤ Real.pi / d := min_le_right _ _
  set t := jcZeroTime γ₀ lam n + ε
  have ht_pos : 0 ≤ t := by
    have htn := (jcZeroTime_pos_and_step hlam h2γ).1 n hn
    linarith
  have hne : jcAmp γ₀ lam t ≠ 0 := by
    intro hzero
    rcases (jcAmp_eq_zero_iff hlam h2γ t).mp hzero with ⟨m, hm⟩
    have hstep : jcZeroTime γ₀ lam m - jcZeroTime γ₀ lam n =
        ((m - n : ℤ) : ℝ) * (2 * Real.pi / d) := by
      unfold jcZeroTime; push_cast; ring
    have heq : ε = ((m - n : ℤ) : ℝ) * (2 * Real.pi / d) := by
      dsimp [t] at hm; linarith
    have hpos_int : (0 : ℝ) < ((m - n : ℤ) : ℝ) := by
      have h2pi : 0 < 2 * Real.pi / d := div_pos (by positivity) hd_pos
      nlinarith
    have hm_ge : 1 ≤ m - n := by
      have : (0 : ℤ) < m - n := by exact_mod_cast hpos_int
      omega
    have hm_real : (1 : ℝ) ≤ ((m - n : ℤ) : ℝ) := by exact_mod_cast hm_ge
    have h2pi : 0 < 2 * Real.pi / d := div_pos (by positivity) hd_pos
    have hge : 2 * Real.pi / d ≤ ε := by nlinarith
    have hpi_pos : 0 < Real.pi / d := div_pos Real.pi_pos hd_pos
    have h2eq : 2 * Real.pi / d = 2 * (Real.pi / d) := by ring
    linarith
  have hC0 := hdark t (by linarith) (by linarith)
  refine ⟨t, ht_pos, hC0.1, hC0.2, ?_⟩
  exact hnoncl α γ₀ lam t hα₀ (by nlinarith) hlam h2γ ht_pos hne

/-- **Common-reservoir sudden birth of quantum discord without entanglement** (Sec. III,
Fig. 3(a), p. 5):
Starting from `|11⟩` (`α = 0`) in a common zero-temperature reservoir, the two qubits evolve
inside the symmetric triplet subspace `{|11⟩, |+⟩, |00⟩}`, giving symmetric X-states with
`w = 0, z = b` (`a |00⟩⟨00| + 2b |+⟩⟨+| + d |11⟩⟨11|`).
At the symmetric-subspace benchmark `a = b = d = z = 1/4, w = 0`:
- Wootters concurrence `C = 0` and Entanglement of Formation `E = 0` (completely separable);
- Yet the exact quantum discord is strictly positive:
  `D_bit ρ = (3 / 4) * log(4 / 3) / log 2 > 0`! -/
theorem commonReservoir_separable_discord_pos :
    let ρ := symXState (1 / 4) (1 / 4) (1 / 4) 0 (1 / 4)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    xConcurrence (1 / 4) (1 / 4) (1 / 4) (1 / 4) 0 (1 / 4) = 0 ∧
    eofBits (xConcurrence (1 / 4) (1 / 4) (1 / 4) (1 / 4) 0 (1 / 4)) = 0 ∧
    D_bit ρ = ((3 / 4 : ℝ) * Real.log (4 / 3)) / Real.log 2 ∧
    0 < D_bit ρ := by
  dsimp only
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hC : xConcurrence (1 / 4) (1 / 4) (1 / 4) (1 / 4) 0 (1 / 4) = 0 := by
    unfold xConcurrence
    rw [abs_zero, show |(1 / 4 : ℝ)| = 1 / 4 by norm_num,
      Real.sqrt_mul_self (by norm_num : (0 : ℝ) ≤ 1 / 4)]
    norm_num
  have hE : eofBits (xConcurrence (1 / 4) (1 / 4) (1 / 4) (1 / 4) 0 (1 / 4)) = 0 := by
    rw [hC]; exact (eofBits_pos_iff (le_refl 0) (by norm_num)).2
  set ρ := symXState (1 / 4) (1 / 4) (1 / 4) 0 (1 / 4)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  -- Express `ρ` as the Bell-diagonal state `(c₁, c₂, c₃) = (1/2, 1/2, 0)`!
  let ρB := bellDiagState (1 / 2) (1 / 2) 0
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hEq : ρ = ρB := by
    apply MState.ext_m
    rw [symXState_m, bellDiagState_m]
    norm_num
  have hS_joint : Sᵥₙ ρ = (3 / 2 : ℝ) * Real.log 2 := by
    rw [hEq, (bellDiagState_entropy_and_mutualInfo (1 / 2) (1 / 2) 0
      (by norm_num) (by norm_num) (by norm_num) (by norm_num)).1]
    have e0 : (1 + (1 / 2 : ℝ) - 1 / 2 + 0) / 4 = 1 / 4 := by norm_num
    have e1 : (1 - (1 / 2 : ℝ) + 1 / 2 + 0) / 4 = 1 / 4 := by norm_num
    have e2 : (1 + (1 / 2 : ℝ) + 1 / 2 - 0) / 4 = 1 / 2 := by norm_num
    have e3 : (1 - (1 / 2 : ℝ) - 1 / 2 - 0) / 4 = 0 := by norm_num
    rw [e0, e1, e2, e3]
    unfold Real.negMulLog
    rw [neg_zero, zero_mul, add_zero, one_div, one_div, Real.log_inv, Real.log_inv,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hD_nat : quantumDiscord ρ = (3 / 4 : ℝ) * Real.log (4 / 3) := by
    rw [hEq, bellDiag_quantumDiscord]
    have hmax : max |(1 / 2 : ℝ)| (max |(1 / 2 : ℝ)| |(0 : ℝ)|) = 1 / 2 := by norm_num
    rw [hmax]
    have e0 : (1 + (1 / 2 : ℝ) - 1 / 2 + 0) / 4 = 1 / 4 := by norm_num
    have e1 : (1 - (1 / 2 : ℝ) + 1 / 2 + 0) / 4 = 1 / 4 := by norm_num
    have e2 : (1 + (1 / 2 : ℝ) + 1 / 2 - 0) / 4 = 1 / 2 := by norm_num
    have e3 : (1 - (1 / 2 : ℝ) - 1 / 2 - 0) / 4 = 0 := by norm_num
    rw [e0, e1, e2, e3]
    unfold binEntNat Real.negMulLog
    rw [show (1 + (1 / 2 : ℝ)) / 2 = 3 / 4 by norm_num,
      show (1 : ℝ) - 3 / 4 = 1 / 4 by norm_num,
      neg_zero, zero_mul, add_zero,
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_div (by norm_num) (by norm_num),
      Real.log_one,
      show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; ring
  have hD_bit : D_bit ρ = ((3 / 4 : ℝ) * Real.log (4 / 3)) / Real.log 2 := by
    unfold D_bit; rw [hD_nat]
  have hD_pos : 0 < D_bit ρ := by
    rw [hD_bit]
    exact div_pos (mul_pos (by norm_num) (Real.log_pos (by norm_num))) hlog2
  exact ⟨hC, hE, hD_bit, hD_pos⟩

end

end QatlibQuantumInformation.Papers.NonMarkQD10
