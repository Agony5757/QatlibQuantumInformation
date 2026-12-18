module

public import Mathlib.Analysis.Convex.SpecificFunctions.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import QatlibQuantumInformation.Papers.DiscordRobust09.DephasingDiscordAndRobustness

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Bell-diagonal quantum discord, quantum teleportation, and transition-plane analysis

Formalization of Sections II–III of Katarzyna Roszak and Łukasz Cywiński,
*The relation between the quantum discord and quantum teleportation: the physical
interpretation of the transition point between different quantum discord decay regimes*,
Europhys. Lett. **112**, 10002 (2015), `arXiv:1505.05741v2`.

Main results:
1. **Sec. II (Eqs. (1)–(7))**: Exact representation of the Bell-diagonal density matrix
   Eq. (4) on Qatlib's `MState (Fin 2 × Fin 2)`, exact mutual information Eq. (5) in bits,
   repaired classical correlation formula (Eq. (6) with `2 χ`), exact quantum discord Eq. (3)
   on `DiscordUpper12.quantumDiscord`, exact zero-discord characterization for `σ_Ψ = 0`
   (`D = 0 ↔ σ_Φ = 0`), transition plane Eq. (7) (`|Δ| = |σ_Ψ| + |σ_Φ|`), and confirmation
   of **erratum `e001`** (Eq. (6) omits the factor of `2` multiplying `χ`, yielding
   `(3/4) log₂ 3 - 1 ≠ 1` on `|Φ⁺⟩`).
2. **Sec. III (Eqs. (8)–(11), Fig. 1)**: Authentic three-qubit `|Φ⁺⟩`-protocol quantum
   teleportation channel (Bell-basis measurement on `(C, A)` plus Pauli corrections
   `{I, σ_z, σ_x, σ_z σ_x}` on `B`), exact output state for arbitrary Bell-diagonal states
   (generalizing Eq. (8)), exact Bloch-sphere fidelity `F²(x,y,z) = 1/2 + (σ_Φ+σ_Ψ)x² +
   (σ_Φ-σ_Ψ)y² + Δ z²` and Eq. (9) (`σ_Ψ = 0`), exact Haar/Bloch-sphere average fidelity
   Eq. (10) (`F_av² = 2 ρ_Φ - (2/3)(Δ - σ_Φ)`) and separability threshold `2/3`, exact
   extremal fidelities `F_min² = 1/2 + min(Δ, σ_Φ)` and `F_max² = 1/2 + max(Δ, σ_Φ)`
   switching across `Δ = σ_Φ` (for `σ_Ψ = 0`, `Δ, σ_Φ ≥ 0`), and closest classical states
   `ρ_x`, `ρ_z` (Eq. (11)).
3. **Confirmed errata `e002` and `e003` with separate repairs**:
   - **`e002`**: Eq. (11) prints the correlated `y`-basis state `ρ_y` (wrong sign of
     `σ_y ⊗ σ_y`), which teleports `|±i⟩` with fidelity `1/2 - σ_Φ` (`0` instead of `1` at
     `σ_Φ = 1/2`) and is orthogonal to `|Φ⁺⟩`; the repaired anti-correlated state
     `repairedClassicalStateY` has zero discord and teleports `|±i⟩` with exact fidelity
     `1/2 + σ_Φ`.
   - **`e003`**: For general Bell-diagonal states with `σ_Ψ ≠ 0`, worst-case fidelity
     `F_min² = 1/2 + min(Δ, σ_Φ - |σ_Ψ|)` switches at `Δ = σ_Φ - |σ_Ψ|`, not at Eq. (7)
     `|Δ| = |σ_Ψ| + |σ_Φ|`; on the valid entangled state `(7/20, 3/20, 1/4, 1/10)`,
     `|Δ| = 1/5 < 7/20 = |σ_Ψ| + |σ_Φ|` (classical regime) yet equator states `|±i⟩` have
     strictly lower fidelity (`13/20 < 7/10`) than poles `|0⟩, |1⟩` (and no Bob local
     unitary raises `F²(|+i⟩)` above `13/20`). In the `|Φ⁺⟩`-dominant sector, it is instead
     the **best-case** fidelity `F_max²` that switches across Eq. (7).
-/

namespace QatlibQuantumInformation.Papers.TeleportQD15

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker

open QatlibQuantumInformation.Papers.DiscordUpper12
open QatlibQuantumInformation.Papers.DiscordRobust09

/-! ## Section 1: Base-2 entropy helpers and Bell-diagonal state Eq. (4) -/

/-- Base-2 logarithm `log₂ x = ln x / ln 2`. -/
def bitLog2 (x : ℝ) : ℝ :=
  Real.log x / Real.log 2

/-- Base-2 `x log₂ x` (with `0 log₂ 0 = 0`), matching `DiscordRobust09.bitMulLog`. -/
def xLog2 (x : ℝ) : ℝ :=
  bitMulLog x

theorem xLog2_eq_mul_bitLog2 (x : ℝ) : xLog2 x = x * bitLog2 x := by
  unfold xLog2 bitMulLog bitLog2 Real.negMulLog
  ring

theorem xLog2_zero : xLog2 0 = 0 := by
  simp [xLog2, bitMulLog]

theorem xLog2_one : xLog2 1 = 0 := by
  simp [xLog2, bitMulLog]

/-- Exact Bell-diagonal state Eq. (4) of Roszak–Cywiński (2015) built on
`DiscordRobust09.bellDiagState`:
`c₁ = 2(σ_Φ + σ_Ψ)`, `c₂ = 2(σ_Ψ - σ_Φ)`, `c₃ = 2(ρ_Φ - ρ_Ψ)`. -/
def bellDiagEq4 (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1)
    (hΦp : 0 ≤ ρ_Φ + σ_Φ) (hΦm : 0 ≤ ρ_Φ - σ_Φ)
    (hΨp : 0 ≤ ρ_Ψ + σ_Ψ) (hΨm : 0 ≤ ρ_Ψ - σ_Ψ) : MState (Fin 2 × Fin 2) :=
  bellDiagState (2 * (σ_Φ + σ_Ψ)) (2 * (σ_Ψ - σ_Φ)) (2 * (ρ_Φ - ρ_Ψ))
    (by linarith) (by linarith) (by linarith) (by linarith)

/-- Matrix form of `bellDiagEq4`, matching Eq. (4) entrywise. -/
theorem bellDiagEq4_m (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1)
    (hΦp : 0 ≤ ρ_Φ + σ_Φ) (hΦm : 0 ≤ ρ_Φ - σ_Φ)
    (hΨp : 0 ≤ ρ_Ψ + σ_Ψ) (hΨm : 0 ≤ ρ_Ψ - σ_Ψ) :
    (bellDiagEq4 ρ_Φ ρ_Ψ σ_Φ σ_Ψ htr hΦp hΦm hΨp hΨm).m =
      xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ := by
  unfold bellDiagEq4
  rw [bellDiagState_m]
  have h1 : (1 + 2 * (ρ_Φ - ρ_Ψ)) / 4 = ρ_Φ := by linarith
  have h2 : (1 - 2 * (ρ_Φ - ρ_Ψ)) / 4 = ρ_Ψ := by linarith
  have h3 : (2 * (σ_Φ + σ_Ψ) - 2 * (σ_Ψ - σ_Φ)) / 4 = σ_Φ := by ring
  have h4 : (2 * (σ_Φ + σ_Ψ) + 2 * (σ_Ψ - σ_Φ)) / 4 = σ_Ψ := by ring
  rw [h1, h2, h3, h4]

/-- The `|Φ⁺⟩` Bell state as Eq. (4) with `ρ_Φ = σ_Φ = 1/2`, `ρ_Ψ = σ_Ψ = 0`. -/
def bellPhiPlusState : MState (Fin 2 × Fin 2) :=
  bellDiagEq4 (1 / 2) 0 (1 / 2) 0 (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num)

/-- Key identity connecting Luo's Pauli correlation maximum `max(|c₁|, |c₂|, |c₃|)` to
Roszak–Cywiński's parameter `χ = max(|Δ|, |σ_Ψ| + |σ_Φ|)`:
`max(|2(σ_Φ + σ_Ψ)|, |2(σ_Ψ - σ_Φ)|, |2 Δ|) = 2 max(|Δ|, |σ_Ψ| + |σ_Φ|)`. -/
theorem pauliCorr_max_eq_two_chi (Δ σ_Φ σ_Ψ : ℝ) :
    max |2 * (σ_Φ + σ_Ψ)| (max |2 * (σ_Ψ - σ_Φ)| |2 * Δ|) =
      2 * max |Δ| (|σ_Ψ| + |σ_Φ|) := by
  have hsum : max |σ_Φ + σ_Ψ| |σ_Ψ - σ_Φ| = |σ_Ψ| + |σ_Φ| := by
    rcases le_total σ_Φ 0 with h1 | h1 <;> rcases le_total σ_Ψ 0 with h2 | h2
    · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (by linarith)]
      rw [max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    · rw [abs_of_nonpos h1, abs_of_nonneg h2, abs_of_nonneg (by linarith : 0 ≤ σ_Ψ - σ_Φ)]
      rw [max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    · rw [abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonpos (by linarith : σ_Ψ - σ_Φ ≤ 0)]
      rw [max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (by linarith)]
      rw [max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
  have h2 : (2 : ℝ) = |(2 : ℝ)| := by norm_num
  rw [show |2 * (σ_Φ + σ_Ψ)| = 2 * |σ_Φ + σ_Ψ| by rw [abs_mul]; norm_num]
  rw [show |2 * (σ_Ψ - σ_Φ)| = 2 * |σ_Ψ - σ_Φ| by rw [abs_mul]; norm_num]
  rw [show |2 * Δ| = 2 * |Δ| by rw [abs_mul]; norm_num]
  rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
  congr 1
  calc
    max |σ_Φ + σ_Ψ| (max |σ_Ψ - σ_Φ| |Δ|)
        = max (max |σ_Φ + σ_Ψ| |σ_Ψ - σ_Φ|) |Δ| := by rw [max_assoc]
    _ = max (|σ_Ψ| + |σ_Φ|) |Δ| := by rw [hsum]
    _ = max |Δ| (|σ_Ψ| + |σ_Φ|) := max_comm _ _

/-- **Eq. (5)**: Exact mutual information (in bits) of any Bell-diagonal state Eq. (4). -/
theorem bellDiagEq4_mutualInfo_bits (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1)
    (hΦp : 0 ≤ ρ_Φ + σ_Φ) (hΦm : 0 ≤ ρ_Φ - σ_Φ)
    (hΨp : 0 ≤ ρ_Ψ + σ_Ψ) (hΨm : 0 ≤ ρ_Ψ - σ_Ψ) :
    qMutualInfo (bellDiagEq4 ρ_Φ ρ_Ψ σ_Φ σ_Ψ htr hΦp hΦm hΨp hΨm) / Real.log 2 =
      2 + xLog2 (ρ_Φ + σ_Φ) + xLog2 (ρ_Φ - σ_Φ) + xLog2 (ρ_Ψ + σ_Ψ) + xLog2 (ρ_Ψ - σ_Ψ) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  unfold bellDiagEq4
  have hI := (bellDiagState_entropy_and_mutualInfo
    (2 * (σ_Φ + σ_Ψ)) (2 * (σ_Ψ - σ_Φ)) (2 * (ρ_Φ - ρ_Ψ))
    (by linarith) (by linarith) (by linarith) (by linarith)).2
  rw [hI]
  have e1 : (1 + 2 * (σ_Φ + σ_Ψ) - 2 * (σ_Ψ - σ_Φ) + 2 * (ρ_Φ - ρ_Ψ)) / 4 = ρ_Φ + σ_Φ := by
    linarith
  have e2 : (1 - 2 * (σ_Φ + σ_Ψ) + 2 * (σ_Ψ - σ_Φ) + 2 * (ρ_Φ - ρ_Ψ)) / 4 = ρ_Φ - σ_Φ := by
    linarith
  have e3 : (1 + 2 * (σ_Φ + σ_Ψ) + 2 * (σ_Ψ - σ_Φ) - 2 * (ρ_Φ - ρ_Ψ)) / 4 = ρ_Ψ + σ_Ψ := by
    linarith
  have e4 : (1 - 2 * (σ_Φ + σ_Ψ) - 2 * (σ_Ψ - σ_Φ) - 2 * (ρ_Φ - ρ_Ψ)) / 4 = ρ_Ψ - σ_Ψ := by
    linarith
  rw [e1, e2, e3, e4]
  unfold xLog2 bitMulLog
  field_simp [hlog2]
  ring

/-- Auxiliary identity converting `1 - h₂((1 + c)/2) / ln 2` to
`(1/2)[(1 + c) log₂(1 + c) + (1 - c) log₂(1 - c)]` for `c ∈ [0, 1]`. -/
theorem classicalCorr_bits_identity {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    (Real.log 2 - binEntNat ((1 + c) / 2)) / Real.log 2 =
      (1 / 2) * (xLog2 (1 + c) + xLog2 (1 - c)) := by
  have hlog2 : Real.log 2 ≠ 0 := ne_of_gt (Real.log_pos (by norm_num))
  have h1p : (1 + c) / 2 ≥ 0 := by linarith
  have h1m : 1 - (1 + c) / 2 = (1 - c) / 2 := by ring
  unfold binEntNat xLog2 bitMulLog
  rw [h1m]
  have hnml_div2 : ∀ u : ℝ, 0 ≤ u →
      Real.negMulLog (u / 2) = (1 / 2) * Real.negMulLog u + (u / 2) * Real.log 2 := by
    intro u hu
    rcases eq_or_lt_of_le hu with rfl | hupos
    · simp [Real.negMulLog]
    · unfold Real.negMulLog
      rw [Real.log_div (ne_of_gt hupos) (by norm_num)]
      ring
  rw [hnml_div2 (1 + c) (by linarith), hnml_div2 (1 - c) (by linarith)]
  field_simp [hlog2]
  ring

/-- **Repaired Eq. (6)**: Exact classical correlations (in bits) of any Bell-diagonal state Eq. (4)
using `2 χ = 2 max(|Δ|, |σ_Ψ| + |σ_Φ|)`. -/
theorem bellDiagEq4_classicalCorr_bits (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1)
    (hΦp : 0 ≤ ρ_Φ + σ_Φ) (hΦm : 0 ≤ ρ_Φ - σ_Φ)
    (hΨp : 0 ≤ ρ_Ψ + σ_Ψ) (hΨm : 0 ≤ ρ_Ψ - σ_Ψ) :
    let χ := max |ρ_Φ - ρ_Ψ| (|σ_Ψ| + |σ_Φ|)
    classicalCorr (bellDiagEq4 ρ_Φ ρ_Ψ σ_Φ σ_Ψ htr hΦp hΦm hΨp hΨm) / Real.log 2 =
      (1 / 2) * (xLog2 (1 + 2 * χ) + xLog2 (1 - 2 * χ)) := by
  intro χ
  unfold bellDiagEq4
  rw [bellDiag_classicalCorr]
  rw [pauliCorr_max_eq_two_chi (ρ_Φ - ρ_Ψ) σ_Φ σ_Ψ]
  have hχ0 : 0 ≤ 2 * χ := by
    dsimp [χ]
    positivity
  have hχ1 : 2 * χ ≤ 1 := by
    dsimp [χ]
    have hD : |ρ_Φ - ρ_Ψ| ≤ 1 / 2 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hS : |σ_Ψ| + |σ_Φ| ≤ 1 / 2 := by
      have h1 : |σ_Φ| ≤ ρ_Φ := abs_le.mpr ⟨by linarith, by linarith⟩
      have h2 : |σ_Ψ| ≤ ρ_Ψ := abs_le.mpr ⟨by linarith, by linarith⟩
      linarith
    have : max |ρ_Φ - ρ_Ψ| (|σ_Ψ| + |σ_Φ|) ≤ 1 / 2 := max_le hD hS
    linarith
  exact classicalCorr_bits_identity hχ0 hχ1

/-- **Eq. (3)**: Exact quantum discord (in bits) `D = I - C` for any Bell-diagonal state Eq. (4). -/
theorem bellDiagEq4_quantumDiscord_bits (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1)
    (hΦp : 0 ≤ ρ_Φ + σ_Φ) (hΦm : 0 ≤ ρ_Φ - σ_Φ)
    (hΨp : 0 ≤ ρ_Ψ + σ_Ψ) (hΨm : 0 ≤ ρ_Ψ - σ_Ψ) :
    let χ := max |ρ_Φ - ρ_Ψ| (|σ_Ψ| + |σ_Φ|)
    quantumDiscord (bellDiagEq4 ρ_Φ ρ_Ψ σ_Φ σ_Ψ htr hΦp hΦm hΨp hΨm) / Real.log 2 =
      (2 + xLog2 (ρ_Φ + σ_Φ) + xLog2 (ρ_Φ - σ_Φ) + xLog2 (ρ_Ψ + σ_Ψ) + xLog2 (ρ_Ψ - σ_Ψ)) -
        (1 / 2) * (xLog2 (1 + 2 * χ) + xLog2 (1 - 2 * χ)) := by
  intro χ
  have hD : quantumDiscord (bellDiagEq4 ρ_Φ ρ_Ψ σ_Φ σ_Ψ htr hΦp hΦm hΨp hΨm) =
      qMutualInfo (bellDiagEq4 ρ_Φ ρ_Ψ σ_Φ σ_Ψ htr hΦp hΦm hΨp hΨm) -
      classicalCorr (bellDiagEq4 ρ_Φ ρ_Ψ σ_Φ σ_Ψ htr hΦp hΦm hΨp hΨm) := by
    unfold bellDiagEq4
    rw [bellDiag_quantumDiscord, bellDiag_classicalCorr,
      (bellDiagState_entropy_and_mutualInfo _ _ _ _ _ _ _).2]
    ring
  rw [hD, sub_div, bellDiagEq4_mutualInfo_bits, bellDiagEq4_classicalCorr_bits]

/-- **Eq. (7)**: Exact regime split of `χ = max(|Δ|, |σ_Ψ| + |σ_Φ|)` across the
indifferentiability transition plane `|Δ| = |σ_Ψ| + |σ_Φ|`. -/
theorem bellDiagEq4_transition_plane (Δ σ_Φ σ_Ψ : ℝ) :
    (|Δ| ≥ |σ_Ψ| + |σ_Φ| → max |Δ| (|σ_Ψ| + |σ_Φ|) = |Δ|) ∧
    (|Δ| ≤ |σ_Ψ| + |σ_Φ| → max |Δ| (|σ_Ψ| + |σ_Φ|) = |σ_Ψ| + |σ_Φ|) :=
  ⟨fun h => max_eq_left h, fun h => max_eq_right h⟩

/-- The literal Eq. (6) classical-correlation formula printed on p. 2 of Roszak–Cywiński (2015),
which omits the factor of `2` multiplying `χ = max(|Δ|, |σ_Ψ| + |σ_Φ|)`. -/
def printedEq6ClassicalCorr (χ : ℝ) : ℝ :=
  (1 / 2) * (xLog2 (1 + χ) + xLog2 (1 - χ))

/-- **Confirmed Erratum `e001` (Sec. II, Eq. (6), p. 2)**:
The printed Eq. (6) omits the factor of `2` in `1 ± 2χ`. On the Bell state `|Φ⁺⟩`
(`ρ_Φ = σ_Φ = 1/2, ρ_Ψ = σ_Ψ = 0`, so `χ = 1/2`), the true classical correlation is `1` bit,
whereas printed Eq. (6) evaluates to `(3/4) log₂ 3 - 1 < 1/5 ≠ 1`. -/
theorem erratum_eq6_missing_factor_two :
    classicalCorr bellPhiPlusState / Real.log 2 = 1 ∧
      printedEq6ClassicalCorr (max |(1 / 2 : ℝ) - 0| (|(0 : ℝ)| + |(1 / 2 : ℝ)|)) =
        (3 / 4) * bitLog2 3 - 1 ∧
      printedEq6ClassicalCorr (max |(1 / 2 : ℝ) - 0| (|(0 : ℝ)| + |(1 / 2 : ℝ)|)) < 1 / 5 ∧
      printedEq6ClassicalCorr (max |(1 / 2 : ℝ) - 0| (|(0 : ℝ)| + |(1 / 2 : ℝ)|)) ≠
        classicalCorr bellPhiPlusState / Real.log 2 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hchi : max |(1 / 2 : ℝ) - 0| (|(0 : ℝ)| + |(1 / 2 : ℝ)|) = 1 / 2 := by norm_num
  have htrue : classicalCorr bellPhiPlusState / Real.log 2 = 1 := by
    unfold bellPhiPlusState
    rw [bellDiagEq4_classicalCorr_bits]
    rw [hchi]
    have h2 : (1 : ℝ) + 2 * (1 / 2) = 2 := by norm_num
    have h0 : (1 : ℝ) - 2 * (1 / 2) = 0 := by norm_num
    rw [h2, h0, xLog2_zero, add_zero, xLog2_eq_mul_bitLog2]
    unfold bitLog2
    field_simp [hlog2_ne]
  have hprinted : printedEq6ClassicalCorr (1 / 2) = (3 / 4) * bitLog2 3 - 1 := by
    unfold printedEq6ClassicalCorr
    have h32 : (1 : ℝ) + 1 / 2 = 3 / 2 := by norm_num
    have h12 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
    rw [h32, h12, xLog2_eq_mul_bitLog2, xLog2_eq_mul_bitLog2]
    unfold bitLog2
    rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
      Real.log_one]
    field_simp [hlog2_ne]
    ring
  have hlt : (3 / 4) * bitLog2 3 - 1 < 1 / 5 := by
    -- Equivalent to 3 log 3 / (4 log 2) < 6 / 5, i.e., 15 log 3 < 24 log 2, i.e., 3^5 < 2^8 (243 < 256).
    unfold bitLog2
    rw [sub_lt_iff_lt_add, show (1 / 5 : ℝ) + 1 = 6 / 5 by norm_num]
    rw [mul_div_assoc', div_lt_iff₀ hlog2_pos]
    have hpow : (3 : ℝ) ^ (5 : ℕ) < (2 : ℝ) ^ (8 : ℕ) := by norm_num
    have hlogpow : Real.log ((3 : ℝ) ^ (5 : ℕ)) < Real.log ((2 : ℝ) ^ (8 : ℕ)) :=
      Real.log_lt_log (by positivity) hpow
    rw [Real.log_pow, Real.log_pow] at hlogpow
    push_cast at hlogpow
    linarith
  rw [hchi]
  exact ⟨htrue, hprinted, by linarith, by linarith⟩

/-- Strict midpoint convexity of `x ↦ x log₂ x` on `[0, ∞)`. -/
private lemma xLog2_strict_midpoint_lt {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hxy : x ≠ y) :
    2 * xLog2 ((x + y) / 2) < xLog2 x + xLog2 y := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hstrict := Real.strictConcaveOn_negMulLog.2 hx hy hxy
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [Real.negMulLog, smul_eq_mul] at hstrict
  have hmid : (1 / 2 : ℝ) * x + (1 / 2 : ℝ) * y = (x + y) / 2 := by ring
  rw [hmid] at hstrict
  have hlt : 2 * (((x + y) / 2) * Real.log ((x + y) / 2)) <
      x * Real.log x + y * Real.log y := by linarith
  rw [xLog2_eq_mul_bitLog2, xLog2_eq_mul_bitLog2, xLog2_eq_mul_bitLog2]
  unfold bitLog2
  have hmul := div_lt_div_of_pos_right hlt hlog2
  have e1 : 2 * ((x + y) / 2 * (Real.log ((x + y) / 2) / Real.log 2)) =
      2 * ((x + y) / 2 * Real.log ((x + y) / 2)) / Real.log 2 := by ring
  have e2 : x * (Real.log x / Real.log 2) + y * (Real.log y / Real.log 2) =
      (x * Real.log x + y * Real.log y) / Real.log 2 := by ring
  linarith

private lemma xLog2_midpoint_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2 * xLog2 ((x + y) / 2) ≤ xLog2 x + xLog2 y := by
  rcases eq_or_ne x y with rfl | hne
  · have : (x + x) / 2 = x := by ring
    rw [this]; linarith
  · exact le_of_lt (xLog2_strict_midpoint_lt hx hy hne)

/-- Scaling identity `xLog2 (k * u) = k * xLog2 u + k * u * bitLog2 k` for `k > 0, u ≥ 0`. -/
private lemma xLog2_mul_pos {k u : ℝ} (hk : 0 < k) (hu : 0 ≤ u) :
    xLog2 (k * u) = k * xLog2 u + (k * u) * bitLog2 k := by
  rcases eq_or_lt_of_le hu with rfl | hupos
  · simp [xLog2_zero]
  · rw [xLog2_eq_mul_bitLog2, xLog2_eq_mul_bitLog2]
    unfold bitLog2
    rw [Real.log_mul (ne_of_gt hk) (ne_of_gt hupos)]
    ring

/-- **Zero-discord line for `σ_Ψ = 0` (p. 3 right col bottom)**:
For any valid Bell-diagonal state Eq. (4) with `σ_Ψ = 0`, quantum discord vanishes if and only
if `σ_Φ = 0` (the `|σ_Φ| = 0` axis in Fig. 1). -/
theorem bellDiagEq4_sigmaPsiZero_discord_eq_zero_iff (ρ_Φ ρ_Ψ σ_Φ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1)
    (hΦp : 0 ≤ ρ_Φ + σ_Φ) (hΦm : 0 ≤ ρ_Φ - σ_Φ) (hΨ : 0 ≤ ρ_Ψ) :
    quantumDiscord (bellDiagEq4 ρ_Φ ρ_Ψ σ_Φ 0 htr hΦp hΦm (by linarith) (by linarith)) = 0 ↔
      σ_Φ = 0 := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2
  have hD := bellDiagEq4_quantumDiscord_bits ρ_Φ ρ_Ψ σ_Φ 0 htr hΦp hΦm (by linarith) (by linarith)
  simp only [add_zero, sub_zero, abs_zero, zero_add] at hD
  have hbitLog2_4 : bitLog2 4 = 2 := by
    unfold bitLog2
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast
    field_simp [hlog2_ne]
  have hbitLog2_2 : bitLog2 2 = 1 := by
    unfold bitLog2
    field_simp [hlog2_ne]
  constructor
  · intro hzero
    by_contra hne
    have hD0 : (2 + xLog2 (ρ_Φ + σ_Φ) + xLog2 (ρ_Φ - σ_Φ) + xLog2 ρ_Ψ + xLog2 ρ_Ψ) -
        (1 / 2) * (xLog2 (1 + 2 * max |ρ_Φ - ρ_Ψ| |σ_Φ|) +
          xLog2 (1 - 2 * max |ρ_Φ - ρ_Ψ| |σ_Φ|)) = 0 := by
      rw [← hD, hzero, zero_div]
    have hρΦ : 0 ≤ ρ_Φ := by linarith
    by_cases hcase : |σ_Φ| ≤ |ρ_Φ - ρ_Ψ|
    · -- Quantum regime: `max |Δ| |σ_Φ| = |Δ|`, so `C = 2 + 2 xLog2 ρ_Φ + 2 xLog2 ρ_Ψ`
      rw [max_eq_left hcase] at hD0
      have hpair : xLog2 (1 + 2 * |ρ_Φ - ρ_Ψ|) + xLog2 (1 - 2 * |ρ_Φ - ρ_Ψ|) =
          xLog2 (4 * ρ_Φ) + xLog2 (4 * ρ_Ψ) := by
        rcases le_total ρ_Ψ ρ_Φ with h | h
        · rw [abs_of_nonneg (by linarith : 0 ≤ ρ_Φ - ρ_Ψ)]
          have e1 : 1 + 2 * (ρ_Φ - ρ_Ψ) = 4 * ρ_Φ := by linarith
          have e2 : 1 - 2 * (ρ_Φ - ρ_Ψ) = 4 * ρ_Ψ := by linarith
          rw [e1, e2]
        · rw [abs_of_nonpos (by linarith : ρ_Φ - ρ_Ψ ≤ 0)]
          have e1 : 1 + 2 * -(ρ_Φ - ρ_Ψ) = 4 * ρ_Ψ := by linarith
          have e2 : 1 - 2 * -(ρ_Φ - ρ_Ψ) = 4 * ρ_Φ := by linarith
          rw [e1, e2, add_comm]
      rw [hpair, xLog2_mul_pos (by norm_num : (0 : ℝ) < 4) hρΦ,
        xLog2_mul_pos (by norm_num : (0 : ℝ) < 4) hΨ, hbitLog2_4] at hD0
      have hstrict : 2 * xLog2 ρ_Φ < xLog2 (ρ_Φ + σ_Φ) + xLog2 (ρ_Φ - σ_Φ) := by
        have hlt := xLog2_strict_midpoint_lt hΦp hΦm (by intro heq; apply hne; linarith)
        have hmid : (ρ_Φ + σ_Φ + (ρ_Φ - σ_Φ)) / 2 = ρ_Φ := by ring
        rwa [hmid] at hlt
      linarith
    · -- Classical regime: `max |Δ| |σ_Φ| = |σ_Φ|`
      push Not at hcase
      rw [max_eq_right (le_of_lt hcase)] at hD0
      set s := |σ_Φ|
      have hs_pos : 0 < s := abs_pos.mpr hne
      have hpm : xLog2 (ρ_Φ + σ_Φ) + xLog2 (ρ_Φ - σ_Φ) =
          xLog2 (ρ_Φ + s) + xLog2 (ρ_Φ - s) := by
        rcases le_total 0 σ_Φ with h | h
        · rw [show s = σ_Φ from abs_of_nonneg h]
        · rw [show s = -σ_Φ from abs_of_nonpos h, sub_neg_eq_add, add_comm]
          rfl
      have hha : 0 ≤ ρ_Φ + s := by
        rcases le_total 0 σ_Φ with h | h
        · rw [show s = σ_Φ from abs_of_nonneg h]; exact hΦp
        · rw [show s = -σ_Φ from abs_of_nonpos h]; linarith
      have hhb : 0 ≤ ρ_Φ - s := by
        rcases le_total 0 σ_Φ with h | h
        · rw [show s = σ_Φ from abs_of_nonneg h]; exact hΦm
        · rw [show s = -σ_Φ from abs_of_nonpos h]; linarith
      have e1 : 1 + 2 * s = 4 * ((ρ_Φ + s + ρ_Ψ) / 2) := by linarith
      have e2 : 1 - 2 * s = 4 * ((ρ_Φ - s + ρ_Ψ) / 2) := by linarith
      rw [e1, e2,
        xLog2_mul_pos (by norm_num : (0 : ℝ) < 4) (by linarith),
        xLog2_mul_pos (by norm_num : (0 : ℝ) < 4) (by linarith), hbitLog2_4] at hD0
      have hle1 := xLog2_midpoint_le hha hΨ
      have hle2 := xLog2_midpoint_le hhb hΨ
      have hnotboth : ¬ (ρ_Φ + s = ρ_Ψ ∧ ρ_Φ - s = ρ_Ψ) := by
        intro ⟨h1, h2⟩; linarith
      by_cases h1eq : ρ_Φ + s = ρ_Ψ
      · have h2ne : ρ_Φ - s ≠ ρ_Ψ := fun h2 => hnotboth ⟨h1eq, h2⟩
        have hlt2 := xLog2_strict_midpoint_lt hhb hΨ h2ne
        linarith
      · have hlt1 := xLog2_strict_midpoint_lt hha hΨ h1eq
        linarith
  · intro hσ
    subst hσ
    have hρΦ : 0 ≤ ρ_Φ := by linarith
    have hval : quantumDiscord (bellDiagEq4 ρ_Φ ρ_Ψ 0 0 htr hΦp hΦm (by linarith) (by linarith)) /
        Real.log 2 = 0 := by
      rw [hD, abs_zero, max_eq_left (abs_nonneg _)]
      have hpair : xLog2 (1 + 2 * |ρ_Φ - ρ_Ψ|) + xLog2 (1 - 2 * |ρ_Φ - ρ_Ψ|) =
          xLog2 (4 * ρ_Φ) + xLog2 (4 * ρ_Ψ) := by
        rcases le_total ρ_Ψ ρ_Φ with h | h
        · rw [abs_of_nonneg (by linarith : 0 ≤ ρ_Φ - ρ_Ψ)]
          have e1 : 1 + 2 * (ρ_Φ - ρ_Ψ) = 4 * ρ_Φ := by linarith
          have e2 : 1 - 2 * (ρ_Φ - ρ_Ψ) = 4 * ρ_Ψ := by linarith
          rw [e1, e2]
        · rw [abs_of_nonpos (by linarith : ρ_Φ - ρ_Ψ ≤ 0)]
          have e1 : 1 + 2 * -(ρ_Φ - ρ_Ψ) = 4 * ρ_Ψ := by linarith
          have e2 : 1 - 2 * -(ρ_Φ - ρ_Ψ) = 4 * ρ_Φ := by linarith
          rw [e1, e2, add_comm]
      rw [hpair, xLog2_mul_pos (by norm_num : (0 : ℝ) < 4) hρΦ,
        xLog2_mul_pos (by norm_num : (0 : ℝ) < 4) hΨ, hbitLog2_4]
      ring_nf
      linarith
    exact (div_eq_zero_iff.mp hval).resolve_right hlog2_ne

/-! ## Section 2: Three-qubit standard `|Φ⁺⟩`-protocol quantum teleportation channel -/

/-- Bell-basis vectors `|Φ⁺⟩, |Φ⁻⟩, |Ψ⁺⟩, |Ψ⁻⟩` indexed by `Fin 4`. -/
def bellBra (k : Fin 4) : (Fin 2 × Fin 2) → ℂ :=
  let s : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  match k with
  | ⟨0, _⟩ => fun p => if p = (0, 0) ∨ p = (1, 1) then s else 0
  | ⟨1, _⟩ => fun p => if p = (0, 0) then s else if p = (1, 1) then -s else 0
  | ⟨2, _⟩ => fun p => if p = (0, 1) ∨ p = (1, 0) then s else 0
  | ⟨3, _⟩ => fun p => if p = (0, 1) then s else if p = (1, 0) then -s else 0

/-- Bob's Pauli recovery unitaries `{I, σ_z, σ_x, σ_z σ_x}` for the `|Φ⁺⟩` teleportation protocol. -/
def bellRecovery (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match k with
  | ⟨0, _⟩ => ![![1, 0], ![0, 1]]
  | ⟨1, _⟩ => ![![1, 0], ![0, -1]]
  | ⟨2, _⟩ => ![![0, 1], ![1, 0]]
  | ⟨3, _⟩ => ![![0, 1], ![-1, 0]]

/-- Unnormalized conditional state on Bob's qubit `B` after Alice measures `(C, A)` in Bell
outcome `k` on the product state `ρ_in ⊗ ρ_AB`. -/
def teleportBranch (ρ_AB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ_in : Matrix (Fin 2) (Fin 2) ℂ) (k : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun b b' =>
    ∑ c : Fin 2, ∑ a : Fin 2, ∑ c' : Fin 2, ∑ a' : Fin 2,
      bellBra k (c, a) * ρ_in c c' * ρ_AB (a, b) (a', b') * star (bellBra k (c', a'))

/-- Standard `|Φ⁺⟩`-protocol quantum teleportation channel `ρ_in ↦ ∑_{k=0}^3 U_k ρ_{B|k} U_k†`
using an arbitrary two-qubit resource state `ρ_AB`. -/
def teleportChannel (ρ_AB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ_in : Matrix (Fin 2) (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ∑ k : Fin 4, bellRecovery k * teleportBranch ρ_AB ρ_in k * (bellRecovery k)ᴴ

/-- Pure qubit ket vector `|ψ⟩ = α|0⟩ + β|1⟩`. -/
def qubitKet (α β : ℂ) : Fin 2 → ℂ := ![α, β]

/-- Pure qubit projector `|ψ⟩⟨ψ|`. -/
def qubitProj (α β : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of fun i j => qubitKet α β i * star (qubitKet α β j)

/-- Teleportation fidelity `F²(|ψ⟩) = ⟨ψ| ρ_t |ψ⟩` for `|ψ⟩ = α|0⟩ + β|1⟩`. -/
def teleportFidelity (ρ_AB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ) (α β : ℂ) : ℝ :=
  (∑ i : Fin 2, ∑ j : Fin 2,
    star (qubitKet α β i) * teleportChannel ρ_AB (qubitProj α β) i j * qubitKet α β j).re

private lemma invSqrt2_sq : (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by
  norm_cast
  rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma invSqrt2_cplx_mul :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  rw [← sq, inv_pow, ← Complex.ofReal_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num

private lemma invSqrt2_cplx_sq : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2 = 1 / 2 := by
  rw [sq]; exact invSqrt2_cplx_mul

private lemma invSqrt2_cplx_pow4 : (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = 1 / 4 := by
  calc
    (((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 4 = ((((Real.sqrt 2 : ℝ) : ℂ)⁻¹) ^ 2) ^ 2 := by ring
    _ = (1 / 2 : ℂ) ^ 2 := by rw [invSqrt2_cplx_sq]
    _ = 1 / 4 := by norm_num

private lemma teleportBranch_entry (ρ_AB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ_in : Matrix (Fin 2) (Fin 2) ℂ) (b b' : Fin 2) :
    teleportBranch ρ_AB ρ_in 0 b b' =
      (1 / 2 : ℂ) * (ρ_in 0 0 * ρ_AB (0, b) (0, b') + ρ_in 0 1 * ρ_AB (0, b) (1, b') +
        ρ_in 1 0 * ρ_AB (1, b) (0, b') + ρ_in 1 1 * ρ_AB (1, b) (1, b')) ∧
    teleportBranch ρ_AB ρ_in 1 b b' =
      (1 / 2 : ℂ) * (ρ_in 0 0 * ρ_AB (0, b) (0, b') - ρ_in 0 1 * ρ_AB (0, b) (1, b') -
        ρ_in 1 0 * ρ_AB (1, b) (0, b') + ρ_in 1 1 * ρ_AB (1, b) (1, b')) ∧
    teleportBranch ρ_AB ρ_in 2 b b' =
      (1 / 2 : ℂ) * (ρ_in 0 0 * ρ_AB (1, b) (1, b') + ρ_in 0 1 * ρ_AB (1, b) (0, b') +
        ρ_in 1 0 * ρ_AB (0, b) (1, b') + ρ_in 1 1 * ρ_AB (0, b) (0, b')) ∧
    teleportBranch ρ_AB ρ_in 3 b b' =
      (1 / 2 : ℂ) * (ρ_in 0 0 * ρ_AB (1, b) (1, b') - ρ_in 0 1 * ρ_AB (1, b) (0, b') -
        ρ_in 1 0 * ρ_AB (0, b) (1, b') + ρ_in 1 1 * ρ_AB (0, b) (0, b')) := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;>
  · simp [teleportBranch, bellBra, Fin.sum_univ_two]
    ring_nf
    rw [invSqrt2_cplx_sq]
    ring

/-- Trace preservation of the standard `|Φ⁺⟩` teleportation channel:
`Tr(T_{ρ_AB}(ρ_in)) = Tr(ρ_AB) · Tr(ρ_in)`. -/
theorem teleportChannel_trace (ρ_AB : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ)
    (ρ_in : Matrix (Fin 2) (Fin 2) ℂ) :
    (teleportChannel ρ_AB ρ_in).trace = ρ_AB.trace * ρ_in.trace := by
  simp only [teleportChannel, Matrix.trace, Matrix.diag, Fin.sum_univ_four, Fin.sum_univ_two,
    Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, bellRecovery,
    Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
    Fintype.sum_prod_type, star_zero, star_one, star_neg, zero_mul, mul_zero,
    one_mul, mul_one, neg_mul, mul_neg, add_zero, zero_add]
  have h00 := teleportBranch_entry ρ_AB ρ_in 0 0
  have h11 := teleportBranch_entry ρ_AB ρ_in 1 1
  rw [h00.1, h00.2.1, h00.2.2.1, h00.2.2.2, h11.1, h11.2.1, h11.2.2.1, h11.2.2.2]
  ring

/-- **Generalization of Eq. (8)** to arbitrary Bell-diagonal states Eq. (4) (with arbitrary `σ_Ψ`):
exact `2 × 2` output matrix `ρ_t` for any pure input `|ψ⟩ = α|0⟩ + β|1⟩`. -/
theorem teleportChannel_bellDiagEq4 (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ) (α β : ℂ) :
    teleportChannel (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) (qubitProj α β) =
      ![![2 * (ρ_Φ : ℂ) * (α * star α) + 2 * (ρ_Ψ : ℂ) * (β * star β),
          2 * (σ_Φ : ℂ) * (α * star β) + 2 * (σ_Ψ : ℂ) * (star α * β)],
        ![2 * (σ_Φ : ℂ) * (star α * β) + 2 * (σ_Ψ : ℂ) * (α * star β),
          2 * (ρ_Ψ : ℂ) * (α * star α) + 2 * (ρ_Φ : ℂ) * (β * star β)]] := by
  have h00 := teleportBranch_entry (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) (qubitProj α β) 0 0
  have h01 := teleportBranch_entry (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) (qubitProj α β) 0 1
  have h10 := teleportBranch_entry (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) (qubitProj α β) 1 0
  have h11 := teleportBranch_entry (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) (qubitProj α β) 1 1
  ext i j
  fin_cases i <;> fin_cases j <;>
  · simp only [Fin.zero_eta, Fin.mk_one, teleportChannel, Fin.sum_univ_four, Fin.sum_univ_two,
      Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, bellRecovery, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      star_zero, star_one, star_neg, zero_mul, mul_zero, one_mul, mul_one,
      neg_mul, mul_neg, add_zero, zero_add]
    simp only [h00.1, h00.2.1, h00.2.2.1, h00.2.2.2,
      h01.1, h01.2.1, h01.2.2.1, h01.2.2.2,
      h10.1, h10.2.1, h10.2.2.1, h10.2.2.2,
      h11.1, h11.2.1, h11.2.2.1, h11.2.2.2]
    simp [xStateMat, qubitProj, qubitKet]
    ring

/-- **Eq. (8)**: Exact teleported output state `ρ_t` when `σ_Ψ = 0`. -/
theorem teleportChannel_bellDiagEq4_eq8 (ρ_Φ ρ_Ψ σ_Φ : ℝ) (α β : ℂ) :
    teleportChannel (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ 0) (qubitProj α β) =
      ![![2 * (ρ_Φ : ℂ) * (α * star α) + 2 * (ρ_Ψ : ℂ) * (β * star β),
          2 * (σ_Φ : ℂ) * (α * star β)],
        ![2 * (σ_Φ : ℂ) * (star α * β),
          2 * (ρ_Ψ : ℂ) * (α * star α) + 2 * (ρ_Φ : ℂ) * (β * star β)]] := by
  rw [teleportChannel_bellDiagEq4]
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- Bloch coordinates `(x, y, z)` of a pure qubit ket `|ψ⟩ = α|0⟩ + β|1⟩`. -/
def blochX (α β : ℂ) : ℝ := 2 * (α * star β).re
def blochY (α β : ℂ) : ℝ := 2 * (star α * β).im
def blochZ (α β : ℂ) : ℝ := Complex.normSq α - Complex.normSq β

/-- Unit Bloch-sphere normalization `x² + y² + z² = 1` for `‖α‖² + ‖β‖² = 1`. -/
theorem bloch_norm_sq {α β : ℂ} (hnorm : Complex.normSq α + Complex.normSq β = 1) :
    (blochX α β) ^ 2 + (blochY α β) ^ 2 + (blochZ α β) ^ 2 = 1 := by
  unfold blochX blochY blochZ
  have hxy : (α * star β).re ^ 2 + (star α * β).im ^ 2 =
      Complex.normSq α * Complex.normSq β := by
    simp only [Complex.normSq_apply, Complex.mul_re, Complex.mul_im,
      Complex.star_def, Complex.conj_re, Complex.conj_im]
    ring
  calc
    (2 * (α * star β).re) ^ 2 + (2 * (star α * β).im) ^ 2 +
        (Complex.normSq α - Complex.normSq β) ^ 2
        = 4 * ((α * star β).re ^ 2 + (star α * β).im ^ 2) +
          (Complex.normSq α - Complex.normSq β) ^ 2 := by ring
    _ = 4 * (Complex.normSq α * Complex.normSq β) +
          (Complex.normSq α - Complex.normSq β) ^ 2 := by rw [hxy]
    _ = (Complex.normSq α + Complex.normSq β) ^ 2 := by ring
    _ = 1 := by rw [hnorm]; norm_num

/-- **General Bloch-sphere teleportation fidelity** for any Bell-diagonal state Eq. (4)
(with `2(ρ_Φ + ρ_Ψ) = 1` and `Δ = ρ_Φ - ρ_Ψ`):
`F²(x, y, z) = 1/2 + (σ_Φ + σ_Ψ) x² + (σ_Φ - σ_Ψ) y² + Δ z²`. -/
theorem teleportFidelity_bellDiagEq4_bloch (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1) {α β : ℂ}
    (hnorm : Complex.normSq α + Complex.normSq β = 1) :
    teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) α β =
      1 / 2 + (σ_Φ + σ_Ψ) * (blochX α β) ^ 2 +
        (σ_Φ - σ_Ψ) * (blochY α β) ^ 2 + (ρ_Φ - ρ_Ψ) * (blochZ α β) ^ 2 := by
  unfold teleportFidelity
  rw [teleportChannel_bellDiagEq4]
  simp only [Fin.sum_univ_two, Fin.isValue, qubitKet, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, blochX, blochY, blochZ]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.star_def, Complex.conj_re, Complex.conj_im, Complex.normSq_apply,
    Complex.re_ofNat, Complex.im_ofNat]
  have h1 : α.re * α.re + α.im * α.im + (β.re * β.re + β.im * β.im) = 1 := by
    simpa [Complex.normSq_apply] using hnorm
  have h1sq : (α.re * α.re + α.im * α.im + (β.re * β.re + β.im * β.im)) ^ 2 = 1 := by
    rw [h1]; norm_num
  linear_combination (ρ_Φ + ρ_Ψ) * h1sq + (1 / 2 : ℝ) * htr

/-- **Eq. (9)**: Exact teleportation fidelity for `σ_Ψ = 0`:
`F²(|ψ⟩) = 2 ρ_Φ - 4 (Δ - σ_Φ) |α|² (1 - |α|²)`. -/
theorem teleportFidelity_bellDiagEq4_eq9 (ρ_Φ ρ_Ψ σ_Φ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1) {α β : ℂ}
    (hnorm : Complex.normSq α + Complex.normSq β = 1) :
    teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ 0) α β =
      2 * ρ_Φ - 4 * ((ρ_Φ - ρ_Ψ) - σ_Φ) * Complex.normSq α * (1 - Complex.normSq α) := by
  rw [teleportFidelity_bellDiagEq4_bloch ρ_Φ ρ_Ψ σ_Φ 0 htr hnorm]
  have hb := bloch_norm_sq hnorm
  have hz : blochZ α β = 2 * Complex.normSq α - 1 := by
    unfold blochZ; linarith
  linear_combination σ_Φ * hb + ((ρ_Φ - ρ_Ψ) - σ_Φ) * (blochZ α β + 2 * Complex.normSq α - 1) * hz -
    (1 / 2 : ℝ) * htr

/-- Standard spherical-coordinate parameterization `|ψ(θ, φ)⟩ = cos(θ/2)|0⟩ + e^{iφ} sin(θ/2)|1⟩`. -/
def blochKetAlpha (θ : ℝ) : ℂ := Real.cos (θ / 2)
def blochKetBeta (θ φ : ℝ) : ℂ := Real.sin (θ / 2) * Complex.exp ((φ : ℂ) * Complex.I)

private lemma normSq_exp_mul_I (φ : ℝ) :
    Complex.normSq (Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_mul_I, Complex.normSq_apply]
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im,
    Complex.cos_ofReal_re, Complex.cos_ofReal_im, Complex.sin_ofReal_re, Complex.sin_ofReal_im,
    Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, zero_add, sub_zero]
  rw [← sq, ← sq, Real.cos_sq_add_sin_sq]

theorem blochKet_normSq (θ φ : ℝ) :
    Complex.normSq (blochKetAlpha θ) + Complex.normSq (blochKetBeta θ φ) = 1 := by
  unfold blochKetAlpha blochKetBeta
  rw [Complex.normSq_ofReal, map_mul, Complex.normSq_ofReal, normSq_exp_mul_I]
  rw [mul_one, ← sq, ← sq, Real.cos_sq_add_sin_sq]

theorem blochKet_coords (θ φ : ℝ) :
    blochX (blochKetAlpha θ) (blochKetBeta θ φ) = Real.sin θ * Real.cos φ ∧
    blochY (blochKetAlpha θ) (blochKetBeta θ φ) = Real.sin θ * Real.sin φ ∧
    blochZ (blochKetAlpha θ) (blochKetBeta θ φ) = Real.cos θ := by
  unfold blochX blochY blochZ blochKetAlpha blochKetBeta
  have hsin : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  have hcos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have := Real.cos_two_mul' (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    exact this.symm
  refine ⟨?_, ?_, ?_⟩
  · rw [Complex.exp_mul_I, Complex.star_def, map_mul, Complex.conj_ofReal, map_add, map_mul,
      Complex.conj_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal,
      Complex.conj_ofReal]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
      Complex.I_re, Complex.I_im, zero_mul, add_zero, zero_add, sub_zero, neg_zero]
    linear_combination Real.cos φ * hsin
  · rw [Complex.exp_mul_I, Complex.star_def, Complex.conj_ofReal,
      ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp only [Complex.mul_re, Complex.mul_im, Complex.add_re, Complex.add_im,
      Complex.ofReal_re, Complex.ofReal_im, Complex.I_re, Complex.I_im,
      mul_zero, zero_mul, mul_one, add_zero, zero_add, sub_zero]
    linear_combination Real.sin φ * hsin
  · rw [Complex.normSq_ofReal, map_mul, Complex.normSq_ofReal, normSq_exp_mul_I,
      mul_one, ← sq, ← sq]
    exact hcos

/-- **Eq. (10)**: Exact Haar / Bloch-sphere average teleportation fidelity
`(1 / (4π)) ∫₀^π ∫₀^{2π} F²(θ, φ) sin θ dφ dθ = 2 ρ_Φ - (2/3)(Δ - σ_Φ) = 1/2 + (1/3)Δ + (2/3)σ_Φ`
(holds for arbitrary `σ_Ψ` as the `σ_Ψ(x² - y²)` term integrates to zero), together with
the exact classical threshold `F_av² > 2/3 ↔ Δ + 2 σ_Φ > 1/2 ↔ ρ_Φ + σ_Φ > 1/2`. -/
theorem teleportFidelity_bellDiagEq4_avg_eq10 (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1) :
    (1 / (4 * Real.pi)) *
      (∫ θ in (0 : ℝ)..Real.pi,
        (∫ φ in (0 : ℝ)..(2 * Real.pi),
          teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ)
            (blochKetAlpha θ) (blochKetBeta θ φ)) * Real.sin θ) =
      2 * ρ_Φ - (2 / 3) * ((ρ_Φ - ρ_Ψ) - σ_Φ) ∧
    (2 * ρ_Φ - (2 / 3) * ((ρ_Φ - ρ_Ψ) - σ_Φ) > 2 / 3 ↔
      (ρ_Φ - ρ_Ψ) + 2 * σ_Φ > 1 / 2) ∧
    (2 * ρ_Φ - (2 / 3) * ((ρ_Φ - ρ_Ψ) - σ_Φ) > 2 / 3 ↔ ρ_Φ + σ_Φ > 1 / 2) := by
  have hpi : Real.pi ≠ 0 := ne_of_gt Real.pi_pos
  have hinner : ∀ θ : ℝ,
      (∫ φ in (0 : ℝ)..(2 * Real.pi),
        teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ)
          (blochKetAlpha θ) (blochKetBeta θ φ)) =
        2 * Real.pi * (1 / 2 + σ_Φ * Real.sin θ ^ 2 + (ρ_Φ - ρ_Ψ) * Real.cos θ ^ 2) := by
    intro θ
    have hfun : (fun φ => teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ)
        (blochKetAlpha θ) (blochKetBeta θ φ)) =
        (fun φ => (1 / 2 + σ_Φ * Real.sin θ ^ 2 + (ρ_Φ - ρ_Ψ) * Real.cos θ ^ 2) +
          (σ_Ψ * Real.sin θ ^ 2) * Real.cos (2 * φ)) := by
      ext φ
      rw [teleportFidelity_bellDiagEq4_bloch ρ_Φ ρ_Ψ σ_Φ σ_Ψ htr (blochKet_normSq θ φ)]
      rcases blochKet_coords θ φ with ⟨hx, hy, hz⟩
      rw [hx, hy, hz]
      have h1 : Real.cos φ ^ 2 + Real.sin φ ^ 2 = 1 := Real.cos_sq_add_sin_sq φ
      have h2 : Real.cos φ ^ 2 - Real.sin φ ^ 2 = Real.cos (2 * φ) := (Real.cos_two_mul' φ).symm
      linear_combination σ_Φ * Real.sin θ ^ 2 * h1 + σ_Ψ * Real.sin θ ^ 2 * h2
    rw [hfun, intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    have hcos2 : ∫ φ in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * φ) = 0 := by
      have hderiv : ∀ φ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
          HasDerivAt (fun x => Real.sin (2 * x) / 2) (Real.cos (2 * φ)) φ := by
        intro φ _
        have h1 : HasDerivAt (fun x : ℝ => 2 * x) 2 φ := by
          simpa using (hasDerivAt_id φ).const_mul (2 : ℝ)
        have h := ((Real.hasDerivAt_sin (2 * φ)).comp φ h1).div_const 2
        have heq : (fun x : ℝ => (Real.sin ∘ fun y : ℝ => 2 * y) x / 2) =
            (fun x : ℝ => Real.sin (2 * x) / 2) := rfl
        rw [heq] at h
        convert h using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      have h4pi : Real.sin (2 * (2 * Real.pi)) = 0 := by
        rw [show 2 * (2 * Real.pi) = (4 : ℕ) * Real.pi by push_cast; ring]
        exact Real.sin_nat_mul_pi 4
      simp [h4pi]
    rw [intervalIntegral.integral_const_mul, hcos2, mul_zero, add_zero]
  simp_rw [hinner]
  have houter :
      (∫ θ in (0 : ℝ)..Real.pi,
        2 * Real.pi * (1 / 2 + σ_Φ * Real.sin θ ^ 2 + (ρ_Φ - ρ_Ψ) * Real.cos θ ^ 2) *
          Real.sin θ) =
        2 * Real.pi * (1 + (4 / 3) * σ_Φ + (2 / 3) * (ρ_Φ - ρ_Ψ)) := by
    have hpull : (fun θ => 2 * Real.pi *
        (1 / 2 + σ_Φ * Real.sin θ ^ 2 + (ρ_Φ - ρ_Ψ) * Real.cos θ ^ 2) * Real.sin θ) =
        (fun θ => (2 * Real.pi) *
          ((1 / 2 + σ_Φ) * Real.sin θ + ((ρ_Φ - ρ_Ψ) - σ_Φ) * (Real.cos θ ^ 2 * Real.sin θ))) := by
      ext θ
      have hsc : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
      linear_combination 2 * Real.pi * σ_Φ * Real.sin θ * hsc
    rw [hpull, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_add
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    have hsin_int : ∫ θ in (0 : ℝ)..Real.pi, Real.sin θ = 2 := by
      rw [integral_sin]; simp; norm_num
    have hcos2sin_int : ∫ θ in (0 : ℝ)..Real.pi, Real.cos θ ^ 2 * Real.sin θ = 2 / 3 := by
      have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) Real.pi,
          HasDerivAt (fun x => -(Real.cos x ^ 3) / 3) (Real.cos θ ^ 2 * Real.sin θ) θ := by
        intro θ _
        have h := (((Real.hasDerivAt_cos θ).pow 3).neg).div_const 3
        convert h using 1; ring
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
        (Continuous.intervalIntegrable (by fun_prop) _ _)]
      simp; norm_num
    rw [hsin_int, hcos2sin_int]
    ring
  refine ⟨?_, ?_, ?_⟩
  · rw [houter]
    field_simp [hpi]
    linarith
  · constructor <;> intro h <;> linarith
  · constructor <;> intro h <;> linarith

/-- Canonical Pauli eigenstates: poles `|0⟩, |1⟩` and equator states `|+⟩, |-⟩, |+i⟩, |-i⟩`. -/
def ket0A : ℂ := 1
def ket0B : ℂ := 0
def ket1A : ℂ := 0
def ket1B : ℂ := 1
def ketPlusA : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
def ketPlusB : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
def ketMinusA : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
def ketMinusB : ℂ := -(((Real.sqrt 2)⁻¹ : ℝ) : ℂ)
def ketPlusIA : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
def ketPlusIB : ℂ := (((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I
def ketMinusIA : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
def ketMinusIB : ℂ := -((((Real.sqrt 2)⁻¹ : ℝ) : ℂ) * Complex.I)

/-- Exact teleportation fidelities on all six Pauli eigenstates for an arbitrary Bell-diagonal
state Eq. (4). -/
theorem teleportFidelity_bellDiagEq4_pauliAxes (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1) :
    teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ket0A ket0B = 1 / 2 + (ρ_Φ - ρ_Ψ) ∧
    teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ket1A ket1B = 1 / 2 + (ρ_Φ - ρ_Ψ) ∧
    teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ketPlusA ketPlusB = 1 / 2 + σ_Φ + σ_Ψ ∧
    teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ketMinusA ketMinusB = 1 / 2 + σ_Φ + σ_Ψ ∧
    teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ketPlusIA ketPlusIB = 1 / 2 + σ_Φ - σ_Ψ ∧
    teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ketMinusIA ketMinusIB = 1 / 2 + σ_Φ - σ_Ψ := by
  have hs2 : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h0 : Complex.normSq ket0A + Complex.normSq ket0B = 1 := by simp [ket0A, ket0B]
  have h1 : Complex.normSq ket1A + Complex.normSq ket1B = 1 := by simp [ket1A, ket1B]
  have hp : Complex.normSq ketPlusA + Complex.normSq ketPlusB = 1 := by
    simp only [ketPlusA, ketPlusB, Complex.normSq_ofReal, hs2]; norm_num
  have hm : Complex.normSq ketMinusA + Complex.normSq ketMinusB = 1 := by
    simp only [ketMinusA, ketMinusB, Complex.normSq_neg, Complex.normSq_ofReal, hs2]; norm_num
  have hpi : Complex.normSq ketPlusIA + Complex.normSq ketPlusIB = 1 := by
    simp only [ketPlusIA, ketPlusIB, map_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one,
      hs2]; norm_num
  have hmi : Complex.normSq ketMinusIA + Complex.normSq ketMinusIB = 1 := by
    simp only [ketMinusIA, ketMinusIB, Complex.normSq_neg, map_mul, Complex.normSq_ofReal,
      Complex.normSq_I, mul_one, hs2]; norm_num
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [teleportFidelity_bellDiagEq4_bloch _ _ _ _ htr h0]
    simp [blochX, blochY, blochZ, ket0A, ket0B]
  · rw [teleportFidelity_bellDiagEq4_bloch _ _ _ _ htr h1]
    simp [blochX, blochY, blochZ, ket1A, ket1B]
  · rw [teleportFidelity_bellDiagEq4_bloch _ _ _ _ htr hp]
    unfold blochX blochY blochZ ketPlusA ketPlusB
    simp only [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul,
      Complex.ofReal_re, Complex.ofReal_im, Complex.normSq_ofReal, hs2]
    ring
  · rw [teleportFidelity_bellDiagEq4_bloch _ _ _ _ htr hm]
    unfold blochX blochY blochZ ketMinusA ketMinusB
    simp only [Complex.star_def, map_neg, Complex.conj_ofReal, mul_neg,
      ← Complex.ofReal_mul, Complex.neg_re, Complex.neg_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.normSq_neg, Complex.normSq_ofReal, hs2]
    ring
  · rw [teleportFidelity_bellDiagEq4_bloch _ _ _ _ htr hpi]
    unfold blochX blochY blochZ ketPlusIA ketPlusIB
    simp only [Complex.star_def, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, ← mul_assoc, ← Complex.ofReal_mul, hs2, Complex.normSq_ofReal,
      Complex.normSq_I, mul_one]
    simp only [Complex.neg_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero, neg_zero]
    ring
  · rw [teleportFidelity_bellDiagEq4_bloch _ _ _ _ htr hmi]
    unfold blochX blochY blochZ ketMinusIA ketMinusIB
    simp only [Complex.star_def, map_neg, map_mul, Complex.conj_ofReal, Complex.conj_I,
      mul_neg, neg_neg, ← mul_assoc, ← Complex.ofReal_mul, hs2, Complex.normSq_neg,
      Complex.normSq_ofReal, Complex.normSq_I, mul_one]
    simp only [Complex.neg_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im, mul_zero, mul_one, add_zero, sub_zero]
    ring

/-- **Sec. III Extremal Fidelities for `σ_Ψ = 0` (p. 3)**:
For any `σ_Ψ = 0` Bell-diagonal state Eq. (4):
- Every pure qubit state satisfies `1/2 + min(Δ, σ_Φ) ≤ F²(|ψ⟩) ≤ 1/2 + max(Δ, σ_Φ)`;
- Poles `|0⟩, |1⟩` attain `1/2 + Δ` and equator states attain `1/2 + σ_Φ`;
- At `Δ = σ_Φ`, `F²(|ψ⟩) = 1/2 + Δ` is state-independent and exceeds `2/3` iff `Δ > 1/6`;
- On the zero-discord line `σ_Φ = 0` (with `Δ ≥ 0`), `F_min² = 1/2`. -/
theorem teleportFidelity_sigmaPsiZero_extrema (ρ_Φ ρ_Ψ σ_Φ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1) :
    (∀ α β : ℂ, Complex.normSq α + Complex.normSq β = 1 →
      1 / 2 + min (ρ_Φ - ρ_Ψ) σ_Φ ≤
        teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ 0) α β ∧
      teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ 0) α β ≤
        1 / 2 + max (ρ_Φ - ρ_Ψ) σ_Φ) ∧
    (ρ_Φ - ρ_Ψ = σ_Φ →
      (∀ α β : ℂ, Complex.normSq α + Complex.normSq β = 1 →
        teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ 0) α β = 1 / 2 + (ρ_Φ - ρ_Ψ)) ∧
      (1 / 2 + (ρ_Φ - ρ_Ψ) > 2 / 3 ↔ ρ_Φ - ρ_Ψ > 1 / 6)) ∧
    (0 ≤ ρ_Φ - ρ_Ψ → σ_Φ = 0 → 1 / 2 + min (ρ_Φ - ρ_Ψ) σ_Φ = 1 / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · intro α β hnorm
    rw [teleportFidelity_bellDiagEq4_bloch ρ_Φ ρ_Ψ σ_Φ 0 htr hnorm]
    have hb := bloch_norm_sq hnorm
    have hxy0 : 0 ≤ (blochX α β) ^ 2 + (blochY α β) ^ 2 := by positivity
    have hz0 : 0 ≤ (blochZ α β) ^ 2 := sq_nonneg _
    have hmin1 : min (ρ_Φ - ρ_Ψ) σ_Φ * (blochZ α β) ^ 2 ≤ (ρ_Φ - ρ_Ψ) * (blochZ α β) ^ 2 :=
      mul_le_mul_of_nonneg_right (min_le_left _ _) hz0
    have hmin2 : min (ρ_Φ - ρ_Ψ) σ_Φ * ((blochX α β) ^ 2 + (blochY α β) ^ 2) ≤
        σ_Φ * ((blochX α β) ^ 2 + (blochY α β) ^ 2) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) hxy0
    have hmax1 : (ρ_Φ - ρ_Ψ) * (blochZ α β) ^ 2 ≤ max (ρ_Φ - ρ_Ψ) σ_Φ * (blochZ α β) ^ 2 :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) hz0
    have hmax2 : σ_Φ * ((blochX α β) ^ 2 + (blochY α β) ^ 2) ≤
        max (ρ_Φ - ρ_Ψ) σ_Φ * ((blochX α β) ^ 2 + (blochY α β) ^ 2) :=
      mul_le_mul_of_nonneg_right (le_max_right _ _) hxy0
    have hmin_sum : min (ρ_Φ - ρ_Ψ) σ_Φ *
        ((blochX α β) ^ 2 + (blochY α β) ^ 2 + (blochZ α β) ^ 2) =
        min (ρ_Φ - ρ_Ψ) σ_Φ := by rw [hb, mul_one]
    have hmax_sum : max (ρ_Φ - ρ_Ψ) σ_Φ *
        ((blochX α β) ^ 2 + (blochY α β) ^ 2 + (blochZ α β) ^ 2) =
        max (ρ_Φ - ρ_Ψ) σ_Φ := by rw [hb, mul_one]
    constructor <;> linarith
  · intro heq
    refine ⟨?_, by constructor <;> intro h <;> linarith⟩
    intro α β hnorm
    rw [teleportFidelity_bellDiagEq4_eq9 ρ_Φ ρ_Ψ σ_Φ htr hnorm, heq]
    linarith
  · intro hD hσ
    subst hσ
    rw [min_eq_right hD, add_zero]

/-- **Sec. III Exact Regime Correspondence for `σ_Ψ = 0`, `Δ, σ_Φ ≥ 0`**:
In the `|Φ⁺⟩`-decoherence sector (`σ_Ψ = 0`, `Δ ≥ 0`, `σ_Φ ≥ 0`):
- Classical regime (`|Δ| < |σ_Φ|`): poles `|0⟩, |1⟩` are strictly hardest (`1/2 + Δ`) and
  equator states `|±⟩, |±i⟩` are strictly easiest (`1/2 + σ_Φ`);
- Quantum regime (`|Δ| > |σ_Φ|`): equator states are strictly hardest (`1/2 + σ_Φ`) and
  poles are strictly easiest (`1/2 + Δ`). -/
theorem teleportFidelity_sigmaPsiZero_regime_correspondence (ρ_Φ ρ_Ψ σ_Φ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1) (hD0 : 0 ≤ ρ_Φ - ρ_Ψ) (hσ0 : 0 ≤ σ_Φ) :
    (|ρ_Φ - ρ_Ψ| < |σ_Φ| →
      teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ 0) ket0A ket0B <
        teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ 0) ketPlusA ketPlusB ∧
      1 / 2 + min (ρ_Φ - ρ_Ψ) σ_Φ = 1 / 2 + (ρ_Φ - ρ_Ψ)) ∧
    (|σ_Φ| < |ρ_Φ - ρ_Ψ| →
      teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ 0) ketPlusA ketPlusB <
        teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ 0) ket0A ket0B ∧
      1 / 2 + min (ρ_Φ - ρ_Ψ) σ_Φ = 1 / 2 + σ_Φ) := by
  rcases teleportFidelity_bellDiagEq4_pauliAxes ρ_Φ ρ_Ψ σ_Φ 0 htr with ⟨h0, _, hp, _, _, _⟩
  rw [abs_of_nonneg hD0, abs_of_nonneg hσ0]
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · rw [h0, hp, add_zero, min_eq_left (le_of_lt hlt)]
    exact ⟨by linarith, rfl⟩
  · rw [h0, hp, add_zero, min_eq_right (le_of_lt hlt)]
    exact ⟨by linarith, rfl⟩

/-! ## Section 3: Closest classical states Eq. (11) and Confirmed Erratum `e002` -/

/-- Closest `x`-basis classical state `ρ_x` from Eq. (11):
`ρ_x = (1/4)(I ⊗ I + 2 σ_Φ (σ_x ⊗ σ_x))`. -/
def classicalStateX (σ_Φ : ℝ) (h1 : |σ_Φ| ≤ 1 / 2) : MState (Fin 2 × Fin 2) :=
  bellDiagEq4 (1 / 4) (1 / 4) (σ_Φ / 2) (σ_Φ / 2) (by norm_num)
    (by have := (abs_le.mp h1).1; linarith) (by have := (abs_le.mp h1).2; linarith)
    (by have := (abs_le.mp h1).1; linarith) (by have := (abs_le.mp h1).2; linarith)

/-- Closest `z`-basis classical state `ρ_z` from p. 3 right col (Eq. (11) with `a = z`, `σ_Φ ↦ Δ`):
`ρ_z = (1/4)(I ⊗ I + 2 Δ (σ_z ⊗ σ_z))`. -/
def classicalStateZ (Δ : ℝ) (h1 : |Δ| ≤ 1 / 2) : MState (Fin 2 × Fin 2) :=
  bellDiagEq4 (1 / 4 + Δ / 2) (1 / 4 - Δ / 2) 0 0 (by ring)
    (by have := (abs_le.mp h1).1; linarith) (by have := (abs_le.mp h1).1; linarith)
    (by have := (abs_le.mp h1).2; linarith) (by have := (abs_le.mp h1).2; linarith)

/-- Literal Eq. (11) state for `a = y` (`(1/4 + σ_Φ/2)(|+i,+i⟩⟨+i,+i| + |-i,-i⟩⟨-i,-i|) +
(1/4 - σ_Φ/2)(|+i,-i⟩⟨+i,-i| + |-i,+i⟩⟨-i,+i|)` = `(1/4)(I ⊗ I + 2 σ_Φ (σ_y ⊗ σ_y))`). -/
def printedClassicalStateY (σ_Φ : ℝ) (h1 : |σ_Φ| ≤ 1 / 2) : MState (Fin 2 × Fin 2) :=
  bellDiagEq4 (1 / 4) (1 / 4) (-(σ_Φ / 2)) (σ_Φ / 2) (by norm_num)
    (by have := (abs_le.mp h1).2; linarith) (by have := (abs_le.mp h1).1; linarith)
    (by have := (abs_le.mp h1).1; linarith) (by have := (abs_le.mp h1).2; linarith)

/-- Repaired closest `y`-basis classical state (`s002`), anti-correlated in the `σ_y` basis:
`(1/4 + σ_Φ/2)(|+i,-i⟩⟨+i,-i| + |-i,+i⟩⟨-i,+i|) + (1/4 - σ_Φ/2)(|+i,+i⟩⟨+i,+i| + |-i,-i⟩⟨-i,-i|)`
= `(1/4)(I ⊗ I - 2 σ_Φ (σ_y ⊗ σ_y))`. -/
def repairedClassicalStateY (σ_Φ : ℝ) (h1 : |σ_Φ| ≤ 1 / 2) : MState (Fin 2 × Fin 2) :=
  bellDiagEq4 (1 / 4) (1 / 4) (σ_Φ / 2) (-(σ_Φ / 2)) (by norm_num)
    (by have := (abs_le.mp h1).1; linarith) (by have := (abs_le.mp h1).2; linarith)
    (by have := (abs_le.mp h1).2; linarith) (by have := (abs_le.mp h1).1; linarith)

/-- Equal-population Bell-diagonal states with `ρ_Φ = ρ_Ψ = 1/4` and `|σ_Φ| = |σ_Ψ|`
(single-axis `x`- or `y`-correlated classical states) have zero quantum discord. -/
private lemma single_axis_xy_bellDiag_zero_discord (σ_Φ σ_Ψ : ℝ)
    (hΦp : 0 ≤ 1 / 4 + σ_Φ) (hΦm : 0 ≤ 1 / 4 - σ_Φ)
    (hΨp : 0 ≤ 1 / 4 + σ_Ψ) (hΨm : 0 ≤ 1 / 4 - σ_Ψ)
    (habs : |σ_Φ| = |σ_Ψ|) :
    quantumDiscord (bellDiagEq4 (1 / 4) (1 / 4) σ_Φ σ_Ψ (by norm_num) hΦp hΦm hΨp hΨm) = 0 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlog2_ne : Real.log 2 ≠ 0 := ne_of_gt hlog2_pos
  have hbitLog2_4 : bitLog2 4 = 2 := by
    unfold bitLog2
    rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]
    push_cast; field_simp [hlog2_ne]
  have hD := bellDiagEq4_quantumDiscord_bits (1 / 4) (1 / 4) σ_Φ σ_Ψ (by norm_num) hΦp hΦm hΨp hΨm
  have hval : quantumDiscord (bellDiagEq4 (1 / 4) (1 / 4) σ_Φ σ_Ψ (by norm_num) hΦp hΦm hΨp hΨm) /
      Real.log 2 = 0 := by
    rw [hD]
    set s := |σ_Φ|
    have hsΨ : |σ_Ψ| = s := habs.symm
    have hmax : max |(1 / 4 : ℝ) - 1 / 4| (|σ_Ψ| + |σ_Φ|) = 2 * s := by
      rw [sub_self, abs_zero, hsΨ, max_eq_right (by positivity)]
      ring
    rw [hmax]
    have hpm1 : xLog2 (1 / 4 + σ_Φ) + xLog2 (1 / 4 - σ_Φ) =
        xLog2 (1 / 4 + s) + xLog2 (1 / 4 - s) := by
      rcases le_total 0 σ_Φ with h | h
      · rw [show s = σ_Φ from abs_of_nonneg h]
      · rw [show s = -σ_Φ from abs_of_nonpos h, sub_neg_eq_add, add_comm]; rfl
    have hpm2 : xLog2 (1 / 4 + σ_Ψ) + xLog2 (1 / 4 - σ_Ψ) =
        xLog2 (1 / 4 + s) + xLog2 (1 / 4 - s) := by
      rw [← hsΨ]
      rcases le_total 0 σ_Ψ with h | h
      · rw [abs_of_nonneg h]
      · rw [abs_of_nonpos h, sub_neg_eq_add, add_comm]; rfl
    have h1 : 1 + 2 * (2 * s) = 4 * (1 / 4 + s) := by ring
    have h2 : 1 - 2 * (2 * s) = 4 * (1 / 4 - s) := by ring
    have ha : 0 ≤ 1 / 4 + s := by
      rcases le_total 0 σ_Φ with h | h
      · rw [show s = σ_Φ from abs_of_nonneg h]; exact hΦp
      · rw [show s = -σ_Φ from abs_of_nonpos h]; linarith
    have hb : 0 ≤ 1 / 4 - s := by
      rcases le_total 0 σ_Φ with h | h
      · rw [show s = σ_Φ from abs_of_nonneg h]; exact hΦm
      · rw [show s = -σ_Φ from abs_of_nonpos h]; linarith
    rw [h1, h2,
      xLog2_mul_pos (by norm_num : (0 : ℝ) < 4) ha,
      xLog2_mul_pos (by norm_num : (0 : ℝ) < 4) hb, hbitLog2_4]
    linarith
  exact (div_eq_zero_iff.mp hval).resolve_right hlog2_ne

/-- **Eq. (11) (`a = x` and `a = z`)**: Both `ρ_x` and `ρ_z` are zero-discord classical states
achieving teleportation fidelities `1/2 + σ_Φ` on `|±⟩` and `1/2 + Δ` on `|0⟩, |1⟩`,
respectively. -/
theorem classicalStateX_and_Z_properties {σ_Φ Δ : ℝ} (hσ : |σ_Φ| ≤ 1 / 2) (hΔ : |Δ| ≤ 1 / 2) :
    quantumDiscord (classicalStateX σ_Φ hσ) = 0 ∧
    teleportFidelity (classicalStateX σ_Φ hσ).m ketPlusA ketPlusB = 1 / 2 + σ_Φ ∧
    teleportFidelity (classicalStateX σ_Φ hσ).m ketMinusA ketMinusB = 1 / 2 + σ_Φ ∧
    quantumDiscord (classicalStateZ Δ hΔ) = 0 ∧
    teleportFidelity (classicalStateZ Δ hΔ).m ket0A ket0B = 1 / 2 + Δ ∧
    teleportFidelity (classicalStateZ Δ hΔ).m ket1A ket1B = 1 / 2 + Δ := by
  have hDx : quantumDiscord (classicalStateX σ_Φ hσ) = 0 :=
    single_axis_xy_bellDiag_zero_discord _ _ _ _ _ _ rfl
  have hDz : quantumDiscord (classicalStateZ Δ hΔ) = 0 := by
    unfold classicalStateZ
    exact (bellDiagEq4_sigmaPsiZero_discord_eq_zero_iff (1 / 4 + Δ / 2) (1 / 4 - Δ / 2) 0
      (by ring) (by have := (abs_le.mp hΔ).1; linarith) (by have := (abs_le.mp hΔ).1; linarith)
      (by have := (abs_le.mp hΔ).2; linarith)).mpr rfl
  have hmx : (classicalStateX σ_Φ hσ).m =
      xStateMat (1 / 4) (1 / 4) (1 / 4) (1 / 4) (σ_Φ / 2) (σ_Φ / 2) :=
    bellDiagEq4_m _ _ _ _ _ _ _ _ _
  have hmz : (classicalStateZ Δ hΔ).m =
      xStateMat (1 / 4 + Δ / 2) (1 / 4 - Δ / 2) (1 / 4 - Δ / 2) (1 / 4 + Δ / 2) 0 0 :=
    bellDiagEq4_m _ _ _ _ _ _ _ _ _
  rcases teleportFidelity_bellDiagEq4_pauliAxes (1 / 4) (1 / 4) (σ_Φ / 2) (σ_Φ / 2)
    (by norm_num) with ⟨_, _, hxp, hxm, _, _⟩
  rcases teleportFidelity_bellDiagEq4_pauliAxes (1 / 4 + Δ / 2) (1 / 4 - Δ / 2) 0 0
    (by ring) with ⟨hz0, hz1, _, _, _, _⟩
  rw [hmx, hmz]
  refine ⟨hDx, ?_, ?_, hDz, ?_, ?_⟩
  · rw [hxp]; ring
  · rw [hxm]; ring
  · rw [hz0]; ring
  · rw [hz1]; ring

/-- Matrix verification that `printedClassicalStateY` is literally Eq. (11) for `a = y`
(`|y⟩ = |+i⟩`, `|ȳ⟩ = |-i⟩`), whereas `repairedClassicalStateY` swaps the correlated and
anti-correlated weights. -/
theorem printedClassicalStateY_eq11_matrix (σ_Φ : ℝ) (hσ : |σ_Φ| ≤ 1 / 2) :
    (printedClassicalStateY σ_Φ hσ).m =
      ((1 / 4 + σ_Φ / 2 : ℝ) : ℂ) •
        (qubitProj ketPlusIA ketPlusIB ⊗ₖ qubitProj ketPlusIA ketPlusIB +
          qubitProj ketMinusIA ketMinusIB ⊗ₖ qubitProj ketMinusIA ketMinusIB) +
      ((1 / 4 - σ_Φ / 2 : ℝ) : ℂ) •
        (qubitProj ketPlusIA ketPlusIB ⊗ₖ qubitProj ketMinusIA ketMinusIB +
          qubitProj ketMinusIA ketMinusIB ⊗ₖ qubitProj ketPlusIA ketPlusIB) := by
  rw [printedClassicalStateY, bellDiagEq4_m]
  ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
  fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
  · simp [xStateMat, qubitProj, qubitKet, ketPlusIA, ketPlusIB, ketMinusIA, ketMinusIB,
      invSqrt2_cplx_mul]
    try (
      ring_nf
      (try rw [invSqrt2_cplx_pow4])
      (try rw [invSqrt2_cplx_sq])
      (try rw [show (Complex.I : ℂ) ^ 4 = 1 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num])
      (try rw [Complex.I_sq])
      try ring)

/-- **Confirmed Erratum `e002` (Sec. III, Eq. (11) for `a = y`, p. 3 right col)**:
Because `|Φ⁺⟩ = (|+i,-i⟩ + |-i,+i⟩)/√2` is anti-correlated in the `σ_y` basis
(`Tr(ρ_AB (σ_y ⊗ σ_y)) = -2 σ_Φ`), Eq. (11)'s correlated state `ρ_y = printedClassicalStateY σ_Φ`
teleports `|+i⟩, |-i⟩` with fidelity `1/2 - σ_Φ` (strictly `< 1/2 + σ_Φ` whenever `σ_Φ > 0`,
and `0` instead of `1` at `σ_Φ = 1/2`), and has zero Hilbert-Schmidt overlap with `|Φ⁺⟩`
(`Tr(|Φ⁺⟩⟨Φ⁺| ρ_y) = 0`, hence orthogonal to `|Φ⁺⟩` and not a closest classical state). -/
theorem erratum_eq11_rho_y_wrong_correlation {σ_Φ : ℝ} (hσ : |σ_Φ| ≤ 1 / 2) :
    teleportFidelity (printedClassicalStateY σ_Φ hσ).m ketPlusIA ketPlusIB = 1 / 2 - σ_Φ ∧
    teleportFidelity (printedClassicalStateY σ_Φ hσ).m ketMinusIA ketMinusIB = 1 / 2 - σ_Φ ∧
    (0 < σ_Φ → teleportFidelity (printedClassicalStateY σ_Φ hσ).m ketPlusIA ketPlusIB < 1 / 2 + σ_Φ) ∧
    (bellPhiPlusState.m * (printedClassicalStateY (1 / 2) (by norm_num)).m).trace = 0 := by
  have hmy : (printedClassicalStateY σ_Φ hσ).m =
      xStateMat (1 / 4) (1 / 4) (1 / 4) (1 / 4) (-(σ_Φ / 2)) (σ_Φ / 2) :=
    bellDiagEq4_m _ _ _ _ _ _ _ _ _
  rcases teleportFidelity_bellDiagEq4_pauliAxes (1 / 4) (1 / 4) (-(σ_Φ / 2)) (σ_Φ / 2)
    (by norm_num) with ⟨_, _, _, _, hyp, hym⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hmy, hyp]; ring
  · rw [hmy, hym]; ring
  · intro hpos; rw [hmy, hyp]; linarith
  · rw [bellPhiPlusState, bellDiagEq4_m, printedClassicalStateY, bellDiagEq4_m]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, xStateMat]
    norm_num

/-- **Repaired Eq. (11) for `a = y` (`s002`)**:
The anti-correlated `y`-basis state `repairedClassicalStateY σ_Φ` has zero discord, matches
the anti-correlated Pauli-`y` decomposition, teleports `|+i⟩, |-i⟩` with exact fidelity
`1/2 + σ_Φ`, and shares the exact overlap `1/2` with `|Φ⁺⟩` as `ρ_x(1/2)` and `ρ_z(1/2)`. -/
theorem repairedClassicalStateY_properties {σ_Φ : ℝ} (hσ : |σ_Φ| ≤ 1 / 2) :
    (repairedClassicalStateY σ_Φ hσ).m =
      ((1 / 4 + σ_Φ / 2 : ℝ) : ℂ) •
        (qubitProj ketPlusIA ketPlusIB ⊗ₖ qubitProj ketMinusIA ketMinusIB +
          qubitProj ketMinusIA ketMinusIB ⊗ₖ qubitProj ketPlusIA ketPlusIB) +
      ((1 / 4 - σ_Φ / 2 : ℝ) : ℂ) •
        (qubitProj ketPlusIA ketPlusIB ⊗ₖ qubitProj ketPlusIA ketPlusIB +
          qubitProj ketMinusIA ketMinusIB ⊗ₖ qubitProj ketMinusIA ketMinusIB) ∧
    quantumDiscord (repairedClassicalStateY σ_Φ hσ) = 0 ∧
    teleportFidelity (repairedClassicalStateY σ_Φ hσ).m ketPlusIA ketPlusIB = 1 / 2 + σ_Φ ∧
    teleportFidelity (repairedClassicalStateY σ_Φ hσ).m ketMinusIA ketMinusIB = 1 / 2 + σ_Φ ∧
    (bellPhiPlusState.m * (repairedClassicalStateY (1 / 2) (by norm_num)).m).trace = 1 / 2 := by
  have hmy : (repairedClassicalStateY σ_Φ hσ).m =
      xStateMat (1 / 4) (1 / 4) (1 / 4) (1 / 4) (σ_Φ / 2) (-(σ_Φ / 2)) :=
    bellDiagEq4_m _ _ _ _ _ _ _ _ _
  have hDy : quantumDiscord (repairedClassicalStateY σ_Φ hσ) = 0 :=
    single_axis_xy_bellDiag_zero_discord _ _ _ _ _ _ (by simp [abs_neg])
  rcases teleportFidelity_bellDiagEq4_pauliAxes (1 / 4) (1 / 4) (σ_Φ / 2) (-(σ_Φ / 2))
    (by norm_num) with ⟨_, _, _, _, hyp, hym⟩
  refine ⟨?_, hDy, ?_, ?_, ?_⟩
  · rw [hmy]
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    fin_cases i₁ <;> fin_cases i₂ <;> fin_cases j₁ <;> fin_cases j₂ <;>
    · simp [xStateMat, qubitProj, qubitKet, ketPlusIA, ketPlusIB, ketMinusIA, ketMinusIB,
        invSqrt2_cplx_mul]
      try (
        ring_nf
        (try rw [invSqrt2_cplx_pow4])
        (try rw [invSqrt2_cplx_sq])
        (try rw [show (Complex.I : ℂ) ^ 4 = 1 by
          rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Complex.I_sq]; norm_num])
        (try rw [Complex.I_sq])
        try ring)
  · rw [hmy, hyp]; ring
  · rw [hmy, hym]; ring
  · rw [bellPhiPlusState, bellDiagEq4_m, repairedClassicalStateY, bellDiagEq4_m]
    simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
      Fin.sum_univ_two, xStateMat]
    norm_num

/-! ## Section 4: General `σ_Ψ ≠ 0` Bell-diagonal teleportation, Confirmed Erratum `e003`, & Repair `s003` -/

/-- Exact Bloch-sphere worst-case and best-case bounds for ANY Bell-diagonal state Eq. (4):
`1/2 + min(Δ, σ_Φ - |σ_Ψ|) ≤ F²(|ψ⟩) ≤ 1/2 + max(Δ, σ_Φ + |σ_Ψ|)`.
Both bounds are attained on the Pauli eigenstates `{|0⟩, |1⟩, |±⟩, |±i⟩}`. -/
theorem teleportFidelity_general_extrema (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1) :
    ∀ α β : ℂ, Complex.normSq α + Complex.normSq β = 1 →
      1 / 2 + min (ρ_Φ - ρ_Ψ) (σ_Φ - |σ_Ψ|) ≤
        teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) α β ∧
      teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) α β ≤
        1 / 2 + max (ρ_Φ - ρ_Ψ) (σ_Φ + |σ_Ψ|) := by
  intro α β hnorm
  rw [teleportFidelity_bellDiagEq4_bloch ρ_Φ ρ_Ψ σ_Φ σ_Ψ htr hnorm]
  have hb := bloch_norm_sq hnorm
  have hx0 : 0 ≤ (blochX α β) ^ 2 := sq_nonneg _
  have hy0 : 0 ≤ (blochY α β) ^ 2 := sq_nonneg _
  have hz0 : 0 ≤ (blochZ α β) ^ 2 := sq_nonneg _
  have hs1 : -|σ_Ψ| ≤ σ_Ψ := neg_abs_le σ_Ψ
  have hs2 : σ_Ψ ≤ |σ_Ψ| := le_abs_self σ_Ψ
  have hmin_x : min (ρ_Φ - ρ_Ψ) (σ_Φ - |σ_Ψ|) * (blochX α β) ^ 2 ≤
      (σ_Φ + σ_Ψ) * (blochX α β) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (by linarith)) hx0
  have hmin_y : min (ρ_Φ - ρ_Ψ) (σ_Φ - |σ_Ψ|) * (blochY α β) ^ 2 ≤
      (σ_Φ - σ_Ψ) * (blochY α β) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (min_le_right _ _) (by linarith)) hy0
  have hmin_z : min (ρ_Φ - ρ_Ψ) (σ_Φ - |σ_Ψ|) * (blochZ α β) ^ 2 ≤
      (ρ_Φ - ρ_Ψ) * (blochZ α β) ^ 2 :=
    mul_le_mul_of_nonneg_right (min_le_left _ _) hz0
  have hmax_x : (σ_Φ + σ_Ψ) * (blochX α β) ^ 2 ≤
      max (ρ_Φ - ρ_Ψ) (σ_Φ + |σ_Ψ|) * (blochX α β) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) hx0
  have hmax_y : (σ_Φ - σ_Ψ) * (blochY α β) ^ 2 ≤
      max (ρ_Φ - ρ_Ψ) (σ_Φ + |σ_Ψ|) * (blochY α β) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_trans (by linarith) (le_max_right _ _)) hy0
  have hmax_z : (ρ_Φ - ρ_Ψ) * (blochZ α β) ^ 2 ≤
      max (ρ_Φ - ρ_Ψ) (σ_Φ + |σ_Ψ|) * (blochZ α β) ^ 2 :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) hz0
  have hmin_sum : min (ρ_Φ - ρ_Ψ) (σ_Φ - |σ_Ψ|) *
      ((blochX α β) ^ 2 + (blochY α β) ^ 2 + (blochZ α β) ^ 2) =
      min (ρ_Φ - ρ_Ψ) (σ_Φ - |σ_Ψ|) := by rw [hb, mul_one]
  have hmax_sum : max (ρ_Φ - ρ_Ψ) (σ_Φ + |σ_Ψ|) *
      ((blochX α β) ^ 2 + (blochY α β) ^ 2 + (blochZ α β) ^ 2) =
      max (ρ_Φ - ρ_Ψ) (σ_Φ + |σ_Ψ|) := by rw [hb, mul_one]
  constructor <;> linarith

/-- Valid, strictly entangled counterexample state `(ρ_Φ, ρ_Ψ, σ_Φ, σ_Ψ) = (7/20, 3/20, 1/4, 1/10)`
for `e003`. -/
def counterexampleGeneralState : MState (Fin 2 × Fin 2) :=
  bellDiagEq4 (7 / 20) (3 / 20) (1 / 4) (1 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- **Confirmed Erratum `e003` (Sec. III, p. 4 left col below Fig. 1)**:
The paper claims that for *any* Bell-diagonal state Eq. (4), the discord transition plane
Eq. (7) (`|Δ| = |σ_Ψ| + |σ_Φ|`) coincides with the worst-case-scenario teleportation switch
between poles and equator. This is FALSE whenever `σ_Ψ ≠ 0`, because `F_min²` switches at
`Δ = σ_Φ - |σ_Ψ|`, not `|Δ| = |σ_Ψ| + |σ_Φ|`.

Explicit counterexample: `ρ_Φ = 7/20, ρ_Ψ = 3/20, σ_Φ = 1/4, σ_Ψ = 1/10`:
1. Valid, strictly entangled Bell-diagonal state with uniquely dominant `|Φ⁺⟩` eigenvalue `3/5 > 1/2`
   and average fidelity `F_av² = 11/15 > 2/3`;
2. Strictly in Eq. (7)'s classical decoherence regime: `|Δ| = 1/5 < 7/20 = |σ_Ψ| + |σ_Φ|`;
3. Yet equator states `|±i⟩` are strictly harder to teleport (`13/20`) than poles `|0⟩, |1⟩`
   (`7/10`), and in fact **no** Bob post-rotation `U ∈ U(2)` can lift `F²(|+i⟩)` above `13/20`! -/
theorem erratum_general_bellDiag_worstCase_mismatch :
    let Δ := (7 / 20 : ℝ) - 3 / 20
    let σ_Φ := (1 / 4 : ℝ)
    let σ_Ψ := (1 / 10 : ℝ)
    -- (1) Strictly entangled (`λ_{Φ⁺} = 3/5 > 1/2`) and `F_av² = 11/15 > 2/3`:
    ((7 / 20 : ℝ) + 1 / 4 = 3 / 5 ∧ 2 * (7 / 20 : ℝ) - (2 / 3) * (Δ - σ_Φ) = 11 / 15) ∧
    -- (2) Strictly in the classical decoherence regime of Eq. (7):
    |Δ| < |σ_Ψ| + |σ_Φ| ∧
    -- (3) Yet worst-case fidelity is on the equator `|±i⟩`, strictly below the poles `|0⟩, |1⟩`:
    teleportFidelity counterexampleGeneralState.m ketPlusIA ketPlusIB = 13 / 20 ∧
    teleportFidelity counterexampleGeneralState.m ket0A ket0B = 7 / 10 ∧
    teleportFidelity counterexampleGeneralState.m ketPlusIA ketPlusIB <
      teleportFidelity counterexampleGeneralState.m ket0A ket0B ∧
    -- (4) No local unitary `U ∈ U(2)` on Bob's qubit can lift `⟨+i| U ρ_t(|+i⟩) U† |+i⟩` above `13/20`:
    ∀ U : Matrix.unitaryGroup (Fin 2) ℂ,
      (∑ i : Fin 2, ∑ j : Fin 2,
        star (qubitKet ketPlusIA ketPlusIB i) *
          (U.1 * teleportChannel counterexampleGeneralState.m
            (qubitProj ketPlusIA ketPlusIB) * U.1ᴴ) i j *
          qubitKet ketPlusIA ketPlusIB j).re ≤ 13 / 20 := by
  dsimp only
  have hm : counterexampleGeneralState.m =
      xStateMat (7 / 20) (3 / 20) (3 / 20) (7 / 20) (1 / 4) (1 / 10) :=
    bellDiagEq4_m _ _ _ _ _ _ _ _ _
  rcases teleportFidelity_bellDiagEq4_pauliAxes (7 / 20) (3 / 20) (1 / 4) (1 / 10)
    (by norm_num) with ⟨h0, _, _, _, hpi, _⟩
  refine ⟨⟨by norm_num, by norm_num⟩, by norm_num, ?_, ?_, ?_, ?_⟩
  · rw [hm, hpi]; norm_num
  · rw [hm, h0]; norm_num
  · rw [hm, hpi, h0]; norm_num
  · -- For `|+i⟩`, `ρ_t(|+i⟩) = (13/20) |+i⟩⟨+i| + (7/20) |-i⟩⟨-i| = (7/20) I + (3/10) |+i⟩⟨+i|`.
    -- Therefore `⟨+i| U ρ_t U† |+i⟩ = 7/20 + (3/10) |⟨+i| U |+i⟩|² ≤ 7/20 + 3/10 = 13/20`!
    intro U
    rw [hm, teleportChannel_bellDiagEq4]
    have hρt :
        (![![2 * ((7 / 20 : ℝ) : ℂ) * (ketPlusIA * star ketPlusIA) +
              2 * ((3 / 20 : ℝ) : ℂ) * (ketPlusIB * star ketPlusIB),
            2 * ((1 / 4 : ℝ) : ℂ) * (ketPlusIA * star ketPlusIB) +
              2 * ((1 / 10 : ℝ) : ℂ) * (star ketPlusIA * ketPlusIB)],
          ![2 * ((1 / 4 : ℝ) : ℂ) * (star ketPlusIA * ketPlusIB) +
              2 * ((1 / 10 : ℝ) : ℂ) * (ketPlusIA * star ketPlusIB),
            2 * ((3 / 20 : ℝ) : ℂ) * (ketPlusIA * star ketPlusIA) +
              2 * ((7 / 20 : ℝ) : ℂ) * (ketPlusIB * star ketPlusIB)]] :
          Matrix (Fin 2) (Fin 2) ℂ) =
          (7 / 20 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (3 / 10 : ℂ) • qubitProj ketPlusIA ketPlusIB := by
      ext i j
      fin_cases i <;> fin_cases j <;>
      · simp [qubitProj, qubitKet, ketPlusIA, ketPlusIB, invSqrt2_cplx_mul]
        try (ring_nf; try rw [invSqrt2_cplx_sq]; try rw [Complex.I_sq]; ring)
    rw [hρt]
    have hUU : U.1 * U.1ᴴ = 1 := Matrix.mem_unitaryGroup_iff.mp U.2
    have hUconj : U.1 * ((7 / 20 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (3 / 10 : ℂ) • qubitProj ketPlusIA ketPlusIB) * U.1ᴴ =
        (7 / 20 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
        (3 / 10 : ℂ) • (U.1 * qubitProj ketPlusIA ketPlusIB * U.1ᴴ) := by
      rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.smul_mul, Matrix.mul_one, hUU]
    rw [hUconj]
    -- Let `w = U† |+i⟩`. Then `‖w‖² = ‖|+i⟩‖² = 1`, and the projection term is `|⟨+i| w⟩|² ≤ 1`.
    set v : Fin 2 → ℂ := qubitKet ketPlusIA ketPlusIB
    set z : ℂ := ∑ k : Fin 2, star (v k) * ∑ l : Fin 2, U.1 k l * v l
    have hquad :
        (∑ i : Fin 2, ∑ j : Fin 2,
          star (v i) * ((7 / 20 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (3 / 10 : ℂ) • (U.1 * qubitProj ketPlusIA ketPlusIB * U.1ᴴ)) i j * v j) =
          (7 / 20 : ℂ) + (3 / 10 : ℂ) * (z * star z) := by
      have hv_norm : ∑ i : Fin 2, star (v i) * v i = 1 := by
        simp [v, qubitKet, ketPlusIA, ketPlusIB, Fin.sum_univ_two, invSqrt2_cplx_mul]
        ring_nf
        rw [invSqrt2_cplx_sq, Complex.I_sq]
        ring
      have hterm1 :
          ∑ i : Fin 2, ∑ j : Fin 2,
            star (v i) * ((7 / 20 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j * v j = 7 / 20 := by
        simp only [Matrix.smul_apply, Matrix.one_apply, smul_eq_mul, mul_ite, mul_one, mul_zero,
          ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
        calc
          ∑ i : Fin 2, star (v i) * (7 / 20 : ℂ) * v i
              = (7 / 20 : ℂ) * ∑ i : Fin 2, star (v i) * v i := by
                rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
          _ = 7 / 20 := by rw [hv_norm, mul_one]
      have hterm2 :
          ∑ i : Fin 2, ∑ j : Fin 2,
            star (v i) * ((3 / 10 : ℂ) • (U.1 * qubitProj ketPlusIA ketPlusIB * U.1ᴴ)) i j * v j =
            (3 / 10 : ℂ) * (z * star z) := by
        simp only [z, qubitProj, Matrix.smul_apply, Matrix.mul_apply, Matrix.conjTranspose_apply,
          Matrix.of_apply, smul_eq_mul, star_sum, star_mul', star_star]
        simp only [Fin.sum_univ_two, Fin.isValue]
        ring
      have hsplit : ∀ i j : Fin 2,
          star (v i) * (((7 / 20 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ) +
            (3 / 10 : ℂ) • (U.1 * qubitProj ketPlusIA ketPlusIB * U.1ᴴ)) i j) * v j =
          star (v i) * ((7 / 20 : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) i j * v j +
          star (v i) * ((3 / 10 : ℂ) • (U.1 * qubitProj ketPlusIA ketPlusIB * U.1ᴴ)) i j * v j := by
        intro i j; simp only [Matrix.add_apply]; ring
      simp_rw [hsplit, Finset.sum_add_distrib]
      rw [hterm1, hterm2]
    rw [hquad]
    have hz_le : (z * star z).re ≤ 1 := by
      -- Cauchy-Schwarz via `‖v‖² = 1` and `‖U v‖² = 1`:
      -- Let `u = U v`. Then `|z|² = |⟨v, u⟩|² ≤ ‖v‖² ‖u‖² = 1`.
      set u : Fin 2 → ℂ := fun k => ∑ l : Fin 2, U.1 k l * v l
      have hUu : U.1ᴴ * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      have hnorm_v : Complex.normSq (v 0) + Complex.normSq (v 1) = 1 := by
        have hs2 : ((Real.sqrt 2)⁻¹ : ℝ) * ((Real.sqrt 2)⁻¹ : ℝ) = 1 / 2 := by
          rw [← mul_inv, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
        simp only [v, qubitKet, ketPlusIA, ketPlusIB, Matrix.cons_val_zero, Matrix.cons_val_one,
          Matrix.cons_val_fin_one, map_mul, Complex.normSq_ofReal, Complex.normSq_I, mul_one, hs2]
        norm_num
      have hnorm_u : Complex.normSq (u 0) + Complex.normSq (u 1) = 1 := by
        have hsum : ∑ k : Fin 2, star (u k) * u k = 1 := by
          have hexp : ∑ k : Fin 2, star (u k) * u k =
              ∑ l : Fin 2, ∑ m : Fin 2, star (v l) * (U.1ᴴ * U.1) l m * v m := by
            simp only [u, Matrix.mul_apply, Matrix.conjTranspose_apply, Fin.sum_univ_two,
              Fin.isValue, star_add, star_mul']
            ring
          rw [hexp, hUu]
          simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
            Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
          simp [v, qubitKet, ketPlusIA, ketPlusIB, Fin.sum_univ_two, invSqrt2_cplx_mul]
          ring_nf
          rw [invSqrt2_cplx_sq, Complex.I_sq]
          ring
        have hre := congrArg Complex.re hsum
        simp only [Fin.sum_univ_two, Fin.isValue, Complex.add_re, Complex.one_re,
          Complex.star_def] at hre
        have hns : ∀ w : ℂ, (starRingEnd ℂ w * w).re = Complex.normSq w := by
          intro w; simp [Complex.normSq_apply, Complex.mul_re]
        rw [hns, hns] at hre
        exact hre
      -- `‖z‖² + |v 0 * u 1 - v 1 * u 0|² = (‖v 0‖² + ‖v 1‖²)(‖u 0‖² + ‖u 1‖²) = 1` (Lagrange identity!)
      have hlag : (z * star z).re + Complex.normSq (v 0 * u 1 - v 1 * u 0) =
          (Complex.normSq (v 0) + Complex.normSq (v 1)) *
            (Complex.normSq (u 0) + Complex.normSq (u 1)) := by
        simp only [z, u, Fin.sum_univ_two, Fin.isValue, Complex.mul_re, Complex.add_re,
          Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.mul_im, Complex.star_def,
          Complex.conj_re, Complex.conj_im, Complex.normSq_apply]
        ring
      have hnn : 0 ≤ Complex.normSq (v 0 * u 1 - v 1 * u 0) := Complex.normSq_nonneg _
      rw [hnorm_v, hnorm_u, mul_one] at hlag
      linarith
    have hre : ((7 / 20 : ℂ) + (3 / 10 : ℂ) * (z * star z)).re =
        7 / 20 + (3 / 10) * (z * star z).re := by
      simp [Complex.add_re, Complex.mul_re]
    rw [hre]
    linarith

/-- **Repaired General Bell-Diagonal Correspondence (`s003`)**:
For *any* Bell-diagonal state Eq. (4) in the `|Φ⁺⟩`-dominant sector (`Δ ≥ 0`, `σ_Φ ≥ 0`),
the **best-case-scenario** teleportation fidelity `F_max² = 1/2 + max(Δ, σ_Φ + |σ_Ψ|)`
switches between poles (`|0⟩, |1⟩`) and the optimal equatorial axis (`|±⟩` if `σ_Ψ ≥ 0`,
`|±i⟩` if `σ_Ψ ≤ 0`) precisely across Eq. (7)'s discord transition plane `|Δ| = |σ_Ψ| + |σ_Φ|`.
By contrast, the worst-case fidelity `F_min²` switches across `Δ = σ_Φ - |σ_Ψ|`. -/
theorem repaired_general_bellDiag_bestCase_transition (ρ_Φ ρ_Ψ σ_Φ σ_Ψ : ℝ)
    (htr : 2 * (ρ_Φ + ρ_Ψ) = 1) (hD0 : 0 ≤ ρ_Φ - ρ_Ψ) (hσ0 : 0 ≤ σ_Φ) :
    (|ρ_Φ - ρ_Ψ| < |σ_Ψ| + |σ_Φ| →
      1 / 2 + max (ρ_Φ - ρ_Ψ) (σ_Φ + |σ_Ψ|) = 1 / 2 + σ_Φ + |σ_Ψ| ∧
      teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ket0A ket0B <
        max (teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ketPlusA ketPlusB)
          (teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ketPlusIA ketPlusIB)) ∧
    (|σ_Ψ| + |σ_Φ| < |ρ_Φ - ρ_Ψ| →
      1 / 2 + max (ρ_Φ - ρ_Ψ) (σ_Φ + |σ_Ψ|) = 1 / 2 + (ρ_Φ - ρ_Ψ) ∧
      max (teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ketPlusA ketPlusB)
        (teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ketPlusIA ketPlusIB) <
        teleportFidelity (xStateMat ρ_Φ ρ_Ψ ρ_Ψ ρ_Φ σ_Φ σ_Ψ) ket0A ket0B) := by
  rcases teleportFidelity_bellDiagEq4_pauliAxes ρ_Φ ρ_Ψ σ_Φ σ_Ψ htr with
    ⟨h0, _, hp, _, hpi, _⟩
  rw [abs_of_nonneg hD0, abs_of_nonneg hσ0]
  have hmax_eq : max (1 / 2 + σ_Φ + σ_Ψ) (1 / 2 + σ_Φ - σ_Ψ) = 1 / 2 + σ_Φ + |σ_Ψ| := by
    rcases le_total 0 σ_Ψ with h | h
    · rw [abs_of_nonneg h, max_eq_left (by linarith)]
    · rw [abs_of_nonpos h, max_eq_right (by linarith)]; ring
  refine ⟨fun hlt => ?_, fun hlt => ?_⟩
  · rw [h0, hp, hpi, hmax_eq, max_eq_right (by linarith)]
    exact ⟨by ring, by linarith⟩
  · rw [h0, hp, hpi, hmax_eq, max_eq_left (by linarith)]
    exact ⟨rfl, by linarith⟩

end

end QatlibQuantumInformation.Papers.TeleportQD15
