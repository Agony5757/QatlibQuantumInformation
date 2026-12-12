module

public import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
public import QuantumInfo.Channels.CPTP
public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.Operators.Unitary
public import QuantumInfo.States.Mixed.MState

@[expose] public section

/-!
# The quantum uncertainty relations of quantum channels (Kong–Zhao–Wang–Fei 2024)

This module formalizes the mathematical results of
Shi-Yun Kong, Ming-Jing Zhao, Zhi-Xi Wang, and Shao-Ming Fei,
*The quantum uncertainty relations of quantum channels*,
arXiv:2408.09082v1 (2024; Quantum Inf. Process. 23), using Qatlib's
`MState`, `CPTPMap`, `CPTPMap.choi`, `Sᵥₙ`, and `Real.negMulLog`:

- **Lemma 1 (Sec. III)**: For any finite dimension `d`, any two unit vectors `x, z : Ket d`
  with overlap `c = ‖⟨x|z⟩‖²`, and any density matrix `ρ : MState d` with `a = ⟨x|ρ|x⟩` and
  `b = ⟨z|ρ|z⟩`:
  `a + b ≤ 1 + √c`, `|a - b| ≤ √(1 - c)`, and (for qubit dimension `d = 2`) `1 - √c ≤ a + b`.
- **Binary-entropy concavity optimization**: Pure concavity proof that for any `cmax ∈ [1/2, 1]`
  and any `a, b ∈ [0, 1]` obeying `1 - √cmax ≤ a + b ≤ 1 + √cmax` and `|a - b| ≤ √(1 - cmax)`,
  `H_bin(a) + H_bin(b) ≥ H_bin(√cmax)`.
- **Theorem 1 (Eq. (7)) — Quantum Channel Relative Entropy of Coherence UR**:
  For every qubit quantum channel `Φ : CPTPMap (Fin 2) (Fin 2)` with Choi state
  `ρ_Φ = (1/2) J_Φ` and any two qubit orthonormal bases `X, Z` with maximum overlap `cmax`:
  `C_rel^X(Φ) + C_rel^Z(Φ) ≥ H_bin(√cmax) - 2 Sᵥₙ(ρ_Φ) + 2 log 2`,
  together with the exact saturation condition Eq. (16) and Examples 1–3.
- **Lemma 2 (Sec. IV)**: Spherical triangle sine inequality `sin α + sin β ≥ sin γ` for any
  three unit vectors in `ℝ³` (and its Bloch-sphere application to qubit pure states).
- **Theorem 2 (Eq. (22)) — Unitary Channel `l₁`-Norm of Coherence UR**:
  For every qubit unitary channel `Φ_M(ρ) = M ρ M†` (`M : 𝐔[Fin 2]`) and any two qubit
  orthonormal bases `X, Z` with maximum overlap `cmax`:
  `C_{l1}^X(Φ_M) = 4 √(p(1-p)) + 1` (Eq. (25)) and
  `C_{l1}^X(Φ_M) + C_{l1}^Z(Φ_M) ≥ 4 √(cmax (1 - cmax)) + 2`,
  together with Example 4 (`R_y(α)` rotation channel, Eq. (29)).
-/

set_option autoImplicit false

noncomputable section

namespace QatlibQuantumInformation.Papers.ChannelCohUR24

open scoped BigOperators Matrix ComplexOrder HermitianMat MState

section Helpers

private lemma complex_mul_star (z : ℂ) : z * star z = (‖z‖ : ℂ) ^ 2 := by
  rw [RCLike.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_pow]

private lemma complex_norm_sq_eq_re (z : ℂ) : ‖z‖ ^ 2 = (z * star z).re := by
  rw [complex_mul_star, ← Complex.ofReal_pow, Complex.ofReal_re]

private lemma ket_sum_norm_sq {d : Type} [Fintype d] (ψ : Ket d) :
    ∑ i : d, ‖ψ i‖ ^ 2 = 1 := by
  have hn := ψ.normalized
  simpa [Complex.normSq_eq_norm_sq] using hn

private lemma ket_dot_self {d : Type} [Fintype d] (ψ : Ket d) :
    star (ψ : d → ℂ) ⬝ᵥ (ψ : d → ℂ) = 1 := by
  have hsum : ∑ i : d, star (ψ i) * ψ i = ((∑ i : d, ‖ψ i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Complex.ofReal_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [mul_comm, complex_mul_star, Complex.ofReal_pow]
  simpa [dotProduct, Pi.star_apply, ket_sum_norm_sq ψ] using hsum

/-- Orthogonal complement ket `|x⊥⟩ = (-star (x 1), star (x 0))` for a qubit ket `x : Ket (Fin 2)`. -/
def qubitPerp (x : Ket (Fin 2)) : Ket (Fin 2) :=
  ⟨fun i => if i = 0 then -star (x 1) else star (x 0), by
    have hn : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using ket_sum_norm_sq x
    simp only [Fin.sum_univ_two, ↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one,
      norm_neg, norm_star]
    linarith⟩

private lemma qubit_parseval (x ψ : Ket (Fin 2)) :
    ‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψ : Fin 2 → ℂ)‖ ^ 2 +
      ‖star (qubitPerp x : Fin 2 → ℂ) ⬝ᵥ (ψ : Fin 2 → ℂ)‖ ^ 2 = 1 := by
  have hx : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using ket_sum_norm_sq x
  have hψ : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using ket_sum_norm_sq ψ
  rw [complex_norm_sq_eq_re, complex_norm_sq_eq_re]
  have hsum :
      (star (x : Fin 2 → ℂ) ⬝ᵥ (ψ : Fin 2 → ℂ)) * star (star (x : Fin 2 → ℂ) ⬝ᵥ (ψ : Fin 2 → ℂ)) +
        (star (qubitPerp x : Fin 2 → ℂ) ⬝ᵥ (ψ : Fin 2 → ℂ)) *
          star (star (qubitPerp x : Fin 2 → ℂ) ⬝ᵥ (ψ : Fin 2 → ℂ)) =
        ((‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 : ℝ) : ℂ) * ((‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 : ℝ) : ℂ) := by
    have hp0 : qubitPerp x 0 = -star (x 1) := rfl
    have hp1 : qubitPerp x 1 = star (x 0) := rfl
    simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, hp0, hp1, star_add, star_mul',
      star_neg, star_star]
    push_cast
    rw [← complex_mul_star (x 0), ← complex_mul_star (x 1),
      ← complex_mul_star (ψ 0), ← complex_mul_star (ψ 1)]
    ring
  rw [hx, hψ, Complex.ofReal_one, mul_one] at hsum
  simpa [Complex.add_re] using congrArg Complex.re hsum

end Helpers

section BinaryEntropyAndLemma1

/-- Binary Shannon entropy `H_bin(x) = -x log x - (1 - x) log(1 - x)` (in natural nats). -/
def binEnt (x : ℝ) : ℝ :=
  Real.negMulLog x + Real.negMulLog (1 - x)

lemma binEnt_symm (x : ℝ) : binEnt (1 - x) = binEnt x := by
  simp [binEnt, add_comm]

lemma binEnt_zero : binEnt 0 = 0 := by
  simp [binEnt]

lemma binEnt_one : binEnt 1 = 0 := by
  simp [binEnt]

lemma binEnt_half : binEnt (1 / 2 : ℝ) = Real.log 2 := by
  simp only [binEnt, Real.negMulLog]
  norm_num
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one]
  ring

lemma concaveOn_binEnt : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) binEnt := by
  have h1 : ConcaveOn ℝ (Set.Ici (0 : ℝ)) Real.negMulLog := Real.concaveOn_negMulLog
  have h2 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) Real.negMulLog :=
    h1.subset (fun _ hx => hx.1) (convex_Icc 0 1)
  have h3 : ConcaveOn ℝ (Set.Icc (0 : ℝ) 1) (fun x => Real.negMulLog (1 - x)) := by
    refine ⟨convex_Icc 0 1, ?_⟩
    intro x hx y hy a b ha hb hab
    have hx' : 1 - x ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hx.2]
    have hy' : 1 - y ∈ Set.Ici (0 : ℝ) := by simp [Set.mem_Ici]; linarith [hy.2]
    have hcomb : 1 - (a * x + b * y) = a * (1 - x) + b * (1 - y) := by nlinarith
    simpa [smul_eq_mul, hcomb] using h1.2 hx' hy' ha hb hab
  exact h2.add h3

/-- On `[0, 1/2]`, `binEnt` is monotonically non-decreasing. -/
lemma binEnt_mono_left {x y : ℝ} (hx0 : 0 ≤ x) (hxy : x ≤ y) (hy : y ≤ 1 / 2) :
    binEnt x ≤ binEnt y := by
  by_cases hxe : x = 1 / 2
  · have : y = 1 / 2 := by linarith
    rw [hxe, this]
  · have hden : (0 : ℝ) < 1 - 2 * x :=
      lt_of_le_of_ne (by linarith) (fun h => hxe (by linarith))
    set t : ℝ := (y - x) / (1 - 2 * x)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := by rw [div_le_one hden]; linarith
    have hy_eq : y = (1 - t) * x + t * (1 - x) := by
      have hmul : t * (1 - 2 * x) = y - x := div_mul_cancel₀ _ hden.ne'
      linarith
    have hx_mem : x ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0, by linarith⟩
    have hx1_mem : 1 - x ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
    have hconc := concaveOn_binEnt.2 hx_mem hx1_mem (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, ← hy_eq, binEnt_symm] at hconc
    linarith

/-- Symmetric comparison for `binEnt`: if `c ∈ [0, 1/2]` and `c ≤ x ≤ 1 - c`, then
`binEnt c ≤ binEnt x`. -/
lemma binEnt_le_of_mem_symm {c x : ℝ} (hc0 : 0 ≤ c) (hcx : c ≤ x) (hxc : x ≤ 1 - c) :
    binEnt c ≤ binEnt x := by
  by_cases hx : x ≤ 1 / 2
  · exact binEnt_mono_left hc0 hcx hx
  · rw [← binEnt_symm x]
    exact binEnt_mono_left hc0 (by linarith) (by linarith)

/-- Spreading inequality for `binEnt`: if `a ≤ b` and `a' ≤ a ≤ b ≤ b'` with `a + b = a' + b'`,
then `binEnt a' + binEnt b' ≤ binEnt a + binEnt b`. -/
lemma binEnt_add_le_of_spread {a b a' b' : ℝ}
    (ha'0 : 0 ≤ a') (hb'1 : b' ≤ 1) (ha'a : a' ≤ a) (hab : a ≤ b) (hsum : a + b = a' + b') :
    binEnt a' + binEnt b' ≤ binEnt a + binEnt b := by
  have hbb' : b ≤ b' := by linarith
  by_cases htriv : a' = b'
  · have hae : a = a' := by linarith
    have hbe : b = b' := by linarith
    rw [hae, hbe]
  · have hden : 0 < b' - a' := lt_of_le_of_ne (by linarith) (fun h => htriv (by linarith))
    set t : ℝ := (a - a') / (b' - a')
    have ht0 : 0 ≤ t := div_nonneg (by linarith) hden.le
    have ht1 : t ≤ 1 := by rw [div_le_one hden]; linarith
    have htmul : t * (b' - a') = a - a' := div_mul_cancel₀ _ hden.ne'
    have ha_eq : a = (1 - t) * a' + t * b' := by linarith
    have hb_eq : b = t * a' + (1 - t) * b' := by linarith
    have ha'_mem : a' ∈ Set.Icc (0 : ℝ) 1 := ⟨ha'0, by linarith⟩
    have hb'_mem : b' ∈ Set.Icc (0 : ℝ) 1 := ⟨by linarith, hb'1⟩
    have h1 := concaveOn_binEnt.2 ha'_mem hb'_mem (sub_nonneg.mpr ht1) ht0 (by ring)
    have h2 := concaveOn_binEnt.2 ha'_mem hb'_mem ht0 (sub_nonneg.mpr ht1) (by ring)
    simp only [smul_eq_mul, ← ha_eq, ← hb_eq] at h1 h2
    linarith

/-- **Core Optimization Lemma for Theorem 1**:
For any `cmax ∈ [1/2, 1]` and any `a, b ∈ [0, 1]` satisfying Lemma 1's constraints
`1 - √cmax ≤ a + b ≤ 1 + √cmax` and `|a - b| ≤ √(1 - cmax)`,
we have `binEnt (√cmax) ≤ binEnt a + binEnt b`. -/
theorem binEnt_add_ge_binEnt_sqrt {cmax a b : ℝ}
    (hc_lo : (1 / 2 : ℝ) ≤ cmax) (hc_hi : cmax ≤ 1)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1)
    (hsum_lo : 1 - Real.sqrt cmax ≤ a + b) (hsum_hi : a + b ≤ 1 + Real.sqrt cmax)
    (hdiff : |a - b| ≤ Real.sqrt (1 - cmax)) :
    binEnt (Real.sqrt cmax) ≤ binEnt a + binEnt b := by
  have hc0 : 0 ≤ cmax := by linarith
  have hsc_le1 : Real.sqrt cmax ≤ 1 := by
    calc Real.sqrt cmax ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hc_hi
      _ = 1 := Real.sqrt_one
  have hsd_le_sc : Real.sqrt (1 - cmax) ≤ Real.sqrt cmax :=
    Real.sqrt_le_sqrt (by linarith)
  have h1msc_le_sd : 1 - Real.sqrt cmax ≤ Real.sqrt (1 - cmax) := by
    have hsq : (1 - Real.sqrt cmax) ^ 2 ≤ 1 - cmax := by
      have hsc_sq : Real.sqrt cmax ^ 2 = cmax := Real.sq_sqrt hc0
      nlinarith [Real.sqrt_nonneg cmax]
    calc
      1 - Real.sqrt cmax = Real.sqrt ((1 - Real.sqrt cmax) ^ 2) :=
        (Real.sqrt_sq (by linarith)).symm
      _ ≤ Real.sqrt (1 - cmax) := Real.sqrt_le_sqrt hsq
  have hbin_sd : binEnt (Real.sqrt cmax) ≤ binEnt (Real.sqrt (1 - cmax)) := by
    rw [← binEnt_symm (Real.sqrt cmax)]
    exact binEnt_le_of_mem_symm (by linarith) h1msc_le_sd (by linarith)
  suffices hmain : ∀ x y : ℝ,
      0 ≤ x → x ≤ y → y ≤ 1 → 1 - Real.sqrt cmax ≤ x + y → x + y ≤ 1 →
      y - x ≤ Real.sqrt (1 - cmax) → binEnt (Real.sqrt cmax) ≤ binEnt x + binEnt y by
    by_cases hs : a + b ≤ 1
    · by_cases hab : a ≤ b
      · exact hmain a b ha0 hab hb1 hsum_lo hs
          (by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hdiff; exact hdiff)
      · rw [add_comm]
        exact hmain b a hb0 (le_of_not_ge hab) ha1 (by linarith) (by linarith)
          (by rw [abs_of_nonneg (by linarith)] at hdiff; exact hdiff)
    · rw [← binEnt_symm a, ← binEnt_symm b]
      by_cases hab : 1 - a ≤ 1 - b
      · exact hmain (1 - a) (1 - b) (by linarith) hab (by linarith) (by linarith) (by linarith)
          (by rw [abs_of_nonneg (by linarith)] at hdiff; linarith)
      · rw [add_comm]
        exact hmain (1 - b) (1 - a) (by linarith) (le_of_not_ge hab) (by linarith)
          (by linarith) (by linarith)
          (by rw [abs_sub_comm, abs_of_nonneg (by linarith)] at hdiff; linarith)
  intro x y hx0 hxy hy1 hlo hhi hdy
  set s := x + y
  set d := Real.sqrt (1 - cmax)
  by_cases hsd : s ≤ d
  · have hspread := binEnt_add_le_of_spread (a := x) (b := y) (a' := 0) (b' := s)
      le_rfl hhi hx0 hxy (by ring)
    rw [binEnt_zero, zero_add] at hspread
    have hbin_s : binEnt (Real.sqrt cmax) ≤ binEnt s := by
      rw [← binEnt_symm (Real.sqrt cmax)]
      exact binEnt_le_of_mem_symm (by linarith) hlo (by linarith)
    linarith
  · have hds : d < s := lt_of_not_ge hsd
    have hd_le1 : d ≤ 1 := by
      calc d = Real.sqrt (1 - cmax) := rfl
        _ ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
        _ = 1 := Real.sqrt_one
    have hspread := binEnt_add_le_of_spread (a := x) (b := y)
      (a' := (s - d) / 2) (b' := (s + d) / 2)
      (by linarith) (by linarith) (by linarith) hxy (by ring)
    have h1md : 0 < 1 - d := by linarith
    set t : ℝ := (s - d) / (1 - d)
    have ht0 : 0 ≤ t := div_nonneg (by linarith) h1md.le
    have ht1 : t ≤ 1 := by rw [div_le_one h1md]; linarith
    have htmul : t * (1 - d) = s - d := div_mul_cancel₀ _ h1md.ne'
    have hleft_comb : t * ((1 - d) / 2) = (s - d) / 2 := by linarith
    have hright_comb : (s + d) / 2 = (1 - t) * d + t * ((1 + d) / 2) := by linarith
    have h1 := concaveOn_binEnt.2
      (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> linarith)
      (show (1 - d) / 2 ∈ Set.Icc 0 1 by constructor <;> linarith [Real.sqrt_nonneg (1 - cmax)])
      (sub_nonneg.mpr ht1) ht0 (by ring)
    have h2 := concaveOn_binEnt.2
      (show d ∈ Set.Icc 0 1 by exact ⟨Real.sqrt_nonneg _, hd_le1⟩)
      (show (1 + d) / 2 ∈ Set.Icc 0 1 by constructor <;> linarith [Real.sqrt_nonneg (1 - cmax)])
      (sub_nonneg.mpr ht1) ht0 (by ring)
    simp only [smul_eq_mul, ← hright_comb, binEnt_zero, mul_zero, zero_add] at h1 h2
    rw [hleft_comb] at h1
    have hmid : binEnt d ≤ binEnt ((1 - d) / 2) + binEnt ((1 + d) / 2) := by
      have hsym : binEnt ((1 + d) / 2) = binEnt ((1 - d) / 2) := by
        rw [← binEnt_symm ((1 - d) / 2)]
        congr 1; ring
      have hhalf := concaveOn_binEnt.2
        (show (0 : ℝ) ∈ Set.Icc 0 1 by constructor <;> linarith)
        (show 1 - d ∈ Set.Icc 0 1 by constructor <;> linarith [Real.sqrt_nonneg (1 - cmax)])
        (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
      have harg : (1 / 2 : ℝ) * (1 - d) = (1 - d) / 2 := by ring
      simp only [smul_eq_mul, binEnt_zero, mul_zero, zero_add] at hhalf
      rw [harg, binEnt_symm] at hhalf
      linarith
    have hfg : binEnt d ≤ binEnt ((s - d) / 2) + binEnt ((s + d) / 2) := by nlinarith
    linarith

/-- Expectation value `⟨x | ρ | x⟩ = (star x ⬝ᵥ ρ.m *ᵥ x).re` of a state `ρ` along a ket `x`. -/
def ketProb {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) (x : Ket d) : ℝ :=
  (star (x : d → ℂ) ⬝ᵥ (ρ.m *ᵥ (x : d → ℂ))).re

/-- Overlap `|⟨x | z⟩|²` of two unit vectors `x, z : Ket d`. -/
def ketOverlap {d : Type} [Fintype d] (x z : Ket d) : ℝ :=
  ‖star (x : d → ℂ) ⬝ᵥ (z : d → ℂ)‖ ^ 2

lemma ketProb_pure {d : Type} [Fintype d] [DecidableEq d] (ψ x : Ket d) :
    ketProb (MState.pure ψ) x = ‖star (x : d → ℂ) ⬝ᵥ (ψ : d → ℂ)‖ ^ 2 := by
  have h1 : star (x : d → ℂ) ⬝ᵥ ((MState.pure ψ).m *ᵥ (x : d → ℂ)) =
      (star (x : d → ℂ) ⬝ᵥ (ψ : d → ℂ)) * star (star (x : d → ℂ) ⬝ᵥ (ψ : d → ℂ)) := by
    have hpure : ∀ i j : d, (MState.pure ψ).m i j = ψ i * star (ψ j) := fun _ _ => rfl
    simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hpure, Finset.mul_sum, Finset.sum_mul,
      star_sum, star_mul', star_star]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [ketProb, h1, ← complex_norm_sq_eq_re]

/-- Rank-1 core of **Lemma 1** in arbitrary finite dimension `d`:
for any unit vectors `x, z, ψ : Ket d` with `c = |⟨x|z⟩|²`, `a = |⟨x|ψ⟩|²`, `b = |⟨z|ψ⟩|²`:
`a + b ≤ 1 + √c` and `|a - b| ≤ √(1 - c)`. -/
theorem lemma1_pure {d : Type} [Fintype d] (x z ψ : Ket d) :
    let a := ‖star (x : d → ℂ) ⬝ᵥ (ψ : d → ℂ)‖ ^ 2
    let b := ‖star (z : d → ℂ) ⬝ᵥ (ψ : d → ℂ)‖ ^ 2
    let c := ketOverlap x z
    a + b ≤ 1 + Real.sqrt c ∧ |a - b| ≤ Real.sqrt (1 - c) := by
  intro a b c
  let u : ℂ := star (x : d → ℂ) ⬝ᵥ (ψ : d → ℂ)
  let α : ℂ := star (x : d → ℂ) ⬝ᵥ (z : d → ℂ)
  let zPerp : d → ℂ := fun i => z i - α * x i
  let ψPerp : d → ℂ := fun i => ψ i - u * x i
  have hx_norm : star (x : d → ℂ) ⬝ᵥ (x : d → ℂ) = 1 := ket_dot_self x
  have hz_norm : star (z : d → ℂ) ⬝ᵥ (z : d → ℂ) = 1 := ket_dot_self z
  have hψ_norm : star (ψ : d → ℂ) ⬝ᵥ (ψ : d → ℂ) = 1 := ket_dot_self ψ
  have hxz_perp : star (x : d → ℂ) ⬝ᵥ zPerp = 0 := by
    simp only [dotProduct, Pi.star_apply, zPerp, mul_sub, Finset.sum_sub_distrib]
    have hmul : ∑ i : d, star (x i) * (α * x i) = α * (star (x : d → ℂ) ⬝ᵥ (x : d → ℂ)) := by
      simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hmul, hx_norm, mul_one]
    exact sub_self α
  have hzPerp_norm : ∑ i : d, ‖zPerp i‖ ^ 2 = 1 - ‖α‖ ^ 2 := by
    have h1 : star zPerp ⬝ᵥ zPerp = 1 - ((‖α‖ ^ 2 : ℝ) : ℂ) := by
      have hzx : star (z : d → ℂ) ⬝ᵥ (x : d → ℂ) = star α := by
        simp [α, dotProduct, star_sum, mul_comm]
      calc
        star zPerp ⬝ᵥ zPerp
            = ∑ i : d, (star (z i) - star α * star (x i)) * (z i - α * x i) := by
              refine Finset.sum_congr rfl fun i _ => by
                simp only [Pi.star_apply, zPerp, star_sub, star_mul']
        _ = (star (z : d → ℂ) ⬝ᵥ (z : d → ℂ)) -
              α * (star (z : d → ℂ) ⬝ᵥ (x : d → ℂ)) -
              star α * (star (x : d → ℂ) ⬝ᵥ (z : d → ℂ)) +
              (star α * α) * (star (x : d → ℂ) ⬝ᵥ (x : d → ℂ)) := by
              simp only [dotProduct, Pi.star_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = 1 - α * star α - star α * α + star α * α * 1 := by rw [hz_norm, hx_norm, hzx]
        _ = 1 - ((‖α‖ ^ 2 : ℝ) : ℂ) := by
              have hmul : α * star α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by
                rw [complex_mul_star, Complex.ofReal_pow]
              have hmul' : star α * α = ((‖α‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hmul]
              rw [hmul, hmul']; ring
    have h2 : star zPerp ⬝ᵥ zPerp = ((∑ i : d, ‖zPerp i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Pi.star_apply]; rw [mul_comm, complex_mul_star, Complex.ofReal_pow]
    exact Complex.ofReal_injective (by rw [← h2, h1]; push_cast; rfl)
  have hψPerp_norm : ∑ i : d, ‖ψPerp i‖ ^ 2 = 1 - ‖u‖ ^ 2 := by
    have h1 : star ψPerp ⬝ᵥ ψPerp = 1 - ((‖u‖ ^ 2 : ℝ) : ℂ) := by
      have hψx : star (ψ : d → ℂ) ⬝ᵥ (x : d → ℂ) = star u := by
        simp [u, dotProduct, star_sum, mul_comm]
      calc
        star ψPerp ⬝ᵥ ψPerp
            = ∑ i : d, (star (ψ i) - star u * star (x i)) * (ψ i - u * x i) := by
              refine Finset.sum_congr rfl fun i _ => by
                simp only [Pi.star_apply, ψPerp, star_sub, star_mul']
        _ = (star (ψ : d → ℂ) ⬝ᵥ (ψ : d → ℂ)) -
              u * (star (ψ : d → ℂ) ⬝ᵥ (x : d → ℂ)) -
              star u * (star (x : d → ℂ) ⬝ᵥ (ψ : d → ℂ)) +
              (star u * u) * (star (x : d → ℂ) ⬝ᵥ (x : d → ℂ)) := by
              simp only [dotProduct, Pi.star_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
                ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = 1 - u * star u - star u * u + star u * u * 1 := by rw [hψ_norm, hx_norm, hψx]
        _ = 1 - ((‖u‖ ^ 2 : ℝ) : ℂ) := by
              have hmul : u * star u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by
                rw [complex_mul_star, Complex.ofReal_pow]
              have hmul' : star u * u = ((‖u‖ ^ 2 : ℝ) : ℂ) := by rw [mul_comm, hmul]
              rw [hmul, hmul']; ring
    have h2 : star ψPerp ⬝ᵥ ψPerp = ((∑ i : d, ‖ψPerp i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Pi.star_apply]; rw [mul_comm, complex_mul_star, Complex.ofReal_pow]
    exact Complex.ofReal_injective (by rw [← h2, h1]; push_cast; rfl)
  let w : ℂ := star zPerp ⬝ᵥ ψPerp
  have hzψ : star (z : d → ℂ) ⬝ᵥ (ψ : d → ℂ) = star α * u + w := by
    have hzP_x : star zPerp ⬝ᵥ (x : d → ℂ) = 0 := by
      have : star (star (x : d → ℂ) ⬝ᵥ zPerp) = star zPerp ⬝ᵥ (x : d → ℂ) := by
        simp [dotProduct, star_sum, mul_comm]
      rw [← this, hxz_perp, star_zero]
    have hx_ψP : star (x : d → ℂ) ⬝ᵥ ψPerp = 0 := by
      simp only [dotProduct, Pi.star_apply, ψPerp, mul_sub, Finset.sum_sub_distrib]
      have hmul : ∑ i : d, star (x i) * (u * x i) = u * (star (x : d → ℂ) ⬝ᵥ (x : d → ℂ)) := by
        simp only [dotProduct, Pi.star_apply, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => by ring
      rw [hmul, hx_norm, mul_one]; exact sub_self u
    calc
      star (z : d → ℂ) ⬝ᵥ (ψ : d → ℂ)
          = ∑ i : d, (star α * star (x i) + star (zPerp i)) * (u * x i + ψPerp i) := by
            refine Finset.sum_congr rfl fun i _ => by
              simp only [Pi.star_apply, zPerp, ψPerp, star_sub, star_mul']; ring
      _ = (star α * u) * (star (x : d → ℂ) ⬝ᵥ (x : d → ℂ)) +
            star α * (star (x : d → ℂ) ⬝ᵥ ψPerp) +
            u * (star zPerp ⬝ᵥ (x : d → ℂ)) + w := by
            simp only [dotProduct, Pi.star_apply, w, Finset.mul_sum, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun i _ => by ring
      _ = star α * u + w := by rw [hx_norm, hx_ψP, hzP_x]; ring
  have hw_cs : ‖w‖ ^ 2 ≤ (1 - ‖α‖ ^ 2) * (1 - ‖u‖ ^ 2) := by
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset d)
      (fun i => ‖zPerp i‖) (fun i => ‖ψPerp i‖)
    have hwn : ‖w‖ ≤ ∑ i : d, ‖zPerp i‖ * ‖ψPerp i‖ := by
      calc
        ‖w‖ = ‖∑ i : d, star (zPerp i) * ψPerp i‖ := rfl
        _ ≤ ∑ i : d, ‖star (zPerp i) * ψPerp i‖ := norm_sum_le _ _
        _ = ∑ i : d, ‖zPerp i‖ * ‖ψPerp i‖ := by
              refine Finset.sum_congr rfl fun i _ => by rw [norm_mul, norm_star]
    calc
      ‖w‖ ^ 2 ≤ (∑ i : d, ‖zPerp i‖ * ‖ψPerp i‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hwn 2
      _ ≤ (∑ i : d, ‖zPerp i‖ ^ 2) * (∑ i : d, ‖ψPerp i‖ ^ 2) := hcs
      _ = (1 - ‖α‖ ^ 2) * (1 - ‖u‖ ^ 2) := by rw [hzPerp_norm, hψPerp_norm]
  have hα_le1 : ‖α‖ ^ 2 ≤ 1 := by
    have : 0 ≤ ∑ i : d, ‖zPerp i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hzPerp_norm]
  have hu_le1 : ‖u‖ ^ 2 ≤ 1 := by
    have : 0 ≤ ∑ i : d, ‖ψPerp i‖ ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
    linarith [hψPerp_norm]
  have hsc : Real.sqrt c = ‖α‖ := by
    simp [c, ketOverlap, α]
  have hb_exp : b = ‖α‖ ^ 2 * ‖u‖ ^ 2 + ‖w‖ ^ 2 + 2 * (α * star u * w).re := by
    have hexp :
        (star α * u + w) * star (star α * u + w) =
          ((‖α‖ ^ 2 * ‖u‖ ^ 2 + ‖w‖ ^ 2 : ℝ) : ℂ) +
            (α * star u * w + star (α * star u * w)) := by
      simp only [star_add, star_mul', star_star]
      push_cast
      rw [← complex_mul_star α, ← complex_mul_star u, ← complex_mul_star w]
      ring
    have hre_add : (α * star u * w + star (α * star u * w)).re = 2 * (α * star u * w).re := by
      simp only [Complex.add_re, RCLike.star_def, Complex.conj_re]; ring
    calc
      b = ‖star α * u + w‖ ^ 2 := by simp [b, hzψ]
      _ = ((star α * u + w) * star (star α * u + w)).re := complex_norm_sq_eq_re _
      _ = ‖α‖ ^ 2 * ‖u‖ ^ 2 + ‖w‖ ^ 2 + 2 * (α * star u * w).re := by
            rw [hexp, Complex.add_re, Complex.ofReal_re, hre_add]
  have hcross : |(α * star u * w).re| ≤ ‖α‖ * ‖u‖ * ‖w‖ := by
    calc
      |(α * star u * w).re| ≤ ‖α * star u * w‖ := Complex.abs_re_le_norm _
      _ = ‖α‖ * ‖u‖ * ‖w‖ := by rw [norm_mul, norm_mul, norm_star]
  have ha_eq : a = ‖u‖ ^ 2 := rfl
  -- Part 1: a + b ≤ 1 + ‖α‖
  have hpart1 : a + b ≤ 1 + Real.sqrt c := by
    rw [hsc, ha_eq, hb_exp]
    have hre_le : (α * star u * w).re ≤ ‖α‖ * ‖u‖ * ‖w‖ := le_of_abs_le hcross
    have hα1_nn : 0 ≤ 1 - ‖α‖ := by nlinarith [norm_nonneg α, hα_le1]
    have hnonneg1 : 0 ≤ ‖α‖ * (1 - ‖α‖) * ‖u‖ ^ 2 := by positivity
    have hnonneg2 : 0 ≤ ‖α‖ * (1 + ‖α‖) * (1 - ‖u‖ ^ 2) :=
      mul_nonneg (mul_nonneg (norm_nonneg _) (by positivity)) (sub_nonneg.mpr hu_le1)
    have hsq_le :
        (2 * (‖α‖ * ‖u‖ * ‖w‖)) ^ 2 ≤
          (‖α‖ * (1 - ‖α‖) * ‖u‖ ^ 2 + ‖α‖ * (1 + ‖α‖) * (1 - ‖u‖ ^ 2)) ^ 2 := by
      have ham :
          4 * (‖α‖ * (1 - ‖α‖) * ‖u‖ ^ 2) * (‖α‖ * (1 + ‖α‖) * (1 - ‖u‖ ^ 2)) ≤
            (‖α‖ * (1 - ‖α‖) * ‖u‖ ^ 2 + ‖α‖ * (1 + ‖α‖) * (1 - ‖u‖ ^ 2)) ^ 2 := by
        nlinarith [sq_nonneg (‖α‖ * (1 - ‖α‖) * ‖u‖ ^ 2 - ‖α‖ * (1 + ‖α‖) * (1 - ‖u‖ ^ 2))]
      have h4 : (2 * (‖α‖ * ‖u‖ * ‖w‖)) ^ 2 = 4 * ‖α‖ ^ 2 * ‖u‖ ^ 2 * ‖w‖ ^ 2 := by ring
      have h5 : 4 * (‖α‖ * (1 - ‖α‖) * ‖u‖ ^ 2) * (‖α‖ * (1 + ‖α‖) * (1 - ‖u‖ ^ 2)) =
          4 * ‖α‖ ^ 2 * ‖u‖ ^ 2 * ((1 - ‖α‖ ^ 2) * (1 - ‖u‖ ^ 2)) := by ring
      have h6 : 4 * ‖α‖ ^ 2 * ‖u‖ ^ 2 * ‖w‖ ^ 2 ≤
          4 * ‖α‖ ^ 2 * ‖u‖ ^ 2 * ((1 - ‖α‖ ^ 2) * (1 - ‖u‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hw_cs (by positivity)
      linarith
    have h2 : 2 * (‖α‖ * ‖u‖ * ‖w‖) ≤
        ‖α‖ * (1 - ‖α‖) * ‖u‖ ^ 2 + ‖α‖ * (1 + ‖α‖) * (1 - ‖u‖ ^ 2) := by
      have hroot := Real.sqrt_le_sqrt hsq_le
      rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq (by linarith)] at hroot
    linarith
  -- Part 2: |a - b| ≤ √(1 - ‖α‖²)
  have hpart2 : |a - b| ≤ Real.sqrt (1 - c) := by
    have hsq : (a - b) ^ 2 ≤ 1 - ‖α‖ ^ 2 := by
      have hdiff_eq : a - b = (1 - ‖α‖ ^ 2) * ‖u‖ ^ 2 - ‖w‖ ^ 2 - 2 * (α * star u * w).re := by
        rw [ha_eq, hb_exp]; ring
      rw [hdiff_eq]
      set X := (1 - ‖α‖ ^ 2) * ‖u‖ ^ 2 - ‖w‖ ^ 2
      set Y := 2 * (α * star u * w).re
      have hY_abs : |Y| ≤ 2 * (‖α‖ * ‖u‖ * ‖w‖) := by
        simp only [Y, abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
        linarith
      by_cases hα1 : 1 - ‖α‖ ^ 2 = 0
      · have hw0 : ‖w‖ ^ 2 = 0 := by nlinarith [hw_cs, sq_nonneg ‖w‖]
        have hw0' : ‖w‖ = 0 := sq_eq_zero_iff.mp hw0
        have hY0 : Y = 0 := by
          have : |Y| ≤ 0 := by simpa [hw0'] using hY_abs
          exact abs_eq_zero.mp (le_antisymm this (abs_nonneg Y))
        have hX0 : X = 0 := by simp [X, hα1, hw0]
        rw [hX0, hY0, hα1]; norm_num
      · have h1m_pos : 0 < 1 - ‖α‖ ^ 2 := lt_of_le_of_ne (by linarith) (Ne.symm hα1)
        set β := Real.sqrt (1 - ‖α‖ ^ 2)
        have hβ_pos : 0 < β := Real.sqrt_pos.mpr h1m_pos
        have hβ_sq : β ^ 2 = 1 - ‖α‖ ^ 2 := Real.sq_sqrt h1m_pos.le
        set v := ‖w‖ / β
        have hv_nn : 0 ≤ v := div_nonneg (norm_nonneg _) hβ_pos.le
        have hw_eq : ‖w‖ = β * v := (mul_div_cancel₀ _ hβ_pos.ne').symm
        have huv : ‖u‖ ^ 2 + v ^ 2 ≤ 1 := by
          have h1 : β ^ 2 * v ^ 2 ≤ β ^ 2 * (1 - ‖u‖ ^ 2) := by
            rw [← mul_pow, ← hw_eq, hβ_sq]; exact hw_cs
          have h2 : v ^ 2 ≤ 1 - ‖u‖ ^ 2 := le_of_mul_le_mul_left h1 (sq_pos_of_pos hβ_pos)
          linarith
        have hX_eq : X = β ^ 2 * (‖u‖ ^ 2 - v ^ 2) := by
          dsimp only [X]
          rw [← hβ_sq, hw_eq]
          ring
        have hcs2 : (β * |‖u‖ ^ 2 - v ^ 2| + 2 * ‖α‖ * ‖u‖ * v) ^ 2 ≤
            (β ^ 2 + ‖α‖ ^ 2) * ((‖u‖ ^ 2 - v ^ 2) ^ 2 + (2 * ‖u‖ * v) ^ 2) := by
          have hsqd := sq_nonneg (β * (2 * ‖u‖ * v) - ‖α‖ * |‖u‖ ^ 2 - v ^ 2|)
          have habs_sq : |‖u‖ ^ 2 - v ^ 2| ^ 2 = (‖u‖ ^ 2 - v ^ 2) ^ 2 := sq_abs _
          nlinarith
        have hsum_sq : (β ^ 2 + ‖α‖ ^ 2) * ((‖u‖ ^ 2 - v ^ 2) ^ 2 + (2 * ‖u‖ * v) ^ 2) =
            (‖u‖ ^ 2 + v ^ 2) ^ 2 := by rw [hβ_sq]; ring
        have hbound : β * |‖u‖ ^ 2 - v ^ 2| + 2 * ‖α‖ * ‖u‖ * v ≤ 1 := by
          have hsq1 : (β * |‖u‖ ^ 2 - v ^ 2| + 2 * ‖α‖ * ‖u‖ * v) ^ 2 ≤ 1 ^ 2 := by
            rw [hsum_sq] at hcs2
            exact le_trans hcs2 (pow_le_pow_left₀ (by positivity) huv 2)
          have hroot := Real.sqrt_le_sqrt hsq1
          rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by norm_num)] at hroot
          exact hroot
        have habs_le : |X - Y| ≤ β * (β * |‖u‖ ^ 2 - v ^ 2| + 2 * ‖α‖ * ‖u‖ * v) := by
          have h1 : |X - Y| ≤ |X| + |Y| := abs_sub X Y
          have h2 : |X| = β ^ 2 * |‖u‖ ^ 2 - v ^ 2| := by
            rw [hX_eq, abs_mul, abs_of_nonneg (sq_nonneg β)]
          have h3 : |Y| ≤ 2 * ‖α‖ * ‖u‖ * (β * v) := by
            rw [← hw_eq]; linarith
          linarith
        have hfin : |X - Y| ≤ β :=
          le_trans habs_le (by simpa using mul_le_mul_of_nonneg_left hbound hβ_pos.le)
        have hsq_fin : (X - Y) ^ 2 ≤ β ^ 2 := by
          rw [← sq_abs]
          exact pow_le_pow_left₀ (abs_nonneg _) hfin 2
        rwa [hβ_sq] at hsq_fin
    calc
      |a - b| = Real.sqrt ((a - b) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
      _ ≤ Real.sqrt (1 - ‖α‖ ^ 2) := Real.sqrt_le_sqrt hsq
  exact ⟨hpart1, hpart2⟩

/-- Qubit lower bound of **Lemma 1** (`d = 2`) for pure states: `1 - √c ≤ a + b`. -/
theorem lemma1_pure_qubit_lower (x z ψ : Ket (Fin 2)) :
    let a := ‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψ : Fin 2 → ℂ)‖ ^ 2
    let b := ‖star (z : Fin 2 → ℂ) ⬝ᵥ (ψ : Fin 2 → ℂ)‖ ^ 2
    let c := ketOverlap x z
    1 - Real.sqrt c ≤ a + b := by
  have hcompl_x := qubit_parseval x ψ
  have hcompl_z := qubit_parseval z ψ
  have hoverlap : ketOverlap (qubitPerp x) (qubitPerp z) = ketOverlap x z := by
    have hp : star (qubitPerp x : Fin 2 → ℂ) ⬝ᵥ (qubitPerp z : Fin 2 → ℂ) =
        star (star (x : Fin 2 → ℂ) ⬝ᵥ (z : Fin 2 → ℂ)) := by
      have hx0 : qubitPerp x 0 = -star (x 1) := rfl
      have hx1 : qubitPerp x 1 = star (x 0) := rfl
      have hz0 : qubitPerp z 0 = -star (z 1) := rfl
      have hz1 : qubitPerp z 1 = star (z 0) := rfl
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, hx0, hx1, hz0, hz1, star_add,
        star_mul', star_neg, star_star]
      ring
    simp only [ketOverlap, hp, norm_star]
  have hup := (lemma1_pure (qubitPerp x) (qubitPerp z) ψ).1
  rw [hoverlap] at hup
  linarith

private lemma ketProb_spectral {d : Type} [Fintype d] [DecidableEq d] (ρ : MState d) :
    ∃ ψs : d → Ket d, ∀ y : Ket d,
      ketProb ρ y = ∑ i : d, (ρ.spectrum i : ℝ) * ‖star (y : d → ℂ) ⬝ᵥ (ψs i : d → ℂ)‖ ^ 2 := by
  obtain ⟨ψs, hspec⟩ := ρ.spectralDecomposition
  refine ⟨ψs, fun y => ?_⟩
  have hm : ρ.m = ∑ i : d, ((ρ.spectrum i : ℝ) : ℂ) • (MState.pure (ψs i)).m := by
    have h := congrArg HermitianMat.mat hspec
    change ρ.M.mat = _
    rw [h, HermitianMat.mat_finset_sum]
    rfl
  rw [ketProb, hm, Matrix.sum_mulVec, dotProduct_sum, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero]
  rw [← ketProb, ketProb_pure]

/-- **Lemma 1 (Sec. III, full mixed-state statement in arbitrary finite dimension `d`)**:
For any density matrix `ρ : MState d` and any two unit vectors `x, z : Ket d`,
`a + b ≤ 1 + √c` and `|a - b| ≤ √(1 - c)` where `a = ⟨x|ρ|x⟩`, `b = ⟨z|ρ|z⟩`, `c = |⟨x|z⟩|²`. -/
theorem lemma1_mixed {d : Type} [Fintype d] [DecidableEq d]
    (ρ : MState d) (x z : Ket d) :
    let a := ketProb ρ x
    let b := ketProb ρ z
    let c := ketOverlap x z
    a + b ≤ 1 + Real.sqrt c ∧ |a - b| ≤ Real.sqrt (1 - c) := by
  intro a b c
  obtain ⟨ψs, hprob⟩ := ketProb_spectral ρ
  have ha : a = ∑ i : d, (ρ.spectrum i : ℝ) * ‖star (x : d → ℂ) ⬝ᵥ (ψs i : d → ℂ)‖ ^ 2 := hprob x
  have hb : b = ∑ i : d, (ρ.spectrum i : ℝ) * ‖star (z : d → ℂ) ⬝ᵥ (ψs i : d → ℂ)‖ ^ 2 := hprob z
  have hw_nonneg : ∀ i : d, 0 ≤ (ρ.spectrum i : ℝ) := fun i => (ρ.spectrum i).2.1
  have hw_sum : ∑ i : d, (ρ.spectrum i : ℝ) = 1 := ρ.spectrum.normalized
  constructor
  · calc
      a + b = ∑ i : d, (ρ.spectrum i : ℝ) *
          (‖star (x : d → ℂ) ⬝ᵥ (ψs i : d → ℂ)‖ ^ 2 +
            ‖star (z : d → ℂ) ⬝ᵥ (ψs i : d → ℂ)‖ ^ 2) := by
        rw [ha, hb, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : d, (ρ.spectrum i : ℝ) * (1 + Real.sqrt c) :=
        Finset.sum_le_sum fun i _ =>
          mul_le_mul_of_nonneg_left (lemma1_pure x z (ψs i)).1 (hw_nonneg i)
      _ = 1 + Real.sqrt c := by rw [← Finset.sum_mul, hw_sum, one_mul]
  · calc
      |a - b| = |∑ i : d, (ρ.spectrum i : ℝ) *
          (‖star (x : d → ℂ) ⬝ᵥ (ψs i : d → ℂ)‖ ^ 2 -
            ‖star (z : d → ℂ) ⬝ᵥ (ψs i : d → ℂ)‖ ^ 2)| := by
        rw [ha, hb, ← Finset.sum_sub_distrib]
        congr 1; refine Finset.sum_congr rfl fun i _ => by ring
      _ ≤ ∑ i : d, |(ρ.spectrum i : ℝ) *
          (‖star (x : d → ℂ) ⬝ᵥ (ψs i : d → ℂ)‖ ^ 2 -
            ‖star (z : d → ℂ) ⬝ᵥ (ψs i : d → ℂ)‖ ^ 2)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i : d, (ρ.spectrum i : ℝ) * Real.sqrt (1 - c) := by
        refine Finset.sum_le_sum fun i _ => ?_
        rw [abs_mul, abs_of_nonneg (hw_nonneg i)]
        exact mul_le_mul_of_nonneg_left (lemma1_pure x z (ψs i)).2 (hw_nonneg i)
      _ = Real.sqrt (1 - c) := by rw [← Finset.sum_mul, hw_sum, one_mul]

/-- **Lemma 1 (Sec. III, qubit `d = 2` lower bound for mixed states)**:
`1 - √c ≤ a + b` for every qubit state `ρ : MState (Fin 2)`. -/
theorem lemma1_mixed_qubit_lower (ρ : MState (Fin 2)) (x z : Ket (Fin 2)) :
    1 - Real.sqrt (ketOverlap x z) ≤ ketProb ρ x + ketProb ρ z := by
  obtain ⟨ψs, hprob⟩ := ketProb_spectral ρ
  have hw_nonneg : ∀ i : Fin 2, 0 ≤ (ρ.spectrum i : ℝ) := fun i => (ρ.spectrum i).2.1
  have hw_sum : ∑ i : Fin 2, (ρ.spectrum i : ℝ) = 1 := ρ.spectrum.normalized
  calc
    1 - Real.sqrt (ketOverlap x z)
        = ∑ i : Fin 2, (ρ.spectrum i : ℝ) * (1 - Real.sqrt (ketOverlap x z)) := by
          rw [← Finset.sum_mul, hw_sum, one_mul]
    _ ≤ ∑ i : Fin 2, (ρ.spectrum i : ℝ) *
          (‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψs i : Fin 2 → ℂ)‖ ^ 2 +
            ‖star (z : Fin 2 → ℂ) ⬝ᵥ (ψs i : Fin 2 → ℂ)‖ ^ 2) :=
          Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (lemma1_pure_qubit_lower x z (ψs i)) (hw_nonneg i)
    _ = ketProb ρ x + ketProb ρ z := by
          rw [hprob x, hprob z, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring

end BinaryEntropyAndLemma1

section Theorem1RelativeEntropyCoherence

/-- Normalized Choi state `ρ_Φ = (1/2) J_Φ ∈ MState (Fin 2 × Fin 2)` of a qubit quantum channel
`Φ : CPTPMap (Fin 2) (Fin 2)` (Eq. (4)). -/
def choiState (Φ : CPTPMap (Fin 2) (Fin 2)) : MState (Fin 2 × Fin 2) where
  M := ((1 / 2 : ℝ) • ⟨Φ.choi, Φ.choi_PSD_of_CPTP.isHermitian⟩)
  nonneg := HermitianMat.zero_le_iff.mpr (by
    change ((1 / 2 : ℝ) • Φ.choi).PosSemidef
    exact Φ.choi_PSD_of_CPTP.smul (show (0 : ℝ) ≤ 1 / 2 by norm_num))
  tr := by
    have htr : Φ.choi.trace = 2 := by simp
    change (((1 / 2 : ℝ) • Φ.choi).trace).re = 1
    rw [Matrix.trace_smul, htr]
    norm_num

/-- Computational-basis pure qubit ket `|j⟩` (`j : Fin 2`). -/
def compKet (j : Fin 2) : Ket (Fin 2) :=
  ⟨fun i => if i = j then 1 else 0, by
    fin_cases j <;> simp [Fin.sum_univ_two]⟩

/-- Qubit output state `Φ(|j⟩⟨j|) : MState (Fin 2)` for `j : Fin 2`. -/
def channelOutput (Φ : CPTPMap (Fin 2) (Fin 2)) (j : Fin 2) : MState (Fin 2) :=
  Φ (MState.pure (compKet j))

/-- Diagonal entropy `S(diag_X(J_Φ / 2))` of a qubit channel's Choi state in a qubit measurement
basis `{|x⟩, |x⊥⟩}` (Eq. (10)–(11)):
`S(diag_X(J_Φ / 2)) = (1/2) (H_bin(a₁) + H_bin(a₂)) + log 2`,
where `a₁ = ⟨x|Φ(|0⟩⟨0|)|x⟩` and `a₂ = ⟨x|Φ(|1⟩⟨1|)|x⟩`. -/
def diagChoiEntropy (Φ : CPTPMap (Fin 2) (Fin 2)) (x : Ket (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (binEnt (ketProb (channelOutput Φ 0) x) +
    binEnt (ketProb (channelOutput Φ 1) x)) + Real.log 2

/-- Relative entropy of coherence of a qubit quantum channel `Φ` with respect to a measurement
basis determined by `|x⟩` (Eq. (9)):
`C_rel^X(Φ) = S(diag_X(J_Φ / 2)) - Sᵥₙ(J_Φ / 2)`. -/
def channelRelEntCoherence (Φ : CPTPMap (Fin 2) (Fin 2)) (x : Ket (Fin 2)) : ℝ :=
  diagChoiEntropy Φ x - Sᵥₙ (choiState Φ)

/-- Exact identity verifying Eq. (10)–(11): the Shannon entropy of the 4 diagonal entries
`{a₁/2, (1-a₁)/2, a₂/2, (1-a₂)/2}` of `diag_X(J_Φ / 2)` equals `diagChoiEntropy Φ x`. -/
theorem diagChoiEntropy_eq_four_term_entropy (a₁ a₂ : ℝ)
    (ha₁0 : 0 ≤ a₁) (ha₁1 : a₁ ≤ 1) (ha₂0 : 0 ≤ a₂) (ha₂1 : a₂ ≤ 1) :
    Real.negMulLog (a₁ / 2) + Real.negMulLog ((1 - a₁) / 2) +
      Real.negMulLog (a₂ / 2) + Real.negMulLog ((1 - a₂) / 2) =
      (1 / 2 : ℝ) * (binEnt a₁ + binEnt a₂) + Real.log 2 := by
  have hdiv : ∀ p : ℝ, 0 ≤ p →
      Real.negMulLog (p / 2) = (1 / 2 : ℝ) * Real.negMulLog p + (p / 2) * Real.log 2 := by
    intro p hp
    rcases eq_or_lt_of_le hp with rfl | hpos
    · simp [Real.negMulLog]
    · simp only [Real.negMulLog, Real.log_div hpos.ne' two_ne_zero]
      ring
  rw [hdiv a₁ ha₁0, hdiv (1 - a₁) (by linarith), hdiv a₂ ha₂0, hdiv (1 - a₂) (by linarith)]
  simp only [binEnt]
  ring

lemma ketProb_mem_Icc (ρ : MState (Fin 2)) (x : Ket (Fin 2)) :
    0 ≤ ketProb ρ x ∧ ketProb ρ x ≤ 1 := by
  obtain ⟨ψs, hprob⟩ := ketProb_spectral ρ
  rw [hprob x]
  constructor
  · exact Finset.sum_nonneg fun i _ => mul_nonneg (ρ.spectrum i).2.1 (sq_nonneg _)
  · have hcs : ∀ i : Fin 2, ‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψs i : Fin 2 → ℂ)‖ ^ 2 ≤ 1 := by
      intro i
      have h1 := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 2))
        (fun k => ‖x k‖) (fun k => ‖ψs i k‖)
      have h2 : ‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψs i : Fin 2 → ℂ)‖ ≤
          ∑ k : Fin 2, ‖x k‖ * ‖ψs i k‖ := by
        calc
          ‖∑ k : Fin 2, star (x k) * ψs i k‖ ≤ ∑ k : Fin 2, ‖star (x k) * ψs i k‖ :=
            norm_sum_le _ _
          _ = ∑ k : Fin 2, ‖x k‖ * ‖ψs i k‖ := by
            refine Finset.sum_congr rfl fun k _ => by rw [norm_mul, norm_star]
      calc
        ‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψs i : Fin 2 → ℂ)‖ ^ 2
            ≤ (∑ k : Fin 2, ‖x k‖ * ‖ψs i k‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h2 2
        _ ≤ (∑ k : Fin 2, ‖x k‖ ^ 2) * (∑ k : Fin 2, ‖ψs i k‖ ^ 2) := h1
        _ = 1 := by rw [ket_sum_norm_sq x, ket_sum_norm_sq (ψs i), mul_one]
    calc
      ∑ i : Fin 2, (ρ.spectrum i : ℝ) * ‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψs i : Fin 2 → ℂ)‖ ^ 2
          ≤ ∑ i : Fin 2, (ρ.spectrum i : ℝ) * 1 :=
        Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcs i) (ρ.spectrum i).2.1
      _ = 1 := by simp [ρ.spectrum.normalized]

/-- **Theorem 1 (Eq. (7))**: For every qubit quantum channel `Φ : CPTPMap (Fin 2) (Fin 2)` and
any two qubit measurement bases `X = {|x⟩, |x⊥⟩}` and `Z = {|z⟩, |z⊥⟩}` with maximum overlap
`cmax = |⟨x|z⟩|² ∈ [1/2, 1]`,
`C_rel^X(Φ) + C_rel^Z(Φ) ≥ H_bin(√cmax) - 2 Sᵥₙ(J_Φ / 2) + 2 log 2`. -/
theorem theorem1_channel_relEnt_coherence_UR (Φ : CPTPMap (Fin 2) (Fin 2))
    (x z : Ket (Fin 2)) (hc_lo : (1 / 2 : ℝ) ≤ ketOverlap x z) :
    binEnt (Real.sqrt (ketOverlap x z)) - 2 * Sᵥₙ (choiState Φ) + 2 * Real.log 2 ≤
      channelRelEntCoherence Φ x + channelRelEntCoherence Φ z := by
  have hc_hi : ketOverlap x z ≤ 1 := by
    have h := ketProb_mem_Icc (MState.pure z) x
    simpa [ketProb_pure, ketOverlap] using h.2
  have h1 := binEnt_add_ge_binEnt_sqrt hc_lo hc_hi
    (ketProb_mem_Icc (channelOutput Φ 0) x).1 (ketProb_mem_Icc (channelOutput Φ 0) x).2
    (ketProb_mem_Icc (channelOutput Φ 0) z).1 (ketProb_mem_Icc (channelOutput Φ 0) z).2
    (lemma1_mixed_qubit_lower (channelOutput Φ 0) x z)
    (lemma1_mixed (channelOutput Φ 0) x z).1
    (lemma1_mixed (channelOutput Φ 0) x z).2
  have h2 := binEnt_add_ge_binEnt_sqrt hc_lo hc_hi
    (ketProb_mem_Icc (channelOutput Φ 1) x).1 (ketProb_mem_Icc (channelOutput Φ 1) x).2
    (ketProb_mem_Icc (channelOutput Φ 1) z).1 (ketProb_mem_Icc (channelOutput Φ 1) z).2
    (lemma1_mixed_qubit_lower (channelOutput Φ 1) x z)
    (lemma1_mixed (channelOutput Φ 1) x z).1
    (lemma1_mixed (channelOutput Φ 1) x z).2
  simp only [channelRelEntCoherence, diagChoiEntropy]
  linarith

/-- **Saturation Criterion Eq. (16)** for Theorem 1:
If for each `j ∈ {0, 1}`, `a_j + b_j = |a_j - b_j| = 1 - √cmax`, then Theorem 1 holds with
exact equality. -/
theorem theorem1_saturation_eq16 (Φ : CPTPMap (Fin 2) (Fin 2)) (x z : Ket (Fin 2))
    (hsat : ∀ j : Fin 2,
      ketProb (channelOutput Φ j) x + ketProb (channelOutput Φ j) z =
        1 - Real.sqrt (ketOverlap x z) ∧
      |ketProb (channelOutput Φ j) x - ketProb (channelOutput Φ j) z| =
        1 - Real.sqrt (ketOverlap x z)) :
    channelRelEntCoherence Φ x + channelRelEntCoherence Φ z =
      binEnt (Real.sqrt (ketOverlap x z)) - 2 * Sᵥₙ (choiState Φ) + 2 * Real.log 2 := by
  have heq : ∀ j : Fin 2,
      binEnt (ketProb (channelOutput Φ j) x) + binEnt (ketProb (channelOutput Φ j) z) =
        binEnt (Real.sqrt (ketOverlap x z)) := by
    intro j
    obtain ⟨hsum, hdiff⟩ := hsat j
    rcases le_total (ketProb (channelOutput Φ j) z) (ketProb (channelOutput Φ j) x) with hle | hle
    · rw [abs_of_nonneg (by linarith)] at hdiff
      have hz0 : ketProb (channelOutput Φ j) z = 0 := by linarith
      have hx : ketProb (channelOutput Φ j) x = 1 - Real.sqrt (ketOverlap x z) := by linarith
      rw [hz0, hx, binEnt_zero, add_zero, binEnt_symm]
    · rw [abs_of_nonpos (by linarith)] at hdiff
      have hx0 : ketProb (channelOutput Φ j) x = 0 := by linarith
      have hz : ketProb (channelOutput Φ j) z = 1 - Real.sqrt (ketOverlap x z) := by linarith
      rw [hx0, hz, binEnt_zero, zero_add, binEnt_symm]
  simp only [channelRelEntCoherence, diagChoiEntropy]
  have h0 := heq 0
  have h1 := heq 1
  linarith

end Theorem1RelativeEntropyCoherence

section Lemma2AndTheorem2UnitaryL1Coherence

/-- **Lemma 2 (Sec. IV, Spherical Triangle Sine Inequality)**:
For any three unit vectors `u, v, w ∈ ℝ³` with pairwise angles
`α = arccos(u · w)`, `β = arccos(v · w)`, `γ = arccos(u · v)` in `[0, π]`,
we have `sin α + sin β ≥ sin γ`. -/
theorem lemma2_spherical_sine_ineq (u v w : Fin 3 → ℝ)
    (hu : ∑ i : Fin 3, u i ^ 2 = 1) (hv : ∑ i : Fin 3, v i ^ 2 = 1)
    (hw : ∑ i : Fin 3, w i ^ 2 = 1) :
    let α := Real.arccos (∑ i : Fin 3, u i * w i)
    let β := Real.arccos (∑ i : Fin 3, v i * w i)
    let γ := Real.arccos (∑ i : Fin 3, u i * v i)
    Real.sin γ ≤ Real.sin α + Real.sin β := by
  intro α β γ
  set x := ∑ i : Fin 3, u i * w i
  set y := ∑ i : Fin 3, v i * w i
  set z := ∑ i : Fin 3, u i * v i
  have hdot_le : ∀ a b : Fin 3 → ℝ, (∑ i, a i ^ 2 = 1) → (∑ i, b i ^ 2 = 1) →
      |∑ i : Fin 3, a i * b i| ≤ 1 := by
    intro a b ha hb
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) a b
    rw [ha, hb, mul_one, ← sq_abs] at hcs
    nlinarith [abs_nonneg (∑ i : Fin 3, a i * b i)]
  have hx_mem : x ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hdot_le u w hu hw)
  have hy_mem : y ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hdot_le v w hv hw)
  have hz_mem : z ∈ Set.Icc (-1 : ℝ) 1 := abs_le.mp (hdot_le u v hu hv)
  have hcα : Real.cos α = x := Real.cos_arccos hx_mem.1 hx_mem.2
  have hcβ : Real.cos β = y := Real.cos_arccos hy_mem.1 hy_mem.2
  have hcγ : Real.cos γ = z := Real.cos_arccos hz_mem.1 hz_mem.2
  have hsα : Real.sin α = Real.sqrt (1 - x ^ 2) := Real.sin_arccos x
  have hsβ : Real.sin β = Real.sqrt (1 - y ^ 2) := Real.sin_arccos y
  have hgram : (z - x * y) ^ 2 ≤ (1 - x ^ 2) * (1 - y ^ 2) := by
    let uP : Fin 3 → ℝ := fun i => u i - x * w i
    let vP : Fin 3 → ℝ := fun i => v i - y * w i
    have huP : ∑ i : Fin 3, uP i ^ 2 = 1 - x ^ 2 := by
      calc
        ∑ i : Fin 3, (u i - x * w i) ^ 2
            = (∑ i, u i ^ 2) - 2 * x * (∑ i, u i * w i) + x ^ 2 * (∑ i, w i ^ 2) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = 1 - x ^ 2 := by rw [hu, hw]; simp only [x]; ring
    have hvP : ∑ i : Fin 3, vP i ^ 2 = 1 - y ^ 2 := by
      calc
        ∑ i : Fin 3, (v i - y * w i) ^ 2
            = (∑ i, v i ^ 2) - 2 * y * (∑ i, v i * w i) + y ^ 2 * (∑ i, w i ^ 2) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = 1 - y ^ 2 := by rw [hv, hw]; simp only [y]; ring
    have hdotP : ∑ i : Fin 3, uP i * vP i = z - x * y := by
      calc
        ∑ i : Fin 3, (u i - x * w i) * (v i - y * w i)
            = (∑ i, u i * v i) - y * (∑ i, u i * w i) - x * (∑ i, v i * w i) +
                x * y * (∑ i, w i ^ 2) := by
              simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun i _ => by ring
        _ = z - x * y := by rw [hw]; simp only [x, y, z]; ring
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset (Fin 3)) uP vP
    rwa [hdotP, huP, hvP] at hcs
  have hcos_bounds : Real.cos (α + β) ≤ Real.cos γ ∧ Real.cos γ ≤ Real.cos (α - β) := by
    rw [Real.cos_add, Real.cos_sub, hcα, hcβ, hcγ, hsα, hsβ]
    have hprod_nn : 0 ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) :=
      mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
    have hprod_sq : (Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2)) ^ 2 =
        (1 - x ^ 2) * (1 - y ^ 2) := by
      rw [mul_pow, Real.sq_sqrt (by nlinarith [hx_mem.1, hx_mem.2]),
        Real.sq_sqrt (by nlinarith [hy_mem.1, hy_mem.2])]
    have habs : |z - x * y| ≤ Real.sqrt (1 - x ^ 2) * Real.sqrt (1 - y ^ 2) := by
      nlinarith [sq_abs (z - x * y)]
    exact ⟨by linarith [(abs_le.mp habs).1], by linarith [(abs_le.mp habs).2]⟩
  have hα0 : 0 ≤ α := Real.arccos_nonneg _
  have hαπ : α ≤ Real.pi := Real.arccos_le_pi _
  have hβ0 : 0 ≤ β := Real.arccos_nonneg _
  have hβπ : β ≤ Real.pi := Real.arccos_le_pi _
  have hγ0 : 0 ≤ γ := Real.arccos_nonneg _
  have hγπ : γ ≤ Real.pi := Real.arccos_le_pi _
  have hab_le_γ : |α - β| ≤ γ := by
    have hcos_abs : Real.cos |α - β| = Real.cos (α - β) := by
      rcases le_total β α with h | h
      · rw [abs_of_nonneg (by linarith)]
      · rw [abs_of_nonpos (by linarith), Real.cos_neg]
    exact (Real.strictAntiOn_cos.le_iff_ge
      (show γ ∈ Set.Icc 0 Real.pi by exact ⟨hγ0, hγπ⟩)
      (show |α - β| ∈ Set.Icc 0 Real.pi by exact ⟨abs_nonneg _, abs_le.mpr ⟨by linarith, by linarith⟩⟩)).mp
      (by rw [hcos_abs]; exact hcos_bounds.2)
  have hγ_le_add : γ ≤ α + β := by
    by_cases hsum : α + β ≤ Real.pi
    · exact (Real.strictAntiOn_cos.le_iff_ge
        (show α + β ∈ Set.Icc 0 Real.pi by exact ⟨by linarith, hsum⟩)
        (show γ ∈ Set.Icc 0 Real.pi by exact ⟨hγ0, hγπ⟩)).mp hcos_bounds.1
    · linarith
  have hsum_le_2pi : α + β + γ ≤ 2 * Real.pi := by
    by_cases hsum : α + β ≤ Real.pi
    · linarith
    · have h2pi_cos : Real.cos (2 * Real.pi - (α + β)) = Real.cos (α + β) := by
        rw [Real.cos_sub, Real.cos_two_pi, Real.sin_two_pi]; ring
      have h_le : γ ≤ 2 * Real.pi - (α + β) :=
        (Real.strictAntiOn_cos.le_iff_ge
          (show 2 * Real.pi - (α + β) ∈ Set.Icc 0 Real.pi by constructor <;> linarith)
          (show γ ∈ Set.Icc 0 Real.pi by exact ⟨hγ0, hγπ⟩)).mp (by rw [h2pi_cos]; exact hcos_bounds.1)
      linarith
  have hsin_prod : Real.sin α + Real.sin β =
      2 * Real.sin ((α + β) / 2) * Real.cos ((α - β) / 2) := by
    have h1 : α = (α + β) / 2 + (α - β) / 2 := by ring
    have h2 : β = (α + β) / 2 - (α - β) / 2 := by ring
    calc
      Real.sin α + Real.sin β
          = Real.sin ((α + β) / 2 + (α - β) / 2) + Real.sin ((α + β) / 2 - (α - β) / 2) := by
            rw [← h1, ← h2]
      _ = 2 * Real.sin ((α + β) / 2) * Real.cos ((α - β) / 2) := by
            rw [Real.sin_add, Real.sin_sub]; ring
  have hsin_γ : Real.sin γ = 2 * Real.sin (γ / 2) * Real.cos (γ / 2) := by
    have h := Real.sin_two_mul (γ / 2)
    have h2 : 2 * (γ / 2) = γ := by ring
    rw [h2] at h
    exact h
  have hcos_ge : Real.cos (γ / 2) ≤ Real.cos ((α - β) / 2) := by
    have hcos_abs : Real.cos (|α - β| / 2) = Real.cos ((α - β) / 2) := by
      rcases le_total β α with h | h
      · rw [abs_of_nonneg (by linarith)]
      · rw [abs_of_nonpos (by linarith), neg_div, Real.cos_neg]
    rw [← hcos_abs]
    exact Real.strictAntiOn_cos.antitoneOn
      (show |α - β| / 2 ∈ Set.Icc 0 Real.pi by constructor <;> linarith [abs_nonneg (α - β)])
      (show γ / 2 ∈ Set.Icc 0 Real.pi by constructor <;> linarith)
      (by linarith)
  have hsin_ge : Real.sin (γ / 2) ≤ Real.sin ((α + β) / 2) := by
    by_cases hmid : (α + β) / 2 ≤ Real.pi / 2
    · exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) hmid (by linarith)
    · rw [← Real.sin_pi_sub ((α + β) / 2)]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two (by linarith) (by linarith) (by linarith)
  have hsin_γ_nn : 0 ≤ Real.sin (γ / 2) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hcos_γ_nn : 0 ≤ Real.cos (γ / 2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith, by linarith⟩
  rw [hsin_prod, hsin_γ]
  nlinarith

/-- Bloch vector `r(ψ) ∈ S² ⊂ ℝ³` of a qubit pure state `ψ : Ket (Fin 2)`:
`r = (2 Re(ψ₀* ψ₁), 2 Im(ψ₀* ψ₁), |ψ₀|² - |ψ₁|²)`. -/
def blochVec (ψ : Ket (Fin 2)) : Fin 3 → ℝ :=
  fun i => match i with
    | 0 => 2 * (star (ψ 0) * ψ 1).re
    | 1 => 2 * (star (ψ 0) * ψ 1).im
    | 2 => ‖ψ 0‖ ^ 2 - ‖ψ 1‖ ^ 2

/-- Every qubit pure state has a unit-norm Bloch vector `‖r(ψ)‖² = 1`. -/
lemma blochVec_norm_sq (ψ : Ket (Fin 2)) : ∑ i : Fin 3, (blochVec ψ i) ^ 2 = 1 := by
  have hn : ‖ψ 0‖ ^ 2 + ‖ψ 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using ket_sum_norm_sq ψ
  have hsq : (star (ψ 0) * ψ 1).re ^ 2 + (star (ψ 0) * ψ 1).im ^ 2 = ‖ψ 0‖ ^ 2 * ‖ψ 1‖ ^ 2 := by
    have h1 : (star (ψ 0) * ψ 1).re ^ 2 + (star (ψ 0) * ψ 1).im ^ 2 = ‖star (ψ 0) * ψ 1‖ ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring
    rw [h1, norm_mul, norm_star, mul_pow]
  simp only [Fin.sum_univ_three, blochVec]
  nlinarith

/-- Bloch dot product identity: `r(x) · r(y) = 2 |⟨x|y⟩|² - 1`. -/
lemma blochVec_dot (x y : Ket (Fin 2)) :
    ∑ i : Fin 3, blochVec x i * blochVec y i = 2 * ketOverlap x y - 1 := by
  have hx : ‖x 0‖ ^ 2 + ‖x 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using ket_sum_norm_sq x
  have hy : ‖y 0‖ ^ 2 + ‖y 1‖ ^ 2 = 1 := by simpa [Fin.sum_univ_two] using ket_sum_norm_sq y
  have hover : ketOverlap x y =
      ‖x 0‖ ^ 2 * ‖y 0‖ ^ 2 + ‖x 1‖ ^ 2 * ‖y 1‖ ^ 2 +
        2 * (star (x 0) * y 0 * (x 1 * star (y 1))).re := by
    have hsq : ketOverlap x y = ((star (x 0) * y 0 + star (x 1) * y 1) *
        star (star (x 0) * y 0 + star (x 1) * y 1)).re := by
      simp only [ketOverlap, dotProduct, Fin.sum_univ_two]
      exact complex_norm_sq_eq_re _
    have hexp :
        (star (x 0) * y 0 + star (x 1) * y 1) * star (star (x 0) * y 0 + star (x 1) * y 1) =
          ((‖x 0‖ ^ 2 * ‖y 0‖ ^ 2 + ‖x 1‖ ^ 2 * ‖y 1‖ ^ 2 : ℝ) : ℂ) +
            (star (x 0) * y 0 * (x 1 * star (y 1)) +
              star (star (x 0) * y 0 * (x 1 * star (y 1)))) := by
      simp only [star_add, star_mul', star_star]
      push_cast
      rw [← complex_mul_star (x 0), ← complex_mul_star (x 1),
        ← complex_mul_star (y 0), ← complex_mul_star (y 1)]
      ring
    have hre : (star (x 0) * y 0 * (x 1 * star (y 1)) +
        star (star (x 0) * y 0 * (x 1 * star (y 1)))).re =
        2 * (star (x 0) * y 0 * (x 1 * star (y 1))).re := by
      simp only [Complex.add_re, RCLike.star_def, Complex.conj_re]; ring
    rw [hsq, hexp, Complex.add_re, Complex.ofReal_re, hre]
  have hcross :
      (star (x 0) * x 1).re * (star (y 0) * y 1).re +
        (star (x 0) * x 1).im * (star (y 0) * y 1).im =
        (star (x 0) * y 0 * (x 1 * star (y 1))).re := by
    set a : ℂ := star (x 0) * x 1
    set b : ℂ := star (y 0) * y 1
    have h1 : a * star b = star (x 0) * y 0 * (x 1 * star (y 1)) := by
      simp only [a, b, star_mul', star_star]; ring
    calc
      a.re * b.re + a.im * b.im = (a * star b).re := by
        rw [Complex.mul_re a (star b), RCLike.star_def, Complex.conj_re, Complex.conj_im]; ring
      _ = (star (x 0) * y 0 * (x 1 * star (y 1))).re := by rw [h1]
  simp only [Fin.sum_univ_three, blochVec]
  rw [hover]
  nlinarith

/-- Bloch sine identity: `sin (arccos (r(x) · r(y))) = 2 √(|⟨x|y⟩|² (1 - |⟨x|y⟩|²))`. -/
lemma sin_arccos_blochVec_dot (x y : Ket (Fin 2)) :
    Real.sin (Real.arccos (∑ i : Fin 3, blochVec x i * blochVec y i)) =
      2 * Real.sqrt (ketOverlap x y * (1 - ketOverlap x y)) := by
  rw [blochVec_dot, Real.sin_arccos]
  have h : 1 - (2 * ketOverlap x y - 1) ^ 2 = 4 * (ketOverlap x y * (1 - ketOverlap x y)) := by
    ring
  rw [h, Real.sqrt_mul (by norm_num)]
  have : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  rw [this]

/-- Ket rotated by a qubit unitary `M : 𝐔[Fin 2]`: `|M ψ⟩ = M *ᵥ ψ`. -/
def unitaryKet (M : 𝐔[Fin 2]) (ψ : Ket (Fin 2)) : Ket (Fin 2) :=
  ⟨M.val *ᵥ (ψ : Fin 2 → ℂ), by
    have h1 : star (M.val *ᵥ (ψ : Fin 2 → ℂ)) ⬝ᵥ (M.val *ᵥ (ψ : Fin 2 → ℂ)) = 1 := by
      rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul]
      have hU : M.valᴴ * M.val = 1 := by rw [← Matrix.star_eq_conjTranspose]; exact M.2.1
      rw [hU, Matrix.vecMul_one, ket_dot_self ψ]
    have h2 : star (M.val *ᵥ (ψ : Fin 2 → ℂ)) ⬝ᵥ (M.val *ᵥ (ψ : Fin 2 → ℂ)) =
        ((∑ i : Fin 2, ‖(M.val *ᵥ (ψ : Fin 2 → ℂ)) i‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun i _ => by
        simp only [Pi.star_apply]
        rw [mul_comm, complex_mul_star, Complex.ofReal_pow]
    exact Complex.ofReal_injective (by rw [← h2, h1, Complex.ofReal_one])⟩

/-- `l₁`-norm of coherence of the Choi state `(1/2) J_{Φ_M}` of a qubit unitary channel
`Φ_M(ρ) = M ρ M†` in orthonormal basis `X = {|x⟩, |x⊥⟩}` (Eqs. (24)–(25)). -/
def unitaryChannelL1Coherence (M : 𝐔[Fin 2]) (x : Ket (Fin 2)) : ℝ :=
  let u := ‖star (x : Fin 2 → ℂ) ⬝ᵥ (unitaryKet M (compKet 0) : Fin 2 → ℂ)‖
  let v := ‖star (qubitPerp x : Fin 2 → ℂ) ⬝ᵥ (unitaryKet M (compKet 0) : Fin 2 → ℂ)‖
  let w := ‖star (x : Fin 2 → ℂ) ⬝ᵥ (unitaryKet M (compKet 1) : Fin 2 → ℂ)‖
  let t := ‖star (qubitPerp x : Fin 2 → ℂ) ⬝ᵥ (unitaryKet M (compKet 1) : Fin 2 → ℂ)‖
  (1 / 2 : ℝ) * ((u + v + w + t) ^ 2 - (u ^ 2 + v ^ 2 + w ^ 2 + t ^ 2))

/-- **Exact evaluation Eq. (25)** of the `l₁`-norm of coherence of a qubit unitary channel:
`C_{l1}^X(Φ_M) = 4 √(p (1 - p)) + 1`, where `p = |⟨x|M|0⟩|²`. -/
theorem unitaryChannelL1Coherence_eq (M : 𝐔[Fin 2]) (x : Ket (Fin 2)) :
    let p := ketOverlap x (unitaryKet M (compKet 0))
    unitaryChannelL1Coherence M x = 4 * Real.sqrt (p * (1 - p)) + 1 := by
  intro p
  let ψ0 := unitaryKet M (compKet 0)
  let ψ1 := unitaryKet M (compKet 1)
  have hcol :
      ‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψ0 : Fin 2 → ℂ)‖ ^ 2 +
        ‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψ1 : Fin 2 → ℂ)‖ ^ 2 = 1 := by
    let Mdag : 𝐔[Fin 2] := ⟨M.valᴴ, by
      rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_conjTranspose, ← Matrix.star_eq_conjTranspose]
      exact M.2.2⟩
    have hMdag_x : ∀ j : Fin 2,
        star (x : Fin 2 → ℂ) ⬝ᵥ (unitaryKet M (compKet j) : Fin 2 → ℂ) =
          star (unitaryKet Mdag x j) := by
      intro j
      change star (x : Fin 2 → ℂ) ⬝ᵥ (M.val *ᵥ (compKet j : Fin 2 → ℂ)) =
        star ((M.valᴴ *ᵥ (x : Fin 2 → ℂ)) j)
      have hc : (M.val *ᵥ (compKet j : Fin 2 → ℂ)) = fun i => M.val i j := by
        ext i
        have hc0 : compKet 0 0 = 1 := rfl
        have hc01 : compKet 0 1 = 0 := rfl
        have hc10 : compKet 1 0 = 0 := rfl
        have hc11 : compKet 1 1 = 1 := rfl
        fin_cases j <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hc0, hc01, hc10, hc11]
      rw [hc]
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, star_add, star_mul', star_star]
      ring
    have hy : ‖unitaryKet Mdag x 0‖ ^ 2 + ‖unitaryKet Mdag x 1‖ ^ 2 = 1 := by
      simpa [Fin.sum_univ_two] using ket_sum_norm_sq (unitaryKet Mdag x)
    rw [hMdag_x 0, hMdag_x 1, norm_star, norm_star]
    exact hy
  set u := ‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψ0 : Fin 2 → ℂ)‖
  set v := ‖star (qubitPerp x : Fin 2 → ℂ) ⬝ᵥ (ψ0 : Fin 2 → ℂ)‖
  set w := ‖star (x : Fin 2 → ℂ) ⬝ᵥ (ψ1 : Fin 2 → ℂ)‖
  set t := ‖star (qubitPerp x : Fin 2 → ℂ) ⬝ᵥ (ψ1 : Fin 2 → ℂ)‖
  have huv : u ^ 2 + v ^ 2 = 1 := qubit_parseval x ψ0
  have hwt : w ^ 2 + t ^ 2 = 1 := qubit_parseval x ψ1
  have huw : u ^ 2 + w ^ 2 = 1 := hcol
  have hv_eq_w : v = w := by
    have hsq : v ^ 2 = w ^ 2 := by linarith
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  have hu_eq_t : u = t := by
    have hsq : u ^ 2 = t ^ 2 := by linarith
    have := congrArg Real.sqrt hsq
    rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _)] at this
  have hp_eq : p = u ^ 2 := rfl
  have h1mp : 1 - p = v ^ 2 := by linarith
  have hsqrt : Real.sqrt (p * (1 - p)) = u * v := by
    rw [h1mp, hp_eq, ← mul_pow, Real.sqrt_sq (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  change (1 / 2 : ℝ) * ((u + v + w + t) ^ 2 - (u ^ 2 + v ^ 2 + w ^ 2 + t ^ 2)) =
    4 * Real.sqrt (p * (1 - p)) + 1
  rw [← hu_eq_t, ← hv_eq_w, hsqrt]
  nlinarith

/-- **Theorem 2 (Eq. (22))**: For every qubit unitary channel `Φ_M(ρ) = M ρ M†` (`M : 𝐔[Fin 2]`)
and any two qubit orthonormal bases `X, Z` with overlap `cmax = |⟨x|z⟩|²`,
`C_{l1}^X(Φ_M) + C_{l1}^Z(Φ_M) ≥ 4 √(cmax (1 - cmax)) + 2`. -/
theorem theorem2_unitary_channel_l1_coherence_UR (M : 𝐔[Fin 2]) (x z : Ket (Fin 2)) :
    4 * Real.sqrt (ketOverlap x z * (1 - ketOverlap x z)) + 2 ≤
      unitaryChannelL1Coherence M x + unitaryChannelL1Coherence M z := by
  rw [unitaryChannelL1Coherence_eq M x, unitaryChannelL1Coherence_eq M z]
  have hs := lemma2_spherical_sine_ineq
    (blochVec x) (blochVec z) (blochVec (unitaryKet M (compKet 0)))
    (blochVec_norm_sq x) (blochVec_norm_sq z) (blochVec_norm_sq _)
  dsimp only at hs
  rw [sin_arccos_blochVec_dot x z,
    sin_arccos_blochVec_dot x (unitaryKet M (compKet 0)),
    sin_arccos_blochVec_dot z (unitaryKet M (compKet 0))] at hs
  linarith

/-- Rotation unitary `R_y(α) = [[cos α, -sin α], [sin α, cos α]]` from Example 4. -/
def ryUnitary (α : ℝ) : 𝐔[Fin 2] :=
  ⟨!![(Real.cos α : ℂ), -(Real.sin α : ℂ); (Real.sin α : ℂ), (Real.cos α : ℂ)], by
    rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose]
    ext i j
    have hcs : Real.cos α ^ 2 + Real.sin α ^ 2 = 1 := Real.cos_sq_add_sin_sq α
    have hcsC : (Real.cos α : ℂ) * (Real.cos α : ℂ) + (Real.sin α : ℂ) * (Real.sin α : ℂ) = 1 := by
      exact_mod_cast (by simpa [sq] using hcs : Real.cos α * Real.cos α + Real.sin α * Real.sin α = 1)
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · exact hcsC
    · ring
    · ring
    · rw [add_comm]; exact hcsC⟩

/-- Equatorial ket `|+⟩ = (|0⟩ + |1⟩) / √2`. -/
def plusKet : Ket (Fin 2) :=
  ⟨fun _ => ((1 / Real.sqrt 2 : ℝ) : ℂ), by
    simp only [Fin.sum_univ_two, Complex.norm_real, Real.norm_eq_abs, sq_abs, one_div, inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
    norm_num⟩

/-- Example 4 exact evaluation (Eq. (29)):
`C_{l1}^X(R_y(α)) = 2 |sin(2α)| + 1`, `C_{l1}^Z(R_y(α)) = 2 |cos(2α)| + 1`,
and `4 ≤ C_{l1}^X(R_y(α)) + C_{l1}^Z(R_y(α))`. -/
theorem example4_ry_unitary_l1_coherence (α : ℝ) :
    ketOverlap (compKet 0) plusKet = 1 / 2 ∧
    unitaryChannelL1Coherence (ryUnitary α) (compKet 0) = 2 * |Real.sin (2 * α)| + 1 ∧
    unitaryChannelL1Coherence (ryUnitary α) plusKet = 2 * |Real.cos (2 * α)| + 1 ∧
    4 ≤ unitaryChannelL1Coherence (ryUnitary α) (compKet 0) +
      unitaryChannelL1Coherence (ryUnitary α) plusKet := by
  have hc0 : compKet 0 0 = 1 := rfl
  have hc1 : compKet 0 1 = 0 := rfl
  have hp0 : plusKet 0 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
  have hp1 : plusKet 1 = ((1 / Real.sqrt 2 : ℝ) : ℂ) := rfl
  have hry0 : unitaryKet (ryUnitary α) (compKet 0) 0 = (Real.cos α : ℂ) := by
    change (unitaryKet (ryUnitary α) (compKet 0)).vec 0 = (Real.cos α : ℂ)
    simp [unitaryKet, ryUnitary, dotProduct, Fin.sum_univ_two, hc0, hc1]
  have hry1 : unitaryKet (ryUnitary α) (compKet 0) 1 = (Real.sin α : ℂ) := by
    change (unitaryKet (ryUnitary α) (compKet 0)).vec 1 = (Real.sin α : ℂ)
    simp [unitaryKet, ryUnitary, dotProduct, Fin.sum_univ_two, hc0, hc1]
  have hc : ketOverlap (compKet 0) plusKet = 1 / 2 := by
    have hdot : star (compKet 0 : Fin 2 → ℂ) ⬝ᵥ (plusKet : Fin 2 → ℂ) =
        ((1 / Real.sqrt 2 : ℝ) : ℂ) := by
      simp [dotProduct, Fin.sum_univ_two, hc0, hc1, hp0, hp1]
    rw [ketOverlap, hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, one_pow,
      Real.sq_sqrt (by norm_num)]
  have hx_ov : ketOverlap (compKet 0) (unitaryKet (ryUnitary α) (compKet 0)) = Real.cos α ^ 2 := by
    have hdot : star (compKet 0 : Fin 2 → ℂ) ⬝ᵥ (unitaryKet (ryUnitary α) (compKet 0) : Fin 2 → ℂ) =
        (Real.cos α : ℂ) := by
      simp [dotProduct, Fin.sum_univ_two, hc0, hc1, hry0, hry1]
    rw [ketOverlap, hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hz_ov : ketOverlap plusKet (unitaryKet (ryUnitary α) (compKet 0)) =
      (1 + Real.sin (2 * α)) / 2 := by
    have hdot : star (plusKet : Fin 2 → ℂ) ⬝ᵥ (unitaryKet (ryUnitary α) (compKet 0) : Fin 2 → ℂ) =
        (((Real.cos α + Real.sin α) / Real.sqrt 2 : ℝ) : ℂ) := by
      simp only [dotProduct, Fin.sum_univ_two, Pi.star_apply, hp0, hp1, hry0, hry1,
        RCLike.star_def, Complex.conj_ofReal]
      push_cast
      ring
    rw [ketOverlap, hdot, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow,
      Real.sq_sqrt (by norm_num), Real.sin_two_mul]
    have hcs := Real.cos_sq_add_sin_sq α
    linarith
  have hX : unitaryChannelL1Coherence (ryUnitary α) (compKet 0) = 2 * |Real.sin (2 * α)| + 1 := by
    rw [unitaryChannelL1Coherence_eq, hx_ov]
    have h1mc : 1 - Real.cos α ^ 2 = Real.sin α ^ 2 := by linarith [Real.cos_sq_add_sin_sq α]
    rw [h1mc, ← mul_pow, Real.sqrt_sq_eq_abs, Real.sin_two_mul, abs_mul, abs_mul, abs_mul,
      abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    ring
  have hZ : unitaryChannelL1Coherence (ryUnitary α) plusKet = 2 * |Real.cos (2 * α)| + 1 := by
    rw [unitaryChannelL1Coherence_eq, hz_ov]
    have hprod : (1 + Real.sin (2 * α)) / 2 * (1 - (1 + Real.sin (2 * α)) / 2) =
        (Real.cos (2 * α) / 2) ^ 2 := by
      have hcs := Real.cos_sq_add_sin_sq (2 * α)
      nlinarith
    rw [hprod, Real.sqrt_sq_eq_abs, abs_div, abs_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)]
    ring
  have hbound : 4 ≤ unitaryChannelL1Coherence (ryUnitary α) (compKet 0) +
      unitaryChannelL1Coherence (ryUnitary α) plusKet := by
    have h := theorem2_unitary_channel_l1_coherence_UR (ryUnitary α) (compKet 0) plusKet
    rw [hc] at h
    have h14 : Real.sqrt ((1 / 2 : ℝ) * (1 - 1 / 2)) = 1 / 2 := by
      rw [show (1 / 2 : ℝ) * (1 - 1 / 2) = (1 / 2 : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [h14] at h
    linarith
  exact ⟨hc, hX, hZ, hbound⟩

end Lemma2AndTheorem2UnitaryL1Coherence

end QatlibQuantumInformation.Papers.ChannelCohUR24
