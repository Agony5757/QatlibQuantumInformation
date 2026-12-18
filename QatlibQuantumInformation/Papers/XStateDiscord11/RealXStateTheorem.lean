module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QatlibQuantumInformation.Papers.DiscordRobust09.DephasingDiscordAndRobustness
public import QatlibQuantumInformation.Papers.QWalkMIDQD11.MeasurementDisturbance

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Analytical Quantum Discord for Two-Qubit Real X-States

Formalization of Sections I–II (Eqs. (1)–(10), Main Theorem parts (i) and (ii), and
Example 1 Bell-diagonal recovery) of Q. Chen, C. Zhang, S. Yu, X. X. Yi, and C. H. Oh,
*Quantum discord of two-qubit X-states*, Phys. Rev. A **84**, 042313 (2011),
`arXiv:1102.0181v2`.

Main results proved directly on Qatlib's `MState`, `DiscordRobust09.xStateMState`,
`DiscordUpper12.D_bit`, and `DiscordUpper12.basisPOVM`:
1. **Parametrization & Pauli traces (Eqs. (3)–(4))**: equivalence of positivity
   `(1 ± t)² ≥ (x ± y)² + (s ∓ u)²` (`t ∈ [-1, 1]`) with the X-state minor conditions,
   Pauli expectations `x, y, t, s, u`, and equivalence of Eq. (6)
   `(|ρ₁₂| + |ρ₀₃|)² ≤ (ρ₀₀ - ρ₁₁)(ρ₃₃ - ρ₂₂)` with `t² ≥ y² + s²` under `|s| ≥ |u|`.
2. **General-POVM & projective conditional-entropy reduction (Eqs. (1)–(2), (7)–(9))**:
   for every finite-outcome POVM on qubit `A`, `∑_k p_k S(X_{B|k}) ≥ ∑_k μ_k g(v_{kz})`
   with `∑_k μ_k = 1`, `∑_k μ_k v_{kz} = 0`, `v_{kz} ∈ [-1, 1]`; exact attainment by `x-z`
   plane projective measurements and `D̃_A(X) ≤ D_A(X)`.
3. **Exact 1D/multivariable Hessian Eq. (10), Erratum `e001`, and Universal `Φ(u) - K₀`
   factorization**:
   - Proves the exact second derivative `g''(n)` and exact multivariable Hessian
     `(ln 2) · W_{ij} = RHS` (repaired in `s001`);
   - Refutes Eq. (10)'s printed factor `W_{ij} / ln 2 = RHS` (`e001`, typo factor `(ln 2)² ≠ 1`
     that leaves negative semidefiniteness and Theorem (i) unaffected);
   - Proves the exact algebraic factorization
     `s²(y² + s² - t²)(p² - Δ) - L(n)² = Δ (s² - s_-²)(s_+² - s²)` and
     `g''(n) = (s²(y² + s² - t²) / (p(p² - Δ))) (Φ(u(n)) - K₀)`.
4. **Main Theorem (i) & (ii) for ALL finite-outcome POVMs & Bell-diagonal recovery**:
   - **Part (i)**: `(|ρ₁₂| + |ρ₀₃|)² ≤ (ρ₀₀ - ρ₁₁)(ρ₃₃ - ρ₂₂)` implies `g` is concave on
     `[-1, 1]`, hence `σ_z^A` is optimal for both `D̃_A(X)` and `D_A(X)`.
   - **Part (ii)**: `|√(ρ₀₀ ρ₃₃) - √(ρ₁₁ ρ₂₂)| ≤ |ρ₁₂| + |ρ₀₃|` implies `g` is convex on
     `[-1, 1]` (via the universal `Φ(u) - K₀` identity), hence `σ_x^A` is optimal for both
     `D̃_A(X)` and `D_A(X)`.
   - **Example 1**: full recovery of Bell-diagonal discord (`x = y = 0`).
-/

namespace QatlibQuantumInformation.Papers.XStateDiscord11

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker

open QatlibQuantumInformation.Papers.DiscordUpper12
open QatlibQuantumInformation.Papers.DiscordRobust09
open QatlibQuantumInformation.Papers.QWalkMIDQD11

/-! ## Section 1: Real X-state parametrization (Eqs. (3)–(4)) and Pauli traces -/

/-- The 5 real Bloch/Pauli parameters `(x, y, t, s, u)` of a real two-qubit X-state Eq. (4). -/
def xParam (r00 r11 r22 r33 : ℝ) : ℝ := r00 + r11 - r22 - r33
def yParam (r00 r11 r22 r33 : ℝ) : ℝ := r00 - r11 + r22 - r33
def tParam (r00 r11 r22 r33 : ℝ) : ℝ := r00 - r11 - r22 + r33
def sParam (r03 r12 : ℝ) : ℝ := 2 * (r12 + r03)
def uParam (r03 r12 : ℝ) : ℝ := 2 * (r12 - r03)

/-- Standard `2 × 2` Pauli matrices `σ_x, σ_y, σ_z`. -/
def pauliX : Matrix (Fin 2) (Fin 2) ℂ := ![![0, 1], ![1, 0]]
def pauliY : Matrix (Fin 2) (Fin 2) ℂ := ![![0, -Complex.I], ![Complex.I, 0]]
def pauliZ : Matrix (Fin 2) (Fin 2) ℂ := ![![1, 0], ![0, -1]]

/-- Exact Pauli expectation values Eq. (4) on `DiscordRobust09.xStateMState`. -/
theorem realXState_pauli_traces (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    ((pauliZ ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℂ)) * X.m).trace = (xParam r00 r11 r22 r33 : ℂ) ∧
    (((1 : Matrix (Fin 2) (Fin 2) ℂ) ⊗ₖ pauliZ) * X.m).trace = (yParam r00 r11 r22 r33 : ℂ) ∧
    ((pauliZ ⊗ₖ pauliZ) * X.m).trace = (tParam r00 r11 r22 r33 : ℂ) ∧
    ((pauliX ⊗ₖ pauliX) * X.m).trace = (sParam r03 r12 : ℂ) ∧
    ((pauliY ⊗ₖ pauliY) * X.m).trace = (uParam r03 r12 : ℂ) := by
  intro X
  have hm : X.m = xStateMat r00 r11 r22 r33 r03 r12 :=
    xStateMState_m r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
  rw [hm]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    · simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Matrix.kroneckerMap_apply,
        Fintype.sum_prod_type, Fin.sum_univ_two, pauliX, pauliY, pauliZ, xStateMat,
        xParam, yParam, tParam, sParam, uParam, Matrix.one_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one, Fin.isValue, Fin.reduceEq, ↓reduceIte]
      push_cast
      try simp only [mul_neg, neg_mul, neg_neg, Complex.I_mul_I]
      ring

/-- Exact equivalence between the paper's positivity inequalities `(1 ± t)² ≥ (x ± y)² + (s ∓ u)²`
(with `t ∈ [-1, 1]`) and the X-state diagonal nonnegativity and `2 × 2` minor conditions
(Sec. II, p. 2 left col). -/
theorem realXState_positivity_iff (r00 r11 r22 r33 r03 r12 : ℝ)
    (htr : r00 + r11 + r22 + r33 = 1) :
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let u := uParam r03 r12
    (0 ≤ r00 ∧ 0 ≤ r11 ∧ 0 ≤ r22 ∧ 0 ≤ r33 ∧ r03 ^ 2 ≤ r00 * r33 ∧ r12 ^ 2 ≤ r11 * r22) ↔
      (-1 ≤ t ∧ t ≤ 1 ∧ (x + y) ^ 2 + (s - u) ^ 2 ≤ (1 + t) ^ 2 ∧
        (x - y) ^ 2 + (s + u) ^ 2 ≤ (1 - t) ^ 2) := by
  intro x y t s u
  have hr33 : r33 = 1 - r00 - r11 - r22 := by linarith
  have hid1 : (1 + t) ^ 2 - (x + y) ^ 2 - (s - u) ^ 2 = 16 * (r00 * r33 - r03 ^ 2) := by
    dsimp [x, y, t, s, u, xParam, yParam, tParam, sParam, uParam]
    rw [hr33]; ring
  have hid2 : (1 - t) ^ 2 - (x - y) ^ 2 - (s + u) ^ 2 = 16 * (r11 * r22 - r12 ^ 2) := by
    dsimp [x, y, t, s, u, xParam, yParam, tParam, sParam, uParam]
    rw [hr33]; ring
  have h1pt : 1 + t = 2 * (r00 + r33) := by dsimp [t, tParam]; linarith
  have h1mt : 1 - t = 2 * (r11 + r22) := by dsimp [t, tParam]; linarith
  have hxpy : x + y = 2 * (r00 - r33) := by dsimp [x, y, xParam, yParam]; linarith
  have hxmy : x - y = 2 * (r11 - r22) := by dsimp [x, y, xParam, yParam]; linarith
  constructor
  · rintro ⟨h00, h11, h22, h33, h03, h12⟩
    refine ⟨by linarith, by linarith, by linarith, by linarith⟩
  · rintro ⟨ht1, ht2, hA, hB⟩
    have h03 : r03 ^ 2 ≤ r00 * r33 := by linarith
    have h12 : r12 ^ 2 ≤ r11 * r22 := by linarith
    have hab1 : (x + y) ^ 2 ≤ (1 + t) ^ 2 := by nlinarith [sq_nonneg (s - u)]
    have hab2 : (x - y) ^ 2 ≤ (1 - t) ^ 2 := by nlinarith [sq_nonneg (s + u)]
    have h00_33 : |x + y| ≤ 1 + t := by
      have := sq_le_sq.mp hab1
      rwa [abs_of_nonneg (by linarith : 0 ≤ 1 + t)] at this
    have h11_22 : |x - y| ≤ 1 - t := by
      have := sq_le_sq.mp hab2
      rwa [abs_of_nonneg (by linarith : 0 ≤ 1 - t)] at this
    obtain ⟨ha1, ha2⟩ := abs_le.mp h00_33
    obtain ⟨hb1, hb2⟩ := abs_le.mp h11_22
    exact ⟨by linarith, by linarith, by linarith, by linarith, h03, h12⟩

/-- Equivalence `|s| ≥ |u| ↔ 0 ≤ r03 * r12`, and equivalence of Main Theorem part (i)'s
condition Eq. (6) `(|ρ₁₂| + |ρ₀₃|)² ≤ (ρ₀₀ - ρ₁₁)(ρ₃₃ - ρ₂₂)` with `t² ≥ y² + s²` under
`|s| ≥ |u|`. -/
theorem realXState_cond1_iff (r00 r11 r22 r33 r03 r12 : ℝ) :
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let u := uParam r03 r12
    (|u| ≤ |s| ↔ 0 ≤ r03 * r12) ∧
      (|u| ≤ |s| →
        ((|r12| + |r03|) ^ 2 ≤ (r00 - r11) * (r33 - r22) ↔ y ^ 2 + s ^ 2 ≤ t ^ 2)) := by
  intro y t s u
  have hsu : s ^ 2 - u ^ 2 = 16 * (r03 * r12) := by
    dsimp [s, u, sParam, uParam]; ring
  have hty : t ^ 2 - y ^ 2 = 4 * ((r00 - r11) * (r33 - r22)) := by
    dsimp [t, y, tParam, yParam]; ring
  have hiff_su : |u| ≤ |s| ↔ 0 ≤ r03 * r12 := by
    rw [← sq_le_sq]
    constructor <;> intro h <;> linarith
  refine ⟨hiff_su, fun hle => ?_⟩
  have hprod : 0 ≤ r03 * r12 := hiff_su.mp hle
  have hs_abs : s ^ 2 = 4 * (|r12| + |r03|) ^ 2 := by
    have habs : |r12| * |r03| = r12 * r03 := by
      rw [← abs_mul, abs_of_nonneg (by linarith)]
    dsimp [s, sParam]
    nlinarith [sq_abs r12, sq_abs r03, habs]
  constructor <;> intro h <;> linarith

/-! ## Section 2: General POVM & projective discord definitions and Bloch reduction (Eqs. (7)–(9)) -/

/-- Binary entropy in bits `h(w)` (Eq. (8)), symmetric in `w` (`h(-w) = h(w)`). -/
def binEntH (w : ℝ) : ℝ :=
  binEntNat ((1 + w) / 2) / Real.log 2

/-- Quadratic Bloch-norm numerator `Δ(n) = (1 - n²) s² + (y + n t)²` (Eq. (8)). -/
def deltaSq (y t s n : ℝ) : ℝ :=
  (1 - n ^ 2) * s ^ 2 + (y + n * t) ^ 2

/-- Single-outcome conditional-entropy functional in nats:
`gNat x y t s n = (1 + x n) ln(1 + x n) - g_+ ln g_+ - g_- ln g_-` where
`g_± = (1 + x n ± √Δ(n)) / 2` (matching Eq. (9) without the `μ_k` prefactor). -/
def gNat (x y t s n : ℝ) : ℝ :=
  let p := 1 + x * n
  let sq := Real.sqrt (deltaSq y t s n)
  Real.negMulLog ((p + sq) / 2) + Real.negMulLog ((p - sq) / 2) - Real.negMulLog p

/-- Single-outcome conditional-entropy functional in bits `gBit = gNat / ln 2`. -/
def gBit (x y t s n : ℝ) : ℝ :=
  gNat x y t s n / Real.log 2

/-- Rank-one projective (von Neumann) classical correlation measured on subsystem `A` (in nats). -/
def projClassicalCorrA (ρ : MState (Fin 2 × Fin 2)) : ℝ :=
  ⨆ (U : Matrix.unitaryGroup (Fin 2) ℂ), qMutualInfo (qcState ρ.SWAP (basisPOVM U))

/-- General-POVM quantum discord `D̃_A(ρ)` measured on subsystem `A` (in bits), Eq. (2). -/
def povmDiscordA_bit (ρ : MState (Fin 2 × Fin 2)) : ℝ :=
  D_bit ρ.SWAP

/-- Projective (von Neumann) quantum discord `D_A(ρ)` measured on subsystem `A` (in bits),
p. 2 left col. -/
def projDiscordA_bit (ρ : MState (Fin 2 × Fin 2)) : ℝ :=
  (qMutualInfo ρ.SWAP - projClassicalCorrA ρ) / Real.log 2

/-- Every bipartite two-qubit state satisfies `D̃_A(ρ) ≤ D_A(ρ)` (p. 2 left col). -/
theorem povmDiscordA_bit_le_projDiscordA_bit (ρ : MState (Fin 2 × Fin 2)) :
    povmDiscordA_bit ρ ≤ projDiscordA_bit ρ := by
  unfold povmDiscordA_bit projDiscordA_bit D_bit quantumDiscord
  have hlog : 0 < Real.log 2 := Real.log_pos (by norm_num)
  apply div_le_div_of_nonneg_right _ hlog.le
  suffices h : projClassicalCorrA ρ ≤ classicalCorr ρ.SWAP by linarith
  unfold projClassicalCorrA
  exact ciSup_le fun U => qMutualInfo_qcState_le_classicalCorr ρ.SWAP (basisPOVM U)

/-- `binEntNat` symmetry `binEntNat (1 - p) = binEntNat p`. -/
private lemma binEntNat_symm' (p : ℝ) : binEntNat (1 - p) = binEntNat p := by
  unfold binEntNat
  rw [sub_sub_cancel, add_comm]

/-- `binEntH` is even: `binEntH (-w) = binEntH w`. -/
theorem binEntH_neg (w : ℝ) : binEntH (-w) = binEntH w := by
  unfold binEntH
  rw [show (1 + -w) / 2 = 1 - (1 + w) / 2 by ring, binEntNat_symm']

/-- `binEntNat` is decreasing in `|w|` on `[0, 1]`. -/
private lemma binEntNat_ge_of_abs_le' {u c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hu : |2 * u - 1| ≤ c) :
    binEntNat ((1 + c) / 2) ≤ binEntNat u := by
  have hlo : (1 - c) / 2 ≤ u := by linarith [(abs_le.mp hu).1]
  have hhi : u ≤ (1 + c) / 2 := by linarith [(abs_le.mp hu).2]
  by_cases hc : c = 0
  · subst hc
    have hu_eq : u = 1 / 2 := by linarith
    rw [hu_eq]
    norm_num
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm hc)
    set τ : ℝ := (u - (1 - c) / 2) / c
    have hτ0 : 0 ≤ τ := div_nonneg (by linarith) hcpos.le
    have hτ1 : τ ≤ 1 := (div_le_one hcpos).mpr (by linarith)
    have hu_comb : u = (1 - τ) * ((1 - c) / 2) + τ * ((1 + c) / 2) := by
      dsimp only [τ]; field_simp [hcpos.ne']; ring
    have h1mu_comb : 1 - u = (1 - τ) * ((1 + c) / 2) + τ * ((1 - c) / 2) := by
      rw [hu_comb]; ring
    have h1 := Real.concaveOn_negMulLog.2
      (show (1 - c) / 2 ∈ Set.Ici (0 : ℝ) by simp; linarith)
      (show (1 + c) / 2 ∈ Set.Ici (0 : ℝ) by simp; linarith)
      (show 0 ≤ 1 - τ by linarith) hτ0 (show (1 - τ) + τ = 1 by ring)
    have h2 := Real.concaveOn_negMulLog.2
      (show (1 + c) / 2 ∈ Set.Ici (0 : ℝ) by simp; linarith)
      (show (1 - c) / 2 ∈ Set.Ici (0 : ℝ) by simp; linarith)
      (show 0 ≤ 1 - τ by linarith) hτ0 (show (1 - τ) + τ = 1 by ring)
    simp only [smul_eq_mul] at h1 h2
    rw [← hu_comb] at h1
    rw [← h1mu_comb] at h2
    unfold binEntNat
    rw [show 1 - (1 + c) / 2 = (1 - c) / 2 by ring]
    linarith

/-- Exact von Neumann entropy of a `2 × 2` quantum state `σ` from `(det σ.m).re = (1 - r²)/4`. -/
lemma Sᵥₙ_fin2_eq_binEntNat_of_det (σ : MState (Fin 2)) {r : ℝ}
    (hdet : (σ.m.det).re = (1 - r ^ 2) / 4) :
    Sᵥₙ σ = binEntNat ((1 + r) / 2) := by
  let l0 := σ.M.H.eigenvalues 0
  let l1 := σ.M.H.eigenvalues 1
  have htrC : σ.m.trace = (l0 : ℂ) + (l1 : ℂ) := by
    simpa [Fin.sum_univ_two, l0, l1] using σ.M.H.trace_eq_sum_eigenvalues
  have htr1 : l0 + l1 = 1 := by
    have h1 := congrArg Complex.re htrC
    have htr_re : σ.m.trace.re = 1 := (HermitianMat.trace_eq_re_trace σ.M).symm.trans σ.tr
    simp only [htr_re, Complex.add_re, Complex.ofReal_re] at h1
    exact h1.symm
  have hdetC : σ.m.det = (l0 : ℂ) * (l1 : ℂ) := by
    simpa [Fin.prod_univ_two, l0, l1] using σ.M.H.det_eq_prod_eigenvalues
  have hprod : l0 * l1 = (1 - r ^ 2) / 4 := by
    have h1 := congrArg Complex.re hdetC
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h1
    linarith
  have hl1 : l1 = 1 - l0 := by linarith
  rw [hl1] at hprod
  have hsq : (2 * l0 - 1) ^ 2 = r ^ 2 := by linarith
  have hS : Sᵥₙ σ = binEntNat l0 := by
    change ∑ i : Fin 2, Real.negMulLog (σ.M.H.eigenvalues i) = binEntNat l0
    rw [Fin.sum_univ_two]
    unfold binEntNat
    change Real.negMulLog l0 + Real.negMulLog l1 = Real.negMulLog l0 + Real.negMulLog (1 - l0)
    rw [hl1]
  rw [hS]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with hpos | hneg
  · rw [show l0 = (1 + r) / 2 by linarith]
  · rw [show l0 = 1 - (1 + r) / 2 by linarith, binEntNat_symm']

/-- Lower bound on `Sᵥₙ σ` for a `2 × 2` quantum state from `(1 - c²)/4 ≤ (det σ.m).re`. -/
private lemma Sᵥₙ_fin2_ge_of_det_ge' (σ : MState (Fin 2)) {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hdet : (1 - c ^ 2) / 4 ≤ (σ.m.det).re) :
    binEntNat ((1 + c) / 2) ≤ Sᵥₙ σ := by
  let l0 := σ.M.H.eigenvalues 0
  let l1 := σ.M.H.eigenvalues 1
  have htrC : σ.m.trace = (l0 : ℂ) + (l1 : ℂ) := by
    simpa [Fin.sum_univ_two, l0, l1] using σ.M.H.trace_eq_sum_eigenvalues
  have htr1 : l0 + l1 = 1 := by
    have h1 := congrArg Complex.re htrC
    have htr_re : σ.m.trace.re = 1 := (HermitianMat.trace_eq_re_trace σ.M).symm.trans σ.tr
    simp only [htr_re, Complex.add_re, Complex.ofReal_re] at h1
    exact h1.symm
  have hdetC : σ.m.det = (l0 : ℂ) * (l1 : ℂ) := by
    simpa [Fin.prod_univ_two, l0, l1] using σ.M.H.det_eq_prod_eigenvalues
  have hprod : (1 - c ^ 2) / 4 ≤ l0 * l1 := by
    have h1 := congrArg Complex.re hdetC
    simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at h1
    linarith
  have hl1 : l1 = 1 - l0 := by linarith
  rw [hl1] at hprod
  have hsq : (2 * l0 - 1) ^ 2 ≤ c ^ 2 := by nlinarith
  have habs : |2 * l0 - 1| ≤ c := by
    have := sq_le_sq.mp hsq
    rwa [abs_of_nonneg hc0] at this
  have hS : Sᵥₙ σ = binEntNat l0 := by
    change ∑ i : Fin 2, Real.negMulLog (σ.M.H.eigenvalues i) = binEntNat l0
    rw [Fin.sum_univ_two]
    unfold binEntNat
    change Real.negMulLog l0 + Real.negMulLog l1 = Real.negMulLog l0 + Real.negMulLog (1 - l0)
    rw [hl1]
  rw [hS]
  exact binEntNat_ge_of_abs_le' hc0 hc1 habs

/-- `gNat` equals `p * binEntNat ((1 + √Δ/p)/2)` whenever `p > 0`. -/
lemma gNat_eq_mul_binEntNat {x y t s n : ℝ} (hp : 0 < 1 + x * n) :
    gNat x y t s n = (1 + x * n) * binEntNat ((1 + Real.sqrt (deltaSq y t s n) / (1 + x * n)) / 2) := by
  set p := 1 + x * n
  set sq := Real.sqrt (deltaSq y t s n)
  have hpne : p ≠ 0 := hp.ne'
  have h1 : (1 + sq / p) / 2 = (p + sq) / (2 * p) := by field_simp
  have h2 : 1 - (p + sq) / (2 * p) = (p - sq) / (2 * p) := by field_simp; ring
  unfold gNat binEntNat
  change Real.negMulLog ((p + sq) / 2) + Real.negMulLog ((p - sq) / 2) - Real.negMulLog p =
    p * (Real.negMulLog ((1 + sq / p) / 2) + Real.negMulLog (1 - (1 + sq / p) / 2))
  rw [h1, h2]
  have ha : (p + sq) / 2 = p * ((p + sq) / (2 * p)) := by field_simp
  have hb : (p - sq) / 2 = p * ((p - sq) / (2 * p)) := by field_simp
  have hneg_mul : ∀ u : ℝ, Real.negMulLog (p * u) = p * Real.negMulLog u + u * Real.negMulLog p := by
    intro u
    simp only [Real.negMulLog]
    by_cases hu : u = 0
    · simp [hu]
    · rw [Real.log_mul hpne hu]; ring
  rw [ha, hb, hneg_mul, hneg_mul]
  have hsum : (p + sq) / (2 * p) + (p - sq) / (2 * p) = 1 := by field_simp; ring
  calc p * Real.negMulLog ((p + sq) / (2 * p)) + (p + sq) / (2 * p) * Real.negMulLog p +
        (p * Real.negMulLog ((p - sq) / (2 * p)) + (p - sq) / (2 * p) * Real.negMulLog p) -
        Real.negMulLog p
      = p * (Real.negMulLog ((p + sq) / (2 * p)) + Real.negMulLog ((p - sq) / (2 * p))) +
        (((p + sq) / (2 * p) + (p - sq) / (2 * p)) - 1) * Real.negMulLog p := by ring
    _ = p * (Real.negMulLog ((p + sq) / (2 * p)) + Real.negMulLog ((p - sq) / (2 * p))) := by
        rw [hsum]; ring

/-- `gNat` depends only on `s²`, so `gNat x y t (-s) n = gNat x y t s n` and
`gNat x y t |s| n = gNat x y t s n`. -/
lemma gNat_abs_s (x y t s n : ℝ) : gNat x y t |s| n = gNat x y t s n := by
  unfold gNat deltaSq
  rw [sq_abs]

/-- When `1 + x n = 0` and `Δ(n) = 0`, `gNat x y t s n = 0`. -/
lemma gNat_eq_zero_of_p_zero {x y t s n : ℝ} (hp : 1 + x * n = 0)
    (hD : deltaSq y t s n = 0) :
    gNat x y t s n = 0 := by
  unfold gNat
  simp [hp, hD]

/-- For every valid real X-state with `|u| ≤ |s|` and every `n ∈ [-1, 1]`:
`0 ≤ 1 + x n`, `0 ≤ Δ(n)`, and `Δ(n) ≤ (1 + x n)²`. -/
lemma realXState_p_and_delta_bounds (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    {n : ℝ} (hn1 : -1 ≤ n) (hn2 : n ≤ 1) :
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    0 ≤ 1 + x * n ∧ 0 ≤ deltaSq y t s n ∧ deltaSq y t s n ≤ (1 + x * n) ^ 2 := by
  intro x y t s
  have h1mn2 : 0 ≤ 1 - n ^ 2 := by nlinarith
  have hp0 : 0 ≤ 1 + x * n := by
    have hx : 1 + x * n = (1 + n) * (r00 + r11) + (1 - n) * (r22 + r33) := by
      dsimp [x, xParam]; nlinarith
    rw [hx]; nlinarith
  have hD0 : 0 ≤ deltaSq y t s n := by
    unfold deltaSq; nlinarith [sq_nonneg s, sq_nonneg (y + n * t)]
  have hs_le : s ^ 2 ≤ 4 * (Real.sqrt (r00 * r33) + Real.sqrt (r11 * r22)) ^ 2 := by
    have ha : |r03| ≤ Real.sqrt (r00 * r33) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h03
    have hb : |r12| ≤ Real.sqrt (r11 * r22) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h12
    have habs : |r12 + r03| ≤ Real.sqrt (r00 * r33) + Real.sqrt (r11 * r22) := by
      linarith [abs_add_le r12 r03]
    have hsq : (r12 + r03) ^ 2 ≤ (Real.sqrt (r00 * r33) + Real.sqrt (r11 * r22)) ^ 2 := by
      have ⟨hlo, hhi⟩ := abs_le.mp habs
      nlinarith [Real.sqrt_nonneg (r00 * r33), Real.sqrt_nonneg (r11 * r22)]
    dsimp [s, sParam]; linarith
  have hD_le : deltaSq y t s n ≤ (1 + x * n) ^ 2 := by
    have hr33 : r33 = 1 - r00 - r11 - r22 := by linarith
    have hdiff : (1 + x * n) ^ 2 - (y + n * t) ^ 2 =
        ((1 + n) * r00 + (1 - n) * r22) * ((1 + n) * r11 + (1 - n) * r33) * 4 := by
      dsimp [x, y, t, xParam, yParam, tParam]; rw [hr33]; ring
    have hprod_ge : (1 - n ^ 2) * (Real.sqrt (r00 * r33) + Real.sqrt (r11 * r22)) ^ 2 ≤
        ((1 + n) * r00 + (1 - n) * r22) * ((1 + n) * r11 + (1 - n) * r33) := by
      have hsq1 : Real.sqrt (r00 * r33) ^ 2 = r00 * r33 :=
        Real.sq_sqrt (mul_nonneg h00 h33)
      have hsq2 : Real.sqrt (r11 * r22) ^ 2 = r11 * r22 :=
        Real.sq_sqrt (mul_nonneg h11 h22)
      have hcs : 2 * (1 - n ^ 2) * (Real.sqrt (r00 * r33) * Real.sqrt (r11 * r22)) ≤
          (1 + n) ^ 2 * (r00 * r11) + (1 - n) ^ 2 * (r22 * r33) := by
        have hsq_ge := sq_nonneg ((1 + n) * Real.sqrt (r00 * r11) - (1 - n) * Real.sqrt (r22 * r33))
        have hr1 : Real.sqrt (r00 * r11) ^ 2 = r00 * r11 := Real.sq_sqrt (mul_nonneg h00 h11)
        have hr2 : Real.sqrt (r22 * r33) ^ 2 = r22 * r33 := Real.sq_sqrt (mul_nonneg h22 h33)
        have hmul : Real.sqrt (r00 * r11) * Real.sqrt (r22 * r33) =
            Real.sqrt (r00 * r33) * Real.sqrt (r11 * r22) := by
          rw [← Real.sqrt_mul (mul_nonneg h00 h11), ← Real.sqrt_mul (mul_nonneg h00 h33)]
          congr 1; ring
        nlinarith [hsq_ge, hr1, hr2, hmul]
      nlinarith [hsq1, hsq2, hcs]
    unfold deltaSq
    nlinarith [hdiff, hprod_ge, hs_le, h1mn2]
  exact ⟨hp0, hD0, hD_le⟩

private lemma swap_m_apply (ρ : MState (Fin 2 × Fin 2)) (b₁ a₁ b₂ a₂ : Fin 2) :
    ρ.SWAP.m (b₁, a₁) (b₂, a₂) = ρ.m (a₁, b₁) (a₂, b₂) := rfl

private lemma det_smul_fin2_re (a : ℝ) (M : Matrix (Fin 2) (Fin 2) ℂ) :
    (((a : ℂ) • M).det).re = a ^ 2 * (M.det).re := by
  rw [Matrix.det_smul, Fintype.card_fin]
  simp [← Complex.ofReal_pow, Complex.mul_re]

private lemma postState_m_eq_csmul {K : ℕ} (ρ : MState (Fin 2 × Fin 2))
    (Λ : POVM (Fin K) (Fin 2)) (k : Fin K) (h : (povmOutcomeProb ρ Λ k : ℝ) ≠ 0) :
    (postState ρ Λ k).m =
      (((povmOutcomeProb ρ Λ k : ℝ)⁻¹ : ℝ) : ℂ) • unnormPostMat ρ (Λ.mats k) := by
  have hm : (postState ρ Λ k).m =
      ((povmOutcomeProb ρ Λ k : ℝ)⁻¹ : ℝ) • unnormPostMat ρ (Λ.mats k) := by
    unfold postState
    split_ifs with h0
    · exact absurd h0 h
    · rfl
  rw [hm]
  ext i j
  simp [Matrix.smul_apply, Complex.real_smul]

/-- Single-outcome Bloch lower bound for ANY POVM `Λ : POVM (Fin K) (Fin 2)` and outcome `k`:
letting `a₀ = (E 0 0).re`, `a₁ = (E 1 1).re`, `μ = (a₀ + a₁) / 2`, `v = (a₀ - a₁) / (2 μ)`,
we have `μ * gNat x y t s v ≤ p_k * Sᵥₙ(postState X.SWAP Λ k)`. -/
private lemma realXState_povm_single_term_ge (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (hsu : |uParam r03 r12| ≤ |sParam r03 r12|)
    {K : ℕ} (Λ : POVM (Fin K) (Fin 2)) (k : Fin K) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let a0 := ((Λ.mats k).mat 0 0).re
    let a1 := ((Λ.mats k).mat 1 1).re
    let μ := (a0 + a1) / 2
    let v := if μ = 0 then 0 else (a0 - a1) / (2 * μ)
    μ * gNat x y t s v ≤ (povmOutcomeProb X.SWAP Λ k : ℝ) * Sᵥₙ (postState X.SWAP Λ k) := by
  intro X x y t s a0 a1 μ v
  have hE_psd : (Λ.mats k).mat.PosSemidef := HermitianMat.zero_le_iff.mp (Λ.nonneg k)
  have ha0_nn : 0 ≤ a0 := (Complex.le_def.mp (hE_psd.diag_nonneg (i := 0))).1
  have ha1_nn : 0 ≤ a1 := (Complex.le_def.mp (hE_psd.diag_nonneg (i := 1))).1
  have hμ_nn : 0 ≤ μ := by dsimp [μ]; linarith
  have hv_mem : -1 ≤ v ∧ v ≤ 1 := by
    dsimp [v]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < μ := lt_of_le_of_ne hμ_nn (Ne.symm h0)
      constructor
      · rw [le_div_iff₀ (by linarith)]; dsimp [μ]; linarith
      · rw [div_le_iff₀ (by linarith)]; dsimp [μ]; linarith
  have hμv_eq : μ * v = (a0 - a1) / 2 := by
    dsimp [v]
    split_ifs with h0
    · have ha01 : a0 = 0 ∧ a1 = 0 := by
        dsimp [μ] at h0; exact ⟨by linarith, by linarith⟩
      simp [h0, ha01.1, ha01.2]
    · field_simp [h0]
  have hH_E : (Λ.mats k).mat.IsHermitian := hE_psd.1
  have hE00_im : ((Λ.mats k).mat 0 0).im = 0 := by
    have h := congrFun (congrFun hH_E 0) 0
    simp only [Matrix.conjTranspose_apply] at h
    exact Complex.conj_eq_iff_im.mp h
  have hE11_im : ((Λ.mats k).mat 1 1).im = 0 := by
    have h := congrFun (congrFun hH_E 1) 1
    simp only [Matrix.conjTranspose_apply] at h
    exact Complex.conj_eq_iff_im.mp h
  have hE10 : (Λ.mats k).mat 1 0 = star ((Λ.mats k).mat 0 1) := by
    have := congrFun (congrFun hH_E 1) 0
    simpa [Matrix.conjTranspose_apply] using this.symm
  have hE00 : (Λ.mats k).mat 0 0 = (a0 : ℂ) := Complex.ext rfl hE00_im
  have hE11 : (Λ.mats k).mat 1 1 = (a1 : ℂ) := Complex.ext rfl hE11_im
  have hminor : Complex.normSq ((Λ.mats k).mat 0 1) ≤ a0 * a1 := by
    have hdet_nn : 0 ≤ ((Λ.mats k).mat.det).re := by
      have hdetC : (Λ.mats k).mat.det =
          (hH_E.eigenvalues 0 : ℂ) * (hH_E.eigenvalues 1 : ℂ) := by
        simpa [Fin.prod_univ_two] using hH_E.det_eq_prod_eigenvalues
      have hre := congrArg Complex.re hdetC
      simp only [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero] at hre
      rw [hre]
      exact mul_nonneg (hE_psd.eigenvalues_nonneg 0) (hE_psd.eigenvalues_nonneg 1)
    have hdet_eq : ((Λ.mats k).mat.det).re = a0 * a1 - Complex.normSq ((Λ.mats k).mat 0 1) := by
      rw [Matrix.det_fin_two, hE00, hE11, hE10]
      simp [Complex.mul_re, Complex.normSq_apply]
    linarith
  have hmX : X.m = xStateMat r00 r11 r22 r33 r03 r12 :=
    xStateMState_m r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
  have hμ_def : μ = (a0 + a1) / 2 := rfl
  have hpk_eq : (povmOutcomeProb X.SWAP Λ k : ℝ) = μ * (1 + x * v) := by
    have hprob : (povmOutcomeProb X.SWAP Λ k : ℝ) =
        ((Λ.mats k).mat * X.SWAP.traceLeft.m).trace.re := by
      change (⟪Λ.mats k, X.SWAP.traceLeft.M⟫_ℝ) = _
      rw [HermitianMat.inner_eq_re_trace]; rfl
    rw [hprob]
    have htrL : X.SWAP.traceLeft.m =
        ![![((r00 + r11 : ℝ) : ℂ), 0], ![0, ((r22 + r33 : ℝ) : ℂ)]] := by
      ext i j
      change (Matrix.traceLeft X.SWAP.m) i j = _
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.traceLeft, swap_m_apply, hmX, xStateMat, Fin.sum_univ_two]
    rw [htrL]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hE00, hE11, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    simp only [mul_zero, add_zero, zero_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have ha0_eq : a0 = μ + μ * v := by linarith [hμ_def, hμv_eq]
    have ha1_eq : a1 = μ - μ * v := by linarith [hμ_def, hμv_eq]
    rw [ha0_eq, ha1_eq]
    dsimp [x, xParam]
    nlinarith [htr]
  by_cases hpk0 : (povmOutcomeProb X.SWAP Λ k : ℝ) = 0
  · rw [hpk0, zero_mul]
    by_cases hμ0 : μ = 0
    · simp [hμ0]
    · have hp_zero : 1 + x * v = 0 := by
        have hmul : μ * (1 + x * v) = 0 := by linarith [hpk_eq, hpk0]
        exact (mul_eq_zero.mp hmul).resolve_left hμ0
      obtain ⟨_, hD0, hDle⟩ := realXState_p_and_delta_bounds r00 r11 r22 r33 r03 r12
        h00 h11 h22 h33 htr h03 h12 hv_mem.1 hv_mem.2
      have hD_zero : deltaSq y t s v = 0 := by rw [hp_zero] at hDle; linarith
      rw [gNat_eq_zero_of_p_zero hp_zero hD_zero, mul_zero]
  · have hpk_pos : 0 < (povmOutcomeProb X.SWAP Λ k : ℝ) :=
      lt_of_le_of_ne (povmOutcomeProb X.SWAP Λ k).zero_le (Ne.symm hpk0)
    have hμ_pos : 0 < μ := by
      by_contra hle
      have hμ0 : μ = 0 := le_antisymm (not_lt.mp hle) hμ_nn
      rw [hμ0, zero_mul] at hpk_eq
      exact hpk0 hpk_eq
    have hpv_pos : 0 < 1 + x * v := by nlinarith [hpk_pos, hpk_eq, hμ_pos]
    obtain ⟨_, hD0, hDle⟩ := realXState_p_and_delta_bounds r00 r11 r22 r33 r03 r12
      h00 h11 h22 h33 htr h03 h12 hv_mem.1 hv_mem.2
    let U := unnormPostMat X.SWAP (Λ.mats k)
    have hU00 : U 0 0 = ((r00 * a0 + r22 * a1 : ℝ) : ℂ) := by
      simp only [U, unnormPostMat_apply, Fin.sum_univ_two, swap_m_apply, hmX, xStateMat, hE00, hE11]
      push_cast; ring
    have hU11 : U 1 1 = ((r11 * a0 + r33 * a1 : ℝ) : ℂ) := by
      simp only [U, unnormPostMat_apply, Fin.sum_univ_two, swap_m_apply, hmX, xStateMat, hE00, hE11]
      push_cast; ring
    have hU01 : U 0 1 = (r03 : ℂ) * ((Λ.mats k).mat 1 0) + (r12 : ℂ) * ((Λ.mats k).mat 0 1) := by
      simp only [U, unnormPostMat_apply, Fin.sum_univ_two, swap_m_apply, hmX, xStateMat]
      ring
    have hU10 : U 1 0 = (r12 : ℂ) * ((Λ.mats k).mat 1 0) + (r03 : ℂ) * ((Λ.mats k).mat 0 1) := by
      simp only [U, unnormPostMat_apply, Fin.sum_univ_two, swap_m_apply, hmX, xStateMat]
      ring
    have hdetU : (U.det).re =
        (r00 * a0 + r22 * a1) * (r11 * a0 + r33 * a1) -
          (((r12 + r03) * ((Λ.mats k).mat 0 1).re) ^ 2 +
            ((r12 - r03) * ((Λ.mats k).mat 0 1).im) ^ 2) := by
      rw [Matrix.det_fin_two, hU00, hU11, hU01, hU10, hE10]
      simp [Complex.mul_re, Complex.add_re, Complex.sub_re, Complex.ofReal_re, Complex.ofReal_im]
      ring
    have hdetU_ge : μ ^ 2 * ((1 + x * v) ^ 2 - deltaSq y t s v) / 4 ≤ (U.det).re := by
      have ha0_eq : a0 = μ * (1 + v) := by linarith [hμ_def, hμv_eq]
      have ha1_eq : a1 = μ * (1 - v) := by linarith [hμ_def, hμv_eq]
      have hdiag : (r00 * a0 + r22 * a1) * (r11 * a0 + r33 * a1) =
          μ ^ 2 * ((1 + x * v) ^ 2 - (y + v * t) ^ 2) / 4 := by
        have hr33 : r33 = 1 - r00 - r11 - r22 := by linarith
        rw [ha0_eq, ha1_eq]
        dsimp [x, y, t, xParam, yParam, tParam]
        rw [hr33]; ring
      have hnsq_le : Complex.normSq ((Λ.mats k).mat 0 1) ≤ μ ^ 2 * (1 - v ^ 2) := by
        have hprod : a0 * a1 = μ ^ 2 * (1 - v ^ 2) := by rw [ha0_eq, ha1_eq]; ring
        linarith [hminor, hprod]
      have hu2_le : (uParam r03 r12) ^ 2 ≤ s ^ 2 := sq_le_sq.mpr hsu
      have hoff_le : ((r12 + r03) * ((Λ.mats k).mat 0 1).re) ^ 2 +
          ((r12 - r03) * ((Λ.mats k).mat 0 1).im) ^ 2 ≤
          μ ^ 2 * (1 - v ^ 2) * s ^ 2 / 4 := by
        have h1 : ((r12 + r03) * ((Λ.mats k).mat 0 1).re) ^ 2 =
            s ^ 2 * (((Λ.mats k).mat 0 1).re) ^ 2 / 4 := by dsimp [s, sParam]; ring
        have h2 : ((r12 - r03) * ((Λ.mats k).mat 0 1).im) ^ 2 =
            (uParam r03 r12) ^ 2 * (((Λ.mats k).mat 0 1).im) ^ 2 / 4 := by dsimp [uParam]; ring
        have hnsq : Complex.normSq ((Λ.mats k).mat 0 1) =
            (((Λ.mats k).mat 0 1).re) ^ 2 + (((Λ.mats k).mat 0 1).im) ^ 2 := by
          simp [Complex.normSq_apply, sq]
        calc ((r12 + r03) * ((Λ.mats k).mat 0 1).re) ^ 2 +
              ((r12 - r03) * ((Λ.mats k).mat 0 1).im) ^ 2
            = (s ^ 2 * (((Λ.mats k).mat 0 1).re) ^ 2 +
                (uParam r03 r12) ^ 2 * (((Λ.mats k).mat 0 1).im) ^ 2) / 4 := by
              linarith [h1, h2]
          _ ≤ (s ^ 2 * (((Λ.mats k).mat 0 1).re) ^ 2 +
                s ^ 2 * (((Λ.mats k).mat 0 1).im) ^ 2) / 4 := by
              gcongr
          _ = s ^ 2 * Complex.normSq ((Λ.mats k).mat 0 1) / 4 := by rw [hnsq]; ring
          _ ≤ s ^ 2 * (μ ^ 2 * (1 - v ^ 2)) / 4 := by gcongr
          _ = μ ^ 2 * (1 - v ^ 2) * s ^ 2 / 4 := by ring
      rw [hdetU, hdiag]
      unfold deltaSq
      linarith [hoff_le]
    set c : ℝ := Real.sqrt (deltaSq y t s v) / (1 + x * v)
    have hc0 : 0 ≤ c := div_nonneg (Real.sqrt_nonneg _) hpv_pos.le
    have hc1 : c ≤ 1 := (div_le_one hpv_pos).mpr (by
      rw [← Real.sqrt_sq hpv_pos.le]; exact Real.sqrt_le_sqrt hDle)
    have hpost_m : (postState X.SWAP Λ k).m =
        (((povmOutcomeProb X.SWAP Λ k : ℝ)⁻¹ : ℝ) : ℂ) • U :=
      postState_m_eq_csmul X.SWAP Λ k hpk0
    have hdet_post : (1 - c ^ 2) / 4 ≤ ((postState X.SWAP Λ k).m.det).re := by
      rw [hpost_m, det_smul_fin2_re]
      have hc2 : (1 - c ^ 2) / 4 =
          ((povmOutcomeProb X.SWAP Λ k : ℝ)⁻¹) ^ 2 *
            (μ ^ 2 * ((1 + x * v) ^ 2 - deltaSq y t s v) / 4) := by
        have hμ_ne : μ ≠ 0 := hμ_pos.ne'
        have hpv_ne : 1 + x * v ≠ 0 := hpv_pos.ne'
        dsimp only [c]
        rw [div_pow, Real.sq_sqrt hD0, hpk_eq]
        field_simp [hμ_ne, hpv_ne]
        ring
      rw [hc2]
      exact mul_le_mul_of_nonneg_left hdetU_ge (sq_nonneg _)
    have hS_ge := Sᵥₙ_fin2_ge_of_det_ge' (postState X.SWAP Λ k) hc0 hc1 hdet_post
    rw [gNat_eq_mul_binEntNat hpv_pos, hpk_eq]
    have hmul := mul_le_mul_of_nonneg_left hS_ge hpk_pos.le
    rw [hpk_eq] at hmul
    nlinarith [hmul]

/-- General-POVM conditional-entropy lower bound Eq. (8) for any real X-state with `|u| ≤ |s|`
and ANY finite-outcome POVM `Λ : POVM (Fin K) (Fin 2)` on subsystem `A` (applied to `X.SWAP`). -/
theorem realXState_povm_condEnt_ge (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (hsu : |uParam r03 r12| ≤ |sParam r03 r12|)
    {K : ℕ} (Λ : POVM (Fin K) (Fin 2)) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    ∃ (μ v : Fin K → ℝ),
      (∀ k, 0 ≤ μ k) ∧ (∑ k, μ k = 1) ∧
      (∀ k, -1 ≤ v k ∧ v k ≤ 1) ∧ (∑ k, μ k * v k = 0) ∧
      ∑ k, μ k * gNat x y t s (v k) ≤
        ∑ k, (povmOutcomeProb X.SWAP Λ k : ℝ) * Sᵥₙ (postState X.SWAP Λ k) := by
  intro X x y t s
  let a0 : Fin K → ℝ := fun k => ((Λ.mats k).mat 0 0).re
  let a1 : Fin K → ℝ := fun k => ((Λ.mats k).mat 1 1).re
  let μ : Fin K → ℝ := fun k => (a0 k + a1 k) / 2
  let v : Fin K → ℝ := fun k => if μ k = 0 then 0 else (a0 k - a1 k) / (2 * μ k)
  have ha0_nn : ∀ k, 0 ≤ a0 k := fun k =>
    (Complex.le_def.mp ((HermitianMat.zero_le_iff.mp (Λ.nonneg k)).diag_nonneg (i := 0))).1
  have ha1_nn : ∀ k, 0 ≤ a1 k := fun k =>
    (Complex.le_def.mp ((HermitianMat.zero_le_iff.mp (Λ.nonneg k)).diag_nonneg (i := 1))).1
  have hμ_nn : ∀ k, 0 ≤ μ k := fun k => by dsimp [μ]; linarith [ha0_nn k, ha1_nn k]
  have hsum_mat : (∑ k : Fin K, (Λ.mats k).mat) = 1 := by
    have h := congrArg HermitianMat.mat Λ.normalized
    rw [HermitianMat.mat_finset_sum] at h
    exact h
  have hsum_a0 : ∑ k : Fin K, a0 k = 1 := by
    simpa [a0, Matrix.sum_apply, Complex.re_sum] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hsum_mat
  have hsum_a1 : ∑ k : Fin K, a1 k = 1 := by
    simpa [a1, Matrix.sum_apply, Complex.re_sum] using
      congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 1 1).re) hsum_mat
  have hsum_μ : ∑ k : Fin K, μ k = 1 := by
    calc ∑ k, μ k = (∑ k, a0 k + ∑ k, a1 k) / 2 := by
            simp only [μ, ← Finset.sum_div, Finset.sum_add_distrib]
      _ = 1 := by rw [hsum_a0, hsum_a1]; norm_num
  have hv_mem : ∀ k, -1 ≤ v k ∧ v k ≤ 1 := by
    intro k
    dsimp [v]
    split_ifs with h0
    · norm_num
    · have hpos : 0 < μ k := lt_of_le_of_ne (hμ_nn k) (Ne.symm h0)
      constructor
      · rw [le_div_iff₀ (by linarith)]; dsimp [μ]; linarith [ha0_nn k]
      · rw [div_le_iff₀ (by linarith)]; dsimp [μ]; linarith [ha1_nn k]
  have hμv_eq : ∀ k, μ k * v k = (a0 k - a1 k) / 2 := by
    intro k
    dsimp [v]
    split_ifs with h0
    · have ha01 : a0 k = 0 ∧ a1 k = 0 := by
        dsimp [μ] at h0; exact ⟨by linarith [ha0_nn k, ha1_nn k], by linarith [ha0_nn k, ha1_nn k]⟩
      simp [h0, ha01.1, ha01.2]
    · field_simp [h0]
  have hsum_μv : ∑ k : Fin K, μ k * v k = 0 := by
    simp_rw [hμv_eq]
    calc ∑ k, (a0 k - a1 k) / 2 = (∑ k, a0 k - ∑ k, a1 k) / 2 := by
            simp only [← Finset.sum_div, Finset.sum_sub_distrib]
      _ = 0 := by rw [hsum_a0, hsum_a1]; norm_num
  refine ⟨μ, v, hμ_nn, hsum_μ, hv_mem, hsum_μv, ?_⟩
  exact Finset.sum_le_sum fun k _ =>
    realXState_povm_single_term_ge r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12 hsu Λ k

/-- Unitary for an `x-z` plane projective measurement `σ_n^A` along `n = (sin θ, 0, cos θ)`:
columns are `(cos(θ/2), sin(θ/2))` and `(-sin(θ/2), cos(θ/2))`. -/
def xzProjUnitary (θ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨![![(Real.cos (θ / 2) : ℂ), -(Real.sin (θ / 2) : ℂ)],
     ![(Real.sin (θ / 2) : ℂ),  (Real.cos (θ / 2) : ℂ)]], by
    have hsc : (Real.cos (θ / 2) : ℂ) * (Real.cos (θ / 2) : ℂ) +
        (Real.sin (θ / 2) : ℂ) * (Real.sin (θ / 2) : ℂ) = 1 := by
      have h := Real.cos_sq_add_sin_sq (θ / 2)
      exact_mod_cast (by nlinarith [h] :
        Real.cos (θ / 2) * Real.cos (θ / 2) + Real.sin (θ / 2) * Real.sin (θ / 2) = 1)
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_apply,
        Fin.sum_univ_two, -Complex.ofReal_cos, -Complex.ofReal_sin]
    · linear_combination hsc
    · ring
    · ring
    · linear_combination hsc⟩

/-- Entries of `unnormPostMat X.SWAP E` for any real X-state `X` and `2 × 2` operator `E`. -/
private lemma unnormPostMat_xState_swap_entries (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (E : HermitianMat (Fin 2) ℂ) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    let U := unnormPostMat X.SWAP E
    U 0 0 = (r00 : ℂ) * E.mat 0 0 + (r22 : ℂ) * E.mat 1 1 ∧
    U 1 1 = (r11 : ℂ) * E.mat 0 0 + (r33 : ℂ) * E.mat 1 1 ∧
    U 0 1 = (r03 : ℂ) * E.mat 1 0 + (r12 : ℂ) * E.mat 0 1 ∧
    U 1 0 = (r12 : ℂ) * E.mat 1 0 + (r03 : ℂ) * E.mat 0 1 := by
  intro X U
  have hmX : X.m = xStateMat r00 r11 r22 r33 r03 r12 :=
    xStateMState_m r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
  refine ⟨?_, ?_, ?_, ?_⟩
  · change unnormPostMat X.SWAP E 0 0 = _
    rw [unnormPostMat_apply]
    simp [Fin.sum_univ_two, swap_m_apply, hmX, xStateMat]
  · change unnormPostMat X.SWAP E 1 1 = _
    rw [unnormPostMat_apply]
    simp [Fin.sum_univ_two, swap_m_apply, hmX, xStateMat]
  · change unnormPostMat X.SWAP E 0 1 = _
    rw [unnormPostMat_apply]
    simp [Fin.sum_univ_two, swap_m_apply, hmX, xStateMat]
  · change unnormPostMat X.SWAP E 1 0 = _
    rw [unnormPostMat_apply]
    simp [Fin.sum_univ_two, swap_m_apply, hmX, xStateMat]

/-- Exact single-outcome conditional entropy contribution for any real `x-z`-plane rank-1 POVM
element `E_k = μ (I + n_x σ_x + n_z σ_z)` (`μ ≥ 0`, `n_x² + n_z² = 1`) on qubit `A`:
`p_k · Sᵥₙ(X_{B|k}) = μ · gNat x y t s n_z`. Used for both `x-z` projective measurements
and the 3-outcome POVM Eq. (16). -/
theorem realXState_rank1_xz_povm_term_exact (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    {K : ℕ} (Λ : POVM (Fin K) (Fin 2)) (k : Fin K)
    {μ nx nz : ℝ} (hμ : 0 ≤ μ) (hunit : nx ^ 2 + nz ^ 2 = 1)
    (hE00 : (Λ.mats k).mat 0 0 = ((μ * (1 + nz) : ℝ) : ℂ))
    (hE11 : (Λ.mats k).mat 1 1 = ((μ * (1 - nz) : ℝ) : ℂ))
    (hE01 : (Λ.mats k).mat 0 1 = ((μ * nx : ℝ) : ℂ))
    (hE10 : (Λ.mats k).mat 1 0 = ((μ * nx : ℝ) : ℂ)) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    (povmOutcomeProb X.SWAP Λ k : ℝ) * Sᵥₙ (postState X.SWAP Λ k) =
      μ * gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33)
        (tParam r00 r11 r22 r33) (sParam r03 r12) nz := by
  intro X
  set x := xParam r00 r11 r22 r33
  set y := yParam r00 r11 r22 r33
  set t := tParam r00 r11 r22 r33
  set s := sParam r03 r12
  have hmX : X.m = xStateMat r00 r11 r22 r33 r03 r12 :=
    xStateMState_m r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
  have hnz_mem : -1 ≤ nz ∧ nz ≤ 1 := by
    have hsq : nz ^ 2 ≤ 1 := by nlinarith only [hunit, sq_nonneg nx]
    exact ⟨by nlinarith only [hsq], by nlinarith only [hsq]⟩
  have hpk_eq : (povmOutcomeProb X.SWAP Λ k : ℝ) = μ * (1 + x * nz) := by
    have hprob : (povmOutcomeProb X.SWAP Λ k : ℝ) =
        ((Λ.mats k).mat * X.SWAP.traceLeft.m).trace.re := by
      change (⟪Λ.mats k, X.SWAP.traceLeft.M⟫_ℝ) = _
      rw [HermitianMat.inner_eq_re_trace]; rfl
    rw [hprob]
    have htrL : X.SWAP.traceLeft.m =
        ![![((r00 + r11 : ℝ) : ℂ), 0], ![0, ((r22 + r33 : ℝ) : ℂ)]] := by
      ext i j
      change (Matrix.traceLeft X.SWAP.m) i j = _
      fin_cases i <;> fin_cases j <;>
        simp [Matrix.traceLeft, swap_m_apply, hmX, xStateMat, Fin.sum_univ_two]
    rw [htrL]
    simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply, Fin.sum_univ_two,
      hE00, hE11, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    simp only [mul_zero, add_zero, zero_add, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, sub_zero]
    have hr33 : r33 = 1 - r00 - r11 - r22 := by linarith only [htr]
    dsimp [x, xParam]; rw [hr33]; ring
  obtain ⟨_, hD0, hDle⟩ := realXState_p_and_delta_bounds r00 r11 r22 r33 r03 r12
    h00 h11 h22 h33 htr h03 h12 hnz_mem.1 hnz_mem.2
  by_cases hpk0 : (povmOutcomeProb X.SWAP Λ k : ℝ) = 0
  · rw [hpk0, zero_mul]
    have hprod0 : μ * (1 + x * nz) = 0 := by linarith only [hpk_eq, hpk0]
    rcases mul_eq_zero.mp hprod0 with hμ0 | hpz
    · rw [hμ0, zero_mul]
    · have hDz : deltaSq y t s nz = 0 := by rw [hpz] at hDle; linarith only [hD0, hDle]
      rw [gNat_eq_zero_of_p_zero hpz hDz, mul_zero]
  · have hpk_pos : 0 < (povmOutcomeProb X.SWAP Λ k : ℝ) :=
      lt_of_le_of_ne (povmOutcomeProb X.SWAP Λ k).zero_le (Ne.symm hpk0)
    have hμ_pos : 0 < μ := by
      by_contra hle; push Not at hle
      have hμ0 : μ = 0 := le_antisymm hle hμ
      rw [hμ0, zero_mul] at hpk_eq; linarith only [hpk_eq, hpk_pos]
    have hpv_pos : 0 < 1 + x * nz := by
      by_contra hle; push Not at hle
      nlinarith only [hpk_eq, hpk_pos, hμ_pos, hle]
    let U := unnormPostMat X.SWAP (Λ.mats k)
    obtain ⟨hU00_raw, hU11_raw, hU01_raw, hU10_raw⟩ :=
      unnormPostMat_xState_swap_entries r00 r11 r22 r33 r03 r12
        h00 h11 h22 h33 htr h03 h12 (Λ.mats k)
    have hU00 : U 0 0 = ((μ * (r00 * (1 + nz) + r22 * (1 - nz)) : ℝ) : ℂ) := by
      rw [show U 0 0 = _ from hU00_raw, hE00, hE11]; push_cast; ring
    have hU11 : U 1 1 = ((μ * (r11 * (1 + nz) + r33 * (1 - nz)) : ℝ) : ℂ) := by
      rw [show U 1 1 = _ from hU11_raw, hE00, hE11]; push_cast; ring
    have hU01 : U 0 1 = ((μ * ((r12 + r03) * nx) : ℝ) : ℂ) := by
      rw [show U 0 1 = _ from hU01_raw, hE01, hE10]; push_cast; ring
    have hU10 : U 1 0 = ((μ * ((r12 + r03) * nx) : ℝ) : ℂ) := by
      rw [show U 1 0 = _ from hU10_raw, hE01, hE10]; push_cast; ring
    have hdetU : (U.det).re = μ ^ 2 * ((1 + x * nz) ^ 2 - deltaSq y t s nz) / 4 := by
      rw [Matrix.det_fin_two, hU00, hU11, hU01, hU10]
      simp only [Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        mul_zero, sub_zero]
      have hnx2 : nx ^ 2 = 1 - nz ^ 2 := by linarith only [hunit]
      have hoff : (μ * ((r12 + r03) * nx)) * (μ * ((r12 + r03) * nx)) =
          μ ^ 2 * ((1 - nz ^ 2) * s ^ 2 / 4) := by
        calc (μ * ((r12 + r03) * nx)) * (μ * ((r12 + r03) * nx))
            = μ ^ 2 * (r12 + r03) ^ 2 * nx ^ 2 := by ring
          _ = μ ^ 2 * (r12 + r03) ^ 2 * (1 - nz ^ 2) := by rw [hnx2]
          _ = μ ^ 2 * ((1 - nz ^ 2) * s ^ 2 / 4) := by dsimp [s, sParam]; ring
      have hdiag : (μ * (r00 * (1 + nz) + r22 * (1 - nz))) *
          (μ * (r11 * (1 + nz) + r33 * (1 - nz))) =
          μ ^ 2 * (((1 + x * nz) ^ 2 - (y + nz * t) ^ 2) / 4) := by
        have hr33 : r33 = 1 - r00 - r11 - r22 := by linarith only [htr]
        dsimp [x, y, t, xParam, yParam, tParam]; rw [hr33]; ring
      unfold deltaSq
      linarith only [hoff, hdiag]
    set r : ℝ := Real.sqrt (deltaSq y t s nz) / (1 + x * nz)
    have hpost_m : (postState X.SWAP Λ k).m =
        (((povmOutcomeProb X.SWAP Λ k : ℝ)⁻¹ : ℝ) : ℂ) • U :=
      postState_m_eq_csmul X.SWAP Λ k hpk0
    have hdet_post : ((postState X.SWAP Λ k).m.det).re = (1 - r ^ 2) / 4 := by
      rw [hpost_m, det_smul_fin2_re, hdetU, hpk_eq]
      have hpv_ne : 1 + x * nz ≠ 0 := hpv_pos.ne'
      have hμ_ne : μ ≠ 0 := hμ_pos.ne'
      dsimp only [r]
      rw [div_pow, Real.sq_sqrt hD0]
      field_simp [hpv_ne, hμ_ne]
      ring
    have hS := Sᵥₙ_fin2_eq_binEntNat_of_det (postState X.SWAP Λ k) hdet_post
    rw [hS, hpk_eq, gNat_eq_mul_binEntNat hpv_pos]
    ring

private lemma xzProj_basisPOVM_entries (θ : ℝ) :
    let Λ := basisPOVM (xzProjUnitary θ)
    ((Λ.mats 0).mat 0 0 = (((1 / 2 : ℝ) * (1 + Real.cos θ) : ℝ) : ℂ) ∧
     (Λ.mats 0).mat 1 1 = (((1 / 2 : ℝ) * (1 - Real.cos θ) : ℝ) : ℂ) ∧
     (Λ.mats 0).mat 0 1 = (((1 / 2 : ℝ) * Real.sin θ : ℝ) : ℂ) ∧
     (Λ.mats 0).mat 1 0 = (((1 / 2 : ℝ) * Real.sin θ : ℝ) : ℂ)) ∧
    ((Λ.mats 1).mat 0 0 = (((1 / 2 : ℝ) * (1 + -Real.cos θ) : ℝ) : ℂ) ∧
     (Λ.mats 1).mat 1 1 = (((1 / 2 : ℝ) * (1 - -Real.cos θ) : ℝ) : ℂ) ∧
     (Λ.mats 1).mat 0 1 = (((1 / 2 : ℝ) * -Real.sin θ : ℝ) : ℂ) ∧
     (Λ.mats 1).mat 1 0 = (((1 / 2 : ℝ) * -Real.sin θ : ℝ) : ℂ)) := by
  intro Λ
  have hcos : Real.cos (θ / 2) ^ 2 - Real.sin (θ / 2) ^ 2 = Real.cos θ := by
    have := Real.cos_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith [Real.cos_sq_add_sin_sq (θ / 2)]
  have hsin : 2 * Real.sin (θ / 2) * Real.cos (θ / 2) = Real.sin θ := by
    have := Real.sin_two_mul (θ / 2)
    rw [show 2 * (θ / 2) = θ by ring] at this
    linarith
  have hcs2 : Real.cos (θ / 2) ^ 2 = (1 + Real.cos θ) / 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ / 2), hcos]
  have hsn2 : Real.sin (θ / 2) ^ 2 = (1 - Real.cos θ) / 2 := by
    linarith [Real.cos_sq_add_sin_sq (θ / 2), hcos]
  have hbasis_entry : ∀ (k i j : Fin 2),
      (Λ.mats k).mat i j = (xzProjUnitary θ).val i k * star ((xzProjUnitary θ).val j k) := by
    intro k i j
    change ((xzProjUnitary θ).val * Matrix.single k k (1 : ℂ) * (xzProjUnitary θ).valᴴ :
        Matrix (Fin 2) (Fin 2) ℂ) i j = _
    fin_cases k <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · rw [hbasis_entry]; simp only [xzProjUnitary, Matrix.cons_val_zero, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (by nlinarith only [hcs2] : Real.cos (θ / 2) * Real.cos (θ / 2) = (1 / 2) * (1 + Real.cos θ))
  · rw [hbasis_entry]; simp only [xzProjUnitary, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (by nlinarith only [hsn2] : Real.sin (θ / 2) * Real.sin (θ / 2) = (1 / 2) * (1 - Real.cos θ))
  · rw [hbasis_entry]; simp only [xzProjUnitary, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (by nlinarith only [hsin] : Real.cos (θ / 2) * Real.sin (θ / 2) = (1 / 2) * Real.sin θ)
  · rw [hbasis_entry]; simp only [xzProjUnitary, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (by nlinarith only [hsin] : Real.sin (θ / 2) * Real.cos (θ / 2) = (1 / 2) * Real.sin θ)
  · rw [hbasis_entry]; simp only [xzProjUnitary, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_neg, Complex.conj_ofReal, neg_mul, mul_neg, neg_neg]
    exact_mod_cast (by nlinarith only [hsn2] : Real.sin (θ / 2) * Real.sin (θ / 2) = (1 / 2) * (1 + -Real.cos θ))
  · rw [hbasis_entry]; simp only [xzProjUnitary, Matrix.cons_val_one, Matrix.cons_val_fin_one, Complex.star_def, Complex.conj_ofReal]
    exact_mod_cast (by nlinarith only [hcs2] : Real.cos (θ / 2) * Real.cos (θ / 2) = (1 / 2) * (1 - -Real.cos θ))
  · rw [hbasis_entry]; simp only [xzProjUnitary, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      Complex.conj_ofReal, neg_mul]
    exact_mod_cast (by nlinarith only [hsin] : -(Real.sin (θ / 2) * Real.cos (θ / 2)) = (1 / 2) * -Real.sin θ)
  · rw [hbasis_entry]; simp only [xzProjUnitary, Matrix.cons_val_zero, Matrix.cons_val_one, Complex.star_def,
      map_neg, Complex.conj_ofReal, mul_neg]
    exact_mod_cast (by nlinarith only [hsin] : -(Real.cos (θ / 2) * Real.sin (θ / 2)) = -((1 / 2) * Real.sin θ))

/-- Exact conditional entropy (in nats) of a real X-state under the `x-z` plane projective
measurement `xzProjUnitary θ` on subsystem `A`:
`∑_k p_k Sᵥₙ(X_{B|k}) = (gNat(cos θ) + gNat(-cos θ)) / 2` (Eqs. (7)–(9) & (14)). -/
theorem realXState_projMeas_xz_exact (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (_hsu : |uParam r03 r12| ≤ |sParam r03 r12|) (θ : ℝ) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    ∑ k : Fin 2, (povmOutcomeProb X.SWAP (basisPOVM (xzProjUnitary θ)) k : ℝ) *
        Sᵥₙ (postState X.SWAP (basisPOVM (xzProjUnitary θ)) k) =
      (gNat x y t s (Real.cos θ) + gNat x y t s (-Real.cos θ)) / 2 := by
  intro X x y t s
  obtain ⟨⟨h00E, h01E, h02E, h03E⟩, ⟨h10E, h11E, h12E, h13E⟩⟩ := xzProj_basisPOVM_entries θ
  have ht0 := realXState_rank1_xz_povm_term_exact r00 r11 r22 r33 r03 r12
    h00 h11 h22 h33 htr h03 h12 (basisPOVM (xzProjUnitary θ)) 0
    (by norm_num) (Real.sin_sq_add_cos_sq θ) h00E h01E h02E h03E
  have ht1 := realXState_rank1_xz_povm_term_exact r00 r11 r22 r33 r03 r12
    h00 h11 h22 h33 htr h03 h12 (basisPOVM (xzProjUnitary θ)) 1
    (by norm_num) (by rw [neg_sq, neg_sq]; exact Real.sin_sq_add_cos_sq θ) h10E h11E h12E h13E
  rw [Fin.sum_univ_two, ht0, ht1]
  ring

/-- For every real X-state with `|u| ≤ |s|`, the optimal von Neumann measurement lies in the
`x-z` plane (p. 2 right col), so
`D_A(X) = (Sᵥₙ X.traceRight - Sᵥₙ X + ⨅ θ, (gNat(cos θ) + gNat(-cos θ))/2) / ln 2`. -/
theorem realXState_projDiscordA_eq_inf (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (hsu : |uParam r03 r12| ≤ |sParam r03 r12|) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let F : ℝ → ℝ := fun z => (gNat x y t s z + gNat x y t s (-z)) / 2
    projClassicalCorrA X = Sᵥₙ X.SWAP.traceRight - ⨅ θ : ℝ, F (Real.cos θ) ∧
    projDiscordA_bit X =
      (Sᵥₙ X.traceRight - Sᵥₙ X + ⨅ θ : ℝ, F (Real.cos θ)) / Real.log 2 := by
  intro X x y t s F
  have hF_nn : ∀ θ : ℝ, 0 ≤ F (Real.cos θ) := by
    intro θ
    have h := realXState_projMeas_xz_exact r00 r11 r22 r33 r03 r12
      h00 h11 h22 h33 htr h03 h12 hsu θ
    dsimp only [F]
    rw [← h]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (povmOutcomeProb _ _ k).zero_le (Sᵥₙ_nonneg _)
  have hbddF : BddBelow (Set.range fun θ : ℝ => F (Real.cos θ)) :=
    ⟨0, by rintro _ ⟨θ, rfl⟩; exact hF_nn θ⟩
  have hJ : projClassicalCorrA X = Sᵥₙ X.SWAP.traceRight - ⨅ θ : ℝ, F (Real.cos θ) := by
    apply le_antisymm
    · unfold projClassicalCorrA
      refine ciSup_le fun U => ?_
      rw [qMutualInfo_qcState_eq_povmHolevo]
      unfold povmHolevo
      have htrE : ∀ k : Fin 2, ((basisPOVM U).mats k).mat.trace = 1 := by
        intro k
        change (U.val * Matrix.single k k 1 * U.valᴴ).trace = 1
        rw [Matrix.trace_mul_cycle]
        have hU : U.valᴴ * U.val = 1 := by
          simpa [Matrix.star_eq_conjTranspose] using
            (Matrix.mem_unitaryGroup_iff'.mp U.property)
        rw [hU, Matrix.one_mul]
        fin_cases k <;> simp [Matrix.trace]
      let a0 : Fin 2 → ℝ := fun k => (((basisPOVM U).mats k).mat 0 0).re
      let a1 : Fin 2 → ℝ := fun k => (((basisPOVM U).mats k).mat 1 1).re
      have ha01 : ∀ k : Fin 2, a0 k + a1 k = 1 := by
        intro k
        simpa [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two, a0, a1] using
          congrArg Complex.re (htrE k)
      have hsum_mat : (∑ k : Fin 2, ((basisPOVM U).mats k).mat) = 1 := by
        have h := congrArg HermitianMat.mat (basisPOVM U).normalized
        rw [HermitianMat.mat_finset_sum] at h
        exact h
      have hsum_a0 : a0 0 + a0 1 = 1 := by
        simpa [Fin.sum_univ_two, a0] using
          congrArg (fun M : Matrix (Fin 2) (Fin 2) ℂ => (M 0 0).re) hsum_mat
      have ha0_nn : ∀ k, 0 ≤ a0 k := fun k =>
        (Complex.le_def.mp ((HermitianMat.zero_le_iff.mp ((basisPOVM U).nonneg k)).diag_nonneg (i := 0))).1
      have ha1_nn : ∀ k, 0 ≤ a1 k := fun k =>
        (Complex.le_def.mp ((HermitianMat.zero_le_iff.mp ((basisPOVM U).nonneg k)).diag_nonneg (i := 1))).1
      set nz : ℝ := a0 0 - a1 0
      have hnz1 : -1 ≤ nz := by linarith [ha0_nn 0, ha01 0]
      have hnz2 : nz ≤ 1 := by linarith [ha1_nn 0, ha01 0]
      set θ : ℝ := Real.arccos nz
      have hcosθ : Real.cos θ = nz := Real.cos_arccos hnz1 hnz2
      have h0 := realXState_povm_single_term_ge r00 r11 r22 r33 r03 r12
        h00 h11 h22 h33 htr h03 h12 hsu (basisPOVM U) 0
      have h1 := realXState_povm_single_term_ge r00 r11 r22 r33 r03 r12
        h00 h11 h22 h33 htr h03 h12 hsu (basisPOVM U) 1
      have hμ0 : (a0 0 + a1 0) / 2 = 1 / 2 := by linarith [ha01 0]
      have hμ1 : (a0 1 + a1 1) / 2 = 1 / 2 := by linarith [ha01 1]
      have hv0 : (if (a0 0 + a1 0) / 2 = 0 then (0 : ℝ) else
          (a0 0 - a1 0) / (2 * ((a0 0 + a1 0) / 2))) = nz := by
        rw [hμ0]; norm_num [nz]
      have hv1 : (if (a0 1 + a1 1) / 2 = 0 then (0 : ℝ) else
          (a0 1 - a1 1) / (2 * ((a0 1 + a1 1) / 2))) = -nz := by
        rw [hμ1]; norm_num [nz]; linarith [ha01 0, ha01 1, hsum_a0]
      dsimp only at h0 h1
      rw [show (((basisPOVM U).mats 0).mat 0 0).re = a0 0 from rfl,
          show (((basisPOVM U).mats 0).mat 1 1).re = a1 0 from rfl,
          hv0, hμ0] at h0
      rw [show (((basisPOVM U).mats 1).mat 0 0).re = a0 1 from rfl,
          show (((basisPOVM U).mats 1).mat 1 1).re = a1 1 from rfl,
          hv1, hμ1] at h1
      have hsum_ge : F (Real.cos θ) ≤
          ∑ k : Fin 2, (povmOutcomeProb X.SWAP (basisPOVM U) k : ℝ) *
            Sᵥₙ (postState X.SWAP (basisPOVM U) k) := by
        rw [Fin.sum_univ_two, hcosθ]
        dsimp only [F]
        linarith
      have hinf_le : ⨅ θ' : ℝ, F (Real.cos θ') ≤ F (Real.cos θ) := ciInf_le hbddF θ
      linarith
    · refine sub_le_iff_le_add.mpr ?_
      have hle_all : ∀ θ : ℝ, Sᵥₙ X.SWAP.traceRight - projClassicalCorrA X ≤ F (Real.cos θ) := by
        intro θ
        have hsup : qMutualInfo (qcState X.SWAP (basisPOVM (xzProjUnitary θ))) ≤
            projClassicalCorrA X := by
          unfold projClassicalCorrA
          refine le_ciSup (f := fun U => qMutualInfo (qcState X.SWAP (basisPOVM U))) ?_ (xzProjUnitary θ)
          refine ⟨Sᵥₙ X.SWAP.traceRight, ?_⟩
          rintro _ ⟨U, rfl⟩
          dsimp only
          rw [qMutualInfo_qcState_eq_povmHolevo]
          unfold povmHolevo
          have hnn : 0 ≤ ∑ k : Fin 2, (povmOutcomeProb X.SWAP (basisPOVM U) k : ℝ) *
              Sᵥₙ (postState X.SWAP (basisPOVM U) k) :=
            Finset.sum_nonneg fun k _ => mul_nonneg (povmOutcomeProb _ _ k).zero_le (Sᵥₙ_nonneg _)
          linarith
        rw [qMutualInfo_qcState_eq_povmHolevo] at hsup
        unfold povmHolevo at hsup
        rw [realXState_projMeas_xz_exact r00 r11 r22 r33 r03 r12
          h00 h11 h22 h33 htr h03 h12 hsu θ] at hsup
        dsimp only [F]
        linarith
      have hle_inf : Sᵥₙ X.SWAP.traceRight - projClassicalCorrA X ≤ ⨅ θ : ℝ, F (Real.cos θ) :=
        le_ciInf hle_all
      linarith
  refine ⟨hJ, ?_⟩
  unfold projDiscordA_bit
  rw [hJ]
  have hS_swap : Sᵥₙ X.SWAP = Sᵥₙ X := by
    unfold MState.SWAP; exact Sᵥₙ_relabel X (Equiv.prodComm (Fin 2) (Fin 2))
  have htrL_swap : X.SWAP.traceLeft = X.traceRight := by
    apply MState.ext_m
    ext i j
    change Matrix.traceLeft X.SWAP.m i j = Matrix.traceRight X.m i j
    simp [Matrix.traceLeft, Matrix.traceRight, MState.SWAP, MState.relabel_m]
  unfold qMutualInfo
  rw [hS_swap, htrL_swap]
  ring

/-! ## Section 3: Exact derivatives of `gNat`, Eq. (10) Hessian erratum `e001` & repair `s001`,
and the universal `Φ(u) - K₀` factorization -/

/-- Exact first derivative of `gNat x y t s` in nats. -/
def gNatDeriv (x y t s n : ℝ) : ℝ :=
  let p := 1 + x * n
  let sq := Real.sqrt (deltaSq y t s n)
  let sqp := (-n * s ^ 2 + t * (y + n * t)) / sq
  x * Real.log p - ((x + sqp) / 2) * Real.log ((p + sq) / 2) -
    ((x - sqp) / 2) * Real.log ((p - sq) / 2)

/-- Exact second derivative of `gNat x y t s` in nats (single-outcome core of Eq. (10)). -/
def gNatSecond (x y t s n : ℝ) : ℝ :=
  let p := 1 + x * n
  let D := deltaSq y t s n
  let sq := Real.sqrt D
  let gp := (p + sq) / 2
  let gm := (p - sq) / 2
  let sqp := (-n * s ^ 2 + t * (y + n * t)) / sq
  let lam := gm * ((x + sqp) / 2) - gp * ((x - sqp) / 2)
  (-(lam ^ 2 / (p * gp * gm))) -
    (s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / (2 * sq ^ 3)) * Real.log (gp / gm)

/-- The linear numerator `L(n) = (t y - x (s² + y²)) + n (t² - s² - x y t)` satisfying
`2 √Δ · Λ = L(n)` and `(d/dn)(Δ / (1 + x n)²) = 2 L(n) / (1 + x n)³`. -/
def linearL (x y t s n : ℝ) : ℝ :=
  (t * y - x * (s ^ 2 + y ^ 2)) + n * (t ^ 2 - s ^ 2 - x * y * t)

/-- Universal auxiliary function `Φ(u) = ((1 - u²) / u²) (artanh(u) / u - 1)` on `(0, 1)`. -/
def phiFunc (u : ℝ) : ℝ :=
  ((1 - u ^ 2) / u ^ 2) * (Real.log ((1 + u) / (1 - u)) / (2 * u) - 1)

/-- Boundary thresholds `s_- = 2 |√(ρ₀₀ ρ₃₃) - √(ρ₁₁ ρ₂₂)|` and
`s_+ = 2 (√(ρ₀₀ ρ₃₃) + √(ρ₁₁ ρ₂₂))` of Condition (ii). -/
def sMinus (r00 r11 r22 r33 : ℝ) : ℝ :=
  2 * |Real.sqrt (r00 * r33) - Real.sqrt (r11 * r22)|

def sPlus (r00 r11 r22 r33 : ℝ) : ℝ :=
  2 * (Real.sqrt (r00 * r33) + Real.sqrt (r11 * r22))

/-- Constant `K₀ = (s_-² - s²)(s_+² - s²) / (s² (y² + s² - t²))` appearing in
`gNatSecond = (s² (y² + s² - t²) / (p (p² - Δ))) (Φ(u(n)) - K₀)`. -/
def k0Const (r00 r11 r22 r33 r03 r12 : ℝ) : ℝ :=
  let y := yParam r00 r11 r22 r33
  let t := tParam r00 r11 r22 r33
  let s := sParam r03 r12
  let sm := sMinus r00 r11 r22 r33
  let sp := sPlus r00 r11 r22 r33
  ((sm ^ 2 - s ^ 2) * (sp ^ 2 - s ^ 2)) / (s ^ 2 * (y ^ 2 + s ^ 2 - t ^ 2))

/-- Exact first and second derivatives of `gNat x y t s` at any interior point with
`p = 1 + x n > 0`, `Δ(n) > 0`, and `p - √Δ(n) > 0`. -/
theorem gNat_hasDerivAt_first_and_second {x y t s n : ℝ}
    (hp : 0 < 1 + x * n) (hD : 0 < deltaSq y t s n)
    (hgm : 0 < (1 + x * n - Real.sqrt (deltaSq y t s n)) / 2) :
    HasDerivAt (gNat x y t s) (gNatDeriv x y t s n) n ∧
    HasDerivAt (gNatDeriv x y t s) (gNatSecond x y t s n) n := by
  set p := 1 + x * n
  set D := deltaSq y t s n
  set sq := Real.sqrt D
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hD
  have hgp_pos : 0 < (p + sq) / 2 := by linarith
  have hdp : HasDerivAt (fun z => 1 + x * z) x n := by
    simpa using ((hasDerivAt_id n).const_mul x).const_add (1 : ℝ)
  have hdD : HasDerivAt (deltaSq y t s) (2 * (-n * s ^ 2 + t * (y + n * t))) n := by
    have hfun : deltaSq y t s = fun z => (1 - z ^ 2) * s ^ 2 + (y + z * t) ^ 2 := rfl
    rw [hfun]
    have h1 : HasDerivAt (fun z : ℝ => (1 - z ^ 2) * s ^ 2) (-(2 * n) * s ^ 2) n := by
      have hsqz : HasDerivAt (fun z : ℝ => z ^ 2) (2 * n) n := by
        simpa [pow_one] using hasDerivAt_pow 2 n
      simpa using (hsqz.const_sub (1 : ℝ)).mul_const (s ^ 2)
    have h2 : HasDerivAt (fun z : ℝ => (y + z * t) ^ 2) (2 * (y + n * t) * t) n := by
      have hlin : HasDerivAt (fun z : ℝ => y + z * t) t n := by
        simpa using ((hasDerivAt_id n).mul_const t).const_add y
      have hpow := hlin.fun_pow 2
      simpa [pow_one] using hpow
    convert h1.fun_add h2 using 1
    ring
  have hdsq : HasDerivAt (fun z => Real.sqrt (deltaSq y t s z))
      ((-n * s ^ 2 + t * (y + n * t)) / sq) n := by
    have hfun : (fun z => Real.sqrt (deltaSq y t s z)) =
        (fun z => (deltaSq y t s z) ^ (1 / 2 : ℝ)) := by
      ext z; exact Real.sqrt_eq_rpow _
    rw [hfun]
    have hr := hdD.rpow_const (p := (1 / 2 : ℝ)) (Or.inl hD.ne')
    convert hr using 1
    have hrpow : (deltaSq y t s n) ^ ((1 / 2 : ℝ) - 1) = sq⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg hD.le,
        ← Real.sqrt_eq_rpow]
    rw [hrpow]
    field_simp [hsq_pos.ne']
  have hdgp : HasDerivAt (fun z => (1 + x * z + Real.sqrt (deltaSq y t s z)) / 2)
      ((x + (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) n :=
    (hdp.fun_add hdsq).div_const 2
  have hdgm : HasDerivAt (fun z => (1 + x * z - Real.sqrt (deltaSq y t s z)) / 2)
      ((x - (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) n :=
    (hdp.fun_sub hdsq).div_const 2
  have hfirst : HasDerivAt (gNat x y t s) (gNatDeriv x y t s n) n := by
    have hfun : gNat x y t s = fun z =>
        Real.negMulLog ((1 + x * z + Real.sqrt (deltaSq y t s z)) / 2) +
          Real.negMulLog ((1 + x * z - Real.sqrt (deltaSq y t s z)) / 2) -
          Real.negMulLog (1 + x * z) := rfl
    rw [hfun]
    have hf1 := (Real.hasDerivAt_negMulLog hgp_pos.ne').comp n hdgp
    have hf2 := (Real.hasDerivAt_negMulLog hgm.ne').comp n hdgm
    have hf3 := (Real.hasDerivAt_negMulLog hp.ne').comp n hdp
    have hcomb := (hf1.fun_add hf2).fun_sub hf3
    change HasDerivAt (fun z => (Real.negMulLog ∘ fun w => (1 + x * w + Real.sqrt (deltaSq y t s w)) / 2) z +
        (Real.negMulLog ∘ fun w => (1 + x * w - Real.sqrt (deltaSq y t s w)) / 2) z -
        (Real.negMulLog ∘ fun w => 1 + x * w) z) (gNatDeriv x y t s n) n
    convert hcomb using 1
    unfold gNatDeriv
    dsimp only [p, D, sq]
    ring
  refine ⟨hfirst, ?_⟩
  have hd_num : HasDerivAt (fun z : ℝ => -z * s ^ 2 + t * (y + z * t)) (t ^ 2 - s ^ 2) n := by
    have h1 : HasDerivAt (fun z : ℝ => -z * s ^ 2) (-s ^ 2) n := by
      simpa using (hasDerivAt_id n).neg.mul_const (s ^ 2)
    have h2 : HasDerivAt (fun z : ℝ => t * (y + z * t)) (t * t) n := by
      have hlin : HasDerivAt (fun z : ℝ => y + z * t) t n := by
        simpa using ((hasDerivAt_id n).mul_const t).const_add y
      simpa using hlin.const_mul t
    convert h1.fun_add h2 using 1
    ring
  have hd_sqp : HasDerivAt
      (fun z : ℝ => (-z * s ^ 2 + t * (y + z * t)) / Real.sqrt (deltaSq y t s z))
      (s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / sq ^ 3) n := by
    have h := hd_num.fun_div hdsq hsq_pos.ne'
    convert h using 1
    have hsq2 : sq ^ 2 = (1 - n ^ 2) * s ^ 2 + (y + n * t) ^ 2 := Real.sq_sqrt hD.le
    change s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / sq ^ 3 =
      ((t ^ 2 - s ^ 2) * sq - (-n * s ^ 2 + t * (y + n * t)) *
        ((-n * s ^ 2 + t * (y + n * t)) / sq)) / sq ^ 2
    field_simp [hsq_pos.ne']
    nlinarith [hsq2]
  have hd_logp : HasDerivAt (fun z => Real.log (1 + x * z)) (x / p) n :=
    hdp.log hp.ne'
  have hd_loggp : HasDerivAt
      (fun z => Real.log ((1 + x * z + Real.sqrt (deltaSq y t s z)) / 2))
      (((x + (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) / ((p + sq) / 2)) n :=
    hdgp.log hgp_pos.ne'
  have hd_loggm : HasDerivAt
      (fun z => Real.log ((1 + x * z - Real.sqrt (deltaSq y t s z)) / 2))
      (((x - (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) / ((p - sq) / 2)) n :=
    hdgm.log hgm.ne'
  have h1 : HasDerivAt (fun z => x * Real.log (1 + x * z)) (x * (x / p)) n :=
    hd_logp.const_mul x
  have h2 : HasDerivAt
      (fun z => ((x + (-z * s ^ 2 + t * (y + z * t)) / Real.sqrt (deltaSq y t s z)) / 2) *
        Real.log ((1 + x * z + Real.sqrt (deltaSq y t s z)) / 2))
      (((s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / sq ^ 3) / 2) * Real.log ((p + sq) / 2) +
        ((x + (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) *
          (((x + (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) / ((p + sq) / 2))) n := by
    have hc : HasDerivAt
        (fun z => (x + (-z * s ^ 2 + t * (y + z * t)) / Real.sqrt (deltaSq y t s z)) / 2)
        ((s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / sq ^ 3) / 2) n := by
      simpa using (hd_sqp.const_add x).div_const 2
    exact hc.fun_mul hd_loggp
  have h3 : HasDerivAt
      (fun z => ((x - (-z * s ^ 2 + t * (y + z * t)) / Real.sqrt (deltaSq y t s z)) / 2) *
        Real.log ((1 + x * z - Real.sqrt (deltaSq y t s z)) / 2))
      ((-(s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / sq ^ 3) / 2) * Real.log ((p - sq) / 2) +
        ((x - (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) *
          (((x - (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) / ((p - sq) / 2))) n := by
    have hc : HasDerivAt
        (fun z => (x - (-z * s ^ 2 + t * (y + z * t)) / Real.sqrt (deltaSq y t s z)) / 2)
        (-(s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / sq ^ 3) / 2) n := by
      simpa using (hd_sqp.const_sub x).div_const 2
    exact hc.fun_mul hd_loggm
  have hfun2 : gNatDeriv x y t s = fun z =>
      x * Real.log (1 + x * z) -
        ((x + (-z * s ^ 2 + t * (y + z * t)) / Real.sqrt (deltaSq y t s z)) / 2) *
          Real.log ((1 + x * z + Real.sqrt (deltaSq y t s z)) / 2) -
        ((x - (-z * s ^ 2 + t * (y + z * t)) / Real.sqrt (deltaSq y t s z)) / 2) *
          Real.log ((1 + x * z - Real.sqrt (deltaSq y t s z)) / 2) := rfl
  rw [hfun2]
  have hcomb := (h1.fun_sub h2).fun_sub h3
  convert hcomb using 1
  unfold gNatSecond
  change -( ((p - sq) / 2 * ((x + (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) -
        (p + sq) / 2 * ((x - (-n * s ^ 2 + t * (y + n * t)) / sq) / 2)) ^ 2 /
      (p * ((p + sq) / 2) * ((p - sq) / 2))) -
    s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / (2 * sq ^ 3) * Real.log (((p + sq) / 2) / ((p - sq) / 2)) =
    x * (x / p) -
      (s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / sq ^ 3 / 2 * Real.log ((p + sq) / 2) +
        (x + (-n * s ^ 2 + t * (y + n * t)) / sq) / 2 *
          ((x + (-n * s ^ 2 + t * (y + n * t)) / sq) / 2 / ((p + sq) / 2))) -
      (-(s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / sq ^ 3) / 2 * Real.log ((p - sq) / 2) +
        (x - (-n * s ^ 2 + t * (y + n * t)) / sq) / 2 *
          ((x - (-n * s ^ 2 + t * (y + n * t)) / sq) / 2 / ((p - sq) / 2)))
  have hp_ne : p ≠ 0 := hp.ne'
  have hgp_ne : (p + sq) / 2 ≠ 0 := hgp_pos.ne'
  have hgm_ne : (p - sq) / 2 ≠ 0 := hgm.ne'
  rw [Real.log_div hgp_ne hgm_ne]
  set gp := (p + sq) / 2
  set gm := (p - sq) / 2
  set gpp := (x + (-n * s ^ 2 + t * (y + n * t)) / sq) / 2
  set gmp := (x - (-n * s ^ 2 + t * (y + n * t)) / sq) / 2
  have hrat : -((gm * gpp - gp * gmp) ^ 2 / (p * gp * gm)) =
      x * (x / p) - gpp * (gpp / gp) - gmp * (gmp / gm) := by
    have hsum_g : gp + gm = p := by dsimp [gp, gm]; ring
    have hsum_d : gpp + gmp = x := by dsimp [gpp, gmp]; ring
    have hpg : gp + gm ≠ 0 := by rwa [hsum_g]
    rw [← hsum_g, ← hsum_d]
    field_simp [hpg, hgp_ne, hgm_ne]
    ring
  rw [hrat]
  ring

/-- **Repair `s001` for Sec. II Eq. (10)**: for any `K + 1`-outcome POVM weight vector
`μ : Fin (K + 1) → ℝ` (`μ_last > 0`) and independent variables `n : Fin K → ℝ` (with
`n_last(n) = -(∑_k μ_k n_k) / μ_last`), the Hessian `W_{ij} = ∂² S_X / ∂n_i ∂n_j` of the
base-2 conditional entropy `S_X` (Eq. (9)) satisfies **`W_{ij} * ln 2 = RHS_Eq10`**,
NOT `W_{ij} / ln 2 = RHS_Eq10`. -/
def eq10SBit {K : ℕ} (x y t s : ℝ) (μ : Fin (K + 1) → ℝ) (n : Fin K → ℝ) : ℝ :=
  (∑ k : Fin K, μ k.castSucc * gBit x y t s (n k)) +
    μ (Fin.last K) * gBit x y t s (-(∑ k : Fin K, μ k.castSucc * n k) / μ (Fin.last K))

def eq10HessianRHS {K : ℕ} (x y t s : ℝ) (μ : Fin (K + 1) → ℝ) (n : Fin K → ℝ)
    (i j : Fin K) : ℝ :=
  let nLast := -(∑ k : Fin K, μ k.castSucc * n k) / μ (Fin.last K)
  (if i = j then μ i.castSucc * gNatSecond x y t s (n i) else 0) +
    (μ i.castSucc * μ j.castSucc / μ (Fin.last K)) * gNatSecond x y t s nLast

theorem repair_s001_eq10_hessian {K : ℕ} (x y t s : ℝ) (μ : Fin (K + 1) → ℝ)
    (hμL : 0 < μ (Fin.last K)) (n : Fin K → ℝ) (i j : Fin K)
    (hp : ∀ k : Fin K, 0 < 1 + x * n k)
    (hD : ∀ k : Fin K, 0 < deltaSq y t s (n k))
    (hgm : ∀ k : Fin K, 0 < (1 + x * n k - Real.sqrt (deltaSq y t s (n k))) / 2)
    (hpL : 0 < 1 + x * (-(∑ k : Fin K, μ k.castSucc * n k) / μ (Fin.last K)))
    (hDL : 0 < deltaSq y t s (-(∑ k : Fin K, μ k.castSucc * n k) / μ (Fin.last K)))
    (hgmL : 0 < (1 + x * (-(∑ k : Fin K, μ k.castSucc * n k) / μ (Fin.last K)) -
      Real.sqrt (deltaSq y t s (-(∑ k : Fin K, μ k.castSucc * n k) / μ (Fin.last K)))) / 2) :
    let d_j : (Fin K → ℝ) → ℝ := fun m =>
      (μ j.castSucc * gNatDeriv x y t s (m j) -
        μ j.castSucc * gNatDeriv x y t s
          (-(∑ k : Fin K, μ k.castSucc * m k) / μ (Fin.last K))) / Real.log 2
    let W_ij : ℝ := eq10HessianRHS x y t s μ n i j / Real.log 2
    HasDerivAt (fun z => eq10SBit x y t s μ (Function.update n j z)) (d_j n) (n j) ∧
    HasDerivAt (fun z => d_j (Function.update n i z)) W_ij (n i) ∧
    W_ij * Real.log 2 = eq10HessianRHS x y t s μ n i j := by
  intro d_j W_ij
  have hlog : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
  set nLast := -(∑ k : Fin K, μ k.castSucc * n k) / μ (Fin.last K)
  have hupd_sum : ∀ (r : Fin K) (z : ℝ),
      -(∑ k : Fin K, μ k.castSucc * Function.update n r z k) / μ (Fin.last K) =
        nLast - (μ r.castSucc / μ (Fin.last K)) * (z - n r) := by
    intro r z
    have hsum : ∑ k : Fin K, μ k.castSucc * Function.update n r z k =
        (∑ k : Fin K, μ k.castSucc * n k) + μ r.castSucc * (z - n r) := by
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin K))
        (fun k => μ k.castSucc * Function.update n r z k) (Finset.mem_univ r)
      have h2 := Finset.add_sum_erase (Finset.univ : Finset (Fin K))
        (fun k => μ k.castSucc * n k) (Finset.mem_univ r)
      have heq : ∑ k ∈ Finset.univ.erase r, μ k.castSucc * Function.update n r z k =
          ∑ k ∈ Finset.univ.erase r, μ k.castSucc * n k := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [Function.update_self] at h1
      linarith
    rw [hsum]
    dsimp [nLast]
    field_simp [hμL.ne']
    ring
  have hd_last : ∀ r : Fin K,
      HasDerivAt (fun z => -(∑ k : Fin K, μ k.castSucc * Function.update n r z k) / μ (Fin.last K))
        (-(μ r.castSucc / μ (Fin.last K))) (n r) := by
    intro r
    have hfun : (fun z => -(∑ k : Fin K, μ k.castSucc * Function.update n r z k) / μ (Fin.last K)) =
        fun z => nLast - (μ r.castSucc / μ (Fin.last K)) * (z - n r) := funext (hupd_sum r)
    rw [hfun]
    have h0 : HasDerivAt (fun z : ℝ => z - n r) 1 (n r) := (hasDerivAt_id (n r)).sub_const (n r)
    have h1 : HasDerivAt (fun z : ℝ => (μ r.castSucc / μ (Fin.last K)) * (z - n r))
        (μ r.castSucc / μ (Fin.last K)) (n r) := by
      simpa using h0.const_mul (μ r.castSucc / μ (Fin.last K))
    exact h1.const_sub nLast
  have hfirst_j : HasDerivAt (fun z => eq10SBit x y t s μ (Function.update n j z)) (d_j n) (n j) := by
    have hsplit : (fun z => eq10SBit x y t s μ (Function.update n j z)) =
        fun z => (∑ k ∈ Finset.univ.erase j, μ k.castSucc * gBit x y t s (n k)) +
          μ j.castSucc * gBit x y t s z +
          μ (Fin.last K) * gBit x y t s
            (-(∑ k : Fin K, μ k.castSucc * Function.update n j z k) / μ (Fin.last K)) := by
      ext z
      unfold eq10SBit
      have h1 := Finset.add_sum_erase (Finset.univ : Finset (Fin K))
        (fun k => μ k.castSucc * gBit x y t s (Function.update n j z k)) (Finset.mem_univ j)
      have heq : ∑ k ∈ Finset.univ.erase j, μ k.castSucc * gBit x y t s (Function.update n j z k) =
          ∑ k ∈ Finset.univ.erase j, μ k.castSucc * gBit x y t s (n k) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        rw [Function.update_of_ne (Finset.ne_of_mem_erase hk)]
      rw [Function.update_self, heq] at h1
      linarith
    rw [hsplit]
    have hg_j := (gNat_hasDerivAt_first_and_second (hp j) (hD j) (hgm j)).1
    have hg_L := (gNat_hasDerivAt_first_and_second hpL hDL hgmL).1
    have hgb_j : HasDerivAt (fun z => μ j.castSucc * gBit x y t s z)
        (μ j.castSucc * (gNatDeriv x y t s (n j) / Real.log 2)) (n j) :=
      (hg_j.div_const (Real.log 2)).const_mul (μ j.castSucc)
    have hgb_L : HasDerivAt
        (fun z => μ (Fin.last K) * gBit x y t s
          (-(∑ k : Fin K, μ k.castSucc * Function.update n j z k) / μ (Fin.last K)))
        (μ (Fin.last K) * ((gNatDeriv x y t s nLast / Real.log 2) *
          (-(μ j.castSucc / μ (Fin.last K))))) (n j) := by
      have hev : (-(∑ k : Fin K, μ k.castSucc * Function.update n j (n j) k) / μ (Fin.last K)) = nLast := by
        simp [nLast]
      have hg_L' : HasDerivAt (gBit x y t s) (gNatDeriv x y t s nLast / Real.log 2)
          (-(∑ k : Fin K, μ k.castSucc * Function.update n j (n j) k) / μ (Fin.last K)) := by
        rw [hev]; exact hg_L.div_const (Real.log 2)
      exact (hg_L'.comp (n j) (hd_last j)).const_mul (μ (Fin.last K))
    have hcomb := (hgb_j.const_add (∑ k ∈ Finset.univ.erase j, μ k.castSucc * gBit x y t s (n k))).fun_add hgb_L
    convert hcomb using 1
    dsimp [d_j, nLast]
    field_simp [hμL.ne', hlog]
    ring
  have hsecond_ij : HasDerivAt (fun z => d_j (Function.update n i z)) W_ij (n i) := by
    have hlast_eval : -(∑ k : Fin K, μ k.castSucc * Function.update n i (n i) k) / μ (Fin.last K) = nLast := by
      simp [nLast]
    have hg2_L := (gNat_hasDerivAt_first_and_second hpL hDL hgmL).2
    have hcompL : HasDerivAt
        (fun z => μ j.castSucc * gNatDeriv x y t s
          (-(∑ k : Fin K, μ k.castSucc * Function.update n i z k) / μ (Fin.last K)))
        (μ j.castSucc * (gNatSecond x y t s nLast * (-(μ i.castSucc / μ (Fin.last K))))) (n i) := by
      have hg2_L' : HasDerivAt (gNatDeriv x y t s) (gNatSecond x y t s nLast)
          (-(∑ k : Fin K, μ k.castSucc * Function.update n i (n i) k) / μ (Fin.last K)) := by
        rw [hlast_eval]; exact hg2_L
      exact (hg2_L'.comp (n i) (hd_last i)).const_mul (μ j.castSucc)
    by_cases hij : i = j
    · subst hij
      have hg2_i := (gNat_hasDerivAt_first_and_second (hp i) (hD i) (hgm i)).2
      have hterm1 : HasDerivAt (fun z => μ i.castSucc * gNatDeriv x y t s (Function.update n i z i))
          (μ i.castSucc * gNatSecond x y t s (n i)) (n i) := by
        have hfun : (fun z => μ i.castSucc * gNatDeriv x y t s (Function.update n i z i)) =
            fun z => μ i.castSucc * gNatDeriv x y t s z := by ext z; simp
        rw [hfun]
        exact hg2_i.const_mul (μ i.castSucc)
      have hcomb := (hterm1.fun_sub hcompL).div_const (Real.log 2)
      have hfun_dj : (fun z => d_j (Function.update n i z)) =
          fun z => (μ i.castSucc * gNatDeriv x y t s (Function.update n i z i) -
            μ i.castSucc * gNatDeriv x y t s
              (-(∑ k : Fin K, μ k.castSucc * Function.update n i z k) / μ (Fin.last K))) /
            Real.log 2 := rfl
      rw [hfun_dj]
      convert hcomb using 1
      dsimp [W_ij, eq10HessianRHS, nLast]
      simp only [↓reduceIte]
      field_simp [hμL.ne', hlog]
      ring
    · have hterm1 : HasDerivAt (fun z => μ j.castSucc * gNatDeriv x y t s (Function.update n i z j))
          0 (n i) := by
        have hfun : (fun z => μ j.castSucc * gNatDeriv x y t s (Function.update n i z j)) =
            fun _ => μ j.castSucc * gNatDeriv x y t s (n j) := by
          ext z; rw [Function.update_of_ne (Ne.symm hij)]
        rw [hfun]
        exact hasDerivAt_const (n i) _
      have hcomb := (hterm1.fun_sub hcompL).div_const (Real.log 2)
      have hfun_dj : (fun z => d_j (Function.update n i z)) =
          fun z => (μ j.castSucc * gNatDeriv x y t s (Function.update n i z j) -
            μ j.castSucc * gNatDeriv x y t s
              (-(∑ k : Fin K, μ k.castSucc * Function.update n i z k) / μ (Fin.last K))) /
            Real.log 2 := rfl
      rw [hfun_dj]
      convert hcomb using 1
      dsimp [W_ij, eq10HessianRHS, nLast]
      simp only [hij, ↓reduceIte]
      field_simp [hμL.ne', hlog]
      ring
  refine ⟨hfirst_j, hsecond_ij, ?_⟩
  dsimp [W_ij]
  exact div_mul_cancel₀ _ hlog

/-- **Confirmed Erratum `e001` (Sec. II, Eq. (10), p. 3)**: Eq. (10) prints
`W_{ij} / ln 2 = RHS`, whereas because `S_X` uses base-2 logarithms (`log₂`), the true
Hessian satisfies `W_{ij} * ln 2 = RHS` (differing by `(ln 2)² ≠ 1`). Concrete witness on
a valid real X-state with `K = 2, μ = (1/2, 1/2), n = (0)` where `W_{11} / ln 2 ≠ RHS`. -/
theorem erratum_eq10_ln2_factor :
    let r00 : ℝ := 1 / 2
    let r11 : ℝ := 1 / 8
    let r22 : ℝ := 1 / 8
    let r33 : ℝ := 1 / 4
    let r03 : ℝ := 1 / 8
    let r12 : ℝ := 0
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let μ : Fin 2 → ℝ := fun _ => 1 / 2
    let n : Fin 1 → ℝ := fun _ => 0
    let W_11 : ℝ := eq10HessianRHS x y t s μ n 0 0 / Real.log 2
    (0 ≤ r00 ∧ 0 ≤ r11 ∧ 0 ≤ r22 ∧ 0 ≤ r33 ∧ r00 + r11 + r22 + r33 = 1 ∧
      r03 ^ 2 ≤ r00 * r33 ∧ r12 ^ 2 ≤ r11 * r22 ∧ |uParam r03 r12| ≤ |sParam r03 r12|) ∧
    W_11 * Real.log 2 = eq10HessianRHS x y t s μ n 0 0 ∧
    W_11 / Real.log 2 ≠ eq10HessianRHS x y t s μ n 0 0 := by
  intro r00 r11 r22 r33 r03 r12 x y t s μ n W_11
  have hlog_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hvalid : 0 ≤ r00 ∧ 0 ≤ r11 ∧ 0 ≤ r22 ∧ 0 ≤ r33 ∧ r00 + r11 + r22 + r33 = 1 ∧
      r03 ^ 2 ≤ r00 * r33 ∧ r12 ^ 2 ≤ r11 * r22 ∧ |uParam r03 r12| ≤ |sParam r03 r12| := by
    dsimp [r00, r11, r22, r33, r03, r12, uParam, sParam]
    norm_num
  have hlog_ne1 : Real.log 2 ^ 2 ≠ 1 := by
    have hlt : Real.log 2 < 1 := by
      have := Real.log_two_lt_d9
      linarith
    nlinarith
  have hD0 : deltaSq y t s 0 = 1 / 8 := by
    dsimp [deltaSq, y, t, s, yParam, tParam, sParam, r00, r11, r22, r33, r03, r12]; norm_num
  have hsq_pos : 0 < Real.sqrt (deltaSq y t s 0) := by rw [hD0]; positivity
  have hsq_lt1 : Real.sqrt (deltaSq y t s 0) < 1 := by
    rw [hD0, Real.sqrt_lt' (by norm_num)]; norm_num
  have htys : t ^ 2 - y ^ 2 - s ^ 2 = 1 / 8 := by
    dsimp [y, t, s, yParam, tParam, sParam, r00, r11, r22, r33, r03, r12]; norm_num
  have hs2 : s ^ 2 = 1 / 16 := by
    dsimp [s, sParam, r03, r12]; norm_num
  have hg2_neg : gNatSecond x y t s 0 < 0 := by
    unfold gNatSecond
    dsimp only
    have hp : (1 : ℝ) + x * 0 = 1 := by ring
    rw [hp]
    have hgp : 0 < (1 + Real.sqrt (deltaSq y t s 0)) / 2 := by linarith
    have hgm : 0 < (1 - Real.sqrt (deltaSq y t s 0)) / 2 := by linarith
    have hgt1 : 1 < ((1 + Real.sqrt (deltaSq y t s 0)) / 2) /
        ((1 - Real.sqrt (deltaSq y t s 0)) / 2) := by
      rw [one_lt_div hgm]; linarith
    have hlog_gt : 0 < Real.log (((1 + Real.sqrt (deltaSq y t s 0)) / 2) /
        ((1 - Real.sqrt (deltaSq y t s 0)) / 2)) := Real.log_pos hgt1
    have ht1 : 0 ≤ ((1 - Real.sqrt (deltaSq y t s 0)) / 2 *
        ((x + (-0 * s ^ 2 + t * (y + 0 * t)) / Real.sqrt (deltaSq y t s 0)) / 2) -
        (1 + Real.sqrt (deltaSq y t s 0)) / 2 *
        ((x - (-0 * s ^ 2 + t * (y + 0 * t)) / Real.sqrt (deltaSq y t s 0)) / 2)) ^ 2 /
        (1 * ((1 + Real.sqrt (deltaSq y t s 0)) / 2) *
          ((1 - Real.sqrt (deltaSq y t s 0)) / 2)) := by positivity
    have ht2 : 0 < (s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / (2 * Real.sqrt (deltaSq y t s 0) ^ 3)) *
        Real.log (((1 + Real.sqrt (deltaSq y t s 0)) / 2) /
          ((1 - Real.sqrt (deltaSq y t s 0)) / 2)) := by
      rw [htys, hs2]; positivity
    linarith
  have hrhs_neg : eq10HessianRHS x y t s μ n 0 0 < 0 := by
    unfold eq10HessianRHS
    simp only [↓reduceIte, Fin.sum_univ_one, Fin.isValue, n, μ, mul_zero, neg_zero, zero_div]
    linarith
  refine ⟨hvalid, ?_, ?_⟩
  · dsimp [W_11]; exact div_mul_cancel₀ _ hlog_pos.ne'
  · intro heq
    dsimp [W_11] at heq
    rw [div_div] at heq
    have hmul : eq10HessianRHS x y t s μ n 0 0 =
        eq10HessianRHS x y t s μ n 0 0 * Real.log 2 ^ 2 := by
      have := (div_eq_iff (by positivity : Real.log 2 * Real.log 2 ≠ 0)).mp heq
      nlinarith
    have h1 : eq10HessianRHS x y t s μ n 0 0 * (1 - Real.log 2 ^ 2) = 0 := by linarith
    rcases mul_eq_zero.mp h1 with h0 | h0
    · linarith
    · exact hlog_ne1 (by linarith)

/-- Exact elementary positivity `0 < Φ(u)` for all `u ∈ (0, 1)` (from `2 u < ln((1+u)/(1-u))`). -/
theorem phiFunc_pos {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) : 0 < phiFunc u := by
  have hlog_gt : 2 * u < Real.log ((1 + u) / (1 - u)) := by
    let f : ℝ → ℝ := fun z => Real.log ((1 + z) / (1 - z)) - 2 * z
    have hdiff : ∀ z ∈ Set.Ioo (0 : ℝ) u, HasDerivAt f (2 * z ^ 2 / (1 - z ^ 2)) z := by
      intro z ⟨hz0, hzu⟩
      have h1 : 0 < 1 + z := by linarith
      have h2 : 0 < 1 - z := by linarith
      have hd1 : HasDerivAt (fun w => 1 + w) 1 z := by
        simpa using (hasDerivAt_id z).const_add (1 : ℝ)
      have hd2 : HasDerivAt (fun w => 1 - w) (-1) z := by
        simpa using (hasDerivAt_id z).const_sub (1 : ℝ)
      have hdq : HasDerivAt (fun w => (1 + w) / (1 - w)) (2 / (1 - z) ^ 2) z := by
        convert hd1.fun_div hd2 h2.ne' using 1; field_simp [h2.ne']; ring
      have hdl : HasDerivAt (fun w => Real.log ((1 + w) / (1 - w)))
          ((2 / (1 - z) ^ 2) / ((1 + z) / (1 - z))) z :=
        hdq.log (div_pos h1 h2).ne'
      have hd2z : HasDerivAt (fun w => 2 * w) 2 z := by
        simpa using (hasDerivAt_id z).const_mul (2 : ℝ)
      convert hdl.fun_sub hd2z using 1
      have h1z2 : 1 - z ^ 2 ≠ 0 := by nlinarith
      field_simp [h1.ne', h2.ne', h1z2]
      ring
    have hcont : ContinuousOn f (Set.Icc 0 u) := by
      refine ContinuousOn.sub ?_ (by fun_prop)
      refine ContinuousOn.log ?_ ?_
      · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun z hz => by linarith [hz.2]
      · intro z hz; exact (div_pos (by linarith [hz.1]) (by linarith [hz.2])).ne'
    have hmono : StrictMonoOn f (Set.Icc 0 u) :=
      strictMonoOn_of_deriv_pos (convex_Icc 0 u) hcont (fun z hz => by
        rw [interior_Icc] at hz
        rw [(hdiff z hz).deriv]
        have hz0 : 0 < z := hz.1
        have h1z2 : 0 < 1 - z ^ 2 := by nlinarith [hz.1, hz.2]
        positivity)
    have h0 : f 0 = 0 := by simp [f]
    have hlt := hmono ⟨le_rfl, hu0.le⟩ ⟨hu0.le, le_rfl⟩ hu0
    dsimp only [f] at hlt h0
    linarith
  unfold phiFunc
  have h1u2 : 0 < 1 - u ^ 2 := by nlinarith
  have h1 : 0 < (1 - u ^ 2) / u ^ 2 := by positivity
  have h2 : 0 < Real.log ((1 + u) / (1 - u)) / (2 * u) - 1 := by
    rw [sub_pos, one_lt_div (by linarith)]; exact hlog_gt
  exact mul_pos h1 h2

/-- Universal algebraic factorization (pure `ring` + square roots):
for any real `r00, r11, r22, r33 ≥ 0` summing to `1` and any `s, n`:
1. `y² + s² - t² = (s² - s_-²) + 4 (√(r00 r22) - √(r11 r33))²`;
2. `s² (y² + s² - t²) ((1 + x n)² - Δ(n)) - (linearL x y t s n)² = Δ(n) (s² - s_-²)(s_+² - s²)`. -/
theorem universal_N_factorization (r00 r11 r22 r33 s n : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1) :
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let sm := sMinus r00 r11 r22 r33
    let sp := sPlus r00 r11 r22 r33
    y ^ 2 + s ^ 2 - t ^ 2 =
      (s ^ 2 - sm ^ 2) + 4 * (Real.sqrt (r00 * r22) - Real.sqrt (r11 * r33)) ^ 2 ∧
    s ^ 2 * (y ^ 2 + s ^ 2 - t ^ 2) * ((1 + x * n) ^ 2 - deltaSq y t s n) -
      (linearL x y t s n) ^ 2 =
      deltaSq y t s n * (s ^ 2 - sm ^ 2) * (sp ^ 2 - s ^ 2) := by
  intro x y t sm sp
  have hsq03 : Real.sqrt (r00 * r33) ^ 2 = r00 * r33 := Real.sq_sqrt (mul_nonneg h00 h33)
  have hsq12 : Real.sqrt (r11 * r22) ^ 2 = r11 * r22 := Real.sq_sqrt (mul_nonneg h11 h22)
  have hsq02 : Real.sqrt (r00 * r22) ^ 2 = r00 * r22 := Real.sq_sqrt (mul_nonneg h00 h22)
  have hsq13 : Real.sqrt (r11 * r33) ^ 2 = r11 * r33 := Real.sq_sqrt (mul_nonneg h11 h33)
  have hcross : Real.sqrt (r00 * r33) * Real.sqrt (r11 * r22) =
      Real.sqrt (r00 * r22) * Real.sqrt (r11 * r33) := by
    rw [← Real.sqrt_mul (mul_nonneg h00 h33), ← Real.sqrt_mul (mul_nonneg h00 h22)]
    congr 1; ring
  have hsm2 : sm ^ 2 = 4 * (r00 * r33 + r11 * r22 - 2 * Real.sqrt (r00 * r33) * Real.sqrt (r11 * r22)) := by
    dsimp [sm, sMinus]
    rw [mul_pow, sq_abs]
    nlinarith [hsq03, hsq12]
  have hsp2 : sp ^ 2 = 4 * (r00 * r33 + r11 * r22 + 2 * Real.sqrt (r00 * r33) * Real.sqrt (r11 * r22)) := by
    dsimp [sp, sPlus]
    nlinarith [hsq03, hsq12]
  have hprod_s : (s ^ 2 - sm ^ 2) * (sp ^ 2 - s ^ 2) =
      8 * s ^ 2 * (r00 * r33 + r11 * r22) - s ^ 4 - 16 * (r00 * r33 - r11 * r22) ^ 2 := by
    have h4 : (Real.sqrt (r00 * r33) * Real.sqrt (r11 * r22)) ^ 2 = r00 * r33 * (r11 * r22) := by
      rw [mul_pow, hsq03, hsq12]
    nlinarith [hsm2, hsp2, h4]
  constructor
  · dsimp [y, t, yParam, tParam]
    nlinarith [hsm2, hsq02, hsq13, hcross]
  · rw [show deltaSq y t s n * (s ^ 2 - sm ^ 2) * (sp ^ 2 - s ^ 2) =
        deltaSq y t s n * ((s ^ 2 - sm ^ 2) * (sp ^ 2 - s ^ 2)) by ring, hprod_s]
    have hr33 : r33 = 1 - r00 - r11 - r22 := by linarith
    dsimp only [x, y, t, xParam, yParam, tParam]
    unfold deltaSq linearL
    rw [hr33]
    ring

/-- Universal exact `Φ(u) - K₀` formula for `gNatSecond`:
when `p > 0`, `Δ > 0`, `p² > Δ`, `s ≠ 0`, and `y² + s² - t² > 0`,
`gNatSecond x y t s n = (s² (y² + s² - t²) / (p (p² - Δ))) (Φ(√Δ / p) - K₀)`. -/
theorem gNat_second_eq_phi_sub_K0 (r00 r11 r22 r33 r03 r12 n : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (hp : 0 < 1 + xParam r00 r11 r22 r33 * n)
    (hD : 0 < deltaSq (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33) (sParam r03 r12) n)
    (hgm : 0 < (1 + xParam r00 r11 r22 r33 * n -
      Real.sqrt (deltaSq (yParam r00 r11 r22 r33) (tParam r00 r11 r22 r33) (sParam r03 r12) n)) / 2)
    (hs : sParam r03 r12 ≠ 0)
    (hyt : 0 < (yParam r00 r11 r22 r33) ^ 2 + (sParam r03 r12) ^ 2 -
      (tParam r00 r11 r22 r33) ^ 2) :
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let p := 1 + x * n
    let D := deltaSq y t s n
    gNatSecond x y t s n =
      (s ^ 2 * (y ^ 2 + s ^ 2 - t ^ 2) / (p * (p ^ 2 - D))) *
        (phiFunc (Real.sqrt D / p) - k0Const r00 r11 r22 r33 r03 r12) := by
  intro x y t s p D
  set sq := Real.sqrt D
  have hsq_pos : 0 < sq := Real.sqrt_pos.mpr hD
  have hsq2 : sq ^ 2 = D := Real.sq_sqrt hD.le
  have hgp_pos : 0 < (p + sq) / 2 := by linarith
  have hp2D_pos : 0 < p ^ 2 - D := by
    have : p ^ 2 - D = 4 * ((p + sq) / 2) * ((p - sq) / 2) := by nlinarith [hsq2]
    nlinarith [mul_pos hgp_pos hgm]
  have hfac := (universal_N_factorization r00 r11 r22 r33 s n h00 h11 h22 h33 htr).2
  have hp_ne : p ≠ 0 := hp.ne'
  have hD_ne : D ≠ 0 := hD.ne'
  have hsq_ne : sq ≠ 0 := hsq_pos.ne'
  have hp2D_ne : p ^ 2 - D ≠ 0 := hp2D_pos.ne'
  have hlog_eq : Real.log ((1 + sq / p) / (1 - sq / p)) = Real.log (((p + sq) / 2) / ((p - sq) / 2)) := by
    congr 1
    rw [show 1 + sq / p = (p + sq) / p by rw [add_div, div_self hp_ne],
        show 1 - sq / p = (p - sq) / p by rw [sub_div, div_self hp_ne],
        div_div_div_cancel_right₀ hp_ne,
        div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  set lam := ((p - sq) / 2) * ((x + (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) -
    ((p + sq) / 2) * ((x - (-n * s ^ 2 + t * (y + n * t)) / sq) / 2)
  have hL_eq : 2 * sq * lam = linearL x y t s n := by
    dsimp only [lam, p]
    have hsq2' : sq ^ 2 = (1 - n ^ 2) * s ^ 2 + (y + n * t) ^ 2 := hsq2
    unfold linearL
    calc 2 * sq * (((1 + x * n - sq) / 2) * ((x + (-n * s ^ 2 + t * (y + n * t)) / sq) / 2) -
            ((1 + x * n + sq) / 2) * ((x - (-n * s ^ 2 + t * (y + n * t)) / sq) / 2))
        = (1 + x * n) * (sq * ((-n * s ^ 2 + t * (y + n * t)) / sq)) - x * sq ^ 2 := by ring
      _ = (1 + x * n) * (-n * s ^ 2 + t * (y + n * t)) - x * sq ^ 2 := by
            rw [mul_div_cancel₀ _ hsq_ne]
      _ = (t * y - x * (s ^ 2 + y ^ 2)) + n * (t ^ 2 - s ^ 2 - x * y * t) := by
            rw [hsq2']; ring
  have h4DLam : 4 * D * lam ^ 2 = (linearL x y t s n) ^ 2 := by
    calc 4 * D * lam ^ 2 = 4 * sq ^ 2 * lam ^ 2 := by rw [← hsq2]
      _ = (2 * sq * lam) ^ 2 := by ring
      _ = (linearL x y t s n) ^ 2 := by rw [hL_eq]
  have hs2ne : s ^ 2 ≠ 0 := pow_ne_zero 2 hs
  have h4gg : p * ((p + sq) / 2) * ((p - sq) / 2) = p * (p ^ 2 - D) / 4 := by
    nlinarith [hsq2]
  have hN_eq : s ^ 2 * (y ^ 2 + s ^ 2 - t ^ 2) * (p ^ 2 - D) - 4 * D * lam ^ 2 =
      D * (s ^ 2 - sMinus r00 r11 r22 r33 ^ 2) * (sPlus r00 r11 r22 r33 ^ 2 - s ^ 2) := by
    rw [h4DLam]; exact hfac
  set K := s ^ 2 * (y ^ 2 + s ^ 2 - t ^ 2)
  have hKne : K ≠ 0 := mul_ne_zero hs2ne hyt.ne'
  have hlhs : gNatSecond x y t s n =
      -(lam ^ 2 / (p * (p ^ 2 - D) / 4)) +
        (K / (2 * sq ^ 3)) * Real.log ((1 + sq / p) / (1 - sq / p)) := by
    unfold gNatSecond
    change -(lam ^ 2 / (p * ((p + sq) / 2) * ((p - sq) / 2))) -
        (s ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) / (2 * sq ^ 3)) * Real.log (((p + sq) / 2) / ((p - sq) / 2)) = _
    rw [h4gg, ← hlog_eq]
    dsimp only [K]
    ring
  rw [hlhs]
  set L := Real.log ((1 + sq / p) / (1 - sq / p))
  have hsq3 : sq ^ 3 = D * sq := by rw [← hsq2]; ring
  have hsplit : -(lam ^ 2 / (p * (p ^ 2 - D) / 4)) + (K / (2 * sq ^ 3)) * L =
      (K / (p * (p ^ 2 - D))) * (((p ^ 2 - D) / D) * (L / (2 * (sq / p)) - 1)) +
      (K * (p ^ 2 - D) - 4 * D * lam ^ 2) / (p * D * (p ^ 2 - D)) := by
    rw [hsq3]
    field_simp [hp_ne, hD_ne, hsq_ne, hp2D_ne]
    ring
  rw [hsplit, hN_eq]
  have hphi_eq : phiFunc (sq / p) = ((p ^ 2 - D) / D) * (L / (2 * (sq / p)) - 1) := by
    unfold phiFunc
    have h1u : (1 - (sq / p) ^ 2) / (sq / p) ^ 2 = (p ^ 2 - D) / D := by
      have hp2ne : p ^ 2 ≠ 0 := pow_ne_zero 2 hp_ne
      rw [div_pow, hsq2, show 1 - D / p ^ 2 = (p ^ 2 - D) / p ^ 2 by rw [sub_div, div_self hp2ne],
        div_div_div_cancel_right₀ hp2ne]
    rw [h1u]
  change (K / (p * (p ^ 2 - D))) * (((p ^ 2 - D) / D) * (L / (2 * (sq / p)) - 1)) +
      (D * (s ^ 2 - sMinus r00 r11 r22 r33 ^ 2) * (sPlus r00 r11 r22 r33 ^ 2 - s ^ 2)) /
        (p * D * (p ^ 2 - D)) =
    (K / (p * (p ^ 2 - D))) *
      (phiFunc (sq / p) -
        ((sMinus r00 r11 r22 r33 ^ 2 - s ^ 2) * (sPlus r00 r11 r22 r33 ^ 2 - s ^ 2)) / K)
  rw [hphi_eq, mul_sub]
  have htail :
      (D * (s ^ 2 - sMinus r00 r11 r22 r33 ^ 2) * (sPlus r00 r11 r22 r33 ^ 2 - s ^ 2)) /
        (p * D * (p ^ 2 - D)) =
      -(K / (p * (p ^ 2 - D)) *
        (((sMinus r00 r11 r22 r33 ^ 2 - s ^ 2) * (sPlus r00 r11 r22 r33 ^ 2 - s ^ 2)) / K)) := by
    field_simp [hp_ne, hD_ne, hp2D_ne, hKne]
    ring
  rw [htail]
  ring

/-! ## Section 4: Main Theorem parts (i) and (ii) for all finite-outcome POVMs & Bell-diagonal recovery -/

/-- Pointwise limit preserves `ConcaveOn ℝ S`. -/
private lemma concaveOn_of_tendsto {S : Set ℝ} (hS : Convex ℝ S) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ k : ℕ, ConcaveOn ℝ S (f k))
    (hlim : ∀ z ∈ S, Filter.Tendsto (fun k => f k z) Filter.atTop (nhds (g z))) :
    ConcaveOn ℝ S g := by
  refine ⟨hS, fun a ha b hb α β hα hβ hαβ => ?_⟩
  have h1 : Filter.Tendsto (fun k => α * f k a + β * f k b) Filter.atTop
      (nhds (α * g a + β * g b)) :=
    ((hlim a ha).const_mul α).add ((hlim b hb).const_mul β)
  have h2 : Filter.Tendsto (fun k => f k (α * a + β * b)) Filter.atTop
      (nhds (g (α * a + β * b))) :=
    hlim _ (hS ha hb hα hβ hαβ)
  have hle : ∀ k : ℕ, α * f k a + β * f k b ≤ f k (α * a + β * b) := fun k => by
    simpa [smul_eq_mul] using (hf k).2 ha hb hα hβ hαβ
  simpa [smul_eq_mul] using le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall hle)

/-- Pointwise limit preserves `ConvexOn ℝ S`. -/
private lemma convexOn_of_tendsto {S : Set ℝ} (hS : Convex ℝ S) {f : ℕ → ℝ → ℝ} {g : ℝ → ℝ}
    (hf : ∀ k : ℕ, ConvexOn ℝ S (f k))
    (hlim : ∀ z ∈ S, Filter.Tendsto (fun k => f k z) Filter.atTop (nhds (g z))) :
    ConvexOn ℝ S g := by
  refine ⟨hS, fun a ha b hb α β hα hβ hαβ => ?_⟩
  have h1 : Filter.Tendsto (fun k => α * f k a + β * f k b) Filter.atTop
      (nhds (α * g a + β * g b)) :=
    ((hlim a ha).const_mul α).add ((hlim b hb).const_mul β)
  have h2 : Filter.Tendsto (fun k => f k (α * a + β * b)) Filter.atTop
      (nhds (g (α * a + β * b))) :=
    hlim _ (hS ha hb hα hβ hαβ)
  have hle : ∀ k : ℕ, f k (α * a + β * b) ≤ α * f k a + β * f k b := fun k => by
    simpa [smul_eq_mul] using (hf k).2 ha hb hα hβ hαβ
  simpa [smul_eq_mul] using le_of_tendsto_of_tendsto h2 h1 (Filter.Eventually.of_forall hle)

/-- Continuity of `gNat x y t s` in `n` on all of `ℝ`. -/
lemma continuous_gNat (x y t s : ℝ) : Continuous (gNat x y t s) := by
  unfold gNat deltaSq
  have h1 : Continuous (fun n : ℝ => 1 + x * n) := by fun_prop
  have h2 : Continuous (fun n : ℝ => Real.sqrt ((1 - n ^ 2) * s ^ 2 + (y + n * t) ^ 2)) := by
    fun_prop
  have h3 : Continuous (fun n : ℝ => Real.negMulLog ((1 + x * n +
      Real.sqrt ((1 - n ^ 2) * s ^ 2 + (y + n * t) ^ 2)) / 2)) :=
    Real.continuous_negMulLog.comp ((h1.add h2).div_const 2)
  have h4 : Continuous (fun n : ℝ => Real.negMulLog ((1 + x * n -
      Real.sqrt ((1 - n ^ 2) * s ^ 2 + (y + n * t) ^ 2)) / 2)) :=
    Real.continuous_negMulLog.comp ((h1.sub h2).div_const 2)
  have h5 : Continuous (fun n : ℝ => Real.negMulLog (1 + x * n)) :=
    Real.continuous_negMulLog.comp h1
  exact (h3.add h4).sub h5

/-- Pointwise convergence of `gNat (x_k) (y_k) (t_k) (s_k) n` as `(x_k, y_k, t_k, s_k) → (x, y, t, s)`. -/
private lemma tendsto_gNat_params {xk yk tk sk : ℕ → ℝ} {x y t s : ℝ} (n : ℝ)
    (hx : Filter.Tendsto xk Filter.atTop (nhds x))
    (hy : Filter.Tendsto yk Filter.atTop (nhds y))
    (ht : Filter.Tendsto tk Filter.atTop (nhds t))
    (hs : Filter.Tendsto sk Filter.atTop (nhds s)) :
    Filter.Tendsto (fun k => gNat (xk k) (yk k) (tk k) (sk k) n) Filter.atTop
      (nhds (gNat x y t s n)) := by
  unfold gNat deltaSq
  have hp : Filter.Tendsto (fun k => 1 + xk k * n) Filter.atTop (nhds (1 + x * n)) :=
    tendsto_const_nhds.add (hx.mul_const n)
  have hD : Filter.Tendsto (fun k => (1 - n ^ 2) * sk k ^ 2 + (yk k + n * tk k) ^ 2)
      Filter.atTop (nhds ((1 - n ^ 2) * s ^ 2 + (y + n * t) ^ 2)) :=
    (tendsto_const_nhds.mul (hs.pow 2)).add ((hy.add (tendsto_const_nhds.mul ht)).pow 2)
  have hsq : Filter.Tendsto (fun k => Real.sqrt ((1 - n ^ 2) * sk k ^ 2 + (yk k + n * tk k) ^ 2))
      Filter.atTop (nhds (Real.sqrt ((1 - n ^ 2) * s ^ 2 + (y + n * t) ^ 2))) :=
    (Real.continuous_sqrt.tendsto _).comp hD
  have hgp := (Real.continuous_negMulLog.tendsto _).comp ((hp.add hsq).div_const 2)
  have hgm := (Real.continuous_negMulLog.tendsto _).comp ((hp.sub hsq).div_const 2)
  have hp' := (Real.continuous_negMulLog.tendsto _).comp hp
  exact (hgp.add hgm).sub hp'

/-- Concavity of `gNat x y t s` on `[-1, 1]` under Main Theorem part (i) (`t² ≥ y² + s²`). -/
theorem realXState_gNat_concave_of_cond1 (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (hcond1 : yParam r00 r11 r22 r33 ^ 2 + sParam r03 r12 ^ 2 ≤ tParam r00 r11 r22 r33 ^ 2) :
    ConcaveOn ℝ (Set.Icc (-1) 1)
      (gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33)
        (tParam r00 r11 r22 r33) (sParam r03 r12)) := by
  set x := xParam r00 r11 r22 r33
  set y := yParam r00 r11 r22 r33
  set t := tParam r00 r11 r22 r33
  set s := sParam r03 r12
  let rseq : ℕ → ℝ := fun k => 1 - 1 / ((k : ℝ) + 2)
  have hr_lim : Filter.Tendsto rseq Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun k : ℕ => 1 / ((k : ℝ) + 2)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop
        (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
    simpa [rseq] using tendsto_const_nhds.sub h0
  have hr_bounds : ∀ k : ℕ, 0 < rseq k ∧ rseq k < 1 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    have h1 : 1 / ((k : ℝ) + 2) < 1 := (div_lt_one hk).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])
    have h2 : 0 < 1 / ((k : ℝ) + 2) := by positivity
    exact ⟨by dsimp [rseq]; linarith, by dsimp [rseq]; linarith⟩
  refine concaveOn_of_tendsto (convex_Icc (-1) 1) (f := fun k =>
      gNat (rseq k * x) (rseq k * y) (rseq k * t) (rseq k * s)) ?_ ?_
  · intro k
    obtain ⟨hr0, hr1⟩ := hr_bounds k
    set r := rseq k
    by_cases hs0 : s = 0
    · -- Affine binary entropy case s = 0: gNat (r*x) (r*y) (r*t) 0 n = negMulLog a1(n) + negMulLog a2(n) - negMulLog (a1(n) + a2(n))
      rw [hs0, mul_zero]
      let a1 : ℝ → ℝ := fun n => (1 + r * y + r * (x + t) * n) / 2
      let a2 : ℝ → ℝ := fun n => (1 - r * y + r * (x - t) * n) / 2
      have hg_eq : gNat (r * x) (r * y) (r * t) 0 =
          fun n => Real.negMulLog (a1 n) + Real.negMulLog (a2 n) - Real.negMulLog (a1 n + a2 n) := by
        ext n
        unfold gNat deltaSq
        simp only [zero_pow (by norm_num : 2 ≠ 0), mul_zero, zero_add, Real.sqrt_sq_eq_abs]
        have hsum : a1 n + a2 n = 1 + r * x * n := by dsimp [a1, a2]; ring
        rw [hsum]
        rcases le_total 0 (r * y + n * (r * t)) with hpos | hneg
        · rw [abs_of_nonneg hpos]
          have h1 : (1 + r * x * n + (r * y + n * (r * t))) / 2 = a1 n := by dsimp [a1]; ring
          have h2 : (1 + r * x * n - (r * y + n * (r * t))) / 2 = a2 n := by dsimp [a2]; ring
          rw [h1, h2]
        · rw [abs_of_nonpos hneg]
          have h1 : (1 + r * x * n + -(r * y + n * (r * t))) / 2 = a2 n := by dsimp [a2]; ring
          have h2 : (1 + r * x * n - -(r * y + n * (r * t))) / 2 = a1 n := by dsimp [a1]; ring
          rw [h1, h2, add_comm (Real.negMulLog (a2 n))]
      have ha12_pos : ∀ n ∈ Set.Icc (-1 : ℝ) 1, 0 < a1 n ∧ 0 < a2 n := by
        intro n ⟨hn1, hn2⟩
        have h1 : 0 ≤ 1 + y + (x + t) * n := by
          have : 1 + y + (x + t) * n = 2 * ((1 + n) * r00 + (1 - n) * r22) := by
            dsimp [x, y, t, xParam, yParam, tParam]; nlinarith [htr]
          rw [this]; nlinarith
        have h2 : 0 ≤ 1 - y + (x - t) * n := by
          have : 1 - y + (x - t) * n = 2 * ((1 + n) * r11 + (1 - n) * r33) := by
            dsimp [x, y, t, xParam, yParam, tParam]; nlinarith [htr]
          rw [this]; nlinarith
        dsimp [a1, a2]
        constructor <;> nlinarith
      rw [hg_eq]
      have hcont : ContinuousOn (fun n => Real.negMulLog (a1 n) + Real.negMulLog (a2 n) -
          Real.negMulLog (a1 n + a2 n)) (Set.Icc (-1) 1) := by
        have hc1 : Continuous a1 := by unfold a1; fun_prop
        have hc2 : Continuous a2 := by unfold a2; fun_prop
        exact (((Real.continuous_negMulLog.comp hc1).add
          (Real.continuous_negMulLog.comp hc2)).sub
          (Real.continuous_negMulLog.comp (hc1.add hc2))).continuousOn
      let f' : ℝ → ℝ := fun n =>
        -(r * (x + t) / 2) * Real.log (a1 n) - (r * (x - t) / 2) * Real.log (a2 n) +
          (r * x) * Real.log (a1 n + a2 n)
      have hd1 : ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
          HasDerivAt (fun z => Real.negMulLog (a1 z) + Real.negMulLog (a2 z) -
            Real.negMulLog (a1 z + a2 z)) (f' n) n := by
        intro n hn
        obtain ⟨ha1, ha2⟩ := ha12_pos n ⟨hn.1.le, hn.2.le⟩
        have hda1 : HasDerivAt a1 (r * (x + t) / 2) n := by
          unfold a1
          simpa using (((hasDerivAt_id n).const_mul (r * (x + t))).const_add (1 + r * y)).div_const 2
        have hda2 : HasDerivAt a2 (r * (x - t) / 2) n := by
          unfold a2
          simpa using (((hasDerivAt_id n).const_mul (r * (x - t))).const_add (1 - r * y)).div_const 2
        have hda12 : HasDerivAt (fun z => a1 z + a2 z) (r * x) n := by
          convert hda1.fun_add hda2 using 1; ring
        have h1 := (Real.hasDerivAt_negMulLog ha1.ne').comp n hda1
        have h2 := (Real.hasDerivAt_negMulLog ha2.ne').comp n hda2
        have h3 := (Real.hasDerivAt_negMulLog (add_pos ha1 ha2).ne').comp n hda12
        change HasDerivAt (fun z => (Real.negMulLog ∘ a1) z + (Real.negMulLog ∘ a2) z -
          (Real.negMulLog ∘ fun w => a1 w + a2 w) z) (f' n) n
        convert (h1.fun_add h2).fun_sub h3 using 1
        dsimp [f']; ring
      have hd2 : ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
          HasDerivAt f' (-(((a2 n * (r * (x + t) / 2) - a1 n * (r * (x - t) / 2)) ^ 2) /
            ((a1 n + a2 n) * a1 n * a2 n))) n := by
        intro n hn
        obtain ⟨ha1, ha2⟩ := ha12_pos n ⟨hn.1.le, hn.2.le⟩
        have hda1 : HasDerivAt a1 (r * (x + t) / 2) n := by
          unfold a1
          simpa using (((hasDerivAt_id n).const_mul (r * (x + t))).const_add (1 + r * y)).div_const 2
        have hda2 : HasDerivAt a2 (r * (x - t) / 2) n := by
          unfold a2
          simpa using (((hasDerivAt_id n).const_mul (r * (x - t))).const_add (1 - r * y)).div_const 2
        have hda12 : HasDerivAt (fun z => a1 z + a2 z) (r * x) n := by
          convert hda1.fun_add hda2 using 1; ring
        have hl1 := (hda1.log ha1.ne').const_mul (-(r * (x + t) / 2))
        have hl2 := (hda2.log ha2.ne').const_mul (r * (x - t) / 2)
        have hl3 := (hda12.log (add_pos ha1 ha2).ne').const_mul (r * x)
        have hcomb := (hl1.fun_sub hl2).fun_add hl3
        convert hcomb using 1
        have hsum_ne : a1 n + a2 n ≠ 0 := (add_pos ha1 ha2).ne'
        field_simp [hsum_ne, ha1.ne', ha2.ne']
        ring
      refine concaveOn_of_deriv2_nonpos (convex_Icc (-1) 1) hcont ?_ ?_ ?_
      · intro n hn; rw [interior_Icc] at hn
        exact (hd1 n hn).differentiableAt.differentiableWithinAt
      · intro n hn; rw [interior_Icc] at hn
        have heq : deriv (fun z => Real.negMulLog (a1 z) + Real.negMulLog (a2 z) -
            Real.negMulLog (a1 z + a2 z)) =ᶠ[nhds n] f' := by
          filter_upwards [IsOpen.mem_nhds isOpen_Ioo hn] with q hq
          exact (hd1 q hq).deriv
        exact (heq.hasDerivAt_iff.mpr (hd2 n hn)).differentiableAt.differentiableWithinAt
      · intro n hn; rw [interior_Icc] at hn
        obtain ⟨ha1, ha2⟩ := ha12_pos n ⟨hn.1.le, hn.2.le⟩
        have heq : deriv (fun z => Real.negMulLog (a1 z) + Real.negMulLog (a2 z) -
            Real.negMulLog (a1 z + a2 z)) =ᶠ[nhds n] f' := by
          filter_upwards [IsOpen.mem_nhds isOpen_Ioo hn] with q hq
          exact (hd1 q hq).deriv
        change deriv (deriv _) n ≤ 0
        rw [heq.deriv_eq, (hd2 n hn).deriv]
        have hnn : 0 ≤ (a2 n * (r * (x + t) / 2) - a1 n * (r * (x - t) / 2)) ^ 2 /
            ((a1 n + a2 n) * a1 n * a2 n) := by positivity
        linarith
    · -- Smooth interior case s ≠ 0: scaled parameters (r*x, r*y, r*t, r*s) satisfy p_r > 0, Δ_r > 0, g_- > 0, gNatSecond ≤ 0!
      have hdom : ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
          0 < 1 + (r * x) * n ∧ 0 < deltaSq (r * y) (r * t) (r * s) n ∧
          0 < (1 + (r * x) * n - Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2 := by
        intro n ⟨hn1, hn2⟩
        obtain ⟨hp0, hD0, hDle⟩ := realXState_p_and_delta_bounds r00 r11 r22 r33 r03 r12
          h00 h11 h22 h33 htr h03 h12 hn1.le hn2.le
        have hDr : deltaSq (r * y) (r * t) (r * s) n = r ^ 2 * deltaSq y t s n := by
          unfold deltaSq; ring
        have hD_pos : 0 < deltaSq y t s n := by
          unfold deltaSq
          have h1 : 0 < (1 - n ^ 2) * s ^ 2 := mul_pos (by nlinarith) (pow_pos (abs_pos.mpr hs0) 2 |> fun h => by rwa [sq_abs] at h)
          linarith [sq_nonneg (y + n * t)]
        have hDr_pos : 0 < deltaSq (r * y) (r * t) (r * s) n := by rw [hDr]; positivity
        have hsq_r : Real.sqrt (deltaSq (r * y) (r * t) (r * s) n) =
            r * Real.sqrt (deltaSq y t s n) := by
          rw [hDr, Real.sqrt_mul (sq_nonneg r), Real.sqrt_sq hr0.le]
        have hsq_le : Real.sqrt (deltaSq y t s n) ≤ 1 + x * n := by
          rw [← Real.sqrt_sq hp0]; exact Real.sqrt_le_sqrt hDle
        have hpr : 0 < 1 + (r * x) * n := by nlinarith
        have hgm_r : 0 < (1 + (r * x) * n - Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2 := by
          rw [hsq_r]; nlinarith
        exact ⟨hpr, hDr_pos, hgm_r⟩
      refine concaveOn_of_deriv2_nonpos (convex_Icc (-1) 1) (continuous_gNat _ _ _ _).continuousOn ?_ ?_ ?_
      · intro n hn; rw [interior_Icc] at hn
        obtain ⟨hp, hD, hgm⟩ := hdom n hn
        exact (gNat_hasDerivAt_first_and_second hp hD hgm).1.differentiableAt.differentiableWithinAt
      · intro n hn; rw [interior_Icc] at hn
        obtain ⟨hp, hD, hgm⟩ := hdom n hn
        have heq : deriv (gNat (r * x) (r * y) (r * t) (r * s)) =ᶠ[nhds n]
            gNatDeriv (r * x) (r * y) (r * t) (r * s) := by
          filter_upwards [IsOpen.mem_nhds isOpen_Ioo hn] with q hq
          obtain ⟨hpq, hDq, hgmq⟩ := hdom q hq
          exact (gNat_hasDerivAt_first_and_second hpq hDq hgmq).1.deriv
        exact (heq.hasDerivAt_iff.mpr (gNat_hasDerivAt_first_and_second hp hD hgm).2).differentiableAt.differentiableWithinAt
      · intro n hn; rw [interior_Icc] at hn
        obtain ⟨hp, hD, hgm⟩ := hdom n hn
        have heq : deriv (gNat (r * x) (r * y) (r * t) (r * s)) =ᶠ[nhds n]
            gNatDeriv (r * x) (r * y) (r * t) (r * s) := by
          filter_upwards [IsOpen.mem_nhds isOpen_Ioo hn] with q hq
          obtain ⟨hpq, hDq, hgmq⟩ := hdom q hq
          exact (gNat_hasDerivAt_first_and_second hpq hDq hgmq).1.deriv
        change deriv (deriv _) n ≤ 0
        rw [heq.deriv_eq, (gNat_hasDerivAt_first_and_second hp hD hgm).2.deriv]
        unfold gNatSecond
        dsimp only
        have hsq_pos : 0 < Real.sqrt (deltaSq (r * y) (r * t) (r * s) n) := Real.sqrt_pos.mpr hD
        have hgp_pos : 0 < (1 + r * x * n + Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2 := by
          linarith
        have hlog_nn : 0 ≤ Real.log (((1 + r * x * n + Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2) /
            ((1 + r * x * n - Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2)) :=
          Real.log_nonneg ((one_le_div hgm).mpr (by linarith))
        have htys_nn : 0 ≤ (r * t) ^ 2 - (r * y) ^ 2 - (r * s) ^ 2 := by
          rw [show (r * t) ^ 2 - (r * y) ^ 2 - (r * s) ^ 2 = r ^ 2 * (t ^ 2 - y ^ 2 - s ^ 2) by ring]
          exact mul_nonneg (sq_nonneg r) (by linarith [hcond1])
        have ht1 : 0 ≤ ((1 + r * x * n - Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2 *
            ((r * x + (-n * (r * s) ^ 2 + r * t * (r * y + n * (r * t))) /
              Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2) -
            (1 + r * x * n + Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2 *
            ((r * x - (-n * (r * s) ^ 2 + r * t * (r * y + n * (r * t))) /
              Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2)) ^ 2 /
            ((1 + r * x * n) * ((1 + r * x * n + Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2) *
              ((1 + r * x * n - Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2)) := by
          positivity
        have ht2 : 0 ≤ ((r * s) ^ 2 * ((r * t) ^ 2 - (r * y) ^ 2 - (r * s) ^ 2) /
            (2 * Real.sqrt (deltaSq (r * y) (r * t) (r * s) n) ^ 3)) *
            Real.log (((1 + r * x * n + Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2) /
              ((1 + r * x * n - Real.sqrt (deltaSq (r * y) (r * t) (r * s) n)) / 2)) := by
          positivity
        linarith
  · intro n _
    exact tendsto_gNat_params n
      (by simpa using hr_lim.mul_const x)
      (by simpa using hr_lim.mul_const y)
      (by simpa using hr_lim.mul_const t)
      (by simpa using hr_lim.mul_const s)

/-- Convexity of `gNat x y t s` on `[-1, 1]` under Main Theorem part (ii):
`|√(ρ₀₀ ρ₃₃) - √(ρ₁₁ ρ₂₂)| ≤ |ρ₁₂| + |ρ₀₃|` (with `|u| ≤ |s|`), proved directly via our
universal `Φ(u) - K₀` factorization and singularity-free perturbation `(r_i(δ), s(δ))`. -/
theorem realXState_gNat_convex_of_cond2 (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (hsu : |uParam r03 r12| ≤ |sParam r03 r12|)
    (hcond2 : |Real.sqrt (r00 * r33) - Real.sqrt (r11 * r22)| ≤ |r12| + |r03|) :
    ConvexOn ℝ (Set.Icc (-1) 1)
      (gNat (xParam r00 r11 r22 r33) (yParam r00 r11 r22 r33)
        (tParam r00 r11 r22 r33) (sParam r03 r12)) := by
  set x := xParam r00 r11 r22 r33
  set y := yParam r00 r11 r22 r33
  set t := tParam r00 r11 r22 r33
  set s := sParam r03 r12
  have hs_abs_eq : gNat x y t s = gNat x y t |s| := by
    ext n; exact (gNat_abs_s x y t s n).symm
  rw [hs_abs_eq]
  have hprod : 0 ≤ r03 * r12 := (realXState_cond1_iff r00 r11 r22 r33 r03 r12).1.mp hsu
  have hs_abs_val : |s| = 2 * (|r12| + |r03|) := by
    have habs : |r12 + r03| = |r12| + |r03| := by
      have hsq : |r12 + r03| ^ 2 = (|r12| + |r03|) ^ 2 := by
        rw [sq_abs]
        have hmul : |r12| * |r03| = r12 * r03 := by
          rw [← abs_mul, abs_of_nonneg (by linarith)]
        nlinarith [sq_abs r12, sq_abs r03, hmul]
      nlinarith [abs_nonneg (r12 + r03), abs_nonneg r12, abs_nonneg r03, hsq]
    dsimp [s, sParam]
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), habs]
  have hsm_le : sMinus r00 r11 r22 r33 ≤ |s| := by
    rw [hs_abs_val]; unfold sMinus; linarith [hcond2]
  have hs_le_sp : |s| ≤ sPlus r00 r11 r22 r33 := by
    have ha : |r03| ≤ Real.sqrt (r00 * r33) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h03
    have hb : |r12| ≤ Real.sqrt (r11 * r22) := by
      rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt h12
    rw [hs_abs_val]; unfold sPlus; linarith
  -- Singularity-free perturbation sequence δ_k = 1 / (k + 2)
  let δseq : ℕ → ℝ := fun k => 1 / ((k : ℝ) + 2)
  let r00k : ℕ → ℝ := fun k => (r00 + δseq k) / (1 + 4 * δseq k)
  let r11k : ℕ → ℝ := fun k => (r11 + δseq k) / (1 + 4 * δseq k)
  let r22k : ℕ → ℝ := fun k => (r22 + δseq k) / (1 + 4 * δseq k)
  let r33k : ℕ → ℝ := fun k => (r33 + δseq k) / (1 + 4 * δseq k)
  let ak : ℕ → ℝ := fun k => sMinus (r00k k) (r11k k) (r22k k) (r33k k)
  let bk : ℕ → ℝ := fun k => sPlus (r00k k) (r11k k) (r22k k) (r33k k)
  let sk : ℕ → ℝ := fun k => (1 - δseq k) * max (ak k) (min |s| (bk k)) + δseq k * ((ak k + bk k) / 2)
  have hδ_lim : Filter.Tendsto δseq Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hδ_bounds : ∀ k : ℕ, 0 < δseq k ∧ δseq k < 1 := by
    intro k
    have hk : (0 : ℝ) < (k : ℝ) + 2 := by positivity
    exact ⟨by positivity, (div_lt_one hk).mpr (by linarith [Nat.cast_nonneg (α := ℝ) k])⟩
  have hr_lim : ∀ c : ℝ, Filter.Tendsto (fun k => (c + δseq k) / (1 + 4 * δseq k)) Filter.atTop (nhds c) := by
    intro c
    have hnum : Filter.Tendsto (fun k => c + δseq k) Filter.atTop (nhds (c + 0)) :=
      tendsto_const_nhds.add hδ_lim
    have hden : Filter.Tendsto (fun k => 1 + 4 * δseq k) Filter.atTop (nhds (1 + 4 * 0)) :=
      tendsto_const_nhds.add (hδ_lim.const_mul 4)
    have hdiv : Filter.Tendsto (fun k => (c + δseq k) / (1 + 4 * δseq k))
        Filter.atTop (nhds ((c + 0) / (1 + 4 * 0))) :=
      hnum.div hden (by norm_num : (1 + 4 * 0 : ℝ) ≠ 0)
    simpa using hdiv
  refine convexOn_of_tendsto (convex_Icc (-1) 1) (f := fun k =>
      gNat (xParam (r00k k) (r11k k) (r22k k) (r33k k))
           (yParam (r00k k) (r11k k) (r22k k) (r33k k))
           (tParam (r00k k) (r11k k) (r22k k) (r33k k)) (sk k)) ?_ ?_
  · intro k
    obtain ⟨hδ0, hδ1⟩ := hδ_bounds k
    have hden : 0 < 1 + 4 * δseq k := by linarith
    have hr00_pos : 0 < r00k k := div_pos (by linarith) hden
    have hr11_pos : 0 < r11k k := div_pos (by linarith) hden
    have hr22_pos : 0 < r22k k := div_pos (by linarith) hden
    have hr33_pos : 0 < r33k k := div_pos (by linarith) hden
    have htrk : r00k k + r11k k + r22k k + r33k k = 1 := by
      dsimp [r00k, r11k, r22k, r33k]; field_simp [hden.ne']; linarith [htr]
    have hsq03 : 0 < Real.sqrt (r00k k * r33k k) := Real.sqrt_pos.mpr (mul_pos hr00_pos hr33_pos)
    have hsq12 : 0 < Real.sqrt (r11k k * r22k k) := Real.sqrt_pos.mpr (mul_pos hr11_pos hr22_pos)
    have hab_lt : ak k < bk k := by
      dsimp [ak, bk, sMinus, sPlus]
      rcases le_total (Real.sqrt (r11k k * r22k k)) (Real.sqrt (r00k k * r33k k)) with h | h
      · rw [abs_of_nonneg (by linarith)]; linarith
      · rw [abs_of_nonpos (by linarith)]; linarith
    have ha_nn : 0 ≤ ak k := by dsimp [ak, sMinus]; positivity
    have hclamp_lo : ak k ≤ max (ak k) (min |s| (bk k)) := le_max_left _ _
    have hclamp_hi : max (ak k) (min |s| (bk k)) ≤ bk k := max_le hab_lt.le (min_le_right _ _)
    have hsk_gt_a : ak k < sk k := by
      dsimp [sk]; nlinarith only [hab_lt, hclamp_lo, hclamp_hi, hδ0, hδ1]
    have hsk_lt_b : sk k < bk k := by
      dsimp [sk]; nlinarith only [hab_lt, hclamp_lo, hclamp_hi, hδ0, hδ1]
    have hsk_pos : 0 < sk k := lt_of_le_of_lt ha_nn hsk_gt_a
    set xk := xParam (r00k k) (r11k k) (r22k k) (r33k k)
    set yk := yParam (r00k k) (r11k k) (r22k k) (r33k k)
    set tk := tParam (r00k k) (r11k k) (r22k k) (r33k k)
    have hyt_pos : 0 < yk ^ 2 + sk k ^ 2 - tk ^ 2 := by
      have hfac1 := (universal_N_factorization (r00k k) (r11k k) (r22k k) (r33k k) (sk k) 0
        hr00_pos.le hr11_pos.le hr22_pos.le hr33_pos.le htrk).1
      have hs2_gt : sMinus (r00k k) (r11k k) (r22k k) (r33k k) ^ 2 < sk k ^ 2 := by
        change ak k ^ 2 < sk k ^ 2
        nlinarith only [ha_nn, hsk_gt_a]
      change 0 < yParam (r00k k) (r11k k) (r22k k) (r33k k) ^ 2 + sk k ^ 2 -
          tParam (r00k k) (r11k k) (r22k k) (r33k k) ^ 2
      linarith [hfac1, hs2_gt,
        sq_nonneg (Real.sqrt (r00k k * r22k k) - Real.sqrt (r11k k * r33k k))]
    have hdom : ∀ n ∈ Set.Ioo (-1 : ℝ) 1,
        0 < 1 + xk * n ∧ 0 < deltaSq yk tk (sk k) n ∧
        0 < (1 + xk * n - Real.sqrt (deltaSq yk tk (sk k) n)) / 2 := by
      intro n ⟨hn1, hn2⟩
      have h1mn2 : 0 < 1 - n ^ 2 := by nlinarith only [hn1, hn2]
      have hpn : 0 < 1 + xk * n := by
        have hx_eq : 1 + xk * n = (1 + n) * (r00k k + r11k k) + (1 - n) * (r22k k + r33k k) := by
          dsimp [xk, xParam]; nlinarith only [htrk]
        rw [hx_eq]; nlinarith only [hn1, hn2, hr00_pos, hr11_pos, hr22_pos, hr33_pos]
      have hDn : 0 < deltaSq yk tk (sk k) n := by
        unfold deltaSq
        linarith only [mul_pos h1mn2 (sq_pos_of_pos hsk_pos), sq_nonneg (yk + n * tk)]
      -- Compare deltaSq at sk < bk against extreme state r03 = √(r00k r33k), r12 = √(r11k r22k)
      have hD_b_le : deltaSq yk tk (bk k) n ≤ (1 + xk * n) ^ 2 := by
        have hbounds := realXState_p_and_delta_bounds (r00k k) (r11k k) (r22k k) (r33k k)
          (Real.sqrt (r00k k * r33k k)) (Real.sqrt (r11k k * r22k k))
          hr00_pos.le hr11_pos.le hr22_pos.le hr33_pos.le htrk
          (by rw [Real.sq_sqrt (mul_pos hr00_pos hr33_pos).le])
          (by rw [Real.sq_sqrt (mul_pos hr11_pos hr22_pos).le]) hn1.le hn2.le
        have hsb : sParam (Real.sqrt (r00k k * r33k k)) (Real.sqrt (r11k k * r22k k)) = bk k := by
          dsimp [sParam, bk, sPlus]; ring
        rw [hsb] at hbounds
        exact hbounds.2.2
      have hD_lt_p2 : deltaSq yk tk (sk k) n < (1 + xk * n) ^ 2 := by
        have hdiff : deltaSq yk tk (bk k) n - deltaSq yk tk (sk k) n =
            (1 - n ^ 2) * (bk k ^ 2 - sk k ^ 2) := by unfold deltaSq; ring
        have hpos : 0 < (1 - n ^ 2) * (bk k ^ 2 - sk k ^ 2) :=
          mul_pos h1mn2 (by nlinarith only [hsk_lt_b, hsk_pos])
        linarith only [hD_b_le, hdiff, hpos]
      have hsq_lt : Real.sqrt (deltaSq yk tk (sk k) n) < 1 + xk * n := by
        rw [← Real.sqrt_sq hpn.le]; exact Real.sqrt_lt_sqrt hDn.le hD_lt_p2
      exact ⟨hpn, hDn, by linarith⟩
    refine convexOn_of_deriv2_nonneg (convex_Icc (-1) 1) (continuous_gNat _ _ _ _).continuousOn ?_ ?_ ?_
    · intro n hn; rw [interior_Icc] at hn
      obtain ⟨hp, hD, hgm⟩ := hdom n hn
      exact (gNat_hasDerivAt_first_and_second hp hD hgm).1.differentiableAt.differentiableWithinAt
    · intro n hn; rw [interior_Icc] at hn
      obtain ⟨hp, hD, hgm⟩ := hdom n hn
      have heq : deriv (gNat xk yk tk (sk k)) =ᶠ[nhds n] gNatDeriv xk yk tk (sk k) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo hn] with q hq
        obtain ⟨hpq, hDq, hgmq⟩ := hdom q hq
        exact (gNat_hasDerivAt_first_and_second hpq hDq hgmq).1.deriv
      exact (heq.hasDerivAt_iff.mpr (gNat_hasDerivAt_first_and_second hp hD hgm).2).differentiableAt.differentiableWithinAt
    · intro n hn; rw [interior_Icc] at hn
      obtain ⟨hp, hD, hgm⟩ := hdom n hn
      have heq : deriv (gNat xk yk tk (sk k)) =ᶠ[nhds n] gNatDeriv xk yk tk (sk k) := by
        filter_upwards [IsOpen.mem_nhds isOpen_Ioo hn] with q hq
        obtain ⟨hpq, hDq, hgmq⟩ := hdom q hq
        exact (gNat_hasDerivAt_first_and_second hpq hDq hgmq).1.deriv
      change 0 ≤ deriv (deriv _) n
      rw [heq.deriv_eq, (gNat_hasDerivAt_first_and_second hp hD hgm).2.deriv]
      -- Invoke gNat_second_eq_phi_sub_K0 with r03' = sk k / 2, r12' = 0 (so sParam = sk k)!
      have hsp_eq : sParam (sk k / 2) 0 = sk k := by dsimp [sParam]; ring
      have hg2 := gNat_second_eq_phi_sub_K0 (r00k k) (r11k k) (r22k k) (r33k k) (sk k / 2) 0 n
        hr00_pos.le hr11_pos.le hr22_pos.le hr33_pos.le htrk hp
        (by rwa [hsp_eq]) (by rwa [hsp_eq]) (by rw [hsp_eq]; exact hsk_pos.ne')
        (by rwa [hsp_eq])
      rw [hsp_eq] at hg2
      change 0 ≤ gNatSecond xk yk tk (sk k) n
      rw [hg2]
      have hsq_pos : 0 < Real.sqrt (deltaSq yk tk (sk k) n) := Real.sqrt_pos.mpr hD
      have hu0 : 0 < Real.sqrt (deltaSq yk tk (sk k) n) / (1 + xk * n) := div_pos hsq_pos hp
      have hu1 : Real.sqrt (deltaSq yk tk (sk k) n) / (1 + xk * n) < 1 :=
        (div_lt_one hp).mpr (by linarith only [hgm])
      have hphi_pos : 0 < phiFunc (Real.sqrt (deltaSq yk tk (sk k) n) / (1 + xk * n)) :=
        phiFunc_pos hu0 hu1
      have hK0_neg : k0Const (r00k k) (r11k k) (r22k k) (r33k k) (sk k / 2) 0 < 0 := by
        unfold k0Const
        rw [hsp_eq]
        have hnum_neg : (ak k ^ 2 - sk k ^ 2) * (bk k ^ 2 - sk k ^ 2) < 0 :=
          mul_neg_of_neg_of_pos (by nlinarith only [ha_nn, hsk_gt_a])
            (by nlinarith only [hsk_lt_b, hsk_pos])
        have hden_pos : 0 < sk k ^ 2 * (yk ^ 2 + sk k ^ 2 - tk ^ 2) := mul_pos (by positivity) hyt_pos
        exact div_neg_of_neg_of_pos hnum_neg hden_pos
      have hp2D_pos : 0 < (1 + xk * n) ^ 2 - deltaSq yk tk (sk k) n := by
        have hsq2 : Real.sqrt (deltaSq yk tk (sk k) n) ^ 2 = deltaSq yk tk (sk k) n :=
          Real.sq_sqrt hD.le
        nlinarith only [hsq2, hgm, hsq_pos]
      have hpref_pos : 0 < sk k ^ 2 * (yk ^ 2 + sk k ^ 2 - tk ^ 2) /
          ((1 + xk * n) * ((1 + xk * n) ^ 2 - deltaSq yk tk (sk k) n)) := by
        positivity
      exact (mul_pos hpref_pos (by linarith only [hphi_pos, hK0_neg])).le
  · intro n _
    have h00_lim := hr_lim r00
    have h11_lim := hr_lim r11
    have h22_lim := hr_lim r22
    have h33_lim := hr_lim r33
    have hx_lim : Filter.Tendsto (fun k => xParam (r00k k) (r11k k) (r22k k) (r33k k))
        Filter.atTop (nhds x) := ((h00_lim.add h11_lim).sub h22_lim).sub h33_lim
    have hy_lim : Filter.Tendsto (fun k => yParam (r00k k) (r11k k) (r22k k) (r33k k))
        Filter.atTop (nhds y) := ((h00_lim.sub h11_lim).add h22_lim).sub h33_lim
    have ht_lim : Filter.Tendsto (fun k => tParam (r00k k) (r11k k) (r22k k) (r33k k))
        Filter.atTop (nhds t) := ((h00_lim.sub h11_lim).sub h22_lim).add h33_lim
    have hsq03_lim : Filter.Tendsto (fun k => Real.sqrt (r00k k * r33k k))
        Filter.atTop (nhds (Real.sqrt (r00 * r33))) :=
      (Real.continuous_sqrt.tendsto _).comp (h00_lim.mul h33_lim)
    have hsq12_lim : Filter.Tendsto (fun k => Real.sqrt (r11k k * r22k k))
        Filter.atTop (nhds (Real.sqrt (r11 * r22))) :=
      (Real.continuous_sqrt.tendsto _).comp (h11_lim.mul h22_lim)
    have ha_lim : Filter.Tendsto ak Filter.atTop (nhds (sMinus r00 r11 r22 r33)) :=
      ((hsq03_lim.sub hsq12_lim).abs).const_mul 2
    have hb_lim : Filter.Tendsto bk Filter.atTop (nhds (sPlus r00 r11 r22 r33)) :=
      (hsq03_lim.add hsq12_lim).const_mul 2
    have hclamp_lim : Filter.Tendsto (fun k => max (ak k) (min |s| (bk k))) Filter.atTop (nhds |s|) := by
      have h := ha_lim.max ((tendsto_const_nhds (x := |s|)).min hb_lim)
      have hval : max (sMinus r00 r11 r22 r33) (min |s| (sPlus r00 r11 r22 r33)) = |s| := by
        rw [min_eq_left hs_le_sp, max_eq_right hsm_le]
      rwa [hval] at h
    have hs_lim : Filter.Tendsto sk Filter.atTop (nhds |s|) := by
      have h1 : Filter.Tendsto (fun k => (1 - δseq k) * max (ak k) (min |s| (bk k)))
          Filter.atTop (nhds ((1 - 0) * |s|)) :=
        (tendsto_const_nhds.sub hδ_lim).mul hclamp_lim
      have h2 : Filter.Tendsto (fun k => δseq k * ((ak k + bk k) / 2))
          Filter.atTop (nhds (0 * ((sMinus r00 r11 r22 r33 + sPlus r00 r11 r22 r33) / 2))) :=
        hδ_lim.mul ((ha_lim.add hb_lim).div_const 2)
      simpa [sk] using h1.add h2
    exact tendsto_gNat_params n hx_lim hy_lim ht_lim hs_lim

/-- **Main Theorem, Part (i) (Eq. (6))**: for every two-qubit real X-state `X` with `|s| ≥ |u|`
satisfying `(|ρ₁₂| + |ρ₀₃|)² ≤ (ρ₀₀ - ρ₁₁)(ρ₃₃ - ρ₂₂)` (equivalently `t² ≥ y² + s²`),
the projective measurement `σ_z^A` is optimal among ALL finite-outcome POVMs AND among all
von Neumann measurements:
`D̃_A(X) = D_A(X) = (Sᵥₙ X.traceRight - Sᵥₙ X + (gNat(1) + gNat(-1)) / 2) / ln 2`. -/
theorem realXState_theorem_part1 (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (hsu : |uParam r03 r12| ≤ |sParam r03 r12|)
    (hcond1 : (|r12| + |r03|) ^ 2 ≤ (r00 - r11) * (r33 - r22)) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let Sopt := (gNat x y t s 1 + gNat x y t s (-1)) / 2
    povmDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + Sopt) / Real.log 2 ∧
    projDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + Sopt) / Real.log 2 := by
  intro X x y t s Sopt
  have hty_cond : y ^ 2 + s ^ 2 ≤ t ^ 2 :=
    ((realXState_cond1_iff r00 r11 r22 r33 r03 r12).2 hsu).mp hcond1
  have hconc := realXState_gNat_concave_of_cond1 r00 r11 r22 r33 r03 r12
    h00 h11 h22 h33 htr h03 h12 hty_cond
  have hSopt_le : ∀ {K : ℕ} (Λ : POVM (Fin K) (Fin 2)),
      Sopt ≤ ∑ k : Fin K, (povmOutcomeProb X.SWAP Λ k : ℝ) * Sᵥₙ (postState X.SWAP Λ k) := by
    intro K Λ
    obtain ⟨μ, v, hμ_nn, hμ_sum, hv_mem, hμv_sum, hge⟩ :=
      realXState_povm_condEnt_ge r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12 hsu Λ
    have hpt : ∀ k : Fin K,
        ((1 + v k) / 2) * gNat x y t s 1 + ((1 - v k) / 2) * gNat x y t s (-1) ≤
          gNat x y t s (v k) := by
      intro k
      have h := hconc.2 (show (1 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
        (show (-1 : ℝ) ∈ Set.Icc (-1) 1 by norm_num)
        (show (0 : ℝ) ≤ (1 + v k) / 2 by linarith [(hv_mem k).1])
        (show (0 : ℝ) ≤ (1 - v k) / 2 by linarith [(hv_mem k).2])
        (by ring : (1 + v k) / 2 + (1 - v k) / 2 = 1)
      simp only [smul_eq_mul] at h
      have hv_comb : (1 + v k) / 2 * 1 + (1 - v k) / 2 * -1 = v k := by ring
      rwa [hv_comb] at h
    have hsum_ge : Sopt ≤ ∑ k : Fin K, μ k * gNat x y t s (v k) := by
      calc Sopt = ((∑ k : Fin K, μ k) + ∑ k : Fin K, μ k * v k) / 2 * gNat x y t s 1 +
              ((∑ k : Fin K, μ k) - ∑ k : Fin K, μ k * v k) / 2 * gNat x y t s (-1) := by
            rw [hμ_sum, hμv_sum]; dsimp [Sopt]; ring
        _ = ∑ k : Fin K, μ k * (((1 + v k) / 2) * gNat x y t s 1 +
              ((1 - v k) / 2) * gNat x y t s (-1)) := by
            have hsplit : ∀ k : Fin K, μ k * (((1 + v k) / 2) * gNat x y t s 1 +
                ((1 - v k) / 2) * gNat x y t s (-1)) =
                (μ k + μ k * v k) * (gNat x y t s 1 / 2) +
                (μ k - μ k * v k) * (gNat x y t s (-1) / 2) := fun k => by ring
            simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.sum_mul,
              Finset.sum_add_distrib, Finset.sum_sub_distrib]
            ring
        _ ≤ ∑ k : Fin K, μ k * gNat x y t s (v k) :=
            Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (hpt k) (hμ_nn k)
    exact le_trans hsum_ge hge
  have hZ_att : qMutualInfo (qcState X.SWAP (basisPOVM (xzProjUnitary 0))) =
      Sᵥₙ X.SWAP.traceRight - Sopt := by
    rw [qMutualInfo_qcState_eq_povmHolevo]
    unfold povmHolevo
    rw [realXState_projMeas_xz_exact r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12 hsu 0,
      Real.cos_zero]
  have hJ_povm : classicalCorr X.SWAP = Sᵥₙ X.SWAP.traceRight - Sopt := by
    apply le_antisymm
    · unfold classicalCorr
      refine ciSup_le fun n => ?_
      have : Nonempty (POVM (Fin n) (Fin 2)) :=
        ⟨{ mats := fun i => if i.val = 0 then 1 else 0
           nonneg := fun i => by
             split_ifs
             · exact HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
             · exact le_rfl
           normalized := by
             rw [Finset.sum_eq_single (⟨0, n.pos⟩ : Fin n)]
             · simp
             · intro b _ hb; simp [show b.val ≠ 0 from fun h => hb (Fin.ext h)]
             · simp }⟩
      refine ciSup_le fun Λ => ?_
      rw [qMutualInfo_qcState_eq_povmHolevo]
      unfold povmHolevo
      linarith [hSopt_le Λ]
    · rw [← hZ_att]
      exact qMutualInfo_qcState_le_classicalCorr X.SWAP (basisPOVM (xzProjUnitary 0))
  have hJ_proj : projClassicalCorrA X = Sᵥₙ X.SWAP.traceRight - Sopt := by
    apply le_antisymm
    · exact le_trans (ciSup_le fun U => qMutualInfo_qcState_le_classicalCorr X.SWAP (basisPOVM U))
        hJ_povm.le
    · rw [← hZ_att]
      unfold projClassicalCorrA
      refine le_ciSup (f := fun U => qMutualInfo (qcState X.SWAP (basisPOVM U))) ?_ (xzProjUnitary 0)
      refine ⟨Sᵥₙ X.SWAP.traceRight, ?_⟩
      rintro _ ⟨U, rfl⟩
      dsimp only
      rw [qMutualInfo_qcState_eq_povmHolevo]
      unfold povmHolevo
      have hnn : 0 ≤ ∑ k : Fin 2, (povmOutcomeProb X.SWAP (basisPOVM U) k : ℝ) *
          Sᵥₙ (postState X.SWAP (basisPOVM U) k) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (povmOutcomeProb _ _ k).zero_le (Sᵥₙ_nonneg _)
      linarith
  have hS_swap : Sᵥₙ X.SWAP = Sᵥₙ X := by
    unfold MState.SWAP; exact Sᵥₙ_relabel X (Equiv.prodComm (Fin 2) (Fin 2))
  have htrL_swap : X.SWAP.traceLeft = X.traceRight := by
    apply MState.ext_m; ext i j
    change Matrix.traceLeft X.SWAP.m i j = Matrix.traceRight X.m i j
    simp [Matrix.traceLeft, Matrix.traceRight, MState.SWAP, MState.relabel_m]
  constructor
  · unfold povmDiscordA_bit D_bit quantumDiscord qMutualInfo
    rw [hJ_povm, hS_swap, htrL_swap]; ring
  · unfold projDiscordA_bit qMutualInfo
    rw [hJ_proj, hS_swap, htrL_swap]; ring

/-- **Main Theorem, Part (ii) (p. 2 right col)**: for every two-qubit real X-state `X` with
`|s| ≥ |u|` satisfying `|√(ρ₀₀ ρ₃₃) - √(ρ₁₁ ρ₂₂)| ≤ |ρ₁₂| + |ρ₀₃|`, the projective measurement
`σ_x^A` is optimal among ALL finite-outcome POVMs AND among all von Neumann measurements:
`D̃_A(X) = D_A(X) = (Sᵥₙ X.traceRight - Sᵥₙ X + gNat(0)) / ln 2`. -/
theorem realXState_theorem_part2 (r00 r11 r22 r33 r03 r12 : ℝ)
    (h00 : 0 ≤ r00) (h11 : 0 ≤ r11) (h22 : 0 ≤ r22) (h33 : 0 ≤ r33)
    (htr : r00 + r11 + r22 + r33 = 1)
    (h03 : r03 ^ 2 ≤ r00 * r33) (h12 : r12 ^ 2 ≤ r11 * r22)
    (hsu : |uParam r03 r12| ≤ |sParam r03 r12|)
    (hcond2 : |Real.sqrt (r00 * r33) - Real.sqrt (r11 * r22)| ≤ |r12| + |r03|) :
    let X := xStateMState r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12
    let x := xParam r00 r11 r22 r33
    let y := yParam r00 r11 r22 r33
    let t := tParam r00 r11 r22 r33
    let s := sParam r03 r12
    let Sopt := gNat x y t s 0
    povmDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + Sopt) / Real.log 2 ∧
    projDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + Sopt) / Real.log 2 := by
  intro X x y t s Sopt
  have hconv := realXState_gNat_convex_of_cond2 r00 r11 r22 r33 r03 r12
    h00 h11 h22 h33 htr h03 h12 hsu hcond2
  have hSopt_le : ∀ {K : ℕ} (Λ : POVM (Fin K) (Fin 2)),
      Sopt ≤ ∑ k : Fin K, (povmOutcomeProb X.SWAP Λ k : ℝ) * Sᵥₙ (postState X.SWAP Λ k) := by
    intro K Λ
    obtain ⟨μ, v, hμ_nn, hμ_sum, hv_mem, hμv_sum, hge⟩ :=
      realXState_povm_condEnt_ge r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12 hsu Λ
    have hjensen := hconv.map_sum_le (t := Finset.univ) (w := μ) (p := v)
      (fun k _ => hμ_nn k) hμ_sum (fun k _ => hv_mem k)
    simp only [smul_eq_mul] at hjensen
    rw [hμv_sum] at hjensen
    exact le_trans hjensen hge
  have hX_att : qMutualInfo (qcState X.SWAP (basisPOVM (xzProjUnitary (Real.pi / 2)))) =
      Sᵥₙ X.SWAP.traceRight - Sopt := by
    rw [qMutualInfo_qcState_eq_povmHolevo]
    unfold povmHolevo
    rw [realXState_projMeas_xz_exact r00 r11 r22 r33 r03 r12 h00 h11 h22 h33 htr h03 h12 hsu (Real.pi / 2),
      Real.cos_pi_div_two, neg_zero]
    dsimp [Sopt]; ring
  have hJ_povm : classicalCorr X.SWAP = Sᵥₙ X.SWAP.traceRight - Sopt := by
    apply le_antisymm
    · unfold classicalCorr
      refine ciSup_le fun n => ?_
      have : Nonempty (POVM (Fin n) (Fin 2)) :=
        ⟨{ mats := fun i => if i.val = 0 then 1 else 0
           nonneg := fun i => by
             split_ifs
             · exact HermitianMat.zero_le_iff.mpr Matrix.PosSemidef.one
             · exact le_rfl
           normalized := by
             rw [Finset.sum_eq_single (⟨0, n.pos⟩ : Fin n)]
             · simp
             · intro b _ hb; simp [show b.val ≠ 0 from fun h => hb (Fin.ext h)]
             · simp }⟩
      refine ciSup_le fun Λ => ?_
      rw [qMutualInfo_qcState_eq_povmHolevo]
      unfold povmHolevo
      linarith [hSopt_le Λ]
    · rw [← hX_att]
      exact qMutualInfo_qcState_le_classicalCorr X.SWAP (basisPOVM (xzProjUnitary (Real.pi / 2)))
  have hJ_proj : projClassicalCorrA X = Sᵥₙ X.SWAP.traceRight - Sopt := by
    apply le_antisymm
    · exact le_trans (ciSup_le fun U => qMutualInfo_qcState_le_classicalCorr X.SWAP (basisPOVM U))
        hJ_povm.le
    · rw [← hX_att]
      unfold projClassicalCorrA
      refine le_ciSup (f := fun U => qMutualInfo (qcState X.SWAP (basisPOVM U))) ?_
        (xzProjUnitary (Real.pi / 2))
      refine ⟨Sᵥₙ X.SWAP.traceRight, ?_⟩
      rintro _ ⟨U, rfl⟩
      dsimp only
      rw [qMutualInfo_qcState_eq_povmHolevo]
      unfold povmHolevo
      have hnn : 0 ≤ ∑ k : Fin 2, (povmOutcomeProb X.SWAP (basisPOVM U) k : ℝ) *
          Sᵥₙ (postState X.SWAP (basisPOVM U) k) :=
        Finset.sum_nonneg fun k _ => mul_nonneg (povmOutcomeProb _ _ k).zero_le (Sᵥₙ_nonneg _)
      linarith
  have hS_swap : Sᵥₙ X.SWAP = Sᵥₙ X := by
    unfold MState.SWAP; exact Sᵥₙ_relabel X (Equiv.prodComm (Fin 2) (Fin 2))
  have htrL_swap : X.SWAP.traceLeft = X.traceRight := by
    apply MState.ext_m; ext i j
    change Matrix.traceLeft X.SWAP.m i j = Matrix.traceRight X.m i j
    simp [Matrix.traceLeft, Matrix.traceRight, MState.SWAP, MState.relabel_m]
  constructor
  · unfold povmDiscordA_bit D_bit quantumDiscord qMutualInfo
    rw [hJ_povm, hS_swap, htrL_swap]; ring
  · unfold projDiscordA_bit qMutualInfo
    rw [hJ_proj, hS_swap, htrL_swap]; ring

/-- **Example 1 (Bell-diagonal recovery, p. 3 left col)**: for any Bell-diagonal state
(`x = y = 0`, i.e., `ρ₀₀ = ρ₃₃ = a`, `ρ₁₁ = ρ₂₂ = b`, `2a + 2b = 1`) with `|s| ≥ |u|`,
if `|t| ≥ |s|` then Part (i) holds (`σ_z` optimal, `D̃_A = D_A = (log 2 - S(X) + binEntNat((1 + |t|)/2)) / log 2`),
and if `|t| ≤ |s|` then Part (ii) holds (`σ_x` optimal, `D̃_A = D_A = (log 2 - S(X) + binEntNat((1 + |s|)/2)) / log 2`),
reproducing Luo (2008) [21]. -/
theorem bellDiag_recovery_from_theorem (a b r03 r12 : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (htr : a + b + b + a = 1)
    (h03 : r03 ^ 2 ≤ a * a) (h12 : r12 ^ 2 ≤ b * b)
    (hsu : |uParam r03 r12| ≤ |sParam r03 r12|) :
    let X := xStateMState a b b a r03 r12 ha hb hb ha htr h03 h12
    let t := tParam a b b a
    let s := sParam r03 r12
    xParam a b b a = 0 ∧ yParam a b b a = 0 ∧
    (|s| ≤ |t| →
      povmDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + binEntNat ((1 + |t|) / 2)) / Real.log 2 ∧
      projDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + binEntNat ((1 + |t|) / 2)) / Real.log 2) ∧
    (|t| ≤ |s| →
      povmDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + binEntNat ((1 + |s|) / 2)) / Real.log 2 ∧
      projDiscordA_bit X = (Sᵥₙ X.traceRight - Sᵥₙ X + binEntNat ((1 + |s|) / 2)) / Real.log 2) := by
  intro X t s
  have hx0 : xParam a b b a = 0 := by dsimp [xParam]; ring
  have hy0 : yParam a b b a = 0 := by dsimp [yParam]; ring
  refine ⟨hx0, hy0, ?_, ?_⟩
  · intro hst
    have hcond1 : (|r12| + |r03|) ^ 2 ≤ (a - b) * (a - b) := by
      have hty : yParam a b b a ^ 2 + s ^ 2 ≤ t ^ 2 := by
        rw [hy0]; nlinarith [sq_le_sq.mpr hst]
      exact ((realXState_cond1_iff a b b a r03 r12).2 hsu).mpr hty
    have h1 := realXState_theorem_part1 a b b a r03 r12 ha hb hb ha htr h03 h12 hsu hcond1
    have hg1 : gNat 0 0 t s 1 = binEntNat ((1 + |t|) / 2) := by
      rw [gNat_eq_mul_binEntNat (by norm_num)]
      unfold deltaSq
      simp [Real.sqrt_sq_eq_abs]
    have hgm1 : gNat 0 0 t s (-1) = binEntNat ((1 + |t|) / 2) := by
      rw [gNat_eq_mul_binEntNat (by norm_num)]
      unfold deltaSq
      simp [Real.sqrt_sq_eq_abs]
    dsimp only at h1
    rw [hx0, hy0, hg1, hgm1] at h1
    simpa [add_halves] using h1
  · intro hts
    have hprod : 0 ≤ r03 * r12 := (realXState_cond1_iff a b b a r03 r12).1.mp hsu
    have hs_abs_val : |s| = 2 * (|r12| + |r03|) := by
      have hsq : |r12 + r03| ^ 2 = (|r12| + |r03|) ^ 2 := by
        rw [sq_abs]
        have hmul : |r12| * |r03| = r12 * r03 := by
          rw [← abs_mul, abs_of_nonneg (by linarith)]
        nlinarith [sq_abs r12, sq_abs r03, hmul]
      have habs : |r12 + r03| = |r12| + |r03| := by
        nlinarith [abs_nonneg (r12 + r03), abs_nonneg r12, abs_nonneg r03, hsq]
      dsimp [s, sParam]
      rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), habs]
    have hcond2 : |Real.sqrt (a * a) - Real.sqrt (b * b)| ≤ |r12| + |r03| := by
      rw [Real.sqrt_mul_self ha, Real.sqrt_mul_self hb]
      have ht_eq : |t| = 2 * |a - b| := by
        dsimp [t, tParam]
        rw [show a - b - b + a = 2 * (a - b) by ring, abs_mul,
          abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2)]
      linarith
    have h2 := realXState_theorem_part2 a b b a r03 r12 ha hb hb ha htr h03 h12 hsu hcond2
    have hg0 : gNat 0 0 t s 0 = binEntNat ((1 + |s|) / 2) := by
      rw [gNat_eq_mul_binEntNat (by norm_num)]
      unfold deltaSq
      simp [Real.sqrt_sq_eq_abs]
    dsimp only at h2
    rw [hx0, hy0, hg0] at h2
    exact h2

end

end QatlibQuantumInformation.Papers.XStateDiscord11
