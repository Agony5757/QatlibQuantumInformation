module

public import QuantumInfo.Entropy.VonNeumann
public import QuantumInfo.ForMathlib.HermitianMat.Sqrt
public import QuantumInfo.ForMathlib.HermitianMat.LogExp

/-!
# Time-Energy and Time-Entropy Uncertainty Relations in Dissipative Quantum Dynamics

Formalization of:
Gian Paolo Beretta,
"Time-energy and time-entropy uncertainty relations in dissipative quantum dynamics",
arXiv:quant-ph/0511091v3 (2006), Phys. Rev. E 73, 026113 / companion formulation.

## Main results formalized

1. **Operator Hilbert space and generalized Schrödinger uncertainty relation (Sec. II, Eqs. 5–18)**:
   - Real Hilbert-Schmidt inner product `(F | G) = Re Tr(F† G)` (`opInner`) and real
     antisymmetric form `(F \ G) = (F | i G)` (`opSkew`) on `Matrix d d ℂ`.
   - Complex Cauchy-Schwarz inequality `opInner F F * opInner G G ≥ (opInner F G)² + (opSkew F G)²`
     (Footnote [9]).
   - State-dependent centering `ΔF = F - Tr(ρF) I`, covariance `σ_{FG}`, standard deviation `ΔF`,
     commutator expectation `η_{FG}`, generalized Schrödinger inequality (Eq. 14), Heisenberg-Robertson
     inequality (Eq. 15), and sharpened correlation chain (Eqs. 17–18).
2. **Dissipative evolution equation and exact time-energy relations (Secs. I–II & IV, Eqs. 1–2, 7–8,
   13, 19–31, 39–54)**:
   - General dissipative evolution `dρ/dt = -(i/ħ)[H, ρ] + (1/(2 k_B τ)){ΔM, ρ}` (`drhoDt`),
     trace preservation `Tr(dρ/dt) = 0`, exact rate equation `d⟨F⟩/dt = η_{FH}/(ħ/2) + σ_{FM}/(k_B τ)`
     (Eq. 13), and exact time-energy relation `(ħ/2)/(τ_F ΔH) = |c_{FH} + a_τ r_{FM}|` (Eq. 22).
   - Purely unitary sharpened time-energy chain (Eq. 23) and commuting-observable bounds (Eqs. 24–26).
   - Shortest characteristic times `τ_U`, `τ_D`, and combined `τ_UD = 1 / √(C | C)` (Eqs. 41–54),
     yielding the sharpest combined time-energy uncertainty relations (Eqs. 27–31, 44, 46, 52).
3. **Entropy operator and entropy-rate uncertainty relations (Sec. III–IV, Eqs. 32–38, 51, 55–56)**:
   - Entropy operator `S(ρ) = -k_B P_{ρ>0} ln ρ` (`entropyOp`), linked directly to Qatlib's
     von Neumann entropy `expect ρ (entropyOp kB ρ) = kB * Sᵥₙ ρ`.
   - Exact entropy rate `d⟨S⟩/dt = σ_{SM} / (k_B τ)` and bounds `1/τ_S = |r_{SM}|/τ_D ≤ 1/τ_D`
     (Eqs. 32–38, 51, 55–56).
4. **Occupation probabilities and orthogonal projectors (Sec. V, Eqs. 57–62)**:
   - Variance identity `σ_{PP} = p(1 - p)`, instantaneous rate bounds `|dp/dt| ≤ √(p(1-p))/τ_UD`
     and `|dp/dt| ≤ 1/(2 τ_UD)` (Eqs. 57, 60), and energy-eigenspace occupation bounds (Eqs. 61–62).
5. **Steepest-entropy-ascent (SEA) conservative dissipative dynamics (Sec. VI, Eqs. 63–80)**:
   - Orthogonality decomposition `σ_{SM} = σ_{MM} = σ_{SS} - σ_{H'H'}/θ² ≥ 0` (Eq. 67),
     nonequilibrium temperature bounds (Eqs. 72–73), characteristic time identities (Eqs. 70–71, 74–75),
     the time-energy/time-Massieu UR `(τ_F ΔH / (ħ/2))² + (τ_F ΔM / (k_B τ))² ≥ 1` (Eq. 76),
     the time-energy/time-entropy UR `(τ_F ΔH / (ħ/2))² + (τ_F ΔS / (k_B τ))² ≥ 1` (Eq. 77),
     and the time-entropy UR & entropy production bounds (Eqs. 78–80).
-/

@[expose] public section

namespace QatlibQuantumInformation.Papers.DissTimeUR06

open scoped Matrix ComplexOrder RealInnerProductSpace

noncomputable section

variable {d : Type*} [Fintype d]

/-! ### Section 1: Operator Hilbert Space and Generalized Schrödinger Uncertainty Relation -/

/-- Complex Hilbert-Schmidt inner product `(F, G) = Tr(F† G)` on `Matrix d d ℂ`. -/
def opInnerC (F G : Matrix d d ℂ) : ℂ :=
  (Fᴴ * G).trace

/-- Real Hilbert-Schmidt scalar product `(F | G) = Re Tr(F† G)` (Eq. 5). -/
def opInner (F G : Matrix d d ℂ) : ℝ :=
  (opInnerC F G).re

/-- Real antisymmetric bilinear form `(F \ G) = (F | i G)` (Eq. 6). -/
def opSkew (F G : Matrix d d ℂ) : ℝ :=
  opInner F (Complex.I • G)

lemma opInnerC_conj_symm (F G : Matrix d d ℂ) :
    star (opInnerC F G) = opInnerC G F := by
  simp only [opInnerC, ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul,
    Matrix.conjTranspose_conjTranspose]

lemma opInner_comm (F G : Matrix d d ℂ) : opInner F G = opInner G F := by
  rw [opInner, opInner, ← opInnerC_conj_symm G F]
  simp [RCLike.star_def]

lemma opInner_eq_symm_trace (F G : Matrix d d ℂ) :
    opInner F G = ((Fᴴ * G + Gᴴ * F).trace).re / 2 := by
  rw [Matrix.trace_add, Complex.add_re]
  change (opInnerC F G).re = ((opInnerC F G).re + (opInnerC G F).re) / 2
  have h : (opInnerC G F).re = (opInnerC F G).re := opInner_comm G F
  linarith

lemma opInnerC_add_left (F₁ F₂ G : Matrix d d ℂ) :
    opInnerC (F₁ + F₂) G = opInnerC F₁ G + opInnerC F₂ G := by
  simp [opInnerC, Matrix.add_mul]

lemma opInnerC_add_right (F G₁ G₂ : Matrix d d ℂ) :
    opInnerC F (G₁ + G₂) = opInnerC F G₁ + opInnerC F G₂ := by
  simp [opInnerC, Matrix.mul_add]

lemma opInnerC_sub_left (F₁ F₂ G : Matrix d d ℂ) :
    opInnerC (F₁ - F₂) G = opInnerC F₁ G - opInnerC F₂ G := by
  simp [opInnerC, Matrix.sub_mul]

lemma opInnerC_sub_right (F G₁ G₂ : Matrix d d ℂ) :
    opInnerC F (G₁ - G₂) = opInnerC F G₁ - opInnerC F G₂ := by
  simp [opInnerC, Matrix.mul_sub]

lemma opInnerC_smul_right (c : ℂ) (F G : Matrix d d ℂ) :
    opInnerC F (c • G) = c * opInnerC F G := by
  simp [opInnerC]

lemma opInnerC_smul_left (c : ℂ) (F G : Matrix d d ℂ) :
    opInnerC (c • F) G = star c * opInnerC F G := by
  simp [opInnerC, Matrix.conjTranspose_smul]

lemma opInner_add_left (F₁ F₂ G : Matrix d d ℂ) :
    opInner (F₁ + F₂) G = opInner F₁ G + opInner F₂ G := by
  simp [opInner, opInnerC_add_left]

lemma opInner_add_right (F G₁ G₂ : Matrix d d ℂ) :
    opInner F (G₁ + G₂) = opInner F G₁ + opInner F G₂ := by
  simp [opInner, opInnerC_add_right]

lemma opInner_sub_left (F₁ F₂ G : Matrix d d ℂ) :
    opInner (F₁ - F₂) G = opInner F₁ G - opInner F₂ G := by
  simp [opInner, opInnerC_sub_left]

lemma opInner_sub_right (F G₁ G₂ : Matrix d d ℂ) :
    opInner F (G₁ - G₂) = opInner F G₁ - opInner F G₂ := by
  simp [opInner, opInnerC_sub_right]

lemma opInner_smul_real_right (r : ℝ) (F G : Matrix d d ℂ) :
    opInner F (r • G) = r * opInner F G := by
  rw [← Complex.coe_smul, opInner, opInnerC_smul_right]
  simp [opInner]

lemma opInner_smul_real_left (r : ℝ) (F G : Matrix d d ℂ) :
    opInner (r • F) G = r * opInner F G := by
  rw [← Complex.coe_smul, opInner, opInnerC_smul_left]
  simp [opInner]

lemma opInner_smul_ofReal_right (r : ℝ) (F G : Matrix d d ℂ) :
    opInner F ((r : ℂ) • G) = r * opInner F G := by
  rw [Complex.coe_smul]
  exact opInner_smul_real_right r F G

lemma opInner_smul_ofReal_left (r : ℝ) (F G : Matrix d d ℂ) :
    opInner ((r : ℂ) • F) G = r * opInner F G := by
  rw [Complex.coe_smul]
  exact opInner_smul_real_left r F G

lemma opInner_I_both (F G : Matrix d d ℂ) :
    opInner (Complex.I • F) (Complex.I • G) = opInner F G := by
  simp [opInner, opInnerC_smul_left, opInnerC_smul_right]

lemma opSkew_eq_neg_im (F G : Matrix d d ℂ) :
    opSkew F G = -(opInnerC F G).im := by
  simp [opSkew, opInner, opInnerC_smul_right]

lemma opSkew_eq_trace (F G : Matrix d d ℂ) :
    opSkew F G = ((Complex.I • (Fᴴ * G - Gᴴ * F)).trace).re / 2 := by
  rw [opSkew_eq_neg_im, Matrix.trace_smul, Matrix.trace_sub, smul_eq_mul, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, Complex.sub_im]
  change -(opInnerC F G).im = -((opInnerC F G).im - (opInnerC G F).im) / 2
  have h : (opInnerC G F).im = -(opInnerC F G).im := by
    rw [← opInnerC_conj_symm F G]
    simp [RCLike.star_def]
  linarith

lemma opSkew_antisymm (F G : Matrix d d ℂ) : opSkew F G = -opSkew G F := by
  rw [opSkew_eq_neg_im, opSkew_eq_neg_im, ← opInnerC_conj_symm F G]
  simp [RCLike.star_def]

lemma opSkew_self (F : Matrix d d ℂ) : opSkew F F = 0 := by
  have h := opSkew_antisymm F F
  linarith

lemma opInnerC_self_eq_sum_normSq (F : Matrix d d ℂ) :
    opInnerC F F = ((∑ i : d, ∑ j : d, Complex.normSq (F i j) : ℝ) : ℂ) := by
  simp only [opInnerC, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply,
    Complex.ofReal_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [RCLike.star_def, mul_comm, Complex.mul_conj]

lemma opInner_self_eq_sum_normSq (F : Matrix d d ℂ) :
    opInner F F = ∑ i : d, ∑ j : d, Complex.normSq (F i j) := by
  rw [opInner, opInnerC_self_eq_sum_normSq, Complex.ofReal_re]

lemma opInner_self_nonneg (F : Matrix d d ℂ) : 0 ≤ opInner F F := by
  rw [opInner_self_eq_sum_normSq]
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _

lemma opInner_self_eq_zero_iff (F : Matrix d d ℂ) : opInner F F = 0 ↔ F = 0 := by
  rw [opInner_self_eq_sum_normSq]
  constructor
  · intro h
    ext i j
    have hi : ∑ k : d, Complex.normSq (F i k) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
        Finset.sum_nonneg fun _ _ => Complex.normSq_nonneg _).mp h i (Finset.mem_univ i)
    have hij : Complex.normSq (F i j) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => Complex.normSq_nonneg _).mp hi j
        (Finset.mem_univ j)
    exact Complex.normSq_eq_zero.mp hij
  · rintro rfl
    simp

lemma opInnerC_self_eq_ofReal (F : Matrix d d ℂ) :
    opInnerC F F = (opInner F F : ℂ) := by
  rw [opInnerC_self_eq_sum_normSq, opInner_self_eq_sum_normSq]

/-- Complex Hilbert-Schmidt Cauchy-Schwarz inequality (Footnote [9]):
`(F | F) (G | G) ≥ (F | G)² + (F \ G)²`. -/
theorem hs_complex_cauchy_schwarz (F G : Matrix d d ℂ) :
    opInner F G ^ 2 + opSkew F G ^ 2 ≤ opInner F F * opInner G G := by
  have hnorm : opInner F G ^ 2 + opSkew F G ^ 2 = Complex.normSq (opInnerC F G) := by
    rw [opInner, opSkew_eq_neg_im, Complex.normSq_apply]
    ring
  rw [hnorm]
  by_cases hG : opInner G G = 0
  · have hG0 : G = 0 := (opInner_self_eq_zero_iff G).mp hG
    subst hG0
    simp [opInnerC, opInner]
  · have hGpos : 0 < opInner G G := lt_of_le_of_ne (opInner_self_nonneg G) (Ne.symm hG)
    set z : ℂ := star (opInnerC F G) / (opInner G G : ℂ)
    have hnonneg : 0 ≤ opInner (F - z • G) (F - z • G) := opInner_self_nonneg _
    have hexp : opInnerC (F - z • G) (F - z • G) =
        ((opInner F F - Complex.normSq (opInnerC F G) / opInner G G : ℝ) : ℂ) := by
      have hGGc : (opInner G G : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hG
      rw [opInnerC_sub_left, opInnerC_sub_right, opInnerC_sub_right,
        opInnerC_smul_left, opInnerC_smul_right, opInnerC_smul_left, opInnerC_smul_right,
        opInnerC_self_eq_ofReal F, opInnerC_self_eq_ofReal G, ← opInnerC_conj_symm F G]
      have hzstar : star z = opInnerC F G / (opInner G G : ℂ) := by
        simp [z, star_div₀]
      rw [hzstar]
      have hmul : opInnerC F G * star (opInnerC F G) = (Complex.normSq (opInnerC F G) : ℂ) := by
        rw [RCLike.star_def, Complex.mul_conj]
      push_cast
      field_simp [hGGc]
      linear_combination -hmul
    have hval : opInner (F - z • G) (F - z • G) =
        opInner F F - Complex.normSq (opInnerC F G) / opInner G G := by
      rw [opInner, hexp, Complex.ofReal_re]
    rw [hval] at hnonneg
    have hdiv : Complex.normSq (opInnerC F G) / opInner G G ≤ opInner F F := by linarith
    exact (div_le_iff₀ hGpos).mp hdiv

/-- Real Hilbert-Schmidt Cauchy-Schwarz inequality: `(F | G)² ≤ (F | F) (G | G)`. -/
theorem hs_real_cauchy_schwarz (F G : Matrix d d ℂ) :
    opInner F G ^ 2 ≤ opInner F F * opInner G G := by
  have h := hs_complex_cauchy_schwarz F G
  nlinarith [sq_nonneg (opSkew F G)]

/-! ### Section 2: Expectations, Covariance, Commutator, and Schrödinger Inequality -/

section QuantumExpectations

variable [DecidableEq d]

/-- Expectation value `⟨F⟩ = Tr(ρ F)` of a Hermitian observable in state `ρ`. -/
def expect (ρ : MState d) (F : HermitianMat d ℂ) : ℝ :=
  ⟪ρ.M, F⟫

lemma expect_eq_re_trace (ρ : MState d) (F : HermitianMat d ℂ) :
    expect ρ F = (ρ.m * F.mat).trace.re := by
  rw [expect, HermitianMat.inner_eq_re_trace]
  rfl

lemma expect_eq_opInner_sqrt (ρ : MState d) (F : HermitianMat d ℂ) :
    expect ρ F = opInner ρ.M.sqrt.mat (ρ.M.sqrt.mat * F.mat) := by
  rw [expect_eq_re_trace, opInner, opInnerC, ρ.M.sqrt.H.eq, ← Matrix.mul_assoc,
    HermitianMat.sqrt_sq ρ.nonneg]
  rfl

lemma expect_one (ρ : MState d) : expect ρ (1 : HermitianMat d ℂ) = 1 := by
  rw [expect_eq_re_trace]
  simp [MState.tr']

lemma expect_add (ρ : MState d) (F G : HermitianMat d ℂ) :
    expect ρ (F + G) = expect ρ F + expect ρ G := by
  simp [expect, inner_add_right]

lemma expect_sub (ρ : MState d) (F G : HermitianMat d ℂ) :
    expect ρ (F - G) = expect ρ F - expect ρ G := by
  simp [expect, inner_sub_right]

lemma expect_smul (ρ : MState d) (r : ℝ) (F : HermitianMat d ℂ) :
    expect ρ (r • F) = r * expect ρ F := by
  simp [expect]

/-- Centered observable `ΔF = F - Tr(ρ F) I` (Eq. 9). -/
def centered (ρ : MState d) (F : HermitianMat d ℂ) : HermitianMat d ℂ :=
  F - (expect ρ F) • (1 : HermitianMat d ℂ)

lemma expect_centered_zero (ρ : MState d) (F : HermitianMat d ℂ) :
    expect ρ (centered ρ F) = 0 := by
  rw [centered, expect_sub, expect_smul, expect_one]
  ring

lemma centered_add (ρ : MState d) (F G : HermitianMat d ℂ) :
    centered ρ (F + G) = centered ρ F + centered ρ G := by
  simp only [centered, expect_add, add_smul]
  abel

lemma centered_sub (ρ : MState d) (F G : HermitianMat d ℂ) :
    centered ρ (F - G) = centered ρ F - centered ρ G := by
  simp only [centered, expect_sub, sub_smul]
  abel

lemma centered_smul (ρ : MState d) (r : ℝ) (F : HermitianMat d ℂ) :
    centered ρ (r • F) = r • centered ρ F := by
  simp only [centered, expect_smul, smul_sub, mul_smul]

/-- Operator-Hilbert-space vector `√ρ ΔF` associated with observable `F` in state `ρ`. -/
def sqrtCentered (ρ : MState d) (F : HermitianMat d ℂ) : Matrix d d ℂ :=
  ρ.M.sqrt.mat * (centered ρ F).mat

lemma sqrtCentered_add (ρ : MState d) (F G : HermitianMat d ℂ) :
    sqrtCentered ρ (F + G) = sqrtCentered ρ F + sqrtCentered ρ G := by
  simp [sqrtCentered, centered_add, Matrix.mul_add]

lemma sqrtCentered_sub (ρ : MState d) (F G : HermitianMat d ℂ) :
    sqrtCentered ρ (F - G) = sqrtCentered ρ F - sqrtCentered ρ G := by
  simp [sqrtCentered, centered_sub, Matrix.mul_sub]

lemma sqrtCentered_smul (ρ : MState d) (r : ℝ) (F : HermitianMat d ℂ) :
    sqrtCentered ρ (r • F) = r • sqrtCentered ρ F := by
  simp [sqrtCentered, centered_smul]

lemma opInner_sqrt_sqrtCentered_zero (ρ : MState d) (F : HermitianMat d ℂ) :
    opInner ρ.M.sqrt.mat (sqrtCentered ρ F) = 0 := by
  rw [sqrtCentered, ← expect_eq_opInner_sqrt, expect_centered_zero]

/-- Symmetrized covariance `σ_{FG} = (√ρ ΔF | √ρ ΔG) = (1/2) Tr(ρ {ΔF, ΔG})` (Eq. 10). -/
def cov (ρ : MState d) (F G : HermitianMat d ℂ) : ℝ :=
  opInner (sqrtCentered ρ F) (sqrtCentered ρ G)

/-- Standard deviation (uncertainty) `ΔF = √σ_{FF}` (Eq. 11). -/
def stdDev (ρ : MState d) (F : HermitianMat d ℂ) : ℝ :=
  Real.sqrt (cov ρ F F)

/-- Commutator expectation `η_{FG} = (√ρ ΔF \ √ρ ΔG) = Tr(ρ [F, G] / (2i))` (Eq. 12). -/
def commExp (ρ : MState d) (F G : HermitianMat d ℂ) : ℝ :=
  opSkew (sqrtCentered ρ F) (sqrtCentered ρ G)

lemma cov_comm (ρ : MState d) (F G : HermitianMat d ℂ) :
    cov ρ F G = cov ρ G F :=
  opInner_comm _ _

lemma cov_self_nonneg (ρ : MState d) (F : HermitianMat d ℂ) :
    0 ≤ cov ρ F F :=
  opInner_self_nonneg _

lemma stdDev_nonneg (ρ : MState d) (F : HermitianMat d ℂ) :
    0 ≤ stdDev ρ F :=
  Real.sqrt_nonneg _

lemma stdDev_sq (ρ : MState d) (F : HermitianMat d ℂ) :
    stdDev ρ F ^ 2 = cov ρ F F :=
  Real.sq_sqrt (cov_self_nonneg ρ F)

lemma cov_add_left (ρ : MState d) (F₁ F₂ G : HermitianMat d ℂ) :
    cov ρ (F₁ + F₂) G = cov ρ F₁ G + cov ρ F₂ G := by
  simp [cov, sqrtCentered_add, opInner_add_left]

lemma cov_add_right (ρ : MState d) (F G₁ G₂ : HermitianMat d ℂ) :
    cov ρ F (G₁ + G₂) = cov ρ F G₁ + cov ρ F G₂ := by
  simp [cov, sqrtCentered_add, opInner_add_right]

lemma cov_sub_left (ρ : MState d) (F₁ F₂ G : HermitianMat d ℂ) :
    cov ρ (F₁ - F₂) G = cov ρ F₁ G - cov ρ F₂ G := by
  simp [cov, sqrtCentered_sub, opInner_sub_left]

lemma cov_sub_right (ρ : MState d) (F G₁ G₂ : HermitianMat d ℂ) :
    cov ρ F (G₁ - G₂) = cov ρ F G₁ - cov ρ F G₂ := by
  simp [cov, sqrtCentered_sub, opInner_sub_right]

lemma cov_smul_left (ρ : MState d) (r : ℝ) (F G : HermitianMat d ℂ) :
    cov ρ (r • F) G = r * cov ρ F G := by
  simp [cov, sqrtCentered_smul, opInner_smul_real_left]

lemma cov_smul_right (ρ : MState d) (r : ℝ) (F G : HermitianMat d ℂ) :
    cov ρ F (r • G) = r * cov ρ F G := by
  simp [cov, sqrtCentered_smul, opInner_smul_real_right]

lemma opInnerC_sqrtCentered (ρ : MState d) (F G : HermitianMat d ℂ) :
    opInnerC (sqrtCentered ρ F) (sqrtCentered ρ G) =
      (ρ.m * ((centered ρ G).mat * (centered ρ F).mat)).trace := by
  rw [opInnerC, sqrtCentered, sqrtCentered, Matrix.conjTranspose_mul,
    (centered ρ F).H.eq, ρ.M.sqrt.H.eq]
  calc
    ((centered ρ F).mat * ρ.M.sqrt.mat * (ρ.M.sqrt.mat * (centered ρ G).mat)).trace
        = ((centered ρ F).mat * (ρ.M.sqrt.mat * ρ.M.sqrt.mat * (centered ρ G).mat)).trace := by
          simp only [Matrix.mul_assoc]
    _ = ((centered ρ F).mat * (ρ.m * (centered ρ G).mat)).trace := by
          rw [HermitianMat.sqrt_sq ρ.nonneg]; rfl
    _ = (ρ.m * ((centered ρ G).mat * (centered ρ F).mat)).trace := by
          rw [Matrix.trace_mul_comm]
          simp only [Matrix.mul_assoc]

/-- Trace formula for covariance (Eq. 10):
`σ_{FG} = (1/2) Re Tr(ρ (ΔF ΔG + ΔG ΔF))`. -/
lemma cov_eq_half_trace_anticomm (ρ : MState d) (F G : HermitianMat d ℂ) :
    cov ρ F G =
      ((ρ.m * ((centered ρ F).mat * (centered ρ G).mat +
        (centered ρ G).mat * (centered ρ F).mat)).trace).re / 2 := by
  rw [Matrix.mul_add, Matrix.trace_add, Complex.add_re, ← opInnerC_sqrtCentered ρ G F,
    ← opInnerC_sqrtCentered ρ F G]
  change opInner (sqrtCentered ρ F) (sqrtCentered ρ G) =
    (opInner (sqrtCentered ρ G) (sqrtCentered ρ F) +
      opInner (sqrtCentered ρ F) (sqrtCentered ρ G)) / 2
  rw [opInner_comm (sqrtCentered ρ G) (sqrtCentered ρ F)]
  ring

/-- Trace formula for commutator expectation (Eq. 12):
`η_{FG} = Re Tr(ρ [F, G] / (2i)) = -(1/2) Im Tr(ρ (G F - F G))`. -/
lemma commExp_eq_trace_comm (ρ : MState d) (F G : HermitianMat d ℂ) :
    commExp ρ F G =
      ((((-Complex.I / 2 : ℂ) • (ρ.m * (F.mat * G.mat - G.mat * F.mat))).trace)).re := by
  have hcomm_centered :
      (centered ρ F).mat * (centered ρ G).mat - (centered ρ G).mat * (centered ρ F).mat =
        F.mat * G.mat - G.mat * F.mat := by
    simp only [centered, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, smul_sub, smul_smul, mul_comm (expect ρ G)]
    abel
  rw [commExp, opSkew_eq_trace, Matrix.trace_smul, Matrix.trace_sub]
  have h1 : ((sqrtCentered ρ F)ᴴ * sqrtCentered ρ G).trace =
      (ρ.m * ((centered ρ G).mat * (centered ρ F).mat)).trace :=
    opInnerC_sqrtCentered ρ F G
  have h2 : ((sqrtCentered ρ G)ᴴ * sqrtCentered ρ F).trace =
      (ρ.m * ((centered ρ F).mat * (centered ρ G).mat)).trace :=
    opInnerC_sqrtCentered ρ G F
  rw [h1, h2, ← Matrix.trace_sub, ← Matrix.mul_sub, ← neg_sub ((centered ρ F).mat * _),
    hcomm_centered, Matrix.mul_neg, Matrix.trace_neg]
  simp only [smul_eq_mul, Matrix.trace_smul, mul_neg, Complex.neg_re, Complex.mul_re,
    Complex.I_re, Complex.I_im, zero_mul, one_mul, zero_sub, neg_neg]
  have hdiv : (-Complex.I / 2 : ℂ) = ((-1 / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hdiv]
  simp [Complex.mul_re, Complex.mul_im]
  ring

lemma commExp_antisymm (ρ : MState d) (F G : HermitianMat d ℂ) :
    commExp ρ F G = -commExp ρ G F :=
  opSkew_antisymm _ _

lemma commExp_self (ρ : MState d) (F : HermitianMat d ℂ) :
    commExp ρ F F = 0 :=
  opSkew_self _

lemma commExp_eq_zero_of_commute (ρ : MState d) {F G : HermitianMat d ℂ}
    (hFG : Commute F.mat G.mat) : commExp ρ F G = 0 := by
  rw [commExp_eq_trace_comm, hFG.eq, sub_self, Matrix.mul_zero, smul_zero, Matrix.trace_zero,
    Complex.zero_re]

lemma commExp_eq_zero_of_commute_state_left (ρ : MState d) {F G : HermitianMat d ℂ}
    (hρF : Commute ρ.m F.mat) : commExp ρ F G = 0 := by
  rw [commExp_eq_trace_comm, Matrix.mul_sub, Matrix.trace_smul, Matrix.trace_sub]
  have htr : (ρ.m * (F.mat * G.mat)).trace = (ρ.m * (G.mat * F.mat)).trace := by
    calc
      (ρ.m * (F.mat * G.mat)).trace = ((ρ.m * F.mat) * G.mat).trace := by
        rw [Matrix.mul_assoc]
      _ = ((F.mat * ρ.m) * G.mat).trace := by rw [hρF.eq]
      _ = (F.mat * (ρ.m * G.mat)).trace := by rw [Matrix.mul_assoc]
      _ = ((ρ.m * G.mat) * F.mat).trace := Matrix.trace_mul_comm _ _
      _ = (ρ.m * (G.mat * F.mat)).trace := by rw [Matrix.mul_assoc]
  rw [htr, sub_self, smul_zero, Complex.zero_re]

lemma commExp_add_left (ρ : MState d) (F₁ F₂ G : HermitianMat d ℂ) :
    commExp ρ (F₁ + F₂) G = commExp ρ F₁ G + commExp ρ F₂ G := by
  simp [commExp, opSkew, sqrtCentered_add, opInner_add_left]

lemma commExp_sub_left (ρ : MState d) (F₁ F₂ G : HermitianMat d ℂ) :
    commExp ρ (F₁ - F₂) G = commExp ρ F₁ G - commExp ρ F₂ G := by
  simp [commExp, opSkew, sqrtCentered_sub, opInner_sub_left]

lemma commExp_smul_left (ρ : MState d) (r : ℝ) (F G : HermitianMat d ℂ) :
    commExp ρ (r • F) G = r * commExp ρ F G := by
  simp [commExp, opSkew, sqrtCentered_smul, opInner_smul_real_left]

/-- Generalized Schrödinger uncertainty relation (Eq. 14):
`σ_{FF} σ_{GG} ≥ σ_{FG}² + η_{FG}²`. -/
theorem generalized_schrodinger_ur (ρ : MState d) (F G : HermitianMat d ℂ) :
    cov ρ F G ^ 2 + commExp ρ F G ^ 2 ≤ cov ρ F F * cov ρ G G :=
  hs_complex_cauchy_schwarz (sqrtCentered ρ F) (sqrtCentered ρ G)

/-- Heisenberg-Robertson uncertainty relation (Eq. 15):
`ΔF ΔG ≥ |η_{FG}|`. -/
theorem heisenberg_robertson_ur (ρ : MState d) (F G : HermitianMat d ℂ) :
    |commExp ρ F G| ≤ stdDev ρ F * stdDev ρ G := by
  have h1 : commExp ρ F G ^ 2 ≤ (stdDev ρ F * stdDev ρ G) ^ 2 := by
    rw [mul_pow, stdDev_sq, stdDev_sq]
    have hs := generalized_schrodinger_ur ρ F G
    nlinarith [sq_nonneg (cov ρ F G)]
  have hnonneg : 0 ≤ stdDev ρ F * stdDev ρ G :=
    mul_nonneg (stdDev_nonneg ρ F) (stdDev_nonneg ρ G)
  have h2 := Real.sqrt_le_sqrt h1
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hnonneg] at h2

/-- Normalized covariance correlation coefficient `r_{FG} = σ_{FG} / (ΔF ΔG)` (Eq. 16). -/
def corrR (ρ : MState d) (F G : HermitianMat d ℂ) : ℝ :=
  cov ρ F G / (stdDev ρ F * stdDev ρ G)

/-- Normalized commutator correlation coefficient `c_{FG} = η_{FG} / (ΔF ΔG)` (Eq. 16). -/
def corrC (ρ : MState d) (F G : HermitianMat d ℂ) : ℝ :=
  commExp ρ F G / (stdDev ρ F * stdDev ρ G)

lemma corrR_comm (ρ : MState d) (F G : HermitianMat d ℂ) :
    corrR ρ F G = corrR ρ G F := by
  simp [corrR, cov_comm, mul_comm]

lemma corrC_antisymm (ρ : MState d) (F G : HermitianMat d ℂ) :
    corrC ρ F G = -corrC ρ G F := by
  rw [corrC, corrC, commExp_antisymm, mul_comm (stdDev ρ F), neg_div]

/-- Correlation form of the generalized Schrödinger inequality (Eq. 17):
`r_{FG}² + c_{FG}² ≤ 1`. -/
theorem corrR_sq_add_corrC_sq_le_one (ρ : MState d) (F G : HermitianMat d ℂ) :
    corrR ρ F G ^ 2 + corrC ρ F G ^ 2 ≤ 1 := by
  by_cases hdenom : stdDev ρ F * stdDev ρ G = 0
  · simp [corrR, corrC, hdenom]
  · have hpos : 0 < (stdDev ρ F * stdDev ρ G) ^ 2 := sq_pos_of_ne_zero hdenom
    have hs := generalized_schrodinger_ur ρ F G
    rw [← stdDev_sq ρ F, ← stdDev_sq ρ G, ← mul_pow] at hs
    rw [corrR, corrC, div_pow, div_pow, ← add_div]
    exact (div_le_one hpos).mpr hs

lemma abs_corrR_le_one (ρ : MState d) (F G : HermitianMat d ℂ) :
    |corrR ρ F G| ≤ 1 := by
  have h := corrR_sq_add_corrC_sq_le_one ρ F G
  have hsq : corrR ρ F G ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (corrC ρ F G)]
  simpa using Real.sqrt_le_sqrt hsq

lemma abs_corrC_le_one (ρ : MState d) (F G : HermitianMat d ℂ) :
    |corrC ρ F G| ≤ 1 := by
  have h := corrR_sq_add_corrC_sq_le_one ρ F G
  have hsq : corrC ρ F G ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_nonneg (corrR ρ F G)]
  simpa using Real.sqrt_le_sqrt hsq

/-- Sharpened Schrödinger chain (Eq. 18):
`c_{FG}² ≤ 1 / (1 + r_{FG}² / c_{FG}²) ≤ 1 - r_{FG}² ≤ 1` whenever `c_{FG} ≠ 0`. -/
theorem schrodinger_sharper_chain (ρ : MState d) (F G : HermitianMat d ℂ)
    (hc : corrC ρ F G ≠ 0) :
    corrC ρ F G ^ 2 ≤ 1 / (1 + corrR ρ F G ^ 2 / corrC ρ F G ^ 2) ∧
    1 / (1 + corrR ρ F G ^ 2 / corrC ρ F G ^ 2) ≤ 1 - corrR ρ F G ^ 2 ∧
    1 - corrR ρ F G ^ 2 ≤ 1 := by
  have hsum := corrR_sq_add_corrC_sq_le_one ρ F G
  have hc2 : 0 < corrC ρ F G ^ 2 := sq_pos_of_ne_zero hc
  have hden : 0 < corrC ρ F G ^ 2 + corrR ρ F G ^ 2 := by nlinarith [sq_nonneg (corrR ρ F G)]
  have hrew : 1 / (1 + corrR ρ F G ^ 2 / corrC ρ F G ^ 2) =
      corrC ρ F G ^ 2 / (corrC ρ F G ^ 2 + corrR ρ F G ^ 2) := by
    field_simp [hc2.ne', hden.ne']
  rw [hrew]
  refine ⟨?_, ?_, by nlinarith [sq_nonneg (corrR ρ F G)]⟩
  · rw [le_div_iff₀ hden]
    nlinarith
  · rw [div_le_iff₀ hden]
    nlinarith [sq_nonneg (corrR ρ F G)]

/-! ### Section 3: Dissipative Evolution Equation and Exact Rate Equations -/

/-- Non-Hermitian evolution operator `E(ρ) = ΔM / (2 k_B τ) + i H / ħ` (Eqs. 1–2). -/
def evolutionOp (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ) : Matrix d d ℂ :=
  ((1 / (2 * kB * tau) : ℝ) : ℂ) • (centered ρ M).mat +
    ((1 / hbar : ℝ) : ℂ) • (Complex.I • H.mat)

/-- Rate of change of the density operator `dρ/dt = ρ E(ρ) + E†(ρ) ρ` (Eq. 1). -/
def drhoDt (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ) : Matrix d d ℂ :=
  ρ.m * evolutionOp hbar kB tau ρ H M + (evolutionOp hbar kB tau ρ H M)ᴴ * ρ.m

/-- Commutator/anticommutator form of the dynamical equation (Eq. 2):
`dρ/dt = -(i/ħ)[H, ρ] + (1/(2 k_B τ)) {ΔM, ρ}`. -/
theorem drhoDt_eq_comm_anticomm (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ) :
    drhoDt hbar kB tau ρ H M =
      (-Complex.I / (hbar : ℂ)) • (H.mat * ρ.m - ρ.m * H.mat) +
      ((1 / (2 * kB * tau) : ℝ) : ℂ) • ((centered ρ M).mat * ρ.m + ρ.m * (centered ρ M).mat) := by
  have hE_adj : (evolutionOp hbar kB tau ρ H M)ᴴ =
      ((1 / (2 * kB * tau) : ℝ) : ℂ) • (centered ρ M).mat -
      ((1 / hbar : ℝ) : ℂ) • (Complex.I • H.mat) := by
    simp only [evolutionOp, Matrix.conjTranspose_add, Matrix.conjTranspose_smul,
      (centered ρ M).H.eq, H.H.eq, RCLike.star_def, Complex.conj_ofReal, Complex.conj_I,
      neg_smul, smul_neg, sub_eq_add_neg]
  rw [drhoDt, hE_adj, evolutionOp, Matrix.mul_add, Matrix.sub_mul]
  simp only [Matrix.mul_smul, Matrix.smul_mul, smul_smul, smul_add, smul_sub]
  have h1 : (((1 / hbar : ℝ) : ℂ) * Complex.I) = Complex.I / (hbar : ℂ) := by
    push_cast; ring
  have h2 : (-Complex.I / (hbar : ℂ)) = -(Complex.I / (hbar : ℂ)) := by ring
  rw [h1, h2, neg_smul, neg_smul, sub_eq_add_neg]
  abel

/-- Trace preservation (Eq. 8): `Tr(dρ/dt) = 0`. -/
theorem trace_drhoDt_eq_zero (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ) :
    (drhoDt hbar kB tau ρ H M).trace = 0 := by
  rw [drhoDt_eq_comm_anticomm, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_sub, Matrix.trace_add, Matrix.trace_mul_comm H.mat ρ.m, sub_self, smul_zero,
    zero_add, Matrix.trace_mul_comm (centered ρ M).mat ρ.m]
  have htr : (ρ.m * (centered ρ M).mat).trace = 0 := by
    have hre := expect_centered_zero ρ M
    have him : (ρ.m * (centered ρ M).mat).trace.im = 0 := by
      have hHerm : ((ρ.m * (centered ρ M).mat).trace) =
          (⟪ρ.M, centered ρ M⟫ : ℂ) := by
        change (ρ.M.mat * (centered ρ M).mat).trace = _
        exact (HermitianMat.inner_eq_trace_mul (A := ρ.M) (B := centered ρ M)).symm
      rw [hHerm, Complex.ofReal_im]
    apply Complex.ext
    · rw [← expect_eq_re_trace, hre, Complex.zero_re]
    · rw [him, Complex.zero_im]
  rw [htr, add_zero, smul_zero]

/-- Instantaneous rate of change of observable mean value `d⟨F⟩/dt = Re Tr(F dρ/dt)` (Eq. 7). -/
def obsRate (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ) : ℝ :=
  ((F.mat * drhoDt hbar kB tau ρ H M).trace).re

/-- Inner-product expression for the observable rate of change (Eq. 7):
`d⟨F⟩/dt = 2 (√ρ F | √ρ E(ρ))`. -/
theorem obsRate_eq_two_opInner (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ) :
    obsRate hbar kB tau ρ H M F =
      2 * opInner (ρ.M.sqrt.mat * F.mat) (ρ.M.sqrt.mat * evolutionOp hbar kB tau ρ H M) := by
  rw [obsRate, drhoDt, Matrix.mul_add, Matrix.trace_add, Complex.add_re]
  set E := evolutionOp hbar kB tau ρ H M
  have h1 : (F.mat * (ρ.m * E)).trace = opInnerC (ρ.M.sqrt.mat * F.mat) (ρ.M.sqrt.mat * E) := by
    rw [opInnerC, Matrix.conjTranspose_mul, F.H.eq, ρ.M.sqrt.H.eq]
    calc
      (F.mat * (ρ.m * E)).trace = (F.mat * (ρ.M.sqrt.mat * ρ.M.sqrt.mat * E)).trace := by
        rw [HermitianMat.sqrt_sq ρ.nonneg]; rfl
      _ = (F.mat * ρ.M.sqrt.mat * (ρ.M.sqrt.mat * E)).trace := by simp only [Matrix.mul_assoc]
  have h2 : (F.mat * (Eᴴ * ρ.m)).trace = opInnerC (ρ.M.sqrt.mat * E) (ρ.M.sqrt.mat * F.mat) := by
    rw [opInnerC, Matrix.conjTranspose_mul, ρ.M.sqrt.H.eq]
    calc
      (F.mat * (Eᴴ * ρ.m)).trace = ((Eᴴ * ρ.m) * F.mat).trace := Matrix.trace_mul_comm _ _
      _ = (Eᴴ * (ρ.M.sqrt.mat * ρ.M.sqrt.mat) * F.mat).trace := by
        rw [HermitianMat.sqrt_sq ρ.nonneg]; rfl
      _ = (Eᴴ * ρ.M.sqrt.mat * (ρ.M.sqrt.mat * F.mat)).trace := by simp only [Matrix.mul_assoc]
  rw [h1, h2]
  change opInner (ρ.M.sqrt.mat * F.mat) (ρ.M.sqrt.mat * E) +
    opInner (ρ.M.sqrt.mat * E) (ρ.M.sqrt.mat * F.mat) =
    2 * opInner (ρ.M.sqrt.mat * F.mat) (ρ.M.sqrt.mat * E)
  rw [opInner_comm (ρ.M.sqrt.mat * E)]
  ring

/-- Fundamental rate equation (Eq. 13):
`d⟨F⟩/dt = η_{FH} / (ħ/2) + σ_{FM} / (k_B τ)`. -/
theorem obsRate_eq_eta_sigma (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ) :
    obsRate hbar kB tau ρ H M F =
      commExp ρ F H / (hbar / 2) + cov ρ F M / (kB * tau) := by
  have hshift : obsRate hbar kB tau ρ H M F =
      2 * opInner (sqrtCentered ρ F) (ρ.M.sqrt.mat * evolutionOp hbar kB tau ρ H M) := by
    rw [obsRate_eq_two_opInner]
    have hdiff : ρ.M.sqrt.mat * F.mat =
        sqrtCentered ρ F + (expect ρ F) • ρ.M.sqrt.mat := by
      simp only [sqrtCentered, centered, HermitianMat.mat_sub, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_add_cancel]
    rw [hdiff, opInner_add_left, opInner_smul_real_left]
    have hzero : opInner ρ.M.sqrt.mat (ρ.M.sqrt.mat * evolutionOp hbar kB tau ρ H M) = 0 := by
      have htr := trace_drhoDt_eq_zero hbar kB tau ρ H M
      have h1 := obsRate_eq_two_opInner hbar kB tau ρ H M (1 : HermitianMat d ℂ)
      rw [obsRate, HermitianMat.mat_one, Matrix.one_mul, htr, Complex.zero_re, Matrix.mul_one] at h1
      linarith
    rw [hzero, mul_zero, add_zero]
  rw [hshift, evolutionOp, Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul,
    opInner_add_right, opInner_smul_ofReal_right, opInner_smul_ofReal_right]
  have hM : opInner (sqrtCentered ρ F) (ρ.M.sqrt.mat * (centered ρ M).mat) = cov ρ F M := rfl
  have hH : opInner (sqrtCentered ρ F) (ρ.M.sqrt.mat * (Complex.I • H.mat)) = commExp ρ F H := by
    rw [Matrix.mul_smul]
    have hHsplit : ρ.M.sqrt.mat * H.mat =
        sqrtCentered ρ H + (expect ρ H) • ρ.M.sqrt.mat := by
      simp only [sqrtCentered, centered, HermitianMat.mat_sub, HermitianMat.mat_smul,
        HermitianMat.mat_one, Matrix.mul_sub, Matrix.mul_smul, Matrix.mul_one, sub_add_cancel]
    rw [hHsplit, smul_add, opInner_add_right]
    have hIzero : opInner (sqrtCentered ρ F) (Complex.I • (expect ρ H) • ρ.M.sqrt.mat) = 0 := by
      rw [smul_comm, opInner_smul_real_right]
      have hsk : opSkew (sqrtCentered ρ F) ρ.M.sqrt.mat = 0 := by
        rw [opSkew_eq_neg_im, opInnerC, sqrtCentered, Matrix.conjTranspose_mul,
          (centered ρ F).H.eq, ρ.M.sqrt.H.eq]
        have hmat : ((centered ρ F).mat * ρ.M.sqrt.mat * ρ.M.sqrt.mat).trace =
            ((centered ρ F).mat * ρ.m).trace := by
          rw [Matrix.mul_assoc, HermitianMat.sqrt_sq ρ.nonneg]; rfl
        rw [hmat, Matrix.trace_mul_comm]
        have hHerm : (ρ.m * (centered ρ F).mat).trace = (⟪ρ.M, centered ρ F⟫ : ℂ) := by
          change (ρ.M.mat * (centered ρ F).mat).trace = _
          exact (HermitianMat.inner_eq_trace_mul (A := ρ.M) (B := centered ρ F)).symm
        rw [hHerm, Complex.ofReal_im, neg_zero]
      change expect ρ H * opSkew (sqrtCentered ρ F) ρ.M.sqrt.mat = 0
      rw [hsk, mul_zero]
    rw [hIzero, add_zero]
    rfl
  rw [hM, hH]
  ring

/-- Characteristic time of change of observable `F`: `τ_F = ΔF / |d⟨F⟩/dt|` (Eq. 19). -/
def charTime (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ) : ℝ :=
  stdDev ρ F / |obsRate hbar kB tau ρ H M F|

/-- Dimensionless dissipation-to-unitary ratio `a_τ = ħ ΔM / (2 k_B τ ΔH)` (Eq. 20). -/
def dimlessRatio (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ) : ℝ :=
  hbar * stdDev ρ M / (2 * kB * tau * stdDev ρ H)

/-- Correlation form of the observable rate equation (Eq. 21):
`d⟨F⟩/dt = (2 ΔF ΔH / ħ) (c_{FH} + a_τ r_{FM})`. -/
theorem obsRate_eq_corr (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ)
    (hh : hbar ≠ 0) (hkB : kB ≠ 0) (htau : tau ≠ 0)
    (hF : stdDev ρ F ≠ 0) (hH : stdDev ρ H ≠ 0) :
    obsRate hbar kB tau ρ H M F =
      (2 * stdDev ρ F * stdDev ρ H / hbar) *
        (corrC ρ F H + dimlessRatio hbar kB tau ρ H M * corrR ρ F M) := by
  rw [obsRate_eq_eta_sigma, corrC, corrR, dimlessRatio]
  by_cases hM : stdDev ρ M = 0
  · have hcovM : cov ρ M M = 0 := by rw [← stdDev_sq, hM, zero_pow two_ne_zero]
    have hM0 : sqrtCentered ρ M = 0 := (opInner_self_eq_zero_iff _).mp hcovM
    have hFM0 : cov ρ F M = 0 := by simp [cov, hM0, opInner, opInnerC]
    rw [hM, hFM0]
    field_simp [hh, hF, hH]
  · field_simp [hh, hkB, htau, hF, hH, hM]

/-- General exact time-energy uncertainty relation (Eq. 22):
`(ħ/2) / (τ_F ΔH) = |c_{FH} + a_τ r_{FM}|`. -/
theorem exact_time_energy_ur (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ)
    (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hF : 0 < stdDev ρ F) (hH : 0 < stdDev ρ H) :
    (hbar / 2) / (charTime hbar kB tau ρ H M F * stdDev ρ H) =
      |corrC ρ F H + dimlessRatio hbar kB tau ρ H M * corrR ρ F M| := by
  rw [charTime, obsRate_eq_corr hbar kB tau ρ H M F hh.ne' hkB.ne' htau.ne' hF.ne' hH.ne',
    abs_mul, abs_of_pos (by positivity)]
  by_cases hzero : |corrC ρ F H + dimlessRatio hbar kB tau ρ H M * corrR ρ F M| = 0
  · simp [hzero]
  · field_simp [hh.ne', hF.ne', hH.ne', hzero]

/-- Purely unitary sharpened time-energy uncertainty chain (Eq. 23):
when `M = 0` (no dissipation), `(ħ/2)² / (τ_F² σ_{HH}) = c_{FH}² ≤ 1/(1 + r_{FH}²/c_{FH}²) ≤ 1 - r_{FH}² ≤ 1`. -/
theorem unitary_sharper_time_energy_ur (hbar kB tau : ℝ) (ρ : MState d) (H F : HermitianMat d ℂ)
    (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hF : 0 < stdDev ρ F) (hH : 0 < stdDev ρ H) (hc : corrC ρ F H ≠ 0) :
    (hbar / 2) ^ 2 / (charTime hbar kB tau ρ H 0 F ^ 2 * cov ρ H H) = corrC ρ F H ^ 2 ∧
    corrC ρ F H ^ 2 ≤ 1 / (1 + corrR ρ F H ^ 2 / corrC ρ F H ^ 2) ∧
    1 / (1 + corrR ρ F H ^ 2 / corrC ρ F H ^ 2) ≤ 1 - corrR ρ F H ^ 2 ∧
    1 - corrR ρ F H ^ 2 ≤ 1 := by
  have hM0 : stdDev ρ 0 = 0 := by
    simp [stdDev, cov, sqrtCentered, centered, expect, opInner, opInnerC]
  have ha0 : dimlessRatio hbar kB tau ρ H 0 = 0 := by
    simp [dimlessRatio, hM0]
  have hex := exact_time_energy_ur hbar kB tau ρ H 0 F hh hkB htau hF hH
  rw [ha0, zero_mul, add_zero] at hex
  have heq : (hbar / 2) ^ 2 / (charTime hbar kB tau ρ H 0 F ^ 2 * cov ρ H H) =
      corrC ρ F H ^ 2 := by
    rw [← stdDev_sq ρ H, ← mul_pow, ← div_pow, hex, sq_abs]
  exact ⟨heq, schrodinger_sharper_chain ρ F H hc⟩

/-- Dissipative uncertainty relations for an observable `A` commuting with `H` (Eqs. 24–26):
`(ħ/2)/(τ_A ΔH) = a_τ |r_{AM}| ≤ a_τ` and `(k_B τ)/(τ_A ΔM) = |r_{AM}| ≤ 1`. -/
theorem commuting_obs_ur (hbar kB tau : ℝ) (ρ : MState d) (H M A : HermitianMat d ℂ)
    (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hA : 0 < stdDev ρ A) (hH : 0 < stdDev ρ H) (hM : 0 < stdDev ρ M)
    (hcomm : Commute A.mat H.mat) :
    (hbar / 2) / (charTime hbar kB tau ρ H M A * stdDev ρ H) =
      dimlessRatio hbar kB tau ρ H M * |corrR ρ A M| ∧
    dimlessRatio hbar kB tau ρ H M * |corrR ρ A M| ≤ dimlessRatio hbar kB tau ρ H M ∧
    (kB * tau) / (charTime hbar kB tau ρ H M A * stdDev ρ M) = |corrR ρ A M| ∧
    |corrR ρ A M| ≤ 1 := by
  have hc0 : corrC ρ A H = 0 := by
    simp [corrC, commExp_eq_zero_of_commute ρ hcomm]
  have ha_nonneg : 0 ≤ dimlessRatio hbar kB tau ρ H M := by
    unfold dimlessRatio; positivity
  have hex := exact_time_energy_ur hbar kB tau ρ H M A hh hkB htau hA hH
  rw [hc0, zero_add, abs_mul, abs_of_nonneg ha_nonneg] at hex
  have hr1 : |corrR ρ A M| ≤ 1 := abs_corrR_le_one ρ A M
  have h25 : (kB * tau) / (charTime hbar kB tau ρ H M A * stdDev ρ M) = |corrR ρ A M| := by
    have hrate : obsRate hbar kB tau ρ H M A = cov ρ A M / (kB * tau) := by
      rw [obsRate_eq_eta_sigma, commExp_eq_zero_of_commute ρ hcomm, zero_div, zero_add]
    rw [charTime, hrate, abs_div, abs_of_pos (mul_pos hkB htau), corrR, abs_div,
      abs_of_pos (mul_pos hA hM)]
    by_cases hcov0 : |cov ρ A M| = 0
    · simp [hcov0]
    · field_simp [hkB.ne', htau.ne', hA.ne', hM.ne', hcov0]
  refine ⟨hex, ?_, h25, hr1⟩
  nlinarith

/-! ### Section 4: Shortest Characteristic Times and Sharpest Combined Bounds -/

/-- Unit-norm operator vector `F̃_ρ = √ρ ΔF / ΔF` (Eq. 39). -/
def unitVec (ρ : MState d) (F : HermitianMat d ℂ) : Matrix d d ℂ :=
  ((1 / stdDev ρ F : ℝ) : ℂ) • sqrtCentered ρ F

lemma opInner_unitVec_self (ρ : MState d) (F : HermitianMat d ℂ) (hF : stdDev ρ F ≠ 0) :
    opInner (unitVec ρ F) (unitVec ρ F) = 1 := by
  rw [unitVec, opInner_smul_ofReal_left, opInner_smul_ofReal_right]
  change (1 / stdDev ρ F) * ((1 / stdDev ρ F) * cov ρ F F) = 1
  rw [← stdDev_sq]
  field_simp [hF]

/-- Purely unitary shortest characteristic time `τ_U = ħ / (2 ΔH)` (Eq. 47). -/
def tauU (hbar : ℝ) (ρ : MState d) (H : HermitianMat d ℂ) : ℝ :=
  hbar / (2 * stdDev ρ H)

/-- Purely dissipative shortest characteristic time `τ_D = k_B τ / ΔM` (Eq. 49). -/
def tauD (kB tau : ℝ) (ρ : MState d) (M : HermitianMat d ℂ) : ℝ :=
  kB * tau / stdDev ρ M

/-- Combined unitary-dissipative evolution vector
`C = i (√ρ ΔH) / (ħ/2) + (√ρ ΔM) / (k_B τ)` (Eqs. 41, 54). -/
def evolutionVec (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ) : Matrix d d ℂ :=
  ((1 / (hbar / 2) : ℝ) : ℂ) • (Complex.I • sqrtCentered ρ H) +
    ((1 / (kB * tau) : ℝ) : ℂ) • sqrtCentered ρ M

/-- Shortest combined unitary-dissipative characteristic time `τ_UD = 1 / √(C | C)` (Eq. 45). -/
def tauUD (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ) : ℝ :=
  1 / Real.sqrt (opInner (evolutionVec hbar kB tau ρ H M) (evolutionVec hbar kB tau ρ H M))

lemma dimlessRatio_eq_tauU_div_tauD (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ)
    (hkB : kB ≠ 0) (htau : tau ≠ 0) (hH : stdDev ρ H ≠ 0) (hM : stdDev ρ M ≠ 0) :
    dimlessRatio hbar kB tau ρ H M = tauU hbar ρ H / tauD kB tau ρ M := by
  rw [dimlessRatio, tauU, tauD]
  field_simp [hkB, htau, hH, hM]

/-- Projection representation of `d⟨F⟩/dt` along `C` (Eq. 40):
`d⟨F⟩/dt = (√ρ ΔF | C)`. -/
theorem obsRate_eq_opInner_evolutionVec (hbar kB tau : ℝ) (ρ : MState d)
    (H M F : HermitianMat d ℂ) :
    obsRate hbar kB tau ρ H M F =
      opInner (sqrtCentered ρ F) (evolutionVec hbar kB tau ρ H M) := by
  rw [obsRate_eq_eta_sigma, evolutionVec, opInner_add_right, opInner_smul_ofReal_right,
    opInner_smul_ofReal_right]
  change commExp ρ F H / (hbar / 2) + cov ρ F M / (kB * tau) =
    1 / (hbar / 2) * commExp ρ F H + 1 / (kB * tau) * cov ρ F M
  ring

/-- Squared norm of the combined evolution vector `C` (Eq. 46):
`(C | C) = σ_{HH}/(ħ/2)² + σ_{MM}/(k_B τ)² + 2 η_{MH}/((ħ/2)(k_B τ))`. -/
theorem opInner_evolutionVec_self (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ) :
    opInner (evolutionVec hbar kB tau ρ H M) (evolutionVec hbar kB tau ρ H M) =
      cov ρ H H / (hbar / 2) ^ 2 + cov ρ M M / (kB * tau) ^ 2 +
        2 * commExp ρ M H / ((hbar / 2) * (kB * tau)) := by
  rw [evolutionVec, opInner_add_left, opInner_add_right, opInner_add_right,
    opInner_smul_ofReal_left, opInner_smul_ofReal_right, opInner_smul_ofReal_left,
    opInner_smul_ofReal_right, opInner_smul_ofReal_left, opInner_smul_ofReal_right,
    opInner_smul_ofReal_left, opInner_smul_ofReal_right, opInner_I_both]
  have hcross1 : opInner (Complex.I • sqrtCentered ρ H) (sqrtCentered ρ M) = commExp ρ M H := by
    rw [opInner_comm]; rfl
  have hcross2 : opInner (sqrtCentered ρ M) (Complex.I • sqrtCentered ρ H) = commExp ρ M H := rfl
  rw [hcross1, hcross2]
  change 1 / (hbar / 2) * (1 / (hbar / 2) * cov ρ H H) +
      1 / (hbar / 2) * (1 / (kB * tau) * commExp ρ M H) +
      (1 / (kB * tau) * (1 / (hbar / 2) * commExp ρ M H) +
        1 / (kB * tau) * (1 / (kB * tau) * cov ρ M M)) = _
  ring

/-- Squared norm of `C` factored in terms of `a_τ` and `c_{MH}` (Eq. 46). -/
theorem opInner_evolutionVec_self_eq_factor (hbar kB tau : ℝ) (ρ : MState d)
    (H M : HermitianMat d ℂ) (hh : hbar ≠ 0) (hkB : kB ≠ 0) (htau : tau ≠ 0)
    (hH : stdDev ρ H ≠ 0) :
    opInner (evolutionVec hbar kB tau ρ H M) (evolutionVec hbar kB tau ρ H M) =
      (cov ρ H H / (hbar / 2) ^ 2) *
        (1 + dimlessRatio hbar kB tau ρ H M ^ 2 +
          2 * dimlessRatio hbar kB tau ρ H M * corrC ρ M H) := by
  rw [opInner_evolutionVec_self, dimlessRatio, corrC]
  by_cases hM : stdDev ρ M = 0
  · have hcovM : cov ρ M M = 0 := by rw [← stdDev_sq, hM, zero_pow two_ne_zero]
    have hM0 : sqrtCentered ρ M = 0 := (opInner_self_eq_zero_iff _).mp hcovM
    have hMH0 : commExp ρ M H = 0 := by simp [commExp, opSkew, hM0, opInner, opInnerC]
    rw [hM, hcovM, hMH0]
    field_simp [hh, hH]
    ring
  · rw [← stdDev_sq ρ H, ← stdDev_sq ρ M]
    field_simp [hh, hkB, htau, hH, hM]

/-- Upper bound on the rate of change of any observable `F` (Eq. 29):
`(d⟨F⟩/dt)² ≤ σ_{FF} (C | C)` and `|d⟨F⟩/dt| ≤ ΔF √(C | C)`. -/
theorem obsRate_sq_le (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ) :
    obsRate hbar kB tau ρ H M F ^ 2 ≤
      cov ρ F F * opInner (evolutionVec hbar kB tau ρ H M) (evolutionVec hbar kB tau ρ H M) := by
  rw [obsRate_eq_opInner_evolutionVec]
  exact hs_real_cauchy_schwarz (sqrtCentered ρ F) (evolutionVec hbar kB tau ρ H M)

theorem abs_obsRate_le (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ) :
    |obsRate hbar kB tau ρ H M F| ≤
      stdDev ρ F * Real.sqrt (opInner (evolutionVec hbar kB tau ρ H M)
        (evolutionVec hbar kB tau ρ H M)) := by
  have h1 := Real.sqrt_le_sqrt (obsRate_sq_le hbar kB tau ρ H M F)
  rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (cov_self_nonneg ρ F)] at h1

/-- Universal lower bound on all characteristic times (Eq. 44): `τ_UD ≤ τ_F`. -/
theorem tauUD_le_charTime (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ)
    (hrate : obsRate hbar kB tau ρ H M F ≠ 0) :
    tauUD hbar kB tau ρ H M ≤ charTime hbar kB tau ρ H M F := by
  have hsq := obsRate_sq_le hbar kB tau ρ H M F
  have hrpos : 0 < |obsRate hbar kB tau ρ H M F| := abs_pos.mpr hrate
  have hCpos : 0 < opInner (evolutionVec hbar kB tau ρ H M) (evolutionVec hbar kB tau ρ H M) := by
    have hpos : 0 < obsRate hbar kB tau ρ H M F ^ 2 := sq_pos_of_ne_zero hrate
    by_contra hle
    push Not at hle
    have h0 : opInner (evolutionVec hbar kB tau ρ H M) (evolutionVec hbar kB tau ρ H M) = 0 :=
      le_antisymm hle (opInner_self_nonneg _)
    rw [h0, mul_zero] at hsq
    linarith
  have hsqrtC : 0 < Real.sqrt (opInner (evolutionVec hbar kB tau ρ H M)
      (evolutionVec hbar kB tau ρ H M)) := Real.sqrt_pos.mpr hCpos
  rw [tauUD, charTime, div_le_div_iff₀ hsqrtC hrpos, one_mul]
  exact abs_obsRate_le hbar kB tau ρ H M F

/-- Sharpest general time-energy uncertainty relation (Eq. 27):
`(ħ/2)² / (τ_F² σ_{HH}) ≤ 1 + a_τ² + 2 a_τ c_{MH}`. -/
theorem sharpest_time_energy_ur_eq27 (hbar kB tau : ℝ) (ρ : MState d)
    (H M F : HermitianMat d ℂ) (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hH : 0 < stdDev ρ H) :
    (hbar / 2) ^ 2 / (charTime hbar kB tau ρ H M F ^ 2 * cov ρ H H) ≤
      1 + dimlessRatio hbar kB tau ρ H M ^ 2 +
        2 * dimlessRatio hbar kB tau ρ H M * corrC ρ M H := by
  have hC_eq := opInner_evolutionVec_self_eq_factor hbar kB tau ρ H M
    hh.ne' hkB.ne' htau.ne' hH.ne'
  have hfac_nonneg : 0 ≤ 1 + dimlessRatio hbar kB tau ρ H M ^ 2 +
      2 * dimlessRatio hbar kB tau ρ H M * corrC ρ M H := by
    have hC0 := opInner_self_nonneg (evolutionVec hbar kB tau ρ H M)
    rw [hC_eq] at hC0
    have hH2 : 0 < cov ρ H H / (hbar / 2) ^ 2 := by
      rw [← stdDev_sq]; positivity
    nlinarith
  by_cases hrate : obsRate hbar kB tau ρ H M F = 0
  · simp [charTime, hrate, hfac_nonneg]
  · by_cases hF : stdDev ρ F = 0
    · simp [charTime, hF, hfac_nonneg]
    · have hFpos : 0 < stdDev ρ F := lt_of_le_of_ne (stdDev_nonneg ρ F) (Ne.symm hF)
      have hcovF : 0 < cov ρ F F := by rw [← stdDev_sq]; positivity
      have hcovH : 0 < cov ρ H H := by rw [← stdDev_sq]; positivity
      have hsq := obsRate_sq_le hbar kB tau ρ H M F
      rw [hC_eq] at hsq
      have htauF_sq : charTime hbar kB tau ρ H M F ^ 2 =
          cov ρ F F / obsRate hbar kB tau ρ H M F ^ 2 := by
        rw [charTime, div_pow, stdDev_sq, sq_abs]
      rw [htauF_sq]
      have hrew : (hbar / 2) ^ 2 / (cov ρ F F / obsRate hbar kB tau ρ H M F ^ 2 * cov ρ H H) =
          obsRate hbar kB tau ρ H M F ^ 2 / (cov ρ F F * (cov ρ H H / (hbar / 2) ^ 2)) := by
        field_simp [hh.ne', hcovF.ne', hcovH.ne', hrate]
      rw [hrew, div_le_iff₀ (by positivity)]
      linarith

/-- Sharpest general time-energy uncertainty relation, additive form (Eq. 28):
`τ_F² σ_{HH} / (ħ/2)² + τ_F² σ_{MM} / (k_B τ)² + τ_F² (2 η_{MH}) / ((ħ/2)(k_B τ)) ≥ 1`. -/
theorem sharpest_time_energy_ur_eq28 (hbar kB tau : ℝ) (ρ : MState d)
    (H M F : HermitianMat d ℂ) (hrate : obsRate hbar kB tau ρ H M F ≠ 0) :
    1 ≤ charTime hbar kB tau ρ H M F ^ 2 *
        (cov ρ H H / (hbar / 2) ^ 2 + cov ρ M M / (kB * tau) ^ 2 +
          2 * commExp ρ M H / ((hbar / 2) * (kB * tau))) := by
  rw [← opInner_evolutionVec_self]
  have htauF_sq : charTime hbar kB tau ρ H M F ^ 2 =
      cov ρ F F / obsRate hbar kB tau ρ H M F ^ 2 := by
    rw [charTime, div_pow, stdDev_sq, sq_abs]
  rw [htauF_sq, div_mul_eq_mul_div, one_le_div (sq_pos_of_ne_zero hrate)]
  exact obsRate_sq_le hbar kB tau ρ H M F

/-- General (coarser) dissipative time-energy uncertainty relation (Eq. 30):
`(ħ/2)² / (τ_F² σ_{HH}) ≤ (1 + a_τ)²`. -/
theorem general_time_energy_ur_eq30 (hbar kB tau : ℝ) (ρ : MState d)
    (H M F : HermitianMat d ℂ) (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hH : 0 < stdDev ρ H) :
    (hbar / 2) ^ 2 / (charTime hbar kB tau ρ H M F ^ 2 * cov ρ H H) ≤
      (1 + dimlessRatio hbar kB tau ρ H M) ^ 2 := by
  have h27 := sharpest_time_energy_ur_eq27 hbar kB tau ρ H M F hh hkB htau hH
  have hc1 : corrC ρ M H ≤ 1 := (abs_le.mp (abs_corrC_le_one ρ M H)).2
  have ha0 : 0 ≤ dimlessRatio hbar kB tau ρ H M :=
    div_nonneg (mul_nonneg hh.le (stdDev_nonneg ρ M)) (by positivity)
  nlinarith

/-- Orthogonal unitary/dissipative time-energy uncertainty relation (Eq. 31):
when `η_{MH} = 0` (`c_{MH} = 0`), `(ħ/2)² / (τ_F² σ_{HH}) ≤ 1 + a_τ²`. -/
theorem orthogonal_time_energy_ur_eq31 (hbar kB tau : ℝ) (ρ : MState d)
    (H M F : HermitianMat d ℂ) (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hH : 0 < stdDev ρ H) (horth : commExp ρ M H = 0) :
    (hbar / 2) ^ 2 / (charTime hbar kB tau ρ H M F ^ 2 * cov ρ H H) ≤
      1 + dimlessRatio hbar kB tau ρ H M ^ 2 := by
  have h27 := sharpest_time_energy_ur_eq27 hbar kB tau ρ H M F hh hkB htau hH
  have hc0 : corrC ρ M H = 0 := by simp [corrC, horth]
  rw [hc0, mul_zero, add_zero] at h27
  exact h27

/-- Factor-`√2` lower bound under condition (26) (`a_τ ≤ 1`) and `c_{MH} = 0` (remark after Eq. 31):
`τ_F ΔH ≥ ħ / (2 √2)`. -/
theorem orthogonal_time_energy_sqrt2_bound (hbar kB tau : ℝ) (ρ : MState d)
    (H M F : HermitianMat d ℂ) (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hH : 0 < stdDev ρ H) (hF : 0 < stdDev ρ F) (hrate : obsRate hbar kB tau ρ H M F ≠ 0)
    (horth : commExp ρ M H = 0) (ha : dimlessRatio hbar kB tau ρ H M ≤ 1) :
    hbar / (2 * Real.sqrt 2) ≤ charTime hbar kB tau ρ H M F * stdDev ρ H := by
  have h31 := orthogonal_time_energy_ur_eq31 hbar kB tau ρ H M F hh hkB htau hH horth
  have ha0 : 0 ≤ dimlessRatio hbar kB tau ρ H M :=
    div_nonneg (mul_nonneg hh.le (stdDev_nonneg ρ M)) (by positivity)
  have hle2 : (hbar / 2) ^ 2 / (charTime hbar kB tau ρ H M F ^ 2 * cov ρ H H) ≤ 2 := by
    nlinarith
  have htauF_pos : 0 < charTime hbar kB tau ρ H M F :=
    div_pos hF (abs_pos.mpr hrate)
  have hprod_pos : 0 < charTime hbar kB tau ρ H M F * stdDev ρ H := mul_pos htauF_pos hH
  rw [← stdDev_sq ρ H, ← mul_pow, div_le_iff₀ (sq_pos_of_pos hprod_pos)] at hle2
  have hsq : (hbar / (2 * Real.sqrt 2)) ^ 2 ≤ (charTime hbar kB tau ρ H M F * stdDev ρ H) ^ 2 := by
    rw [div_pow, mul_pow, Real.sq_sqrt (by norm_num)]
    linarith
  have hs := Real.sqrt_le_sqrt hsq
  rwa [Real.sqrt_sq (by positivity), Real.sqrt_sq hprod_pos.le] at hs

/-- Purely unitary Mandelstam-Tamm bound (Eq. 48): when `M = 0`, `τ_U ≤ τ_F`. -/
theorem purely_unitary_tauU_le_charTime (hbar kB tau : ℝ) (ρ : MState d)
    (H F : HermitianMat d ℂ) (hh : 0 < hbar) (hH : 0 < stdDev ρ H)
    (hrate : obsRate hbar kB tau ρ H 0 F ≠ 0) :
    tauU hbar ρ H ≤ charTime hbar kB tau ρ H 0 F := by
  have hM0 : sqrtCentered ρ 0 = 0 := by
    simp [sqrtCentered, centered, expect]
  have hC : opInner (evolutionVec hbar kB tau ρ H 0) (evolutionVec hbar kB tau ρ H 0) =
      (stdDev ρ H / (hbar / 2)) ^ 2 := by
    rw [opInner_evolutionVec_self]
    have hcov0 : cov ρ 0 0 = 0 := by simp [cov, hM0, opInner, opInnerC]
    have hcomm0 : commExp ρ 0 H = 0 := by simp [commExp, opSkew, hM0, opInner, opInnerC]
    rw [hcov0, hcomm0, zero_div, mul_zero, zero_div, add_zero, add_zero, ← stdDev_sq ρ H]
    ring
  have htau : tauUD hbar kB tau ρ H 0 = tauU hbar ρ H := by
    rw [tauUD, hC, Real.sqrt_sq (by positivity), tauU]
    field_simp [hh.ne', hH.ne']
  rw [← htau]
  exact tauUD_le_charTime hbar kB tau ρ H 0 F hrate

/-- Purely dissipative shortest-time bound (Eq. 50): when `[ρ, H] = 0`, `τ_D ≤ τ_F`. -/
theorem purely_dissipative_tauD_le_charTime (hbar kB tau : ℝ) (ρ : MState d)
    (H M F : HermitianMat d ℂ) (hkB : 0 < kB) (htau : 0 < tau) (hM : 0 < stdDev ρ M)
    (hcomm : Commute ρ.m H.mat) (hrate : obsRate hbar kB tau ρ H M F ≠ 0) :
    tauD kB tau ρ M ≤ charTime hbar kB tau ρ H M F := by
  have hFH0 : commExp ρ F H = 0 := by
    rw [commExp_antisymm, commExp_eq_zero_of_commute_state_left ρ hcomm, neg_zero]
  have hrate_eq : obsRate hbar kB tau ρ H M F = cov ρ F M / (kB * tau) := by
    rw [obsRate_eq_eta_sigma, hFH0, zero_div, zero_add]
  have hcs : |cov ρ F M| ≤ stdDev ρ F * stdDev ρ M := by
    have h1 := Real.sqrt_le_sqrt (hs_real_cauchy_schwarz (sqrtCentered ρ F) (sqrtCentered ρ M))
    change Real.sqrt (cov ρ F M ^ 2) ≤ Real.sqrt (cov ρ F F * cov ρ M M) at h1
    rwa [Real.sqrt_sq_eq_abs, Real.sqrt_mul (cov_self_nonneg ρ F)] at h1
  rw [tauD, charTime, hrate_eq, abs_div, abs_of_pos (mul_pos hkB htau)]
  have hcov_ne : |cov ρ F M| ≠ 0 := by
    intro h0
    apply hrate
    rw [hrate_eq, abs_eq_zero.mp h0, zero_div]
  have hcov_pos : 0 < |cov ρ F M| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm hcov_ne)
  rw [div_div_eq_mul_div, div_le_div_iff₀ hM hcov_pos]
  nlinarith [mul_pos hkB htau]

/-- Unified inverse-squared characteristic time chain (Eq. 52):
`1/τ_F² = (c_{FH}/τ_U + r_{FM}/τ_D)² ≤ 1/τ_UD² = 1/τ_U² + 1/τ_D² + 2 c_{MH}/(τ_U τ_D) ≤ (1/τ_U + 1/τ_D)²`. -/
theorem inv_charTime_sq_chain (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ)
    (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hF : 0 < stdDev ρ F) (hH : 0 < stdDev ρ H) (hM : 0 < stdDev ρ M) :
    1 / charTime hbar kB tau ρ H M F ^ 2 =
      (corrC ρ F H / tauU hbar ρ H + corrR ρ F M / tauD kB tau ρ M) ^ 2 ∧
    (corrC ρ F H / tauU hbar ρ H + corrR ρ F M / tauD kB tau ρ M) ^ 2 ≤
      1 / tauUD hbar kB tau ρ H M ^ 2 ∧
    1 / tauUD hbar kB tau ρ H M ^ 2 =
      1 / tauU hbar ρ H ^ 2 + 1 / tauD kB tau ρ M ^ 2 +
        2 * corrC ρ M H / (tauU hbar ρ H * tauD kB tau ρ M) ∧
    1 / tauU hbar ρ H ^ 2 + 1 / tauD kB tau ρ M ^ 2 +
        2 * corrC ρ M H / (tauU hbar ρ H * tauD kB tau ρ M) ≤
      (1 / tauU hbar ρ H + 1 / tauD kB tau ρ M) ^ 2 := by
  have hrate_eq : obsRate hbar kB tau ρ H M F =
      stdDev ρ F * (corrC ρ F H / tauU hbar ρ H + corrR ρ F M / tauD kB tau ρ M) := by
    rw [obsRate_eq_eta_sigma, corrC, corrR, tauU, tauD]
    field_simp [hh.ne', hkB.ne', htau.ne', hF.ne', hH.ne', hM.ne']
  have h1 : 1 / charTime hbar kB tau ρ H M F ^ 2 =
      (corrC ρ F H / tauU hbar ρ H + corrR ρ F M / tauD kB tau ρ M) ^ 2 := by
    rw [charTime, hrate_eq, abs_mul, abs_of_pos hF, div_pow, mul_pow, sq_abs]
    field_simp [hF.ne']
  have hC_eq : 1 / tauUD hbar kB tau ρ H M ^ 2 =
      opInner (evolutionVec hbar kB tau ρ H M) (evolutionVec hbar kB tau ρ H M) := by
    rw [tauUD, div_pow, one_pow, Real.sq_sqrt (opInner_self_nonneg _), one_div_one_div]
  have h3 : 1 / tauUD hbar kB tau ρ H M ^ 2 =
      1 / tauU hbar ρ H ^ 2 + 1 / tauD kB tau ρ M ^ 2 +
        2 * corrC ρ M H / (tauU hbar ρ H * tauD kB tau ρ M) := by
    rw [hC_eq, opInner_evolutionVec_self, tauU, tauD, corrC, ← stdDev_sq ρ H, ← stdDev_sq ρ M]
    field_simp [hh.ne', hkB.ne', htau.ne', hH.ne', hM.ne']
  have h2 : (corrC ρ F H / tauU hbar ρ H + corrR ρ F M / tauD kB tau ρ M) ^ 2 ≤
      1 / tauUD hbar kB tau ρ H M ^ 2 := by
    rw [← h1, hC_eq]
    have hsq := obsRate_sq_le hbar kB tau ρ H M F
    rw [charTime, div_pow, sq_abs, stdDev_sq, one_div_div]
    exact (div_le_iff₀ (by rw [← stdDev_sq]; positivity)).mpr (by linarith)
  have h4 : 1 / tauU hbar ρ H ^ 2 + 1 / tauD kB tau ρ M ^ 2 +
        2 * corrC ρ M H / (tauU hbar ρ H * tauD kB tau ρ M) ≤
      (1 / tauU hbar ρ H + 1 / tauD kB tau ρ M) ^ 2 := by
    have hc1 : corrC ρ M H ≤ 1 := (abs_le.mp (abs_corrC_le_one ρ M H)).2
    have hUpos : 0 < tauU hbar ρ H := by unfold tauU; positivity
    have hDpos : 0 < tauD kB tau ρ M := by unfold tauD; positivity
    have hdiv : 2 * corrC ρ M H / (tauU hbar ρ H * tauD kB tau ρ M) ≤
        2 / (tauU hbar ρ H * tauD kB tau ρ M) := by
      gcongr
      linarith
    have hexp : (1 / tauU hbar ρ H + 1 / tauD kB tau ρ M) ^ 2 =
        1 / tauU hbar ρ H ^ 2 + 1 / tauD kB tau ρ M ^ 2 +
          2 / (tauU hbar ρ H * tauD kB tau ρ M) := by ring
    linarith
  exact ⟨h1, h2, h3, h4⟩

/-! ### Section 5: Entropy Operator and Rate of Entropy Change (Sec. III) -/

/-- Entropy operator `S(ρ) = -k_B P_{ρ>0} ln ρ` (Eq. 33).
Since `HermitianMat.log` applies `Real.log` on the spectrum with `Real.log 0 = 0`,
`(-kB) • ρ.M.log` coincides identically with `-k_B P_{ρ>0} ln ρ`. -/
def entropyOp (kB : ℝ) (ρ : MState d) : HermitianMat d ℂ :=
  (-kB) • ρ.M.log

/-- Link to Qatlib's von Neumann entropy: `⟨S(ρ)⟩ = k_B S_vN(ρ)`. -/
theorem expect_entropyOp (kB : ℝ) (ρ : MState d) :
    expect ρ (entropyOp kB ρ) = kB * Sᵥₙ ρ := by
  rw [entropyOp, expect_smul, Sᵥₙ_eq_neg_trace_log]
  change (-kB) * ⟪ρ.M, ρ.M.log⟫ = kB * -⟪ρ.M.log, ρ.M⟫
  rw [real_inner_comm ρ.M ρ.M.log]
  ring

/-- The entropy operator commutes with `ρ`, so its commutator expectation with any observable `G`
vanishes: `η_{SG} = 0`. -/
lemma commExp_entropyOp_zero (kB : ℝ) (ρ : MState d) (G : HermitianMat d ℂ) :
    commExp ρ (entropyOp kB ρ) G = 0 := by
  apply commExp_eq_zero_of_commute_state_left
  have hlog : Commute ρ.M.mat ρ.M.log.mat := Commute.log_right (Commute.refl ρ.M.mat)
  change Commute ρ.m ((-kB : ℝ) • ρ.M.log).mat
  rw [HermitianMat.mat_smul]
  exact hlog.smul_right _

/-- Instantaneous rate of entropy change `d⟨S⟩/dt = σ_{SM} / (k_B τ)` (Eqs. 32, 55). -/
theorem entropyRate_eq (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ) :
    obsRate hbar kB tau ρ H M (entropyOp kB ρ) = cov ρ (entropyOp kB ρ) M / (kB * tau) := by
  rw [obsRate_eq_eta_sigma, commExp_entropyOp_zero, zero_div, zero_add]

theorem entropyRate_eq_corr (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ)
    (hS : stdDev ρ (entropyOp kB ρ) ≠ 0) (hM : stdDev ρ M ≠ 0) :
    obsRate hbar kB tau ρ H M (entropyOp kB ρ) =
      stdDev ρ (entropyOp kB ρ) * stdDev ρ M * corrR ρ (entropyOp kB ρ) M / (kB * tau) := by
  rw [entropyRate_eq, corrR]
  field_simp [hS, hM]

/-- Entropy characteristic time `τ_S = ΔS / |d⟨S⟩/dt|` (Eq. 34). -/
def entropyCharTime (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ) : ℝ :=
  charTime hbar kB tau ρ H M (entropyOp kB ρ)

/-- Entropy-rate uncertainty relations (Eqs. 35, 36, 51, 56):
`(ħ/2)/(τ_S ΔH) = a_τ |r_{SM}| ≤ a_τ`, `(k_B τ)/(τ_S ΔM) = |r_{SM}| ≤ 1`,
`1/τ_S = |r_{SM}|/τ_D ≤ 1/τ_D`, and `|d⟨S⟩/dt| ≤ ΔS / τ_D`. -/
theorem entropy_time_energy_ur (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ)
    (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hH : 0 < stdDev ρ H) (hM : 0 < stdDev ρ M) (hS : 0 < stdDev ρ (entropyOp kB ρ)) :
    (hbar / 2) / (entropyCharTime hbar kB tau ρ H M * stdDev ρ H) =
      dimlessRatio hbar kB tau ρ H M * |corrR ρ (entropyOp kB ρ) M| ∧
    dimlessRatio hbar kB tau ρ H M * |corrR ρ (entropyOp kB ρ) M| ≤
      dimlessRatio hbar kB tau ρ H M ∧
    (kB * tau) / (entropyCharTime hbar kB tau ρ H M * stdDev ρ M) =
      |corrR ρ (entropyOp kB ρ) M| ∧
    1 / entropyCharTime hbar kB tau ρ H M =
      |corrR ρ (entropyOp kB ρ) M| / tauD kB tau ρ M ∧
    |obsRate hbar kB tau ρ H M (entropyOp kB ρ)| ≤
      stdDev ρ (entropyOp kB ρ) / tauD kB tau ρ M := by
  have hc0 : corrC ρ (entropyOp kB ρ) H = 0 := by
    simp [corrC, commExp_entropyOp_zero]
  have ha0 : 0 ≤ dimlessRatio hbar kB tau ρ H M := by unfold dimlessRatio; positivity
  have hex := exact_time_energy_ur hbar kB tau ρ H M (entropyOp kB ρ) hh hkB htau hS hH
  rw [hc0, zero_add, abs_mul, abs_of_nonneg ha0] at hex
  have hr1 : |corrR ρ (entropyOp kB ρ) M| ≤ 1 := abs_corrR_le_one ρ (entropyOp kB ρ) M
  have h36 : (kB * tau) / (entropyCharTime hbar kB tau ρ H M * stdDev ρ M) =
      |corrR ρ (entropyOp kB ρ) M| := by
    rw [entropyCharTime, charTime, entropyRate_eq, abs_div, abs_of_pos (mul_pos hkB htau),
      corrR, abs_div, abs_of_pos (mul_pos hS hM)]
    by_cases hcov0 : |cov ρ (entropyOp kB ρ) M| = 0
    · simp [hcov0]
    · field_simp [hkB.ne', htau.ne', hS.ne', hM.ne', hcov0]
  have h51 : 1 / entropyCharTime hbar kB tau ρ H M =
      |corrR ρ (entropyOp kB ρ) M| / tauD kB tau ρ M := by
    rw [← h36, tauD]
    by_cases hτS : entropyCharTime hbar kB tau ρ H M = 0
    · simp [hτS]
    · field_simp [hkB.ne', htau.ne', hM.ne', hτS]
  have h56 : |obsRate hbar kB tau ρ H M (entropyOp kB ρ)| ≤
      stdDev ρ (entropyOp kB ρ) / tauD kB tau ρ M := by
    rw [entropyRate_eq_corr hbar kB tau ρ H M hS.ne' hM.ne', abs_div, abs_mul, abs_mul,
      abs_of_pos hS, abs_of_pos hM, abs_of_pos (mul_pos hkB htau), tauD]
    have hrew : stdDev ρ (entropyOp kB ρ) / (kB * tau / stdDev ρ M) =
        stdDev ρ (entropyOp kB ρ) * stdDev ρ M / (kB * tau) := by
      field_simp [hkB.ne', htau.ne', hM.ne']
    rw [hrew]
    have hnum : stdDev ρ (entropyOp kB ρ) * stdDev ρ M * |corrR ρ (entropyOp kB ρ) M| ≤
        stdDev ρ (entropyOp kB ρ) * stdDev ρ M := by nlinarith [mul_pos hS hM]
    exact div_le_div_of_nonneg_right hnum (mul_pos hkB htau).le
  exact ⟨hex, by nlinarith, h36, h51, h56⟩

/-- Lower-bound chain relating `τ_S`, `τ_UD`, and any `τ_F` (Eqs. 37–38):
`(a_τ / (1 + a_τ)) |r_{SM}| τ_S ≤ τ_UD ≤ τ_F`. -/
theorem entropyCharTime_tauUD_chain (hbar kB tau : ℝ) (ρ : MState d) (H M F : HermitianMat d ℂ)
    (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hH : 0 < stdDev ρ H) (hM : 0 < stdDev ρ M) (hS : 0 < stdDev ρ (entropyOp kB ρ))
    (hrSM : corrR ρ (entropyOp kB ρ) M ≠ 0) (hrate : obsRate hbar kB tau ρ H M F ≠ 0) :
    (dimlessRatio hbar kB tau ρ H M / (1 + dimlessRatio hbar kB tau ρ H M)) *
        |corrR ρ (entropyOp kB ρ) M| * entropyCharTime hbar kB tau ρ H M ≤
      tauUD hbar kB tau ρ H M ∧
    tauUD hbar kB tau ρ H M ≤ charTime hbar kB tau ρ H M F := by
  have hent := entropy_time_energy_ur hbar kB tau ρ H M hh hkB htau hH hM hS
  have ha_pos : 0 < dimlessRatio hbar kB tau ρ H M := by unfold dimlessRatio; positivity
  have hr_pos : 0 < |corrR ρ (entropyOp kB ρ) M| := abs_pos.mpr hrSM
  have hτS_pos : 0 < entropyCharTime hbar kB tau ρ H M := by
    have h36 := hent.2.2.1
    by_contra hle
    push Not at hle
    have hnonneg : 0 ≤ entropyCharTime hbar kB tau ρ H M := by
      unfold entropyCharTime charTime; positivity
    have h0 : entropyCharTime hbar kB tau ρ H M = 0 := le_antisymm hle hnonneg
    rw [h0, zero_mul, div_zero] at h36
    linarith
  have hprod : dimlessRatio hbar kB tau ρ H M * |corrR ρ (entropyOp kB ρ) M| *
      entropyCharTime hbar kB tau ρ H M = hbar / (2 * stdDev ρ H) := by
    have h35 := hent.1
    rw [div_eq_iff (mul_pos hτS_pos hH).ne'] at h35
    field_simp [hH.ne'] at h35 ⊢
    linarith
  have hC_eq := opInner_evolutionVec_self_eq_factor hbar kB tau ρ H M
    hh.ne' hkB.ne' htau.ne' hH.ne'
  have hc1 : corrC ρ M H ≤ 1 := (abs_le.mp (abs_corrC_le_one ρ M H)).2
  have hC_le : opInner (evolutionVec hbar kB tau ρ H M) (evolutionVec hbar kB tau ρ H M) ≤
      ((stdDev ρ H / (hbar / 2)) * (1 + dimlessRatio hbar kB tau ρ H M)) ^ 2 := by
    rw [hC_eq, mul_pow, div_pow (stdDev ρ H), stdDev_sq]
    have hbase : 0 ≤ cov ρ H H / (hbar / 2) ^ 2 := by rw [← stdDev_sq]; positivity
    exact mul_le_mul_of_nonneg_left (by nlinarith) hbase
  have hsqrt_le : Real.sqrt (opInner (evolutionVec hbar kB tau ρ H M)
      (evolutionVec hbar kB tau ρ H M)) ≤
      (stdDev ρ H / (hbar / 2)) * (1 + dimlessRatio hbar kB tau ρ H M) := by
    have h := Real.sqrt_le_sqrt hC_le
    rwa [Real.sqrt_sq (by positivity)] at h
  have hC_pos : 0 < Real.sqrt (opInner (evolutionVec hbar kB tau ρ H M)
      (evolutionVec hbar kB tau ρ H M)) := by
    have hsq := obsRate_sq_le hbar kB tau ρ H M F
    have hpos : 0 < obsRate hbar kB tau ρ H M F ^ 2 := sq_pos_of_ne_zero hrate
    have hC0 : 0 < opInner (evolutionVec hbar kB tau ρ H M) (evolutionVec hbar kB tau ρ H M) := by
      by_contra hle; push Not at hle
      have h0 := le_antisymm hle (opInner_self_nonneg _)
      rw [h0, mul_zero] at hsq; linarith
    exact Real.sqrt_pos.mpr hC0
  refine ⟨?_, tauUD_le_charTime hbar kB tau ρ H M F hrate⟩
  have hlhs : (dimlessRatio hbar kB tau ρ H M / (1 + dimlessRatio hbar kB tau ρ H M)) *
      |corrR ρ (entropyOp kB ρ) M| * entropyCharTime hbar kB tau ρ H M =
      1 / ((stdDev ρ H / (hbar / 2)) * (1 + dimlessRatio hbar kB tau ρ H M)) := by
    have hden : 1 + dimlessRatio hbar kB tau ρ H M ≠ 0 := by linarith
    calc
      (dimlessRatio hbar kB tau ρ H M / (1 + dimlessRatio hbar kB tau ρ H M)) *
          |corrR ρ (entropyOp kB ρ) M| * entropyCharTime hbar kB tau ρ H M
          = (dimlessRatio hbar kB tau ρ H M * |corrR ρ (entropyOp kB ρ) M| *
              entropyCharTime hbar kB tau ρ H M) / (1 + dimlessRatio hbar kB tau ρ H M) := by ring
      _ = (hbar / (2 * stdDev ρ H)) / (1 + dimlessRatio hbar kB tau ρ H M) := by rw [hprod]
      _ = 1 / ((stdDev ρ H / (hbar / 2)) * (1 + dimlessRatio hbar kB tau ρ H M)) := by
            field_simp [hh.ne', hH.ne', hden]
  rw [hlhs, tauUD]
  exact one_div_le_one_div_of_le hC_pos hsqrt_le

/-! ### Section 6: Occupation Probabilities and Projectors (Sec. V) -/

/-- Variance identity for an orthogonal projector `P² = P` (Sec. V):
`σ_{PP} = p (1 - p)` where `p = ⟨P⟩ = Tr(ρ P)`. -/
theorem projector_variance_eq (ρ : MState d) (P : HermitianMat d ℂ) (hP : P.mat * P.mat = P.mat) :
    cov ρ P P = expect ρ P * (1 - expect ρ P) := by
  rw [cov, opInner, opInnerC_sqrtCentered]
  have hsq : (centered ρ P).mat * (centered ρ P).mat =
      ((1 - 2 * expect ρ P : ℝ) : ℂ) • P.mat +
        ((expect ρ P ^ 2 : ℝ) : ℂ) • (1 : Matrix d d ℂ) := by
    simp only [centered, HermitianMat.mat_sub, HermitianMat.mat_smul, HermitianMat.mat_one,
      Matrix.sub_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul,
      Matrix.mul_one, hP]
    ext i j
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, smul_eq_mul]
    push_cast
    ring
  rw [hsq, Matrix.mul_add, Matrix.trace_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.mul_one,
    Matrix.trace_smul, Matrix.trace_smul, Complex.add_re, smul_eq_mul, smul_eq_mul]
  have htrP : (ρ.m * P.mat).trace = (expect ρ P : ℂ) := by
    change (ρ.M.mat * P.mat).trace = (⟪ρ.M, P⟫ : ℂ)
    exact (HermitianMat.inner_eq_trace_mul (A := ρ.M) (B := P)).symm
  have htr1 : ρ.m.trace = 1 := by simp [MState.tr']
  rw [htrP, htr1]
  simp only [mul_one, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

/-- Instantaneous speed limit for any projector occupation probability `p = Tr(ρ P)` (Eqs. 57, 60):
`|dp/dt| ≤ √(p(1-p)) / τ_UD` and `|dp/dt| ≤ 1 / (2 τ_UD)`. -/
theorem projector_rate_bounds (hbar kB tau : ℝ) (ρ : MState d) (H M P : HermitianMat d ℂ)
    (hP : P.mat * P.mat = P.mat) :
    |obsRate hbar kB tau ρ H M P| ≤
      Real.sqrt (expect ρ P * (1 - expect ρ P)) / tauUD hbar kB tau ρ H M ∧
    |obsRate hbar kB tau ρ H M P| ≤ 1 / (2 * tauUD hbar kB tau ρ H M) := by
  have hvar := projector_variance_eq ρ P hP
  have h1 := abs_obsRate_le hbar kB tau ρ H M P
  rw [stdDev, hvar] at h1
  have htau : Real.sqrt (opInner (evolutionVec hbar kB tau ρ H M) (evolutionVec hbar kB tau ρ H M)) =
      1 / tauUD hbar kB tau ρ H M := by
    rw [tauUD, one_div_one_div]
  rw [htau, mul_one_div] at h1
  have hquarter : expect ρ P * (1 - expect ρ P) ≤ 1 / 4 := by
    nlinarith [sq_nonneg (expect ρ P - 1 / 2)]
  have hsqrt_half : Real.sqrt (expect ρ P * (1 - expect ρ P)) ≤ 1 / 2 := by
    calc
      Real.sqrt (expect ρ P * (1 - expect ρ P)) ≤ Real.sqrt (1 / 4) := Real.sqrt_le_sqrt hquarter
      _ = 1 / 2 := by
        rw [show (1 / 4 : ℝ) = (1 / 2) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hinv_nonneg : 0 ≤ 1 / tauUD hbar kB tau ρ H M := by
    rw [← htau]; exact Real.sqrt_nonneg _
  refine ⟨h1, ?_⟩
  calc
    |obsRate hbar kB tau ρ H M P| ≤
        Real.sqrt (expect ρ P * (1 - expect ρ P)) * (1 / tauUD hbar kB tau ρ H M) := by
      rwa [mul_one_div]
    _ ≤ (1 / 2) * (1 / tauUD hbar kB tau ρ H M) :=
      mul_le_mul_of_nonneg_right hsqrt_half hinv_nonneg
    _ = 1 / (2 * tauUD hbar kB tau ρ H M) := by ring

/-- Energy-level occupation probability bounds for any projector `P` commuting with `H` (Eqs. 61–62):
`dp/dt = ΔP r_{PM} / τ_D` and `1/τ_P = |r_{PM}| / τ_D ≤ 1/τ_D`. -/
theorem energy_projector_rate_bounds (hbar kB tau : ℝ) (ρ : MState d) (H M P : HermitianMat d ℂ)
    (hkB : 0 < kB) (htau : 0 < tau) (hP : 0 < stdDev ρ P) (hM : 0 < stdDev ρ M)
    (hcomm : Commute P.mat H.mat) :
    obsRate hbar kB tau ρ H M P = stdDev ρ P * corrR ρ P M / tauD kB tau ρ M ∧
    1 / charTime hbar kB tau ρ H M P = |corrR ρ P M| / tauD kB tau ρ M ∧
    |corrR ρ P M| / tauD kB tau ρ M ≤ 1 / tauD kB tau ρ M := by
  have hrate : obsRate hbar kB tau ρ H M P = stdDev ρ P * corrR ρ P M / tauD kB tau ρ M := by
    rw [obsRate_eq_eta_sigma, commExp_eq_zero_of_commute ρ hcomm, zero_div, zero_add,
      corrR, tauD]
    field_simp [hkB.ne', htau.ne', hP.ne', hM.ne']
  have hDpos : 0 < tauD kB tau ρ M := by unfold tauD; positivity
  have h62 : 1 / charTime hbar kB tau ρ H M P = |corrR ρ P M| / tauD kB tau ρ M := by
    rw [charTime, hrate, abs_div, abs_mul, abs_of_pos hP, abs_of_pos hDpos]
    field_simp [hP.ne', hDpos.ne']
  have hle : |corrR ρ P M| / tauD kB tau ρ M ≤ 1 / tauD kB tau ρ M :=
    div_le_div_of_nonneg_right (abs_corrR_le_one ρ P M) hDpos.le
  exact ⟨hrate, h62, hle⟩

/-! ### Section 7: Steepest-Entropy-Ascent (SEA) Conservative Dissipative Dynamics (Sec. VI) -/

/-- Characteristic entropy-spread time `τ_K = k_B τ / ΔS` (Eq. 70). -/
def tauK (kB tau : ℝ) (ρ : MState d) : ℝ :=
  kB * tau / stdDev ρ (entropyOp kB ρ)

/-- General identity connecting `τ_D`, `τ_S`, and `τ_K` (Eq. 75):
`(ΔM / ΔS) * (τ_D² / (τ_S τ_K)) = |r_{SM}|`. -/
theorem general_tau_product_identity (hbar kB tau : ℝ) (ρ : MState d) (H M : HermitianMat d ℂ)
    (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau)
    (hH : 0 < stdDev ρ H) (hM : 0 < stdDev ρ M) (hS : 0 < stdDev ρ (entropyOp kB ρ)) :
    (stdDev ρ M / stdDev ρ (entropyOp kB ρ)) *
        (tauD kB tau ρ M ^ 2 / (entropyCharTime hbar kB tau ρ H M * tauK kB tau ρ)) =
      |corrR ρ (entropyOp kB ρ) M| := by
  have h51 := (entropy_time_energy_ur hbar kB tau ρ H M hh hkB htau hH hM hS).2.2.2.1
  have hDpos : 0 < tauD kB tau ρ M := by unfold tauD; positivity
  have hKpos : 0 < tauK kB tau ρ := by unfold tauK; positivity
  calc
    (stdDev ρ M / stdDev ρ (entropyOp kB ρ)) *
        (tauD kB tau ρ M ^ 2 / (entropyCharTime hbar kB tau ρ H M * tauK kB tau ρ))
        = (stdDev ρ M / stdDev ρ (entropyOp kB ρ)) * (tauD kB tau ρ M ^ 2 / tauK kB tau ρ) *
            (1 / entropyCharTime hbar kB tau ρ H M) := by ring
    _ = (stdDev ρ M / stdDev ρ (entropyOp kB ρ)) * (tauD kB tau ρ M ^ 2 / tauK kB tau ρ) *
            (|corrR ρ (entropyOp kB ρ) M| / tauD kB tau ρ M) := by rw [h51]
    _ = |corrR ρ (entropyOp kB ρ) M| := by
          rw [tauD, tauK]
          field_simp [hkB.ne', htau.ne', hM.ne', hS.ne']

/-- Steepest-entropy-ascent (SEA) generalized Massieu operator `M = S - (1/θ) H'` (Eq. 63). -/
def seaMassieuOp (kB theta : ℝ) (ρ : MState d) (H' : HermitianMat d ℂ) : HermitianMat d ℂ :=
  entropyOp kB ρ - (1 / theta) • H'

/-- In SEA dynamics, if `H'` commutes with `H`, then `η_{MH} = 0` (`c_{MH} = 0`, Sec. VI). -/
lemma sea_commExp_M_H_zero (kB theta : ℝ) (ρ : MState d) (H H' : HermitianMat d ℂ)
    (hcomm : Commute H'.mat H.mat) :
    commExp ρ (seaMassieuOp kB theta ρ H') H = 0 := by
  rw [seaMassieuOp, commExp_sub_left, commExp_smul_left, commExp_entropyOp_zero,
    commExp_eq_zero_of_commute ρ hcomm, mul_zero, sub_zero]

/-- SEA orthogonality decomposition (Eq. 67):
when `σ_{MH'} = 0` (the conservation constraint Eqs. 65–66),
`σ_{SH'} = σ_{H'H'} / θ`, `σ_{SM} = σ_{MM} = σ_{SS} - σ_{H'H'} / θ² ≥ 0`. -/
theorem sea_entropy_gen_identity (kB theta : ℝ) (ρ : MState d) (H' : HermitianMat d ℂ)
    (hth : theta ≠ 0) (horth : cov ρ (seaMassieuOp kB theta ρ H') H' = 0) :
    cov ρ (entropyOp kB ρ) H' = cov ρ H' H' / theta ∧
    cov ρ (entropyOp kB ρ) (seaMassieuOp kB theta ρ H') =
      cov ρ (seaMassieuOp kB theta ρ H') (seaMassieuOp kB theta ρ H') ∧
    cov ρ (seaMassieuOp kB theta ρ H') (seaMassieuOp kB theta ρ H') =
      cov ρ (entropyOp kB ρ) (entropyOp kB ρ) - cov ρ H' H' / theta ^ 2 ∧
    0 ≤ cov ρ (entropyOp kB ρ) (seaMassieuOp kB theta ρ H') := by
  set S := entropyOp kB ρ
  set M := seaMassieuOp kB theta ρ H'
  have h1 : cov ρ S H' = cov ρ H' H' / theta := by
    have h := horth
    rw [show M = S - (1 / theta) • H' from rfl, cov_sub_left, cov_smul_left, one_div_mul_eq_div] at h
    linarith
  have h2 : cov ρ S M = cov ρ M M := by
    have h : cov ρ M M = cov ρ S M - (1 / theta) * cov ρ H' M := by
      rw [show M = S - (1 / theta) • H' from rfl, cov_sub_left, cov_smul_left]
    rw [cov_comm ρ H' M, horth, mul_zero, sub_zero] at h
    exact h.symm
  have h3 : cov ρ M M = cov ρ S S - cov ρ H' H' / theta ^ 2 := by
    rw [← h2, show M = S - (1 / theta) • H' from rfl, cov_sub_right, cov_smul_right, h1]
    field_simp [hth]
  have h4 : 0 ≤ cov ρ S M := by
    rw [h2]; exact cov_self_nonneg ρ M
  exact ⟨h1, h2, h3, h4⟩

/-- SEA variance and characteristic-time hierarchy (Eq. 70):
`σ_{MM} ≤ σ_{SS}`, `ΔM ≤ ΔS`, `0 ≤ r_{SM} = ΔM / ΔS ≤ 1`, and `τ_K ≤ τ_D`. -/
theorem sea_variance_and_tauK_le_tauD (kB tau theta : ℝ) (ρ : MState d) (H' : HermitianMat d ℂ)
    (hkB : 0 < kB) (htau : 0 < tau) (hth : theta ≠ 0)
    (horth : cov ρ (seaMassieuOp kB theta ρ H') H' = 0)
    (hM : 0 < stdDev ρ (seaMassieuOp kB theta ρ H')) :
    cov ρ (seaMassieuOp kB theta ρ H') (seaMassieuOp kB theta ρ H') ≤
      cov ρ (entropyOp kB ρ) (entropyOp kB ρ) ∧
    stdDev ρ (seaMassieuOp kB theta ρ H') ≤ stdDev ρ (entropyOp kB ρ) ∧
    corrR ρ (entropyOp kB ρ) (seaMassieuOp kB theta ρ H') =
      stdDev ρ (seaMassieuOp kB theta ρ H') / stdDev ρ (entropyOp kB ρ) ∧
    tauK kB tau ρ ≤ tauD kB tau ρ (seaMassieuOp kB theta ρ H') := by
  set S := entropyOp kB ρ
  set M := seaMassieuOp kB theta ρ H'
  have hid := sea_entropy_gen_identity kB theta ρ H' hth horth
  have hvar_le : cov ρ M M ≤ cov ρ S S := by
    have hnn : 0 ≤ cov ρ H' H' / theta ^ 2 :=
      div_nonneg (cov_self_nonneg ρ H') (sq_nonneg theta)
    linarith [hid.2.2.1]
  have hstd_le : stdDev ρ M ≤ stdDev ρ S := Real.sqrt_le_sqrt hvar_le
  have hS_pos : 0 < stdDev ρ S := lt_of_lt_of_le hM hstd_le
  have hrSM : corrR ρ S M = stdDev ρ M / stdDev ρ S := by
    rw [corrR, hid.2.1, ← stdDev_sq ρ M]
    field_simp [hM.ne', hS_pos.ne']
  have htau_le : tauK kB tau ρ ≤ tauD kB tau ρ M := by
    rw [tauK, tauD]
    exact div_le_div_of_nonneg_left (mul_pos hkB htau).le hM hstd_le
  exact ⟨hvar_le, hstd_le, hrSM, htau_le⟩

/-- SEA correlation identities (Eqs. 71, 74):
`r_{SM}² = σ_{MM}/σ_{SS} = τ_K²/τ_D² = 1 - r_{SH'}² = τ_K/τ_S` and `τ_S τ_K = τ_D²`. -/
theorem sea_corr_and_charTime_identities (hbar kB tau theta : ℝ) (ρ : MState d)
    (H H' : HermitianMat d ℂ) (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau) (hth : theta ≠ 0)
    (horth : cov ρ (seaMassieuOp kB theta ρ H') H' = 0)
    (hH : 0 < stdDev ρ H)
    (hM : 0 < stdDev ρ (seaMassieuOp kB theta ρ H')) :
    corrR ρ (entropyOp kB ρ) (seaMassieuOp kB theta ρ H') ^ 2 =
      cov ρ (seaMassieuOp kB theta ρ H') (seaMassieuOp kB theta ρ H') /
        cov ρ (entropyOp kB ρ) (entropyOp kB ρ) ∧
    corrR ρ (entropyOp kB ρ) (seaMassieuOp kB theta ρ H') ^ 2 =
      tauK kB tau ρ ^ 2 / tauD kB tau ρ (seaMassieuOp kB theta ρ H') ^ 2 ∧
    corrR ρ (entropyOp kB ρ) (seaMassieuOp kB theta ρ H') ^ 2 =
      1 - corrR ρ (entropyOp kB ρ) H' ^ 2 ∧
    corrR ρ (entropyOp kB ρ) (seaMassieuOp kB theta ρ H') ^ 2 =
      tauK kB tau ρ / entropyCharTime hbar kB tau ρ H (seaMassieuOp kB theta ρ H') ∧
    entropyCharTime hbar kB tau ρ H (seaMassieuOp kB theta ρ H') * tauK kB tau ρ =
      tauD kB tau ρ (seaMassieuOp kB theta ρ H') ^ 2 := by
  set S := entropyOp kB ρ
  set M := seaMassieuOp kB theta ρ H'
  have hid := sea_entropy_gen_identity kB theta ρ H' hth horth
  have hv := sea_variance_and_tauK_le_tauD kB tau theta ρ H' hkB htau hth horth hM
  have hS : 0 < stdDev ρ S := lt_of_lt_of_le hM hv.2.1
  have hrSM_pos : 0 < corrR ρ S M := by rw [hv.2.2.1]; positivity
  have h1 : corrR ρ S M ^ 2 = cov ρ M M / cov ρ S S := by
    rw [hv.2.2.1, div_pow, stdDev_sq, stdDev_sq]
  have h2 : corrR ρ S M ^ 2 = tauK kB tau ρ ^ 2 / tauD kB tau ρ M ^ 2 := by
    rw [hv.2.2.1, tauK, tauD]
    field_simp [hkB.ne', htau.ne', hM.ne', hS.ne']
    rfl
  have h3 : corrR ρ S M ^ 2 = 1 - corrR ρ S H' ^ 2 := by
    rw [h1, hid.2.2.1, corrR, hid.1, ← stdDev_sq ρ S, ← stdDev_sq ρ H']
    by_cases hH'0 : stdDev ρ H' = 0
    · simp [hH'0, hS.ne']
    · field_simp [hth, hS.ne', hH'0]
  have hent := entropy_time_energy_ur hbar kB tau ρ H M hh hkB htau hH hM hS
  have h51 := hent.2.2.2.1
  rw [abs_of_pos hrSM_pos] at h51
  have h4 : corrR ρ S M ^ 2 = tauK kB tau ρ / entropyCharTime hbar kB tau ρ H M := by
    rw [div_eq_mul_one_div, h51, hv.2.2.1, tauK, tauD]
    field_simp [hkB.ne', htau.ne', hM.ne', hS.ne']
    change stdDev ρ M ^ 2 / stdDev ρ S ^ 2 = stdDev ρ M * stdDev ρ M / stdDev ρ S ^ 2
    ring
  have h5 : entropyCharTime hbar kB tau ρ H M * tauK kB tau ρ = tauD kB tau ρ M ^ 2 := by
    have hτS_ne : entropyCharTime hbar kB tau ρ H M ≠ 0 := by
      intro h0
      rw [h0, div_zero] at h4
      have : 0 < corrR ρ S M ^ 2 := sq_pos_of_pos hrSM_pos
      linarith
    have hK_pos : 0 < tauK kB tau ρ := by unfold tauK; positivity
    have hD_pos : 0 < tauD kB tau ρ M := by unfold tauD; positivity
    have heq := h2.symm.trans h4
    rw [div_eq_div_iff (sq_pos_of_pos hD_pos).ne' hτS_ne] at heq
    nlinarith
  exact ⟨h1, h2, h3, h4, h5⟩

/-- Generalized nonequilibrium temperature bounds in SEA dynamics (Eqs. 72–73):
(1) `|θ| ≥ ΔH' / ΔS` (with equality iff `σ_{MM} = 0`), and
(2) `2 ΔM ΔH' ≤ |θ| σ_{SS}`. -/
theorem sea_noneq_temperature_bounds (kB theta : ℝ) (ρ : MState d) (H' : HermitianMat d ℂ)
    (hth : theta ≠ 0) (horth : cov ρ (seaMassieuOp kB theta ρ H') H' = 0)
    (hS : 0 < stdDev ρ (entropyOp kB ρ)) :
    stdDev ρ H' / stdDev ρ (entropyOp kB ρ) ≤ |theta| ∧
    (|theta| = stdDev ρ H' / stdDev ρ (entropyOp kB ρ) ↔
      cov ρ (seaMassieuOp kB theta ρ H') (seaMassieuOp kB theta ρ H') = 0) ∧
    2 * stdDev ρ (seaMassieuOp kB theta ρ H') * stdDev ρ H' ≤
      |theta| * cov ρ (entropyOp kB ρ) (entropyOp kB ρ) := by
  set S := entropyOp kB ρ
  set M := seaMassieuOp kB theta ρ H'
  have hid := sea_entropy_gen_identity kB theta ρ H' hth horth
  have hth_pos : 0 < |theta| := abs_pos.mpr hth
  have hsq_id : cov ρ H' H' / theta ^ 2 = cov ρ S S - cov ρ M M := by linarith [hid.2.2.1]
  have hle_sq : cov ρ H' H' ≤ theta ^ 2 * cov ρ S S := by
    have hnn : 0 ≤ cov ρ M M := cov_self_nonneg ρ M
    have h := (div_le_iff₀ (sq_pos_of_ne_zero hth)).mp (show cov ρ H' H' / theta ^ 2 ≤ cov ρ S S by linarith)
    linarith
  have h72 : stdDev ρ H' / stdDev ρ S ≤ |theta| := by
    rw [div_le_iff₀ hS]
    have h1 : stdDev ρ H' ^ 2 ≤ (|theta| * stdDev ρ S) ^ 2 := by
      rw [mul_pow, sq_abs, stdDev_sq, stdDev_sq]; exact hle_sq
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (stdDev_nonneg ρ H'), Real.sqrt_sq (mul_nonneg hth_pos.le hS.le)] at h2
  have h72_eq : |theta| = stdDev ρ H' / stdDev ρ S ↔ cov ρ M M = 0 := by
    constructor
    · intro heq
      have hmul : |theta| * stdDev ρ S = stdDev ρ H' := by
        rw [heq, div_mul_cancel₀ _ hS.ne']
      have hsq : theta ^ 2 * cov ρ S S = cov ρ H' H' := by
        have := congrArg (· ^ 2) hmul
        simpa [mul_pow, sq_abs, stdDev_sq] using this
      have hdiv : cov ρ H' H' / theta ^ 2 = cov ρ S S := by
        rw [div_eq_iff (sq_pos_of_ne_zero hth).ne']; linarith
      linarith [hid.2.2.1]
    · intro hM0
      have hdiv : cov ρ H' H' / theta ^ 2 = cov ρ S S := by linarith [hid.2.2.1]
      have hsq : (|theta| * stdDev ρ S) ^ 2 = stdDev ρ H' ^ 2 := by
        rw [mul_pow, sq_abs, stdDev_sq, stdDev_sq]
        rw [div_eq_iff (sq_pos_of_ne_zero hth).ne'] at hdiv
        linarith
      have hmul : |theta| * stdDev ρ S = stdDev ρ H' := by
        have := congrArg Real.sqrt hsq
        rwa [Real.sqrt_sq (mul_nonneg hth_pos.le hS.le), Real.sqrt_sq (stdDev_nonneg ρ H')] at this
      exact (eq_div_iff hS.ne').mpr hmul
  have h73 : 2 * stdDev ρ M * stdDev ρ H' ≤ |theta| * cov ρ S S := by
    have h4 : 4 * (cov ρ M M * (cov ρ H' H' / theta ^ 2)) ≤ cov ρ S S ^ 2 := by
      rw [hsq_id]
      nlinarith [sq_nonneg (2 * cov ρ M M - cov ρ S S)]
    have h4' : (2 * stdDev ρ M * stdDev ρ H') ^ 2 ≤ (|theta| * cov ρ S S) ^ 2 := by
      have hth2 : 0 < theta ^ 2 := sq_pos_of_ne_zero hth
      have hmul := mul_le_mul_of_nonneg_right h4 hth2.le
      have hrew : 4 * (cov ρ M M * (cov ρ H' H' / theta ^ 2)) * theta ^ 2 =
          4 * cov ρ M M * cov ρ H' H' := by field_simp [hth2.ne']
      rw [hrew] at hmul
      calc
        (2 * stdDev ρ M * stdDev ρ H') ^ 2 = 4 * stdDev ρ M ^ 2 * stdDev ρ H' ^ 2 := by ring
        _ = 4 * cov ρ M M * cov ρ H' H' := by rw [stdDev_sq, stdDev_sq]
        _ ≤ cov ρ S S ^ 2 * theta ^ 2 := hmul
        _ = (|theta| * cov ρ S S) ^ 2 := by rw [mul_pow, sq_abs]; ring
    have hsr := Real.sqrt_le_sqrt h4'
    have hnn_lhs : 0 ≤ 2 * stdDev ρ M * stdDev ρ H' :=
      mul_nonneg (mul_nonneg (by norm_num) (stdDev_nonneg ρ M)) (stdDev_nonneg ρ H')
    rwa [Real.sqrt_sq hnn_lhs,
      Real.sqrt_sq (mul_nonneg hth_pos.le (cov_self_nonneg ρ S))] at hsr
  exact ⟨h72, h72_eq, h73⟩

/-- Main SEA Time-Energy / Time-Massieu Uncertainty Relation (Eq. 76):
`(τ_F ΔH / (ħ/2))² + (τ_F ΔM / (k_B τ))² ≥ 1`. -/
theorem sea_time_energy_massieu_ur (hbar kB tau theta : ℝ) (ρ : MState d)
    (H H' F : HermitianMat d ℂ)
    (hcomm : Commute H'.mat H.mat)
    (hrate : obsRate hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F ≠ 0) :
    1 ≤ (charTime hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F * stdDev ρ H / (hbar / 2)) ^ 2 +
      (charTime hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F *
        stdDev ρ (seaMassieuOp kB theta ρ H') / (kB * tau)) ^ 2 := by
  set M := seaMassieuOp kB theta ρ H'
  have h28 := sharpest_time_energy_ur_eq28 hbar kB tau ρ H M F hrate
  have horth : commExp ρ M H = 0 := sea_commExp_M_H_zero kB theta ρ H H' hcomm
  rw [horth, mul_zero, zero_div, add_zero, ← stdDev_sq ρ H, ← stdDev_sq ρ M] at h28
  linarith [show charTime hbar kB tau ρ H M F ^ 2 *
      (stdDev ρ H ^ 2 / (hbar / 2) ^ 2 + stdDev ρ M ^ 2 / (kB * tau) ^ 2) =
      (charTime hbar kB tau ρ H M F * stdDev ρ H / (hbar / 2)) ^ 2 +
      (charTime hbar kB tau ρ H M F * stdDev ρ M / (kB * tau)) ^ 2 by ring]

/-- Main SEA Time-Energy / Time-Entropy Uncertainty Relation (Eq. 77):
`(τ_F ΔH / (ħ/2))² + (τ_F ΔS / (k_B τ))² ≥ 1`. -/
theorem sea_time_energy_entropy_ur (hbar kB tau theta : ℝ) (ρ : MState d)
    (H H' F : HermitianMat d ℂ) (hth : theta ≠ 0)
    (hcomm : Commute H'.mat H.mat)
    (horth : cov ρ (seaMassieuOp kB theta ρ H') H' = 0)
    (hrate : obsRate hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F ≠ 0) :
    1 ≤ (charTime hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F * stdDev ρ H / (hbar / 2)) ^ 2 +
      (charTime hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F *
        stdDev ρ (entropyOp kB ρ) / (kB * tau)) ^ 2 := by
  set S := entropyOp kB ρ
  set M := seaMassieuOp kB theta ρ H'
  have h76 := sea_time_energy_massieu_ur hbar kB tau theta ρ H H' F hcomm hrate
  have hid := sea_entropy_gen_identity kB theta ρ H' hth horth
  have hvar_le : cov ρ M M ≤ cov ρ S S := by
    have hnn : 0 ≤ cov ρ H' H' / theta ^ 2 :=
      div_nonneg (cov_self_nonneg ρ H') (sq_nonneg theta)
    linarith [hid.2.2.1]
  have hterm_le :
      (charTime hbar kB tau ρ H M F * stdDev ρ M / (kB * tau)) ^ 2 ≤
        (charTime hbar kB tau ρ H M F * stdDev ρ S / (kB * tau)) ^ 2 := by
    rw [div_pow, div_pow, mul_pow (charTime hbar kB tau ρ H M F),
      mul_pow (charTime hbar kB tau ρ H M F), stdDev_sq, stdDev_sq]
    exact div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_left hvar_le (sq_nonneg _)) (sq_nonneg _)
  linarith

/-- SEA Time-Entropy Uncertainty Relation and Entropy Production Rate Bounds (Eqs. 78–79):
`τ_K / τ_S = r_{SM}² ≤ r_{SM} ≤ 1` and
`0 ≤ d⟨S⟩/dt = σ_{MM}/(k_B τ) ≤ ΔS ΔM/(k_B τ) ≤ σ_{SS}/(k_B τ)`. -/
theorem sea_entropy_production_bounds (hbar kB tau theta : ℝ) (ρ : MState d)
    (H H' : HermitianMat d ℂ) (hh : 0 < hbar) (hkB : 0 < kB) (htau : 0 < tau) (hth : theta ≠ 0)
    (horth : cov ρ (seaMassieuOp kB theta ρ H') H' = 0)
    (hH : 0 < stdDev ρ H)
    (hM : 0 < stdDev ρ (seaMassieuOp kB theta ρ H')) :
    let S := entropyOp kB ρ
    let M := seaMassieuOp kB theta ρ H'
    tauK kB tau ρ / entropyCharTime hbar kB tau ρ H M = corrR ρ S M ^ 2 ∧
    corrR ρ S M ^ 2 ≤ corrR ρ S M ∧
    corrR ρ S M ≤ 1 ∧
    0 ≤ obsRate hbar kB tau ρ H M S ∧
    obsRate hbar kB tau ρ H M S = cov ρ M M / (kB * tau) ∧
    cov ρ M M / (kB * tau) ≤ stdDev ρ S * stdDev ρ M / (kB * tau) ∧
    stdDev ρ S * stdDev ρ M / (kB * tau) ≤ cov ρ S S / (kB * tau) := by
  intro S M
  have hid := sea_entropy_gen_identity kB theta ρ H' hth horth
  have hv := sea_variance_and_tauK_le_tauD kB tau theta ρ H' hkB htau hth horth hM
  have hc := sea_corr_and_charTime_identities hbar kB tau theta ρ H H' hh hkB htau hth horth hH hM
  have hr_nonneg : 0 ≤ corrR ρ S M := by
    rw [hv.2.2.1]; exact div_nonneg (stdDev_nonneg ρ M) (stdDev_nonneg ρ S)
  have hr_le_one : corrR ρ S M ≤ 1 := (abs_le.mp (abs_corrR_le_one ρ S M)).2
  have hrate_eq : obsRate hbar kB tau ρ H M S = cov ρ M M / (kB * tau) := by
    rw [entropyRate_eq, hid.2.1]
  have hden : 0 < kB * tau := mul_pos hkB htau
  refine ⟨hc.2.2.2.1.symm, by nlinarith, hr_le_one, ?_, hrate_eq, ?_, ?_⟩
  · rw [hrate_eq]; exact div_nonneg (cov_self_nonneg ρ M) hden.le
  · apply div_le_div_of_nonneg_right _ hden.le
    rw [← stdDev_sq ρ M, sq]
    exact mul_le_mul_of_nonneg_right hv.2.1 (stdDev_nonneg ρ M)
  · apply div_le_div_of_nonneg_right _ hden.le
    rw [← stdDev_sq ρ S, sq]
    exact mul_le_mul_of_nonneg_left hv.2.1 (stdDev_nonneg ρ S)

/-- Purely dissipative SEA time-entropy uncertainty relation (Eq. 80):
when `[ρ, H] = 0`, `τ_K ≤ τ_F`, i.e., `k_B τ / (τ_F ΔS) ≤ 1`. -/
theorem sea_purely_dissipative_time_entropy_ur (hbar kB tau theta : ℝ) (ρ : MState d)
    (H H' F : HermitianMat d ℂ) (hkB : 0 < kB) (htau : 0 < tau) (hth : theta ≠ 0)
    (horth : cov ρ (seaMassieuOp kB theta ρ H') H' = 0)
    (hM : 0 < stdDev ρ (seaMassieuOp kB theta ρ H'))
    (hcomm : Commute ρ.m H.mat)
    (hrate : obsRate hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F ≠ 0) :
    tauK kB tau ρ ≤ charTime hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F := by
  have h1 := (sea_variance_and_tauK_le_tauD kB tau theta ρ H' hkB htau hth horth hM).2.2.2
  have h2 := purely_dissipative_tauD_le_charTime hbar kB tau ρ H (seaMassieuOp kB theta ρ H') F
    hkB htau hM hcomm hrate
  exact h1.trans h2

end QuantumExpectations

end

end QatlibQuantumInformation.Papers.DissTimeUR06
