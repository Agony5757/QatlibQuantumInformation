module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import QatlibQuantumInformation.Papers.DiscordRobust09.DephasingDiscordAndRobustness

@[expose] public section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-!
# Symmetric X-state quantum discord and counterexample to Eq. (6)

Formalization of Section II.A (Eqs. (1)–(8), pp. 2–3) of F. F. Fanchini, T. Werlang,
C. A. Brasil, L. G. E. Arruda, and A. O. Caldeira,
*Non-Markovian dynamics of quantum discord*, Phys. Rev. A **81**, 052107 (2010),
`arXiv:0911.1096v4`.

Main results:
1. **Symmetric X-state Eq. (2)** directly on `DiscordRobust09.xStateMState` (`b = ρ₂₂ = ρ₃₃`,
   real `w, z`): equal reduced marginals `ρ^A = ρ^B` (`S(ρ^A) = S(ρ^B)`), exact von Neumann
   entropies `S(ρ^A)` and `S(ρ^{AB})`.
2. **Projective measurement family Eq. (5)** on subsystem `B` (`projMeasPOVM θ φ`) and exact
   conditional entropy `S(ρ | {Π_k(θ, φ)})` (Eq. (4)) directly on `DiscordUpper12.postState`:
   - Exact closed-form evaluation at `θ = 0` yielding `D₁` (Eq. (7)) and at `θ = π/4` yielding
     `D₂` (Eq. (8));
   - Universal upper bound `D_bit (symXState ...) ≤ min D₁ D₂` via
     `DiscordUpper12.qMutualInfo_qcState_le_classicalCorr`;
   - Exactness `D_bit (symXState ...) = min D₁ D₂` on the Bell-diagonal subclass `a = d`
     (`s001`, via `DiscordRobust09.bellDiag_quantumDiscord`).
3. **Confirmed Erratum `e001` (Sec. II.A, Eq. (6) and p. 2 right col bottom)**:
   On the valid symmetric X-state `(a, b, d, w, z) = (26/30, 1/30, 2/30, 5/30, 1/30)`,
   `D₁ < D₂` (so `min(D₁, D₂) = D₁`) yet the conditional-entropy curve `k ↦ F(k)` (`k = cos(2θ)`)
   has strictly positive left derivative `F'(1⁻) = (4/5) ln 3 + (7/12) ln 2 - (589/1500) ln 26 > 0`
   at `k = 1` (`θ = 0`). Hence there exists an interior measurement angle `θ* ∈ (0, π/4)` whose
   projective measurement achieves strictly smaller conditional entropy than both `θ = 0` and
   `θ = π/4`, proving `D_bit counterexampleSymXState < min D₁ D₂` and refuting both Eq. (6)
   and the claim on p. 2 that the minimizing critical points of `F(θ, φ)` are independent of the
   density matrix elements.
-/

namespace QatlibQuantumInformation.Papers.NonMarkQD10

noncomputable section

open BigOperators ComplexOrder Matrix
open scoped RealInnerProductSpace InnerProductSpace Kronecker

open QatlibQuantumInformation.Papers.DiscordUpper12
open QatlibQuantumInformation.Papers.DiscordRobust09
open QatlibQuantumInformation.Papers.QWalkMIDQD11

/-! ## Section 1: Symmetric X-state Eq. (2) and exact marginals / entropies -/

/-- Symmetric two-qubit X-state Eq. (2) (`ρ₂₂ = ρ₃₃ = b`, real coherences `w, z`) as an
`MState (Fin 2 × Fin 2)` built directly on `DiscordRobust09.xStateMState`. -/
def symXState (a b d w z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (htr : a + 2 * b + d = 1)
    (hw : w ^ 2 ≤ a * d) (hz : z ^ 2 ≤ b * b) : MState (Fin 2 × Fin 2) :=
  xStateMState a b b d w z ha hb hb hd (by linarith) hw hz

theorem symXState_m (a b d w z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (htr : a + 2 * b + d = 1)
    (hw : w ^ 2 ≤ a * d) (hz : z ^ 2 ≤ b * b) :
    (symXState a b d w z ha hb hd htr hw hz).m = xStateMat a b b d w z :=
  xStateMState_m a b b d w z ha hb hb hd (by linarith) hw hz

/-- Reduced states of a symmetric X-state Eq. (2) are equal and diagonal:
`ρ^A = ρ^B = diag(a + b, b + d)` (hence `S(ρ^A) = S(ρ^B)`, p. 2 right col). -/
theorem symXState_marginals_eq (a b d w z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (htr : a + 2 * b + d = 1)
    (hw : w ^ 2 ≤ a * d) (hz : z ^ 2 ≤ b * b) :
    let ρ := symXState a b d w z ha hb hd htr hw hz
    ρ.traceRight = ρ.traceLeft ∧
    ρ.traceRight.m = ![![((a + b : ℝ) : ℂ), 0], ![0, ((b + d : ℝ) : ℂ)]] ∧
    Sᵥₙ ρ.traceRight = binEntNat (a + b) := by
  intro ρ
  have hm : ρ.m = xStateMat a b b d w z := symXState_m a b d w z ha hb hd htr hw hz
  have hmR : ρ.traceRight.m = ![![((a + b : ℝ) : ℂ), 0], ![0, ((b + d : ℝ) : ℂ)]] := by
    ext i j
    change (Matrix.traceRight ρ.m) i j = _
    rw [hm]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.traceRight, Fin.sum_univ_two, xStateMat]
  have hmL : ρ.traceLeft.m = ![![((a + b : ℝ) : ℂ), 0], ![0, ((b + d : ℝ) : ℂ)]] := by
    ext i j
    change (Matrix.traceLeft ρ.m) i j = _
    rw [hm]
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.traceLeft, Fin.sum_univ_two, xStateMat]
  have heq : ρ.traceRight = ρ.traceLeft := MState.ext_m (hmR.trans hmL.symm)
  have hS : Sᵥₙ ρ.traceRight = binEntNat (a + b) := by
    let p : ProbDistribution (Fin 2) :=
      ⟨fun i => if i = 0 then ⟨a + b, ⟨by linarith, by linarith⟩⟩
                else ⟨b + d, ⟨by linarith, by linarith⟩⟩, by
        simp [Fin.sum_univ_two]; linarith⟩
    have hcl : ρ.traceRight = MState.ofClassical p := by
      apply MState.ext_m
      rw [hmR]
      ext i j
      change (![![((a + b : ℝ) : ℂ), 0], ![0, ((b + d : ℝ) : ℂ)]]) i j =
        if i = j then ((p i : ℝ) : ℂ) else 0
      fin_cases i <;> fin_cases j <;> simp [p]
    rw [hcl, Sᵥₙ_ofClassical]
    simp only [Hₛ, H₁, Fin.sum_univ_two]
    change Real.negMulLog (a + b) + Real.negMulLog (b + d) = binEntNat (a + b)
    unfold binEntNat
    rw [show 1 - (a + b) = b + d by linarith]
  exact ⟨heq, hmR, hS⟩

/-! ## Section 2: Projective measurement family Eq. (5) and exact conditional entropy -/

/-- Exact unitary `U(θ, φ)` whose columns are the orthogonal states Eq. (5):
`|1⟩ = cos θ |0⟩ + e^{iφ} sin θ |1⟩` and `|2⟩ = sin θ |0⟩ - e^{iφ} cos θ |1⟩`. -/
def projBasisMat (θ φ : ℝ) : Matrix (Fin 2) (Fin 2) ℂ :=
  ![![Real.cos θ, Real.sin θ],
    ![Complex.exp ((φ : ℂ) * Complex.I) * Real.sin θ,
      -(Complex.exp ((φ : ℂ) * Complex.I) * Real.cos θ)]]

private lemma exp_mul_I_mul_star (φ : ℝ) :
    Complex.exp ((φ : ℂ) * Complex.I) * star (Complex.exp ((φ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.exp_mul_I, Complex.star_def, map_add, map_mul, Complex.conj_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.conj_ofReal, Complex.conj_ofReal]
  have hsc : ((Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2) = 1 := by
    exact_mod_cast Real.cos_sq_add_sin_sq φ
  calc
    (↑(Real.cos φ) + ↑(Real.sin φ) * Complex.I) *
        (↑(Real.cos φ) + ↑(Real.sin φ) * -Complex.I)
        = (Real.cos φ : ℂ) ^ 2 - (Real.sin φ : ℂ) ^ 2 * Complex.I ^ 2 := by ring
    _ = (Real.cos φ : ℂ) ^ 2 + (Real.sin φ : ℂ) ^ 2 := by rw [Complex.I_sq]; ring
    _ = 1 := hsc

def projBasisUnitary (θ φ : ℝ) : Matrix.unitaryGroup (Fin 2) ℂ :=
  ⟨projBasisMat θ φ, by
    rw [Matrix.mem_unitaryGroup_iff']
    have hsc : (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 = 1 := by
      exact_mod_cast Real.cos_sq_add_sin_sq θ
    have he : star (Complex.exp ((φ : ℂ) * Complex.I)) *
        Complex.exp ((φ : ℂ) * Complex.I) = 1 := by
      rw [mul_comm]; exact exp_mul_I_mul_star φ
    ext i j
    fin_cases i <;> fin_cases j <;>
    · simp only [projBasisMat, Matrix.mul_apply, Matrix.conjTranspose_apply,
        Matrix.star_eq_conjTranspose, Matrix.one_apply, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Fin.zero_eta,
        ↓reduceIte, Fin.mk_one, Fin.reduceEq,
        Complex.star_def, map_mul, map_neg, Complex.conj_ofReal]
      first
      | (calc
          (Real.cos θ : ℂ) * (Real.cos θ : ℂ) +
              (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) * (Real.sin θ : ℂ) *
                (Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin θ : ℂ))
              = (Real.cos θ : ℂ) ^ 2 +
                (Real.sin θ : ℂ) ^ 2 * (star (Complex.exp ((φ : ℂ) * Complex.I)) *
                  Complex.exp ((φ : ℂ) * Complex.I)) := by
                  change _ = (Real.cos θ : ℂ) ^ 2 + (Real.sin θ : ℂ) ^ 2 *
                    ((starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) *
                      Complex.exp ((φ : ℂ) * Complex.I))
                  ring
          _ = 1 := by rw [he, mul_one, hsc])
      | (calc
          (Real.sin θ : ℂ) * (Real.sin θ : ℂ) +
              -((starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) * (Real.cos θ : ℂ)) *
                -(Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos θ : ℂ))
              = (Real.sin θ : ℂ) ^ 2 +
                (Real.cos θ : ℂ) ^ 2 * (star (Complex.exp ((φ : ℂ) * Complex.I)) *
                  Complex.exp ((φ : ℂ) * Complex.I)) := by
                  change _ = (Real.sin θ : ℂ) ^ 2 + (Real.cos θ : ℂ) ^ 2 *
                    ((starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) *
                      Complex.exp ((φ : ℂ) * Complex.I))
                  ring
          _ = 1 := by rw [he, mul_one, add_comm, hsc])
      | (calc
          (Real.cos θ : ℂ) * (Real.sin θ : ℂ) +
              (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) * (Real.sin θ : ℂ) *
                -(Complex.exp ((φ : ℂ) * Complex.I) * (Real.cos θ : ℂ))
              = (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
                (1 - star (Complex.exp ((φ : ℂ) * Complex.I)) *
                  Complex.exp ((φ : ℂ) * Complex.I)) := by
                  change _ = (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
                    (1 - (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) *
                      Complex.exp ((φ : ℂ) * Complex.I))
                  ring
          _ = 0 := by rw [he, sub_self, mul_zero])
      | (calc
          (Real.sin θ : ℂ) * (Real.cos θ : ℂ) +
              -((starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) * (Real.cos θ : ℂ)) *
                (Complex.exp ((φ : ℂ) * Complex.I) * (Real.sin θ : ℂ))
              = (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
                (1 - star (Complex.exp ((φ : ℂ) * Complex.I)) *
                  Complex.exp ((φ : ℂ) * Complex.I)) := by
                  change _ = (Real.cos θ : ℂ) * (Real.sin θ : ℂ) *
                    (1 - (starRingEnd ℂ) (Complex.exp ((φ : ℂ) * Complex.I)) *
                      Complex.exp ((φ : ℂ) * Complex.I))
                  ring
          _ = 0 := by rw [he, sub_self, mul_zero])⟩

private lemma basisEffect_entry (U : Matrix.unitaryGroup (Fin 2) ℂ) (k i j : Fin 2) :
    (basisEffect U k).mat i j = U.val i k * star (U.val j k) := by
  change (U.val * Matrix.single k k 1 * U.valᴴ : Matrix (Fin 2) (Fin 2) ℂ) i j = _
  fin_cases k <;> fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.single_apply, Fin.sum_univ_two]

private lemma povmOutcomeProb_eq_re_trace (ρ : MState (Fin 2 × Fin 2))
    (Λ : POVM (Fin 2) (Fin 2)) (x : Fin 2) :
    (povmOutcomeProb ρ Λ x : ℝ) = ((Λ.mats x).mat * ρ.traceLeft.m).trace.re := by
  change (⟪Λ.mats x, ρ.traceLeft.M⟫_ℝ) = _
  rw [HermitianMat.inner_eq_re_trace]
  rfl

private lemma postState_m_of_ne_zero (ρ : MState (Fin 2 × Fin 2))
    (Λ : POVM (Fin 2) (Fin 2)) (x : Fin 2) (h : (povmOutcomeProb ρ Λ x : ℝ) ≠ 0) :
    (postState ρ Λ x).m = ((povmOutcomeProb ρ Λ x : ℝ)⁻¹ : ℝ) • unnormPostMat ρ (Λ.mats x) := by
  unfold postState
  split_ifs with h0
  · exact absurd h0 h
  · rfl

/-- The two-outcome projective POVM `{Π_1(θ, φ), Π_2(θ, φ)}` on subsystem `B` from Eq. (5). -/
def projMeasPOVM (θ φ : ℝ) : POVM (Fin 2) (Fin 2) :=
  basisPOVM (projBasisUnitary θ φ)

/-- Auxiliary entropy of a `2 × 2` positive semidefinite Hermitian matrix with trace `p` and
eigenvalues `(p ± u) / 2` (in nats): equals `p * binEntNat ((1 + u / p) / 2)` for `p > 0`. -/
def branchEntNat (p u : ℝ) : ℝ :=
  if p = 0 then 0 else p * binEntNat ((1 + u / p) / 2)

/-- Closed-form conditional entropy (in nats) of `symXState a b d w z` under the projective
measurement Eq. (5) at angle `θ` (`k = cos(2θ)`) and phase `φ = 0` (where off-diagonal
coherence adds constructively as `w + z`). -/
def condEntCurveNat (a b d w z k : ℝ) : ℝ :=
  let c2 := (1 + k) / 2
  let s2 := (1 - k) / 2
  let p0 := (a + b) * c2 + (b + d) * s2
  let p1 := (a + b) * s2 + (b + d) * c2
  let diff0 := (a - b) * c2 + (b - d) * s2
  let diff1 := (a - b) * s2 + (b - d) * c2
  let u0 := Real.sqrt (diff0 ^ 2 + (w + z) ^ 2 * (1 - k ^ 2))
  let u1 := Real.sqrt (diff1 ^ 2 + (w + z) ^ 2 * (1 - k ^ 2))
  branchEntNat p0 u0 + branchEntNat p1 u1

/-- Closed-form conditional entropy (in nats) at `θ = π/4` with optimal phase `φ_opt`
maximizing `|w e^{-iφ} + z e^{iφ}| = |w| + |z|` (matching Eq. (8)). -/
def condEntPi4Nat (a _b d w z : ℝ) : ℝ :=
  let Γ := Real.sqrt ((a - d) ^ 2 + 4 * (|z| + |w|) ^ 2)
  binEntNat ((1 + Γ) / 2)

/-- Paper's Eq. (7) candidate `D₁` (in bits) for `symXState a b d w z`. -/
def paperD1 (a b d w z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (htr : a + 2 * b + d = 1)
    (hw : w ^ 2 ≤ a * d) (hz : z ^ 2 ≤ b * b) : ℝ :=
  let ρ := symXState a b d w z ha hb hd htr hw hz
  (Sᵥₙ ρ.traceRight - Sᵥₙ ρ + condEntCurveNat a b d w z 1) / Real.log 2

/-- Paper's Eq. (8) candidate `D₂` (in bits) for `symXState a b d w z`. -/
def paperD2 (a b d w z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (htr : a + 2 * b + d = 1)
    (hw : w ^ 2 ≤ a * d) (hz : z ^ 2 ≤ b * b) : ℝ :=
  let ρ := symXState a b d w z ha hb hd htr hw hz
  (Sᵥₙ ρ.traceRight - Sᵥₙ ρ + condEntPi4Nat a b d w z) / Real.log 2

/-- Explicit formula for `Sᵥₙ` of a qubit `MState (Fin 2)` with real diagonal entries `p₀, p₁`
and real off-diagonal entry `r`: equals `binEntNat ((1 + √((p₀ - p₁)² + 4 r²)) / 2)`. -/
private lemma qubit_Sᵥₙ_real (ρ : MState (Fin 2)) (p₀ p₁ r : ℝ)
    (hm : ρ.m = ![![(p₀ : ℂ), (r : ℂ)], ![(r : ℂ), (p₁ : ℂ)]]) :
    Sᵥₙ ρ = binEntNat ((1 + Real.sqrt ((p₀ - p₁) ^ 2 + 4 * r ^ 2)) / 2) := by
  have htr_re : (ρ.m).trace.re = 1 := by
    have ht := ρ.tr
    rw [HermitianMat.trace_eq_re_trace] at ht
    exact ht
  have htr : p₀ + p₁ = 1 := by
    rw [hm] at htr_re
    simpa [Matrix.trace, Matrix.diag, Fin.sum_univ_two] using htr_re
  -- Eigenvalues `λ₀, λ₁` of `ρ.M.H` satisfy `λ₀ + λ₁ = 1` and `λ₀² + λ₁² = p₀² + p₁² + 2 r²`
  have hsum : ρ.M.H.eigenvalues 0 + ρ.M.H.eigenvalues 1 = 1 := by
    have ht := ρ.M.H.sum_eigenvalues_eq_trace
    simp only [Fin.sum_univ_two, Fin.isValue] at ht
    have hre := congrArg Complex.re ht
    change ρ.M.H.eigenvalues 0 + ρ.M.H.eigenvalues 1 = (ρ.m).trace.re at hre
    linarith
  have hsq_tr : (ρ.M.H.eigenvalues 0) ^ 2 + (ρ.M.H.eigenvalues 1) ^ 2 =
      p₀ ^ 2 + p₁ ^ 2 + 2 * r ^ 2 := by
    have hU := ρ.M.H.spectral_theorem
    have h1 : (ρ.m * ρ.m).trace =
        ((p₀ ^ 2 + p₁ ^ 2 + 2 * r ^ 2 : ℝ) : ℂ) := by
      rw [hm]
      simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fin.sum_univ_two]
      ring
    have h2 : (ρ.m * ρ.m).trace =
        (((ρ.M.H.eigenvalues 0) ^ 2 + (ρ.M.H.eigenvalues 1) ^ 2 : ℝ) : ℂ) := by
      let U := (ρ.M.H.eigenvectorUnitary : Matrix (Fin 2) (Fin 2) ℂ)
      let D := Matrix.diagonal (RCLike.ofReal ∘ ρ.M.H.eigenvalues : Fin 2 → ℂ)
      have hspec : ρ.m = U * D * Uᴴ := by
        simpa [U, D, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose] using hU
      have hUU : Uᴴ * U = 1 := Matrix.mem_unitaryGroup_iff'.mp ρ.M.H.eigenvectorUnitary.2
      have hsq : ρ.m * ρ.m = U * (D * D) * Uᴴ := by
        rw [hspec]
        calc
          U * D * Uᴴ * (U * D * Uᴴ) = U * D * (Uᴴ * U) * D * Uᴴ := by simp [Matrix.mul_assoc]
          _ = U * (D * D) * Uᴴ := by rw [hUU, Matrix.mul_one]; simp [Matrix.mul_assoc]
      rw [hsq, Matrix.trace_mul_cycle, hUU, Matrix.one_mul]
      simp [D, Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.diagonal, Fin.sum_univ_two]
      ring
    exact_mod_cast h2.symm.trans h1
  have hdiff_sq : (ρ.M.H.eigenvalues 0 - ρ.M.H.eigenvalues 1) ^ 2 =
      (p₀ - p₁) ^ 2 + 4 * r ^ 2 := by
    have h1 : (ρ.M.H.eigenvalues 0 + ρ.M.H.eigenvalues 1) ^ 2 = 1 := by rw [hsum]; norm_num
    have h2 : (p₀ + p₁) ^ 2 = 1 := by rw [htr]; norm_num
    linarith
  have hdiff : |ρ.M.H.eigenvalues 0 - ρ.M.H.eigenvalues 1| =
      Real.sqrt ((p₀ - p₁) ^ 2 + 4 * r ^ 2) := by
    rw [← hdiff_sq, Real.sqrt_sq_eq_abs]
  set u := Real.sqrt ((p₀ - p₁) ^ 2 + 4 * r ^ 2)
  have hS : Sᵥₙ ρ = Real.negMulLog (ρ.M.H.eigenvalues 0) +
      Real.negMulLog (ρ.M.H.eigenvalues 1) := by
    change ∑ i : Fin 2, Real.negMulLog (ρ.M.H.eigenvalues i) = _
    simp [Fin.sum_univ_two]
  rw [hS]
  unfold binEntNat
  have h1m : 1 - (1 + u) / 2 = (1 - u) / 2 := by ring
  rw [h1m]
  rcases le_total (ρ.M.H.eigenvalues 1) (ρ.M.H.eigenvalues 0) with hle | hle
  · have hd : ρ.M.H.eigenvalues 0 - ρ.M.H.eigenvalues 1 = u := by
      rwa [abs_of_nonneg (by linarith)] at hdiff
    have e0 : ρ.M.H.eigenvalues 0 = (1 + u) / 2 := by linarith
    have e1 : ρ.M.H.eigenvalues 1 = (1 - u) / 2 := by linarith
    rw [e0, e1]
  · have hd : ρ.M.H.eigenvalues 1 - ρ.M.H.eigenvalues 0 = u := by
      rw [abs_of_nonpos (by linarith)] at hdiff; linarith
    have e0 : ρ.M.H.eigenvalues 0 = (1 - u) / 2 := by linarith
    have e1 : ρ.M.H.eigenvalues 1 = (1 + u) / 2 := by linarith
    rw [e0, e1, add_comm]

/-- Exact evaluation of `povmHolevo` for `symXState a b d w z` under the real-plane
projective measurement `projMeasPOVM θ 0` (`φ = 0`, `k = cos(2θ)`):
`∑ x, p_x S(ρ_{A|x}) = condEntCurveNat a b d w z (Real.cos (2 * θ))`. -/
theorem symXState_projMeas_phi0_condEnt (a b d w z θ : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (htr : a + 2 * b + d = 1)
    (hw : w ^ 2 ≤ a * d) (hz : z ^ 2 ≤ b * b) :
    let ρ := symXState a b d w z ha hb hd htr hw hz
    let Λ := projMeasPOVM θ 0
    ∑ x : Fin 2, (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x) =
      condEntCurveNat a b d w z (Real.cos (2 * θ)) := by
  intro ρ Λ
  have hm : ρ.m = xStateMat a b b d w z := symXState_m a b d w z ha hb hd htr hw hz
  have hc2 : Real.cos θ ^ 2 = (1 + Real.cos (2 * θ)) / 2 := by
    have := Real.cos_two_mul θ; linarith
  have hs2 : Real.sin θ ^ 2 = (1 - Real.cos (2 * θ)) / 2 := by
    have := Real.cos_two_mul' θ
    have hsc := Real.cos_sq_add_sin_sq θ
    linarith
  have h2sc : 2 * Real.sin θ * Real.cos θ = Real.sin (2 * θ) := (Real.sin_two_mul θ).symm
  have hsin2_sq : Real.sin (2 * θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by
    have := Real.sin_sq_add_cos_sq (2 * θ); linarith
  -- Compute `unnormPostMat ρ (Λ.mats x)` for `x = 0, 1`
  have hU0 : unnormPostMat ρ (Λ.mats 0) =
      ![![((a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2 : ℝ) : ℂ),
          (((w + z) * (Real.sin θ * Real.cos θ) : ℝ) : ℂ)],
        ![(((w + z) * (Real.sin θ * Real.cos θ) : ℝ) : ℂ),
          ((b * Real.cos θ ^ 2 + d * Real.sin θ ^ 2 : ℝ) : ℂ)]] := by
    ext i j
    rw [unnormPostMat_apply, hm]
    simp only [Fin.sum_univ_two, Λ, projMeasPOVM, basisPOVM, basisEffect_entry]
    fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, xStateMat, projBasisUnitary, projBasisMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add,
        Complex.ofReal_zero, Complex.exp_zero, one_mul, Complex.star_def,
        Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_pow]
      ring
  have hU1 : unnormPostMat ρ (Λ.mats 1) =
      ![![((a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2 : ℝ) : ℂ),
          ((-(w + z) * (Real.sin θ * Real.cos θ) : ℝ) : ℂ)],
        ![((-(w + z) * (Real.sin θ * Real.cos θ) : ℝ) : ℂ),
          ((b * Real.sin θ ^ 2 + d * Real.cos θ ^ 2 : ℝ) : ℂ)]] := by
    ext i j
    rw [unnormPostMat_apply, hm]
    simp only [Fin.sum_univ_two, Λ, projMeasPOVM, basisPOVM, basisEffect_entry]
    fin_cases i <;> fin_cases j <;>
    · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, xStateMat, projBasisUnitary, projBasisMat,
        Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero, zero_add,
        Complex.ofReal_zero, Complex.exp_zero, one_mul, Complex.star_def, map_neg,
        Complex.conj_ofReal, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
        Complex.ofReal_pow]
      ring
  have hp0 : (povmOutcomeProb ρ Λ 0 : ℝ) =
      (a + b) * ((1 + Real.cos (2 * θ)) / 2) + (b + d) * ((1 - Real.cos (2 * θ)) / 2) := by
    have hmarg := (symXState_marginals_eq a b d w z ha hb hd htr hw hz).2.1
    have heq : ρ.traceLeft = ρ.traceRight :=
      (symXState_marginals_eq a b d w z ha hb hd htr hw hz).1.symm
    rw [povmOutcomeProb_eq_re_trace, heq, hmarg]
    simp only [Λ, projMeasPOVM, basisPOVM, Matrix.trace, Matrix.diag, Matrix.mul_apply,
      Fin.sum_univ_two, basisEffect_entry, projBasisUnitary, projBasisMat,
      Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, Complex.ofReal_zero,
      zero_mul, Complex.exp_zero, one_mul, mul_zero, add_zero, zero_add,
      Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, ← Complex.ofReal_add,
      Complex.ofReal_re]
    nlinarith [hc2, hs2]
  have hp1 : (povmOutcomeProb ρ Λ 1 : ℝ) =
      (a + b) * ((1 - Real.cos (2 * θ)) / 2) + (b + d) * ((1 + Real.cos (2 * θ)) / 2) := by
    have hsum : (povmOutcomeProb ρ Λ 0 : ℝ) + (povmOutcomeProb ρ Λ 1 : ℝ) = 1 := by
      have hs : ∑ x : Fin 2, (povmOutcomeProb ρ Λ x : ℝ) = 1 := (povmOutcomeProb ρ Λ).normalized
      rw [Fin.sum_univ_two] at hs
      exact hs
    linarith
  -- Now evaluate both branches `x = 0` and `x = 1`
  rw [Fin.sum_univ_two]
  unfold condEntCurveNat branchEntNat
  dsimp only
  congr 1
  · -- Branch 0
    by_cases h0 : (povmOutcomeProb ρ Λ 0 : ℝ) = 0
    · rw [h0, zero_mul]
      have h0' : (a + b) * ((1 + Real.cos (2 * θ)) / 2) +
          (b + d) * ((1 - Real.cos (2 * θ)) / 2) = 0 := by linarith
      simp [h0']
    · have h0' : (a + b) * ((1 + Real.cos (2 * θ)) / 2) +
          (b + d) * ((1 - Real.cos (2 * θ)) / 2) ≠ 0 := by rwa [← hp0]
      simp only [h0', ↓reduceIte]
      have hpost0 : (postState ρ Λ 0).m =
          ![![(((a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) / (povmOutcomeProb ρ Λ 0 : ℝ) : ℝ) : ℂ),
              ((((w + z) * (Real.sin θ * Real.cos θ)) / (povmOutcomeProb ρ Λ 0 : ℝ) : ℝ) : ℂ)],
            ![((((w + z) * (Real.sin θ * Real.cos θ)) / (povmOutcomeProb ρ Λ 0 : ℝ) : ℝ) : ℂ),
              (((b * Real.cos θ ^ 2 + d * Real.sin θ ^ 2) / (povmOutcomeProb ρ Λ 0 : ℝ) : ℝ) : ℂ)]] := by
        rw [postState_m_of_ne_zero ρ Λ 0 h0, hU0]
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [Complex.real_smul, div_eq_inv_mul]; try ring)
      rw [qubit_Sᵥₙ_real (postState ρ Λ 0) _ _ _ hpost0]
      set p₀ := (povmOutcomeProb ρ Λ 0 : ℝ)
      have hp0_pos : 0 < p₀ := lt_of_le_of_ne (povmOutcomeProb ρ Λ 0).zero_le (Ne.symm h0)
      have h4sc : 4 * (Real.sin θ * Real.cos θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by
        calc
          4 * (Real.sin θ * Real.cos θ) ^ 2 = (2 * Real.sin θ * Real.cos θ) ^ 2 := by ring
          _ = Real.sin (2 * θ) ^ 2 := by rw [h2sc]
          _ = 1 - Real.cos (2 * θ) ^ 2 := hsin2_sq
      have hrad :
          ((a * Real.cos θ ^ 2 + b * Real.sin θ ^ 2) / p₀ -
            (b * Real.cos θ ^ 2 + d * Real.sin θ ^ 2) / p₀) ^ 2 +
            4 * (((w + z) * (Real.sin θ * Real.cos θ)) / p₀) ^ 2 =
          (((a - b) * ((1 + Real.cos (2 * θ)) / 2) +
            (b - d) * ((1 - Real.cos (2 * θ)) / 2)) ^ 2 +
            (w + z) ^ 2 * (1 - Real.cos (2 * θ) ^ 2)) / p₀ ^ 2 := by
        rw [show 4 * (((w + z) * (Real.sin θ * Real.cos θ)) / p₀) ^ 2 =
            (w + z) ^ 2 * (4 * (Real.sin θ * Real.cos θ) ^ 2) / p₀ ^ 2 by ring,
          h4sc, hc2, hs2]
        field_simp [ne_of_gt hp0_pos]
        ring
      have hrad_nn : 0 ≤ ((a - b) * ((1 + Real.cos (2 * θ)) / 2) +
            (b - d) * ((1 - Real.cos (2 * θ)) / 2)) ^ 2 +
            (w + z) ^ 2 * (1 - Real.cos (2 * θ) ^ 2) :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (Real.cos_sq_le_one (2 * θ))))
      rw [hrad, Real.sqrt_div hrad_nn, Real.sqrt_sq (le_of_lt hp0_pos), hp0]
  · -- Branch 1
    by_cases h1 : (povmOutcomeProb ρ Λ 1 : ℝ) = 0
    · rw [h1, zero_mul]
      have h1' : (a + b) * ((1 - Real.cos (2 * θ)) / 2) +
          (b + d) * ((1 + Real.cos (2 * θ)) / 2) = 0 := by linarith
      simp [h1']
    · have h1' : (a + b) * ((1 - Real.cos (2 * θ)) / 2) +
          (b + d) * ((1 + Real.cos (2 * θ)) / 2) ≠ 0 := by rwa [← hp1]
      simp only [h1', ↓reduceIte]
      have hpost1 : (postState ρ Λ 1).m =
          ![![(((a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2) / (povmOutcomeProb ρ Λ 1 : ℝ) : ℝ) : ℂ),
              (((-(w + z) * (Real.sin θ * Real.cos θ)) / (povmOutcomeProb ρ Λ 1 : ℝ) : ℝ) : ℂ)],
            ![(((-(w + z) * (Real.sin θ * Real.cos θ)) / (povmOutcomeProb ρ Λ 1 : ℝ) : ℝ) : ℂ),
              (((b * Real.sin θ ^ 2 + d * Real.cos θ ^ 2) / (povmOutcomeProb ρ Λ 1 : ℝ) : ℝ) : ℂ)]] := by
        rw [postState_m_of_ne_zero ρ Λ 1 h1, hU1]
        ext i j
        fin_cases i <;> fin_cases j <;>
          (simp [Complex.real_smul, div_eq_inv_mul]; try ring)
      rw [qubit_Sᵥₙ_real (postState ρ Λ 1) _ _ _ hpost1]
      set p₁ := (povmOutcomeProb ρ Λ 1 : ℝ)
      have hp1_pos : 0 < p₁ := lt_of_le_of_ne (povmOutcomeProb ρ Λ 1).zero_le (Ne.symm h1)
      have h4sc : 4 * (Real.sin θ * Real.cos θ) ^ 2 = 1 - Real.cos (2 * θ) ^ 2 := by
        calc
          4 * (Real.sin θ * Real.cos θ) ^ 2 = (2 * Real.sin θ * Real.cos θ) ^ 2 := by ring
          _ = Real.sin (2 * θ) ^ 2 := by rw [h2sc]
          _ = 1 - Real.cos (2 * θ) ^ 2 := hsin2_sq
      have hrad :
          ((a * Real.sin θ ^ 2 + b * Real.cos θ ^ 2) / p₁ -
            (b * Real.sin θ ^ 2 + d * Real.cos θ ^ 2) / p₁) ^ 2 +
            4 * (((-(w + z) * (Real.sin θ * Real.cos θ)) / p₁) ^ 2) =
          (((a - b) * ((1 - Real.cos (2 * θ)) / 2) +
            (b - d) * ((1 + Real.cos (2 * θ)) / 2)) ^ 2 +
            (w + z) ^ 2 * (1 - Real.cos (2 * θ) ^ 2)) / p₁ ^ 2 := by
        rw [show 4 * (((-(w + z) * (Real.sin θ * Real.cos θ)) / p₁) ^ 2) =
            (w + z) ^ 2 * (4 * (Real.sin θ * Real.cos θ) ^ 2) / p₁ ^ 2 by ring,
          h4sc, hc2, hs2]
        field_simp [ne_of_gt hp1_pos]
        ring
      have hrad_nn : 0 ≤ ((a - b) * ((1 - Real.cos (2 * θ)) / 2) +
            (b - d) * ((1 + Real.cos (2 * θ)) / 2)) ^ 2 +
            (w + z) ^ 2 * (1 - Real.cos (2 * θ) ^ 2) :=
        add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg _)
          (sub_nonneg.mpr (Real.cos_sq_le_one (2 * θ))))
      rw [hrad, Real.sqrt_div hrad_nn, Real.sqrt_sq (le_of_lt hp1_pos), hp1]

/-- Exact evaluation at `θ = π/4, φ = π/2` (where `w` and `z` combine with opposite sign `w - z`),
giving `condEntPi4Nat` whenever `w * z ≤ 0`. -/
theorem symXState_projMeas_pi4_condEnt_exists (a b d w z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (htr : a + 2 * b + d = 1)
    (hw : w ^ 2 ≤ a * d) (hz : z ^ 2 ≤ b * b) :
    let ρ := symXState a b d w z ha hb hd htr hw hz
    ∃ φ : ℝ,
      ∑ x : Fin 2, (povmOutcomeProb ρ (projMeasPOVM (Real.pi / 4) φ) x : ℝ) *
        Sᵥₙ (postState ρ (projMeasPOVM (Real.pi / 4) φ) x) =
      condEntPi4Nat a b d w z := by
  intro ρ
  rcases le_total 0 (w * z) with hsame | hopp
  · -- Same sign: `φ = 0` achieves `|w + z| = |w| + |z|`
    refine ⟨0, ?_⟩
    rw [symXState_projMeas_phi0_condEnt a b d w z (Real.pi / 4) ha hb hd htr hw hz]
    have hcos : Real.cos (2 * (Real.pi / 4)) = 0 := by
      rw [show 2 * (Real.pi / 4) = Real.pi / 2 by ring, Real.cos_pi_div_two]
    rw [hcos]
    unfold condEntCurveNat condEntPi4Nat branchEntNat
    dsimp only
    have hp : (a + b) * ((1 + (0 : ℝ)) / 2) + (b + d) * ((1 - (0 : ℝ)) / 2) = 1 / 2 := by
      linarith
    have hp' : (a + b) * ((1 - (0 : ℝ)) / 2) + (b + d) * ((1 + (0 : ℝ)) / 2) = 1 / 2 := by
      linarith
    have hdiff : (a - b) * ((1 + (0 : ℝ)) / 2) + (b - d) * ((1 - (0 : ℝ)) / 2) = (a - d) / 2 := by
      ring
    have hdiff' : (a - b) * ((1 - (0 : ℝ)) / 2) + (b - d) * ((1 + (0 : ℝ)) / 2) = (a - d) / 2 := by
      ring
    have habs : (w + z) ^ 2 = (|z| + |w|) ^ 2 := by
      have h1 : |w * z| = w * z := abs_of_nonneg hsame
      rw [abs_mul] at h1
      nlinarith [sq_abs w, sq_abs z]
    rw [hp, hp', hdiff, hdiff', habs]
    have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte]
    have hsq : ((a - d) / 2) ^ 2 + (|z| + |w|) ^ 2 * (1 - (0 : ℝ) ^ 2) =
        ((a - d) ^ 2 + 4 * (|z| + |w|) ^ 2) / 4 := by ring
    rw [hsq, Real.sqrt_div (by positivity), show Real.sqrt 4 = 2 by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
    ring_nf
  · -- Opposite signs: `φ = π/2` achieves `|w - z| = |w| + |z|` via `e^{i π/2} = i`
    refine ⟨Real.pi / 2, ?_⟩
    set Λ := projMeasPOVM (Real.pi / 4) (Real.pi / 2)
    have hm : ρ.m = xStateMat a b b d w z := symXState_m a b d w z ha hb hd htr hw hz
    have hcos4 : Real.cos (Real.pi / 4) = Real.sqrt 2 / 2 := Real.cos_pi_div_four
    have hsin4 : Real.sin (Real.pi / 4) = Real.sqrt 2 / 2 := Real.sin_pi_div_four
    have hexp : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
      rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin,
        Real.cos_pi_div_two, Real.sin_pi_div_two]
      simp
    have hs2 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) = 1 / 2 := by
      rw [← Complex.ofReal_mul]
      have hreal : (Real.sqrt 2 / 2) * (Real.sqrt 2 / 2) = 1 / 2 := by
        have := Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)
        nlinarith
      rw [hreal]; push_cast; ring
    have hU0 : unnormPostMat ρ (Λ.mats 0) =
        ![![(((a + b) / 2 : ℝ) : ℂ), ((((w - z) / 2 : ℝ) : ℂ) * Complex.I)],
          ![(-(((w - z) / 2 : ℝ) : ℂ) * Complex.I), (((b + d) / 2 : ℝ) : ℂ)]] := by
      ext i j
      rw [unnormPostMat_apply, hm]
      simp only [Fin.sum_univ_two, Λ, projMeasPOVM, basisPOVM, basisEffect_entry]
      fin_cases i <;> fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, xStateMat, projBasisUnitary, projBasisMat,
          hcos4, hsin4, hexp, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
          zero_add, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        ring_nf; (try rw [hsq]); (try rw [Complex.I_sq]); ring
    have hU1 : unnormPostMat ρ (Λ.mats 1) =
        ![![(((a + b) / 2 : ℝ) : ℂ), (-(((w - z) / 2 : ℝ) : ℂ) * Complex.I)],
          ![((((w - z) / 2 : ℝ) : ℂ) * Complex.I), (((b + d) / 2 : ℝ) : ℂ)]] := by
      ext i j
      rw [unnormPostMat_apply, hm]
      simp only [Fin.sum_univ_two, Λ, projMeasPOVM, basisPOVM, basisEffect_entry]
      fin_cases i <;> fin_cases j <;>
      · simp only [Fin.zero_eta, Fin.mk_one, Fin.isValue, xStateMat, projBasisUnitary, projBasisMat,
          hcos4, hsin4, hexp, Matrix.cons_val_zero, Matrix.cons_val_one, zero_mul, add_zero,
          zero_add, Complex.star_def, map_neg, map_mul, Complex.conj_I, Complex.conj_ofReal]
        push_cast
        have hsq : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by
          rw [← Complex.ofReal_pow, Real.sq_sqrt (by norm_num)]; norm_num
        ring_nf; (try rw [hsq]); (try rw [Complex.I_sq]); ring
    have hp0 : (povmOutcomeProb ρ Λ 0 : ℝ) = 1 / 2 := by
      have hmarg := (symXState_marginals_eq a b d w z ha hb hd htr hw hz).2.1
      have heq : ρ.traceLeft = ρ.traceRight :=
        (symXState_marginals_eq a b d w z ha hb hd htr hw hz).1.symm
      rw [povmOutcomeProb_eq_re_trace, heq, hmarg]
      simp only [Λ, projMeasPOVM, basisPOVM, Matrix.trace, Matrix.diag, Matrix.mul_apply,
        Fin.sum_univ_two, basisEffect_entry, projBasisUnitary, projBasisMat, hcos4, hsin4, hexp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue, mul_zero, add_zero, zero_add,
        Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      have hI : Complex.I * -Complex.I = 1 := by
        rw [mul_neg, Complex.I_mul_I, neg_neg]
      have hre1 : ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((Real.sqrt 2 / 2 : ℝ) : ℂ) * ((a + b : ℝ) : ℂ) =
          (((a + b) / 2 : ℝ) : ℂ) := by rw [hs2]; push_cast; ring
      have hre2 : Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ) *
          (-Complex.I * ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * ((b + d : ℝ) : ℂ) =
          (((b + d) / 2 : ℝ) : ℂ) := by
        calc
          _ = (Complex.I * -Complex.I) * (((Real.sqrt 2 / 2 : ℝ) : ℂ) *
                ((Real.sqrt 2 / 2 : ℝ) : ℂ)) * ((b + d : ℝ) : ℂ) := by ring
          _ = (((b + d) / 2 : ℝ) : ℂ) := by rw [hI, hs2]; push_cast; ring
      rw [hre1, hre2, ← Complex.ofReal_add, Complex.ofReal_re]
      linarith
    have hp1 : (povmOutcomeProb ρ Λ 1 : ℝ) = 1 / 2 := by
      have hs : ∑ x : Fin 2, (povmOutcomeProb ρ Λ x : ℝ) = 1 := (povmOutcomeProb ρ Λ).normalized
      rw [Fin.sum_univ_two] at hs
      linarith
    -- Phase-conjugate `postState ρ Λ x` by `diag(1, i)` so it becomes real-symmetric, preserving `Sᵥₙ`!
    let V : Matrix.unitaryGroup (Fin 2) ℂ :=
      ⟨![![1, 0], ![0, Complex.I]], by
        rw [Matrix.mem_unitaryGroup_iff']
        ext i j
        fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]⟩
    have hS_conj : ∀ (σ : MState (Fin 2)), Sᵥₙ σ = Sᵥₙ (σ.uConj V) := fun σ =>
      (congrArg Hₛ (MState.uConj_spectrum_eq σ V)).symm
    have habs : (w - z) ^ 2 = (|z| + |w|) ^ 2 := by
      have h1 : |w * z| = -(w * z) := abs_of_nonpos hopp
      rw [abs_mul] at h1
      nlinarith [sq_abs w, sq_abs z]
    have hS0 : Sᵥₙ (postState ρ Λ 0) = condEntPi4Nat a b d w z := by
      rw [hS_conj (postState ρ Λ 0)]
      have hne : (povmOutcomeProb ρ Λ 0 : ℝ) ≠ 0 := by rw [hp0]; norm_num
      have hpm : (postState ρ Λ 0).m = (2 : ℝ) • unnormPostMat ρ (Λ.mats 0) := by
        rw [postState_m_of_ne_zero ρ Λ 0 hne, hp0]
        norm_num
      have hconj_m : ((postState ρ Λ 0).uConj V).m =
          ![![((a + b : ℝ) : ℂ), ((w - z : ℝ) : ℂ)],
            ![((w - z : ℝ) : ℂ), ((b + d : ℝ) : ℂ)]] := by
        change V.1 * (postState ρ Λ 0).m * V.1ᴴ = _
        rw [hpm, hU0]
        ext i j
        fin_cases i <;> fin_cases j <;>
        · simp [V, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
          ring_nf; (try rw [Complex.I_sq]); try ring
      rw [qubit_Sᵥₙ_real ((postState ρ Λ 0).uConj V) (a + b) (b + d) (w - z) hconj_m]
      unfold condEntPi4Nat
      have heq_rad : ((a + b) - (b + d)) ^ 2 + 4 * (w - z) ^ 2 =
          (a - d) ^ 2 + 4 * (|z| + |w|) ^ 2 := by rw [habs]; ring
      rw [heq_rad]
    have hS1 : Sᵥₙ (postState ρ Λ 1) = condEntPi4Nat a b d w z := by
      rw [hS_conj (postState ρ Λ 1)]
      have hne : (povmOutcomeProb ρ Λ 1 : ℝ) ≠ 0 := by rw [hp1]; norm_num
      have hpm : (postState ρ Λ 1).m = (2 : ℝ) • unnormPostMat ρ (Λ.mats 1) := by
        rw [postState_m_of_ne_zero ρ Λ 1 hne, hp1]
        norm_num
      have hconj_m : ((postState ρ Λ 1).uConj V).m =
          ![![((a + b : ℝ) : ℂ), ((-(w - z) : ℝ) : ℂ)],
            ![((-(w - z) : ℝ) : ℂ), ((b + d : ℝ) : ℂ)]] := by
        change V.1 * (postState ρ Λ 1).m * V.1ᴴ = _
        rw [hpm, hU1]
        ext i j
        fin_cases i <;> fin_cases j <;>
        · simp [V, Matrix.mul_apply, Fin.sum_univ_two, Complex.real_smul]
          ring_nf; (try rw [Complex.I_sq]); try ring
      rw [qubit_Sᵥₙ_real ((postState ρ Λ 1).uConj V) (a + b) (b + d) (-(w - z)) hconj_m]
      unfold condEntPi4Nat
      have heq_rad : ((a + b) - (b + d)) ^ 2 + 4 * (-(w - z)) ^ 2 =
          (a - d) ^ 2 + 4 * (|z| + |w|) ^ 2 := by rw [neg_sq, habs]; ring
      rw [heq_rad]
    rw [Fin.sum_univ_two, hp0, hp1, hS0, hS1]
    ring

/-- **Eq. (7) algebraic form**: `condEntCurveNat a b d w z 1 / ln 2` matches Eq. (7)'s explicit
conditional entropy `-a log₂(a/(a+b)) - b log₂(b/(a+b)) - d log₂(d/(b+d)) - b log₂(b/(d+b))`
for all `a + b > 0` and `b + d > 0`. -/
theorem condEntCurveNat_at_one_eq_eq7 {a b d w z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (hab : 0 < a + b) (hbd : 0 < b + d) :
    condEntCurveNat a b d w z 1 =
      Real.negMulLog a + Real.negMulLog b - Real.negMulLog (a + b) +
      (Real.negMulLog d + Real.negMulLog b - Real.negMulLog (b + d)) := by
  unfold condEntCurveNat branchEntNat
  dsimp only
  have hp0 : (a + b) * ((1 + (1 : ℝ)) / 2) + (b + d) * ((1 - (1 : ℝ)) / 2) = a + b := by ring
  have hp1 : (a + b) * ((1 - (1 : ℝ)) / 2) + (b + d) * ((1 + (1 : ℝ)) / 2) = b + d := by ring
  have hd0 : (a - b) * ((1 + (1 : ℝ)) / 2) + (b - d) * ((1 - (1 : ℝ)) / 2) = a - b := by ring
  have hd1 : (a - b) * ((1 - (1 : ℝ)) / 2) + (b - d) * ((1 + (1 : ℝ)) / 2) = b - d := by ring
  rw [hp0, hp1, hd0, hd1]
  simp only [one_pow, sub_self, mul_zero, add_zero, Real.sqrt_sq_eq_abs,
    ne_of_gt hab, ne_of_gt hbd, ↓reduceIte]
  have hbranch : ∀ x y : ℝ, 0 ≤ x → 0 ≤ y → 0 < x + y →
      (x + y) * binEntNat ((1 + |x - y| / (x + y)) / 2) =
        Real.negMulLog x + Real.negMulLog y - Real.negMulLog (x + y) := by
    intro x y hx hy hxy
    have hxy_ne : x + y ≠ 0 := ne_of_gt hxy
    unfold binEntNat
    have hscale : ∀ t : ℝ, 0 ≤ t →
        (x + y) * Real.negMulLog (t / (x + y)) =
          Real.negMulLog t + t * Real.log (x + y) := by
      intro t ht
      rcases eq_or_lt_of_le ht with rfl | htpos
      · simp [Real.negMulLog]
      · unfold Real.negMulLog
        rw [Real.log_div (ne_of_gt htpos) hxy_ne]
        field_simp [hxy_ne]
        ring
    rcases le_total y x with h | h
    · rw [abs_of_nonneg (by linarith)]
      have e1 : (1 + (x - y) / (x + y)) / 2 = x / (x + y) := by field_simp [hxy_ne]; ring
      have e2 : 1 - x / (x + y) = y / (x + y) := by field_simp [hxy_ne]; ring
      rw [e1, e2, mul_add, hscale x hx, hscale y hy]
      unfold Real.negMulLog; ring
    · rw [abs_of_nonpos (by linarith)]
      have e1 : (1 + -(x - y) / (x + y)) / 2 = y / (x + y) := by field_simp [hxy_ne]; ring
      have e2 : 1 - y / (x + y) = x / (x + y) := by field_simp [hxy_ne]; ring
      rw [e1, e2, mul_add, hscale y hy, hscale x hx]
      unfold Real.negMulLog; ring
  rw [hbranch a b ha hb hab, hbranch b d hb hd hbd]
  ring

/-- **Universal upper bound (`D_bit ≤ min(D₁, D₂)`)** for every valid symmetric X-state Eq. (2):
both `D₁` (Eq. (7)) and `D₂` (Eq. (8)) are always upper bounds on the true quantum discord
`DiscordUpper12.D_bit` (and even on the projective-measurement discord). -/
theorem symXState_quantumDiscord_le_min_D1_D2 (a b d w z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hd : 0 ≤ d) (htr : a + 2 * b + d = 1)
    (hw : w ^ 2 ≤ a * d) (hz : z ^ 2 ≤ b * b) :
    D_bit (symXState a b d w z ha hb hd htr hw hz) ≤
      min (paperD1 a b d w z ha hb hd htr hw hz)
          (paperD2 a b d w z ha hb hd htr hw hz) := by
  set ρ := symXState a b d w z ha hb hd htr hw hz
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmarg : Sᵥₙ ρ.traceLeft = Sᵥₙ ρ.traceRight :=
    congrArg Sᵥₙ (symXState_marginals_eq a b d w z ha hb hd htr hw hz).1.symm
  have hupper : ∀ Λ : POVM (Fin 2) (Fin 2),
      quantumDiscord ρ ≤ Sᵥₙ ρ.traceRight - Sᵥₙ ρ +
        ∑ x : Fin 2, (povmOutcomeProb ρ Λ x : ℝ) * Sᵥₙ (postState ρ Λ x) := by
    intro Λ
    have hle := qMutualInfo_qcState_le_classicalCorr ρ Λ
    rw [qMutualInfo_qcState_eq_povmHolevo] at hle
    unfold povmHolevo at hle
    unfold quantumDiscord qMutualInfo
    rw [hmarg]
    linarith
  apply le_min
  · -- `D_bit ρ ≤ paperD1` via `projMeasPOVM 0 0`
    unfold D_bit paperD1
    apply div_le_div_of_nonneg_right _ (le_of_lt hlog2)
    have h := hupper (projMeasPOVM 0 0)
    have hev := symXState_projMeas_phi0_condEnt a b d w z 0 ha hb hd htr hw hz
    simp only [mul_zero, Real.cos_zero] at hev
    linarith
  · -- `D_bit ρ ≤ paperD2` via `projMeasPOVM (π/4) φ`
    unfold D_bit paperD2
    apply div_le_div_of_nonneg_right _ (le_of_lt hlog2)
    rcases symXState_projMeas_pi4_condEnt_exists a b d w z ha hb hd htr hw hz with ⟨φ, hφ⟩
    have h := hupper (projMeasPOVM (Real.pi / 4) φ)
    linarith

/-- **Exactness on the Bell-diagonal subclass `a = d` (`s001`)**:
When `a = d`, the symmetric X-state Eq. (2) is Bell-diagonal and Eq. (6)
`D_bit ρ = min(D₁, D₂)` holds with exact equality. -/
theorem symXState_bellDiag_eq_min_D1_D2 (a b w z : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (htr : a + 2 * b + a = 1)
    (hw : w ^ 2 ≤ a * a) (hz : z ^ 2 ≤ b * b) :
    D_bit (symXState a b a w z ha hb ha htr hw hz) =
      min (paperD1 a b a w z ha hb ha htr hw hz)
          (paperD2 a b a w z ha hb ha htr hw hz) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hwa : |w| ≤ a := by
    have : |w| ^ 2 ≤ a ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg w]
  have hzb : |z| ≤ b := by
    have : |z| ^ 2 ≤ b ^ 2 := by rw [sq_abs]; linarith
    nlinarith [abs_nonneg z]
  let ρ := symXState a b a w z ha hb ha htr hw hz
  let ρB := bellDiagState (2 * (w + z)) (2 * (z - w)) (2 * (a - b))
    (by have := (abs_le.mp hwa).1; linarith)
    (by have := (abs_le.mp hwa).2; linarith)
    (by have := (abs_le.mp hzb).1; linarith)
    (by have := (abs_le.mp hzb).2; linarith)
  have hEq : ρ = ρB := by
    apply MState.ext_m
    rw [symXState_m, bellDiagState_m]
    have e1 : (1 + 2 * (a - b)) / 4 = a := by linarith
    have e2 : (1 - 2 * (a - b)) / 4 = b := by linarith
    have e3 : (2 * (w + z) - 2 * (z - w)) / 4 = w := by ring
    have e4 : (2 * (w + z) + 2 * (z - w)) / 4 = z := by ring
    rw [e1, e2, e3, e4]
  have hle := symXState_quantumDiscord_le_min_D1_D2 a b a w z ha hb ha htr hw hz
  refine le_antisymm hle ?_
  -- Show `min(D₁, D₂) ≤ D_bit ρ` using `bellDiag_classicalCorr` (`c = 2 max(|a-b|, |z|+|w|)`)
  have hJ : classicalCorr ρ = Real.log 2 - binEntNat ((1 + 2 * max |a - b| (|z| + |w|)) / 2) := by
    rw [hEq, bellDiag_classicalCorr]
    congr 2
    have hsum : max |w + z| |z - w| = |z| + |w| := by
      rcases le_total w 0 with h1 | h1 <;> rcases le_total z 0 with h2 | h2
      · rw [abs_of_nonpos h1, abs_of_nonpos h2, abs_of_nonpos (by linarith),
          max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
      · rw [abs_of_nonpos h1, abs_of_nonneg h2, abs_of_nonneg (by linarith : 0 ≤ z - w),
          max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
      · rw [abs_of_nonneg h1, abs_of_nonpos h2, abs_of_nonpos (by linarith : z - w ≤ 0),
          max_eq_right (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
      · rw [abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg (by linarith),
          max_eq_left (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    have h2m : max |2 * (w + z)| (max |2 * (z - w)| |2 * (a - b)|) =
        2 * max |a - b| (|z| + |w|) := by
      rw [show |2 * (w + z)| = 2 * |w + z| by rw [abs_mul]; norm_num]
      rw [show |2 * (z - w)| = 2 * |z - w| by rw [abs_mul]; norm_num]
      rw [show |2 * (a - b)| = 2 * |a - b| by rw [abs_mul]; norm_num]
      rw [← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2),
        ← mul_max_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 2)]
      congr 1
      calc
        max |w + z| (max |z - w| |a - b|) = max (max |w + z| |z - w|) |a - b| := by rw [max_assoc]
        _ = max (|z| + |w|) |a - b| := by rw [hsum]
        _ = max |a - b| (|z| + |w|) := max_comm _ _
    rw [h2m]
  have hS_marg : Sᵥₙ ρ.traceRight = Real.log 2 := by
    have h := (symXState_marginals_eq a b a w z ha hb ha htr hw hz).2.2
    rw [h, show a + b = 1 / 2 by linarith]
    unfold binEntNat Real.negMulLog
    rw [show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, one_div, Real.log_inv]
    ring
  have hS_margL : Sᵥₙ ρ.traceLeft = Real.log 2 := by
    rw [← (symXState_marginals_eq a b a w z ha hb ha htr hw hz).1, hS_marg]
  have hD_eq : quantumDiscord ρ =
      Sᵥₙ ρ.traceRight - Sᵥₙ ρ + binEntNat ((1 + 2 * max |a - b| (|z| + |w|)) / 2) := by
    unfold quantumDiscord qMutualInfo
    rw [hJ, hS_margL]
    ring
  have hcond1 : condEntCurveNat a b a w z 1 = binEntNat ((1 + 2 * |a - b|) / 2) := by
    unfold condEntCurveNat branchEntNat
    dsimp only
    have hp : (a + b) * ((1 + (1 : ℝ)) / 2) + (b + a) * ((1 - (1 : ℝ)) / 2) = 1 / 2 := by linarith
    have hp' : (a + b) * ((1 - (1 : ℝ)) / 2) + (b + a) * ((1 + (1 : ℝ)) / 2) = 1 / 2 := by linarith
    have hd0 : (a - b) * ((1 + (1 : ℝ)) / 2) + (b - a) * ((1 - (1 : ℝ)) / 2) = a - b := by ring
    have hd1 : (a - b) * ((1 - (1 : ℝ)) / 2) + (b - a) * ((1 + (1 : ℝ)) / 2) = b - a := by ring
    rw [hp, hp', hd0, hd1]
    have hne : (1 / 2 : ℝ) ≠ 0 := by norm_num
    simp only [one_pow, sub_self, mul_zero, add_zero, Real.sqrt_sq_eq_abs, hne, ↓reduceIte]
    have habs : |b - a| = |a - b| := abs_sub_comm b a
    rw [habs]
    have hdiv : |a - b| / (1 / 2 : ℝ) = 2 * |a - b| := by ring
    rw [hdiv]; ring
  have hcond2 : condEntPi4Nat a b a w z = binEntNat ((1 + 2 * (|z| + |w|)) / 2) := by
    unfold condEntPi4Nat
    rw [sub_self, zero_pow (by norm_num), zero_add]
    have hsq : Real.sqrt (4 * (|z| + |w|) ^ 2) = 2 * (|z| + |w|) := by
      rw [show 4 * (|z| + |w|) ^ 2 = (2 * (|z| + |w|)) ^ 2 by ring,
        Real.sqrt_sq (by positivity)]
    rw [hsq]
  unfold D_bit paperD1 paperD2
  rw [hD_eq, hcond1, hcond2]
  rcases le_total (|z| + |w|) |a - b| with hle' | hle'
  · rw [max_eq_left hle']
    exact min_le_left _ _
  · rw [max_eq_right hle']
    exact min_le_right _ _

/-! ## Section 3: Confirmed Erratum `e001` — Explicit Counterexample to Eq. (6) -/

/-- Elementary 3-term `atanh` rational bounds for `ln((1 + t)/(1 - t))` on `(0, 1)`:
`2(t + t³/3 + t⁵/5) < ln((1 + t)/(1 - t)) < 2(t + t³/3 + t⁵/5 + t⁷/(7(1 - t²)))`. -/
private lemma log_ratio_bounds {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * (t + t ^ 3 / 3 + t ^ 5 / 5) < Real.log ((1 + t) / (1 - t)) ∧
    Real.log ((1 + t) / (1 - t)) <
      2 * (t + t ^ 3 / 3 + t ^ 5 / 5 + t ^ 7 / (7 * (1 - t ^ 2))) := by
  have hderiv_log : ∀ x ∈ Set.Icc (0 : ℝ) t,
      HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - x ^ 2)) x := by
    intro x hx
    have h1p : 0 < 1 + x := by linarith [hx.1]
    have h1m : 0 < 1 - x := by linarith [hx.2]
    have hq : HasDerivAt (fun u => (1 + u) / (1 - u))
        ((1 * (1 - x) - (1 + x) * (-1)) / (1 - x) ^ 2) x := by
      have ha : HasDerivAt (fun u : ℝ => 1 + u) 1 x := (hasDerivAt_id' x).const_add 1
      have hb : HasDerivAt (fun u : ℝ => 1 - u) (-1) x := (hasDerivAt_id' x).const_sub 1
      exact ha.fun_div hb (ne_of_gt h1m)
    have hc := hq.log (ne_of_gt (div_pos h1p h1m))
    convert hc using 1
    have h1x : 1 - x ^ 2 ≠ 0 := by nlinarith [h1p, h1m]
    field_simp [ne_of_gt h1p, ne_of_gt h1m, h1x]
    ring
  constructor
  · -- Lower bound: `f(u) = ln((1+u)/(1-u)) - 2(u + u³/3 + u⁵/5)` has `f(0) = 0` and
    -- `f'(x) = 2 x⁶ / (1 - x²) > 0` on `(0, t)`.
    let f : ℝ → ℝ := fun u => Real.log ((1 + u) / (1 - u)) - 2 * (u + u ^ 3 / 3 + u ^ 5 / 5)
    have hf_cont : ContinuousOn f (Set.Icc 0 t) := by
      refine ContinuousOn.sub ?_ (by fun_prop)
      intro x hx
      exact (hderiv_log x hx).continuousAt.continuousWithinAt
    have hf_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt f (2 * x ^ 6 / (1 - x ^ 2)) x := by
      intro x hx
      have h1 : HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - x ^ 2)) x :=
        hderiv_log x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have h2 : HasDerivAt (fun u => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5))
          (2 * (1 + x ^ 2 + x ^ 4)) x := by
        have hp1 : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id' x
        have hp3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (3 * x ^ 2 / 3) x := by
          convert ((hasDerivAt_id' x).fun_pow 3).div_const 3 using 1; ring
        have hp5 : HasDerivAt (fun u : ℝ => u ^ 5 / 5) (5 * x ^ 4 / 5) x := by
          convert ((hasDerivAt_id' x).fun_pow 5).div_const 5 using 1; ring
        have hsum := ((hp1.fun_add hp3).fun_add hp5).const_mul 2
        convert hsum using 1; ring
      convert h1.fun_sub h2 using 1
      have h1x : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp [h1x]; ring
    rcases exists_hasDerivAt_eq_slope f (fun x => 2 * x ^ 6 / (1 - x ^ 2)) ht0 hf_cont
      hf_deriv with ⟨c, hc, hslope⟩
    have hfc_pos : 0 < 2 * c ^ 6 / (1 - c ^ 2) := by
      have hc0 : 0 < c := hc.1
      have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
      positivity
    have hf0 : f 0 = 0 := by simp [f]
    have hft : (f t - f 0) / (t - 0) = 2 * c ^ 6 / (1 - c ^ 2) := hslope.symm
    rw [hf0, sub_zero, sub_zero, div_eq_iff (ne_of_gt ht0)] at hft
    have hpos : 0 < f t := by rw [hft]; exact mul_pos hfc_pos ht0
    dsimp [f] at hpos; linarith
  · -- Upper bound: `g(u) = 2(u + u³/3 + u⁵/5 + u⁷/(7(1-t²))) - ln((1+u)/(1-u))` has `g(0) = 0`
    -- and `g'(x) = 2 x⁶ (1/(1-t²) - 1/(1-x²)) > 0` on `(0, t)`.
    let C := 1 / (1 - t ^ 2)
    let g : ℝ → ℝ := fun u =>
      2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + C * (u ^ 7 / 7)) - Real.log ((1 + u) / (1 - u))
    have hg_cont : ContinuousOn g (Set.Icc 0 t) := by
      refine ContinuousOn.sub (by fun_prop) ?_
      intro x hx
      exact (hderiv_log x hx).continuousAt.continuousWithinAt
    have hg_deriv : ∀ x ∈ Set.Ioo (0 : ℝ) t,
        HasDerivAt g (2 * x ^ 6 * (C - 1 / (1 - x ^ 2))) x := by
      intro x hx
      have h1 : HasDerivAt (fun u => Real.log ((1 + u) / (1 - u))) (2 / (1 - x ^ 2)) x :=
        hderiv_log x ⟨le_of_lt hx.1, le_of_lt hx.2⟩
      have h2 : HasDerivAt (fun u => 2 * (u + u ^ 3 / 3 + u ^ 5 / 5 + C * (u ^ 7 / 7)))
          (2 * (1 + x ^ 2 + x ^ 4 + C * x ^ 6)) x := by
        have hp1 : HasDerivAt (fun u : ℝ => u) 1 x := hasDerivAt_id' x
        have hp3 : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (3 * x ^ 2 / 3) x := by
          convert ((hasDerivAt_id' x).fun_pow 3).div_const 3 using 1; ring
        have hp5 : HasDerivAt (fun u : ℝ => u ^ 5 / 5) (5 * x ^ 4 / 5) x := by
          convert ((hasDerivAt_id' x).fun_pow 5).div_const 5 using 1; ring
        have hp7 : HasDerivAt (fun u : ℝ => C * (u ^ 7 / 7)) (C * (7 * x ^ 6 / 7)) x := by
          convert (((hasDerivAt_id' x).fun_pow 7).div_const 7).const_mul C using 1; ring
        have hsum := (((hp1.fun_add hp3).fun_add hp5).fun_add hp7).const_mul 2
        convert hsum using 1; ring
      convert h2.fun_sub h1 using 1
      have h1x : 1 - x ^ 2 ≠ 0 := by nlinarith [hx.1, hx.2]
      field_simp [h1x]; ring
    rcases exists_hasDerivAt_eq_slope g (fun x => 2 * x ^ 6 * (C - 1 / (1 - x ^ 2))) ht0 hg_cont
      hg_deriv with ⟨c, hc, hslope⟩
    have hgt_eq : (g t - g 0) / (t - 0) = 2 * c ^ 6 * (C - 1 / (1 - c ^ 2)) := hslope.symm
    have h1c : 0 < 1 - c ^ 2 := by nlinarith [hc.1, hc.2]
    have h1t : 0 < 1 - t ^ 2 := by nlinarith
    have hC_gt : 1 / (1 - c ^ 2) < C := by
      dsimp [C]
      rw [div_lt_div_iff₀ h1c h1t]
      nlinarith [hc.1, hc.2]
    have hgc_pos : 0 < 2 * c ^ 6 * (C - 1 / (1 - c ^ 2)) := by
      have hc6 : 0 < c ^ 6 := pow_pos hc.1 6
      nlinarith
    have hg0 : g 0 = 0 := by simp [g]
    rw [hg0, sub_zero, sub_zero, div_eq_iff (ne_of_gt ht0)] at hgt_eq
    have hpos : 0 < g t := by rw [hgt_eq]; exact mul_pos hgc_pos ht0
    have hrew : C * (t ^ 7 / 7) = t ^ 7 / (7 * (1 - t ^ 2)) := by
      dsimp [C]; field_simp [ne_of_gt h1t]
    dsimp [g] at hpos
    rw [hrew] at hpos
    linarith

/-- Explicit rational symmetric X-state counterexample to Eq. (6):
`a = 26/30 = 13/15`, `b = 1/30`, `d = 2/30 = 1/15`, `w = 5/30 = 1/6`, `z = 1/30`. -/
def counterexampleSymXState : MState (Fin 2 × Fin 2) :=
  symXState (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)

/-- Exact left derivative of `condEntCurveNat (26/30) (1/30) (2/30) (5/30) (1/30)` at `k = 1`
equals `(4/5) ln 3 + (7/12) ln 2 - (589/1500) ln 26`. -/
theorem counterexample_condEnt_hasDerivAt_one :
    HasDerivAt (condEntCurveNat (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30))
      ((4 / 5) * Real.log 3 + (7 / 12) * Real.log 2 - (589 / 1500) * Real.log 26) 1 := by
  set a : ℝ := 26 / 30
  set b : ℝ := 1 / 30
  set d : ℝ := 2 / 30
  set w : ℝ := 5 / 30
  set z : ℝ := 1 / 30
  -- On a neighborhood `(1/2, 3/2)` of `1`, both `p0(k) > 0`, `p1(k) > 0`, and both radicands `> 0`,
  -- AND `branchEntNat p u = p * log p - ((p+u)/2) * log((p+u)/2) - ((p-u)/2) * log((p-u)/2)`!
  let p0 : ℝ → ℝ := fun k => (a + b) * ((1 + k) / 2) + (b + d) * ((1 - k) / 2)
  let p1 : ℝ → ℝ := fun k => (a + b) * ((1 - k) / 2) + (b + d) * ((1 + k) / 2)
  let d0 : ℝ → ℝ := fun k => (a - b) * ((1 + k) / 2) + (b - d) * ((1 - k) / 2)
  let d1 : ℝ → ℝ := fun k => (a - b) * ((1 - k) / 2) + (b - d) * ((1 + k) / 2)
  let rad0 : ℝ → ℝ := fun k => d0 k ^ 2 + (w + z) ^ 2 * (1 - k ^ 2)
  let rad1 : ℝ → ℝ := fun k => d1 k ^ 2 + (w + z) ^ 2 * (1 - k ^ 2)
  let u0 : ℝ → ℝ := fun k => Real.sqrt (rad0 k)
  let u1 : ℝ → ℝ := fun k => Real.sqrt (rad1 k)
  let f0 : ℝ → ℝ := fun k =>
    p0 k * Real.log (p0 k) - ((p0 k + u0 k) / 2) * Real.log ((p0 k + u0 k) / 2) -
      ((p0 k - u0 k) / 2) * Real.log ((p0 k - u0 k) / 2)
  let f1 : ℝ → ℝ := fun k =>
    p1 k * Real.log (p1 k) - ((p1 k + u1 k) / 2) * Real.log ((p1 k + u1 k) / 2) -
      ((p1 k - u1 k) / 2) * Real.log ((p1 k - u1 k) / 2)
  -- Values at `k = 1`
  have hp0_1 : p0 1 = 9 / 10 := by dsimp [p0, a, b, d]; norm_num
  have hp1_1 : p1 1 = 1 / 10 := by dsimp [p1, a, b, d]; norm_num
  have hd0_1 : d0 1 = 5 / 6 := by dsimp [d0, a, b, d]; norm_num
  have hd1_1 : d1 1 = -(1 / 30) := by dsimp [d1, a, b, d]; norm_num
  have hrad0_1 : rad0 1 = 25 / 36 := by dsimp [rad0, d0, a, b, d, w, z]; norm_num
  have hrad1_1 : rad1 1 = 1 / 900 := by dsimp [rad1, d1, a, b, d, w, z]; norm_num
  have hu0_1 : u0 1 = 5 / 6 := by
    dsimp [u0]; rw [hrad0_1, show (25 / 36 : ℝ) = (5 / 6) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hu1_1 : u1 1 = 1 / 30 := by
    dsimp [u1]; rw [hrad1_1, show (1 / 900 : ℝ) = (1 / 30) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  -- Derivatives of `p0, p1, d0, d1, rad0, rad1, u0, u1` at `k = 1`
  have hdp0 : HasDerivAt p0 (2 / 5) 1 := by
    have hfun : p0 = fun k => (1 / 2 : ℝ) + (2 / 5) * k := by
      ext k; dsimp [p0, a, b, d]; ring
    rw [hfun]
    simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul (2 / 5)).const_add (1 / 2 : ℝ)
  have hdp1 : HasDerivAt p1 (-(2 / 5)) 1 := by
    have hfun : p1 = fun k => (1 / 2 : ℝ) + (-(2 / 5)) * k := by
      ext k; dsimp [p1, a, b, d]; ring
    rw [hfun]
    simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul (-(2 / 5))).const_add (1 / 2 : ℝ)
  have hdd0 : HasDerivAt d0 (13 / 30) 1 := by
    have hfun : d0 = fun k => (2 / 5 : ℝ) + (13 / 30) * k := by
      ext k; dsimp [d0, a, b, d]; ring
    rw [hfun]
    simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul (13 / 30)).const_add (2 / 5 : ℝ)
  have hdd1 : HasDerivAt d1 (-(13 / 30)) 1 := by
    have hfun : d1 = fun k => (2 / 5 : ℝ) + (-(13 / 30)) * k := by
      ext k; dsimp [d1, a, b, d]; ring
    rw [hfun]
    simpa using ((hasDerivAt_id' (1 : ℝ)).const_mul (-(13 / 30))).const_add (2 / 5 : ℝ)
  have hdrad0 : HasDerivAt rad0 (2 * (5 / 6) * (13 / 30) - 2 * (1 / 5) ^ 2) 1 := by
    have hsq := hdd0.fun_pow 2
    have h1k : HasDerivAt (fun k : ℝ => (w + z) ^ 2 * (1 - k ^ 2)) ((w + z) ^ 2 * (-2)) 1 := by
      have hk2 : HasDerivAt (fun k : ℝ => 1 - k ^ 2) (-2) 1 := by
        convert ((hasDerivAt_id' (1 : ℝ)).fun_pow 2).const_sub (1 : ℝ) using 1; norm_num
      exact hk2.const_mul ((w + z) ^ 2)
    convert hsq.fun_add h1k using 1
    rw [hd0_1]; dsimp [w, z]; norm_num
  have hdrad1 : HasDerivAt rad1 (2 * (-(1 / 30)) * (-(13 / 30)) - 2 * (1 / 5) ^ 2) 1 := by
    have hsq := hdd1.fun_pow 2
    have h1k : HasDerivAt (fun k : ℝ => (w + z) ^ 2 * (1 - k ^ 2)) ((w + z) ^ 2 * (-2)) 1 := by
      have hk2 : HasDerivAt (fun k : ℝ => 1 - k ^ 2) (-2) 1 := by
        convert ((hasDerivAt_id' (1 : ℝ)).fun_pow 2).const_sub (1 : ℝ) using 1; norm_num
      exact hk2.const_mul ((w + z) ^ 2)
    convert hsq.fun_add h1k using 1
    rw [hd1_1]; dsimp [w, z]; norm_num
  have hsqrt_deriv : ∀ (g : ℝ → ℝ) (g' : ℝ), 0 < g 1 → HasDerivAt g g' 1 →
      HasDerivAt (fun k => Real.sqrt (g k)) (g' / (2 * Real.sqrt (g 1))) 1 := by
    intro g g' hgpos hdg
    have hfun : (fun k => Real.sqrt (g k)) = (fun k => (g k) ^ ((1 / 2 : ℝ))) := by
      ext k; exact Real.sqrt_eq_rpow (g k)
    rw [hfun]
    have hr := hdg.rpow_const (p := (1 / 2 : ℝ)) (Or.inl (ne_of_gt hgpos))
    convert hr using 1
    have hrpow : (g 1) ^ ((1 / 2 : ℝ) - 1) = (Real.sqrt (g 1))⁻¹ := by
      rw [show (1 / 2 : ℝ) - 1 = -(1 / 2 : ℝ) by norm_num, Real.rpow_neg (le_of_lt hgpos),
        ← Real.sqrt_eq_rpow]
    rw [hrpow]
    field_simp [ne_of_gt (Real.sqrt_pos.mpr hgpos)]
  have hdu0 : HasDerivAt u0 (13 / 30 - 6 / 125) 1 := by
    have h := hsqrt_deriv rad0 _ (by rw [hrad0_1]; norm_num) hdrad0
    convert h using 1
    change _ = _ / (2 * u0 1)
    rw [hu0_1]; norm_num
  have hdu1 : HasDerivAt u1 (13 / 30 - 6 / 5) 1 := by
    have h := hsqrt_deriv rad1 _ (by rw [hrad1_1]; norm_num) hdrad1
    convert h using 1
    change _ = _ / (2 * u1 1)
    rw [hu1_1]; norm_num
  -- Helper for `d/dk [x(k) log x(k)] = x'(k) (log x(1) + 1)`
  have hmulLog : ∀ (g : ℝ → ℝ) (g' : ℝ), 0 < g 1 → HasDerivAt g g' 1 →
      HasDerivAt (fun k => g k * Real.log (g k)) (g' * (Real.log (g 1) + 1)) 1 := by
    intro g g' hgpos hdg
    have hl := hdg.log (ne_of_gt hgpos)
    convert hdg.fun_mul hl using 1
    field_simp [ne_of_gt hgpos]
  have hdf0 : HasDerivAt f0
      ((2 / 5) * Real.log (9 / 10) -
        ((2 / 5 + (13 / 30 - 6 / 125)) / 2) * Real.log (26 / 30) -
        ((2 / 5 - (13 / 30 - 6 / 125)) / 2) * Real.log (1 / 30)) 1 := by
    have hA := hmulLog p0 (2 / 5) (by rw [hp0_1]; norm_num) hdp0
    have hB := hmulLog (fun k => (p0 k + u0 k) / 2) ((2 / 5 + (13 / 30 - 6 / 125)) / 2)
      (by rw [hp0_1, hu0_1]; norm_num) ((hdp0.add hdu0).div_const 2)
    have hC := hmulLog (fun k => (p0 k - u0 k) / 2) ((2 / 5 - (13 / 30 - 6 / 125)) / 2)
      (by rw [hp0_1, hu0_1]; norm_num) ((hdp0.sub hdu0).div_const 2)
    convert (hA.sub hB).sub hC using 1
    rw [hp0_1, hu0_1]
    have e1 : (9 / 10 + 5 / 6 : ℝ) / 2 = 26 / 30 := by norm_num
    have e2 : (9 / 10 - 5 / 6 : ℝ) / 2 = 1 / 30 := by norm_num
    rw [e1, e2]; ring
  have hdf1 : HasDerivAt f1
      ((-(2 / 5)) * Real.log (1 / 10) -
        ((-(2 / 5) + (13 / 30 - 6 / 5)) / 2) * Real.log (2 / 30) -
        ((-(2 / 5) - (13 / 30 - 6 / 5)) / 2) * Real.log (1 / 30)) 1 := by
    have hA := hmulLog p1 (-(2 / 5)) (by rw [hp1_1]; norm_num) hdp1
    have hB := hmulLog (fun k => (p1 k + u1 k) / 2) ((-(2 / 5) + (13 / 30 - 6 / 5)) / 2)
      (by rw [hp1_1, hu1_1]; norm_num) ((hdp1.add hdu1).div_const 2)
    have hC := hmulLog (fun k => (p1 k - u1 k) / 2) ((-(2 / 5) - (13 / 30 - 6 / 5)) / 2)
      (by rw [hp1_1, hu1_1]; norm_num) ((hdp1.sub hdu1).div_const 2)
    convert (hA.sub hB).sub hC using 1
    rw [hp1_1, hu1_1]
    have e1 : (1 / 10 + 1 / 30 : ℝ) / 2 = 2 / 30 := by norm_num
    have e2 : (1 / 10 - 1 / 30 : ℝ) / 2 = 1 / 30 := by norm_num
    rw [e1, e2]; ring
  have hdf : HasDerivAt (fun k => f0 k + f1 k)
      ((4 / 5) * Real.log 3 + (7 / 12) * Real.log 2 - (589 / 1500) * Real.log 26) 1 := by
    convert hdf0.add hdf1 using 1
    have l910 : Real.log (9 / 10 : ℝ) = 2 * Real.log 3 - Real.log 10 := by
      rw [Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
        Real.log_pow]; push_cast; ring
    have l110 : Real.log (1 / 10 : ℝ) = -Real.log 10 := by
      rw [one_div, Real.log_inv]
    have l2630 : Real.log (26 / 30 : ℝ) = Real.log 26 - Real.log 30 :=
      Real.log_div (by norm_num) (by norm_num)
    have l230 : Real.log (2 / 30 : ℝ) = Real.log 2 - Real.log 30 :=
      Real.log_div (by norm_num) (by norm_num)
    have l130 : Real.log (1 / 30 : ℝ) = -Real.log 30 := by
      rw [one_div, Real.log_inv]
    rw [l910, l110, l2630, l230, l130]
    ring
  -- Show `condEntCurveNat ...` agrees with `f0 + f1` on a neighborhood of `1`
  have hev : condEntCurveNat a b d w z =ᶠ[nhds 1] (fun k => f0 k + f1 k) := by
    have hcont : ContinuousAt (fun k => (p0 k, p1 k, p0 k - u0 k, p1 k - u1 k)) 1 := by
      have hp0c : ContinuousAt p0 1 := hdp0.continuousAt
      have hp1c : ContinuousAt p1 1 := hdp1.continuousAt
      have hu0c : ContinuousAt u0 1 := hdu0.continuousAt
      have hu1c : ContinuousAt u1 1 := hdu1.continuousAt
      exact hp0c.prodMk (hp1c.prodMk ((hp0c.sub hu0c).prodMk (hp1c.sub hu1c)))
    have hopen : IsOpen {q : ℝ × ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2} := by
      refine IsOpen.inter (isOpen_lt continuous_const continuous_fst) ?_
      refine IsOpen.inter (isOpen_lt continuous_const (continuous_fst.comp continuous_snd)) ?_
      refine IsOpen.inter
        (isOpen_lt continuous_const (continuous_fst.comp (continuous_snd.comp continuous_snd)))
        (isOpen_lt continuous_const (continuous_snd.comp (continuous_snd.comp continuous_snd)))
    have hmem : (p0 1, p1 1, p0 1 - u0 1, p1 1 - u1 1) ∈
        {q : ℝ × ℝ × ℝ × ℝ | 0 < q.1 ∧ 0 < q.2.1 ∧ 0 < q.2.2.1 ∧ 0 < q.2.2.2} := by
      simp [hp0_1, hp1_1, hu0_1, hu1_1]; norm_num
    filter_upwards [hcont.preimage_mem_nhds (hopen.mem_nhds hmem)] with k hk
    rcases hk with ⟨hp0k, hp1k, hpu0, hpu1⟩
    have hu0_nn : 0 ≤ u0 k := Real.sqrt_nonneg _
    have hu1_nn : 0 ≤ u1 k := Real.sqrt_nonneg _
    have hbr : ∀ (p u : ℝ), 0 < p → 0 ≤ u → 0 < p - u →
        branchEntNat p u =
          p * Real.log p - ((p + u) / 2) * Real.log ((p + u) / 2) -
            ((p - u) / 2) * Real.log ((p - u) / 2) := by
      intro p u hp hu hpm
      unfold branchEntNat binEntNat Real.negMulLog
      simp only [ne_of_gt hp, ↓reduceIte]
      have h1 : (1 + u / p) / 2 = ((p + u) / 2) / p := by field_simp [ne_of_gt hp]
      have h2 : 1 - (1 + u / p) / 2 = ((p - u) / 2) / p := by field_simp [ne_of_gt hp]; ring
      rw [h2, h1, Real.log_div (by linarith) (ne_of_gt hp),
        Real.log_div (by linarith) (ne_of_gt hp)]
      field_simp [ne_of_gt hp]
      ring
    change branchEntNat (p0 k) (u0 k) + branchEntNat (p1 k) (u1 k) = f0 k + f1 k
    rw [hbr (p0 k) (u0 k) hp0k hu0_nn hpu0, hbr (p1 k) (u1 k) hp1k hu1_nn hpu1]
  exact hdf.congr_of_eventuallyEq hev

/-- Numerical certification via `log_ratio_bounds` that on `(26/30, 1/30, 2/30, 5/30, 1/30)`:
1. `S'(1⁻) = (4/5) ln 3 + (7/12) ln 2 - (589/1500) ln 26 > 0`;
2. `condEntCurveNat ... 1 < condEntPi4Nat ...` (i.e. `D₁ < D₂`). -/
theorem counterexample_numerical_inequalities :
    0 < (4 / 5 : ℝ) * Real.log 3 + (7 / 12) * Real.log 2 - (589 / 1500) * Real.log 26 ∧
    condEntCurveNat (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30) 1 <
      condEntPi4Nat (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30) := by
  -- High-precision bounds on `ln(4/3)` (`t = 1/7`), `ln(9/8)` (`t = 1/17`) giving `ln 2` to 6 digits,
  -- plus `ln(3/2), ln(5/4), ln(12/11), ln(13/12), ln(20/19), ln(32/31)` via `log_ratio_bounds`.
  have h43 := log_ratio_bounds (t := 1 / 7) (by norm_num) (by norm_num)
  have h98 := log_ratio_bounds (t := 1 / 17) (by norm_num) (by norm_num)
  have h32 := log_ratio_bounds (t := 1 / 5) (by norm_num) (by norm_num)
  have h54 := log_ratio_bounds (t := 1 / 9) (by norm_num) (by norm_num)
  have h1211 := log_ratio_bounds (t := 1 / 23) (by norm_num) (by norm_num)
  have h1312 := log_ratio_bounds (t := 1 / 25) (by norm_num) (by norm_num)
  have h2019 := log_ratio_bounds (t := 1 / 39) (by norm_num) (by norm_num)
  have h3231 := log_ratio_bounds (t := 1 / 63) (by norm_num) (by norm_num)
  rw [show (1 + (1 / 7 : ℝ)) / (1 - 1 / 7) = 4 / 3 by norm_num,
    Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    Real.log_pow] at h43
  rw [show (1 + (1 / 17 : ℝ)) / (1 - 1 / 17) = 9 / 8 by norm_num,
    Real.log_div (by norm_num) (by norm_num), show (9 : ℝ) = 3 ^ (2 : ℕ) by norm_num,
    show (8 : ℝ) = 2 ^ (3 : ℕ) by norm_num, Real.log_pow, Real.log_pow] at h98
  rw [show (1 + (1 / 5 : ℝ)) / (1 - 1 / 5) = 3 / 2 by norm_num,
    Real.log_div (by norm_num) (by norm_num)] at h32
  rw [show (1 + (1 / 9 : ℝ)) / (1 - 1 / 9) = 5 / 4 by norm_num,
    Real.log_div (by norm_num) (by norm_num), show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num,
    Real.log_pow] at h54
  rw [show (1 + (1 / 23 : ℝ)) / (1 - 1 / 23) = 12 / 11 by norm_num,
    Real.log_div (by norm_num) (by norm_num), show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h1211
  rw [show (1 + (1 / 25 : ℝ)) / (1 - 1 / 25) = 13 / 12 by norm_num,
    Real.log_div (by norm_num) (by norm_num), show (12 : ℝ) = 2 ^ (2 : ℕ) * 3 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h1312
  rw [show (1 + (1 / 39 : ℝ)) / (1 - 1 / 39) = 20 / 19 by norm_num,
    Real.log_div (by norm_num) (by norm_num), show (20 : ℝ) = 2 ^ (2 : ℕ) * 5 by norm_num,
    Real.log_mul (by norm_num) (by norm_num), Real.log_pow] at h2019
  rw [show (1 + (1 / 63 : ℝ)) / (1 - 1 / 63) = 32 / 31 by norm_num,
    Real.log_div (by norm_num) (by norm_num), show (32 : ℝ) = 2 ^ (5 : ℕ) by norm_num,
    Real.log_pow] at h3231
  push_cast at h43 h98 h54 h1211 h1312 h2019 h3231
  have hl26 : Real.log 26 = Real.log 2 + Real.log 13 := by
    rw [show (26 : ℝ) = 2 * 13 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
  -- Extract clean decimal bounds (`ln 2 = 2(2 ln 2 - ln 3) + (2 ln 3 - 3 ln 2)` to 6 digits!)
  have hb2 : (0.69314 : ℝ) < Real.log 2 ∧ Real.log 2 < 0.69316 :=
    ⟨by linarith [h43.1, h98.1], by linarith [h43.2, h98.2]⟩
  have hb32 : (0.40546 : ℝ) < Real.log 3 - Real.log 2 ∧ Real.log 3 - Real.log 2 < 0.40547 :=
    ⟨by linarith [h32.1], by linarith [h32.2]⟩
  have hb3 : (1.09856 : ℝ) < Real.log 3 ∧ Real.log 3 < 1.09867 := ⟨by linarith, by linarith⟩
  have hb54 : (0.22314 : ℝ) < Real.log 5 - 2 * Real.log 2 ∧ Real.log 5 - 2 * Real.log 2 < 0.22315 :=
    ⟨by linarith [h54.1], by linarith [h54.2]⟩
  have hb1211 : (0.08701 : ℝ) < 2 * Real.log 2 + Real.log 3 - Real.log 11 ∧
      2 * Real.log 2 + Real.log 3 - Real.log 11 < 0.08702 :=
    ⟨by linarith [h1211.1], by linarith [h1211.2]⟩
  have hb1312 : (0.08004 : ℝ) < Real.log 13 - (2 * Real.log 2 + Real.log 3) ∧
      Real.log 13 - (2 * Real.log 2 + Real.log 3) < 0.08005 :=
    ⟨by linarith [h1312.1], by linarith [h1312.2]⟩
  have hb2019 : (0.05129 : ℝ) < 2 * Real.log 2 + Real.log 5 - Real.log 19 ∧
      2 * Real.log 2 + Real.log 5 - Real.log 19 < 0.05130 :=
    ⟨by linarith [h2019.1], by linarith [h2019.2]⟩
  have hb3231 : (0.03174 : ℝ) < 5 * Real.log 2 - Real.log 31 ∧
      5 * Real.log 2 - Real.log 31 < 0.03175 :=
    ⟨by linarith [h3231.1], by linarith [h3231.2]⟩
  constructor
  · rw [hl26]; linarith only [hb2.1, hb2.2, hb32.1, hb32.2, hb1312.1, hb1312.2]
  · -- First rewrite `condEntCurveNat ... 1` via `condEntCurveNat_at_one_eq_eq7`
    have he0 : condEntCurveNat (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30) 1 =
        (84 * Real.log 3 - 28 * Real.log 2 - 26 * Real.log 13) / 30 := by
      rw [condEntCurveNat_at_one_eq_eq7 (by norm_num) (by norm_num) (by norm_num)
        (by norm_num) (by norm_num)]
      unfold Real.negMulLog
      have e1 : (26 / 30 : ℝ) + 1 / 30 = 27 / 30 := by norm_num
      have e2 : (1 / 30 : ℝ) + 2 / 30 = 3 / 30 := by norm_num
      rw [e1, e2]
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        Real.log_div (by norm_num) (by norm_num), Real.log_one]
      rw [show (27 : ℝ) = 3 ^ (3 : ℕ) by norm_num, Real.log_pow, hl26]
      push_cast; ring
    -- Bound `condEntPi4Nat` from below using `Γ = √(4/5) < 161/180` and strict anti-monotonicity
    -- of `binEntNat` on `[1/2, 1]`
    have hΓ_lt : Real.sqrt (((26 / 30 : ℝ) - 2 / 30) ^ 2 +
        4 * (|(1 / 30 : ℝ)| + |(5 / 30 : ℝ)|) ^ 2) < 161 / 180 := by
      rw [show ((26 / 30 : ℝ) - 2 / 30) ^ 2 + 4 * (|(1 / 30 : ℝ)| + |(5 / 30 : ℝ)|) ^ 2 =
          4 / 5 by norm_num]
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 161 / 180)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hΓ_nn : 0 ≤ Real.sqrt (((26 / 30 : ℝ) - 2 / 30) ^ 2 +
        4 * (|(1 / 30 : ℝ)| + |(5 / 30 : ℝ)|) ^ 2) := Real.sqrt_nonneg _
    have hbin_anti : binEntNat ((1 + (161 / 180 : ℝ)) / 2) <
        condEntPi4Nat (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30) := by
      unfold condEntPi4Nat
      set Γ := Real.sqrt (((26 / 30 : ℝ) - 2 / 30) ^ 2 +
        4 * (|(1 / 30 : ℝ)| + |(5 / 30 : ℝ)|) ^ 2)
      -- Derivative of `binEntNat p` is `log((1-p)/p) < 0` on `(1/2, 1)`
      have hderiv : ∀ p ∈ Set.Ioo ((1 + Γ) / 2) ((1 + 161 / 180) / 2),
          HasDerivAt binEntNat (Real.log ((1 - p) / p)) p := by
        intro p hp
        have hp0 : 0 < p := by linarith [hp.1]
        have hp1 : 0 < 1 - p := by linarith [hp.2]
        unfold binEntNat Real.negMulLog
        have ha : HasDerivAt (fun x : ℝ => -x * Real.log x) (-(Real.log p + 1)) p := by
          have h := ((hasDerivAt_id' p).fun_neg).fun_mul ((hasDerivAt_id' p).log (ne_of_gt hp0))
          convert h using 1; field_simp [ne_of_gt hp0]; ring
        have hb' : HasDerivAt (fun x : ℝ => -(1 - x) * Real.log (1 - x)) (Real.log (1 - p) + 1) p := by
          have h1x : HasDerivAt (fun x : ℝ => 1 - x) (-1) p := (hasDerivAt_id' p).const_sub 1
          have h := (h1x.fun_neg).fun_mul (h1x.log (ne_of_gt hp1))
          convert h using 1; field_simp [ne_of_gt hp1]
        convert ha.fun_add hb' using 1
        rw [Real.log_div (ne_of_gt hp1) (ne_of_gt hp0)]; ring
      have hcont : ContinuousOn binEntNat (Set.Icc ((1 + Γ) / 2) ((1 + 161 / 180) / 2)) := by
        unfold binEntNat
        exact (Real.continuous_negMulLog.add
          (Real.continuous_negMulLog.comp (continuous_const.sub continuous_id))).continuousOn
      rcases exists_hasDerivAt_eq_slope binEntNat (fun p => Real.log ((1 - p) / p)) (by linarith)
        hcont hderiv with ⟨c, hc, hslope⟩
      have hc_gt : 1 / 2 < c := by linarith [hc.1]
      have hc_lt : c < 1 := by linarith [hc.2]
      have hneg : Real.log ((1 - c) / c) < 0 := by
        apply Real.log_neg (div_pos (by linarith) (by linarith))
        rw [div_lt_one (by linarith)]
        linarith
      rw [eq_div_iff (by linarith : (1 + (161 / 180 : ℝ)) / 2 - (1 + Γ) / 2 ≠ 0)] at hslope
      have hprod_neg : Real.log ((1 - c) / c) * ((1 + (161 / 180 : ℝ)) / 2 - (1 + Γ) / 2) < 0 :=
        mul_neg_of_neg_of_pos hneg (by linarith)
      linarith
    have he45_lo : binEntNat ((1 + (161 / 180 : ℝ)) / 2) =
        (1080 * Real.log 2 + 720 * Real.log 3 + 360 * Real.log 5 -
          341 * (Real.log 11 + Real.log 31) - 19 * Real.log 19) / 360 := by
      unfold binEntNat Real.negMulLog
      rw [show (1 + (161 / 180 : ℝ)) / 2 = 341 / 360 by norm_num,
        show (1 : ℝ) - 341 / 360 = 19 / 360 by norm_num]
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_div (by norm_num) (by norm_num),
        show (341 : ℝ) = 11 * 31 by norm_num, Real.log_mul (by norm_num) (by norm_num),
        show (360 : ℝ) = 2 ^ (3 : ℕ) * 3 ^ (2 : ℕ) * 5 by norm_num,
        Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
        Real.log_pow, Real.log_pow]
      push_cast; ring
    -- Compare `(84 ln 3 - 28 ln 2 - 26 ln 13)/30` with `binEntNat ((1 + 161/180)/2)`!
    -- Difference * 360 = 1416 ln 2 - 288 ln 3 + 360 ln 5 + 312 ln 13 - 341 ln 11 - 341 ln 31 - 19 ln 19
    -- Rewritten in terms of our 7 tight differences (`ln 2`, `ln(3/2)`, `ln(5/4)`, `ln(12/11)`,
    -- `ln(13/12)`, `ln(20/19)`, `ln(32/31)`):
    -- Wait: EVERY prime cancels nicely — `linarith` closes it directly from the 7 interval bounds!
    have hdiff_pos : (84 * Real.log 3 - 28 * Real.log 2 - 26 * Real.log 13) / 30 <
        (1080 * Real.log 2 + 720 * Real.log 3 + 360 * Real.log 5 -
          341 * (Real.log 11 + Real.log 31) - 19 * Real.log 19) / 360 := by
      linarith only [hb2.1, hb2.2, hb32.1, hb32.2, hb54.1, hb54.2, hb1211.1, hb1211.2,
        hb1312.1, hb1312.2, hb2019.1, hb2019.2, hb3231.1, hb3231.2]
    linarith only [he0, hbin_anti, he45_lo, hdiff_pos]

/-- **Confirmed Erratum `e001` (Sec. II.A, Eq. (6) and p. 2 right col bottom)**:
On the valid symmetric X-state `counterexampleSymXState` (`a = 26/30, b = 1/30, d = 2/30,
w = 5/30, z = 1/30`), there exists an interior projective-measurement angle `θ* ∈ (0, π/4)`
whose measurement `projMeasPOVM θ* 0` achieves strictly smaller conditional entropy than both
`θ = 0` (`D₁`, Eq. (7)) and `θ = π/4` (`D₂`, Eq. (8)), proving:
`D_bit counterexampleSymXState < min (paperD1 ...) (paperD2 ...)`.
This refutes both Eq. (6) (`D(ρ) = min {D₁, D₂}`) and p. 2's claim that the minimizing
critical points of `F(θ, φ)` are independent of the density matrix elements. -/
theorem erratum_eq6_counterexample :
    ∃ θ : ℝ, 0 < θ ∧ θ < Real.pi / 4 ∧
      ∑ x : Fin 2, (povmOutcomeProb counterexampleSymXState (projMeasPOVM θ 0) x : ℝ) *
        Sᵥₙ (postState counterexampleSymXState (projMeasPOVM θ 0) x) <
      min (condEntCurveNat (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30) 1)
          (condEntPi4Nat (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30)) ∧
    D_bit counterexampleSymXState <
      min (paperD1 (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          (paperD2 (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases counterexample_numerical_inequalities with ⟨hd_pos, hlt_D1_D2⟩
  set g := condEntCurveNat (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30)
  set g' := (4 / 5 : ℝ) * Real.log 3 + (7 / 12) * Real.log 2 - (589 / 1500) * Real.log 26
  have hderiv : HasDerivAt g g' 1 := counterexample_condEnt_hasDerivAt_one
  -- Since `g'(1) > 0`, for `k` slightly below `1`, `g(k) < g(1)`!
  have hslope := hderiv.tendsto_slope_zero_left
  -- `slope g 1 k = (g k - g 1) / (k - 1) → g' > 0` as `k → 1⁻`
  have hts : Filter.Tendsto (fun t => (g (1 + t) - g 1) / t) (nhdsWithin 0 (Set.Iio 0))
      (nhds g') := by
    simpa [slope_def_field, div_eq_inv_mul] using hslope
  have hev : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Iio 0), 0 < (g (1 + t) - g 1) / t :=
    hts.eventually (Ioi_mem_nhds hd_pos)
  rcases Metric.mem_nhdsWithin_iff.mp hev with ⟨δ, hδ_pos, hball⟩
  set t : ℝ := -min (δ / 2) (1 / 2)
  have ht_neg : t < 0 := by
    dsimp [t]
    have : 0 < min (δ / 2) (1 / 2) := lt_min (by linarith) (by norm_num)
    linarith
  have hgt_m1 : -1 < t := by
    dsimp [t]
    have : min (δ / 2) (1 / 2) ≤ 1 / 2 := min_le_right _ _
    linarith
  have ht_ball : t ∈ Metric.ball (0 : ℝ) δ ∩ Set.Iio 0 := by
    refine ⟨?_, ht_neg⟩
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_neg ht_neg]
    dsimp [t]
    have : min (δ / 2) (1 / 2) ≤ δ / 2 := min_le_left _ _
    linarith
  have hpos_q : 0 < (g (1 + t) - g 1) / t := hball ht_ball
  have hgk_lt : g (1 + t) < g 1 := by
    have hneg_t : t < 0 := ht_neg
    have hmul := mul_neg_of_pos_of_neg hpos_q hneg_t
    rw [div_mul_cancel₀ _ (ne_of_lt hneg_t)] at hmul
    linarith
  set k := 1 + t
  have hk0 : 0 < k := by dsimp [k]; linarith
  have hk1 : k < 1 := by dsimp [k]; linarith
  -- Choose `θ = Real.arccos k / 2 ∈ (0, π/4)` so `Real.cos (2 * θ) = k`!
  let θ := Real.arccos k / 2
  have hθ0 : 0 < θ := by
    dsimp [θ]
    have : 0 < Real.arccos k := Real.arccos_pos.mpr hk1
    linarith
  have hθ4 : θ < Real.pi / 4 := by
    dsimp [θ]
    have : Real.arccos k < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr hk0
    linarith
  have hcos2θ : Real.cos (2 * θ) = k := by
    dsimp [θ]
    rw [show 2 * (Real.arccos k / 2) = Real.arccos k by ring]
    exact Real.cos_arccos (by linarith) (le_of_lt hk1)
  have hcond_eq :
      ∑ x : Fin 2, (povmOutcomeProb counterexampleSymXState (projMeasPOVM θ 0) x : ℝ) *
        Sᵥₙ (postState counterexampleSymXState (projMeasPOVM θ 0) x) = g k := by
    unfold counterexampleSymXState
    rw [symXState_projMeas_phi0_condEnt, hcos2θ]
  have hcond_lt :
      ∑ x : Fin 2, (povmOutcomeProb counterexampleSymXState (projMeasPOVM θ 0) x : ℝ) *
        Sᵥₙ (postState counterexampleSymXState (projMeasPOVM θ 0) x) <
      min (g 1) (condEntPi4Nat (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30)) := by
    rw [hcond_eq, min_eq_left (le_of_lt hlt_D1_D2)]
    exact hgk_lt
  have hD_lt :
      D_bit counterexampleSymXState <
      min (paperD1 (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num))
          (paperD2 (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30)
            (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)) := by
    have hmarg : Sᵥₙ counterexampleSymXState.traceLeft = Sᵥₙ counterexampleSymXState.traceRight :=
      congrArg Sᵥₙ (symXState_marginals_eq _ _ _ _ _ _ _ _ _ _ _).1.symm
    have hle := qMutualInfo_qcState_le_classicalCorr counterexampleSymXState (projMeasPOVM θ 0)
    rw [qMutualInfo_qcState_eq_povmHolevo] at hle
    have hQD_le : quantumDiscord counterexampleSymXState ≤
        Sᵥₙ counterexampleSymXState.traceRight - Sᵥₙ counterexampleSymXState + g k := by
      unfold povmHolevo at hle
      unfold quantumDiscord qMutualInfo
      rw [hcond_eq] at hle
      rw [hmarg]
      linarith
    unfold D_bit paperD1 paperD2
    dsimp only
    change quantumDiscord counterexampleSymXState / Real.log 2 <
      min ((Sᵥₙ counterexampleSymXState.traceRight - Sᵥₙ counterexampleSymXState + g 1) / Real.log 2)
          ((Sᵥₙ counterexampleSymXState.traceRight - Sᵥₙ counterexampleSymXState +
            condEntPi4Nat (26 / 30) (1 / 30) (2 / 30) (5 / 30) (1 / 30)) / Real.log 2)
    apply lt_min
    · apply lt_of_le_of_lt (div_le_div_of_nonneg_right hQD_le (le_of_lt hlog2))
      exact div_lt_div_of_pos_right (by linarith) hlog2
    · apply lt_of_le_of_lt (div_le_div_of_nonneg_right hQD_le (le_of_lt hlog2))
      exact div_lt_div_of_pos_right (by linarith) hlog2
  exact ⟨θ, hθ0, hθ4, hcond_lt, hD_lt⟩

end

end QatlibQuantumInformation.Papers.NonMarkQD10
